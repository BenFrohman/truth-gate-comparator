#!/usr/bin/env python3
"""Local Truth Gate comparator.

Offline-first and console-first. Reads a draft (file or stdin), extracts
numeric/factual claims, compares them against a local JSON or YAML source
registry, and labels each claim SOURCED, UNSOURCED, or CONTRADICTED.

No network access is used or required. The original draft is never modified;
--annotate-out writes review markers into a separate copy.
"""

import argparse
import json
import os
import re
import shutil
import sys
import textwrap

VERSION = "0.1.0"
LABELS = ("sourced", "unsourced", "contradicted")
BT = chr(96)  # backtick, kept out of source literals

# ---------------------------------------------------------------------------
# Registry loading (JSON natively; YAML via PyYAML or a built-in fallback)
# ---------------------------------------------------------------------------

SOURCE_KEYS = ("source_name", "source", "name")
LIST_KEYS = ("sources", "entries", "registry", "claims")


class RegistryError(Exception):
    pass


def _strip_yaml_comment(line):
    out = []
    quote = None
    i = 0
    while i < len(line):
        ch = line[i]
        if quote:
            out.append(ch)
            if ch == "\\" and quote == '"' and i + 1 < len(line):
                out.append(line[i + 1])
                i += 2
                continue
            if ch == quote:
                quote = None
        else:
            if ch in ("'", '"'):
                quote = ch
                out.append(ch)
            elif ch == "#" and (i == 0 or line[i - 1] in " \t"):
                break
            else:
                out.append(ch)
        i += 1
    return "".join(out).rstrip()


def _yaml_scalar(text):
    text = text.strip()
    if len(text) >= 2 and text[0] == text[-1] and text[0] in ("'", '"'):
        inner = text[1:-1]
        if text[0] == "'":
            return inner.replace("''", "'")
        try:
            return json.loads(text)
        except ValueError:
            return inner
    low = text.lower()
    if low in ("null", "~", ""):
        return None
    if low == "true":
        return True
    if low == "false":
        return False
    if re.fullmatch(r"[-+]?\d+", text):
        return int(text)
    if re.fullmatch(r"[-+]?(\d+\.\d*|\.\d+)([eE][-+]?\d+)?", text):
        return float(text)
    return text


def _split_key_value(text):
    """Split 'key: value' at the first colon followed by a space or end of line."""
    quote = None
    for i, ch in enumerate(text):
        if quote:
            if ch == quote:
                quote = None
        elif ch in ("'", '"') and (i == 0 or text[i - 1] in " ["):
            quote = ch
        elif ch == ":" and (i + 1 == len(text) or text[i + 1] in " \t"):
            key = text[:i].strip()
            if len(key) >= 2 and key[0] == key[-1] and key[0] in ("'", '"'):
                key = key[1:-1]
            return key, text[i + 1:].strip()
    return None, None


def _is_item(content):
    return content == "-" or content.startswith("- ")


def parse_minimal_yaml(text):
    """Zero-dependency parser for the YAML subset used by source registries.

    Supports a top-level list of mappings, or a top-level mapping that holds
    such a list (for example under 'sources:'), plain and quoted scalars,
    comments, and document markers. Flow collections and block scalars are
    not supported; use JSON for those, or install PyYAML.
    """
    lines = []
    for raw in text.splitlines():
        if raw.strip() in ("---", "..."):
            continue
        stripped = _strip_yaml_comment(raw.expandtabs(2))
        if not stripped.strip():
            continue
        indent = len(stripped) - len(stripped.lstrip(" "))
        lines.append([indent, stripped.strip()])

    def parse_block(i, indent):
        """Parse the block starting at lines[i] with the given indent."""
        if _is_item(lines[i][1]):
            return parse_list(i, indent)
        return parse_map(i, indent)

    def parse_list(i, indent):
        result = []
        while i < len(lines) and lines[i][0] == indent and _is_item(lines[i][1]):
            body = lines[i][1][1:].strip()
            if not body:
                if i + 1 < len(lines) and lines[i + 1][0] > indent:
                    val, i = parse_block(i + 1, lines[i + 1][0])
                    result.append(val)
                else:
                    result.append(None)
                    i += 1
                continue
            key, value = _split_key_value(body)
            if key is None:
                result.append(_yaml_scalar(body))
                i += 1
                continue
            item = {}
            # Treat "- key: value" as a mapping whose keys sit at indent + 2.
            lines[i] = [indent + 2, body]
            item, i = parse_map(i, indent + 2)
            result.append(item)
        return result, i

    def parse_map(i, indent):
        result = {}
        while i < len(lines) and lines[i][0] == indent and not _is_item(lines[i][1]):
            key, value = _split_key_value(lines[i][1])
            if key is None:
                raise RegistryError("cannot parse YAML line: %r" % lines[i][1])
            if value in ("|", ">", "|-", ">-", "|+", ">+"):
                raise RegistryError("block scalars are not supported by the built-in YAML parser; use JSON or install PyYAML")
            if value == "":
                nxt = i + 1
                if nxt < len(lines) and (lines[nxt][0] > indent or (lines[nxt][0] == indent and _is_item(lines[nxt][1]))):
                    child_indent = lines[nxt][0]
                    val, i = parse_block(nxt, child_indent)
                    result[key] = val
                else:
                    result[key] = None
                    i += 1
            else:
                result[key] = _yaml_scalar(value)
                i += 1
        if i < len(lines) and lines[i][0] > indent:
            raise RegistryError("unexpected indentation near: %r" % lines[i][1])
        return result, i

    if not lines:
        return []
    value, end = parse_block(0, lines[0][0])
    if end != len(lines):
        raise RegistryError("cannot parse YAML near: %r" % lines[end][1])
    return value


def _normalize_entries(data, origin):
    if isinstance(data, dict):
        for key in LIST_KEYS:
            if isinstance(data.get(key), list):
                data = data[key]
                break
        else:
            if "claim" in data:
                data = [data]
            else:
                raise RegistryError(
                    "%s: expected a list of entries or a mapping with one of: %s"
                    % (origin, ", ".join(LIST_KEYS))
                )
    if data is None:
        data = []
    if not isinstance(data, list):
        raise RegistryError("%s: registry must be a list of entries" % origin)

    entries = []
    for n, item in enumerate(data, 1):
        if not isinstance(item, dict):
            raise RegistryError("%s: entry %d is not a mapping" % (origin, n))
        name = None
        for k in SOURCE_KEYS:
            if item.get(k) not in (None, ""):
                name = item[k]
                break
        claim = item.get("claim")
        if claim in (None, ""):
            raise RegistryError("%s: entry %d has no 'claim' field" % (origin, n))
        entries.append(
            {
                "source_name": "" if name is None else str(name),
                "url": "" if item.get("url") is None else str(item.get("url")),
                "date": "" if item.get("date") is None else str(item.get("date")),
                "claim": str(claim),
                "index": n,
            }
        )
    return entries


def load_registry(path):
    """Return (entries, backend_name)."""
    try:
        with open(path, "r", encoding="utf-8") as fh:
            text = fh.read()
    except OSError as exc:
        raise RegistryError("cannot read registry %s: %s" % (path, exc.strerror))
    ext = os.path.splitext(path)[1].lower()
    stripped = text.lstrip()
    if ext == ".json" or (ext not in (".yaml", ".yml") and stripped[:1] in ("[", "{")):
        try:
            data = json.loads(text)
        except ValueError as exc:
            raise RegistryError("%s: invalid JSON: %s" % (path, exc))
        return _normalize_entries(data, path), "json"

    yaml = None
    if os.environ.get("TRUTH_GATE_NO_PYYAML") != "1":
        try:
            import yaml as _yaml  # type: ignore
            yaml = _yaml
        except ImportError:
            yaml = None
    if yaml is not None:
        try:
            data = yaml.safe_load(text)
        except Exception as exc:
            raise RegistryError("%s: invalid YAML: %s" % (path, exc))
        return _normalize_entries(data, path), "pyyaml"
    try:
        data = parse_minimal_yaml(text)
    except RegistryError as exc:
        raise RegistryError("%s: %s" % (path, exc))
    return _normalize_entries(data, path), "builtin-yaml"


# ---------------------------------------------------------------------------
# Draft reading and claim extraction
# ---------------------------------------------------------------------------

def read_draft(draft_arg):
    """Return draft text. Reads stdin for None or '-'."""
    if draft_arg in (None, "-"):
        return sys.stdin.buffer.read().decode("utf-8")
    with open(draft_arg, "r", encoding="utf-8") as fh:
        return fh.read()


HEADING_RE = re.compile(r"^\s{0,3}#{1,6}(\s|$)")
FENCE_RE = re.compile(r"^\s{0,3}(" + BT + r"{3,}|~{3,})")
HR_RE = re.compile(r"^\s*([-*_=])(\s*\1){2,}\s*$")
LIST_MARKER_RE = re.compile(r"^\s*(?:[-*+]|\d+[.)])\s+")
QUOTE_RE = re.compile(r"^\s*>\s?")

NUMBER_RE = re.compile(r"(?<![\w.])\d")
DATE_WORD_RE = re.compile(
    r"\b(?:January|February|March|April|May|June|July|August|September|"
    r"October|November|December)\b"
)
ASSERTION_RE = re.compile(
    r"\b(?:equals?|equal to|is|are|was|were|has|have|had|reached|reaches|"
    r"proved|proven|proves|verified|verifies|confirmed|measured|measures|"
    r"contains?|totals?|amounts? to|exceeds?|remains?|became|becomes)\b",
    re.IGNORECASE,
)

ABBREV = ("e.g.", "i.e.", "etc.", "vs.", "cf.", "Dr.", "Mr.", "Ms.", "No.", "Fig.", "Eq.")
SENT_END_RE = re.compile(r"([.!?;])\s+(?=[\"'(\[A-Z0-9])")


def _sentences(line):
    protected = line
    for ab in ABBREV:
        protected = protected.replace(ab, ab.replace(".", "\x00"))
    parts = []
    start = 0
    for m in SENT_END_RE.finditer(protected):
        parts.append(protected[start:m.end(1)])
        start = m.end()
    parts.append(protected[start:])
    return [p.replace("\x00", ".").strip() for p in parts if p.strip()]


def is_claim(sentence):
    words = re.findall(r"[A-Za-z0-9]+", sentence)
    if len(words) < 3:
        return False
    if NUMBER_RE.search(sentence) or DATE_WORD_RE.search(sentence):
        return True
    return bool(ASSERTION_RE.search(sentence))


def extract_claims(text):
    """Return a list of {line, text}. Skips headings, blank lines, and code fences."""
    claims = []
    in_fence = False
    fence_char = None
    for lineno, raw in enumerate(text.splitlines(), 1):
        fence = FENCE_RE.match(raw)
        if fence:
            ch = fence.group(1)[0]
            if not in_fence:
                in_fence, fence_char = True, ch
            elif ch == fence_char:
                in_fence, fence_char = False, None
            continue
        if in_fence:
            continue
        if not raw.strip():
            continue
        if HEADING_RE.match(raw) or HR_RE.match(raw):
            continue
        s = raw.strip()
        if s.startswith("<!--") and s.endswith("-->"):
            continue
        body = raw
        while QUOTE_RE.match(body):
            body = QUOTE_RE.sub("", body, count=1)
        body = LIST_MARKER_RE.sub("", body).strip()
        # Inline code spans are not prose claims; drop them.
        body = re.sub(BT + r"[^" + BT + r"]*" + BT, " ", body)
        for sent in _sentences(body):
            if is_claim(sent):
                claims.append({"line": lineno, "text": sent})
    return claims


# ---------------------------------------------------------------------------
# Matching
# ---------------------------------------------------------------------------

STOPWORDS = set("""
a an the and or but if then than of to in on at by for from with without into
onto over under about as is are was were be been being am it its this that
these those there here which who whom whose what when where why how
has have had do does did done can could may might shall should will would
must not no nor never none also very just only so such each every any all
both either neither more most less least much many some other another same
per via up down out off again further once own too
equals equal reached reaches proved proven proves verified verifies
""".split())

NEGATION_WORDS = {
    "not", "never", "none", "neither", "nor", "cannot", "without",
    "fails", "fail", "failed", "false", "untrue", "incorrect", "isn't",
    "aren't", "wasn't", "weren't", "doesn't", "don't", "didn't", "hasn't",
    "haven't", "hadn't", "won't", "can't", "couldn't", "no",
}

WORD_RE = re.compile(r"[A-Za-z][A-Za-z'\-]*")
NUM_TOKEN_RE = re.compile(r"(?<![\w.])\d+(?:,\d{3})*(?:\.\d+)?|(?<![\w.])\.\d+")


def _stem(word):
    w = word.lower().strip("'-")
    if len(w) > 4 and w.endswith("ies"):
        return w[:-3] + "y"
    if len(w) > 4 and w.endswith("es") and not w.endswith("ses"):
        return w[:-2]
    if len(w) > 3 and w.endswith("s") and not w.endswith("ss"):
        return w[:-1]
    return w


def subject_terms(text):
    terms = set()
    for w in WORD_RE.findall(text.replace("\u2019", "'")):
        lw = w.lower()
        if lw in STOPWORDS or lw in NEGATION_WORDS:
            continue
        stem = _stem(lw)
        if len(stem) < 2 or stem in STOPWORDS:
            continue
        terms.add(stem)
    return terms


def numeric_values(text):
    vals = set()
    t = text.replace("\u2212", "-")
    for m in NUM_TOKEN_RE.finditer(t):
        tok = m.group(0).replace(",", "")
        try:
            vals.add(round(float(tok), 9))
        except ValueError:
            continue
    return vals


def polarity_negated(text):
    words = [w.lower() for w in WORD_RE.findall(text.replace("\u2019", "'"))]
    return sum(1 for w in words if w in NEGATION_WORDS) % 2 == 1


def _fmt_num(v):
    if float(v).is_integer():
        return str(int(v))
    return "%g" % v


def _nums(vals):
    return ", ".join(_fmt_num(v) for v in sorted(vals))


def compare_claim(claim_text, entries):
    """Return (label, entry_or_None, reason)."""
    dterms = subject_terms(claim_text)
    best = None
    for entry in entries:
        rterms = subject_terms(entry["claim"])
        if not dterms or not rterms:
            continue
        shared = dterms & rterms
        if not shared:
            continue
        smaller = min(len(dterms), len(rterms))
        enough = len(shared) >= 2 or (smaller == 1 and len(shared) == 1)
        coverage = max(len(shared) / len(dterms), len(shared) / len(rterms))
        if not enough or coverage < 0.5:
            continue
        overlap = len(shared) / len(dterms | rterms)
        score = (round(overlap, 6), len(shared))
        if best is None or score > best[0]:
            best = (score, entry)

    if best is None:
        return "unsourced", None, "no registry entry shares the subject terms"

    entry = best[1]
    dnums = numeric_values(claim_text)
    rnums = numeric_values(entry["claim"])

    if polarity_negated(claim_text) != polarity_negated(entry["claim"]):
        return "contradicted", entry, "polarity conflict: negation differs from the registry claim"

    if dnums and rnums:
        draft_extra = dnums - rnums
        reg_extra = rnums - dnums
        if draft_extra and reg_extra:
            return ("contradicted", entry,
                    "numeric conflict: draft has %s, registry has %s" % (_nums(draft_extra), _nums(reg_extra)))
        if reg_extra and not draft_extra:
            return ("contradicted", entry,
                    "value missing: registry states %s, not present in the draft claim" % _nums(reg_extra))
    elif rnums and not dnums:
        return ("contradicted", entry,
                "value missing: registry states %s, but the draft claim gives no value" % _nums(rnums))
    return "sourced", entry, "subject terms match and numeric/factual values are consistent"


def analyze(draft_text, entries):
    results = []
    for c in extract_claims(draft_text):
        label, entry, reason = compare_claim(c["text"], entries)
        results.append({
            "line": c["line"],
            "draft_claim": c["text"],
            "label": label,
            "reason": reason,
            "match": None if entry is None else {
                "source_name": entry["source_name"],
                "url": entry["url"],
                "date": entry["date"],
                "claim": entry["claim"],
            },
        })
    return results


def summarize(results):
    counts = {k: 0 for k in LABELS}
    for r in results:
        counts[r["label"]] += 1
    counts["total"] = len(results)
    return counts


# ---------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------

def _wrap(text, width):
    lines = []
    for para in text.split("\n"):
        lines.extend(textwrap.wrap(para, width=width, break_long_words=True,
                                   break_on_hyphens=False) or [""])
    return lines


def render_table(results, width=None):
    if width is None:
        width = shutil.get_terminal_size((120, 24)).columns
    width = max(72, int(width))
    label_w = 12
    rest = width - label_w - 10
    left_w = rest // 2
    right_w = rest - left_w

    def border(a, b, c):
        return a + "-" * (left_w + 2) + b + "-" * (label_w + 2) + b + "-" * (right_w + 2) + c

    out = [border("+", "+", "+"),
           "| %-*s | %-*s | %-*s |" % (left_w, "Draft claim", label_w, "Label", right_w, "Local registry match"),
           border("+", "+", "+")]
    if not results:
        out.append("| %-*s |" % (width - 4, "No numeric or factual claims extracted."))
        out.append("+" + "-" * (width - 2) + "+")
    for r in results:
        left = _wrap("(line %d) %s" % (r["line"], r["draft_claim"]), left_w)
        label = _wrap(r["label"].upper(), label_w)
        if r["match"] is None:
            right_text = "(no local source entry)"
        else:
            m = r["match"]
            right_text = "%s\nSource: %s\nDate: %s\nURL: %s" % (
                m["claim"], m["source_name"] or "(unnamed)",
                m["date"] or "(no date)", m["url"] or "(no URL)")
            if r["label"] == "contradicted":
                right_text += "\nNote: " + r["reason"]
        right = _wrap(right_text, right_w)
        for i in range(max(len(left), len(label), len(right))):
            out.append("| %-*s | %-*s | %-*s |" % (
                left_w, left[i] if i < len(left) else "",
                label_w, label[i] if i < len(label) else "",
                right_w, right[i] if i < len(right) else ""))
        out.append(border("+", "+", "+"))
    c = summarize(results)
    out.append("Summary: %d claim(s) | sourced: %d | unsourced: %d | contradicted: %d"
               % (c["total"], c["sourced"], c["unsourced"], c["contradicted"]))
    out.append("Labels are advisory: the author reviews the evidence side by side and decides.")
    return "\n".join(out)


def render_json(results, registry_path, backend, draft_name):
    return json.dumps({
        "tool": "truth-gate-comparator",
        "version": VERSION,
        "draft": draft_name,
        "registry": registry_path,
        "registry_backend": backend,
        "claims": results,
        "summary": summarize(results),
    }, indent=2, ensure_ascii=False)


# ---------------------------------------------------------------------------
# Annotation (non-destructive)
# ---------------------------------------------------------------------------

def marker_for(result):
    m = result["match"]
    name = (m["source_name"] or "unnamed source") if m else "unnamed source"
    if result["label"] == "sourced":
        date = (m["date"] or "no date") if m else "no date"
        return "<!-- [TG:SOURCED | %s, %s] -->" % (name, date)
    if result["label"] == "contradicted":
        claim = (m["claim"] if m else "").replace("--", "- -")
        return "<!-- [TG:CONTRADICTED | %s: %s] -->" % (name, claim)
    return "<!-- [TG:UNSOURCED] -->"


def annotate(draft_text, results):
    """Return a copy of the draft with inline markers appended to each claim line."""
    by_line = {}
    for r in results:
        by_line.setdefault(r["line"], []).append(marker_for(r))
    out = []
    for lineno, raw in enumerate(draft_text.splitlines(keepends=True), 1):
        if lineno in by_line:
            body, nl = raw, ""
            if body.endswith("\r\n"):
                body, nl = body[:-2], "\r\n"
            elif body.endswith("\n"):
                body, nl = body[:-1], "\n"
            out.append(body + " " + " ".join(by_line[lineno]) + nl)
        else:
            out.append(raw)
    return "".join(out)


def _same_file(a, b):
    if not a or not b:
        return False
    if os.path.realpath(os.path.abspath(a)) == os.path.realpath(os.path.abspath(b)):
        return True
    try:
        return os.path.exists(a) and os.path.exists(b) and os.path.samefile(a, b)
    except OSError:
        return False


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def build_parser():
    p = argparse.ArgumentParser(
        prog="truth_gate_compare.py",
        description=("Offline local Truth Gate comparator: label draft claims as sourced, "
                     "unsourced, or contradicted against a local JSON/YAML source registry."),
    )
    p.add_argument("draft_pos", nargs="?", metavar="DRAFT",
                   help="draft file path, or '-' for stdin (default: stdin when piped)")
    p.add_argument("--draft", dest="draft_opt", metavar="PATH",
                   help="draft file path, or '-' for stdin")
    p.add_argument("--registry", "-r", required=True, metavar="PATH",
                   help="local source registry (.json, .yaml, or .yml)")
    p.add_argument("--annotate-out", metavar="PATH",
                   help="write an annotated COPY of the draft here (never the draft itself)")
    p.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    p.add_argument("--width", type=int, default=None, help="table width in columns")
    p.add_argument("--version", action="version", version="%(prog)s " + VERSION)
    return p


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.draft_pos and args.draft_opt and args.draft_pos != args.draft_opt:
        parser.error("draft given both positionally and via --draft with different paths")
    draft_arg = args.draft_opt or args.draft_pos
    if draft_arg is None:
        if sys.stdin is None or sys.stdin.isatty():
            parser.error("no draft given: pass a file path, --draft PATH, '-', or pipe stdin")
        draft_arg = "-"
    draft_path = None if draft_arg == "-" else draft_arg

    if args.annotate_out:
        if draft_path is not None and _same_file(args.annotate_out, draft_path):
            print("error: --annotate-out resolves to the draft file itself; "
                  "refusing to modify the original draft", file=sys.stderr)
            return 2
        if _same_file(args.annotate_out, args.registry):
            print("error: --annotate-out resolves to the registry file; refusing to overwrite it",
                  file=sys.stderr)
            return 2

    try:
        draft_text = read_draft(draft_arg)
    except OSError as exc:
        print("error: cannot read draft %s: %s" % (draft_arg, exc.strerror), file=sys.stderr)
        return 2
    except UnicodeDecodeError:
        print("error: draft is not valid UTF-8 text", file=sys.stderr)
        return 2

    try:
        entries, backend = load_registry(args.registry)
    except RegistryError as exc:
        print("error: %s" % exc, file=sys.stderr)
        return 2

    results = analyze(draft_text, entries)

    if args.annotate_out:
        try:
            with open(args.annotate_out, "w", encoding="utf-8", newline="") as fh:
                fh.write(annotate(draft_text, results))
        except OSError as exc:
            print("error: cannot write %s: %s" % (args.annotate_out, exc.strerror), file=sys.stderr)
            return 2

    if args.json:
        print(render_json(results, args.registry, backend, draft_path or "<stdin>"))
    else:
        print(render_table(results, args.width))
        if args.annotate_out:
            print("Annotated copy written to: %s (original draft unchanged)" % args.annotate_out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
