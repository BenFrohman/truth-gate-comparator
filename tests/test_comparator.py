#!/usr/bin/env python3
"""Tests for the local Truth Gate comparator (offline, standard library only)."""

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "truth_gate_compare.py")
EX = os.path.join(ROOT, "examples")
DRAFT = os.path.join(EX, "sample_draft.md")
REG_YAML = os.path.join(EX, "registry.yaml")
REG_JSON = os.path.join(EX, "registry.json")

sys.path.insert(0, ROOT)
import truth_gate_compare as tg  # noqa: E402


def run(args, stdin=None, env=None):
    e = dict(os.environ)
    if env:
        e.update(env)
    return subprocess.run([sys.executable, SCRIPT] + args, input=stdin,
                          capture_output=True, text=True, env=e, cwd=ROOT)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def labels_by_line(payload):
    return {c["line"]: c["label"] for c in payload["claims"]}


class ComparatorTests(unittest.TestCase):
    def test_file_input_positional_and_option(self):
        for args in ([DRAFT], ["--draft", DRAFT]):
            p = run(args + ["--registry", REG_YAML, "--json"])
            self.assertEqual(p.returncode, 0, p.stderr)
            data = json.loads(p.stdout)
            self.assertEqual(data["draft"], DRAFT)
            self.assertGreaterEqual(data["summary"]["total"], 3)

    def test_stdin_dash_and_piped(self):
        with open(DRAFT, encoding="utf-8") as fh:
            text = fh.read()
        for args in (["-", "--registry", REG_JSON, "--json"], ["--registry", REG_JSON, "--json"]):
            p = run(args, stdin=text)
            self.assertEqual(p.returncode, 0, p.stderr)
            data = json.loads(p.stdout)
            self.assertEqual(data["draft"], "<stdin>")
            self.assertEqual(labels_by_line(data)[3], "sourced")

    def test_json_registry(self):
        entries, backend = tg.load_registry(REG_JSON)
        self.assertEqual(backend, "json")
        self.assertEqual(len(entries), 4)
        self.assertEqual(entries[0]["source_name"], "NASA Moon Fact Sheet")

    def test_yaml_registry_pyyaml_and_builtin_fallback(self):
        entries_builtin, backend = tg.load_registry(REG_YAML)
        self.assertIn(backend, ("pyyaml", "builtin-yaml"))
        p = run([DRAFT, "--registry", REG_YAML, "--json"], env={"TRUTH_GATE_NO_PYYAML": "1"})
        self.assertEqual(p.returncode, 0, p.stderr)
        data = json.loads(p.stdout)
        self.assertEqual(data["registry_backend"], "builtin-yaml")
        p2 = run([DRAFT, "--registry", REG_YAML, "--json"])
        self.assertEqual(json.loads(p2.stdout)["claims"], data["claims"])
        with open(REG_YAML, encoding="utf-8") as fh:
            fallback = tg.parse_minimal_yaml(fh.read())
        norm = tg._normalize_entries(fallback, REG_YAML)
        self.assertEqual([e["claim"] for e in norm], [e["claim"] for e in entries_builtin])
        self.assertEqual([e["date"] for e in norm], [e["date"] for e in entries_builtin])

    def test_yaml_field_aliases_and_top_level_list(self):
        text = (
            "- source: Alias Source\n"
            "  url: https://example.org/a\n"
            "  date: 2020-01-01\n"
            "  claim: 'The sample widget weighs 5 kg.'  # comment\n"
            "- name: Second Source\n"
            "  url: https://example.org/b\n"
            "  date: 2021-02-02\n"
            "  claim: \"The sample gadget holds 8 litres.\"\n"
        )
        norm = tg._normalize_entries(tg.parse_minimal_yaml(text), "inline")
        self.assertEqual(norm[0]["source_name"], "Alias Source")
        self.assertEqual(norm[0]["claim"], "The sample widget weighs 5 kg.")
        self.assertEqual(norm[1]["source_name"], "Second Source")
        self.assertEqual(norm[1]["claim"], "The sample gadget holds 8 litres.")

    def test_three_labels(self):
        p = run([DRAFT, "--registry", REG_JSON, "--json"])
        self.assertEqual(p.returncode, 0, p.stderr)
        data = json.loads(p.stdout)
        labels = labels_by_line(data)
        self.assertEqual(labels[3], "sourced")        # Moon distance 384400 km
        self.assertEqual(labels[5], "contradicted")   # boiling point 90 vs 100
        self.assertEqual(labels[7], "unsourced")      # Olympus Mons, not in registry
        self.assertEqual(labels[9], "contradicted")   # negated speed of light
        self.assertEqual(labels[11], "sourced")       # 71 percent water
        self.assertNotIn(16, labels)                  # code fence skipped
        s = data["summary"]
        self.assertGreaterEqual(s["sourced"], 1)
        self.assertGreaterEqual(s["unsourced"], 1)
        self.assertGreaterEqual(s["contradicted"], 1)
        self.assertEqual(s["total"], s["sourced"] + s["unsourced"] + s["contradicted"])

    def test_extraction_skips_headings_blanks_and_fences(self):
        fence = chr(96) * 3
        text = "# Heading 42\n\n" + fence + "\nx = 99\n" + fence + "\n\nThe bridge is 300 m long.\n"
        claims = tg.extract_claims(text)
        self.assertEqual([c["line"] for c in claims], [7])

    def test_side_by_side_rendering(self):
        p = run([DRAFT, "--registry", REG_YAML, "--width", "120"])
        self.assertEqual(p.returncode, 0, p.stderr)
        out = p.stdout
        header = [ln for ln in out.splitlines() if "Draft claim" in ln][0]
        self.assertLess(header.index("Draft claim"), header.index("Label"))
        self.assertLess(header.index("Label"), header.index("Local registry match"))
        for lab in ("SOURCED", "UNSOURCED", "CONTRADICTED"):
            self.assertIn(lab, out)
        self.assertIn("(line 3)", out)
        self.assertIn("NASA Moon Fact Sheet", out)
        self.assertIn("(no local source entry)", out)
        self.assertRegex(out, r"Summary: \d+ claim\(s\) \| sourced: \d+ \| unsourced: \d+ \| contradicted: \d+")

    def test_annotation_is_non_destructive(self):
        before = sha(DRAFT)
        with tempfile.TemporaryDirectory() as td:
            out = os.path.join(td, "annotated.md")
            p = run([DRAFT, "--registry", REG_YAML, "--annotate-out", out])
            self.assertEqual(p.returncode, 0, p.stderr)
            with open(out, encoding="utf-8") as fh:
                annotated = fh.read()
        with open(DRAFT, encoding="utf-8") as fh:
            original = fh.read().splitlines()
        self.assertEqual(sha(DRAFT), before)
        self.assertIn("<!-- [TG:SOURCED | NASA Moon Fact Sheet, 2024-01-15] -->", annotated)
        self.assertIn("<!-- [TG:UNSOURCED] -->", annotated)
        self.assertIn("<!-- [TG:CONTRADICTED | NIST Chemistry WebBook: The boiling point of water", annotated)
        ann_lines = annotated.splitlines()
        self.assertEqual(len(ann_lines), len(original))
        for o, a in zip(original, ann_lines):
            self.assertTrue(a.startswith(o))

    def test_annotation_refuses_to_overwrite_original(self):
        before = sha(DRAFT)
        with tempfile.TemporaryDirectory() as td:
            copy = os.path.join(td, "draft.md")
            with open(DRAFT, "rb") as src, open(copy, "wb") as dst:
                dst.write(src.read())
            link = os.path.join(td, "link.md")
            os.symlink(copy, link)
            for target in (copy, os.path.join(td, ".", "draft.md"), link):
                p = run(["--draft", copy, "--registry", REG_JSON, "--annotate-out", target])
                self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
                self.assertIn("refusing", p.stderr)
            self.assertEqual(sha(copy), before)
        p = run([DRAFT, "--registry", REG_JSON, "--annotate-out", DRAFT])
        self.assertEqual(p.returncode, 2)
        self.assertEqual(sha(DRAFT), before)

    def test_zero_network_offline(self):
        with open(SCRIPT, encoding="utf-8") as fh:
            src = fh.read()
        tree = ast.parse(src)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        banned = {"socket", "http", "urllib", "urllib3", "requests", "ftplib",
                  "smtplib", "asyncio", "ssl", "xmlrpc", "subprocess"}
        self.assertFalse(imported & banned, imported & banned)
        p = run([DRAFT, "--registry", REG_YAML, "--json"],
                env={"http_proxy": "http://127.0.0.1:9", "https_proxy": "http://127.0.0.1:9",
                     "HTTP_PROXY": "http://127.0.0.1:9", "HTTPS_PROXY": "http://127.0.0.1:9"})
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(json.loads(p.stdout)["summary"]["sourced"], 2)


if __name__ == "__main__":
    unittest.main()
