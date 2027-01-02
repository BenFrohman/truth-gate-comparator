# Local Truth Gate Comparator

[![Zenodo Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25729690.svg)](https://doi.org/10.5281/zenodo.25729690) [![Paper DOI](https://img.shields.io/badge/Paper%20DOI-pending%20Depositor%20v2-lightgrey)](paper/truth-gate-comparator-paper.pdf)

A standalone, console-first Python 3 script that checks a draft against a **local** source registry and shows, side by side, which claims are backed by that registry, which are not, and which are in tension with it.

It runs offline. It makes no network calls, has no GitHub dependency, and uses only the Python standard library. YAML registries are read with PyYAML when it is installed, and otherwise with a built-in minimal YAML parser, so YAML never requires a download.

## Quickstart

```bash
# Draft from a file, registry in YAML
./truth_gate_compare.py examples/sample_draft.md --registry examples/registry.yaml

# Same thing with --draft, registry in JSON
./truth_gate_compare.py --draft examples/sample_draft.md --registry examples/registry.json

# Draft from stdin
cat examples/sample_draft.md | ./truth_gate_compare.py --registry examples/registry.json
./truth_gate_compare.py - --registry examples/registry.yaml < examples/sample_draft.md

# Machine-readable output
./truth_gate_compare.py examples/sample_draft.md --registry examples/registry.json --json

# Annotated copy for paper review (the original draft is never modified)
./truth_gate_compare.py examples/sample_draft.md --registry examples/registry.yaml --annotate-out draft-annotated.md
```

`--annotate-out` refuses to run if the output path resolves to the draft itself (including through a symlink) or to the registry file.

## Registry format

A JSON or YAML list of entries, or a mapping with a `sources` (or `entries`, `registry`, `claims`) list. Each entry has:

| Field | Meaning |
| --- | --- |
| `source_name` (or `source`, `name`) | Name of the source |
| `url` | Where the source can be found (recorded only; never fetched) |
| `date` | Date of the source |
| `claim` | The statement the source supports |

The built-in YAML parser handles lists of mappings, plain and quoted scalars, and comments. For block scalars or flow collections, use JSON or install PyYAML.

## The three labels

- **sourced**: the draft claim matches a registry entry on its key subject terms, and its numeric or factual values are consistent with that entry, with no conflicting numbers and no polarity conflict.
- **contradicted**: the draft claim matches a registry entry on the same subject, but a numeric value conflicts (for example 90 versus 100), a value stated by the registry is missing from the draft, or the polarity is reversed (for example "is not" against an affirmative registry claim).
- **unsourced**: no entry in the local registry matches the subject of the draft claim. Unsourced does not mean false. It means this local registry does not back it.

Claims are sentences or clauses that contain numbers, percentages, measurements, dates, counts, or ratios, or that make an explicit factual assertion (words such as "equals", "is", "has", "reached", "proved", "verified"). Headings, blank lines, and fenced code blocks are skipped.

The matching is lexical and heuristic. It is a reading aid, not a verdict.

## Free-will-preserving intent

The comparator surfaces what is backed, unbacked, or in tension with **your own** local source registry, so you can see the evidence side by side and decide for yourself. It never silently rewrites, censors, or blocks what you wrote. Annotation writes markers into a separate copy, and the original draft stays byte-for-byte unchanged. The labels are advisory; the author keeps the final say.

Annotation markers look like:

```html
<!-- [TG:SOURCED | Source Name, 2026-12-28] -->
<!-- [TG:UNSOURCED] -->
<!-- [TG:CONTRADICTED | Source Name: registry claim] -->
```

## Tests

```bash
python3 -m unittest discover -s tests -v
```

## Lean 4 model

`lean/` contains a Lean 4.26.0 model (pure Lean, no Mathlib) of the comparator's core logic: claim extraction from lines, source matching by shared-token overlap, the three-way labeling, and non-destructive annotation. It proves label soundness (`label_sourced_sound`, `label_contradicted_sound`, `label_unsourced_sound`), the converses, and `annotate_preserves_original`, and checks the sample draft results (2 sourced, 1 unsourced, 2 contradicted) by `decide`.

The Lean model is a simplified, hand-written mirror of `truth_gate_compare.py`, not a verified extraction of the Python code. `lean/Semantics.lean` lists the simplifications. See `lean/README.md`.

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

## License

Apache-2.0. See `LICENSE` and `NOTICE`.

## Paper and Certificate

- **Full Paper (LaTeX + Lean 4):** [`paper/truth-gate-comparator-paper.pdf`](paper/truth-gate-comparator-paper.pdf)
- **Pure Lean 4 Source & CI Certificate:** [`paper/truth-gate-comparator-lean-certificate.pdf`](paper/truth-gate-comparator-lean-certificate.pdf)
- **Signed Manifest:** [`paper/SHA256SUMS`](paper/SHA256SUMS) and [`paper/SHA256SUMS.sig`](paper/SHA256SUMS.sig) (see [`paper/VERIFY_SIGNATURE.md`](paper/VERIFY_SIGNATURE.md))
- **Zenodo Concept DOI:** [10.5281/zenodo.25729690](https://doi.org/10.5281/zenodo.25729690) (new paper version pending Zenodo Depositor publication).
- **License:** Paper licensed under CC BY 4.0 (© 2027 Benjamin Stanley Frohman); code licensed under Apache-2.0. Grok AI helped with scaffolding, not as a co-author.
