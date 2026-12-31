-- Copyright 2026 Benjamin Stanley Frohman
-- SPDX-License-Identifier: Apache-2.0

import Examples

/-!
# Semantics: intended correspondence for the comparator model

## Scope note (read first)

The Lean development in this folder is a **simplified, hand-written mirror**
of the Python program `truth_gate_compare.py`. It is **not** a verified
extraction of the Python code, and no theorem here proves anything about the
behaviour of the Python interpreter or of `truth_gate_compare.py` itself.
The theorems prove properties of the Lean functions `TruthGate.label`,
`TruthGate.extractClaims`, and `TruthGate.annotate` only.

Known simplifications relative to the Python script:

1. Lines arrive already tokenized, with heading, fence, and "has a number"
   flags set by hand. The Lean model does not tokenize text, lowercase,
   remove stop words, or stem.
2. Extraction keeps only lines that contain a number. The Python extractor
   also keeps number-free sentences that contain an assertion verb such as
   "is", "has", "proved", or "verified", and it splits lines into sentences.
3. Each claim carries at most one numeric figure (`Option Nat`). The Python
   script compares *sets* of all numbers in the sentence. The two agree when
   each side has at most one number; with several numbers they can differ.
   Figures are natural numbers, so decimals are not modeled.
4. Polarity is a Boolean given as input. The Python script computes it by
   counting negation words modulo two.
5. The contradicted marker stores the registry entry's tokens joined by
   spaces, not the registry claim's original text.
6. Annotation is modeled as a pair (original line, optional marker). The
   Python tool appends the marker as an HTML comment at the end of the line.
   `annotate_preserves_original` shows that dropping the marker part gives
   back the original lines; it does not reason about string concatenation.
7. Matching uses the same shared-token threshold and the same best-overlap
   choice as `compare_claim`, expressed over token lists with duplicates
   removed.

## Quoted description

Source: `README.md`, section "The three labels".
README sha256 at the time of writing:
`84ac867d8117f01621ef9665992fa3be2d8f2868bfe39e8e4a02100718307645`.
Python script sha256:
`7e816c29987a9094afa936e12f8ec1b8259135144c36c88ece99099d60265440`.

> - **sourced**: the draft claim matches a registry entry on its key subject
>   terms, and its numeric or factual values are consistent with that entry,
>   with no conflicting numbers and no polarity conflict.
> - **contradicted**: the draft claim matches a registry entry on the same
>   subject, but a numeric value conflicts (for example 90 versus 100), a
>   value stated by the registry is missing from the draft, or the polarity
>   is reversed (for example "is not" against an affirmative registry claim).
> - **unsourced**: no entry in the local registry matches the subject of the
>   draft claim. Unsourced does not mean false. It means this local registry
>   does not back it.

There is no separate paper. `paper_claim` below is a transcription of this
README description, written with its own predicates (`subjectMatch`,
`figureAgrees`, `samePolarity`, `describedLabel`) and without referring to
`label`, `bestMatch`, or `formal_claim`.

One reading note: the README says a sourced claim "matches a registry entry".
In the model, as in the Python script, the label is decided against the
single registry entry with the best subject overlap (earlier entries win
ties). `paper_claim` follows that reading. The soundness theorems
`label_sourced_sound` and `label_contradicted_sound` give the weaker
existential reading ("some registry entry ...").
-/

namespace TruthGate
namespace Semantics

/-- "matches a registry entry on its key subject terms": the shared subject
tokens pass the overlap threshold. -/
def subjectMatch (c : Claim) (e : Entry) : Bool :=
  let shared := (c.tokens.eraseDups.filter (fun t => e.tokens.eraseDups.contains t)).length
  let claimSize := c.tokens.eraseDups.length
  let entrySize := e.tokens.eraseDups.length
  decide (shared ≠ 0 ∧ (2 ≤ shared ∨ min claimSize entrySize = 1) ∧
    (claimSize ≤ 2 * shared ∨ entrySize ≤ 2 * shared))

/-- Does `e` have a strictly better subject overlap with `c` than `f`?
Larger Jaccard overlap first, then more shared tokens. -/
def betterOverlap (c : Claim) (e f : Entry) : Bool :=
  let s1 := (c.tokens.eraseDups.filter (fun t => e.tokens.eraseDups.contains t)).length
  let s2 := (c.tokens.eraseDups.filter (fun t => f.tokens.eraseDups.contains t)).length
  let u1 := (c.tokens.eraseDups ++ e.tokens.eraseDups).eraseDups.length
  let u2 := (c.tokens.eraseDups ++ f.tokens.eraseDups).eraseDups.length
  decide (s2 * u1 < s1 * u2) ||
    (!decide (s1 * u2 < s2 * u1) && decide (s2 < s1))

/-- "its numeric or factual values are consistent with that entry, with no
conflicting numbers": equal figures when both give one; inconsistent when the
registry gives a figure and the draft gives none; consistent when the
registry gives no figure. -/
def figureAgrees (c : Claim) (e : Entry) : Prop :=
  match c.figure, e.figure with
  | some a, some b => a = b
  | none, some _ => False
  | some _, none => True
  | none, none => True

instance (c : Claim) (e : Entry) : Decidable (figureAgrees c e) := by
  unfold figureAgrees
  cases c.figure <;> cases e.figure <;> infer_instance

/-- "no polarity conflict": the negation is not reversed. -/
def samePolarity (c : Claim) (e : Entry) : Prop := c.negated = e.negated

instance (c : Claim) (e : Entry) : Decidable (samePolarity c e) := by
  unfold samePolarity; infer_instance

/-- The registry entry the README description is checked against: scan the
registry from the start, keep an entry when it matches the subject, and
replace the kept entry only when a later one has a strictly better overlap. -/
def describedEntry (c : Claim) (r : Registry) : Option Entry :=
  r.foldl (fun kept e =>
    if subjectMatch c e then
      match kept with
      | none => some e
      | some k => if betterOverlap c e k then some e else some k
    else kept) none

/-- The label the README description assigns to a claim. -/
def describedLabel (c : Claim) (r : Registry) : Label :=
  match describedEntry c r with
  | none => .unsourced
  | some e =>
    if samePolarity c e ∧ figureAgrees c e then .sourced else .contradicted

/-- README "sourced", read against the best subject-overlap entry. -/
def paper_sourced (c : Claim) (r : Registry) : Prop :=
  ∃ e, describedEntry c r = some e ∧ subjectMatch c e = true ∧
    figureAgrees c e ∧ samePolarity c e

/-- README "contradicted": a numeric value conflicts, a registry value is
missing from the draft, or the polarity is reversed. -/
def paper_contradicted (c : Claim) (r : Registry) : Prop :=
  ∃ e, describedEntry c r = some e ∧ subjectMatch c e = true ∧
    (¬ figureAgrees c e ∨ ¬ samePolarity c e)

/-- README "unsourced": no entry in the local registry matches the subject. -/
def paper_unsourced (c : Claim) (r : Registry) : Prop :=
  ∀ e ∈ r, subjectMatch c e = false

/-- What the Lean development proves about its labeling function: each label
holds exactly under the model's own matching, figure, and polarity tests. -/
def formal_claim : Prop :=
  ∀ (c : Claim) (r : Registry),
    (label c r = .sourced ↔
      ∃ e, bestMatch c r = some e ∧ tokenMatch c e = true ∧
        figureConsistent c.figure e.figure = true ∧ polarityAgrees c e = true) ∧
    (label c r = .contradicted ↔
      ∃ e, bestMatch c r = some e ∧ tokenMatch c e = true ∧
        (figureConsistent c.figure e.figure = false ∨ polarityAgrees c e = false)) ∧
    (label c r = .unsourced ↔ ∀ e ∈ r, tokenMatch c e = false)

/-- The README description of the three labels, transcribed independently.
It does not mention `label`, `bestMatch`, or `formal_claim`. -/
def paper_claim : Prop :=
  ∀ (c : Claim) (r : Registry),
    (describedLabel c r = .sourced ↔ paper_sourced c r) ∧
    (describedLabel c r = .contradicted ↔ paper_contradicted c r) ∧
    (describedLabel c r = .unsourced ↔ paper_unsourced c r)

/-! ### Linking lemmas -/

theorem subjectMatch_eq (c : Claim) (e : Entry) : subjectMatch c e = tokenMatch c e := by
  unfold subjectMatch tokenMatch sharedCount tokenCount
  generalize (c.tokens.eraseDups.filter (fun t => e.tokens.eraseDups.contains t)).length = s
  generalize c.tokens.eraseDups.length = nc
  generalize e.tokens.eraseDups.length = ne
  by_cases h0 : s = 0
  · subst h0; simp
  · have hpos : 0 < s := Nat.pos_of_ne_zero h0
    simp only [h0, ne_eq, not_false_eq_true, decide_true, hpos, true_and, Bool.true_and]
    congr 1
    · by_cases h2 : 2 ≤ s
      · simp [h2]
      · have hs1 : s = 1 := by omega
        subst hs1
        simp

theorem betterOverlap_eq (c : Claim) (e f : Entry) : betterOverlap c e f = scoreGt c e f := rfl

theorem describedEntry_eq_foldl (c : Claim) :
    ∀ (r : Registry) (b : Option Entry),
      r.foldl (fun kept e =>
        if subjectMatch c e then
          match kept with
          | none => some e
          | some k => if betterOverlap c e k then some e else some k
        else kept) b = bestAux c b r := by
  intro r
  induction r with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    have hfun : (fun (kept : Option Entry) (e : Entry) =>
        if subjectMatch c e then
          match kept with
          | none => some e
          | some k => if betterOverlap c e k then some e else some k
        else kept) =
      (fun (kept : Option Entry) (e : Entry) =>
        if tokenMatch c e then
          match kept with
          | none => some e
          | some k => if scoreGt c e k then some e else some k
        else kept) := by
      funext kept e
      simp only [subjectMatch_eq, betterOverlap_eq]
    rw [List.foldl_cons, hfun]
    simp only [subjectMatch_eq]
    simp only [bestAux]
    simp only [betterOverlap_eq]
    have ih' : ∀ b, List.foldl (fun kept e =>
        if tokenMatch c e then
          match kept with
          | none => some e
          | some k => if scoreGt c e k then some e else some k
        else kept) b xs = bestAux c b xs := by
      intro b; rw [← hfun]; exact ih b
    cases b with
    | none =>
      by_cases hm : tokenMatch c x = true
      · simp only [hm, ↓reduceIte]; exact ih' (some x)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact ih' none
    | some k =>
      by_cases hm : tokenMatch c x = true
      · simp only [hm, ↓reduceIte]
        by_cases hs : scoreGt c x k = true
        · simp only [hs, ↓reduceIte]; exact ih' (some x)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ih' (some k)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact ih' (some k)

theorem describedEntry_eq (c : Claim) (r : Registry) : describedEntry c r = bestMatch c r :=
  describedEntry_eq_foldl c r none

theorem figureAgrees_iff (c : Claim) (e : Entry) :
    figureAgrees c e ↔ figureConsistent c.figure e.figure = true := by
  unfold figureAgrees figureConsistent
  cases c.figure <;> cases e.figure <;> simp

theorem samePolarity_iff (c : Claim) (e : Entry) :
    samePolarity c e ↔ polarityAgrees c e = true := by
  unfold samePolarity polarityAgrees
  simp

theorem describedEntry_match {c : Claim} {r : Registry} {e : Entry}
    (h : describedEntry c r = some e) : subjectMatch c e = true := by
  rw [subjectMatch_eq]
  rw [describedEntry_eq] at h
  exact (bestMatch_mem h).2

theorem describedLabel_sourced_iff (c : Claim) (r : Registry) :
    describedLabel c r = .sourced ↔ paper_sourced c r := by
  unfold describedLabel paper_sourced
  cases hd : describedEntry c r with
  | none => simp
  | some e =>
    simp only [Option.some.injEq, exists_eq_left']
    have hm := describedEntry_match hd
    by_cases hp : samePolarity c e <;> by_cases hf : figureAgrees c e <;> simp [hp, hf, hm]

theorem describedLabel_contradicted_iff (c : Claim) (r : Registry) :
    describedLabel c r = .contradicted ↔ paper_contradicted c r := by
  unfold describedLabel paper_contradicted
  cases hd : describedEntry c r with
  | none => simp
  | some e =>
    simp only [Option.some.injEq, exists_eq_left']
    have hm := describedEntry_match hd
    by_cases hp : samePolarity c e <;> by_cases hf : figureAgrees c e <;> simp [hp, hf, hm]

theorem describedEntry_none_iff (c : Claim) (r : Registry) :
    describedEntry c r = none ↔ ∀ e ∈ r, subjectMatch c e = false := by
  rw [describedEntry_eq]
  simp only [subjectMatch_eq]
  exact bestMatch_none_iff c r

theorem describedLabel_unsourced_iff (c : Claim) (r : Registry) :
    describedLabel c r = .unsourced ↔ paper_unsourced c r := by
  unfold describedLabel paper_unsourced
  cases hd : describedEntry c r with
  | none =>
    simp only [true_iff]
    exact (describedEntry_none_iff c r).mp hd
  | some e =>
    simp only
    constructor
    · intro h
      split at h <;> cases h
    · intro h
      have := (describedEntry_none_iff c r).mpr h
      rw [hd] at this
      cases this

/-- The model's labeling agrees with the label described by the README. -/
theorem label_eq_describedLabel (c : Claim) (r : Registry) :
    label c r = describedLabel c r := by
  unfold label describedLabel
  rw [describedEntry_eq]
  cases hb : bestMatch c r with
  | none => rfl
  | some e =>
    simp only [labelAgainst]
    by_cases hp : polarityAgrees c e = true
    · by_cases hf : figureConsistent c.figure e.figure = true
      · have hp' : samePolarity c e := (samePolarity_iff c e).mpr hp
        have hf' : figureAgrees c e := (figureAgrees_iff c e).mpr hf
        simp [hp, hf, hp', hf']
      · have hf' : ¬ figureAgrees c e := fun h => hf ((figureAgrees_iff c e).mp h)
        simp [hp, hf, hf']
    · have hp' : ¬ samePolarity c e := fun h => hp ((samePolarity_iff c e).mp h)
      simp [hp, hp']

/-- Transport the three label characterizations from the model's `label`
to the independently written `describedLabel`, using
`label_eq_describedLabel`. -/
theorem formal_to_paper (h : formal_claim) : paper_claim := by
  intro c r
  obtain ⟨hs, hc, hu⟩ := h c r
  have heq := label_eq_describedLabel c r
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq]
    exact hs.trans (by
      unfold paper_sourced
      rw [describedEntry_eq]
      constructor
      · rintro ⟨e, hb, hm, hf, hp⟩
        exact ⟨e, hb, by rw [subjectMatch_eq]; exact hm,
          (figureAgrees_iff c e).mpr hf, (samePolarity_iff c e).mpr hp⟩
      · rintro ⟨e, hb, hm, hf, hp⟩
        exact ⟨e, hb, by rw [← subjectMatch_eq]; exact hm,
          (figureAgrees_iff c e).mp hf, (samePolarity_iff c e).mp hp⟩)
  · rw [← heq]
    exact hc.trans (by
      unfold paper_contradicted
      rw [describedEntry_eq]
      constructor
      · rintro ⟨e, hb, hm, hd⟩
        refine ⟨e, hb, by rw [subjectMatch_eq]; exact hm, ?_⟩
        rcases hd with hd | hd
        · exact Or.inl (fun h => by rw [(figureAgrees_iff c e).mp h] at hd; cases hd)
        · exact Or.inr (fun h => by rw [(samePolarity_iff c e).mp h] at hd; cases hd)
      · rintro ⟨e, hb, hm, hd⟩
        refine ⟨e, hb, by rw [← subjectMatch_eq]; exact hm, ?_⟩
        rcases hd with hd | hd
        · exact Or.inl (Bool.eq_false_iff.mpr (fun h => hd ((figureAgrees_iff c e).mpr h)))
        · exact Or.inr (Bool.eq_false_iff.mpr (fun h => hd ((samePolarity_iff c e).mpr h))))
  · rw [← heq]
    exact hu.trans (by simp only [paper_unsourced, subjectMatch_eq])

/-- Transport the README transcription back to the model's labeling. -/
theorem paper_to_formal (h : paper_claim) : formal_claim := by
  intro c r
  obtain ⟨hs, hc, hu⟩ := h c r
  have heq := label_eq_describedLabel c r
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    refine hs.trans ?_
    unfold paper_sourced
    rw [describedEntry_eq]
    constructor
    · rintro ⟨e, hb, hm, hf, hp⟩
      exact ⟨e, hb, by rw [← subjectMatch_eq]; exact hm,
        (figureAgrees_iff c e).mp hf, (samePolarity_iff c e).mp hp⟩
    · rintro ⟨e, hb, hm, hf, hp⟩
      exact ⟨e, hb, by rw [subjectMatch_eq]; exact hm,
        (figureAgrees_iff c e).mpr hf, (samePolarity_iff c e).mpr hp⟩
  · rw [heq]
    refine hc.trans ?_
    unfold paper_contradicted
    rw [describedEntry_eq]
    constructor
    · rintro ⟨e, hb, hm, hd⟩
      refine ⟨e, hb, by rw [← subjectMatch_eq]; exact hm, ?_⟩
      rcases hd with hd | hd
      · exact Or.inl (Bool.eq_false_iff.mpr (fun h => hd ((figureAgrees_iff c e).mpr h)))
      · exact Or.inr (Bool.eq_false_iff.mpr (fun h => hd ((samePolarity_iff c e).mpr h)))
    · rintro ⟨e, hb, hm, hd⟩
      refine ⟨e, hb, by rw [subjectMatch_eq]; exact hm, ?_⟩
      rcases hd with hd | hd
      · exact Or.inl (fun h => by rw [(figureAgrees_iff c e).mp h] at hd; cases hd)
      · exact Or.inr (fun h => by rw [(samePolarity_iff c e).mp h] at hd; cases hd)
  · rw [heq]
    exact hu.trans (by simp only [paper_unsourced, subjectMatch_eq])

/-- The formal labeling statements correspond to the README transcription.
Both directions transport along `label_eq_describedLabel`; neither side is
assumed, and the proof is not `Iff.rfl`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim :=
  ⟨formal_to_paper, paper_to_formal⟩

end Semantics
end TruthGate
