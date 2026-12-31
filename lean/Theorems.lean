-- Copyright 2026 Benjamin Stanley Frohman
-- SPDX-License-Identifier: Apache-2.0

import TruthGateComparator

/-!
# Soundness, completeness, and example checks for the comparator model.
-/

namespace TruthGate

/-! ## Best match is a matching registry entry, or nothing exactly when none tokenMatch -/

theorem bestAux_mem (c : Claim) :
    ∀ (r : Registry) (best : Option Entry),
      (∀ b, best = some b → tokenMatch c b = true) →
      ∀ e, bestAux c best r = some e →
        tokenMatch c e = true ∧ (e ∈ r ∨ best = some e) := by
  intro r
  induction r with
  | nil =>
    intro best hb e he
    simp only [bestAux] at he
    exact ⟨hb e he, Or.inr he⟩
  | cons x xs ih =>
    intro best hb e he
    simp only [bestAux] at he
    by_cases hm : tokenMatch c x = true
    · simp only [hm, ↓reduceIte] at he
      cases best with
      | none =>
        obtain ⟨hmm, hor⟩ := ih (some x) (by intro b hb'; cases hb'; exact hm) e he
        refine ⟨hmm, ?_⟩
        rcases hor with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · cases h1; exact Or.inl List.mem_cons_self
      | some b =>
        by_cases hs : scoreGt c x b = true
        · simp only [hs, ↓reduceIte] at he
          obtain ⟨hmm, hor⟩ := ih (some x) (by intro b' hb'; cases hb'; exact hm) e he
          refine ⟨hmm, ?_⟩
          rcases hor with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · cases h1; exact Or.inl List.mem_cons_self
        · simp only [hs] at he
          obtain ⟨hmm, hor⟩ := ih (some b) (by intro b' hb'; cases hb'; exact hb b rfl) e he
          refine ⟨hmm, ?_⟩
          rcases hor with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h1
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at he
      obtain ⟨hmm, hor⟩ := ih best hb e he
      refine ⟨hmm, ?_⟩
      rcases hor with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h1

theorem bestAux_none (c : Claim) :
    ∀ (r : Registry) (best : Option Entry),
      bestAux c best r = none → best = none ∧ ∀ e ∈ r, tokenMatch c e = false := by
  intro r
  induction r with
  | nil =>
    intro best h
    simp only [bestAux] at h
    exact ⟨h, by intro e he; cases he⟩
  | cons x xs ih =>
    intro best h
    simp only [bestAux] at h
    by_cases hm : tokenMatch c x = true
    · simp only [hm, ↓reduceIte] at h
      cases best with
      | none =>
        have := (ih (some x) h).1
        cases this
      | some b =>
        by_cases hs : scoreGt c x b = true
        · simp only [hs, ↓reduceIte] at h
          have := (ih (some x) h).1
          cases this
        · simp only [hs] at h
          have := (ih (some b) h).1
          cases this
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hb, hall⟩ := ih best h
      refine ⟨hb, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simpa using hm
      · exact hall e he'

theorem bestMatch_mem {c : Claim} {r : Registry} {e : Entry}
    (h : bestMatch c r = some e) : e ∈ r ∧ tokenMatch c e = true :=
  by
  obtain ⟨hmm, hor⟩ := bestAux_mem c r none (by intro b hb; cases hb) e h
  rcases hor with h1 | h1
  · exact ⟨h1, hmm⟩
  · cases h1

theorem bestMatch_none_iff (c : Claim) (r : Registry) :
    bestMatch c r = none ↔ ∀ e ∈ r, tokenMatch c e = false := by
  constructor
  · intro h
    exact (bestAux_none c r none h).2
  · intro h
    cases hb : bestMatch c r with
    | none => rfl
    | some e =>
      obtain ⟨hmem, hm⟩ := bestMatch_mem hb
      have := h e hmem
      rw [hm] at this
      cases this

/-! ## Label characterization -/

theorem labelAgainst_sourced_iff (c : Claim) (e : Entry) :
    labelAgainst c e = .sourced ↔
      polarityAgrees c e = true ∧ figureConsistent c.figure e.figure = true := by
  unfold labelAgainst
  cases hp : polarityAgrees c e <;> cases hf : figureConsistent c.figure e.figure <;> simp

theorem labelAgainst_contradicted_iff (c : Claim) (e : Entry) :
    labelAgainst c e = .contradicted ↔
      polarityAgrees c e = false ∨ figureConsistent c.figure e.figure = false := by
  unfold labelAgainst
  cases hp : polarityAgrees c e <;> cases hf : figureConsistent c.figure e.figure <;> simp

theorem labelAgainst_ne_unsourced (c : Claim) (e : Entry) :
    labelAgainst c e ≠ .unsourced := by
  unfold labelAgainst
  split <;> (try split) <;> simp

/-! ## Soundness -/

/-- A claim labeled `sourced` has a registry entry that tokenMatch it, whose
figure is consistent with the claim's figure, and whose polarity agrees. -/
theorem label_sourced_sound {c : Claim} {r : Registry} (h : label c r = .sourced) :
    ∃ e ∈ r, tokenMatch c e = true ∧ figureConsistent c.figure e.figure = true ∧
      polarityAgrees c e = true := by
  unfold label at h
  cases hb : bestMatch c r with
  | none => simp [hb] at h
  | some e =>
    simp only [hb] at h
    obtain ⟨hmem, hm⟩ := bestMatch_mem hb
    obtain ⟨hp, hf⟩ := (labelAgainst_sourced_iff c e).mp h
    exact ⟨e, hmem, hm, hf, hp⟩

/-- A claim labeled `contradicted` has a registry entry that tokenMatch it, and
either the figure is inconsistent or the polarity disagrees. -/
theorem label_contradicted_sound {c : Claim} {r : Registry}
    (h : label c r = .contradicted) :
    ∃ e ∈ r, tokenMatch c e = true ∧
      (figureConsistent c.figure e.figure = false ∨ polarityAgrees c e = false) := by
  unfold label at h
  cases hb : bestMatch c r with
  | none => simp [hb] at h
  | some e =>
    simp only [hb] at h
    obtain ⟨hmem, hm⟩ := bestMatch_mem hb
    obtain hp | hf := (labelAgainst_contradicted_iff c e).mp h
    · exact ⟨e, hmem, hm, Or.inr hp⟩
    · exact ⟨e, hmem, hm, Or.inl hf⟩

/-- A claim labeled `unsourced` tokenMatch no registry entry. -/
theorem label_unsourced_sound {c : Claim} {r : Registry} (h : label c r = .unsourced) :
    ∀ e ∈ r, tokenMatch c e = false := by
  unfold label at h
  cases hb : bestMatch c r with
  | none => exact (bestMatch_none_iff c r).mp hb
  | some e =>
    simp only [hb] at h
    exact absurd h (labelAgainst_ne_unsourced c e)

/-! ## Completeness (converses) -/

theorem label_unsourced_complete {c : Claim} {r : Registry}
    (h : ∀ e ∈ r, tokenMatch c e = false) : label c r = .unsourced := by
  unfold label
  rw [(bestMatch_none_iff c r).mpr h]

/-- `unsourced` holds exactly when no registry entry tokenMatch. -/
theorem label_unsourced_iff (c : Claim) (r : Registry) :
    label c r = .unsourced ↔ ∀ e ∈ r, tokenMatch c e = false :=
  ⟨label_unsourced_sound, label_unsourced_complete⟩

/-- If the selected best entry is consistent in figure and polarity, the label is `sourced`. -/
theorem label_sourced_of_best {c : Claim} {r : Registry} {e : Entry}
    (hb : bestMatch c r = some e) (hf : figureConsistent c.figure e.figure = true)
    (hp : polarityAgrees c e = true) : label c r = .sourced := by
  unfold label
  rw [hb]
  exact (labelAgainst_sourced_iff c e).mpr ⟨hp, hf⟩

/-- If the selected best entry disagrees in figure or polarity, the label is `contradicted`. -/
theorem label_contradicted_of_best {c : Claim} {r : Registry} {e : Entry}
    (hb : bestMatch c r = some e)
    (hbad : figureConsistent c.figure e.figure = false ∨ polarityAgrees c e = false) :
    label c r = .contradicted := by
  unfold label
  rw [hb]
  apply (labelAgainst_contradicted_iff c e).mpr
  rcases hbad with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Converse of sourced soundness, stated on the selected entry: the label is
`sourced` exactly when some selected best entry is consistent. -/
theorem label_sourced_iff (c : Claim) (r : Registry) :
    label c r = .sourced ↔
      ∃ e, bestMatch c r = some e ∧ tokenMatch c e = true ∧
        figureConsistent c.figure e.figure = true ∧ polarityAgrees c e = true := by
  constructor
  · intro h
    obtain ⟨e, _, hm, hf, hp⟩ := label_sourced_sound h
    unfold label at h
    cases hb : bestMatch c r with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      obtain ⟨hp', hf'⟩ := (labelAgainst_sourced_iff c b).mp h
      exact ⟨b, rfl, (bestMatch_mem hb).2, hf', hp'⟩
  · rintro ⟨e, hb, _, hf, hp⟩
    exact label_sourced_of_best hb hf hp

theorem label_contradicted_iff (c : Claim) (r : Registry) :
    label c r = .contradicted ↔
      ∃ e, bestMatch c r = some e ∧ tokenMatch c e = true ∧
        (figureConsistent c.figure e.figure = false ∨ polarityAgrees c e = false) := by
  constructor
  · intro h
    unfold label at h
    cases hb : bestMatch c r with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      have hd := (labelAgainst_contradicted_iff c b).mp h
      refine ⟨b, rfl, (bestMatch_mem hb).2, ?_⟩
      rcases hd with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
  · rintro ⟨e, hb, _, hbad⟩
    exact label_contradicted_of_best hb hbad

/-! ## Exactly three labels, determinism, empty registry -/

/-- Every label is one of the three values. -/
theorem label_trichotomy (l : Label) :
    l = .sourced ∨ l = .unsourced ∨ l = .contradicted := by
  cases l <;> simp

/-- The three labels are pairwise distinct, so "one of exactly three" is strict. -/
theorem labels_distinct :
    Label.sourced ≠ Label.unsourced ∧ Label.sourced ≠ Label.contradicted ∧
      Label.unsourced ≠ Label.contradicted := by
  decide

/-- The label of a claim is always one of exactly three values. -/
theorem label_is_one_of_three (c : Claim) (r : Registry) :
    label c r = .sourced ∨ label c r = .unsourced ∨ label c r = .contradicted :=
  label_trichotomy _

/-- Determinism: a claim and a registry determine exactly one label. -/
theorem label_deterministic (c : Claim) (r : Registry) (l1 l2 : Label)
    (h1 : label c r = l1) (h2 : label c r = l2) : l1 = l2 := by
  rw [← h1, ← h2]

/-- The three labels are mutually exclusive. -/
theorem label_exclusive (c : Claim) (r : Registry) :
    ¬(label c r = .sourced ∧ label c r = .unsourced) ∧
    ¬(label c r = .sourced ∧ label c r = .contradicted) ∧
    ¬(label c r = .unsourced ∧ label c r = .contradicted) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2

/-- An empty registry labels every claim `unsourced`. -/
theorem empty_registry_unsourced (c : Claim) : label c [] = .unsourced := rfl

/-! ## Extraction -/

theorem extractAux_subset (c : Claim) :
    ∀ (lines : List Line) (inside : Bool),
      c ∈ extractAux inside lines → ∃ l ∈ lines, l.claim = c := by
  intro lines
  induction lines with
  | nil => intro inside h; simp [extractAux] at h
  | cons l ls ih =>
    intro inside h
    simp only [extractAux] at h
    by_cases hf : l.fence = true
    · simp only [hf, ↓reduceIte] at h
      obtain ⟨l', hl', hc⟩ := ih _ h
      exact ⟨l', List.mem_cons_of_mem _ hl', hc⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hskip : (inside || l.heading || !l.hasNumber) = true
      · simp only [hskip, ↓reduceIte] at h
        obtain ⟨l', hl', hc⟩ := ih _ h
        exact ⟨l', List.mem_cons_of_mem _ hl', hc⟩
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨l, List.mem_cons_self, rfl⟩
        · obtain ⟨l', hl', hc⟩ := ih _ h
          exact ⟨l', List.mem_cons_of_mem _ hl', hc⟩

/-- Every extracted claim comes from some line of the draft. -/
theorem extract_claims_from_lines {c : Claim} {lines : List Line}
    (h : c ∈ extractClaims lines) : ∃ l ∈ lines, l.claim = c :=
  extractAux_subset c lines false h

/-! ## Annotation preserves the original -/

theorem annotateAux_strip (r : Registry) :
    ∀ (lines : List Line) (inside : Bool),
      stripMarkers (annotateAux r inside lines) = lineTexts lines := by
  intro lines
  induction lines with
  | nil => intro inside; rfl
  | cons l ls ih =>
    intro inside
    simp only [annotateAux]
    by_cases hf : l.fence = true
    · simp only [hf, ↓reduceIte, stripMarkers, lineTexts, List.map_cons] at *
      rw [ih]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at *
      by_cases hx : isExtracted inside l = true
      · simp only [hx, ↓reduceIte, stripMarkers, lineTexts, List.map_cons] at *
        rw [ih]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, stripMarkers, lineTexts, List.map_cons] at *
        rw [ih]

/-- Stripping the markers from the annotated copy recovers the original draft
text, line by line. Annotation is a pure function, so the input is unchanged. -/
theorem annotate_preserves_original (lines : List Line) (r : Registry) :
    stripMarkers (annotate lines r) = lineTexts lines :=
  annotateAux_strip r lines false

/-- Annotation keeps the number of lines. -/
theorem annotate_length (lines : List Line) (r : Registry) :
    (annotate lines r).length = lines.length := by
  have h := congrArg List.length (annotate_preserves_original lines r)
  simpa [stripMarkers, lineTexts] using h

end TruthGate
