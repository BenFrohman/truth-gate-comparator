-- Copyright 2026 Benjamin Stanley Frohman
-- SPDX-License-Identifier: Apache-2.0

/-!
# TruthGateComparator

A pure-Lean model of the core logic of `truth_gate_compare.py`:
claim extraction from draft lines, source matching by shared-token overlap,
three-way labeling (`sourced` / `unsourced` / `contradicted`), and
non-destructive annotation.

This is a *simplified mirror* of the Python program, written by hand.
It is not an extraction of, or a proof about, the Python source code.
See `Semantics.lean` for the scope note and the list of simplifications.
-/

namespace TruthGate

/-! ## Labels -/

inductive Label where
  | sourced
  | unsourced
  | contradicted
  deriving DecidableEq, Repr

/-! ## Claims and registry entries -/

/-- A draft claim: subject tokens, an optional numeric figure, and polarity
(`negated = true` means the sentence is negated). -/
structure Claim where
  tokens : List String
  figure : Option Nat
  negated : Bool
  deriving DecidableEq, Repr

/-- A registry entry: source name, url, date, the source claim's subject
tokens, its optional numeric figure, and its polarity. -/
structure Entry where
  sourceName : String
  url : String
  date : String
  tokens : List String
  figure : Option Nat
  negated : Bool
  deriving DecidableEq, Repr

abbrev Registry := List Entry

/-! ## Claim extraction from lines -/

/-- One line of a draft, already tokenized. `raw` is kept so that annotation
can return the original text. -/
structure Line where
  raw : String
  heading : Bool
  fence : Bool
  hasNumber : Bool
  claim : Claim
  deriving DecidableEq, Repr

/-- Simplified extraction: skip headings and code-fence lines (including the
lines inside a fence), and keep a line only when it contains a number.
The Python extractor also keeps number-free sentences with assertion verbs
such as "is" or "proved"; that part is not modeled. -/
def extractAux : Bool → List Line → List Claim
  | _, [] => []
  | inside, l :: ls =>
    if l.fence then extractAux (!inside) ls
    else if inside || l.heading || !l.hasNumber then extractAux inside ls
    else l.claim :: extractAux inside ls

def extractClaims (lines : List Line) : List Claim := extractAux false lines

/-! ## Source matching -/

/-- Number of distinct subject tokens shared by two token lists. -/
def sharedCount (a b : List String) : Nat :=
  (a.eraseDups.filter (fun t => b.eraseDups.contains t)).length

def tokenCount (a : List String) : Nat := a.eraseDups.length

/-- `tokenMatch c e` holds when the claim and the entry share subject tokens
above the threshold used by `compare_claim` in the Python script:
at least two shared tokens, or one shared token when the smaller side has
exactly one token; and the shared tokens cover at least half of one side. -/
def tokenMatch (c : Claim) (e : Entry) : Bool :=
  let s := sharedCount c.tokens e.tokens
  let nc := tokenCount c.tokens
  let ne := tokenCount e.tokens
  decide (0 < s) &&
  (decide (2 ≤ s) || (decide (min nc ne = 1) && decide (s = 1))) &&
  (decide (nc ≤ 2 * s) || decide (ne ≤ 2 * s))

/-- Jaccard overlap comparison without division:
`s1 / u1 > s2 / u2` iff `s1 * u2 > s2 * u1`. -/
def overlapGt (s1 u1 s2 u2 : Nat) : Bool := decide (s2 * u1 < s1 * u2)

def scoreGt (c : Claim) (e f : Entry) : Bool :=
  let s1 := sharedCount c.tokens e.tokens
  let s2 := sharedCount c.tokens f.tokens
  let u1 := tokenCount (c.tokens.eraseDups ++ e.tokens.eraseDups)
  let u2 := tokenCount (c.tokens.eraseDups ++ f.tokens.eraseDups)
  overlapGt s1 u1 s2 u2 ||
    (!overlapGt s2 u2 s1 u1 && decide (s2 < s1))

/-- Best matching entry: the matching entry with the highest Jaccard overlap,
ties broken by more shared tokens, earlier entries kept on a full tie
(the Python loop replaces `best` only on a strictly greater score). -/
def bestAux (c : Claim) : Option Entry → List Entry → Option Entry
  | best, [] => best
  | best, e :: es =>
    if tokenMatch c e then
      match best with
      | none => bestAux c (some e) es
      | some b => if scoreGt c e b then bestAux c (some e) es else bestAux c best es
    else bestAux c best es

def bestMatch (c : Claim) (r : Registry) : Option Entry := bestAux c none r

/-! ## Figures and polarity -/

/-- Figure consistency, mirroring the Python numeric-set comparison for the
simplified single-figure model:
* both have a figure: they must be equal;
* the registry has a figure and the draft has none: inconsistent;
* the registry has no figure: consistent (extra draft numbers are allowed). -/
def figureConsistent : Option Nat → Option Nat → Bool
  | some a, some b => a == b
  | none, some _ => false
  | _, none => true

def polarityAgrees (c : Claim) (e : Entry) : Bool := c.negated == e.negated

/-! ## Three-way labeling -/

def labelAgainst (c : Claim) (e : Entry) : Label :=
  if !polarityAgrees c e then .contradicted
  else if !figureConsistent c.figure e.figure then .contradicted
  else .sourced

def label (c : Claim) (r : Registry) : Label :=
  match bestMatch c r with
  | none => .unsourced
  | some e => labelAgainst c e

def labelAll (cs : List Claim) (r : Registry) : List Label := cs.map (fun c => label c r)

def countLabel (l : Label) (ls : List Label) : Nat := (ls.filter (· == l)).length

/-! ## Annotation (pure, non-destructive) -/

inductive Marker where
  | sourced (sourceName : String) (date : String)
  | unsourced
  | contradicted (sourceName : String) (registryClaim : String)
  deriving DecidableEq, Repr

/-- An annotated line keeps the original text and, separately, an optional
marker. The Python tool appends the marker text to the line instead. -/
structure AnnLine where
  original : String
  marker : Option Marker
  deriving DecidableEq, Repr

def markerFor (c : Claim) (r : Registry) : Marker :=
  match label c r, bestMatch c r with
  | .sourced, some e => .sourced e.sourceName e.date
  | .contradicted, some e => .contradicted e.sourceName (String.intercalate " " e.tokens)
  | _, _ => .unsourced

def isExtracted (inside : Bool) (l : Line) : Bool :=
  !l.fence && !inside && !l.heading && l.hasNumber

def annotateAux (r : Registry) : Bool → List Line → List AnnLine
  | _, [] => []
  | inside, l :: ls =>
    if l.fence then ⟨l.raw, none⟩ :: annotateAux r (!inside) ls
    else if isExtracted inside l then ⟨l.raw, some (markerFor l.claim r)⟩ :: annotateAux r inside ls
    else ⟨l.raw, none⟩ :: annotateAux r inside ls

/-- Pure annotation: returns a new list; the input draft is a value and is
never changed. -/
def annotate (lines : List Line) (r : Registry) : List AnnLine := annotateAux r false lines

/-- Remove markers, recovering the line texts. -/
def stripMarkers (a : List AnnLine) : List String := a.map (·.original)

def lineTexts (ls : List Line) : List String := ls.map (·.raw)

end TruthGate
