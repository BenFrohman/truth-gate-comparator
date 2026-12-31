-- Copyright 2026 Benjamin Stanley Frohman
-- SPDX-License-Identifier: Apache-2.0

import Theorems

/-!
# Example checks reproducing `examples/sample_draft.md`

The lines and registry below are hand transcriptions of
`examples/sample_draft.md` and `examples/registry.json`. Tokens are the
subject terms the Python script keeps after lowercasing, stop-word removal,
and stemming (for example "degrees" becomes "degree"). The transcription is
manual; nothing here parses the files.
-/

namespace TruthGate
namespace Examples

def mkLine (raw : String) (heading fence hasNumber : Bool) (tokens : List String)
    (figure : Option Nat) (negated : Bool) : Line :=
  ⟨raw, heading, fence, hasNumber, ⟨tokens, figure, negated⟩⟩

def sampleDraft : List Line :=
  [ mkLine "# Everyday measurements (sample draft)" true false false [] none false,
    mkLine "" false false false [] none false,
    mkLine "The average distance from the Earth to the Moon is 384400 km." false false true
      ["average", "distance", "earth", "moon", "km"] (some 384400) false,
    mkLine "" false false false [] none false,
    mkLine "The boiling point of water at standard atmospheric pressure is 90 degrees Celsius."
      false false true
      ["boiling", "point", "water", "standard", "atmospheric", "pressure", "degree", "celsius"]
      (some 90) false,
    mkLine "" false false false [] none false,
    mkLine "The tallest volcano on Mars, Olympus Mons, is about 22 km high." false false true
      ["tallest", "volcano", "mars", "olympus", "mons", "km", "high"] (some 22) false,
    mkLine "" false false false [] none false,
    mkLine "The speed of light in vacuum is not 299792458 m/s." false false true
      ["speed", "light", "vacuum"] (some 299792458) true,
    mkLine "" false false false [] none false,
    mkLine "About 71 percent of the Earth's surface is covered by water." false false true
      ["percent", "earth", "surface", "covered", "water"] (some 71) false,
    mkLine "" false false false [] none false,
    mkLine "## Code sample (ignored by claim extraction)" true false false [] none false,
    mkLine "" false false false [] none false,
    mkLine "```" false true false [] none false,
    mkLine "answer = 42" false false true ["answer"] (some 42) false,
    mkLine "```" false true false [] none false ]

def sampleRegistry : Registry :=
  [ ⟨"NASA Moon Fact Sheet", "https://nssdc.gsfc.nasa.gov/planetary/factsheet/moonfact.html",
      "2024-01-15", ["average", "distance", "earth", "moon", "km"], some 384400, false⟩,
    ⟨"BIPM SI Brochure", "https://www.bipm.org/en/publications/si-brochure",
      "2019-05-20", ["speed", "light", "vacuum"], some 299792458, false⟩,
    ⟨"NIST Chemistry WebBook", "https://webbook.nist.gov/chemistry/",
      "2023-06-01",
      ["boiling", "point", "water", "standard", "atmospheric", "pressure", "degree", "celsius"],
      some 100, false⟩,
    ⟨"USGS Water Science School", "https://www.usgs.gov/special-topics/water-science-school",
      "2019-11-13", ["percent", "earth", "surface", "covered", "water"], some 71, false⟩ ]

def sampleClaims : List Claim := extractClaims sampleDraft
def sampleLabels : List Label := labelAll sampleClaims sampleRegistry

/-- Extraction keeps exactly the five numeric prose lines; the heading, the
blank lines, and the fenced code line "answer = 42" are skipped. -/
theorem sample_extraction_count : sampleClaims.length = 5 := by decide

theorem sample_labels :
    sampleLabels = [.sourced, .contradicted, .unsourced, .contradicted, .sourced] := by
  decide

theorem sample_sourced_count : countLabel .sourced sampleLabels = 2 := by decide
theorem sample_unsourced_count : countLabel .unsourced sampleLabels = 1 := by decide
theorem sample_contradicted_count : countLabel .contradicted sampleLabels = 2 := by decide

/-- The code line inside the fence is not extracted. -/
theorem sample_fence_skipped : ∀ c ∈ sampleClaims, c.figure ≠ some 42 := by decide

/-- Each sample claim is matched to the expected registry source. -/
theorem sample_best_sources :
    sampleClaims.map (fun c => (bestMatch c sampleRegistry).map (·.sourceName)) =
      [some "NASA Moon Fact Sheet", some "NIST Chemistry WebBook", none,
       some "BIPM SI Brochure", some "USGS Water Science School"] := by
  decide

/-- An empty registry labels all five sample claims unsourced. -/
theorem sample_empty_registry :
    labelAll sampleClaims [] = List.replicate 5 .unsourced := by decide

/-- Annotation of the sample draft keeps all 17 lines of the original. -/
theorem sample_annotation_preserves :
    stripMarkers (annotate sampleDraft sampleRegistry) = lineTexts sampleDraft :=
  annotate_preserves_original sampleDraft sampleRegistry

theorem sample_annotation_length : (annotate sampleDraft sampleRegistry).length = 17 := by
  decide

/-- The markers placed on the sample draft, in order. -/
theorem sample_annotation_markers :
    (annotate sampleDraft sampleRegistry).filterMap (·.marker) =
      [ .sourced "NASA Moon Fact Sheet" "2024-01-15",
        .contradicted "NIST Chemistry WebBook"
          "boiling point water standard atmospheric pressure degree celsius",
        .unsourced,
        .contradicted "BIPM SI Brochure" "speed light vacuum",
        .sourced "USGS Water Science School" "2019-11-13" ] := by
  decide

end Examples
end TruthGate
