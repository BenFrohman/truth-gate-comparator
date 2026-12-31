-- Copyright 2026 Benjamin Stanley Frohman
-- SPDX-License-Identifier: Apache-2.0

import Semantics

/-! Axiom audit: prints the axioms used by every theorem in the model. -/

#print axioms TruthGate.bestAux_mem
#print axioms TruthGate.bestAux_none
#print axioms TruthGate.bestMatch_mem
#print axioms TruthGate.bestMatch_none_iff
#print axioms TruthGate.labelAgainst_sourced_iff
#print axioms TruthGate.labelAgainst_contradicted_iff
#print axioms TruthGate.labelAgainst_ne_unsourced
#print axioms TruthGate.label_sourced_sound
#print axioms TruthGate.label_contradicted_sound
#print axioms TruthGate.label_unsourced_sound
#print axioms TruthGate.label_unsourced_complete
#print axioms TruthGate.label_unsourced_iff
#print axioms TruthGate.label_sourced_of_best
#print axioms TruthGate.label_contradicted_of_best
#print axioms TruthGate.label_sourced_iff
#print axioms TruthGate.label_contradicted_iff
#print axioms TruthGate.label_trichotomy
#print axioms TruthGate.labels_distinct
#print axioms TruthGate.label_is_one_of_three
#print axioms TruthGate.label_deterministic
#print axioms TruthGate.label_exclusive
#print axioms TruthGate.empty_registry_unsourced
#print axioms TruthGate.extractAux_subset
#print axioms TruthGate.extract_claims_from_lines
#print axioms TruthGate.annotateAux_strip
#print axioms TruthGate.annotate_preserves_original
#print axioms TruthGate.annotate_length
#print axioms TruthGate.Examples.sample_extraction_count
#print axioms TruthGate.Examples.sample_labels
#print axioms TruthGate.Examples.sample_sourced_count
#print axioms TruthGate.Examples.sample_unsourced_count
#print axioms TruthGate.Examples.sample_contradicted_count
#print axioms TruthGate.Examples.sample_fence_skipped
#print axioms TruthGate.Examples.sample_best_sources
#print axioms TruthGate.Examples.sample_empty_registry
#print axioms TruthGate.Examples.sample_annotation_preserves
#print axioms TruthGate.Examples.sample_annotation_length
#print axioms TruthGate.Examples.sample_annotation_markers
#print axioms TruthGate.Semantics.subjectMatch_eq
#print axioms TruthGate.Semantics.betterOverlap_eq
#print axioms TruthGate.Semantics.describedEntry_eq_foldl
#print axioms TruthGate.Semantics.describedEntry_eq
#print axioms TruthGate.Semantics.figureAgrees_iff
#print axioms TruthGate.Semantics.samePolarity_iff
#print axioms TruthGate.Semantics.describedEntry_match
#print axioms TruthGate.Semantics.describedLabel_sourced_iff
#print axioms TruthGate.Semantics.describedLabel_contradicted_iff
#print axioms TruthGate.Semantics.describedEntry_none_iff
#print axioms TruthGate.Semantics.describedLabel_unsourced_iff
#print axioms TruthGate.Semantics.label_eq_describedLabel
#print axioms TruthGate.Semantics.formal_to_paper
#print axioms TruthGate.Semantics.paper_to_formal
#print axioms TruthGate.Semantics.intended_correspondence
