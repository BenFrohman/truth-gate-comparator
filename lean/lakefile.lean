-- Copyright 2026 Benjamin Stanley Frohman
-- SPDX-License-Identifier: Apache-2.0

import Lake
open Lake DSL

package «truth-gate-comparator-lean» where
  -- Pure Lean 4.26.0; no Mathlib and no other dependencies.

@[default_target]
lean_lib TruthGateComparator where
  roots := #[`TruthGateComparator]

@[default_target]
lean_lib Theorems where
  roots := #[`Theorems]

@[default_target]
lean_lib Examples where
  roots := #[`Examples]

@[default_target]
lean_lib Semantics where
  roots := #[`Semantics]

@[default_target]
lean_lib AxiomAudit where
  roots := #[`AxiomAudit]
