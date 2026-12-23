/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib.RingTheory.Henselian

/-!
# Complete local rings are henselian

Mathlib shows that a ring which is `I`-adically complete is henselian at `I`
(`IsAdicComplete.henselianRing`). We record the corresponding statement for local rings: a local
ring which is complete with respect to its maximal ideal is a henselian local ring.
-/

namespace EtaleFibrations

open IsLocalRing

/-- A local ring that is complete with respect to its maximal ideal is henselian. -/
@[stacks 04GM]
theorem HenselianLocalRing.of_isAdicComplete (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian f hf a₀ h₁ (h₂.map (Ideal.Quotient.mk (maximalIdeal R)))

end EtaleFibrations
