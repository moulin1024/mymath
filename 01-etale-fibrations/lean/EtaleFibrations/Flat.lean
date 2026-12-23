/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib

/-!
# Two flatness criteria

* `flat_of_polynomial_equiv`: if `B[T] ≅ A^[σ]` as `A`-algebras, then `B` is flat over `A`: `B` is
  an `A`-module direct summand of `B[T]` (via `b ↦ b` and `P ↦ P(0)`), and `B[T]` is free over `A`.
* `flat_of_algebraMap_injective`: a domain `B` is flat over a principal ideal domain `R ⊂ B`,
  because it is a torsion-free `R`-module.
-/

open MvPolynomial

namespace EtaleFibrations

/-- If `B[T]` is isomorphic, as an `A`-algebra, to a polynomial ring over `A`, then `B` is flat over
`A`. -/
theorem flat_of_polynomial_equiv {A B σ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (e : Polynomial B ≃ₐ[A] MvPolynomial σ A) : Module.Flat A B := by
  haveI : Module.Flat A (Polynomial B) := Module.Flat.of_linearEquiv e.toLinearEquiv
  refine Module.Flat.of_retract (IsScalarTower.toAlgHom A B (Polynomial B)).toLinearMap
    ((Polynomial.lcoeff B 0).restrictScalars A) ?_
  ext b
  simp

/-- If `R` is a principal ideal domain, `B` is a domain and `R → B` is injective, then `B` is flat
over `R`: it is a torsion-free `R`-module, and torsion-free modules over a principal ideal domain
are flat. -/
theorem flat_of_algebraMap_injective {R B : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing B] [IsDomain B] [Algebra R B]
    (h : Function.Injective (algebraMap R B)) : Module.Flat R B := by
  haveI : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr h
  infer_instance

end EtaleFibrations
