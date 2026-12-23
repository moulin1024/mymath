/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations

/-! Checks that the main results specialize to the cubic `f = y + x(xz + y(yu + z³))`
(`e = 1`, `P = z³`, `n = 1`) and to the quartic `f = y + x³z + xy²u + xyz²` (`e = 2`, `P = z²`,
`n = 1`), and prints the axioms used by the results of the paper. -/

open MvPolynomial TensorProduct EtaleFibrations

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-- The polynomial `F` for `P = z³`, `e = 1`, `n = 1`, `L = 1`, `h = 0` is
`y + x(xz + y(yu + z³))`. -/
example (k : Type*) [Field k] :
    Fam.F (Polynomial.X ^ 3 : Polynomial k) 1 1 1 0 =
      X 1 + X 0 * (X 0 * X 2 + X 1 * (X 1 * X 3 + X 2 ^ 3)) := by
  simp [Fam.F, Fam.v, Fam.p, Fam.Pz, Fam.x, Fam.y, Fam.z, Fam.u]

/-- **Corollary 5.3(a)** for `f = y + x(xz + y(yu + z³))`, over every field `k`. -/
example (k : Type*) [Field k] (E : Type*) [CommRing E] [Algebra (MvPolynomial (Fin 2) k) E]
    [Algebra.Etale (MvPolynomial (Fin 2) k) E] (q : Ideal E) [q.IsPrime]
    (hq : q.comap (algebraMap (MvPolynomial (Fin 2) k) E) =
      Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) :
    IsEmpty (E ⊗[MvPolynomial (Fin 2) k] FibB k (Fam.F (Polynomial.X ^ 3 : Polynomial k) 1 1 1 0)
      ≃ₐ[E] MvPolynomial (Fin 2) E) :=
  etale_not_polynomial (Polynomial.X ^ 3) (Polynomial.natDegree_X_pow 3) (by norm_num)
    one_ne_zero (Submodule.zero_mem _) E q hq

/-- The polynomial `F` for `P = z²`, `e = 2`, `n = 1`, `L = 1`, `h = 0` is
`y + x³z + xy²u + xyz²`. -/
theorem quartic_eq (k : Type*) [Field k] :
    Fam.F (Polynomial.X ^ 2 : Polynomial k) 2 1 1 0 =
      X 1 + X 0 ^ 3 * X 2 + X 0 * X 1 ^ 2 * X 3 + X 0 * X 1 * X 2 ^ 2 := by
  simp [Fam.F, Fam.v, Fam.p, Fam.Pz, Fam.x, Fam.y, Fam.z, Fam.u]
  ring

/-- **Corollary 5.3(a)** for the quartic `f = y + x³z + xy²u + xyz²`, over every field `k`. -/
example (k : Type*) [Field k] (E : Type*) [CommRing E] [Algebra (MvPolynomial (Fin 2) k) E]
    [Algebra.Etale (MvPolynomial (Fin 2) k) E] (q : Ideal E) [q.IsPrime]
    (hq : q.comap (algebraMap (MvPolynomial (Fin 2) k) E) =
      Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) :
    IsEmpty (E ⊗[MvPolynomial (Fin 2) k]
      FibB k (X 1 + X 0 ^ 3 * X 2 + X 0 * X 1 ^ 2 * X 3 + X 0 * X 1 * X 2 ^ 2)
      ≃ₐ[E] MvPolynomial (Fin 2) E) := by
  rw [← quartic_eq]
  exact etale_not_polynomial (Polynomial.X ^ 2) (Polynomial.natDegree_X_pow 2) (by norm_num)
    one_ne_zero (Submodule.zero_mem _) E q hq

#print axioms EtaleFibrations.etale_not_polynomial
#print axioms EtaleFibrations.formal_not_polynomial
#print axioms EtaleFibrations.Pole.mem_range_of_fixed
#print axioms EtaleFibrations.leading_substitution
#print axioms EtaleFibrations.fixed_of_mul_fixed
#print axioms EtaleFibrations.filtered
#print axioms EtaleFibrations.Fam.lead_F
#print axioms EtaleFibrations.Fam.map_F
#print axioms EtaleFibrations.HenselianLocalRing.existsUnique_lift_of_etale_of_residueField

/-! ### Theorem 1.1 and Corollary 1.2, end to end (no hypotheses beyond the paper's) -/

#print axioms EtaleFibrations.theorem_1_1_i
#print axioms EtaleFibrations.theorem_1_1_ii
#print axioms EtaleFibrations.theorem_1_1_iii
#print axioms EtaleFibrations.theorem_1_1_iv
#print axioms EtaleFibrations.corollary_1_1
#print axioms EtaleFibrations.quartic_1_1
#print axioms EtaleFibrations.quartic_not_isVar
#print axioms EtaleFibrations.line_formal_not_polynomial

/-! ### Section 3: Lemmas 3.1–3.4, 3.6, 3.7 and Proposition 3.5 -/

#print axioms EtaleFibrations.Hensel.exists_eq
#print axioms EtaleFibrations.Coords.kappa_injective
#print axioms EtaleFibrations.Coords.isStronglyResidualXVar
#print axioms EtaleFibrations.Translation.tau_spec
#print axioms EtaleFibrations.Stability.exists_stability_aut
#print axioms EtaleFibrations.Stable.isStableXVar_Fφ
#print axioms EtaleFibrations.LocF.θe
#print axioms EtaleFibrations.LocF.trivialOver_away_t
#print axioms EtaleFibrations.LocF.trivialOver_line
#print axioms EtaleFibrations.LocF.fiber_ne_zero
#print axioms EtaleFibrations.zeroFiber

/-! ### Henselian lifting into `k[[s,t]]` (Theorem 2.1) and the axioms it uses -/

open IsLocalRing

/-- Over a field `k`, the ring `k[[s,t]]` is a henselian local ring. -/
example (k : Type*) [Field k] : HenselianLocalRing (MvPowerSeries (Fin 2) k) := inferInstance

/-- Henselian lifting into `k[[s,t]]`, in the form used by the paper (Theorem 2.1): every
`A`-algebra map from an étale `A`-algebra `E` to the residue field of `k[[s,t]]` lifts. -/
example (k A E : Type*) [Field k] [CommRing A] [CommRing E] [Algebra A E] [Algebra.Etale A E]
    [Algebra A (MvPowerSeries (Fin 2) k)] (q : Ideal E) [q.IsPrime]
    (τ : q.ResidueField →ₐ[A] ResidueField (MvPowerSeries (Fin 2) k)) :
    ∃ ψ : E →ₐ[A] MvPowerSeries (Fin 2) k, q = (maximalIdeal _).comap ψ ∧
      (IsScalarTower.toAlgHom A _ (ResidueField _)).comp ψ =
        τ.comp (IsScalarTower.toAlgHom A E q.ResidueField) :=
  (HenselianLocalRing.existsUnique_lift_of_etale_of_residueField q τ).exists

#print axioms EtaleFibrations.MvPowerSeries.mem_span_X_pow_iff
#print axioms EtaleFibrations.MvPowerSeries.isAdicComplete_span_X
#print axioms EtaleFibrations.MvPowerSeries.maximalIdeal_eq_span_X
#print axioms EtaleFibrations.MvPowerSeries.henselianLocalRing
#print axioms EtaleFibrations.HenselianLocalRing.of_isAdicComplete
#print axioms EtaleFibrations.HenselianLocalRing.exists_lift_of_standardEtalePresentation
#print axioms EtaleFibrations.HenselianLocalRing.exists_lift_of_etale
#print axioms EtaleFibrations.HenselianLocalRing.exists_lift_of_etale_of_residueField
#print axioms EtaleFibrations.Polynomial.eq_of_isRoot_of_isUnit_derivative
#print axioms EtaleFibrations.HenselianLocalRing.lift_unique_of_standardEtalePresentation
#print axioms EtaleFibrations.HenselianLocalRing.lift_unique_of_etale
#print axioms EtaleFibrations.HenselianLocalRing.residue_comp_bijective
#print axioms EtaleFibrations.HenselianLocalRing.existsUnique_lift_of_etale_of_residueField
