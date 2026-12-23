/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Formal
import EtaleFibrations.FiberLemmas

/-!
# The fibration is not trivial étale-locally (paper, Corollary 5.3(a))

Let `F = y + xⁿ(v L(w) + H(x, v, w))` with `v = xᵉ z + y p` be as in `EtaleFibrations.Fam.F`, with
`P` of degree `m`, `n(2m-1) < em(m-1)`, `L ≠ 0` and `H ∈ (xᵉ, x v, v²)`.
Let `A = k[s, t]` act on `B = k[x, y, z, u]` through `s ↦ x`, `t ↦ F`, and let `𝔪 = (s, t)`.

* (a) For every étale `A`-algebra `E` and every prime `𝔮` of `E` lying over `𝔪`, the `E`-algebra
  `E ⊗_A B` is not a polynomial ring in two variables over `E` (`etale_not_polynomial`).
* (b) The `A_𝔪`-algebra `A_𝔪 ⊗_A B` is not a polynomial ring in two variables over `A_𝔪`
  (`atPrime_not_polynomial`).

The proof maps `E` to `K[[s, t]]`, with `K = κ(𝔮)`, by the henselian lifting property
(`HenselianLocalRing.existsUnique_lift_of_etale_of_residueField`, applied to the identity of `K`),
respectively `A_𝔪` to `k[[s, t]]`, and then applies `EtaleFibrations.formal_not_polynomial`. The two
transfer lemmas `exists_trivial_powerSeries_of_etale` and `trivial_powerSeries_of_atPrime` are
stated for `k[t₁, …, t_d]`, so that they also serve the line case (`EtaleFibrations.Line`).
-/

open MvPolynomial TensorProduct

attribute [-instance] HahnSeries.powerSeriesAlgebra

set_option synthInstance.maxHeartbeats 400000

universe u

namespace EtaleFibrations

variable {k : Type*} [Field k]

/-- **Lemma 5.2(a)** (henselian lifting). Let `E` be an étale `k[t₁, …, t_d]`-algebra and `𝔮` a prime of `E` lying
over the origin. If `E ⊗_A B ≅ E^[N]`, then `K[[t]] ⊗_A B ≅ K[[t]]^[N]` for the field
`K = κ(𝔮) ⊇ k`. -/
theorem exists_trivial_powerSeries_of_etale {d N : ℕ} {B : Type*} [CommRing B]
    [Algebra (MvPolynomial (Fin d) k) B]
    (E : Type u) [CommRing E] [Algebra (MvPolynomial (Fin d) k) E]
    [Algebra.Etale (MvPolynomial (Fin d) k) E] (q : Ideal E) [q.IsPrime]
    (hq : q.comap (algebraMap (MvPolynomial (Fin d) k) E) =
      Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) k)))
    (h : Nonempty (E ⊗[MvPolynomial (Fin d) k] B ≃ₐ[E] MvPolynomial (Fin N) E)) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Nonempty (MvPowerSeries (Fin d) K ⊗[MvPolynomial (Fin d) k] B ≃ₐ[MvPowerSeries (Fin d) K]
        MvPolynomial (Fin N) (MvPowerSeries (Fin d) K)) := by
  classical
  let A := MvPolynomial (Fin d) k
  let K := q.ResidueField
  letI : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let H := MvPowerSeries (Fin d) K
  -- `τ : κ(𝔮) → κ(K[[t]])`, `c ↦ c`, is a homomorphism of `A`-algebras
  let τ : K →ₐ[A] IsLocalRing.ResidueField H :=
    { (IsLocalRing.residue H).comp (algebraMap K H) with
      commutes' := fun a => by
        show IsLocalRing.residue H (algebraMap K H (algebraMap A K a)) =
          IsLocalRing.residue H (algebraMap A H a)
        refine RingHom.congr_fun (show ((IsLocalRing.residue H).comp
          ((algebraMap K H).comp (algebraMap A K))) = (IsLocalRing.residue H).comp
            (algebraMap A H) from MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)) a
        · simp only [RingHom.comp_apply]
          rw [MvPowerSeries.algebraMap_apply', MvPolynomial.coe_C, MvPowerSeries.map_C,
            MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
          rfl
        · have h1 : algebraMap A K (X i) = 0 := by
            rw [IsScalarTower.algebraMap_apply A E K, Ideal.algebraMap_residueField_eq_zero,
              ← Ideal.mem_comap, hq]
            exact Ideal.subset_span ⟨i, rfl⟩
          rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h1, map_zero, map_zero,
            eq_comm, IsLocalRing.residue_eq_zero_iff, MvPowerSeries.algebraMap_apply',
            MvPolynomial.coe_X, MvPowerSeries.map_X, IsLocalRing.mem_maximalIdeal,
            mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
          exact not_isUnit_zero }
  obtain ⟨ψ, -, -⟩ :=
    (HenselianLocalRing.existsUnique_lift_of_etale_of_residueField (H := H) q τ).exists
  exact ⟨K, inferInstance, inferInstance, trivial_of_ringHom ψ.toRingHom ψ.comp_algebraMap h⟩

/-- **Lemma 5.2(b).** If `A_𝔭 ⊗_A B ≅ A_𝔭^[N]` for a prime `𝔭` of `A = k[t₁, …, t_d]` containing the variables
(that is, `𝔭 = (t₁, …, t_d)`), then `k[[t]] ⊗_A B ≅ k[[t]]^[N]`: every element of `A ∖ 𝔭` has a
non-zero constant term, hence is a unit of `k[[t]]`. -/
theorem trivial_powerSeries_of_atPrime {d N : ℕ} {B : Type*} [CommRing B]
    [Algebra (MvPolynomial (Fin d) k) B] (p : Ideal (MvPolynomial (Fin d) k)) [p.IsPrime]
    (hp : Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) k)) ≤ p)
    (h : Nonempty (Localization.AtPrime p ⊗[MvPolynomial (Fin d) k] B ≃ₐ[Localization.AtPrime p]
      MvPolynomial (Fin N) (Localization.AtPrime p))) :
    Nonempty (MvPowerSeries (Fin d) k ⊗[MvPolynomial (Fin d) k] B ≃ₐ[MvPowerSeries (Fin d) k]
      MvPolynomial (Fin N) (MvPowerSeries (Fin d) k)) := by
  have hu : ∀ y : p.primeCompl,
      IsUnit (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) y) := by
    rintro ⟨y, hy⟩
    have hc : constantCoeff y ≠ 0 := fun h0 =>
      hy (hp (by rw [span_range_X_eq_ker, RingHom.mem_ker]; exact h0))
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply',
      MvPowerSeries.constantCoeff_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact isUnit_iff_ne_zero.mpr hc
  exact trivial_of_ringHom (IsLocalization.lift hu) (IsLocalization.lift_comp hu) h

open Fam

/-- **Corollary 5.3(a).** Let `E` be an étale `k[s, t]`-algebra and `𝔮` a prime ideal of `E` lying
over `(s, t)`. Then `E ⊗_{k[s,t]} B` is not a polynomial ring in two variables over `E`, where `B`
is a `k[s, t]`-algebra through `s ↦ x` and `t ↦ F`. -/
theorem etale_not_polynomial (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2})
    (E : Type*) [CommRing E] [Algebra (MvPolynomial (Fin 2) k) E]
    [Algebra.Etale (MvPolynomial (Fin 2) k) E] (q : Ideal E) [q.IsPrime]
    (hq : q.comap (algebraMap (MvPolynomial (Fin 2) k) E) =
      Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) :
    IsEmpty (E ⊗[MvPolynomial (Fin 2) k] FibB k (F P e n L H) ≃ₐ[E] MvPolynomial (Fin 2) E) := by
  refine ⟨fun χE => ?_⟩
  obtain ⟨K, _, _, ⟨χ⟩⟩ := exists_trivial_powerSeries_of_etale E q hq ⟨χE⟩
  exact (formal_not_polynomial (K := K) P hm hmn hL hH).false χ

/-- **Corollary 5.3(a), local ring.** With `𝔪 = (s, t)`, the `A_𝔪`-algebra `A_𝔪 ⊗_{k[s,t]} B` is not a
polynomial ring in two variables over `A_𝔪`. -/
theorem atPrime_not_polynomial (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    IsEmpty (Localization.AtPrime (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ⊗[
      MvPolynomial (Fin 2) k] FibB k (F P e n L H) ≃ₐ[
        Localization.AtPrime (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)))]
      MvPolynomial (Fin 2)
        (Localization.AtPrime (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))))) :=
  ⟨fun χ => (formal_not_polynomial (K := k) P hm hmn hL hH).false
    (trivial_powerSeries_of_atPrime _ le_rfl ⟨χ⟩).some⟩

end EtaleFibrations
