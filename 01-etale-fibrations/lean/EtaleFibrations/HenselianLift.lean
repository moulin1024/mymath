/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.Unramified.LocalStructure
import EtaleFibrations.CompleteHenselian

/-!
# Lifting étale algebras into henselian local rings

Let `H` be a henselian local ring and let `E` be an étale `A`-algebra, where `H` is also an
`A`-algebra. We show that composition with the residue map `H → κ(H)` is a bijection from
`A`-algebra homomorphisms `E → H` to `A`-algebra homomorphisms `E → κ(H)`. As a consequence we
obtain [Stacks, Tag 08HQ].

## Main results

* `Polynomial.eq_of_isRoot_of_isUnit_derivative`: in a local ring, a root `a` of `F` with `F'(a)`
  a unit is the only root of `F` congruent to `a` modulo the maximal ideal.
* `HenselianLocalRing.exists_lift_of_etale`, `HenselianLocalRing.lift_unique_of_etale`: every
  `A`-algebra homomorphism from an étale `A`-algebra to `κ(H)` lifts uniquely to `H`.
* `HenselianLocalRing.residue_comp_bijective`: the two statements above, combined.
* `HenselianLocalRing.existsUnique_lift_of_etale_of_residueField`: [Stacks, Tag 08HQ]. For a
  prime `q` of `E` and an `A`-algebra homomorphism `τ : κ(q) → κ(H)` there is a unique
  `A`-algebra homomorphism `ψ : E → H` with `q = ψ⁻¹(𝔪_H)` inducing `τ` on residue fields.

## Implementation notes

The proofs reduce to the standard étale case with `Algebra.IsEtaleAt.exists_isStandardEtale`.
For a standard étale algebra `A[X][1/g] ⧸ (f)`, the image of `X` in `κ(H)` is a simple root of
`f`, because `f' * p₁ + f * p₂ = g ^ n`. Hensel's lemma lifts it to a root of `f` in `H` at which
`g` is a unit, and this root is unique by `Polynomial.eq_of_isRoot_of_isUnit_derivative`.
-/

open HenselianLocalRing

namespace EtaleFibrations

open Polynomial IsLocalRing

/-- In a local ring, a root `a` of a polynomial `F` at which `F'` is a unit is the only root of
`F` that is congruent to `a` modulo the maximal ideal. -/
theorem Polynomial.eq_of_isRoot_of_isUnit_derivative {R : Type*} [CommRing R] [IsLocalRing R]
    {F : R[X]} {a b : R} (ha : F.IsRoot a) (hb : F.IsRoot b)
    (hF : IsUnit (F.derivative.eval a)) (hab : a - b ∈ maximalIdeal R) : a = b := by
  obtain ⟨k, hk⟩ := F.binomExpansion a (b - a)
  have h1 : F.eval (a + (b - a)) = 0 := by rw [add_sub_cancel]; exact hb.eq_zero
  have hba : b - a ∈ maximalIdeal R := by rw [← neg_sub]; exact neg_mem hab
  have hu : IsUnit (F.derivative.eval a + k * (b - a)) := by
    rw [← residue_ne_zero_iff_isUnit, map_add, map_mul, (residue_eq_zero_iff _).mpr hba,
      mul_zero, add_zero, residue_ne_zero_iff_isUnit]
    exact hF
  have h2 : (b - a) * (F.derivative.eval a + k * (b - a)) = 0 := by
    linear_combination h1 - hk - ha.eq_zero
  exact (sub_eq_zero.mp (hu.mul_left_eq_zero.mp h2)).symm

namespace HenselianLocalRing

variable {A E H : Type*} [CommRing A] [CommRing E] [CommRing H] [HenselianLocalRing H]
  [Algebra A E] [Algebra A H]

/-- The lifting property of a henselian local ring `H` for a standard étale algebra: every
`A`-algebra homomorphism to the residue field of `H` lifts to `H`. -/
theorem exists_lift_of_standardEtalePresentation (P : StandardEtalePresentation A E)
    (φ : E →ₐ[A] ResidueField H) :
    ∃ ψ : E →ₐ[A] H, (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ = φ := by
  set x₀ := φ P.x with hx₀
  have hf : aeval x₀ P.f = 0 := by
    rw [hx₀, aeval_algHom_apply, P.hasMap.1, map_zero]
  have hg : aeval x₀ P.g ≠ 0 := by
    rw [hx₀, aeval_algHom_apply]
    exact (P.hasMap.2.map φ).ne_zero
  have hf' : aeval x₀ (derivative P.f) ≠ 0 := by
    obtain ⟨p₁, p₂, n, h⟩ := P.cond
    intro h0
    apply pow_ne_zero n hg
    have := congrArg (aeval x₀) h
    simp only [map_add, map_mul, map_pow, h0, hf, zero_mul, add_zero] at this
    exact this.symm
  have hensel := (HenselianLocalRing.TFAE H).out 0 1
  obtain ⟨a, ha, hax⟩ := hensel.mp ‹_›
    (P.f.map (algebraMap A H)) (P.monic_f.map _) x₀ (by rwa [aeval_map_algebraMap])
    (by rwa [derivative_map, aeval_map_algebraMap])
  have hres : (IsScalarTower.toAlgHom A H (ResidueField H)) a = x₀ := hax
  have hmap : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · rw [← eval_map_algebraMap]
      exact ha
    · rw [← residue_ne_zero_iff_isUnit, ← ResidueField.algebraMap_eq,
        ← IsScalarTower.coe_toAlgHom' A H (ResidueField H), ← aeval_algHom_apply, hres]
      exact hg
  refine ⟨(P.lift a hmap).comp P.equivRing.toAlgHom, P.hom_ext ?_⟩
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
    StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X]
  exact hres

/-- Let `H` be a henselian local ring and an `A`-algebra, and let `E` be
an étale `A`-algebra. Every `A`-algebra homomorphism from `E` to the residue field of `H` lifts to
an `A`-algebra homomorphism `E → H`. -/
theorem exists_lift_of_etale [Algebra.Etale A E] (φ : E →ₐ[A] ResidueField H) :
    ∃ ψ : E →ₐ[A] H, (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ = φ := by
  let q := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime φ
  have : Algebra.FormallyEtale E (Localization.AtPrime q) :=
    .of_isLocalization q.primeCompl
  have : Algebra.IsEtaleAt A q := Algebra.FormallyEtale.comp A E _
  obtain ⟨f, hfq, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) q
  have hφf : IsUnit (φ f) := isUnit_iff_ne_zero.mpr fun h => hfq (RingHom.mem_ker.mpr h)
  have hunit : ∀ y : Submonoid.powers f, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    simpa using hφf.pow n
  let φ' : Localization.Away f →ₐ[A] ResidueField H :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) hunit
  obtain ⟨ψ', hψ'⟩ :=
    exists_lift_of_standardEtalePresentation hst.nonempty_standardEtalePresentation.some φ'
  refine ⟨ψ'.comp (IsScalarTower.toAlgHom A E (Localization.Away f)), ?_⟩
  rw [← AlgHom.comp_assoc, hψ']
  ext x
  simp [φ', IsLocalization.lift_eq]

/-- The existence part of [Stacks, Tag 08HQ]. Let `H` be a henselian local ring
and an `A`-algebra, let `E` be an étale `A`-algebra, let `q` be a prime ideal of `E`, and let
`τ : κ(q) → κ(H)` be a homomorphism of `A`-algebras. Then there is an `A`-algebra homomorphism
`ψ : E → H` with `q = ψ⁻¹(𝔪_H)` which induces `τ` on residue fields. -/
theorem exists_lift_of_etale_of_residueField [Algebra.Etale A E] (q : Ideal E) [q.IsPrime]
    (τ : q.ResidueField →ₐ[A] ResidueField H) :
    ∃ ψ : E →ₐ[A] H, q = (maximalIdeal H).comap ψ ∧
      (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ =
        τ.comp (IsScalarTower.toAlgHom A E q.ResidueField) := by
  obtain ⟨ψ, hψ⟩ := exists_lift_of_etale (τ.comp (IsScalarTower.toAlgHom A E q.ResidueField))
  refine ⟨ψ, ?_, hψ⟩
  ext x
  have hx := congrArg (fun φ => φ x) hψ
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hx
  rw [Ideal.mem_comap, ← residue_eq_zero_iff, ← ResidueField.algebraMap_eq, hx,
    map_eq_zero_iff τ (RingHom.injective τ.toRingHom), Ideal.algebraMap_residueField_eq_zero]

/-- The uniqueness part of the lifting property of a henselian local ring `H` for a standard
étale algebra. -/
theorem lift_unique_of_standardEtalePresentation (P : StandardEtalePresentation A E)
    {ψ₁ ψ₂ : E →ₐ[A] H}
    (h : (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ₁ =
      (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ₂) : ψ₁ = ψ₂ := by
  have hroot (ψ : E →ₐ[A] H) : (P.f.map (algebraMap A H)).IsRoot (ψ P.x) := by
    rw [IsRoot.def, eval_map_algebraMap, aeval_algHom_apply, P.hasMap.1, map_zero]
  have hder : IsUnit (aeval P.x (derivative P.f)) := by
    obtain ⟨p₁, p₂, n, hc⟩ := P.cond
    have := congrArg (aeval P.x) hc
    rw [map_add, map_mul, map_mul, P.hasMap.1, zero_mul, add_zero, map_pow] at this
    exact isUnit_of_mul_isUnit_left (this ▸ P.hasMap.2.pow n)
  apply P.hom_ext
  refine Polynomial.eq_of_isRoot_of_isUnit_derivative (hroot ψ₁) (hroot ψ₂) ?_ ?_
  · rw [derivative_map, eval_map_algebraMap, aeval_algHom_apply]
    exact hder.map ψ₁
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h P.x

/-- Let `H` be a henselian local ring and an `A`-algebra, and let `E` be an étale `A`-algebra.
Two `A`-algebra homomorphisms `E → H` that agree modulo the maximal ideal of `H` are equal. -/
theorem lift_unique_of_etale [Algebra.Etale A E] {ψ₁ ψ₂ : E →ₐ[A] H}
    (h : (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ₁ =
      (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ₂) : ψ₁ = ψ₂ := by
  set φ := (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ₁ with hφ
  let q := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime φ
  have : Algebra.FormallyEtale E (Localization.AtPrime q) :=
    .of_isLocalization q.primeCompl
  have : Algebra.IsEtaleAt A q := Algebra.FormallyEtale.comp A E _
  obtain ⟨f, hfq, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) q
  have hunit (ψ : E →ₐ[A] H) (hψ : (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ = φ) :
      ∀ y : Submonoid.powers f, IsUnit (ψ y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    rw [← residue_ne_zero_iff_isUnit]
    intro h0
    exact hfq (RingHom.mem_ker.mpr ((DFunLike.congr_fun hψ f).symm.trans h0))
  have hcomp (ψ : E →ₐ[A] H) (hψ) :
      (IsLocalization.liftAlgHom (M := Submonoid.powers f) (S := Localization.Away f)
        (hunit ψ hψ)).comp (IsScalarTower.toAlgHom A E (Localization.Away f)) = ψ := by
    ext x
    simp [IsLocalization.lift_eq]
  have key : IsLocalization.liftAlgHom (M := Submonoid.powers f) (S := Localization.Away f)
      (hunit ψ₁ hφ.symm) =
      IsLocalization.liftAlgHom (M := Submonoid.powers f) (S := Localization.Away f)
        (hunit ψ₂ h.symm) := by
    apply lift_unique_of_standardEtalePresentation hst.nonempty_standardEtalePresentation.some
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext x
    simpa [IsLocalization.lift_eq] using DFunLike.congr_fun h x
  calc ψ₁ = _ := (hcomp ψ₁ hφ.symm).symm
    _ = _ := by rw [key]
    _ = ψ₂ := hcomp ψ₂ h.symm

/-- **Henselian lifting.** Let `H` be a henselian local ring and an `A`-algebra, and let `E` be
an étale `A`-algebra. Composition with the residue map `H → κ(H)` is a bijection from
`A`-algebra homomorphisms `E → H` to `A`-algebra homomorphisms `E → κ(H)`. -/
theorem residue_comp_bijective [Algebra.Etale A E] :
    Function.Bijective fun ψ : E →ₐ[A] H ↦
      (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ :=
  ⟨fun _ _ h ↦ lift_unique_of_etale h, exists_lift_of_etale⟩

/-- **Henselian lifting** in the form of [Stacks, Tag 08HQ]. Let `H` be a henselian local ring
and an `A`-algebra, let `E` be an étale `A`-algebra, let `q` be a prime ideal of `E`, and let
`τ : κ(q) → κ(H)` be a homomorphism of `A`-algebras. Then there is a unique `A`-algebra
homomorphism `ψ : E → H` with `q = ψ⁻¹(𝔪_H)` which induces `τ` on residue fields. -/
@[stacks 08HQ]
theorem existsUnique_lift_of_etale_of_residueField [Algebra.Etale A E] (q : Ideal E) [q.IsPrime]
    (τ : q.ResidueField →ₐ[A] ResidueField H) :
    ∃! ψ : E →ₐ[A] H, q = (maximalIdeal H).comap ψ ∧
      (IsScalarTower.toAlgHom A H (ResidueField H)).comp ψ =
        τ.comp (IsScalarTower.toAlgHom A E q.ResidueField) := by
  obtain ⟨ψ, hq, hψ⟩ := exists_lift_of_etale_of_residueField q τ
  exact ⟨ψ, ⟨hq, hψ⟩, fun ψ' hψ' ↦ lift_unique_of_etale (hψ'.2.trans hψ.symm)⟩

end HenselianLocalRing

end EtaleFibrations
