/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Weighted

/-!
# Substitutions and leading substitutions

A *substitution* of a `K`-algebra `D` is a homomorphism `Θ : D → D[T]` such that `Θ a` has
constant term `a`; `a` is *fixed* if `Θ a = a`. This file proves:

* `fixed_of_mul_fixed` (paper, Lemma 2.2): in a domain, the fixed elements are factorially
  closed;
* `leading_substitution` (paper, Lemma 2.3): if `ρ : K[X_j] → L(S)[T]` has constant term a
  filtered homomorphism `κ` and moves some element, then after the rescaling `Γ q p` (which
  realizes the rational number `d = p / q` of the paper) the top-degree part of `ρ` is a
  non-trivial homomorphism `Θ`, whose constant term is the top-degree part of `κ`;
* `fixed_top`: elements fixed by `ρ` have their top components fixed by `Θ`.
-/

open MvPolynomial

attribute [-instance] HahnSeries.powerSeriesAlgebra

set_option synthInstance.maxHeartbeats 400000

namespace EtaleFibrations

/-! ### Factorial closure -/

section Factorial

variable {D : Type*} [CommRing D] [IsDomain D]

/-- **Lemma 2.2.** If a substitution fixes a product of non-zero elements, it fixes both
factors. -/
theorem fixed_of_mul_fixed (Θ : D →+* Polynomial D) (h0 : ∀ a, (Θ a).coeff 0 = a) {a b : D}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : Θ (a * b) = Polynomial.C (a * b)) :
    Θ a = Polynomial.C a ∧ Θ b = Polynomial.C b := by
  have hΘa : Θ a ≠ 0 := fun h => ha (by rw [← h0 a, h, Polynomial.coeff_zero])
  have hΘb : Θ b ≠ 0 := fun h => hb (by rw [← h0 b, h, Polynomial.coeff_zero])
  have hdeg := Polynomial.natDegree_mul hΘa hΘb
  rw [← map_mul, hab, Polynomial.natDegree_C] at hdeg
  constructor
  · rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : (Θ a).natDegree = 0), h0]
  · rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : (Θ b).natDegree = 0), h0]

end Factorial

/-! ### Rescaling weights -/

section Scale

variable {σ K : Type*} [CommRing K]

/-- The weights `q • w`. -/
def scaleW (q : ℕ) (w : σ → ℤ) : σ → ℤ := fun j => (q : ℤ) * w j

theorem weight_scaleW (q : ℕ) (w : σ → ℤ) (d : σ →₀ ℕ) :
    Finsupp.weight (scaleW q w) d = q * Finsupp.weight w d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [scaleW, nsmul_eq_mul]; ring

theorem inFilt_scaleW {q : ℕ} (hq : 0 < q) {w : σ → ℤ} {δ : ℤ} {a : MvPolynomial σ K} :
    InFilt (scaleW q w) (q * δ) a ↔ InFilt w δ a := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [inFilt_iff, inFilt_iff]
  refine forall₂_congr fun d _ => ?_
  rw [weight_scaleW]
  exact mul_le_mul_iff_of_pos_left hq'

theorem comp_scaleW {q : ℕ} (hq : 0 < q) (w : σ → ℤ) (δ : ℤ) (a : MvPolynomial σ K) :
    comp (scaleW q w) (q * δ) a = comp w δ a := by
  classical
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [comp_eq, comp_eq, weightedHomogeneousComponent_apply, weightedHomogeneousComponent_apply]
  refine Finset.sum_congr (Finset.filter_congr fun d _ => ?_) fun _ _ => rfl
  rw [weight_scaleW]
  exact mul_right_inj' hq'

end Scale

/-! ### The leading substitution -/

section Leading

variable {σ K S : Type*} [Fintype σ] [CommRing K] [CommRing S] [Algebra K S] {w : σ → ℤ}

/-- The top-degree part of `Γ q p ∘ ρ`. -/
noncomputable abbrev leadSub (w : σ → ℤ) (q : ℕ) (hq : 0 < q) (p : ℤ)
    (ρ : MvPolynomial σ K →ₐ[K] Polynomial (LaurentSeries S)) :
    MvPolynomial σ K →ₐ[K] Polynomial S :=
  topHom (scaleW q w) ((Γ K S q hq p).comp ρ)

omit [Fintype σ] in
theorem leadSub_X (q : ℕ) (hq : 0 < q) (p : ℤ)
    (ρ : MvPolynomial σ K →ₐ[K] Polynomial (LaurentSeries S)) (j : σ) :
    leadSub w q hq p ρ (X j) = (Γ K S q hq p (ρ (X j))).coeff (-((q : ℤ) * w j)) := by
  simp [leadSub, topHom, scaleW]

/-- **Lemma 2.3 (leading substitution).** -/
theorem leading_substitution (κ : MvPolynomial σ K →ₐ[K] LaurentSeries S)
    (hκ : ∀ j, LBdd (-w j) (κ (X j)))
    (ρ : MvPolynomial σ K →ₐ[K] Polynomial (LaurentSeries S))
    (h0 : ∀ a, (ρ a).coeff 0 = κ a) (hne : ∃ a, ρ a ≠ Polynomial.C (κ a)) :
    ∃ (q : ℕ) (hq : 0 < q) (p : ℤ),
      (∀ j, LBdd (-scaleW q w j) (Γ K S q hq p (ρ (X j)))) ∧
      (∀ a, (leadSub w q hq p ρ a).coeff 0 = topHom w κ a) ∧
      ∃ j, leadSub w q hq p ρ (X j) ≠ Polynomial.C (topHom w κ (X j)) := by
  classical
  -- Some generator is moved.
  obtain ⟨j₀, hj₀⟩ : ∃ j, ρ (X j) ≠ Polynomial.C (κ (X j)) := by
    by_contra! h
    obtain ⟨a, ha⟩ := hne
    apply ha
    have : ρ = (IsScalarTower.toAlgHom K (LaurentSeries S) (Polynomial (LaurentSeries S))).comp κ :=
      MvPolynomial.algHom_ext fun j => by
        rw [h j, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
    rw [this, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  -- Some coefficient of positive degree is non-zero.
  obtain ⟨i₀, hi₀, hc₀⟩ : ∃ i, 1 ≤ i ∧ (ρ (X j₀)).coeff i ≠ 0 := by
    by_contra! h
    apply hj₀
    refine Polynomial.ext fun i => ?_
    rcases i with _ | i
    · rw [h0, Polynomial.coeff_C_zero]
    · rw [h (i + 1) (by omega), Polynomial.coeff_C, if_neg (by omega)]
  -- the pairs `(j, i)` with `i ≥ 1` and `ρᵢ(X j) ≠ 0`
  set I : Finset (σ × ℕ) := Finset.univ.biUnion fun j =>
    ((ρ (X j)).support.filter (1 ≤ ·)).map ⟨(j, ·), fun _ _ h => (Prod.ext_iff.mp h).2⟩ with hIdef
  have memI : ∀ j i, (j, i) ∈ I ↔ 1 ≤ i ∧ (ρ (X j)).coeff i ≠ 0 := fun j i => by
    simp [hIdef, and_comm]
  let r : σ × ℕ → ℚ := fun ji =>
    ((-w ji.1 - ((ρ (X ji.1)).coeff ji.2).order : ℤ) : ℚ) / (ji.2 : ℚ)
  obtain ⟨jm, hjmI, hmax⟩ := I.exists_max_image r ⟨_, (memI j₀ i₀).mpr ⟨hi₀, hc₀⟩⟩
  set d := r jm with hd
  have hq : 0 < d.den := d.den_pos
  have hdq : (d.num : ℚ) / d.den = d := Rat.num_div_den d
  -- The integer form of `r (j, i) ≤ d`.
  have key : ∀ j i, 1 ≤ i → (ρ (X j)).coeff i ≠ 0 →
      (-w j - ((ρ (X j)).coeff i).order) * (d.den : ℤ) ≤ d.num * i := by
    intro j i hi hc
    have h1 := hmax _ ((memI j i).mpr ⟨hi, hc⟩)
    rw [← hdq] at h1
    have hi' : (0 : ℚ) < i := by exact_mod_cast hi
    have hq' : (0 : ℚ) < d.den := by exact_mod_cast hq
    simp only [r] at h1
    rw [div_le_div_iff₀ hi' hq'] at h1
    exact_mod_cast h1
  refine ⟨d.den, hq, d.num, ?_, ?_, ?_⟩
  · -- the bound
    intro j k hk
    refine Polynomial.ext fun i => ?_
    rw [coeff_coeff_Γ, Polynomial.coeff_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [h0]
      refine LBdd.scale hq (hκ j) _ ?_
      simp only [scaleW] at hk
      push_cast; linarith
    · by_cases hc : (ρ (X j)).coeff i = 0
      · rw [hc, map_zero, HahnSeries.coeff_zero]
      · have hk' := key j i hi hc
        refine LBdd.scale hq (n := ((ρ (X j)).coeff i).order)
          (fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk) _ ?_
        simp only [scaleW] at hk
        nlinarith
  · -- the constant term
    intro a
    have hring : (Polynomial.constantCoeff.comp (leadSub w d.den hq d.num ρ).toRingHom) =
        (topHom w κ).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Polynomial.algebraMap_apply,
          Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
      · show ((leadSub w d.den hq d.num ρ) (X j)).coeff 0 = topHom w κ (X j)
        rw [leadSub_X, coeff_coeff_Γ, h0, topHom, aeval_X,
          show -((d.den : ℤ) * w j) - ((0 : ℕ) : ℤ) * d.num = d.den * (-w j) by push_cast; ring,
          coeff_scale_mul]
    exact congrArg (fun φ => φ a) hring
  · -- non-triviality
    obtain ⟨hi, hc⟩ := (memI jm.1 jm.2).mp hjmI
    refine ⟨jm.1, fun h => hc ?_⟩
    have heq : (-w jm.1 - ((ρ (X jm.1)).coeff jm.2).order) * (d.den : ℤ) = d.num * jm.2 := by
      have h1 : r jm = (d.num : ℚ) / d.den := hdq.symm
      have hi' : (0 : ℚ) < jm.2 := by exact_mod_cast hi
      have hq' : (0 : ℚ) < d.den := by exact_mod_cast hq
      simp only [r] at h1
      rw [div_eq_div_iff hi'.ne' hq'.ne'] at h1
      exact_mod_cast h1
    have h2 := congrArg (fun F : Polynomial S => F.coeff jm.2) h
    simp only [leadSub_X, coeff_coeff_Γ, Polynomial.coeff_C, if_neg (show jm.2 ≠ 0 by omega)]
      at h2
    have h3 : -((d.den : ℤ) * w jm.1) - (jm.2 : ℤ) * d.num =
        (d.den : ℤ) * ((ρ (X jm.1)).coeff jm.2).order := by linarith
    rw [h3, coeff_scale_mul] at h2
    exact absurd (HahnSeries.coeff_order_eq_zero.mp h2) hc

omit [Fintype σ] in
/-- The component bound for `Γ q p ∘ ρ`. -/
theorem lbdd_Γ_comp {ρ : MvPolynomial σ K →ₐ[K] Polynomial (LaurentSeries S)} {q : ℕ}
    (hq : 0 < q) {p : ℤ} (hρ : ∀ j, LBdd (-scaleW q w j) (Γ K S q hq p (ρ (X j))))
    {δ : ℤ} {a : MvPolynomial σ K} (ha : InFilt w δ a) :
    LBdd (-(q * δ)) (Γ K S q hq p (ρ a)) ∧
      (Γ K S q hq p (ρ a)).coeff (-(q * δ)) = leadSub w q hq p ρ (comp w δ a) := by
  have h := filtered ((Γ K S q hq p).comp ρ) hρ ((inFilt_scaleW hq).mpr ha)
  rwa [comp_scaleW hq] at h

omit [Fintype σ] in
/-- Elements fixed by `ρ` have their components fixed by the leading substitution. -/
theorem fixed_top (κ : MvPolynomial σ K →ₐ[K] LaurentSeries S)
    (ρ : MvPolynomial σ K →ₐ[K] Polynomial (LaurentSeries S)) {q : ℕ} (hq : 0 < q) (p : ℤ)
    (hρ : ∀ j, LBdd (-scaleW q w j) (Γ K S q hq p (ρ (X j))))
    {a : MvPolynomial σ K} (ha : ρ a = Polynomial.C (κ a)) {δ : ℤ} (hδ : InFilt w δ a) :
    leadSub w q hq p ρ (comp w δ a) = Polynomial.C ((κ a).coeff (-δ)) := by
  rw [← (lbdd_Γ_comp hq hρ hδ).2, ha, Γ_C, coeff_mapRingHom,
    show -((q : ℤ) * δ) = q * (-δ) by ring, coeff_scale_mul]

end Leading

/-- A homomorphism into `D[T]` with constant term the identity which fixes all generators is
trivial. -/
theorem eq_C_of_fixed_X {σ K : Type*} [CommRing K]
    (Θ : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K))
    (h : ∀ j, Θ (X j) = Polynomial.C (X j)) (a : MvPolynomial σ K) : Θ a = Polynomial.C a := by
  have : Θ = IsScalarTower.toAlgHom K (MvPolynomial σ K) (Polynomial (MvPolynomial σ K)) :=
    MvPolynomial.algHom_ext fun j => by
      rw [h j, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
  rw [this, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

end EtaleFibrations
