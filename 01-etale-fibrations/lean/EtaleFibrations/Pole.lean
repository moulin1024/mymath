/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Coords

/-!
# The pole lemma (paper, Lemma 4.2)

Let `K` be a field, `c ∈ K` non-zero, `m ≥ 2` and `e ≥ 1`, and let `p₀ = y u + c z^m`,
`v₀ = xᵉ z + y p₀` and `w₀ = (x^(em) p₀ - c v₀^m) / y`. Let `μ : K[X, Y, V, W] → B = K[x, y, z, u]`
be the homomorphism with image `S₀ = K[x, y, v₀, w₀]`. If `Θ` is a non-trivial substitution of `B`
which fixes `x` and `v₀`, then every element of `B` fixed by `Θ` lies in `S₀`
(`mem_range_of_fixed`; the proof uses only `m ≥ 1`).

`μ` is the map `aeval ![x, F, v, w]` of Lemma 3.1 for `P = c z^m` and `F = y` (`μ_eq`), so Lemma 3.1
(`Coords.kappa_injective`, `Coords.exists_aeval_eq_pow_mul`) says that `μ` is injective and that
`B ⊂ S₀[x⁻¹]`. Hence `μ` induces an isomorphism `K[X^{±1}, Y, V, W] ≅ B_x` (`μx`), and the
Laurent expansion `lam : B → K[Y, V, W]((ε))`, `x ↦ ε`, `y ↦ Y`, `v₀ ↦ V`, `w₀ ↦ W`, is
`B → B_x ≅ K[X^{±1}, Y, V, W] → K[Y, V, W]((ε))`, `X ↦ ε`; it is injective (`lam_injective`). The
grading of `B_x` by the order in `x` is the `ε`-adic one.

The divisibility step (`Hc_dvd_of_x_dvd`) is Gauss's lemma: the homomorphism `ψ : B → K(Y, V)`,
`x, z ↦ 0`, `y ↦ Y`, `u ↦ V / Y²`, kills `x` and `H(y, v₀, w₀) = x^(em) p₀` and maps `y`, `v₀` to
`Y`, `V`, so it maps `w₀` to `a = -c V^m / Y`, and `x ∣ G(y, v₀, w₀)` gives `G(Y, V, a) = 0`. Hence
`W - a` divides `G` in `K(Y, V)[W]`, and so does `H = Y W + c V^m = Y (W - a)`. As a polynomial in
`W` over `K[Y, V]`, `H` is primitive (`Y` and `c V^m` have no common prime factor), so `H` divides
`G` in `K[Y, V][W]` (`IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`).
-/

open MvPolynomial

attribute [-instance] HahnSeries.powerSeriesAlgebra

namespace EtaleFibrations

namespace Pole

open Fam

/-- A statement about all four indices of `Fin 4`. -/
theorem fin4_forall {Q : Fin 4 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) : ∀ j, Q j := by
  intro j; fin_cases j; exacts [h0, h1, h2, h3]

variable {K : Type*} [Field K] (c : K) (m e : ℕ)

/-- `μ : K[X, Y, V, W] → B`, with image `S₀ = K[x, y, v₀, w₀]`. -/
noncomputable def μ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval ![x, y, v₀ c m e, w₀ c m e]

@[simp] theorem μ_X0 : μ c m e (X 0) = x := by simp [μ]
@[simp] theorem μ_X1 : μ c m e (X 1) = y := by simp [μ]
@[simp] theorem μ_X2 : μ c m e (X 2) = v₀ c m e := by simp [μ]
@[simp] theorem μ_X3 : μ c m e (X 3) = w₀ c m e := by simp [μ]

/-! ### `μ` is the map of Lemma 3.1 for `P = c z^m` and `F = y` -/

/-- `P = c z^m`. -/
noncomputable abbrev Pc : Polynomial K := Polynomial.C c * Polynomial.X ^ m

theorem v_Pc : v (Pc c m) e = v₀ c m e := by simp [v, p, Pz, v₀, p₀]

theorem w_Pc (hc : c ≠ 0) : w (Pc c m) e = w₀ c m e := by
  refine mul_left_cancel₀ (X_ne_zero 1 : (y : MvPolynomial (Fin 4) K) ≠ 0) ?_
  have hd : (Pc c m).natDegree = m := Polynomial.natDegree_C_mul_X_pow m c hc
  rw [y_mul_w, y_mul_w₀, v_Pc, Q, hd,
    Finset.sum_eq_single m (by intro i _ hi; simp [Polynomial.coeff_X_pow, hi]) (by simp)]
  simp [p, Pz, p₀]

theorem μ_eq (hc : c ≠ 0) :
    μ c m e = aeval ![x, Fφ (Pc c m) e 0, v (Pc c m) e, w (Pc c m) e] := by
  rw [μ, v_Pc, w_Pc c m e hc]; simp [Fφ]

/-- Lemma 3.1: `x`, `y`, `v₀`, `w₀` are algebraically independent. -/
theorem μ_injective (hc : c ≠ 0) : Function.Injective (μ c m e) := by
  rw [μ_eq c m e hc]; exact Coords.kappa_injective _ _ _

/-- Lemma 3.1: `B ⊂ S₀[x⁻¹]`. -/
theorem exists_pow_mul_eq (hc : c ≠ 0) (b : MvPolynomial (Fin 4) K) :
    ∃ (N : ℕ) (a : MvPolynomial (Fin 4) K), μ c m e a = x ^ N * b := by
  rw [μ_eq c m e hc]; exact Coords.exists_aeval_eq_pow_mul _ _ _ b

/-- Lemma 3.1: `μ` induces an isomorphism `K[X^{±1}, Y, V, W] → B_x`. -/
theorem μx_bijective (hc : c ≠ 0) :
    Function.Bijective (Localization.awayMapₐ (μ c m e) (X 0)) := by
  refine ⟨Localization.awayMap_injective_iff.mpr fun a ha => ⟨0, ?_⟩,
    Localization.awayMap_surjective_iff.mpr fun b => ?_⟩
  · rw [pow_zero, one_mul]
    exact μ_injective c m e hc (ha.trans (map_zero _).symm)
  · obtain ⟨N, a, ha⟩ := exists_pow_mul_eq c m e hc b
    exact ⟨a, N, by simpa using ha⟩

/-- `K[X^{±1}, Y, V, W] ≅ B_x`, induced by `μ`. -/
noncomputable def μx (hc : c ≠ 0) :
    Localization.Away (X 0 : MvPolynomial (Fin 4) K) ≃ₐ[K] Localization.Away (μ c m e (X 0)) :=
  AlgEquiv.ofBijective _ (μx_bijective c m e hc)

/-! ### The Laurent embedding -/

section Laurent

variable (K)

/-- The uniformizer `ε` and its inverse. -/
noncomputable abbrev eps : LaurentSeries (MvPolynomial (Fin 3) K) := HahnSeries.single 1 1
noncomputable abbrev eps' : LaurentSeries (MvPolynomial (Fin 3) K) := HahnSeries.single (-1) 1
/-- The constants `Y`, `V`, `W`. -/
noncomputable abbrev cY : LaurentSeries (MvPolynomial (Fin 3) K) := HahnSeries.C (X 0)
noncomputable abbrev cV : LaurentSeries (MvPolynomial (Fin 3) K) := HahnSeries.C (X 1)
noncomputable abbrev cW : LaurentSeries (MvPolynomial (Fin 3) K) := HahnSeries.C (X 2)

variable {K}

theorem eps_mul_eps' : eps K * eps' K = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

/-- The expansion of `K[X, Y, V, W]` in `X`: `X ↦ ε`, `Y ↦ Y`, `V ↦ V`, `W ↦ W`. -/
noncomputable def kap : MvPolynomial (Fin 4) K →ₐ[K] LaurentSeries (MvPolynomial (Fin 3) K) :=
  aeval ![eps K, cY K, cV K, cW K]

theorem kap_X0 : kap (K := K) (X 0) = eps K := by rw [kap, aeval_X]; rfl
theorem kap_X1 : kap (K := K) (X 1) = cY K := by rw [kap, aeval_X]; rfl
theorem kap_X2 : kap (K := K) (X 2) = cV K := by rw [kap, aeval_X]; rfl
theorem kap_X3 : kap (K := K) (X 3) = cW K := by rw [kap, aeval_X]; rfl

section KapX

/-- Shortcut instance: Mathlib's instance search for it takes about 2 s. -/
noncomputable local instance instMonoidLaurent :
    Monoid (LaurentSeries (MvPolynomial (Fin 3) K)) :=
  (inferInstance : CommRing (LaurentSeries (MvPolynomial (Fin 3) K))).toMonoid

theorem isUnit_kap (a : Submonoid.powers (X 0 : MvPolynomial (Fin 4) K)) :
    IsUnit (kap (K := K) a) := by
  obtain ⟨n, hn⟩ := a.2
  have h : IsUnit (eps K) :=
    ⟨⟨eps K, eps' K, eps_mul_eps', (mul_comm (eps' K) (eps K)).trans eps_mul_eps'⟩, rfl⟩
  rw [← hn]
  simp only [map_pow, kap_X0]
  exact h.pow n

/-- The extension of `kap` to `K[X^{±1}, Y, V, W]`, with `X⁻¹ ↦ ε⁻¹`. -/
noncomputable def kapx :
    Localization.Away (X 0 : MvPolynomial (Fin 4) K) →ₐ[K] LaurentSeries (MvPolynomial (Fin 3) K) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0)) (f := kap) isUnit_kap

theorem kapx_algebraMap (a : MvPolynomial (Fin 4) K) :
    kapx (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 4) K)) a) = kap a :=
  IsLocalization.lift_eq _ a

end KapX

/-- The Laurent expansion of `B` in `x` (Lemma 3.1): the composite
`B → B_x ≅ K[X^{±1}, Y, V, W] → K[Y, V, W]((ε))`; it maps `x`, `y`, `v₀`, `w₀` to `ε`, `Y`, `V`,
`W`. -/
noncomputable def lam (hc : c ≠ 0) :
    MvPolynomial (Fin 4) K →ₐ[K] LaurentSeries (MvPolynomial (Fin 3) K) :=
  kapx.comp ((μx c m e hc).symm.toAlgHom.comp (IsScalarTower.toAlgHom K _ _))

theorem lam_comp_μ (hc : c ≠ 0) : (lam c m e hc).comp (μ c m e) = kap := by
  refine AlgHom.ext fun a => ?_
  have h : μx c m e hc (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 4) K)) a) =
      algebraMap _ (Localization.Away (μ c m e (X 0))) (μ c m e a) := by
    simp [μx, IsLocalization.Away.map, IsLocalization.map_eq]
  rw [AlgHom.comp_apply, lam, AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    ← h, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, AlgEquiv.symm_apply_apply, kapx_algebraMap]

theorem kap_eq (a : MvPolynomial (Fin 4) K) :
    kap a = HahnSeries.ofPowerSeries ℤ (MvPolynomial (Fin 3) K)
      ((finSuccEquiv K 3 a : Polynomial (MvPolynomial (Fin 3) K)) :
        PowerSeries (MvPolynomial (Fin 3) K)) := by
  have : (kap (K := K)).toRingHom = (HahnSeries.ofPowerSeries ℤ (MvPolynomial (Fin 3) K)).comp
      ((Polynomial.coeToPowerSeries.ringHom).comp (finSuccEquiv K 3).toAlgHom.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fin4_forall ?_ ?_ ?_ ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
      rw [← algebraMap_eq, AlgHom.commutes, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
        AlgEquiv.commutes, HahnSeries.algebraMap_apply, Polynomial.algebraMap_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    all_goals
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, Polynomial.coeToPowerSeries.ringHom_apply,
        kap_X0, kap_X1, kap_X2, kap_X3]
    · rw [finSuccEquiv_X_zero, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]
    · rw [show finSuccEquiv K 3 (X 1) = Polynomial.C (X 0) from finSuccEquiv_X_succ (j := 0),
        Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    · rw [show finSuccEquiv K 3 (X 2) = Polynomial.C (X 1) from finSuccEquiv_X_succ (j := 1),
        Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    · rw [show finSuccEquiv K 3 (X 3) = Polynomial.C (X 2) from finSuccEquiv_X_succ (j := 2),
        Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  exact congrArg (fun φ => φ a) this

theorem kap_injective : Function.Injective (kap (K := K)) := by
  intro a b h
  rw [kap_eq, kap_eq] at h
  exact (finSuccEquiv K 3).injective
    (Polynomial.coe_inj.mp (HahnSeries.ofPowerSeries_injective h))

theorem lam_injective (hc : c ≠ 0) : Function.Injective (lam c m e hc) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨N, a, ha⟩ := exists_pow_mul_eq c m e hc b
  have : kap a = kap 0 := by
    rw [← lam_comp_μ c m e hc, AlgHom.comp_apply, ha, map_mul, hb, mul_zero, map_zero]
  rw [kap_injective this, map_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ (X_ne_zero 0))

/-- The weights `(-1, 0, 0, 0)`, which grade by the order in `x`. -/
def wx : Fin 4 → ℤ := ![-1, 0, 0, 0]

theorem lbdd_kap_X : ∀ j : Fin 4, LBdd (-wx j) (kap (K := K) (X j)) :=
  fin4_forall (by rw [kap_X0]; exact LBdd.single (S := MvPolynomial (Fin 3) K) 1 1)
    (by rw [kap_X1]; exact LBdd.C (S := MvPolynomial (Fin 3) K) (X 0))
    (by rw [kap_X2]; exact LBdd.C (S := MvPolynomial (Fin 3) K) (X 1))
    (by rw [kap_X3]; exact LBdd.C (S := MvPolynomial (Fin 3) K) (X 2))

/-- Setting `X = 1`. -/
noncomputable def dehom : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval ![1, X 0, X 1, X 2]

theorem topHom_kap : topHom wx (kap (K := K)) = dehom := by
  refine MvPolynomial.algHom_ext (fin4_forall ?_ ?_ ?_ ?_) <;>
    simp [topHom, kap_X0, kap_X1, kap_X2, kap_X3, dehom, wx, HahnSeries.C_apply]

end Laurent

/-! ### Divisibility by `H = Y W + c V^m` (Gauss's lemma) -/

section Divisibility

/-- **Gauss's lemma**: if `p` is primitive over a unique factorization domain `R` and `p` divides
`q` over the fraction field of `R`, then `p` divides `q` over `R`. -/
theorem dvd_of_map_dvd {R F : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] {p q : Polynomial R} (hp : p.IsPrimitive)
    (h : p.map (algebraMap R F) ∣ q.map (algebraMap R F)) : p ∣ q := by
  letI : NormalizedGCDMonoid R := Classical.arbitrary _
  rcases eq_or_ne q 0 with rfl | hq
  · exact dvd_zero p
  have hc : algebraMap R F q.content ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (Polynomial.content_eq_zero_iff.not.mpr hq)
  rw [← hp.dvd_primPart_iff_dvd hq]
  refine hp.dvd_of_fraction_map_dvd_fraction_map (K := F) q.isPrimitive_primPart ?_
  rw [q.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C] at h
  exact (Polynomial.isUnit_C.mpr hc.isUnit).dvd_mul_left.mp h

/-- `H = Y W + c V^m` in `K[Y, V, W]`. -/
noncomputable def Hc : MvPolynomial (Fin 3) K := X 0 * X 2 + C c * X 1 ^ m

/-- The inclusion `K[Y, V, W] → K[X, Y, V, W]`. -/
noncomputable abbrev ιS : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 4) K := rename Fin.succ

/-- `K[Y, V, W] = K[Y, V][W]`. -/
noncomputable def toW : MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (renameEquiv K finSuccEquivLast).trans (optionEquivLeft K (Fin 2))

theorem toW_X0 : toW (X 0 : MvPolynomial (Fin 3) K) = Polynomial.C (X 0) := by
  rw [toW, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  exact optionEquivLeft_X_some (R := K) (S₁ := Fin 2) 0
theorem toW_X1 : toW (X 1 : MvPolynomial (Fin 3) K) = Polynomial.C (X 1) := by
  rw [toW, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  exact optionEquivLeft_X_some (R := K) (S₁ := Fin 2) 1
theorem toW_X2 : toW (X 2 : MvPolynomial (Fin 3) K) = Polynomial.X := by
  rw [toW, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  exact optionEquivLeft_X_none (R := K) (S₁ := Fin 2)

theorem toW_Hc :
    toW (Hc c m) = Polynomial.C (X 0) * Polynomial.X + Polynomial.C (C c * X 1 ^ m) := by
  rw [Hc, map_add, map_mul, map_mul, map_pow, toW_X0, toW_X1, toW_X2, ← algebraMap_eq,
    AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq, Polynomial.C_mul,
    Polynomial.C_pow]

/-- As a polynomial in `W` over `K[Y, V]`, `H = Y W + c V^m` is primitive: a common divisor of
`Y` and `c V^m` is a unit, because `Y` is prime and does not divide `c V^m`. -/
theorem isPrimitive_Hc (hc : c ≠ 0) : (toW (Hc c m)).IsPrimitive := by
  intro r hr
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
  have h1 := hr 1
  have h0 := hr 0
  rw [toW_Hc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, if_pos rfl,
    Polynomial.coeff_C_ne_zero one_ne_zero, add_zero] at h1
  rw [toW_Hc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, if_neg zero_ne_one,
    Polynomial.coeff_C_zero, zero_add] at h0
  obtain ⟨s, hs⟩ := h1
  refine ((X_prime (R := K) (i := (0 : Fin 2))).irreducible.isUnit_or_isUnit hs).resolve_right
    fun hu => hc ?_
  obtain ⟨t, ht⟩ := (show Associated r (X 0) from ⟨hu.unit, hs.symm⟩).symm.dvd.trans h0
  simpa using congrArg (eval ![0, 1]) ht

variable (K) in
/-- `K(Y, V)`. -/
abbrev T := FractionRing (MvPolynomial (Fin 2) K)

/-- The images of `Y` and `V` in `K(Y, V)`. -/
noncomputable abbrev tY : T K := algebraMap (MvPolynomial (Fin 2) K) (T K) (X 0)
noncomputable abbrev tV : T K := algebraMap (MvPolynomial (Fin 2) K) (T K) (X 1)

theorem tY_ne_zero : tY (K := K) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero 0)

/-- `ψ : B → K(Y, V)`, `x, z ↦ 0`, `y ↦ Y`, `u ↦ V / Y²`. It maps `v₀` to `V`. -/
noncomputable def ψ : MvPolynomial (Fin 4) K →ₐ[K] T K := aeval ![0, tY, 0, tV / tY ^ 2]

theorem ψ_v₀ (hm : 1 ≤ m) : ψ (v₀ c m e) = tV := by
  have := tY_ne_zero (K := K)
  simp [ψ, v₀, p₀, zero_pow (by omega : m ≠ 0)]
  field_simp

/-- `ψ ∘ μ` kills `H`, because `H(y, v₀, w₀) = x^(em) p₀`. -/
theorem ψ_μ_Hc (hm : 1 ≤ m) (he : 1 ≤ e) : ψ (μ c m e (ιS (Hc c m))) = 0 := by
  have h := y_mul_w₀ c m e
  have hμ : μ c m e (ιS (Hc c m)) = x ^ (e * m) * p₀ c m := by
    simp [Hc, μ]
    linear_combination h
  rw [hμ, map_mul, map_pow]
  simp [ψ, zero_pow (Nat.mul_ne_zero (by omega) (by omega) : e * m ≠ 0)]

/-- `ψ ∘ μ` on `K[Y, V, W]` is the evaluation at `(Y, V, ψ(w₀))`, which is the evaluation over
`K(Y, V)` of polynomials in `W` at `ψ(w₀)`. -/
theorem ψ_μ_ιS (hm : 1 ≤ m) (g : MvPolynomial (Fin 3) K) :
    ψ (μ c m e (ιS g)) = ((toW g).map (algebraMap (MvPolynomial (Fin 2) K) (T K))).eval
      (ψ (w₀ c m e)) := by
  have h : (ψ.comp (μ c m e)).comp ιS = ((Polynomial.aeval (ψ (w₀ c m e))).restrictScalars K).comp
      ((Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (T K))).comp
        toW.toAlgHom) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · simp [toW_X0, ψ]
    · simp [toW_X1, ψ_v₀ c m e hm]
    · simp [toW_X2]
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using AlgHom.congr_fun h g

/-- **Lemma 4.2**, divisibility step: if `x` divides `G(y, v₀, w₀)` in `B`, then
`H = Y W + c V^m` divides `G` in `K[Y, V, W]`. -/
theorem Hc_dvd_of_x_dvd (hc : c ≠ 0) (hm : 1 ≤ m) (he : 1 ≤ e) (G : MvPolynomial (Fin 3) K)
    (hG : (x : MvPolynomial (Fin 4) K) ∣ μ c m e (ιS G)) : Hc c m ∣ G := by
  set φ := algebraMap (MvPolynomial (Fin 2) K) (T K)
  set a := ψ (w₀ c m e)
  -- `ψ` maps `H(y, v₀, w₀)` to `Y a + c V^m = 0`, so `H = Y (W - a)` over `K(Y, V)`
  have hH : (toW (Hc c m)).map φ = Polynomial.C tY * (Polynomial.X - Polynomial.C a) := by
    have h := (ψ_μ_ιS c m e hm (Hc c m)).symm.trans (ψ_μ_Hc c m e hm he)
    rw [toW_Hc] at h ⊢
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h ⊢
    rw [eq_neg_of_add_eq_zero_right h, Polynomial.C_neg, Polynomial.C_mul, mul_sub,
      sub_eq_add_neg]
  -- `ψ` kills `x`, so `G(Y, V, a) = 0`
  have hroot : ((toW G).map φ).IsRoot a := by
    obtain ⟨b, hb⟩ := hG
    rw [Polynomial.IsRoot, ← ψ_μ_ιS c m e hm, hb, map_mul]
    simp [ψ]
  have hdvd : (toW (Hc c m)).map φ ∣ (toW G).map φ := by
    rw [hH]
    exact (Polynomial.isUnit_C.mpr tY_ne_zero.isUnit).mul_left_dvd.mpr
      (Polynomial.dvd_iff_isRoot.mpr hroot)
  simpa using map_dvd toW.symm (dvd_of_map_dvd (isPrimitive_Hc c m hc) hdvd)

end Divisibility

/-! ### Lemma 4.2 -/

section Main

variable {c m e}

theorem fse_ιS (g : MvPolynomial (Fin 3) K) : finSuccEquiv K 3 (ιS g) = Polynomial.C g :=
  AlgHom.congr_fun (show (finSuccEquiv K 3).toAlgHom.comp ιS = Polynomial.CAlgHom from
    MvPolynomial.algHom_ext fun i => by simp [finSuccEquiv_X_succ]) g

theorem inFilt_wx_zero (f : MvPolynomial (Fin 4) K) : InFilt wx 0 f := by
  have hg : ∀ i : Fin 4, InFilt wx 0 (X i : MvPolynomial (Fin 4) K) :=
    fin4_forall ((InFilt.X 0).mono (by simp [wx])) (InFilt.X 1) (InFilt.X 2) (InFilt.X 3)
  simpa using inFilt_aeval hg f

/-- **Lemma 4.2.** A non-trivial substitution of `B` which fixes `x` and `v₀` fixes only elements
of `S₀ = K[x, y, v₀, w₀]`. -/
theorem mem_range_of_fixed (hc : c ≠ 0) (hm : 2 ≤ m) (he : 1 ≤ e)
    (Θ : MvPolynomial (Fin 4) K →ₐ[K] Polynomial (MvPolynomial (Fin 4) K))
    (h0 : ∀ a, (Θ a).coeff 0 = a) (hne : ∃ a, Θ a ≠ Polynomial.C a)
    (hx : Θ x = Polynomial.C x) (hv : Θ (v₀ c m e) = Polynomial.C (v₀ c m e))
    {b : MvPolynomial (Fin 4) K} (hb : Θ b = Polynomial.C b) : b ∈ (μ c m e).range := by
  classical
  by_contra hbS
  have hpow : ∀ (N : ℕ) (b' : MvPolynomial (Fin 4) K),
      Θ (x ^ N * b') = Polynomial.C x ^ N * Θ b' := fun N b' => by rw [map_mul, map_pow, hx]
  -- `ρ = λ ∘ Θ ∘ μ`, a substitution of `S₀` with values in `B_x`
  set ρ : MvPolynomial (Fin 4) K →ₐ[K] Polynomial (LaurentSeries (MvPolynomial (Fin 3) K)) :=
    (Polynomial.mapAlgHom (lam c m e hc)).comp (Θ.comp (μ c m e)) with hρdef
  have hρ : ∀ a, ρ a = Polynomial.map (lam c m e hc) (Θ (μ c m e a)) := fun _ => rfl
  have hlμ : ∀ a, lam c m e hc (μ c m e a) = kap a := fun a => by
    rw [← AlgHom.comp_apply, lam_comp_μ c m e hc]
  have hρ0 : ∀ a, (ρ a).coeff 0 = kap a := fun a => by
    rw [hρ, Polynomial.coeff_map, h0]; exact hlμ a
  have hρfix : ∀ a, Θ (μ c m e a) = Polynomial.C (μ c m e a) → ρ a = Polynomial.C (kap a) :=
    fun a ha => by rw [hρ, ha, Polynomial.map_C]; exact congrArg Polynomial.C (hlμ a)
  have hρne : ∃ a, ρ a ≠ Polynomial.C (kap a) := by
    obtain ⟨b₀, hb₀⟩ := hne
    obtain ⟨N, a, ha⟩ := exists_pow_mul_eq c m e hc b₀
    refine ⟨a, fun h => hb₀ ?_⟩
    have h2 := Polynomial.map_injective _ (lam_injective c m e hc)
      (((hρ a).symm.trans h).trans (by rw [Polynomial.map_C]; exact congrArg _ (hlμ a).symm))
    rw [ha, hpow, Polynomial.C_mul, Polynomial.C_pow] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.C_ne_zero.mpr (X_ne_zero 0))) h2
  -- the leading substitution `Θ'` and the substitution `θ = Θ' ∘ ι` of `K[Y, V, W]`
  obtain ⟨q, hq, p, hbound, hconst, j, hj⟩ := leading_substitution kap lbdd_kap_X ρ hρ0 hρne
  rw [topHom_kap] at hconst hj
  set Θ' := leadSub wx q hq p ρ with hΘ'
  have hfixed : ∀ a, Θ (μ c m e a) = Polynomial.C (μ c m e a) → ∀ δ, InFilt wx δ a →
      Θ' (comp wx δ a) = Polynomial.C ((kap a).coeff (-δ)) :=
    fun a ha δ hδ => fixed_top kap ρ hq p hbound (hρfix a ha) hδ
  have hΘ'X0 : Θ' (X 0) = 1 := by
    have := hfixed (X 0) (by rw [μ_X0]; exact hx) (wx 0) (InFilt.X 0)
    rw [comp_X] at this
    rw [this]; simp [kap, wx]
  have hΘ'X2 : Θ' (X 2) = Polynomial.C (X 1) := by
    have := hfixed (X 2) (by rw [μ_X2]; exact hv) (wx 2) (InFilt.X 2)
    rw [comp_X] at this
    rw [this]; simp [kap, wx]
  set θ := Θ'.comp (ιS (K := K)) with hθdef
  have hΘ'eq : ∀ f, Θ' f = θ (dehom f) := fun f => AlgHom.congr_fun (show Θ' = θ.comp dehom from
    MvPolynomial.algHom_ext (fin4_forall (by simp [hΘ'X0, dehom]) (by simp [θ, dehom])
      (by simp [θ, dehom]) (by simp [θ, dehom]))) f
  have hθ0 : ∀ g, (θ g).coeff 0 = g := fun g => by
    rw [hθdef, AlgHom.comp_apply, hconst]
    exact AlgHom.congr_fun (show dehom.comp ιS = AlgHom.id K _ from
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [dehom]) g
  have hθtriv : ¬ ∀ i, θ (X i) = Polynomial.C (X i) := fun h =>
    hj (by rw [hΘ'eq, eq_C_of_fixed_X θ h])
  have hθV : θ (X 1) = Polynomial.C (X 1) := by simpa [θ] using hΘ'X2
  -- `xᴺ b = μ a` with `N` minimal; then `N ≥ 1` and `a = ι G + X E` with `G ≠ 0`, `x ∣ μ (ι G)`
  have hex : ∃ N a, μ c m e a = x ^ N * b := exists_pow_mul_eq c m e hc b
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  have hN : Nat.find hex ≠ 0 := fun h =>
    hbS ((AlgHom.mem_range _).mpr ⟨a, by rw [ha, h, pow_zero, one_mul]⟩)
  set G := (finSuccEquiv K 3 a).coeff 0 with hGdef
  obtain ⟨E, hE⟩ : ∃ E, a = ιS G + X 0 * E :=
    ⟨(finSuccEquiv K 3).symm (finSuccEquiv K 3 a).divX, (finSuccEquiv K 3).injective (by
      rw [map_add, map_mul, fse_ιS, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
      exact ((add_comm _ _).trans (Polynomial.X_mul_divX_add _)).symm)⟩
  have hμG : μ c m e (ιS G) = x * (x ^ (Nat.find hex - 1) * b - μ c m e E) := by
    have h1 := congrArg (μ c m e) hE
    rw [ha, map_add, map_mul, μ_X0, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN),
      pow_succ] at h1
    linear_combination -h1
  have hG0 : G ≠ 0 := fun hG => Nat.find_min hex (Nat.sub_one_lt hN) ⟨E, by
    rw [hG, map_zero, map_zero, eq_comm, mul_eq_zero] at hμG
    exact (sub_eq_zero.mp (hμG.resolve_left (X_ne_zero 0))).symm⟩
  have hHG := Hc_dvd_of_x_dvd c m e hc (by omega) he G ⟨_, hμG⟩
  -- `θ` fixes `G`, the leading coefficient of `b`
  have hθG : θ G = Polynomial.C G := by
    have h1 := hfixed a (by rw [ha, hpow, hb, Polynomial.C_mul, Polynomial.C_pow]) 0
      (inFilt_wx_zero a)
    have h2 := (filtered kap lbdd_kap_X (inFilt_wx_zero a)).2
    have h3 : (kap a).coeff ((0 : ℕ) : ℤ) = G := by
      rw [kap_eq, HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]
    rw [Nat.cast_zero] at h3
    rw [topHom_kap, neg_zero, h3] at h2
    rwa [neg_zero, h3, hΘ'eq, ← h2] at h1
  -- `θ` fixes `H`, then `Y W`, then `Y` and `W`
  obtain ⟨G₂, hG₂⟩ := hHG
  have hG₂0 : G₂ ≠ 0 := by rintro rfl; rw [mul_zero] at hG₂; exact hG0 hG₂
  have hHc0 : Hc c m ≠ 0 := fun h => hc (by simpa [Hc] using congrArg (eval ![0, 1, 0]) h)
  have hθH := (fixed_of_mul_fixed θ.toRingHom hθ0 hHc0 hG₂0 (by rw [← hG₂]; exact hθG)).1
  have hθYW : θ (X 0 * X 2) = Polynomial.C (X 0 * X 2) := by
    have : (X 0 * X 2 : MvPolynomial (Fin 3) K) = Hc c m - C c * X 1 ^ m := by rw [Hc]; ring
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hθH
    rw [this, map_sub, map_mul, map_pow, hθV, algHom_C, Polynomial.algebraMap_apply,
      algebraMap_eq, hθH, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
  have hYW := fixed_of_mul_fixed θ.toRingHom hθ0 (X_ne_zero 0) (X_ne_zero 2) hθYW
  exact hθtriv fun i => by fin_cases i; exacts [hYW.1, hθV, hYW.2]

end Main

end Pole

end EtaleFibrations
