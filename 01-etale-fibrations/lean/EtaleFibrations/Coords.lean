/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.AlgIso
import EtaleFibrations.General
import EtaleFibrations.TrDeg

/-!
# Coordinates of `B_x` (paper, Lemma 3.1 and Proposition 3.5(i))

Let `k` be a field, `B = k[x, y, z, u]`, `P ∈ k[z]`, `e ∈ ℕ`, `m = deg P`, `Φ ∈ k[X₀, X₁, X₂]`, and
`F = Fφ P e Φ = y + x Φ(x, v, w)`. No hypothesis on `P` or `e` is needed.

* `sat_eq_top` (Lemma 3.1, `B_x = k[x^{±1}, y, v, w]`): if a subalgebra `D ∋ x` of `B` contains
  `y, v, w`, then every `b ∈ B` has `x^N b ∈ D`, because `p = x^(-em) (y w + Q(xᵉ, v))`,
  `z = x^(-e) (v - y p)` and `u = x^(-em) (w + p Δ(xᵉ, v, xᵉ z))` (`pow_mul_p`, `y_mul_p`,
  `pow_mul_u`).
* `algebraicIndependent_xyvw` (Lemma 3.1): `x, y, v, w` are algebraically independent, by (TD)
  (`EtaleFibrations.TrDeg`): `B` has transcendence degree `4` and `B ⊂ k[x, y, v, w][x⁻¹]`.
* `y_mem_adjoin`, `exists_aeval_eq_pow_mul`, `kappa_injective` (Proposition 3.5(i)):
  `y = F - x φ(x, v, w)`, so `B_x = k[x^{±1}, F, v, w]`, and (TD) shows that `x, F, v, w` are
  algebraically independent. Hence `θ_x : k[X₀^{±1}, X₁, X₂, X₃] → B_x`, `Xᵢ ↦ x, F, v, w`, is an
  isomorphism (`θxe`), which gives the maps `nu : B → S`, `x, F, v, w ↦ a, f, V, W` (`a` a unit),
  and `algHom_ext_of_isUnit_x` gives their uniqueness.
* `isStronglyResidualXVar` (Prop. 3.5(i)): `k[x]_x ⊗_{k[x]} B ≅ k[x]_x[X₀, X₁, X₂]` with
  `1 ⊗ F, 1 ⊗ v, 1 ⊗ w ↦ X₀, X₁, X₂`, so `F` is a strongly residual `x`-variable.
* `trivialOver_away_s` (`B_x = A_x^[2]`): for `A = k[s, t]` acting by `s ↦ x`, `t ↦ F`,
  `A_s ⊗_A B ≅ A_s[X₀, X₁]` with `1 ⊗ v, 1 ⊗ w ↦ X₀, X₁`.

Both isomorphisms are instances of `AlgIso.exists_tensorEquiv`.
-/

open MvPolynomial TensorProduct

set_option synthInstance.maxHeartbeats 400000

namespace EtaleFibrations

namespace Coords

open Fam AlgIso

/-! Shortcut instances. Mathlib's instance search for these is slow (about 0.3 s and 1 s), and they
are needed each time a localization of a polynomial ring, or a tensor product over a polynomial ring
with such a localization, is elaborated. They are defined by `inferInstance`, so they unfold
(reducibly) to the instances found by search, and the types below are the usual ones. -/

noncomputable local instance instDistribMulActionSelf {k : Type*} [Field k] {σ : Type*} :
    DistribMulAction (MvPolynomial σ k) (MvPolynomial σ k) :=
  inferInstance

noncomputable local instance instModuleAwayX0 {k : Type*} [Field k] (d : ℕ) [NeZero d] :
    Module (MvPolynomial (Fin d) k) (Localization.Away (X 0 : MvPolynomial (Fin d) k)) :=
  inferInstance

/-- A statement about all four indices of `Fin 4`. -/
theorem fin4_forall {Q : Fin 4 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) :
    ∀ j, Q j := by
  intro j; fin_cases j; exacts [h0, h1, h2, h3]

/-- Applying a function to the entries of a vector of length `3`. -/
theorem comp_vec3 {S T : Type*} (φ : T → S) (a b c : T) :
    (fun i => φ (![a, b, c] i)) = ![φ a, φ b, φ c] := by
  funext i; fin_cases i <;> rfl

section Bx

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

theorem Qg_mem {S : Type*} [CommRing S] [Algebra k S] {D : Subalgebra k S} {a b : S} (ha : a ∈ D)
    (hb : b ∈ D) : Qg P a b ∈ D :=
  D.sum_mem fun _ _ =>
    D.mul_mem (D.mul_mem (D.algebraMap_mem _) (D.pow_mem ha _)) (D.pow_mem hb _)

theorem Δg_mem {S : Type*} [CommRing S] [Algebra k S] {D : Subalgebra k S} {a b₁ b₂ : S}
    (ha : a ∈ D) (hb₁ : b₁ ∈ D) (hb₂ : b₂ ∈ D) : Δg P a b₁ b₂ ∈ D :=
  D.sum_mem fun _ _ => D.mul_mem (D.mul_mem (D.algebraMap_mem _) (D.pow_mem ha _))
    (D.sum_mem fun _ _ => D.mul_mem (D.pow_mem hb₁ _) (D.pow_mem hb₂ _))

/-- `x^(em) p = y w + Q(xᵉ, v)` (Lemma 3.1). -/
theorem pow_mul_p : (x : MvPolynomial (Fin 4) k) ^ (e * P.natDegree) * p P =
    y * w P e + Qg P (x ^ e) (v P e) := by
  have h := y_mul_w P e
  rw [Q_eq_Qg] at h
  linear_combination -h

/-- `y p = v - xᵉ z`. -/
theorem y_mul_p : (y : MvPolynomial (Fin 4) k) * p P = v P e - x ^ e * z := by rw [v]; ring

/-- `x^(em) u = w + p Δ(xᵉ, v, xᵉ z)`. -/
theorem pow_mul_u : (x : MvPolynomial (Fin 4) k) ^ (e * P.natDegree) * u =
    w P e + p P * Δg P (x ^ e) (v P e) (x ^ e * z) := by
  rw [w, Δ_eq_Δg]; ring

/-- `y u = p - P(z)`. -/
theorem y_mul_u : (y : MvPolynomial (Fin 4) k) * u = p P - Polynomial.aeval z P := by
  rw [p, Pz]; ring

/-- **Lemma 3.1** (`B_x = k[x^{±1}, y, v, w]`): if a subalgebra `D ∋ x` of `B` contains `y`, `v`
and `w`, then every `b ∈ B` has `x^N b ∈ D`. The equations `p = x^(-em) (y w + Q(xᵉ, v))`,
`z = x^(-e) (v - y p)` and `u = x^(-em) (w + p Δ(xᵉ, v, xᵉ z))` put `p`, `z`, `u`, in this order,
in `D[x⁻¹]`. -/
theorem sat_eq_top {D : Subalgebra k (MvPolynomial (Fin 4) k)} (hx : x ∈ D) (hy : y ∈ D)
    (hv : v P e ∈ D) (hw : w P e ∈ D) : TrDeg.sat D x hx = ⊤ := by
  set S := TrDeg.sat D x hx
  have hxS : x ∈ S := TrDeg.le_sat hx
  have hyS : y ∈ S := TrDeg.le_sat hy
  have hvS : v P e ∈ S := TrDeg.le_sat hv
  have hwS : w P e ∈ S := TrDeg.le_sat hw
  have hp : p P ∈ S := by
    refine TrDeg.mem_sat_of_pow_mul (e * P.natDegree) ?_
    rw [pow_mul_p]
    exact S.add_mem (S.mul_mem hyS hwS) (Qg_mem P (S.pow_mem hxS e) hvS)
  have hz : z ∈ S := by
    refine TrDeg.mem_sat_of_pow_mul e ?_
    rw [show x ^ e * z = v P e - y * p P by rw [y_mul_p]; ring]
    exact S.sub_mem hvS (S.mul_mem hyS hp)
  have hu : u ∈ S := by
    refine TrDeg.mem_sat_of_pow_mul (e * P.natDegree) ?_
    rw [pow_mul_u]
    exact S.add_mem hwS
      (S.mul_mem hp (Δg_mem P (S.pow_mem hxS e) hvS (S.mul_mem (S.pow_mem hxS e) hz)))
  refine eq_top_iff.mpr fun b _ => ?_
  exact TrDeg.map_mem_of_forall_X (AlgHom.id k _) (fin4_forall hxS hyS hz hu) b

/-- (TD) for `a = (x, a₁, v, w)` in `B`: if `y ∈ k[a]`, then `B ⊂ k[a][x⁻¹]` (`sat_eq_top`), `B`
has transcendence degree `4`, so `a` is algebraically independent. -/
theorem algebraicIndependent_of_y_mem {a : Fin 4 → MvPolynomial (Fin 4) k} (h0 : a 0 = x)
    (hy : y ∈ Algebra.adjoin k (Set.range a)) (h2 : a 2 = v P e) (h3 : a 3 = w P e) :
    AlgebraicIndependent k a := by
  have hx : x ∈ Algebra.adjoin k (Set.range a) := Algebra.subset_adjoin ⟨0, h0⟩
  have hS := sat_eq_top P e hx hy (Algebra.subset_adjoin ⟨2, h2⟩)
    (Algebra.subset_adjoin ⟨3, h3⟩)
  exact TrDeg.algebraicIndependent_of_pow_mul_mem (MvPolynomial.algebraicIndependent_X (Fin 4) k)
    hx (X_ne_zero 0) fun c => (TrDeg.mem_sat (hs := hx)).mp (hS ▸ Algebra.mem_top)

/-- **Lemma 3.1** (algebraic independence): `x`, `y`, `v`, `w` are algebraically independent. -/
theorem algebraicIndependent_xyvw :
    AlgebraicIndependent k ![(x : MvPolynomial (Fin 4) k), y, v P e, w P e] :=
  algebraicIndependent_of_y_mem P e rfl (Algebra.subset_adjoin ⟨1, rfl⟩) rfl rfl

/-- `y = F - x φ(x, v, w) ∈ k[x, F, v, w]`. -/
theorem y_mem_adjoin :
    y ∈ Algebra.adjoin k (Set.range ![x, Fφ P e Φ, v P e, w P e]) := by
  set D := Algebra.adjoin k (Set.range ![x, Fφ P e Φ, v P e, w P e])
  have hx : x ∈ D := Algebra.subset_adjoin ⟨0, rfl⟩
  have hφ : aeval ![x, v P e, w P e] Φ ∈ D := TrDeg.aeval_mem (fun i => by
    fin_cases i
    exacts [hx, Algebra.subset_adjoin ⟨2, rfl⟩, Algebra.subset_adjoin ⟨3, rfl⟩]) Φ
  rw [show (y : MvPolynomial (Fin 4) k) = Fφ P e Φ - x * aeval ![x, v P e, w P e] Φ by
    rw [Fφ]; ring]
  exact D.sub_mem (Algebra.subset_adjoin ⟨1, rfl⟩) (D.mul_mem hx hφ)

/-- **Proposition 3.5(i)** (algebraic independence): the elements `x`, `F`, `v`, `w` of `B` are
algebraically independent over `k`: `y = F - x φ(x, v, w)`, so `B_x = k[x^{±1}, F, v, w]`, and (TD)
applies. -/
theorem kappa_injective :
    Function.Injective
      (aeval ![x, Fφ P e Φ, v P e, w P e] :
        MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k) :=
  algebraicIndependent_of_y_mem P e rfl (y_mem_adjoin P e Φ) rfl rfl

/-- **Proposition 3.5(i)** (`B_x = k[x^{±1}, F, v, w]`, in `B`): for every `b ∈ B`, some `xᴺ b` is a
polynomial over `k` in `x`, `F`, `v`, `w`. -/
theorem exists_aeval_eq_pow_mul (b : MvPolynomial (Fin 4) k) :
    ∃ (N : ℕ) (a : MvPolynomial (Fin 4) k),
      aeval ![x, Fφ P e Φ, v P e, w P e] a = x ^ N * b := by
  have hx : x ∈ Algebra.adjoin k (Set.range ![x, Fφ P e Φ, v P e, w P e]) :=
    Algebra.subset_adjoin ⟨0, rfl⟩
  have hS := sat_eq_top P e hx (y_mem_adjoin P e Φ) (Algebra.subset_adjoin ⟨2, rfl⟩)
    (Algebra.subset_adjoin ⟨3, rfl⟩)
  obtain ⟨N, hN⟩ := (TrDeg.mem_sat (hs := hx)).mp (hS ▸ Algebra.mem_top (x := b))
  rw [Algebra.adjoin_range_eq_range_aeval] at hN
  obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp hN
  exact ⟨N, a, ha⟩

/-- Two `k`-algebra maps `B → S` which agree on `x`, `F`, `v`, `w`, and map `x` to a unit, are
equal: `xᴺ b` is a polynomial in `x, F, v, w` (`exists_aeval_eq_pow_mul`). -/
theorem algHom_ext_of_isUnit_x {S : Type*} [CommRing S] [Algebra k S]
    {φ ψ : MvPolynomial (Fin 4) k →ₐ[k] S} (hx : IsUnit (φ x))
    (h0 : φ x = ψ x) (h1 : φ (Fφ P e Φ) = ψ (Fφ P e Φ)) (h2 : φ (v P e) = ψ (v P e))
    (h3 : φ (w P e) = ψ (w P e)) : φ = ψ := by
  have hκ : φ.comp (aeval ![x, Fφ P e Φ, v P e, w P e]) =
      ψ.comp (aeval ![x, Fφ P e Φ, v P e, w P e]) :=
    MvPolynomial.algHom_ext (fin4_forall (by simpa) (by simpa) (by simpa) (by simpa))
  refine AlgHom.ext fun b => ?_
  obtain ⟨N, a, ha⟩ := exists_aeval_eq_pow_mul P e Φ b
  have h := AlgHom.congr_fun hκ a
  simp only [AlgHom.comp_apply, ha, map_mul, map_pow, ← h0] at h
  exact (hx.pow N).mul_left_cancel h

/-- The localization map `B → B_x`. -/
noncomputable abbrev ιB :
    MvPolynomial (Fin 4) k →ₐ[k] Localization.Away (X 0 : MvPolynomial (Fin 4) k) :=
  IsScalarTower.toAlgHom k _ _

theorem ιB_injective : Function.Injective (ιB (k := k)) :=
  IsLocalization.injective (M := Submonoid.powers (X 0))
    (Localization.Away (X 0 : MvPolynomial (Fin 4) k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero 0))

theorem isUnit_ιB_x : IsUnit (ιB (x : MvPolynomial (Fin 4) k)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- `θ_x : k[X₀^{±1}, X₁, X₂, X₃] → B_x`, `X₀, X₁, X₂, X₃ ↦ x, F, v, w` (both are
`Localization.Away X₀`). -/
noncomputable def θx :
    Localization.Away (X 0 : MvPolynomial (Fin 4) k) →ₐ[k]
      Localization.Away (X 0 : MvPolynomial (Fin 4) k) :=
  awayLift (ιB.comp (aeval ![x, Fφ P e Φ, v P e, w P e])) (by simpa using isUnit_ιB_x)

theorem θx_algebraMap (g : MvPolynomial (Fin 4) k) :
    θx P e Φ (algebraMap _ _ g) = ιB (aeval ![x, Fφ P e Φ, v P e, w P e] g) :=
  awayLift_algebraMap _ _ g

/-- **Proposition 3.5(i)**: `B_x = k[x^{±1}, F, v, w]` with `x, F, v, w` algebraically
independent, i.e. `θ_x` is bijective. -/
theorem θx_bijective : Function.Bijective (θx P e Φ) := by
  have ht : IsUnit (algebraMap (MvPolynomial (Fin 4) k)
      (Localization.Away (X 0 : MvPolynomial (Fin 4) k)) (X 0)) :=
    IsLocalization.Away.algebraMap_isUnit _
  refine ⟨TrDeg.injective_of_pow_mul_mem (IsScalarTower.toAlgHom k (MvPolynomial (Fin 4) k)
    (Localization.Away (X 0 : MvPolynomial (Fin 4) k))) _ ht (fun q => ?_) ?_,
    TrDeg.surjective_of_pow_mul_mem _ ht fun c => ?_⟩
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (X 0 : MvPolynomial (Fin 4) k) q
    exact ⟨n, (AlgHom.mem_range _).mpr ⟨a, by rw [IsScalarTower.coe_toAlgHom', ← ha, mul_comm]⟩⟩
  · have : (θx P e Φ).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 4) k)
        (Localization.Away (X 0 : MvPolynomial (Fin 4) k))) =
        ιB.comp (aeval ![x, Fφ P e Φ, v P e, w P e]) :=
      AlgHom.ext fun g => θx_algebraMap P e Φ g
    rw [this]
    exact ιB_injective.comp (kappa_injective P e Φ)
  · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (x : MvPolynomial (Fin 4) k) c
    obtain ⟨N, a, ha⟩ := exists_aeval_eq_pow_mul P e Φ b
    refine ⟨N + n, (AlgHom.mem_range _).mpr ⟨algebraMap _ _ a, ?_⟩⟩
    rw [θx_algebraMap, ha, θx_algebraMap, aeval_X]
    change ιB (x ^ N * b) = ιB x ^ (N + n) * c
    rw [map_mul, map_pow, pow_add, mul_assoc, mul_comm (ιB x ^ n) c]
    exact congrArg _ hb.symm

/-- `θ_x`, as an isomorphism. -/
noncomputable def θxe :
    Localization.Away (X 0 : MvPolynomial (Fin 4) k) ≃ₐ[k]
      Localization.Away (X 0 : MvPolynomial (Fin 4) k) :=
  AlgEquiv.ofBijective (θx P e Φ) (θx_bijective P e Φ)

/-- The `k`-algebra map `B → S` with `x, F, v, w ↦ a, f, V, W` (`a` a unit):
`B → B_x ≅ k[X₀^{±1}, X₁, X₂, X₃] → S`. -/
noncomputable def nu {S : Type*} [CommRing S] [Algebra k S] (a f V W : S) (ha : IsUnit a) :
    MvPolynomial (Fin 4) k →ₐ[k] S :=
  (awayLift (aeval ![a, f, V, W]) (by simpa using ha)).comp
    ((θxe P e Φ).symm.toAlgHom.comp ιB)

theorem nu_aeval {S : Type*} [CommRing S] [Algebra k S] {a f V W : S} {ha : IsUnit a}
    (g : MvPolynomial (Fin 4) k) :
    nu P e Φ a f V W ha (aeval ![x, Fφ P e Φ, v P e, w P e] g) = aeval ![a, f, V, W] g := by
  have h : (θxe P e Φ).symm (ιB (aeval ![x, Fφ P e Φ, v P e, w P e] g)) = algebraMap _ _ g :=
    (AlgEquiv.symm_apply_eq _).mpr (θx_algebraMap P e Φ g).symm
  rw [nu, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, h,
    awayLift_algebraMap]

theorem nu_X {S : Type*} [CommRing S] [Algebra k S] {a f V W : S} {ha : IsUnit a} (i : Fin 4) :
    nu P e Φ a f V W ha (![x, Fφ P e Φ, v P e, w P e] i) = ![a, f, V, W] i := by
  have := nu_aeval P e Φ (a := a) (f := f) (V := V) (W := W) (ha := ha) (X i)
  rwa [aeval_X, aeval_X] at this

theorem nu_x {S : Type*} [CommRing S] [Algebra k S] {a f V W : S} {ha : IsUnit a} :
    nu P e Φ a f V W ha x = a := nu_X P e Φ 0
theorem nu_F {S : Type*} [CommRing S] [Algebra k S] {a f V W : S} {ha : IsUnit a} :
    nu P e Φ a f V W ha (Fφ P e Φ) = f := nu_X P e Φ 1
theorem nu_v {S : Type*} [CommRing S] [Algebra k S] {a f V W : S} {ha : IsUnit a} :
    nu P e Φ a f V W ha (v P e) = V := nu_X P e Φ 2
theorem nu_w {S : Type*} [CommRing S] [Algebra k S] {a f V W : S} {ha : IsUnit a} :
    nu P e Φ a f V W ha (w P e) = W := nu_X P e Φ 3

end Bx

section Tensor

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

/-- The localization map `B → B_x`, as a function. -/
noncomputable abbrev ιx : MvPolynomial (Fin 4) k → Localization.Away (x : MvPolynomial (Fin 4) k) :=
  algebraMap _ _

/-- **Proposition 3.5(i)**: `F = y + x φ(x, v, w)` is a strongly residual `x`-variable of `B`:
`k[x]_x ⊗_{k[x]} B = k[x]_x[F, v, w]`. -/
theorem isStronglyResidualXVar : IsStronglyResidualXVar (Fφ P e Φ) := by
  have hι : IsUnit (incR ![(X 0 : MvPolynomial (Fin 4) k)] (Lx k) x) :=
    isUnit_incR (i := 0) (IsLocalization.Away.algebraMap_isUnit _)
  have h : IsUnit (C (algebraMap (MvPolynomial (Fin 1) k) (Lx k) (X 0)) :
      MvPolynomial (Fin 3) (Lx k)) :=
    (IsLocalization.Away.algebraMap_isUnit _).map C
  obtain ⟨φ, hφ⟩ := exists_tensorEquiv hι ![ιx (Fφ P e Φ), ιx (v P e), ιx (w P e)]
    (fun ψ hψ hb hc => algHom_ext_of_isUnit_x P e Φ hψ (hb _ _ (incR_g 0))
      (apply_eq_of_awayLift (hc 0)) (apply_eq_of_awayLift (hc 1)) (apply_eq_of_awayLift (hc 2)))
    (nu P e Φ (C (algebraMap (MvPolynomial (Fin 1) k) (Lx k) (X 0))) (X 0) (X 1) (X 2) h)
    (fun i => by rw [Fin.fin_one_eq_zero i]; exact nu_x ..)
    (by rw [nu_x]; exact h)
    (fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        awayLift_algebraMap]
      exacts [nu_F .., nu_v .., nu_w ..])
  exact ⟨⟨AlgEquiv.refl, 0, by simp [Fφ]⟩, φ.symm, (hφ 0).trans (awayLift_algebraMap _ _ _)⟩

/-- **Proposition 3.5(i)** (`B_x = A_x^[2]`): with `A = k[s, t]` acting on `B` by `s ↦ x`,
`t ↦ F`, `A_s ⊗_A B ≅ A_s[X₀, X₁]`, `1 ⊗ v, 1 ⊗ w ↦ X₀, X₁`. -/
theorem trivialOver_away_s :
    TrivialOver (MvPolynomial (Fin 2) k)
      (Fib k ![(x : MvPolynomial (Fin 4) k), Fφ P e Φ])
      (Localization.Away (X 0 : MvPolynomial (Fin 2) k)) 2 := by
  have hι : IsUnit (incR ![(x : MvPolynomial (Fin 4) k), Fφ P e Φ]
      (Localization.Away (X 0 : MvPolynomial (Fin 2) k)) x) :=
    isUnit_incR (i := 0) (IsLocalization.Away.algebraMap_isUnit _)
  have h : IsUnit (C (algebraMap (MvPolynomial (Fin 2) k) _ (X 0)) :
      MvPolynomial (Fin 2) (Localization.Away (X 0 : MvPolynomial (Fin 2) k))) :=
    (IsLocalization.Away.algebraMap_isUnit _).map C
  obtain ⟨φ, -⟩ := exists_tensorEquiv hι ![ιx (v P e), ιx (w P e)]
    (fun ψ hψ hb hc => algHom_ext_of_isUnit_x P e Φ hψ (hb _ _ (incR_g 0)) (hb _ _ (incR_g 1))
      (apply_eq_of_awayLift (hc 0)) (apply_eq_of_awayLift (hc 1)))
    (nu P e Φ (C (algebraMap (MvPolynomial (Fin 2) k) _ (X 0)))
      (C (algebraMap (MvPolynomial (Fin 2) k) _ (X 1))) (X 0) (X 1) h)
    (fun i => by fin_cases i; exacts [nu_x .., nu_F ..])
    (by rw [nu_x]; exact h)
    (fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, awayLift_algebraMap]
      exacts [nu_v .., nu_w ..])
  exact ⟨φ⟩

end Tensor

end Coords

end EtaleFibrations
