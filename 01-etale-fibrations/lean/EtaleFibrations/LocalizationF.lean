/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Coords
import EtaleFibrations.Hensel
import EtaleFibrations.TrDeg

/-!
# `B_F` (paper, Lemma 3.6)

Let `k` be a field, `B = k[x, y, z, u]`, `F = Fφ P e Φ = y + x φ` with `φ = Φ(x, v, w)`,
`m = deg P` and `N = e (m + 1)`. The hypotheses `1 ≤ e` and `1 ≤ deg P` of the paper are not
needed.

* `R₀ = k[x, t^{±1}, v]` (`Localization.Away (X 1)` in `k[X₀, X₁, X₂]`); in `R₀[W]` put
  `Y(W) = t - x Φ(x, v, W)`, `Λ(W) = Y(W)² W + Y(W) Q(xᵉ, v) - x^(em) v` and
  `Σ(W) = W - t⁻² Λ(W)` (`Sig`). Modulo `x`, `Σ` does not involve `W` (`Sig_eq`), so the Hensel
  lemma (`EtaleFibrations.Hensel`) gives `W⋆ = Σ^{∘N}(0) ∈ R₀` (`Wst`) and `M ∈ R₀[J]` (`Mp`) with
  `Σ(W⋆ + x^N J) - W⋆ - x^N J = x^N M(J)`.
* In `B_F` (`BF`), `ρ : R₀ → B_F` maps `x, t, v` to `x, F, v`; since `Λ(w) = -x^N z`
  (`Lg_w`), the Hensel step (`Hensel.exists_eq`) gives `ζ ∈ B_F` with `w = W⋆ + x^N ζ`
  (`zeta_spec`) and `z = F² M(ζ)` (`z_eq`).
* `θ : R₀[Z] → B_F`, `Z ↦ ζ`, is an isomorphism (`θe`). It is surjective (`θ_surjective`): its
  image `C = k[x, F^{±1}, v, ζ]` contains `w`, `z` and `y = F - x φ(x, v, w)`; as `F` is a unit of
  `C` and `F - y ∈ x C`, `x^(em)` and `y` generate the unit ideal of `C`, and the relations
  `y p = v - xᵉ z`, `x^(em) p = y w + Q(xᵉ, v)`, `y u = p - P(z)`, `x^(em) u = w + p Δ(xᵉ, v, xᵉ z)`
  give `p, u ∈ C`. Since `B_F` has transcendence degree `4`, (TD) (`EtaleFibrations.TrDeg`) shows that
  `x, F, v, ζ` are algebraically independent (`algebraicIndependent_xFvζ`), so `θ` is injective
  (`θ_injective`; `R₀[Z] = k[x, t^{±1}, v, Z]` by `T₀_sat`).
* Universal form: a `k`-algebra map `φ : B → S` with `φ F` invertible is determined by `φ x`,
  `φ F`, `φ v` and the image of `ζ` (`hom_ext`, from surjectivity), and these values can be
  prescribed arbitrarily (`mu`, through `θe⁻¹`, with `F ↦` a unit).
* `trivialOver_away_t`, `trivialOver_line`, `fiber_ne_zero`: `A_t ⊗_A B ≅ A_t[v, ζ]`
  (`A = k[s, t]`, `s ↦ x`, `t ↦ F`), `k[t]_t ⊗_{k[t]} B ≅ k[t]_t[x, v, ζ]` and
  `B ⧸ (F - γ) ≅ k[x, v, ζ]` for `γ ≠ 0`, all from `AlgIso.exists_algEquiv`.
-/

open MvPolynomial TensorProduct

set_option synthInstance.maxHeartbeats 400000

namespace EtaleFibrations

namespace LocF

open Fam AlgIso

noncomputable local instance instDistribMulActionSelf {k : Type*} [Field k] {σ : Type*} :
    DistribMulAction (MvPolynomial σ k) (MvPolynomial σ k) :=
  inferInstance

noncomputable local instance instModuleAwayX0 {k : Type*} [Field k] (d : ℕ) [NeZero d] :
    Module (MvPolynomial (Fin d) k) (Localization.Away (X 0 : MvPolynomial (Fin d) k)) :=
  inferInstance

noncomputable local instance instModuleAwayX1 {k : Type*} [Field k] :
    Module (MvPolynomial (Fin 2) k) (Localization.Away (X 1 : MvPolynomial (Fin 2) k)) :=
  inferInstance

/-! ### `Λ` and `Σ` in any algebra -/

section Generic

variable {k : Type*} [CommRing k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)
variable {S : Type*} [CommRing S] [Algebra k S] {S' : Type*} [CommRing S'] [Algebra k S']

/-- `Λ(a, t, V, W) = Y² W + Y Q(aᵉ, V) - a^(em) V` with `Y = t - a Φ(a, V, W)`. -/
noncomputable def Lg (a t V W : S) : S :=
  (t - a * aeval ![a, V, W] Φ) ^ 2 * W + (t - a * aeval ![a, V, W] Φ) * Qg P (a ^ e) V -
    a ^ (e * P.natDegree) * V

/-- `Σ(a, t, t⁻¹, V, W) = W - t⁻² Λ(a, t, V, W)`. -/
noncomputable def Sg (a t ti V W : S) : S := W - ti ^ 2 * Lg P e Φ a t V W

theorem map_Lg (g : S →ₐ[k] S') (a t V W : S) :
    g (Lg P e Φ a t V W) = Lg P e Φ (g a) (g t) (g V) (g W) := by
  simp only [Lg, map_sub, map_add, map_mul, map_pow, map_Qg]
  rw [comp_aeval_apply, Coords.comp_vec3]

theorem map_Sg (g : S →ₐ[k] S') (a t ti V W : S) :
    g (Sg P e Φ a t ti V W) = Sg P e Φ (g a) (g t) (g ti) (g V) (g W) := by
  rw [Sg, map_sub, map_mul, map_pow, map_Lg, Sg]

/-- Modulo `a`, `Σ` does not involve `W`. -/
theorem Sg_decomp {a t ti V W : S} (h : t * ti = 1) :
    Sg P e Φ a t ti V W = -ti ^ 2 * (t * Qg P (a ^ e) V - a ^ (e * P.natDegree) * V) +
      a * (-ti ^ 2 * ((-2 * t * aeval ![a, V, W] Φ + a * aeval ![a, V, W] Φ ^ 2) * W -
        aeval ![a, V, W] Φ * Qg P (a ^ e) V)) := by
  rw [Sg, Lg]
  linear_combination (-(W * (1 + t * ti))) * h

end Generic

/-! ### The coefficient ring `R₀ = k[x, t^{±1}, v]` -/

section R0

variable (k : Type*) [Field k]

/-- `R₀ = k[x, t^{±1}, v]`: the localization of `k[X₀, X₁, X₂]` at `X₁`. -/
abbrev R₀ : Type _ := Localization.Away (X 1 : MvPolynomial (Fin 3) k)

/-- `x ∈ R₀`. -/
noncomputable def xR : R₀ k := algebraMap (MvPolynomial (Fin 3) k) (R₀ k) (X 0)
/-- `t ∈ R₀`. -/
noncomputable def tR : R₀ k := algebraMap (MvPolynomial (Fin 3) k) (R₀ k) (X 1)
/-- `v ∈ R₀`. -/
noncomputable def vR : R₀ k := algebraMap (MvPolynomial (Fin 3) k) (R₀ k) (X 2)
/-- `t⁻¹ ∈ R₀`. -/
noncomputable def tiR : R₀ k := IsLocalization.Away.invSelf (X 1 : MvPolynomial (Fin 3) k)

theorem tR_mul_tiR : tR k * tiR k = 1 := IsLocalization.Away.mul_invSelf _

variable {k}
variable {S : Type*} [CommRing S] [Algebra k S] {S' : Type*} [CommRing S'] [Algebra k S']

/-- The `k`-algebra map `R₀ → S` with `x, t, v ↦ a, f, V` (`f` a unit). -/
noncomputable def rho (a f V : S) (hf : IsUnit f) : R₀ k →ₐ[k] S :=
  awayLift (aeval ![a, f, V]) (by simpa using hf)

variable {a f V : S} {hf : IsUnit f}

@[simp] theorem rho_xR : rho a f V hf (xR k) = a := by simp [rho, xR]
@[simp] theorem rho_tR : rho a f V hf (tR k) = f := by simp [rho, tR]
@[simp] theorem rho_vR : rho a f V hf (vR k) = V := by simp [rho, vR]

/-- Maps out of `R₀` are determined by the images of `x`, `t`, `v`. -/
theorem R₀_hom_ext {g h : R₀ k →ₐ[k] S} (hx : g (xR k) = h (xR k)) (ht : g (tR k) = h (tR k))
    (hv : g (vR k) = h (vR k)) : g = h := by
  refine IsLocalization.algHom_ext (Submonoid.powers (X 1 : MvPolynomial (Fin 3) k)) ?_
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · exact hx
  · exact ht
  · exact hv

/-- `R₀[Z] → S`, extending `g : R₀ → S` by `Z ↦ s`. -/
noncomputable def evalHom (g : R₀ k →ₐ[k] S) (s : S) : Polynomial (R₀ k) →ₐ[k] S :=
  Polynomial.eval₂AlgHom' g s (fun _ => Commute.all _ _)

@[simp] theorem evalHom_C (g : R₀ k →ₐ[k] S) (s : S) (r : R₀ k) :
    evalHom g s (Polynomial.C r) = g r := by simp [evalHom]

@[simp] theorem evalHom_X (g : R₀ k →ₐ[k] S) (s : S) : evalHom g s Polynomial.X = s := by
  simp [evalHom]

theorem evalHom_apply (g : R₀ k →ₐ[k] S) (s : S) (p : Polynomial (R₀ k)) :
    evalHom g s p = p.eval₂ (g : R₀ k →+* S) s := rfl

/-- Maps out of `R₀[Z]` are determined by the images of `x`, `t`, `v`, `Z`. -/
theorem T₀_hom_ext {g h : Polynomial (R₀ k) →ₐ[k] S}
    (hx : g (Polynomial.C (xR k)) = h (Polynomial.C (xR k)))
    (ht : g (Polynomial.C (tR k)) = h (Polynomial.C (tR k)))
    (hv : g (Polynomial.C (vR k)) = h (Polynomial.C (vR k)))
    (hZ : g Polynomial.X = h Polynomial.X) : g = h :=
  Polynomial.algHom_ext' (R₀_hom_ext hx ht hv) hZ

end R0

/-! ### `Σ ∈ R₀[W]` and the Hensel data -/

section Sigma

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

/-- `Σ(W) = W - t⁻² Λ(W) ∈ R₀[W]`. -/
noncomputable def Sig : Polynomial (R₀ k) :=
  Sg P e Φ (Polynomial.C (xR k)) (Polynomial.C (tR k)) (Polynomial.C (tiR k))
    (Polynomial.C (vR k)) Polynomial.X

theorem Sig_eq : ∃ (σ₀ : R₀ k) (Sig₁ : Polynomial (R₀ k)),
    Sig P e Φ = Polynomial.C σ₀ + Polynomial.C (xR k) * Sig₁ := by
  have h : (Polynomial.C (tR k) * Polynomial.C (tiR k) : Polynomial (R₀ k)) = 1 := by
    rw [← map_mul, tR_mul_tiR, map_one]
  set A := (aeval ![Polynomial.C (xR k), Polynomial.C (vR k), Polynomial.X] Φ :
    Polynomial (R₀ k))
  refine ⟨-tiR k ^ 2 * (tR k * Qg P (xR k ^ e) (vR k) - xR k ^ (e * P.natDegree) * vR k),
    -Polynomial.C (tiR k) ^ 2 * ((-2 * Polynomial.C (tR k) * A + Polynomial.C (xR k) * A ^ 2) *
      Polynomial.X - A * Qg P (Polynomial.C (xR k) ^ e) (Polynomial.C (vR k))), ?_⟩
  rw [Sig, Sg_decomp P e Φ h]
  congr 1
  have := map_Qg (Polynomial.CAlgHom (R := k) (A := R₀ k)) P (xR k ^ e) (vR k)
  simp only [Polynomial.CAlgHom_apply, map_pow] at this
  simp only [map_mul, map_neg, map_pow, map_sub, this]

/-- `N = e (m + 1)`. -/
def N : ℕ := e * (P.natDegree + 1)

/-- `W⋆ = Σ^{∘N}(0) ∈ R₀`. -/
noncomputable abbrev Wst : R₀ k := Hensel.wStar (Sig P e Φ) (N P e)

/-- `M ∈ R₀[J]` with `Σ(W⋆ + x^N J) - W⋆ - x^N J = x^N M(J)` (`Hensel.M_spec`). -/
noncomputable abbrev Mp : Polynomial (R₀ k) := Hensel.M (Sig P e Φ) (xR k) (N P e)

variable {S : Type*} [CommRing S] [Algebra k S]

theorem evalHom_Sig (g : R₀ k →ₐ[k] S) (s : S) :
    evalHom g s (Sig P e Φ) = Sg P e Φ (g (xR k)) (g (tR k)) (g (tiR k)) (g (vR k)) s := by
  rw [Sig, map_Sg, evalHom_C, evalHom_C, evalHom_C, evalHom_C, evalHom_X]

/-- `Λ(w) = -x^N z` in `B`. -/
theorem Lg_w : Lg P e Φ x (Fφ P e Φ) (v P e) (w P e) = -(x ^ N P e * z) := by
  have hY : Fφ P e Φ - x * aeval ![x, v P e, w P e] Φ = y := by rw [Fφ]; ring
  have h := y_mul_w P e
  rw [Q_eq_Qg] at h
  have hv : v P e = x ^ e * z + y * p P := rfl
  rw [Lg, hY, N, mul_add, mul_one, pow_add]
  linear_combination y * h - x ^ (e * P.natDegree) * hv

end Sigma

/-! ### `B_F`, `ζ` and `θ : R₀[Z] → B_F` -/

section BF

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

/-- `B_F`, the localization of `B` at `F`. -/
abbrev BF : Type _ := Localization.Away (Fφ P e Φ : MvPolynomial (Fin 4) k)

/-- The localization map `B → B_F`. -/
noncomputable abbrev ιF : MvPolynomial (Fin 4) k →ₐ[k] BF P e Φ :=
  IsScalarTower.toAlgHom k (MvPolynomial (Fin 4) k) (BF P e Φ)

theorem isUnit_ιF_F : IsUnit (ιF P e Φ (Fφ P e Φ)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem Fφ_ne_zero : (Fφ P e Φ : MvPolynomial (Fin 4) k) ≠ 0 := by
  intro h
  have h1 : (aeval ![x, Fφ P e Φ, v P e, w P e] :
      MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k) (X 1) =
      aeval ![x, Fφ P e Φ, v P e, w P e] (0 : MvPolynomial (Fin 4) k) := by
    rw [aeval_X, map_zero]; exact h
  exact X_ne_zero 1 (Coords.kappa_injective P e Φ h1)

instance : IsDomain (BF P e Φ) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Fφ_ne_zero P e Φ))

theorem ιF_x_ne_zero : ιF P e Φ x ≠ 0 := by
  rw [← map_zero (ιF P e Φ)]
  exact (IsLocalization.injective (M := Submonoid.powers (Fφ P e Φ)) (BF P e Φ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Fφ_ne_zero P e Φ))).ne (X_ne_zero 0)

/-- `ρ : R₀ → B_F`, `x, t, v ↦ x, F, v`. -/
noncomputable def ρ : R₀ k →ₐ[k] BF P e Φ :=
  rho (ιF P e Φ x) (ιF P e Φ (Fφ P e Φ)) (ιF P e Φ (v P e)) (isUnit_ιF_F P e Φ)

@[simp] theorem ρ_xR : ρ P e Φ (xR k) = ιF P e Φ x := rho_xR
@[simp] theorem ρ_tR : ρ P e Φ (tR k) = ιF P e Φ (Fφ P e Φ) := rho_tR
@[simp] theorem ρ_vR : ρ P e Φ (vR k) = ιF P e Φ (v P e) := rho_vR

/-- The Hensel step (`Hensel.exists_eq`) at `w`: since `w - Σ(w) = -x^N t⁻² z`, `w = W⋆ + x^N ζ`
with `t⁻² z = M(ζ)`. -/
theorem exists_zeta : ∃ ζ : BF P e Φ,
    ιF P e Φ (w P e) = ρ P e Φ (Wst P e Φ) + ιF P e Φ x ^ N P e * ζ ∧
      ιF P e Φ z = ιF P e Φ (Fφ P e Φ) ^ 2 * evalHom (ρ P e Φ) ζ (Mp P e Φ) := by
  obtain ⟨σ₀, Sig₁, hS⟩ := Sig_eq P e Φ
  obtain ⟨ζ, hζ, hM⟩ := Hensel.exists_eq (ρ P e Φ : R₀ k →+* BF P e Φ) hS (N P e)
    (w := ιF P e Φ (w P e)) (c := -(ρ P e Φ (tiR k) ^ 2 * ιF P e Φ z)) (by
      rw [← evalHom_apply, evalHom_Sig, ρ_xR, ρ_tR, ρ_vR, Sg, ← map_Lg, Lg_w]
      simp only [RingHom.coe_coe, map_pow, ρ_xR, map_neg, map_mul]
      ring)
  simp only [RingHom.coe_coe, map_pow, ρ_xR] at hζ hM
  have ht : ιF P e Φ (Fφ P e Φ) * ρ P e Φ (tiR k) = 1 := by
    rw [← ρ_tR, ← map_mul, tR_mul_tiR, map_one]
  have h := (mul_eq_zero.mp hM).resolve_left (pow_ne_zero _ (ιF_x_ne_zero P e Φ))
  refine ⟨ζ, hζ, ?_⟩
  rw [evalHom_apply]
  linear_combination (-(ιF P e Φ (Fφ P e Φ)) ^ 2) * h -
    ιF P e Φ z * (1 + ιF P e Φ (Fφ P e Φ) * ρ P e Φ (tiR k)) * ht

/-- `ζ ∈ B_F` with `w = W⋆ + x^N ζ` (`zeta_spec`). -/
noncomputable def ζ : BF P e Φ := (exists_zeta P e Φ).choose

theorem zeta_spec : ιF P e Φ (w P e) = ρ P e Φ (Wst P e Φ) + ιF P e Φ x ^ N P e * ζ P e Φ :=
  (exists_zeta P e Φ).choose_spec.1

/-- `θ : R₀[Z] → B_F`, `x, t, v, Z ↦ x, F, v, ζ`. -/
noncomputable def θ : Polynomial (R₀ k) →ₐ[k] BF P e Φ := evalHom (ρ P e Φ) (ζ P e Φ)

@[simp] theorem θ_C (r : R₀ k) : θ P e Φ (Polynomial.C r) = ρ P e Φ r := evalHom_C ..
@[simp] theorem θ_X : θ P e Φ Polynomial.X = ζ P e Φ := evalHom_X ..

/-- `z = F² M(ζ)` in `B_F`. -/
theorem z_eq : ιF P e Φ z = ιF P e Φ (Fφ P e Φ) ^ 2 * θ P e Φ (Mp P e Φ) :=
  (exists_zeta P e Φ).choose_spec.2

end BF

/-! ### Lemma 3.6: `θ` is an isomorphism -/

section Iso

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

/-- From `c a + d Y = 1`, explicit `α, β` with `α aⁿ + β Y = 1`. -/
theorem pow_comaximal {S : Type*} [CommRing S] {a Y c d : S} (h : c * a + d * Y = 1) (n : ℕ) :
    c ^ n * a ^ n + (d * ∑ i ∈ Finset.range n, (c * a) ^ i) * Y = 1 := by
  have h' := mul_neg_geom_sum (c * a) n
  rw [mul_pow] at h'
  linear_combination h' + (∑ i ∈ Finset.range n, (c * a) ^ i) * h

theorem isUnit_C_tR : IsUnit (Polynomial.C (tR k)) :=
  (IsUnit.of_mul_eq_one (tiR k) (tR_mul_tiR k)).map Polynomial.C

/-- `j : k[X₀, X₁, X₂, X₃] → R₀[Z]`, `X₀, X₁, X₂, X₃ ↦ x, t, v, Z`. -/
noncomputable def jT : MvPolynomial (Fin 4) k →ₐ[k] Polynomial (R₀ k) :=
  aeval ![Polynomial.C (xR k), Polynomial.C (tR k), Polynomial.C (vR k), Polynomial.X]

/-- `R₀[Z] = k[x, t^{±1}, v, Z]`: every element of `R₀[Z]` times a power of `t` lies in
`k[x, t, v, Z]`, the image of `j`. -/
theorem T₀_sat (q : Polynomial (R₀ k)) :
    ∃ n : ℕ, Polynomial.C (tR k) ^ n * q ∈ (jT (k := k)).range := by
  have ht : Polynomial.C (tR k) ∈ (jT (k := k)).range := (AlgHom.mem_range _).mpr ⟨X 1, by simp [jT]⟩
  have hj : ∀ i : Fin 3, Polynomial.C (algebraMap (MvPolynomial (Fin 3) k) (R₀ k) (X i)) ∈
      (jT (k := k)).range := fun i => (AlgHom.mem_range _).mpr ⟨X (Fin.castSucc i), by
    fin_cases i <;> simp [jT, xR, tR, vR]⟩
  have hC (r : R₀ k) : Polynomial.C r ∈ TrDeg.sat _ _ ht := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (X 1 : MvPolynomial (Fin 3) k) r
    refine TrDeg.mem_sat_of_pow_mul n (TrDeg.le_sat ?_)
    rw [← map_pow, ← map_mul, mul_comm, tR, ha]
    exact TrDeg.map_mem_of_forall_X
      ((Polynomial.CAlgHom (R := k) (A := R₀ k)).comp (IsScalarTower.toAlgHom k _ (R₀ k)))
      (fun i => hj i) a
  have hX : Polynomial.X ∈ TrDeg.sat _ _ ht :=
    TrDeg.le_sat ((AlgHom.mem_range _).mpr ⟨X 3, by simp [jT]⟩)
  have hq : q ∈ TrDeg.sat _ _ ht := by
    induction q using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact add_mem hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact mul_mem h hX
  exact TrDeg.mem_sat.mp hq

theorem θ_comp_jT : (θ P e Φ).comp jT =
    aeval ![ιF P e Φ x, ιF P e Φ (Fφ P e Φ), ιF P e Φ (v P e), ζ P e Φ] :=
  MvPolynomial.algHom_ext (Coords.fin4_forall (by simp [jT]) (by simp [jT]) (by simp [jT])
    (by simp [jT]))

/-- **Lemma 3.6** (`B_F = k[x, F^{±1}, v, ζ]`): `θ` is surjective. Let `C = k[x, F^{±1}, v, ζ]`
be its image. Then `w = W⋆ + x^N ζ`, `z = F² M(ζ)` and `y = F - x φ(x, v, w)` lie in `C`. Since `F`
is a unit of `C` and `F - y ∈ x C`, the elements `x^(em)` and `y` generate the unit ideal of `C`;
so `y p = v - xᵉ z` and `x^(em) p = y w + Q(xᵉ, v)` give `p ∈ C`, and then `y u = p - P(z)` and
`x^(em) u = w + p Δ(xᵉ, v, xᵉ z)` give `u ∈ C`. Hence `B ⊂ C`, and `C = B_F`. -/
theorem θ_surjective : Function.Surjective (θ P e Φ) := by
  set C := (θ P e Φ).range
  set ι := ιF P e Φ
  have hρ (r : R₀ k) : ρ P e Φ r ∈ C := (AlgHom.mem_range _).mpr ⟨Polynomial.C r, θ_C P e Φ r⟩
  -- `C' = ι⁻¹(C) ⊂ B`
  set C' := C.comap ι
  have hx : x ∈ C' := by
    rw [Subalgebra.mem_comap, ← ρ_xR P e Φ]; exact hρ _
  have hF : Fφ P e Φ ∈ C' := by
    rw [Subalgebra.mem_comap, ← ρ_tR P e Φ]; exact hρ _
  have hv : v P e ∈ C' := by
    rw [Subalgebra.mem_comap, ← ρ_vR P e Φ]; exact hρ _
  have hζ : ζ P e Φ ∈ C := (AlgHom.mem_range _).mpr ⟨Polynomial.X, θ_X P e Φ⟩
  have hw : w P e ∈ C' := by
    rw [Subalgebra.mem_comap, zeta_spec]
    exact C.add_mem (hρ _) (C.mul_mem (C.pow_mem hx _) hζ)
  have hz : z ∈ C' := by
    rw [Subalgebra.mem_comap, z_eq]
    exact C.mul_mem (C.pow_mem hF 2) ((AlgHom.mem_range _).mpr ⟨_, rfl⟩)
  have hφ : aeval ![x, v P e, w P e] Φ ∈ C' :=
    TrDeg.aeval_mem (fun i => by fin_cases i; exacts [hx, hv, hw]) Φ
  have hy : y ∈ C' := by
    rw [show (y : MvPolynomial (Fin 4) k) = Fφ P e Φ - x * aeval ![x, v P e, w P e] Φ by
      rw [Fφ]; ring]
    exact C'.sub_mem hF (C'.mul_mem hx hφ)
  -- `x^(em)` and `y` generate the unit ideal of `C`
  have hti : ρ P e Φ (tiR k) ∈ C := hρ _
  have ht : ι (Fφ P e Φ) * ρ P e Φ (tiR k) = 1 := by
    rw [← ρ_tR P e Φ, ← map_mul, tR_mul_tiR, map_one]
  have hFφ : ι (Fφ P e Φ) = ι y + ι x * ι (aeval ![x, v P e, w P e] Φ) := by
    rw [← map_mul, ← map_add]; rfl
  have h1 : (ρ P e Φ (tiR k) * ι (aeval ![x, v P e, w P e] Φ)) * ι x +
      ρ P e Φ (tiR k) * ι y = 1 := by
    linear_combination ht - ρ P e Φ (tiR k) * hFφ
  have hcomax := pow_comaximal h1 (e * P.natDegree)
  have hα : (ρ P e Φ (tiR k) * ι (aeval ![x, v P e, w P e] Φ)) ^ (e * P.natDegree) ∈ C :=
    C.pow_mem (C.mul_mem hti hφ) _
  have hβ : ρ P e Φ (tiR k) * ∑ i ∈ Finset.range (e * P.natDegree),
      (ρ P e Φ (tiR k) * ι (aeval ![x, v P e, w P e] Φ) * ι x) ^ i ∈ C :=
    C.mul_mem hti (C.sum_mem fun _ _ => C.pow_mem (C.mul_mem (C.mul_mem hti hφ) hx) _)
  have hp : p P ∈ C' := by
    rw [Subalgebra.mem_comap]
    refine TrDeg.mem_of_add_eq_one (A := BF P e Φ) (C := C) hα hβ hcomax ?_ ?_
    · rw [← map_pow, ← map_mul, Coords.pow_mul_p]
      exact C'.add_mem (C'.mul_mem hy hw) (Coords.Qg_mem P (C'.pow_mem hx e) hv)
    · rw [← map_mul, Coords.y_mul_p P e]
      exact C'.sub_mem hv (C'.mul_mem (C'.pow_mem hx e) hz)
  have hu : u ∈ C' := by
    rw [Subalgebra.mem_comap]
    refine TrDeg.mem_of_add_eq_one (A := BF P e Φ) (C := C) hα hβ hcomax ?_ ?_
    · rw [← map_pow, ← map_mul, Coords.pow_mul_u]
      exact C'.add_mem hw
        (C'.mul_mem hp (Coords.Δg_mem P (C'.pow_mem hx e) hv (C'.mul_mem (C'.pow_mem hx e) hz)))
    · rw [← map_mul, Coords.y_mul_u]
      exact C'.sub_mem hp (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
        (Polynomial.aeval_mem_adjoin_singleton k z))
  have hB (b : MvPolynomial (Fin 4) k) : ι b ∈ C :=
    TrDeg.map_mem_of_forall_X (AlgHom.id k _) (D := C') (Coords.fin4_forall hx hy hz hu) b
  refine TrDeg.surjective_of_pow_mul_mem (A := BF P e Φ) (θ P e Φ) isUnit_C_tR fun c => ?_
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (Fφ P e Φ) c
  refine ⟨n, ?_⟩
  rw [θ_C, ρ_tR, mul_comm]
  exact (show c * ι (Fφ P e Φ) ^ n = ι b from hb) ▸ hB b

/-- **Lemma 3.6** (algebraic independence, by (TD)): `x`, `F`, `v`, `ζ` are algebraically
independent, since `B_F` has transcendence degree `4` and `B_F = k[x, F^{±1}, v, ζ]`. -/
theorem algebraicIndependent_xFvζ :
    AlgebraicIndependent k ![ιF P e Φ x, ιF P e Φ (Fφ P e Φ), ιF P e Φ (v P e), ζ P e Φ] := by
  have hinj : Function.Injective (ιF P e Φ) :=
    IsLocalization.injective (M := Submonoid.powers (Fφ P e Φ)) (BF P e Φ)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (Fφ_ne_zero P e Φ))
  have hF : ιF P e Φ (Fφ P e Φ) ∈ Algebra.adjoin k
      (Set.range ![ιF P e Φ x, ιF P e Φ (Fφ P e Φ), ιF P e Φ (v P e), ζ P e Φ]) :=
    Algebra.subset_adjoin ⟨1, Matrix.cons_val_one ..⟩
  have hsat (c : BF P e Φ) : ∃ n : ℕ, ιF P e Φ (Fφ P e Φ) ^ n * c ∈ Algebra.adjoin k
      (Set.range ![ιF P e Φ x, ιF P e Φ (Fφ P e Φ), ιF P e Φ (v P e), ζ P e Φ]) := by
    obtain ⟨n, hn⟩ := TrDeg.pow_mul_mem_range_comp (D := Polynomial (R₀ k))
      (t := Polynomial.C (tR k)) jT (θ P e Φ) T₀_sat (θ_surjective P e Φ) c
    rw [θ_comp_jT, θ_C, ρ_tR, ← Algebra.adjoin_range_eq_range_aeval] at hn
    exact ⟨n, hn⟩
  exact TrDeg.algebraicIndependent_of_pow_mul_mem (TrDeg.algebraicIndependent_of_injective hinj)
    hF (isUnit_ιF_F P e Φ).ne_zero hsat

/-- **Lemma 3.6** (injectivity of `θ`), from `algebraicIndependent_xFvζ` and `T₀_sat`. -/
theorem θ_injective : Function.Injective (θ P e Φ) :=
  TrDeg.injective_of_pow_mul_mem (D := Polynomial (R₀ k)) (t := Polynomial.C (tR k)) jT
    (θ P e Φ) isUnit_C_tR T₀_sat (by rw [θ_comp_jT]; exact algebraicIndependent_xFvζ P e Φ)

/-- **Lemma 3.6**: `B_F = k[x, F^{±1}, v, ζ]` with `x, F, v, ζ` algebraically independent:
`θ : R₀[Z] → B_F`, `R₀ = k[x, t^{±1}, v]`, `(x, t, v, Z) ↦ (x, F, v, ζ)`, is an isomorphism. -/
noncomputable def θe : Polynomial (R₀ k) ≃ₐ[k] BF P e Φ :=
  AlgEquiv.ofBijective (θ P e Φ) ⟨θ_injective P e Φ, θ_surjective P e Φ⟩

theorem θe_symm_ρ (r : R₀ k) : (θe P e Φ).symm (ρ P e Φ r) = Polynomial.C r :=
  (AlgEquiv.symm_apply_eq _).mpr (θ_C P e Φ r).symm

theorem θe_symm_ζ : (θe P e Φ).symm (ζ P e Φ) = Polynomial.X :=
  (AlgEquiv.symm_apply_eq _).mpr (θ_X P e Φ).symm

end Iso

/-! ### Universal property of `B_F` -/

section Universal

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)
variable {S : Type*} [CommRing S] [Algebra k S]

/-- **Lemma 3.6** (uniqueness): a `k`-algebra map `B → S` sending `F` to a unit is determined by the
images of `x`, `F`, `v` and of `ζ ∈ B_F`, since `θ` is surjective. -/
theorem hom_ext {φ ψ : MvPolynomial (Fin 4) k →ₐ[k] S} (hφ : IsUnit (φ (Fφ P e Φ)))
    (hψ : IsUnit (ψ (Fφ P e Φ))) (hx : φ x = ψ x) (hF : φ (Fφ P e Φ) = ψ (Fφ P e Φ))
    (hv : φ (v P e) = ψ (v P e)) (hζ : awayLift φ hφ (ζ P e Φ) = awayLift ψ hψ (ζ P e Φ)) :
    φ = ψ := by
  have h2 : (awayLift φ hφ).comp (θ P e Φ) = (awayLift ψ hψ).comp (θ P e Φ) := by
    refine T₀_hom_ext ?_ ?_ ?_ ?_ <;>
      simp only [AlgHom.comp_apply, θ_C, θ_X, ρ_xR, ρ_tR, ρ_vR, IsScalarTower.coe_toAlgHom',
        awayLift_algebraMap]
    exacts [hx, hF, hv, hζ]
  have h3 : awayLift φ hφ = awayLift ψ hψ := AlgHom.ext fun c => by
    obtain ⟨q, rfl⟩ := θ_surjective P e Φ c
    exact AlgHom.congr_fun h2 q
  exact AlgHom.ext fun b => apply_eq_of_awayLift (AlgHom.congr_fun h3 (algebraMap _ _ b))

/-- **Lemma 3.6** (freeness): the `k`-algebra map `B → B_F ≅ R₀[Z] → S` with `x, F, v ↦ a, f, V`
(`f` a unit) and `ζ ↦ Z`. -/
noncomputable def mu (a f V Z : S) (hf : IsUnit f) : MvPolynomial (Fin 4) k →ₐ[k] S :=
  (evalHom (rho a f V hf) Z).comp ((θe P e Φ).symm.toAlgHom.comp (ιF P e Φ))

variable {a f V Z : S} {hf : IsUnit f}

theorem mu_ρ (r : R₀ k) {b : MvPolynomial (Fin 4) k} (hb : ιF P e Φ b = ρ P e Φ r) :
    mu P e Φ a f V Z hf b = rho a f V hf r := by
  rw [mu, AlgHom.comp_apply, AlgHom.comp_apply, hb, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
    θe_symm_ρ, evalHom_C]

@[simp] theorem mu_x : mu P e Φ a f V Z hf x = a :=
  (mu_ρ P e Φ (xR k) (ρ_xR P e Φ).symm).trans rho_xR

@[simp] theorem mu_F : mu P e Φ a f V Z hf (Fφ P e Φ) = f :=
  (mu_ρ P e Φ (tR k) (ρ_tR P e Φ).symm).trans rho_tR

@[simp] theorem mu_v : mu P e Φ a f V Z hf (v P e) = V :=
  (mu_ρ P e Φ (vR k) (ρ_vR P e Φ).symm).trans rho_vR

theorem awayLift_mu_zeta (h : IsUnit (mu P e Φ a f V Z hf (Fφ P e Φ))) :
    awayLift (mu P e Φ a f V Z hf) h (ζ P e Φ) = Z := by
  have h1 : (evalHom (rho a f V hf) Z).comp (θe P e Φ).symm.toAlgHom =
      awayLift (mu P e Φ a f V Z hf) h :=
    awayLift_unique _ _ _ fun _ => rfl
  rw [← h1, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, θe_symm_ζ, evalHom_X]

end Universal

/-! ### The fibers and the trivializations (`AlgIso.exists_algEquiv`) -/

section Trivial

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

/-- **Lemma 3.6** (fibers over `γ ≠ 0`): `B ⧸ (F - γ) ≅ k[x, v, ζ] = k^[3]`, for every `e` and
`P`. -/
theorem fiber_ne_zero {γ : k} (hγ : γ ≠ 0) :
    Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.Fφ P e Φ - MvPolynomial.C γ}) ≃ₐ[k]
      MvPolynomial (Fin 3) k) := by
  let I := Ideal.span {Fφ P e Φ - MvPolynomial.C γ}
  have hF : Ideal.Quotient.mkₐ k I (Fφ P e Φ) = algebraMap k _ γ := by
    refine Eq.trans ?_ ((Ideal.Quotient.mkₐ k I).commutes γ)
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have hγ' : IsUnit (algebraMap k (MvPolynomial (Fin 3) k) γ) := (Ne.isUnit hγ).map _
  let μ := mu P e Φ (X 0) (algebraMap k _ γ) (X 1) (X 2) hγ'
  have hker : ∀ b ∈ I, μ b = 0 := fun b hb => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [map_mul, map_sub, mu_F, MvPolynomial.algHom_C, sub_self, mul_zero]
  have hΦ : ((Ideal.Quotient.liftₐ I μ hker).restrictScalars k).comp
      (Ideal.Quotient.mkₐ k I) = μ := Ideal.Quotient.liftₐ_comp I μ hker
  have hu : IsUnit (μ (Fφ P e Φ)) := by rw [mu_F]; exact hγ'
  have hι : IsUnit (Ideal.Quotient.mkₐ k I (Fφ P e Φ)) := hF ▸ (Ne.isUnit hγ).map _
  obtain ⟨φ, -⟩ := exists_algEquiv (Ideal.Quotient.mkₐ k I) hι
    (fun f hf => Ideal.Quotient.algHom_ext _ hf)
    ![algebraMap _ _ x, algebraMap _ _ (v P e), ζ P e Φ]
    (fun ψ hψ hb hc => hom_ext P e Φ hψ hι (apply_eq_of_awayLift (hc 0)) (hb _ _ hF)
      (apply_eq_of_awayLift (hc 1)) (hc 2))
    (Ideal.Quotient.liftₐ I μ hker) (by rw [← AlgHom.congr_fun hΦ] at hu; exact hu) fun i => by
      rw [awayLift_congr hΦ _ hu]
      fin_cases i
      · exact (awayLift_algebraMap _ _ _).trans (mu_x P e Φ)
      · exact (awayLift_algebraMap _ _ _).trans (mu_v P e Φ)
      · exact awayLift_mu_zeta P e Φ _
  exact ⟨φ⟩

/-- **Lemma 3.6** (line case): over `k[t]`, `t ↦ F`, `k[t]_t ⊗_{k[t]} B ≅ k[t]_t[x, v, ζ]`. -/
theorem trivialOver_line :
    TrivialOver (MvPolynomial (Fin 1) k) (Fib k ![Fam.Fφ P e Φ])
      (Localization.Away (X 0 : MvPolynomial (Fin 1) k)) 3 := by
  have ht := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (X 0 : MvPolynomial (Fin 1) k)) (X 0 : MvPolynomial (Fin 1) k)
  have hι : IsUnit (incR ![Fφ P e Φ] (Localization.Away (X 0 : MvPolynomial (Fin 1) k))
      (Fφ P e Φ)) := isUnit_incR (i := 0) ht
  obtain ⟨φ, -⟩ := exists_tensorEquiv hι ![algebraMap _ _ x, algebraMap _ _ (v P e), ζ P e Φ]
    (fun ψ hψ hb hc => hom_ext P e Φ hψ hι (apply_eq_of_awayLift (hc 0)) (hb _ _ (incR_g 0))
      (apply_eq_of_awayLift (hc 1)) (hc 2))
    (mu P e Φ (X 0) (C (algebraMap (MvPolynomial (Fin 1) k)
      (Localization.Away (X 0 : MvPolynomial (Fin 1) k)) (X 0))) (X 1) (X 2) (ht.map C))
    (fun i => by rw [Fin.fin_one_eq_zero i]; exact mu_F ..) (by rw [mu_F]; exact ht.map C)
    fun i => by
      fin_cases i
      · exact (awayLift_algebraMap _ _ _).trans (mu_x P e Φ)
      · exact (awayLift_algebraMap _ _ _).trans (mu_v P e Φ)
      · exact awayLift_mu_zeta P e Φ _
  exact ⟨φ⟩

/-- **Lemma 3.6** (`B_F = A_F^[2]`): with `A = k[s, t]` acting on `B` by `s ↦ x`, `t ↦ F`,
`A_t ⊗_A B ≅ A_t[v, ζ]`. -/
theorem trivialOver_away_t :
    TrivialOver (MvPolynomial (Fin 2) k) (Fib k ![Fam.x, Fam.Fφ P e Φ])
      (Localization.Away (X 1 : MvPolynomial (Fin 2) k)) 2 := by
  have ht := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (X 1 : MvPolynomial (Fin 2) k)) (X 1 : MvPolynomial (Fin 2) k)
  have hι : IsUnit (incR ![(x : MvPolynomial (Fin 4) k), Fφ P e Φ]
      (Localization.Away (X 1 : MvPolynomial (Fin 2) k)) (Fφ P e Φ)) := isUnit_incR (i := 1) ht
  obtain ⟨φ, -⟩ := exists_tensorEquiv hι ![algebraMap _ _ (v P e), ζ P e Φ]
    (fun ψ hψ hb hc => hom_ext P e Φ hψ hι (hb _ _ (incR_g 0)) (hb _ _ (incR_g 1))
      (apply_eq_of_awayLift (hc 0)) (hc 1))
    (mu P e Φ (C (algebraMap (MvPolynomial (Fin 2) k)
      (Localization.Away (X 1 : MvPolynomial (Fin 2) k)) (X 0)))
      (C (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (X 1 : MvPolynomial (Fin 2) k))
        (X 1))) (X 0) (X 1) (ht.map C))
    (fun i => by fin_cases i; exacts [mu_x .., mu_F ..]) (by rw [mu_F]; exact ht.map C)
    fun i => by
      fin_cases i
      · exact (awayLift_algebraMap _ _ _).trans (mu_v P e Φ)
      · exact awayLift_mu_zeta P e Φ _
  exact ⟨φ⟩

end Trivial

end LocF

end EtaleFibrations
