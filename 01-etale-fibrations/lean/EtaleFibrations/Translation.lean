/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Coords

/-!
# The translation automorphism (paper, Lemma 3.3)

Let `B = k[x, y, z, u]` and `B[T] = k[X₀, …, X₄]` with `T = X₄`; `B` embeds in `B[T]` by
`ι = rename Fin.castSucc`. Let `m = deg P` and `N = e (m + 1)`.

For `c ∈ k` put (all in `B[T]`)

* `Y = y + x^N c T`, `p' = p + xᵉ c T w`, `Z = z - c T (y w + x^(em) p')`,
* `U = (w + p' Δ(xᵉ, v, xᵉ Z)) / x^(em)`.

The division is exact: `Y (w + p' Δ(xᵉ, v, xᵉ Z)) = x^(em) (p' - P(Z))` (`Y_mul_num`), and `x`
is a prime element of `B[T]` which does not divide `Y`. The `k`-algebra endomorphism
`τ_c = (x, y, z, u, T) ↦ (x, Y, Z, U, T)` fixes `x`, `v`, `w` and `T`, maps `p` to `p'`, and
satisfies `Y τ_c(u) = p' - P(Z)`.

The group law `τ_{c'} ∘ τ_c = τ_{c + c'}` and `τ_0 = id` (`τc_comp`, `τc_zero`): both sides are
`k`-algebra endomorphisms of the domain `B[T]` which fix `x ≠ 0`, `v`, `w` and `T` and agree at
`y`, and such endomorphisms are equal (`algHom_ext_xyvwT`), because every element of `B` times a
power of `x` lies in `k[x, y, v, w]` (Lemma 3.1, `Coords.exists_aeval_eq_pow_mul` with `φ = 0`).
Hence each `τ_c` is an automorphism with inverse `τ_{-c}`; the automorphism `τ` of Lemma 3.3 is
`τ_1` (`Translation.tau`).
-/

open MvPolynomial

namespace EtaleFibrations

namespace Translation

variable {k : Type*} [Field k]

/-- The embedding `B → B[T]`. -/
noncomputable abbrev ι : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 5) k :=
  rename Fin.castSucc

variable (P : Polynomial k) (e : ℕ)

/-! ### The images of `p`, `v`, `w` in `B[T]` -/

theorem ι_p : ι (Fam.p P) = X 1 * X 3 + Polynomial.aeval (X 2 : MvPolynomial (Fin 5) k) P := by
  rw [Fam.p, Fam.Pz, map_add, map_mul, ← Polynomial.aeval_algHom_apply]
  simp

theorem ι_v : ι (Fam.v P e) = X 0 ^ e * X 2 + X 1 * ι (Fam.p P) := by
  rw [Fam.v]; simp

theorem ι_w : ι (Fam.w P e) = X 0 ^ (e * P.natDegree) * X 3 -
    ι (Fam.p P) * Fam.Δg P (X 0 ^ e : MvPolynomial (Fin 5) k) (ι (Fam.v P e)) (X 0 ^ e * X 2) := by
  rw [Fam.w, Fam.Δ_eq_Δg, map_sub, map_mul, map_mul, Fam.map_Δg]; simp

theorem ι_y_mul_w : X 1 * ι (Fam.w P e) = X 0 ^ (e * P.natDegree) * ι (Fam.p P) -
    Fam.Qg P (X 0 ^ e : MvPolynomial (Fin 5) k) (ι (Fam.v P e)) := by
  have h := congrArg ι (Fam.y_mul_w P e)
  rw [Fam.Q_eq_Qg, map_sub, map_mul, map_mul, Fam.map_Qg] at h
  simpa using h

/-! ### The elements `Y`, `p'`, `Z`, `U` -/

variable (c : k)

/-- `Y = y + x^N c T`, `N = e (m + 1)`. -/
noncomputable def Y : MvPolynomial (Fin 5) k :=
  X 1 + X 0 ^ (e * (P.natDegree + 1)) * (C c * X 4)

/-- `p' = p + xᵉ c T w`. -/
noncomputable def p' : MvPolynomial (Fin 5) k :=
  ι (Fam.p P) + X 0 ^ e * (C c * X 4) * ι (Fam.w P e)

/-- `Z = z - c T (y w + x^(em) p')`. -/
noncomputable def Z : MvPolynomial (Fin 5) k :=
  X 2 - C c * X 4 * (X 1 * ι (Fam.w P e) + X 0 ^ (e * P.natDegree) * p' P e c)

/-- `Δ(xᵉ, v, xᵉ Z)`. -/
noncomputable def Dl : MvPolynomial (Fin 5) k :=
  Fam.Δg P (X 0 ^ e) (ι (Fam.v P e)) (X 0 ^ e * Z P e c)

/-- `x^(em) p' = Y w + Q(xᵉ, v)`. -/
theorem pow_mul_p' : X 0 ^ (e * P.natDegree) * p' P e c =
    Y P e c * ι (Fam.w P e) + Fam.Qg P (X 0 ^ e) (ι (Fam.v P e)) := by
  have h := ι_y_mul_w P e
  rw [p', Y]
  linear_combination (-1 : MvPolynomial (Fin 5) k) * h

/-- `v - xᵉ Z = Y p'`. -/
theorem v_sub_Z : ι (Fam.v P e) - X 0 ^ e * Z P e c = Y P e c * p' P e c := by
  rw [ι_v, Z, Y, p']
  ring

/-- `Y (w + p' Δ(xᵉ, v, xᵉ Z)) = x^(em) (p' - P(Z))`. -/
theorem Y_mul_num : Y P e c * (ι (Fam.w P e) + p' P e c * Dl P e c) =
    X 0 ^ (e * P.natDegree) * (p' P e c - Polynomial.aeval (Z P e c) P) := by
  have h1 := Fam.Δg_mul P (X 0 ^ e : MvPolynomial (Fin 5) k) (ι (Fam.v P e)) (X 0 ^ e * Z P e c)
  have h2 := Fam.Qg_mul P (X 0 ^ e : MvPolynomial (Fin 5) k) (Z P e c)
  rw [v_sub_Z] at h1
  rw [Dl, mul_add, ← mul_assoc, mul_comm (Y P e c) (p' P e c), mul_assoc, ← mul_assoc,
    mul_comm (p' P e c), h1, h2, ← pow_mul]
  linear_combination (-1 : MvPolynomial (Fin 5) k) * pow_mul_p' P e c

theorem X0_not_dvd_Y : ¬ (X 0 : MvPolynomial (Fin 5) k) ∣ Y P e c := by
  rintro ⟨q, hq⟩
  have h := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0] : Fin 5 → k)) hq
  simp [Y] at h

theorem dvd_num : (X 0 : MvPolynomial (Fin 5) k) ^ (e * P.natDegree) ∣
    ι (Fam.w P e) + p' P e c * Dl P e c :=
  (X_prime (σ := Fin 5) (R := k) (i := 0)).pow_dvd_of_dvd_mul_left _ (X0_not_dvd_Y P e c)
    ⟨_, Y_mul_num P e c⟩

/-- `U = (w + p' Δ(xᵉ, v, xᵉ Z)) / x^(em)`. -/
noncomputable def U : MvPolynomial (Fin 5) k := (dvd_num P e c).choose

theorem pow_mul_U : X 0 ^ (e * P.natDegree) * U P e c = ι (Fam.w P e) + p' P e c * Dl P e c :=
  (dvd_num P e c).choose_spec.symm

theorem X0_pow_ne_zero (n : ℕ) : (X 0 : MvPolynomial (Fin 5) k) ^ n ≠ 0 :=
  pow_ne_zero _ (X_ne_zero 0)

/-- `Y U = p' - P(Z)`. -/
theorem Y_mul_U : Y P e c * U P e c = p' P e c - Polynomial.aeval (Z P e c) P := by
  refine mul_left_cancel₀ (X0_pow_ne_zero (e * P.natDegree)) ?_
  rw [← Y_mul_num, ← pow_mul_U]
  ring

/-! ### The endomorphisms `τ_c` -/

/-- `τ_c : (x, y, z, u, T) ↦ (x, Y, Z, U, T)`. -/
noncomputable def τc : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval ![X 0, Y P e c, Z P e c, U P e c, X 4]

@[simp] theorem τc_X0 : τc P e c (X 0) = X 0 := by simp [τc]
@[simp] theorem τc_X1 : τc P e c (X 1) = Y P e c := by simp [τc]
@[simp] theorem τc_X2 : τc P e c (X 2) = Z P e c := by simp [τc]
@[simp] theorem τc_X3 : τc P e c (X 3) = U P e c := by simp [τc]
@[simp] theorem τc_X4 : τc P e c (X 4) = X 4 := by simp [τc]

theorem τc_C (a : k) : τc P e c (C a) = C a := by simp [τc]

theorem τc_Pz : τc P e c (Polynomial.aeval (X 2) P) = Polynomial.aeval (Z P e c) P := by
  rw [← Polynomial.aeval_algHom_apply, τc_X2]

theorem τc_p : τc P e c (ι (Fam.p P)) = p' P e c := by
  rw [ι_p, map_add, map_mul, τc_X1, τc_X3, τc_Pz, Y_mul_U]
  ring

theorem τc_v : τc P e c (ι (Fam.v P e)) = ι (Fam.v P e) := by
  have h := v_sub_Z P e c
  rw [ι_v P e, map_add, map_mul, map_mul, map_pow, τc_X0, τc_X2, τc_X1, τc_p]
  rw [← ι_v P e]
  linear_combination -h

theorem τc_Dl0 : τc P e c (Fam.Δg P (X 0 ^ e) (ι (Fam.v P e)) (X 0 ^ e * X 2)) = Dl P e c := by
  rw [Fam.map_Δg, map_pow, map_mul, map_pow, τc_X0, τc_X2, τc_v, Dl]

theorem τc_w : τc P e c (ι (Fam.w P e)) = ι (Fam.w P e) := by
  conv_lhs => rw [ι_w P e, map_sub, map_mul, map_mul, map_pow, τc_X0, τc_X3, τc_p, τc_Dl0,
    pow_mul_U]
  ring

/-- `τ_c` fixes `Φ(x, v, w)`. -/
theorem τc_aeval (Φ : MvPolynomial (Fin 3) k) :
    τc P e c (ι (aeval ![Fam.x, Fam.v P e, Fam.w P e] Φ)) =
      ι (aeval ![Fam.x, Fam.v P e, Fam.w P e] Φ) := by
  simp only [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp [τc_v, τc_w]

/-- `τ_c(F) = F + x^N c T` for `F = y + x Φ(x, v, w)`. -/
theorem τc_Fφ (Φ : MvPolynomial (Fin 3) k) :
    τc P e c (ι (Fam.Fφ P e Φ)) =
      ι (Fam.Fφ P e Φ) + X 0 ^ (e * (P.natDegree + 1)) * (C c * X 4) := by
  have h := τc_aeval P e c Φ
  rw [Fam.Fφ, map_add, map_mul, map_add, map_mul, h]
  simp [Y]
  ring

/-! ### The group law `τ_{c'} ∘ τ_c = τ_{c + c'}` -/

/-- Two `k`-algebra maps from `B[T]` to a domain which agree on `x`, `y`, `v`, `w` and `T`, and do
not map `x` to `0`, are equal: by Lemma 3.1 (`Coords.exists_aeval_eq_pow_mul` with `φ = 0`, so that
`F = y`), every `b ∈ B` has a multiple `xᴺ b` in `k[x, y, v, w]`. -/
theorem algHom_ext_xyvwT {S : Type*} [CommRing S] [IsDomain S] [Algebra k S]
    {φ ψ : MvPolynomial (Fin 5) k →ₐ[k] S} (hx0 : φ (X 0) ≠ 0) (hx : φ (X 0) = ψ (X 0))
    (hy : φ (X 1) = ψ (X 1)) (hv : φ (ι (Fam.v P e)) = ψ (ι (Fam.v P e)))
    (hw : φ (ι (Fam.w P e)) = ψ (ι (Fam.w P e))) (hT : φ (X 4) = ψ (X 4)) : φ = ψ := by
  have hκ : (φ.comp ι).comp (aeval ![Fam.x, Fam.Fφ P e 0, Fam.v P e, Fam.w P e]) =
      (ψ.comp ι).comp (aeval ![Fam.x, Fam.Fφ P e 0, Fam.v P e, Fam.w P e]) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [Fam.Fφ, hx, hy, hv, hw]
  have hB (b : MvPolynomial (Fin 4) k) : φ (ι b) = ψ (ι b) := by
    obtain ⟨N, a, ha⟩ := Coords.exists_aeval_eq_pow_mul P e 0 b
    have h := AlgHom.congr_fun hκ a
    simp only [AlgHom.comp_apply, ha, map_mul, map_pow, rename_X, Fin.castSucc_zero] at h
    rw [hx] at h hx0
    exact mul_left_cancel₀ (pow_ne_zero N hx0) h
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simpa using hB (X 0)
  · simpa using hB (X 1)
  · simpa using hB (X 2)
  · simpa using hB (X 3)
  · exact hT

variable (c' : k)

theorem τc_Y : τc P e c' (Y P e c) = Y P e (c + c') := by
  simp only [Y, map_add, map_mul, map_pow, τc_X0, τc_X1, τc_X4, τc_C]
  ring

/-- `τ_{c'} ∘ τ_c` and `τ_{c + c'}` fix `x`, `v`, `w` and `T` and agree at `y`. -/
theorem τc_comp : (τc P e c').comp (τc P e c) = τc P e (c + c') :=
  algHom_ext_xyvwT P e (by simp) (by simp) (by simp [τc_Y])
    (by simp only [AlgHom.comp_apply, τc_v]) (by simp only [AlgHom.comp_apply, τc_w]) (by simp)

theorem Y_zero : Y P e 0 = X 1 := by simp [Y]

/-- `τ_0` fixes `x`, `y`, `v`, `w` and `T`. -/
theorem τc_zero : τc P e 0 = AlgHom.id k _ :=
  algHom_ext_xyvwT P e (by simp) (by simp) (by simp [Y_zero])
    (by rw [τc_v, AlgHom.id_apply]) (by rw [τc_w, AlgHom.id_apply]) (by simp)

/-! ### Lemma 3.3 -/

/-- **Lemma 3.3.** The automorphism `τ = τ₁` of `B[T] = k[x, y, z, u, T]`, with inverse `τ_{-1}`. -/
noncomputable def tau : MvPolynomial (Fin 5) k ≃ₐ[k] MvPolynomial (Fin 5) k :=
  AlgEquiv.ofAlgHom (τc P e 1) (τc P e (-1))
    (by rw [τc_comp, neg_add_cancel, τc_zero])
    (by rw [τc_comp, add_neg_cancel, τc_zero])

theorem Y_one : Y P e 1 = X 1 + X 0 ^ (e * (P.natDegree + 1)) * X 4 := by simp [Y]

/-- **Lemma 3.3** (paper). There is an automorphism `τ` of `B[T]` which fixes `x`, `v`, `w` and
`T` and maps `y` to `Y = y + x^(e(m+1)) T`; with `p' = p + xᵉ T w` and `Z = τ(z)` it satisfies
`τ(p) = p'`, `Z = z - T (y w + x^(em) p')` and `Y τ(u) = p' - P(Z)`. -/
theorem tau_spec :
    tau P e (X 0) = X 0 ∧ tau P e (X 4) = X 4 ∧
    tau P e (X 1) = X 1 + X 0 ^ (e * (P.natDegree + 1)) * X 4 ∧
    tau P e (rename Fin.castSucc (Fam.v P e)) = rename Fin.castSucc (Fam.v P e) ∧
    tau P e (rename Fin.castSucc (Fam.w P e)) = rename Fin.castSucc (Fam.w P e) ∧
    tau P e (rename Fin.castSucc (Fam.p P)) =
      rename Fin.castSucc (Fam.p P) + X 0 ^ e * X 4 * rename Fin.castSucc (Fam.w P e) ∧
    tau P e (X 2) = X 2 - X 4 * (X 1 * rename Fin.castSucc (Fam.w P e) +
      X 0 ^ (e * P.natDegree) *
        (rename Fin.castSucc (Fam.p P) + X 0 ^ e * X 4 * rename Fin.castSucc (Fam.w P e))) ∧
    (X 1 + X 0 ^ (e * (P.natDegree + 1)) * X 4) * tau P e (X 3) =
      rename Fin.castSucc (Fam.p P) + X 0 ^ e * X 4 * rename Fin.castSucc (Fam.w P e) -
        Polynomial.aeval (tau P e (X 2)) P := by
  have hp' : p' P e 1 = ι (Fam.p P) + X 0 ^ e * X 4 * ι (Fam.w P e) := by simp [p']
  have hZ : Z P e 1 = X 2 - X 4 * (X 1 * ι (Fam.w P e) + X 0 ^ (e * P.natDegree) *
      (ι (Fam.p P) + X 0 ^ e * X 4 * ι (Fam.w P e))) := by simp [Z, hp']
  refine ⟨τc_X0 P e 1, τc_X4 P e 1, by simp [tau, Y_one], τc_v P e 1, τc_w P e 1, ?_, ?_, ?_⟩
  · simpa [tau, hp'] using τc_p P e 1
  · simpa [tau] using hZ
  · have h := Y_mul_U P e 1
    rw [Y_one, hp'] at h
    simpa [tau, ← hZ] using h

/-- **Lemma 3.3**, applied to `F = y + x Φ(x, v, w)`: `τ(F) = F + x^(e(m+1)) T`. -/
theorem tau_Fφ (Φ : MvPolynomial (Fin 3) k) :
    tau P e (rename Fin.castSucc (Fam.Fφ P e Φ)) =
      rename Fin.castSucc (Fam.Fφ P e Φ) + X 0 ^ (e * (P.natDegree + 1)) * X 4 := by
  simpa using τc_Fφ P e 1 Φ

end Translation

end EtaleFibrations
