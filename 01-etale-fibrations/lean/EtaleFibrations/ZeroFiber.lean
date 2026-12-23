/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Coords
import EtaleFibrations.Defs
import EtaleFibrations.FiberLemmas
import EtaleFibrations.Hensel

/-!
# The zero fiber of `f = f_{P,n,e}` (paper, Lemma 3.7)

Let `k` be a field, `B = k[x, y, z, u]`, `P ∈ k[Z]`, `e, n ∈ ℕ` with `n ≥ 1`, and
`f = Fam.F P e n 1 0 = y + xⁿ v` (`F_eq`). Lemma 3.7 of the paper says `B̄ = B ⧸ f B ≅ k[x]^[2]`.
The hypothesis `e ≥ 1` of the paper is not needed.

* (a) `B̄` is a domain of transcendence degree at least `3`. Write `f = y + x φ` with
  `φ = xⁿ⁻¹ v` (`f_eq_Fφ`), so that `x, f, v, w` are algebraically independent in `B` and
  `B ⊂ k[x^{±1}][f, v, w]` (`Coords.kappa_injective`, `Coords.exists_aeval_eq_pow_mul`). Modulo `f`,
  `x, v, w` are algebraically independent (`xvw_injective`), and `xᴺ b ∈ k[x, v, w]` for every
  `b ∈ B̄` (`exists_pow_mul_eq`). As `x` is a non-zero-divisor on `B̄` (`cancel_x`: `x` is prime in
  the UFD `B` and does not divide `f`), `B̄` has no zero divisors (`noZeroDivisors`).
* (b) In `B̄`, `v = xᵉ s` for some `s` (`exists_s`: `v = xᵉ z - xⁿ p v`) and `z = s (1 + xⁿ p)`
  (`mkB_z`). With the difference quotient `D` of `P` (`D_mul`) and, over `R = k[X, S]`,
  `p_*(ξ) = P(S) + Xⁿ S ξ`, `z_*(ξ) = S (1 + Xⁿ p_*(ξ))`, `H(ξ) = p_*(ξ) D(z_*(ξ), S)` (`pS`, `zS`,
  `HS`, `H`), the element `q = p D(z, s) - xᵉ u` satisfies `p = p_*(q)`, `z = z_*(q)` and
  `q - H(q) = -xᵉ u`. Modulo `X` the polynomial `H` does not involve `ξ` (`H_eq`), so the Hensel step
  (`Hensel.exists_eq`, `N = e`) gives `ζ` with `q = q₀ + xᵉ ζ` and `u = M(ζ)` (`exists_zeta`).
  Hence `y = -x^(n+e) s`, `z = z_*(q)` and `u = M(ζ)` lie in `k[x, s, ζ]`, so `B̄ = k[x, s, ζ]`
  (`aeval_surjective`).
* (c) A domain of transcendence degree at least `r` that is algebraic over the subalgebra generated
  by `a₁, …, a_r` has `a₁, …, a_r` as a transcendence basis
  (`Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite`). With (a) and (b),
  `k[X, S, J] → B̄`, `X, S, J ↦ x, s, ζ`, is bijective (`exists_aeval_bijective`), which gives
  `zeroFiber`.

The main results are `zeroFiber` (Lemma 3.7) and, for the line fibration `k[t] → B`, `t ↦ f`, the
fiber statements `zeroFiber_quot` and `zeroFiber_residueField`.
-/

open MvPolynomial TensorProduct

namespace EtaleFibrations

namespace ZeroFiber

/-! ### Difference quotients and the polynomials `p_*`, `z_*`, `H` in any algebra -/

section Generic

variable {K : Type*} [CommRing K] {S : Type*} [CommRing S] [Algebra K S]
  {S' : Type*} [CommRing S'] [Algebra K S']

/-- The difference quotient `D(a, b)` of `P`, so that `P(a) - P(b) = (a - b) D(a, b)`. -/
noncomputable def D (P : Polynomial K) (a b : S) : S := Fam.Δg P 1 a b

theorem D_mul (P : Polynomial K) (a b : S) :
    (a - b) * D P a b = Polynomial.aeval a P - Polynomial.aeval b P := by
  have ha := Fam.Qg_mul P (1 : S) a
  have hb := Fam.Qg_mul P (1 : S) b
  simp only [one_mul, one_pow] at ha hb
  rw [D, Fam.Δg_mul, ha, hb]

theorem map_D (g : S →ₐ[K] S') (P : Polynomial K) (a b : S) :
    g (D P a b) = D P (g a) (g b) := by
  rw [D, Fam.map_Δg, map_one, D]

theorem sub_dvd_D_sub (P : Polynomial K) (a a' b : S) : a - a' ∣ D P a b - D P a' b := by
  unfold D Fam.Δg
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow _ _ _) _

variable (P : Polynomial K) (n : ℕ)

/-- `p_*(a, b, c) = P(b) + aⁿ b c`. -/
noncomputable def pS (a b c : S) : S := Polynomial.aeval b P + a ^ n * b * c

/-- `z_*(a, b, c) = b (1 + aⁿ p_*(a, b, c))`. -/
noncomputable def zS (a b c : S) : S := b * (1 + a ^ n * pS P n a b c)

/-- `H(a, b, c) = p_*(a, b, c) D(z_*(a, b, c), b)`. -/
noncomputable def HS (a b c : S) : S := pS P n a b c * D P (zS P n a b c) b

theorem map_zS (g : S →ₐ[K] S') (a b c : S) : g (zS P n a b c) = zS P n (g a) (g b) (g c) := by
  simp [zS, pS, Polynomial.aeval_algHom_apply]

theorem map_HS (g : S →ₐ[K] S') (a b c : S) : g (HS P n a b c) = HS P n (g a) (g b) (g c) := by
  simp [HS, pS, map_zS, map_D, Polynomial.aeval_algHom_apply]

/-- Modulo `a`, `H(a, b, c)` does not depend on `c`. -/
theorem dvd_HS_sub {n : ℕ} (hn : 1 ≤ n) (a b c c' : S) : a ∣ HS P n a b c - HS P n 0 b c' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : a ∣ pS P (m + 1) a b c - pS P (m + 1) 0 b c' :=
    ⟨a ^ m * b * c, by simp only [pS, zero_pow (Nat.succ_ne_zero m)]; ring⟩
  have hz : a ∣ zS P (m + 1) a b c - zS P (m + 1) 0 b c' :=
    ⟨b * a ^ m * pS P (m + 1) a b c, by simp only [zS, zero_pow (Nat.succ_ne_zero m)]; ring⟩
  rw [HS, HS, show ∀ p₁ p₂ d₁ d₂ : S, p₁ * d₁ - p₂ * d₂ = (p₁ - p₂) * d₁ + p₂ * (d₁ - d₂) by
    intros; ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _)
    (dvd_mul_of_dvd_right (dvd_trans hz (sub_dvd_D_sub _ _ _ _)) _)

end Generic

/-! ### `H ∈ R[ξ]` and the shape of `f` -/

section HPoly

variable {k : Type*} [Field k] (P : Polynomial k) (e n : ℕ)

local notation "R₂" => MvPolynomial (Fin 2) k
local notation "PC" => (Polynomial.C : R₂ →+* Polynomial R₂)

/-- `H(ξ) = p_*(ξ) D(z_*(ξ), S) ∈ R[ξ]`, `R = k[X, S]` (`X = X 0`, `S = X 1`). -/
noncomputable def H : Polynomial R₂ := HS P n (PC (X 0)) (PC (X 1)) Polynomial.X

theorem eval₂_H {S : Type*} [CommRing S] [Algebra k S] (φ : R₂ →ₐ[k] S) (c : S) :
    (H P n).eval₂ (φ : R₂ →+* S) c = HS P n (φ (X 0)) (φ (X 1)) c := by
  have h := map_HS P n (Polynomial.eval₂AlgHom' φ c fun _ => Commute.all _ _) (PC (X 0))
    (PC (X 1)) Polynomial.X
  simpa [H] using h

/-- `H ≡ P(S) D(S, S)` modulo `X`. -/
theorem H_eq {n : ℕ} (hn : 1 ≤ n) : ∃ H₁ : Polynomial R₂,
    H P n = PC (HS P n 0 (X 1) 0) + PC (X 0) * H₁ := by
  obtain ⟨H₁, h⟩ := dvd_HS_sub P hn (PC (X 0)) (PC (X 1)) Polynomial.X 0
  refine ⟨H₁, ?_⟩
  have h0 := map_HS P n (Polynomial.CAlgHom (R := k) (A := R₂)) 0 (X 1) 0
  simp only [map_zero, Polynomial.CAlgHom_apply] at h0
  rw [H, h0, ← h, add_sub_cancel]

theorem F_eq : Fam.F P e n 1 0 = Fam.y + Fam.x ^ n * Fam.v P e := by
  simp [Fam.F]

/-- `Φ = X₀ⁿ⁻¹ X₁`, so that `φ = Φ(x, v, w) = xⁿ⁻¹ v`. -/
noncomputable abbrev Φ : MvPolynomial (Fin 3) k :=
  X 0 ^ (n - 1) * (X 1 * Polynomial.aeval (X 2) (1 : Polynomial k) + 0)

variable {n} in
/-- `f = y + x φ` with `φ = xⁿ⁻¹ v`. -/
theorem f_eq_Fφ (hn : 1 ≤ n) : Fam.F P e n 1 0 = Fam.Fφ P e (Φ (k := k) n) :=
  Fam.F_eq_Fφ P e hn 1 0

end HPoly

/-! ### The quotient `B̄ = B ⧸ (f)` -/

section Quot

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) {n : ℕ}

/-- `B̄ = B ⧸ (f)`. -/
abbrev Bbar (n : ℕ) : Type _ := MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.F P e n 1 0}

/-- The quotient map `B → B̄`. -/
noncomputable abbrev mkB (n : ℕ) : MvPolynomial (Fin 4) k →ₐ[k] Bbar P e n :=
  Ideal.Quotient.mkₐ k _

theorem mkB_f (n : ℕ) : mkB P e n (Fam.F P e n 1 0) = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem mkB_y (n : ℕ) : mkB P e n (X 1) = -(mkB P e n (X 0) ^ n * mkB P e n (Fam.v P e)) := by
  have h := congrArg (mkB P e n) (F_eq P e n)
  rw [mkB_f] at h
  simp only [Fam.x, Fam.y, map_add, map_mul, map_pow] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- `x` is a non-zero-divisor on `B̄`: `x` is prime in the UFD `B` and does not divide `f`. -/
theorem cancel_x (hn : 1 ≤ n) {N : ℕ} {a b : Bbar P e n}
    (h : mkB P e n (X 0) ^ N * a = mkB P e n (X 0) ^ N * b) : a = b := by
  have hndvd : ¬ (X 0 : MvPolynomial (Fin 4) k) ∣ Fam.F P e n 1 0 := by
    rintro ⟨c, hc⟩
    have h1 := congrArg (aeval (![0, 1, 0, 0] : Fin 4 → k)) hc
    rw [F_eq] at h1
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn)] at h1
  have hrel : IsRelPrime (Fam.F P e n 1 0) ((X 0 : MvPolynomial (Fin 4) k) ^ N) :=
    ((X_prime.irreducible.isRelPrime_iff_not_dvd.mpr hndvd).pow_left).symm
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
  rw [← map_pow, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← mul_sub] at h
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact hrel.dvd_of_dvd_mul_left h

variable (n) in
/-- `v = xᵉ z - xⁿ p v` in `B̄`. -/
theorem mkB_v : mkB P e n (Fam.v P e) = mkB P e n (X 0) ^ e * mkB P e n (X 2) -
    mkB P e n (X 0) ^ n * mkB P e n (Fam.p P) * mkB P e n (Fam.v P e) := by
  conv_lhs => rw [Fam.v]
  simp only [Fam.x, Fam.y, Fam.z, map_add, map_mul, map_pow, mkB_y]
  rw [neg_mul, ← sub_eq_add_neg, mul_right_comm (mkB P e n (X 0) ^ n)]

/-- `v ∈ xᵉ B̄`: by induction on `j ≤ e`, `x^j` divides `v = xᵉ z - xⁿ p v` in `B̄`. -/
theorem exists_s (hn : 1 ≤ n) :
    ∃ s : Bbar P e n, mkB P e n (Fam.v P e) = mkB P e n (X 0) ^ e * s := by
  have hv := mkB_v P e n
  suffices ∀ j ≤ e, mkB P e n (X 0) ^ j ∣ mkB P e n (Fam.v P e) from this e le_rfl
  intro j hj
  induction j with
  | zero => exact one_dvd _
  | succ j ih =>
    rw [hv, pow_succ']
    refine dvd_sub (dvd_mul_of_dvd_left (by rw [← pow_succ']; exact pow_dvd_pow _ hj) _)
      (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) (ih (by omega)))

variable {s : Bbar P e n} (hs : mkB P e n (Fam.v P e) = mkB P e n (X 0) ^ e * s)
include hs

/-- `z = s (1 + xⁿ p)` in `B̄` (cancel `xᵉ` in `xᵉ z = v (1 + xⁿ p)`). -/
theorem mkB_z (hn : 1 ≤ n) :
    s * (1 + mkB P e n (X 0) ^ n * mkB P e n (Fam.p P)) = mkB P e n (X 2) := by
  refine cancel_x P e hn (N := e) ?_
  rw [← mul_assoc, ← hs, mul_one_add, ← eq_sub_iff_add_eq, mul_comm (mkB P e n (Fam.v P e))]
  exact mkB_v P e n

omit hs in
variable (n) in
/-- `q = p D(z, s) - xᵉ u ∈ B̄`. -/
noncomputable def qB (s : Bbar P e n) : Bbar P e n :=
  mkB P e n (Fam.p P) * D P (mkB P e n (X 2)) s - mkB P e n (X 0) ^ e * mkB P e n (X 3)

/-- `p = p_*(q)` and `z = z_*(q)` in `B̄`. -/
theorem pS_zS_qB (hn : 1 ≤ n) : pS P n (mkB P e n (X 0)) s (qB P e n s) = mkB P e n (Fam.p P) ∧
    zS P n (mkB P e n (X 0)) s (qB P e n s) = mkB P e n (X 2) := by
  have hz := mkB_z P e hs hn
  have hp : pS P n (mkB P e n (X 0)) s (qB P e n s) = mkB P e n (Fam.p P) := by
    have h2 := D_mul P (mkB P e n (X 2)) s
    have hy := mkB_y P e n
    have hp : mkB P e n (Fam.p P) =
        mkB P e n (X 1) * mkB P e n (X 3) + Polynomial.aeval (mkB P e n (X 2)) P := by
      simp only [Fam.p, Fam.Pz, Fam.y, Fam.u, Fam.z, map_add, map_mul,
        Polynomial.aeval_algHom_apply]
    rw [pS, qB]
    linear_combination D P (mkB P e n (X 2)) s * hz + h2 - mkB P e n (X 3) * hy +
      (mkB P e n (X 3) * mkB P e n (X 0) ^ n) * hs - hp
  exact ⟨hp, by rw [zS, hp, hz]⟩

end Quot

/-! ### (a) `B̄` is a domain, and `x, v, w` are algebraically independent in `B̄` -/

section Domain

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) {n : ℕ}

/-- `πF : k[X₀, X₁, X₂, X₃] → k[X, V, W]`, `X₀, X₁, X₂, X₃ ↦ X, 0, V, W` (reduction modulo `F`
in the coordinates `x, F, v, w`). -/
noncomputable abbrev πF : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
  aeval ![X 0, 0, X 1, X 2]

variable (n) in
/-- `k[X, V, W] → B̄`, `X, V, W ↦ x, v, w`. -/
noncomputable abbrev xvw : MvPolynomial (Fin 3) k →ₐ[k] Bbar P e n :=
  aeval ![mkB P e n (X 0), mkB P e n (Fam.v P e), mkB P e n (Fam.w P e)]

/-- `κ(c) = c(x, f, v, w)` reduces modulo `f` to `(πF c)(x, v, w)`. -/
theorem mkB_kappa (hn : 1 ≤ n) (c : MvPolynomial (Fin 4) k) :
    mkB P e n (aeval ![Fam.x, Fam.Fφ P e (Φ n), Fam.v P e, Fam.w P e] c) = xvw P e n (πF c) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp [← f_eq_Fφ P e hn]

/-- (a): `x, v, w` are algebraically independent in `B̄`. If `g(x, v, w) = f b` in `B` and
`xᴺ b = c(x, f, v, w)`, then `Xᴺ g(X, V, W) = F c` by `Coords.kappa_injective`; set `F = 0`. -/
theorem xvw_injective (hn : 1 ≤ n) : Function.Injective (xvw P e n) := by
  let ι : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 4) k := aeval ![X 0, X 2, X 3]
  have hπι (g : MvPolynomial (Fin 3) k) : πF (ι g) = g := by
    rw [← AlgHom.comp_apply, show πF.comp ι = AlgHom.id k _ from
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [ι]]
    rfl
  refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
  rw [← hπι g, ← mkB_kappa P e hn, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton'] at hg
  obtain ⟨b, hb⟩ := hg
  obtain ⟨N, c, hc⟩ := Coords.exists_aeval_eq_pow_mul P e (Φ n) b
  have h : X 0 ^ N * ι g = X 1 * c := Coords.kappa_injective P e (Φ n) (by
    rw [map_mul, map_mul, map_pow, ← hb, hc, aeval_X, aeval_X, ← f_eq_Fφ P e hn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring)
  have h' := congrArg πF h
  rw [map_mul, map_mul, map_pow, hπι, aeval_X, aeval_X] at h'
  simpa [X_ne_zero] using h'

/-- (a): `xᴺ b ∈ k[x, v, w]` for every `b ∈ B̄` (reduce `Coords.exists_aeval_eq_pow_mul` modulo
`f`). -/
theorem exists_pow_mul_eq (hn : 1 ≤ n) (b : Bbar P e n) :
    ∃ (N : ℕ) (g : MvPolynomial (Fin 3) k), xvw P e n g = mkB P e n (X 0) ^ N * b := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
  obtain ⟨N, c, hc⟩ := Coords.exists_aeval_eq_pow_mul P e (Φ n) b
  exact ⟨N, πF c, by rw [← mkB_kappa P e hn, hc, map_mul, map_pow]⟩

/-- (a): `B̄` has no zero divisors: if `a b = 0`, then `xᴺ a = g(x, v, w)` and `xᴹ b = h(x, v, w)`
with `g h = 0`, and `x` is a non-zero-divisor. -/
theorem noZeroDivisors (hn : 1 ≤ n) : NoZeroDivisors (Bbar P e n) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨N, g, hg⟩ := exists_pow_mul_eq P e hn a
  obtain ⟨M, h, hh⟩ := exists_pow_mul_eq P e hn b
  have hgh : g * h = 0 := xvw_injective P e hn (by
    rw [map_mul, hg, hh, map_zero, mul_mul_mul_comm, hab, mul_zero])
  refine (mul_eq_zero.mp hgh).imp (fun h0 => ?_) (fun h0 => ?_)
  · exact cancel_x P e hn (N := N) (by rw [← hg, h0, map_zero, mul_zero])
  · exact cancel_x P e hn (N := M) (by rw [← hh, h0, map_zero, mul_zero])

end Domain

/-! ### (b) The Hensel step in `B̄`, and `B̄ = k[x, s, ζ]` -/

section Gen

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) {n : ℕ}

local notation "R₂" => MvPolynomial (Fin 2) k
local notation "mk" => mkB P e n

variable (n) in
/-- `R → B̄`, `X ↦ x`, `S ↦ s` (the `R`-algebra structure of `B̄`). -/
noncomputable def ιB (s : Bbar P e n) : R₂ →ₐ[k] Bbar P e n :=
  aeval ![mk (X 0 : MvPolynomial (Fin 4) k), s]

theorem ιB_X0 (s : Bbar P e n) : ιB P e n s (X 0) = mk (X 0) := by simp [ιB]

theorem ιB_X1 (s : Bbar P e n) : ιB P e n s (X 1) = s := by simp [ιB]

variable {s : Bbar P e n} (hs : mkB P e n (Fam.v P e) = mkB P e n (X 0) ^ e * s) (hn : 1 ≤ n)
include hs hn

/-- The Hensel step at `q = p D(z, s) - xᵉ u`: since `q - H(q) = -xᵉ u`, `q = q₀ + xᵉ ζ` with
`M(ζ) = u`. -/
theorem exists_zeta : ∃ ζ : Bbar P e n,
    qB P e n s = ιB P e n s (Hensel.wStar (H P n) e) + mk (X 0) ^ e * ζ ∧
      (Hensel.M (H P n) (X 0) e).eval₂ (ιB P e n s : R₂ →+* Bbar P e n) ζ = mk (X 3) := by
  obtain ⟨hpq, hzq⟩ := pS_zS_qB P e hs hn
  obtain ⟨H₁, hH⟩ := H_eq P hn
  obtain ⟨ζ, hζ, hM⟩ := Hensel.exists_eq (ιB P e n s : R₂ →+* Bbar P e n) hH e
    (w := qB P e n s) (c := -mk (X 3)) (by
      rw [eval₂_H, RingHom.coe_coe, map_pow, ιB_X0, ιB_X1, HS, hpq, hzq, qB, sub_sub_cancel_left,
        mul_neg])
  rw [RingHom.coe_coe, map_pow, ιB_X0] at hζ hM
  exact ⟨ζ, hζ, cancel_x P e hn (by rwa [mul_add, mul_neg, add_neg_eq_zero] at hM)⟩

/-- (b): `B̄ = k[x, s, ζ]`, since `y = -x^(n+e) s`, `z = z_*(q₀ + xᵉ ζ)` and `u = M(ζ)`. -/
theorem aeval_surjective {ζ : Bbar P e n}
    (hζ : qB P e n s = ιB P e n s (Hensel.wStar (H P n) e) + mk (X 0) ^ e * ζ)
    (hu : (Hensel.M (H P n) (X 0) e).eval₂ (ιB P e n s : R₂ →+* Bbar P e n) ζ = mk (X 3)) :
    Function.Surjective (aeval ![mk (X 0), s, ζ] : MvPolynomial (Fin 3) k →ₐ[k] Bbar P e n) := by
  let γ : MvPolynomial (Fin 3) k →ₐ[k] Bbar P e n := aeval ![mk (X 0), s, ζ]
  let ρ : R₂ →ₐ[k] MvPolynomial (Fin 3) k := aeval ![X 0, X 1]
  have hρ (a : R₂) : γ (ρ a) = ιB P e n s a := by
    rw [← AlgHom.comp_apply]
    congr 1
    exact MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [γ, ρ, ιB]
  have hy : mk (X 1) = -(mk (X 0) ^ (n + e) * s) := by rw [mkB_y, hs, ← mul_assoc, ← pow_add]
  let δ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![X 0, -(X 0 ^ (n + e) * X 1),
      zS P n (X 0) (X 1) (ρ (Hensel.wStar (H P n) e) + X 0 ^ e * X 2),
      (Hensel.M (H P n) (X 0) e).eval₂ (ρ : R₂ →+* MvPolynomial (Fin 3) k) (X 2)]
  have hδ : γ.comp δ = mk := MvPolynomial.algHom_ext fun i => by
    fin_cases i
    · simp [γ, δ]
    · simp [γ, δ, hy]
    · simp only [Fin.reduceFinMk, AlgHom.comp_apply, δ, aeval_X, Matrix.cons_val, map_zS, map_add,
        map_mul, map_pow, hρ, γ, ← hζ, (pS_zS_qB P e hs hn).2]
    · simp only [Fin.reduceFinMk, AlgHom.comp_apply, δ, aeval_X, Matrix.cons_val]
      refine (Polynomial.hom_eval₂ _ (ρ : R₂ →+* _)
        (γ : MvPolynomial (Fin 3) k →+* Bbar P e n) (X 2)).trans ?_
      rw [← hu]
      congr 1
      · exact RingHom.ext hρ
      · simp [γ]
  intro b
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
  exact ⟨δ b, by rw [← AlgHom.comp_apply, hδ]⟩

end Gen

/-! ### (c) `x, s, ζ` are algebraically independent -/

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) {n : ℕ}

/-- **Lemma 3.7** (explicit form). For `n ≥ 1`, there are `s, ζ ∈ B̄` such that
`k[X, S, J] → B̄`, `X, S, J ↦ x, s, ζ`, is bijective: it is surjective by (b), and `B̄` is a domain
of transcendence degree at least `3` by (a), so `x, s, ζ` form a transcendence basis. -/
theorem exists_aeval_bijective (hn : 1 ≤ n) : ∃ s ζ : Bbar P e n, Function.Bijective
    (aeval ![mkB P e n (X 0), s, ζ] : MvPolynomial (Fin 3) k →ₐ[k] Bbar P e n) := by
  obtain ⟨s, hs⟩ := exists_s P e hn
  obtain ⟨ζ, hζ, hu⟩ := exists_zeta P e hs hn
  have hsurj := aeval_surjective P e hs hn hζ hu
  haveI := noZeroDivisors P e hn
  haveI := (xvw_injective P e hn).nontrivial
  haveI : FaithfulSMul k (Bbar P e n) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ![mkB P e n (X 0), s, ζ]))
      (Bbar P e n) := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range ![mkB P e n (X 0), s, ζ]) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact hsurj a
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k _)⟩
  refine ⟨s, ζ, (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k _ ?_).1,
    hsurj⟩
  exact AlgebraicIndependent.lift_cardinalMk_le_trdeg (xvw_injective P e hn)

end ZeroFiber

open ZeroFiber

/-! ### Lemma 3.7 -/

section Main

variable {k : Type*} [Field k] (P : Polynomial k) (e : ℕ) {n : ℕ}

local notation "R₂" => MvPolynomial (Fin 2) k

/-- **Lemma 3.7.** For `n ≥ 1`, `B ⧸ f_{P,n,e} B ≅ k[x]^[2]` (the isomorphism of
`exists_aeval_bijective` maps `x` to `X 0`). -/
theorem zeroFiber (hn : 1 ≤ n) :
    Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.F P e n 1 0}) ≃ₐ[k]
      MvPolynomial (Fin 3) k) := by
  obtain ⟨s, ζ, h⟩ := exists_aeval_bijective P e hn
  exact ⟨(AlgEquiv.ofBijective _ h).symm⟩

/-- **Lemma 3.7**, with `k^[3] = R[J]`, `R = k[X, S]`. -/
theorem zeroFiber_polynomial (hn : 1 ≤ n) :
    Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.F P e n 1 0}) ≃ₐ[k] Polynomial R₂) :=
  (zeroFiber P e hn).map fun φ => φ.trans (finSuccEquiv k 2)

end Main

/-! ### The fiber over `t = 0` of the line fibration `k[t] → B`, `t ↦ f` -/

section Line

variable {k : Type*} [Field k]

local notation "I" => Ideal.span {(X 0 : MvPolynomial (Fin 1) k)}

theorem ZeroFiber.sub_C_constantCoeff_mem (a : MvPolynomial (Fin 1) k) :
    a - C (constantCoeff a) ∈ I := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i _ =>
    rw [Subsingleton.elim i 0, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem ZeroFiber.algebraMap_quot_surjective :
    Function.Surjective (algebraMap k (MvPolynomial (Fin 1) k ⧸ I)) := fun y => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨constantCoeff a, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, Ideal.Quotient.eq, ← neg_mem_iff,
    neg_sub]
  exact sub_C_constantCoeff_mem a

/-- `k[t] ⧸ (t) ≅ k`. -/
noncomputable def ZeroFiber.quotXEquiv : k ≃ₐ[k] MvPolynomial (Fin 1) k ⧸ I :=
  haveI : Ideal.IsPrime I := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
  AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨(algebraMap k _).injective, algebraMap_quot_surjective⟩

variable (P : Polynomial k) (e : ℕ) {n : ℕ}

/-- **Lemma 3.7** for the line fibration `k[t] → B`, `t ↦ f = f_{P,n,e}` (`Fib k ![f]`): with
`I = (t)`, `B ⧸ I B ≅ (k[t] ⧸ I)^[3]` as `k[t] ⧸ I`-algebras. -/
theorem zeroFiber_quot (hn : 1 ≤ n) :
    Nonempty ((Fib k ![Fam.F P e n 1 0] ⧸
        Ideal.map (algebraMap (MvPolynomial (Fin 1) k) (Fib k ![Fam.F P e n 1 0])) I)
      ≃ₐ[MvPolynomial (Fin 1) k ⧸ I] MvPolynomial (Fin 3) (MvPolynomial (Fin 1) k ⧸ I)) := by
  have hmap : Ideal.span {Fam.F P e n 1 0} = (Ideal.map (algebraMap (MvPolynomial (Fin 1) k)
      (Fib k ![Fam.F P e n 1 0])) I).map
        (((Fib.ofPoly ![Fam.F P e n 1 0]).symm : Fib k _ ≃ₐ[k] _) : Fib k _ →+* _) := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, Fib.algebraMap_X]
    rfl
  obtain ⟨φ⟩ := zeroFiber P e hn
  have htower (c : k) : algebraMap k (Fib k ![Fam.F P e n 1 0] ⧸
      Ideal.map (algebraMap (MvPolynomial (Fin 1) k) (Fib k ![Fam.F P e n 1 0])) I) c =
      algebraMap (MvPolynomial (Fin 1) k ⧸ I) _ (algebraMap k _ c) := by
    rw [show algebraMap k (MvPolynomial (Fin 1) k ⧸ I) c = Ideal.Quotient.mk I (algebraMap k _ c)
      from rfl, Ideal.Quotient.algebraMap_quotient_map_quotient, ← IsScalarTower.algebraMap_apply]
    rfl
  haveI := IsScalarTower.of_algebraMap_eq htower
  exact ⟨(((Ideal.quotientEquivAlg _ _ (Fib.ofPoly ![Fam.F P e n 1 0]).symm hmap).trans φ).trans
    (mapAlgEquiv (Fin 3) quotXEquiv)).extendScalarsOfSurjective algebraMap_quot_surjective⟩

/-- **Lemma 3.7**, fiber form: for every prime `𝔭` of `k[t]` containing `t`, the fiber of the line
fibration `k[t] → B`, `t ↦ f_{P,n,e}`, is `κ(𝔭) ⊗_{k[t]} B ≅ κ(𝔭)^[3]`. -/
theorem zeroFiber_residueField (hn : 1 ≤ n) (p : Ideal (MvPolynomial (Fin 1) k)) [p.IsPrime]
    (hp : (X 0 : MvPolynomial (Fin 1) k) ∈ p) :
    Nonempty (p.ResidueField ⊗[MvPolynomial (Fin 1) k] Fib k ![Fam.F P e n 1 0] ≃ₐ[p.ResidueField]
      MvPolynomial (Fin 3) p.ResidueField) :=
  trivial_residueField_of_quotient _ (zeroFiber_quot P e hn) p
    (by rwa [Ideal.span_le, Set.singleton_subset_iff])

end Line

end EtaleFibrations
