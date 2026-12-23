/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.LocalizationF
import EtaleFibrations.Stable
import EtaleFibrations.ZeroFiber
import EtaleFibrations.Line

/-!
# Theorem 1.1 and Corollary 1.2, end to end (paper, Section 6)

Let `k` be a field, `B = k[x, y, z, u]`, `P ∈ k[z]` of degree `m`, `e, n ∈ ℕ` with `n ≥ 1` and
`n (2m - 1) < e m (m - 1)`, `L ∈ k[w]` non-zero, `H ∈ (xᵉ, x v, v²) ⊆ k[x, v, w]` and
`F = Fam.F P e n L H = y + xⁿ (v L(w) + H(x, v, w))`. By `Fam.F_eq_Fφ`, `F = Fφ P e φ` with
`φ = xⁿ⁻¹ (v L(w) + H)`, so that every result proved for `Fφ P e Φ` (Lemmas 3.1, 3.3, 3.4 and 3.6 and
Proposition 3.5) applies to `F`.

`A = k[s, t]` acts on `B` through `s ↦ x`, `t ↦ F` (`FibB k F`), and `k[t]` acts on `B` through
`t ↦ F` (`Fib k ![F]`).

* `theorem_1_1_i`: `F` is a strongly residual and a `1`-stable `x`-variable, but not a variable.
* `theorem_1_1_ii`: `A → B` is injective, `B` is an `𝔸²`-fibration over `A`, trivial over `A_s` and
  over `A_t`, trivial over `A_𝔭` for every prime `𝔭 ≠ 𝔪 = (s, t)`, not trivial over any étale
  neighborhood of `𝔪`, and not trivial over `A_𝔪`.
* `theorem_1_1_iii`: no `k`-automorphism of `B` maps `(F - γ) B` onto `x B`;
  `B ⧸ (F - γ) ≅ k^[3]` for `γ ≠ 0`, and for `f = f_{P,n,e}` (`Fam.F P e n 1 0`) for every `γ`.
* `theorem_1_1_iv`: over `k[t]`, `B` is trivial over `k[t]_t`, not trivial over any étale
  neighborhood of `(t)` nor over `k[t]_{(t)}`; for `f = f_{P,n,e}`, `B` is an `𝔸³`-fibration.
* `corollary_1_1`: all of the above for `g = y + x (xᵉ z + y (y u + z^m))`, `m ≥ 2`, `e ≥ 1`,
  `(e, m) ≠ (1, 2)`; `quartic_1_1` is the case `m = e = 2`, `g = y + x³ z + x y² u + x y z²`.

Nothing is assumed: `Audit.lean` prints the axioms of every theorem below.

## Scope

As in the planned revision of the paper, the zero fiber `B ⧸ F B ≅ k^[3]` (Theorem 1.1(iii) for
`γ = 0`) and the `𝔸³`-fibration statement of Theorem 1.1(iv) are proved only for
`f = f_{P,n,e}` (`L = 1`, `h = 0`), over every field; the case of general `L`, `h` in
characteristic zero (which uses Sathaye's theorem) is not formalized.
-/

open MvPolynomial TensorProduct

universe u

namespace EtaleFibrations

namespace Main

variable {k : Type*} [Field k]

/-- The ideal `(s, t)` of `k[s, t]` is the only prime containing both `s` and `t`. -/
theorem eq_span_range_X_of_mem {p : Ideal (MvPolynomial (Fin 2) k)} [hp : p.IsPrime]
    (h0 : (X 0 : MvPolynomial (Fin 2) k) ∈ p) (h1 : (X 1 : MvPolynomial (Fin 2) k) ∈ p) :
    p = Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) := by
  refine ((isMaximal_span_range_X (k := k) (σ := Fin 2)).eq_of_le hp.ne_top ?_).symm
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [h0, h1]

/-- The `k`-automorphism of `B` with `x ↦ c x + γ`, fixing `y`, `z`, `u` (`c ≠ 0`). -/
noncomputable def affineAut (c γ : k) (hc : c ≠ 0) :
    MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k :=
  AlgEquiv.ofAlgHom (aeval (Function.update X 0 (C c * X 0 + C γ)))
    (aeval (Function.update X 0 (C c⁻¹ * (X 0 - C γ))))
    (MvPolynomial.algHom_ext fun i => by
      by_cases hi : i = 0
      · subst hi
        simp only [AlgHom.comp_apply, aeval_X, Function.update_self, map_mul, map_sub,
          aeval_C, AlgHom.id_apply, algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      · simp [Function.update_of_ne hi])
    (MvPolynomial.algHom_ext fun i => by
      by_cases hi : i = 0
      · subst hi
        simp only [AlgHom.comp_apply, aeval_X, Function.update_self, map_mul, map_add,
          aeval_C, AlgHom.id_apply, algebraMap_eq]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
      · simp [Function.update_of_ne hi])

/-- If `f` is not a variable of `B`, then for every `γ ∈ k` no `k`-automorphism of `B` maps the
ideal `(f - γ) B` onto `x B`: otherwise `σ (f - γ) = λ x` with `λ ∈ k^*`, and
`f = σ⁻¹ (λ x + γ)` would be a variable. -/
theorem not_map_span_eq_of_not_isVar {f : MvPolynomial (Fin 4) k} (hf : ¬ IsVar f) (γ : k) :
    ¬ ∃ φ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      (Ideal.span {f - C γ}).map φ = Ideal.span {X 0} := by
  rintro ⟨φ, hφ⟩
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at hφ
  obtain ⟨μ, hμ⟩ := hφ.symm
  obtain ⟨c, hc, hcμ⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp μ.isUnit
  have hf' : φ f = C c * X 0 + C γ := by
    have hC : φ (C γ) = C γ := φ.commutes γ
    have h := hμ.symm
    rw [map_sub, hC, hcμ, sub_eq_iff_eq_add, mul_comm] at h
    exact h
  refine hf ⟨(affineAut c γ hc.ne_zero).trans φ.symm, 0, ?_⟩
  rw [AlgEquiv.trans_apply, show affineAut c γ hc.ne_zero (X 0) = C c * X 0 + C γ by
    simp [affineAut], ← hf', AlgEquiv.symm_apply_apply]

/-- Proposition 3.5(i) (algebraic independence of `x, F, v, w`): if `g₁, …, g_d` are distinct elements of
`(x, F, v, w)`, `F = Fφ P e Φ`, then `k[t₁, …, t_d] → B`, `tᵢ ↦ gᵢ`, is injective. -/
theorem injective_of_coords (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k) {d : ℕ}
    {g : Fin d → MvPolynomial (Fin 4) k} (j : Fin d → Fin 4) (hj : Function.Injective j)
    (hg : ∀ i, g i = ![Fam.x, Fam.Fφ P e Φ, Fam.v P e, Fam.w P e] (j i)) :
    Function.Injective (algebraMap (MvPolynomial (Fin d) k) (Fib k g)) := by
  have h : (aeval g : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin 4) k) =
      (aeval ![Fam.x, Fam.Fφ P e Φ, Fam.v P e, Fam.w P e]).comp (rename j) :=
    MvPolynomial.algHom_ext fun i => by simp [hg]
  intro a b hab
  have hab' : aeval g a = aeval g b := hab
  rw [h, AlgHom.comp_apply, AlgHom.comp_apply] at hab'
  exact rename_injective _ hj (Coords.kappa_injective P e Φ hab')

/-- `B ⧸ (f - γ) B ≅ k^[3]` for `f = f_{P,n,e} = y + xⁿ v` and every `γ ∈ k`: Lemma 3.7 for
`γ = 0`, Lemma 3.6 for `γ ≠ 0`. -/
theorem fiber_f (P : Polynomial k) (e : ℕ) {n : ℕ} (hn : 1 ≤ n) (γ : k) :
    Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.F P e n 1 0 - C γ}) ≃ₐ[k]
      MvPolynomial (Fin 3) k) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [map_zero, sub_zero]
    exact zeroFiber P e hn
  · rw [Fam.F_eq_Fφ P e hn 1 0]
    exact LocF.fiber_ne_zero P e _ hγ

/-- `f = f_{P,n,e}` is an `𝔸³`-fibration over `k[t]`, `t ↦ f`: the fibers over primes `𝔭 ∌ t`
come from `B_f = k[f^{±1}]^[3]` (Lemma 3.6), the fiber over `(t)` from `B ⧸ f B ≅ k^[3]`
(Lemma 3.7). -/
theorem isAffineFibration_line_f (P : Polynomial k) (e : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsAffineFibration (MvPolynomial (Fin 1) k) (Fib k ![Fam.F P e n 1 0]) 3 := by
  refine ⟨Stable.finiteType _, ?_, fun p _ => ?_⟩
  · rw [Fam.F_eq_Fφ P e hn 1 0]
    exact Stable.flat_line P e _
  · by_cases hp : (X 0 : MvPolynomial (Fin 1) k) ∈ p
    · exact zeroFiber_residueField P e hn p hp
    · refine trivial_residueField_of_away _ ?_ p hp
      rw [Fam.F_eq_Fφ P e hn 1 0]
      exact LocF.trivialOver_line P e _

end Main

open Main

variable {k : Type*} [Field k]

local notation "A₂" => MvPolynomial (Fin 2) k
local notation "𝔪" => Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))
local notation "A₁" => MvPolynomial (Fin 1) k

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1(i).** `F` is a strongly residual and a `1`-stable `x`-variable of `B`, and it is
not a variable of `B`. -/
theorem theorem_1_1_i (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m) (hn : 1 ≤ n)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    IsStronglyResidualXVar (Fam.F P e n L H) ∧ IsStableXVar (Fam.F P e n L H) ∧
      ¬ IsVar (Fam.F P e n L H) := by
  refine ⟨?_, ?_, not_isVar_F P hm hn hmn hL hH⟩ <;> rw [Fam.F_eq_Fφ P e hn L H]
  exacts [Coords.isStronglyResidualXVar P e _, Stable.isStableXVar_Fφ P e _]

/-- **Theorem 1.1(ii).** `(x, F) : 𝔸⁴ → 𝔸²` is an `𝔸²`-fibration, trivial over `x ≠ 0` and over
`F ≠ 0`, locally trivial at every point other than the origin, and not trivial over any étale
neighborhood of the origin or over its local ring. The fibers over primes `𝔭 ∌ s` come from
`B_x = A_x^[2]` (Proposition 3.5(i)), those over primes `𝔭 ∋ s` from `B ⧸ x B = (A ⧸ s A)^[2]`
(Proposition 3.5(iii)); `B_F = A_F^[2]` is Lemma 3.6. -/
theorem theorem_1_1_ii (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m) (hn : 1 ≤ n)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    Function.Injective (algebraMap A₂ (FibB k (Fam.F P e n L H))) ∧
    IsAffineFibration A₂ (FibB k (Fam.F P e n L H)) 2 ∧
    TrivialOver A₂ (FibB k (Fam.F P e n L H)) (Localization.Away (X 0 : A₂)) 2 ∧
    TrivialOver A₂ (FibB k (Fam.F P e n L H)) (Localization.Away (X 1 : A₂)) 2 ∧
    (∀ (p : Ideal A₂) [p.IsPrime], p ≠ 𝔪 →
      TrivialOver A₂ (FibB k (Fam.F P e n L H)) (Localization.AtPrime p) 2) ∧
    (∀ (E : Type u) [CommRing E] [Algebra A₂ E] [Algebra.Etale A₂ E] (q : Ideal E) [q.IsPrime],
      q.comap (algebraMap A₂ E) = 𝔪 → ¬ TrivialOver A₂ (FibB k (Fam.F P e n L H)) E 2) ∧
    ¬ TrivialOver A₂ (FibB k (Fam.F P e n L H)) (Localization.AtPrime 𝔪) 2 := by
  refine ⟨?_, ?_, ?_, ?_, fun p _ hp => ?_,
    fun E _ _ _ q _ hq => not_nonempty_iff.mpr (etale_not_polynomial P hm hmn hL hH E q hq),
    not_nonempty_iff.mpr (atPrime_not_polynomial P hm hmn hL hH)⟩ <;>
    rw [Fam.F_eq_Fφ P e hn L H]
  · exact injective_of_coords P e _ ![0, 1] (by decide) fun i => by fin_cases i <;> rfl
  · refine ⟨Stable.finiteType _, Stable.flat_plane P e _, fun p _ => ?_⟩
    by_cases hp : (X 0 : A₂) ∈ p
    · exact Stable.fiber_of_mem P e _ p hp
    · exact trivial_residueField_of_away _ (Coords.trivialOver_away_s P e _) p hp
  · exact Coords.trivialOver_away_s P e _
  · exact LocF.trivialOver_away_t P e _
  · by_cases h0 : (X 0 : A₂) ∈ p
    · by_cases h1 : (X 1 : A₂) ∈ p
      · exact absurd (eq_span_range_X_of_mem h0 h1) hp
      · exact trivial_atPrime_of_away _ (LocF.trivialOver_away_t P e _) p h1
    · exact trivial_atPrime_of_away _ (Coords.trivialOver_away_s P e _) p h0

/-- **Theorem 1.1(iii).** No automorphism of `B` maps `(F - γ)B` onto `xB` (because `F` is not a
variable); `B/(F - γ)B ≅ k^[3]` for `γ ≠ 0` (Lemma 3.6); and for `f = f_{P,n,e}` both statements
hold for every `γ` (Lemma 3.7 for `γ = 0`). -/
theorem theorem_1_1_iii (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m) (hn : 1 ≤ n)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    (∀ γ : k, ¬ ∃ φ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      (Ideal.span {Fam.F P e n L H - C γ}).map φ = Ideal.span {X 0}) ∧
    (∀ γ : k, γ ≠ 0 →
      Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.F P e n L H - C γ}) ≃ₐ[k]
        MvPolynomial (Fin 3) k)) ∧
    (∀ γ : k, ¬ ∃ φ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      (Ideal.span {Fam.F P e n 1 0 - C γ}).map φ = Ideal.span {X 0}) ∧
    (∀ γ : k,
      Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {Fam.F P e n 1 0 - C γ}) ≃ₐ[k]
        MvPolynomial (Fin 3) k)) :=
  ⟨not_map_span_eq_of_not_isVar (not_isVar_F P hm hn hmn hL hH),
    fun _ hγ => by rw [Fam.F_eq_Fφ P e hn L H]; exact LocF.fiber_ne_zero P e _ hγ,
    not_map_span_eq_of_not_isVar (not_isVar_F P hm hn hmn one_ne_zero (zero_mem _)),
    fiber_f P e hn⟩

/-- **Theorem 1.1(iv).** As a `k[t]`-algebra through `t ↦ F`, `B` is trivial over `k[t, t⁻¹]`
(Lemma 3.6), and not trivial over any étale neighborhood of `(t)` or over `k[t]_(t)`
(Corollary 5.3(b)); for `f = f_{P,n,e}` it is an `𝔸³`-fibration. -/
theorem theorem_1_1_iv (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m) (hn : 1 ≤ n)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    Function.Injective (algebraMap A₁ (Fib k ![Fam.F P e n L H])) ∧
    TrivialOver A₁ (Fib k ![Fam.F P e n L H]) (Localization.Away (X 0 : A₁)) 3 ∧
    (∀ (E : Type u) [CommRing E] [Algebra A₁ E] [Algebra.Etale A₁ E] (q : Ideal E) [q.IsPrime],
      q.comap (algebraMap A₁ E) = Ideal.span {X 0} →
        ¬ TrivialOver A₁ (Fib k ![Fam.F P e n L H]) E 3) ∧
    ¬ TrivialOver A₁ (Fib k ![Fam.F P e n L H])
      (Localization.AtPrime (Ideal.span {(X 0 : A₁)})) 3 ∧
    IsAffineFibration A₁ (Fib k ![Fam.F P e n 1 0]) 3 := by
  refine ⟨?_, ?_,
    fun E _ _ _ q _ hq => not_nonempty_iff.mpr (line_etale_not_polynomial P hm hn hmn hL hH E q hq),
    not_nonempty_iff.mpr (line_atPrime_not_polynomial P hm hn hmn hL hH),
    isAffineFibration_line_f P e hn⟩ <;> rw [Fam.F_eq_Fφ P e hn L H]
  exacts [injective_of_coords P e _ ![1] (fun _ _ _ => Subsingleton.elim _ _)
    fun i => by fin_cases i; rfl, LocF.trivialOver_line P e _]

/-! ### Corollary 1.2 -/

/-- `g = f_{z^m, 1, e}`: Vénéreau's polynomial is `Fam.F (z^m) e 1 1 0` (`P = z^m`, `n = 1`,
`L = 1`, `h = 0`). -/
theorem venereauPoly_eq (e m : ℕ) :
    venereauPoly k e m = Fam.F (Polynomial.X ^ m) e 1 1 0 := by
  simp [venereauPoly, Fam.F, Fam.v, Fam.p, Fam.Pz]

/-- For `m ≥ 2`, `e ≥ 1` and `(e, m) ≠ (1, 2)`, the inequality `n(2m - 1) < em(m - 1)` holds with
`n = 1`: for `m = 2` it reads `3 < 2e`, i.e. `e ≥ 2`; for `m ≥ 3`, `em(m - 1) ≥ m(m - 1) ≥ 2m`. -/
theorem venereau_ineq {e m : ℕ} (he : 1 ≤ e) (hm : 2 ≤ m) (hem : (e, m) ≠ (1, 2)) :
    1 * (2 * m - 1) < e * m * (m - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have he2 : 2 ≤ e := by
      by_contra h
      exact hem (by rw [show e = 1 by omega])
    norm_num
    omega
  · have h1 : j + 2 - 1 = j + 1 := by omega
    have h2 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
    rw [h1, h2, one_mul, mul_assoc]
    calc 2 * j + 3 < (j + 2) * (j + 1) := by nlinarith
      _ ≤ e * ((j + 2) * (j + 1)) := Nat.le_mul_of_pos_left _ he

/-- **Corollary 1.2.** For `(e, m) ≠ (1, 2)`, Vénéreau's polynomial `y + x (xᵉ z + y (y u + z^m))`
has all the properties of Theorem 1.1 over every field: it is a strongly residual and a `1`-stable
`x`-variable of `B` but not a variable; `(x, g) : 𝔸⁴ → 𝔸²` is an `𝔸²`-fibration, locally trivial
over `𝔸² ∖ {(0, 0)}` but not trivial over any étale neighborhood of the origin; `g : 𝔸⁴ → 𝔸¹` is an
`𝔸³`-fibration which is not trivial over any étale neighborhood of `(t)`; for every `γ ∈ k`,
`B ⧸ (g - γ) ≅ k^[3]`, and no `k`-automorphism of `B` maps `(g - γ) B` onto `x B`. -/
theorem corollary_1_1 {e m : ℕ} (he : 1 ≤ e) (hm : 2 ≤ m) (hem : (e, m) ≠ (1, 2)) :
    IsStronglyResidualXVar (venereauPoly k e m) ∧ IsStableXVar (venereauPoly k e m) ∧
    ¬ IsVar (venereauPoly k e m) ∧
    IsAffineFibration A₂ (FibB k (venereauPoly k e m)) 2 ∧
    (∀ (p : Ideal A₂) [p.IsPrime], p ≠ 𝔪 →
      TrivialOver A₂ (FibB k (venereauPoly k e m)) (Localization.AtPrime p) 2) ∧
    (∀ (E : Type u) [CommRing E] [Algebra A₂ E] [Algebra.Etale A₂ E] (q : Ideal E) [q.IsPrime],
      q.comap (algebraMap A₂ E) = 𝔪 → ¬ TrivialOver A₂ (FibB k (venereauPoly k e m)) E 2) ∧
    IsAffineFibration A₁ (Fib k ![venereauPoly k e m]) 3 ∧
    (∀ (E : Type u) [CommRing E] [Algebra A₁ E] [Algebra.Etale A₁ E] (q : Ideal E) [q.IsPrime],
      q.comap (algebraMap A₁ E) = Ideal.span {X 0} →
        ¬ TrivialOver A₁ (Fib k ![venereauPoly k e m]) E 3) ∧
    (∀ γ : k,
      Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {venereauPoly k e m - C γ}) ≃ₐ[k]
        MvPolynomial (Fin 3) k)) ∧
    (∀ γ : k, ¬ ∃ φ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      (Ideal.span {venereauPoly k e m - C γ}).map φ = Ideal.span {X 0}) := by
  have hdeg : (Polynomial.X ^ m : Polynomial k).natDegree = m := Polynomial.natDegree_X_pow m
  have hmn := venereau_ineq he hm hem
  have hH : (0 : MvPolynomial (Fin 3) k) ∈
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2} := zero_mem _
  obtain ⟨hi1, hi2, hi3⟩ := theorem_1_1_i _ hdeg le_rfl hmn one_ne_zero hH
  obtain ⟨-, hii1, -, -, hii2, hii3, -⟩ := theorem_1_1_ii _ hdeg le_rfl hmn one_ne_zero hH
  obtain ⟨-, -, hiv1, -, hiv2⟩ := theorem_1_1_iv _ hdeg le_rfl hmn one_ne_zero hH
  obtain ⟨hiii1, -, -, hiii2⟩ := theorem_1_1_iii _ hdeg le_rfl hmn one_ne_zero hH
  rw [venereauPoly_eq]
  exact ⟨hi1, hi2, hi3, hii1, hii2, hii3, hiv2, hiv1, hiii2, hiii1⟩

/-- The quartic `y + x³ z + x y² u + x y z²` is Vénéreau's polynomial with `e = 2`, `m = 2`. -/
theorem quartic_eq_venereauPoly : quartic k = venereauPoly k 2 2 := by
  rw [quartic, venereauPoly]
  ring

/-- **The quartic** `y + x³ z + x y² u + x y z²` (Corollary 1.2 with `e = m = 2`): over every
field it is a strongly residual and a `1`-stable `x`-variable which is not a variable,
`(x, q) : 𝔸⁴ → 𝔸²` is an `𝔸²`-fibration, locally trivial off the origin and not trivial over any
étale neighborhood of the origin, `q : 𝔸⁴ → 𝔸¹` is an `𝔸³`-fibration not trivial over any étale
neighborhood of `(t)`, every hypersurface `q = γ` is `≅ 𝔸³`, and no automorphism of `B` maps it
onto `x = 0`. -/
theorem quartic_1_1 :
    IsStronglyResidualXVar (quartic k) ∧ IsStableXVar (quartic k) ∧ ¬ IsVar (quartic k) ∧
    IsAffineFibration A₂ (FibB k (quartic k)) 2 ∧
    (∀ (p : Ideal A₂) [p.IsPrime], p ≠ 𝔪 →
      TrivialOver A₂ (FibB k (quartic k)) (Localization.AtPrime p) 2) ∧
    (∀ (E : Type u) [CommRing E] [Algebra A₂ E] [Algebra.Etale A₂ E] (q : Ideal E) [q.IsPrime],
      q.comap (algebraMap A₂ E) = 𝔪 → ¬ TrivialOver A₂ (FibB k (quartic k)) E 2) ∧
    IsAffineFibration A₁ (Fib k ![quartic k]) 3 ∧
    (∀ (E : Type u) [CommRing E] [Algebra A₁ E] [Algebra.Etale A₁ E] (q : Ideal E) [q.IsPrime],
      q.comap (algebraMap A₁ E) = Ideal.span {X 0} → ¬ TrivialOver A₁ (Fib k ![quartic k]) E 3) ∧
    (∀ γ : k,
      Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {quartic k - C γ}) ≃ₐ[k]
        MvPolynomial (Fin 3) k)) ∧
    (∀ γ : k, ¬ ∃ φ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      (Ideal.span {quartic k - C γ}).map φ = Ideal.span {X 0}) := by
  rw [quartic_eq_venereauPoly]
  exact corollary_1_1 (by norm_num) le_rfl (by decide)

/-- The quartic `y + x³ z + x y² u + x y z²` is not a variable of `k[x, y, z, u]`, over every
field `k` (the part of Corollary 1.2 that does not use Section 3). -/
theorem quartic_not_isVar : ¬ IsVar (quartic k) := by
  rw [quartic_eq_venereauPoly, venereauPoly_eq]
  exact not_isVar_F _ (Polynomial.natDegree_X_pow 2) le_rfl
    (venereau_ineq (by norm_num) le_rfl (by decide)) one_ne_zero (zero_mem _)

end EtaleFibrations
