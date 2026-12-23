/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Etale

/-!
# The fibration over the line (paper, Proposition 5.1 for the line, Corollary 5.3(b),(c))

Let `F = y + xⁿ(v L(w) + H(x, v, w))` with `v = xᵉ z + y p` be as in `EtaleFibrations.Fam.F`, with
`P` of degree `m`, `n ≥ 1`, `n(2m-1) < em(m-1)`, `L ≠ 0` and `H ∈ (xᵉ, x v, v²)`.
Let `A₁ = k[t] = MvPolynomial (Fin 1) k` act on `B = k[x, y, z, u]` through `t ↦ F`
(`Fib k ![F]`). We prove:

* `line_formal_not_polynomial` (Proposition 5.1 (line case)): for every field `K ⊇ k`, the `K[[t]]`-algebra
  `K[[t]] ⊗_{A₁} B` is not a polynomial ring in three variables over `K[[t]]`;
* `line_etale_not_polynomial` (Corollary 5.3(b)): for every étale `A₁`-algebra `E` and every prime
  `𝔮` of `E` lying over `(t)`, the `E`-algebra `E ⊗_{A₁} B` is not a polynomial ring in three
  variables over `E`;
* `line_atPrime_not_polynomial` (Corollary 5.3(b), local ring): the same for `E = k[t]_{(t)}`;
* `not_isVar_F` (Theorem 1.1(i), last assertion): `F` is not a variable of `B`.

Proposition 5.1 (line case) is the case `d = 1`, `g = ![F]`, `N = 3` of `EtaleFibrations.not_polynomial_core`, which
is also the core of Proposition 5.1. Here only `F` is fixed by the leading substitution, and the
hypothesis `n ≥ 1` (part of Theorem 1.1) makes its leading form `xⁿ v₀ L(w₀)` divisible by `x`.
-/

open MvPolynomial TensorProduct

attribute [-instance] HahnSeries.powerSeriesAlgebra

set_option synthInstance.maxHeartbeats 400000

namespace EtaleFibrations

variable {k : Type*} [Field k]

open Fam

section Formal

variable {K : Type*} [Field K] [Algebra k K]

/-- **Proposition 5.1 (line case).** With `k[t]` acting on `B` through `t ↦ F` and `R₁ = K[[t]]` for a field
`K ⊇ k`, the `R₁`-algebra `R₁ ⊗_{k[t]} B` is not a polynomial ring in three variables over `R₁`. -/
theorem line_formal_not_polynomial (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m)
    (hn : 1 ≤ n) (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    IsEmpty (MvPowerSeries (Fin 1) K ⊗[MvPolynomial (Fin 1) k] Fib k ![F P e n L H] ≃ₐ[
      MvPowerSeries (Fin 1) K] MvPolynomial (Fin 3) (MvPowerSeries (Fin 1) K)) :=
  not_polynomial_core P hm hmn hL hH ![F P e n L H]
    (fun i => by fin_cases i; exact inFilt_F_neg_one P hm hmn L hH) ⟨0, rfl⟩ (Or.inl hn)
    (by norm_num)

end Formal

/-- **Corollary 5.3(b).** Let `E` be an étale `k[t]`-algebra and `𝔮` a prime ideal of `E` lying
over `(t)`. Then `E ⊗_{k[t]} B` is not a polynomial ring in three variables over `E`, where `B` is a
`k[t]`-algebra through `t ↦ F`. -/
theorem line_etale_not_polynomial (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m)
    (hn : 1 ≤ n) (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2})
    (E : Type*) [CommRing E] [Algebra (MvPolynomial (Fin 1) k) E]
    [Algebra.Etale (MvPolynomial (Fin 1) k) E] (q : Ideal E) [q.IsPrime]
    (hq : q.comap (algebraMap (MvPolynomial (Fin 1) k) E) = Ideal.span {X 0}) :
    IsEmpty (E ⊗[MvPolynomial (Fin 1) k] Fib k ![F P e n L H] ≃ₐ[E] MvPolynomial (Fin 3) E) := by
  refine ⟨fun χE => ?_⟩
  obtain ⟨K, _, _, ⟨χ⟩⟩ :=
    exists_trivial_powerSeries_of_etale E q (hq.trans span_X_zero_eq_span_range) ⟨χE⟩
  exact (line_formal_not_polynomial (K := K) P hm hn hmn hL hH).false χ

/-- **Corollary 5.3(b), local ring.** The `k[t]_{(t)}`-algebra `k[t]_{(t)} ⊗_{k[t]} B` is not a polynomial
ring in three variables over `k[t]_{(t)}`. -/
theorem line_atPrime_not_polynomial (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m)
    (hn : 1 ≤ n) (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    IsEmpty (Localization.AtPrime (Ideal.span {(X 0 : MvPolynomial (Fin 1) k)}) ⊗[
      MvPolynomial (Fin 1) k] Fib k ![F P e n L H] ≃ₐ[
        Localization.AtPrime (Ideal.span {(X 0 : MvPolynomial (Fin 1) k)})]
      MvPolynomial (Fin 3) (Localization.AtPrime (Ideal.span {(X 0 : MvPolynomial (Fin 1) k)}))) :=
  ⟨fun χ => (line_formal_not_polynomial (K := k) P hm hn hmn hL hH).false
    (trivial_powerSeries_of_atPrime _ span_X_zero_eq_span_range.ge ⟨χ⟩).some⟩

/-! ### `F` is not a variable -/

/-- If `f` is a variable of `B = k[x, y, z, u]`, then `B`, as a `k[t]`-algebra through `t ↦ f`, is
a polynomial ring in three variables over `k[t]`. -/
theorem nonempty_fibEquiv_of_isVar {f : MvPolynomial (Fin 4) k} (hf : IsVar f) :
    Nonempty (Fib k ![f] ≃ₐ[MvPolynomial (Fin 1) k]
      MvPolynomial (Fin 3) (MvPolynomial (Fin 1) k)) := by
  obtain ⟨φ, i, hφ⟩ := hf
  -- an enumeration of the variables of `B` in which `X i` comes last
  let σ : Fin 4 ≃ Fin 3 ⊕ Fin 1 := (Equiv.swap i 3).trans (finSumFinEquiv (m := 3) (n := 1)).symm
  have hσ : σ i = Sum.inr 0 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
    rfl
  let ε : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 3) (MvPolynomial (Fin 1) k) :=
    (renameEquiv k σ).trans (sumAlgEquiv k (Fin 3) (Fin 1))
  have hε : ε (X i) = C (X 0) := by
    simp only [ε, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hσ, sumAlgEquiv_apply,
      sumToIter_Xr]
  let α : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 3) (MvPolynomial (Fin 1) k) :=
    φ.symm.trans ε
  have hα : α f = C (X 0) := by
    rw [← hφ]
    simp only [α, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hε]
  refine ⟨AlgEquiv.ofRingEquiv (f := ((Fib.ofPoly ![f]).symm.trans α).toRingEquiv) fun a => ?_⟩
  show α (aeval ![f] a) = C a
  have : α.toAlgHom.comp (aeval ![f]) =
      IsScalarTower.toAlgHom k (MvPolynomial (Fin 1) k)
        (MvPolynomial (Fin 3) (MvPolynomial (Fin 1) k)) := by
    ext j
    fin_cases j
    simp [hα]
  exact congrArg (fun ψ => ψ a) this

/-- **Theorem 1.1(i)**, last assertion: `F` is not a variable of `B = k[x, y, z, u]`. Otherwise
`B` would be a polynomial ring in three variables over `k[t]`, `t ↦ F`, and so would be its base
change to `k[[t]]`, contradicting Proposition 5.1 (line case) with `K = k`. -/
theorem not_isVar_F (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m)
    (hn : 1 ≤ n) (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    ¬ IsVar (F P e n L H) := by
  intro hvar
  obtain ⟨ψ⟩ := nonempty_fibEquiv_of_isVar hvar
  exact (line_formal_not_polynomial (K := k) P hm hn hmn hL hH).false
    ((Algebra.TensorProduct.congr AlgEquiv.refl ψ).trans (algebraTensorAlgEquiv _ _))

end EtaleFibrations
