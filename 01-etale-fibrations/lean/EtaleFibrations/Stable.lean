/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Translation
import EtaleFibrations.Stability
import EtaleFibrations.Flat
import EtaleFibrations.FiberLemmas
import EtaleFibrations.Defs

/-!
# `F = y + x φ` is a `1`-stable `x`-variable; flatness and the fibers over `s = 0`
(paper, Proposition 3.5(ii), (iii))

Let `F = Fam.Fφ P e Φ = y + x Φ(x, v, w)`, `N = e (m + 1)`, `B = k[x, y, z, u]` and
`B[T] = k[X₀, …, X₄]`.

* `isStableXVar_Fφ` (Proposition 3.5(ii)). Let `D = k[x, z, u]`, so that `B[T] = D[y, T]`
  (`yzEquiv`). In `D[y]`, `F = g(y)` with `g(ξ) = ξ + x ℓ(ξ)`. Lemma 3.4
  (`Stability.exists_stability_aut`, `D` noetherian) gives a `D`-automorphism `Φ₁` of `D[y, T]`
  with `Φ₁(y) = F + x^N T`; it fixes `x ∈ D`. With the translation `τ` of Lemma 3.3,
  `σ = τ⁻¹ ∘ Φ₁` fixes `x` and maps `y` to `τ⁻¹(F + x^N T) = F`.
* `flat_plane` (Proposition 3.5(iii), flatness over `A = k[s, t]`, `s ↦ x`, `t ↦ F`). `σ` turns
  `B[T]` into `k[X₀, …, X₄]` with `s ↦ X₀`, `t ↦ X₁`, so `B[T] ≅ A^[3]` over `A`, and `B` is flat
  (`flat_of_polynomial_equiv`).
* `flat_line` (flatness over `k[t]`, `t ↦ F`). `B` is a domain and `k[t] → B` is injective
  (`F ≡ y` modulo `x`), so `B` is a torsion-free module over the principal ideal domain `k[t]`,
  hence flat (`flat_of_algebraMap_injective`).
* `finiteType`: `B` is of finite type over `k[t₁, …, t_d]` for any `g`.
* `quotEquiv`, `fiber_of_mem` (Proposition 3.5(iii), the fibers over primes containing `s`):
  `B / xB = k[y, z, u] = (A / sA)[z, u]`, because `F ≡ y` modulo `x` (`quotMap`: `x ↦ 0`,
  `y ↦ t`, is `A`-linear); `trivial_residueField_of_quotient` then gives every fiber over `𝔭 ∋ s`.
-/

open MvPolynomial TensorProduct

namespace EtaleFibrations

namespace Stable

variable {k : Type*} [Field k]

/-! ### `B[T] = D[y, T]` with `D = k[x, z, u]` -/

/-- `Fin 5 ≃ Fin 2 ⊕ Fin 3`: `y ↦ inl 0`, `T ↦ inl 1`, `x ↦ inr 0`, `z ↦ inr 1`, `u ↦ inr 2`. -/
def splitYT : Fin 5 ≃ Fin 2 ⊕ Fin 3 where
  toFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inl 1]
  invFun := Sum.elim ![1, 4] ![0, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

/-- `B[T] ≅ D[y, T]`, `D = k[x, z, u]`. -/
noncomputable def yzEquiv :
    MvPolynomial (Fin 5) k ≃ₐ[k] MvPolynomial (Fin 2) (MvPolynomial (Fin 3) k) :=
  (renameEquiv k splitYT).trans (sumAlgEquiv k (Fin 2) (Fin 3))

theorem yzEquiv_X (i : Fin 5) :
    yzEquiv (X i : MvPolynomial (Fin 5) k) = (sumToIter k (Fin 2) (Fin 3)) (X (splitYT i)) := by
  simp [yzEquiv]

@[simp] theorem yzEquiv_X0 : yzEquiv (X 0 : MvPolynomial (Fin 5) k) = C (X 0) := by
  rw [yzEquiv_X]; exact sumToIter_Xr k (Fin 2) (Fin 3) 0
@[simp] theorem yzEquiv_X1 : yzEquiv (X 1 : MvPolynomial (Fin 5) k) = X 0 := by
  rw [yzEquiv_X]; exact sumToIter_Xl k (Fin 2) (Fin 3) 0
@[simp] theorem yzEquiv_X2 : yzEquiv (X 2 : MvPolynomial (Fin 5) k) = C (X 1) := by
  rw [yzEquiv_X]; exact sumToIter_Xr k (Fin 2) (Fin 3) 1
@[simp] theorem yzEquiv_X3 : yzEquiv (X 3 : MvPolynomial (Fin 5) k) = C (X 2) := by
  rw [yzEquiv_X]; exact sumToIter_Xr k (Fin 2) (Fin 3) 2
@[simp] theorem yzEquiv_X4 : yzEquiv (X 4 : MvPolynomial (Fin 5) k) = X 1 := by
  rw [yzEquiv_X]; exact sumToIter_Xl k (Fin 2) (Fin 3) 1

/-- `B = D[y]`, as a map `B → D[ξ]`. -/
noncomputable def toDξ : MvPolynomial (Fin 4) k →ₐ[k] Polynomial (MvPolynomial (Fin 3) k) :=
  aeval ![Polynomial.C (X 0), Polynomial.X, Polynomial.C (X 1), Polynomial.C (X 2)]

theorem yzEquiv_rename (b : MvPolynomial (Fin 4) k) :
    yzEquiv (rename Fin.castSucc b) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) (MvPolynomial (Fin 3) k)) (toDξ b) := by
  have h : (yzEquiv (k := k)).toAlgHom.comp (rename Fin.castSucc) =
      ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) (MvPolynomial (Fin 3) k))).restrictScalars
        k).comp toDξ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [toDξ, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun h b

/-! ### Proposition 3.5(ii) -/

section StableVar

variable (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

theorem toDξ_Fφ : toDξ (Fam.Fφ P e Φ) = Polynomial.X +
    Polynomial.C (X 0) * toDξ (aeval ![Fam.x, Fam.v P e, Fam.w P e] Φ) := by
  simp [Fam.Fφ, toDξ]

/-- **Proposition 3.5(ii)** (paper). `F = y + x Φ(x, v, w)` is a `1`-stable `x`-variable of `B`:
some `k`-automorphism of `B[T] = k[x, y, z, u, T]` fixes `x` and maps `y` to `F`. -/
theorem isStableXVar_Fφ : IsStableXVar (Fam.Fφ P e Φ) := by
  set N := e * (P.natDegree + 1)
  set ℓ := toDξ (aeval ![Fam.x, Fam.v P e, Fam.w P e] Φ)
  obtain ⟨Φ₁, hΦ₁⟩ := Stability.exists_stability_aut (X 0 : MvPolynomial (Fin 3) k) N ℓ
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero 0))
  set σ₁ : MvPolynomial (Fin 5) k ≃ₐ[k] MvPolynomial (Fin 5) k :=
    ((yzEquiv (k := k)).trans (Φ₁.restrictScalars k)).trans yzEquiv.symm with hσ₁
  have h0 : σ₁ (X 0) = X 0 := by
    rw [hσ₁, AlgEquiv.trans_apply, AlgEquiv.trans_apply, yzEquiv_X0,
      AlgEquiv.restrictScalars_apply, ← MvPolynomial.algebraMap_eq, Φ₁.commutes,
      MvPolynomial.algebraMap_eq, AlgEquiv.symm_apply_eq, yzEquiv_X0]
  have h1 : σ₁ (X 1) = Translation.tau P e (rename Fin.castSucc (Fam.Fφ P e Φ)) := by
    rw [hσ₁, AlgEquiv.trans_apply, AlgEquiv.trans_apply, yzEquiv_X1,
      AlgEquiv.restrictScalars_apply, hΦ₁, AlgEquiv.symm_apply_eq, Translation.tau_Fφ]
    simp only [map_add, map_mul, map_pow, yzEquiv_rename, toDξ_Fφ,
      Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ℓ, N]
    rw [yzEquiv_X0, yzEquiv_X4]
  refine ⟨σ₁.trans (Translation.tau P e).symm, ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, h0, AlgEquiv.symm_apply_eq, (Translation.tau_spec P e).1]
  · rw [AlgEquiv.trans_apply, h1, AlgEquiv.symm_apply_apply]

end StableVar

/-! ### Flatness and finite type (Proposition 3.5(iii)) -/

section Generic

variable {d : ℕ} (g : Fin d → MvPolynomial (Fin 4) k)

/-- `B[T] ≅ k[X₀, …, X₄]`, `b ↦ b`, `T ↦ X₄`. -/
noncomputable def polyEquiv : Polynomial (Fib k g) ≃ₐ[k] MvPolynomial (Fin 5) k :=
  ((optionEquivLeft k (Fin 4)).symm.trans (renameEquiv k finSuccEquivLast.symm) :
    Polynomial (MvPolynomial (Fin 4) k) ≃ₐ[k] MvPolynomial (Fin 5) k)

theorem polyEquiv_C (b : MvPolynomial (Fin 4) k) :
    polyEquiv g (Polynomial.C b) = rename Fin.castSucc b := by
  have h : ((optionEquivLeft k (Fin 4)).symm.trans (renameEquiv k finSuccEquivLast.symm) :
      Polynomial (MvPolynomial (Fin 4) k) ≃ₐ[k] MvPolynomial (Fin 5) k).toAlgHom.comp
        (Polynomial.CAlgHom) = rename Fin.castSucc := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp
  exact DFunLike.congr_fun h b

/-- `k[X₀, …, X_{d+r-1}] ≅ k[X₀, …, X_{d-1}][Y₀, …, Y_{r-1}]`, `X_i ↦ X_i` (`i < d`),
`X_{d+j} ↦ Y_j`. -/
noncomputable def splitEquiv (d r : ℕ) :
    MvPolynomial (Fin (d + r)) k ≃ₐ[k] MvPolynomial (Fin r) (MvPolynomial (Fin d) k) :=
  (renameEquiv k (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d) (Fin r)))).trans
    (sumAlgEquiv k (Fin r) (Fin d))

theorem splitEquiv_castAdd (r : ℕ) (i : Fin d) :
    splitEquiv (k := k) d r (X (Fin.castAdd r i)) = C (X i) := by
  simp [splitEquiv, sumToIter_Xr]

variable {r : ℕ}

/-- If a `k`-isomorphism `σ : k[X₀, …, X_{d+r-1}] → B[T]` maps `X_i` to `g i` for `i < d`, then
`B[T] ≅ A^[r]` as algebras over `A = k[t₀, …, t_{d-1}]`, `tᵢ ↦ g i`. -/
noncomputable def polyAlgEquiv (σ : MvPolynomial (Fin (d + r)) k ≃ₐ[k] MvPolynomial (Fin 5) k)
    (hσ : ∀ i, σ (X (Fin.castAdd r i)) = rename Fin.castSucc (g i)) :
    Polynomial (Fib k g) ≃ₐ[MvPolynomial (Fin d) k] MvPolynomial (Fin r) (MvPolynomial (Fin d) k) :=
  let ε : Polynomial (Fib k g) ≃ₐ[k] MvPolynomial (Fin r) (MvPolynomial (Fin d) k) :=
    ((polyEquiv g).trans σ.symm).trans (splitEquiv d r)
  AlgEquiv.ofRingEquiv (f := ε.toRingEquiv) (by
    have h : ε.toAlgHom.comp
        (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Polynomial (Fib k g))) =
        IsScalarTower.toAlgHom k _ _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', IsScalarTower.coe_toAlgHom',
        Polynomial.algebraMap_apply, Fib.algebraMap_X, Fib.ofPoly_apply,
        MvPolynomial.algebraMap_eq]
      show splitEquiv d r (σ.symm (polyEquiv g (Polynomial.C (g i)))) = C (X i)
      rw [polyEquiv_C, ← hσ, AlgEquiv.symm_apply_apply, splitEquiv_castAdd]
    intro a
    exact DFunLike.congr_fun h a)

/-- `B` is of finite type over `k[t₀, …, t_{d-1}]`, for any `g`. -/
theorem finiteType : Algebra.FiniteType (MvPolynomial (Fin d) k) (Fib k g) := by
  haveI : Algebra.FiniteType k (Fib k g) :=
    inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin 4) k))
  exact Algebra.FiniteType.of_restrictScalars_finiteType k _ _

end Generic

variable (P : Polynomial k) (e : ℕ) (Φ : MvPolynomial (Fin 3) k)

/-- **Proposition 3.5(ii)**: `B[T] = A^[3]` for `A = k[s, t]`, `s ↦ x`, `t ↦ F`. -/
theorem nonempty_polyAlgEquiv_plane :
    Nonempty (Polynomial (Fib k ![Fam.x, Fam.Fφ P e Φ]) ≃ₐ[MvPolynomial (Fin 2) k]
      MvPolynomial (Fin 3) (MvPolynomial (Fin 2) k)) := by
  obtain ⟨σ, h0, h1⟩ := isStableXVar_Fφ P e Φ
  refine ⟨polyAlgEquiv (r := 3) _ σ fun i => ?_⟩
  fin_cases i
  · exact h0.trans (by simp)
  · exact h1

/-- **Proposition 3.5(iii)**, flatness: `B` is flat over `A = k[s, t]`, `s ↦ x`, `t ↦ F`. -/
theorem flat_plane : Module.Flat (MvPolynomial (Fin 2) k) (Fib k ![Fam.x, Fam.Fφ P e Φ]) :=
  flat_of_polynomial_equiv (nonempty_polyAlgEquiv_plane P e Φ).some

/-- `k[t] → B`, `t ↦ F`, is injective: modulo `x` it is `t ↦ y`, since `F ≡ y` modulo `x`. -/
theorem algebraMap_line_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin 1) k) (Fib k ![Fam.Fφ P e Φ])) := by
  have h : (aeval ![0, X 1, X 2, X 3] : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k).comp
      (aeval ![Fam.Fφ P e Φ]) = rename fun _ => 1 := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    simp [Fam.Fφ]
  intro a b hab
  refine rename_injective (fun _ : Fin 1 => (1 : Fin 4)) (fun i j _ => Subsingleton.elim i j) ?_
  rw [← AlgHom.congr_fun h a, ← AlgHom.congr_fun h b, AlgHom.comp_apply, AlgHom.comp_apply]
  exact congrArg _ hab

/-- Flatness of `B` over `k[t]`, `t ↦ F`: `B` is a domain and `k[t] → B` is injective, so `B` is a
torsion-free module over the principal ideal domain `k[t]`, hence flat. -/
theorem flat_line : Module.Flat (MvPolynomial (Fin 1) k) (Fib k ![Fam.Fφ P e Φ]) := by
  haveI : IsPrincipalIdealRing (MvPolynomial (Fin 1) k) :=
    IsPrincipalIdealRing.of_surjective ((pUnitAlgEquiv.{_, 0} k).symm.trans
      (renameEquiv k (Equiv.ofUnique PUnit (Fin 1)))) (AlgEquiv.surjective _)
  haveI : IsDomain (Fib k ![Fam.Fφ P e Φ]) := inferInstanceAs (IsDomain (MvPolynomial (Fin 4) k))
  exact flat_of_algebraMap_injective (algebraMap_line_injective P e Φ)

/-! ### The fibers over primes containing `s` (Proposition 3.5(iii)) -/

section Fiber

local notation "A" => MvPolynomial (Fin 2) k
local notation "Ī" => (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)})
local notation "Bₓ" => Fib k ![Fam.x, Fam.Fφ P e Φ]
local notation "J" => Ideal.map (algebraMap A Bₓ) Ī

/-- `B → (A / sA)[z, u]`, `x ↦ 0`, `y ↦ t`, `z ↦ z`, `u ↦ u`; it is `A`-linear because
`F ≡ y` modulo `x`. -/
noncomputable def quotMap : Bₓ →ₐ[A] MvPolynomial (Fin 2) (A ⧸ Ī) where
  __ := (aeval ![0, C (Ideal.Quotient.mk Ī (X 1)), X 0, X 1] :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) (A ⧸ Ī))
  commutes' a := by
    have h : (aeval ![0, C (Ideal.Quotient.mk Ī (X 1)), X 0, X 1] :
        MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) (A ⧸ Ī)).comp
        (aeval ![Fam.x, Fam.Fφ P e Φ]) = IsScalarTower.toAlgHom k A _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp [Fam.x, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      · simp [Fam.Fφ]
    exact DFunLike.congr_fun h a

theorem quotMap_X (i : Fin 4) :
    quotMap P e Φ (X i) = ![0, C (Ideal.Quotient.mk Ī (X 1)), X 0, X 1] i :=
  aeval_X (R := k) _ i

theorem x_mem : (X 0 : Bₓ) ∈ J := by
  simpa using Ideal.mem_map_of_mem (algebraMap A Bₓ) (Ideal.mem_span_singleton_self (X 0 : A))

/-- `(A / sA)[z, u] → B / xB`. -/
noncomputable def quotBwd : MvPolynomial (Fin 2) (A ⧸ Ī) →ₐ[A ⧸ Ī] Bₓ ⧸ J :=
  aeval ![Ideal.Quotient.mk J (X 2), Ideal.Quotient.mk J (X 3)]

/-- **Proposition 3.5(iii)**, the special fiber: `B / xB ≅ (A / sA)[z, u]` as `A / sA`-algebras,
because `F ≡ y` modulo `x`. -/
noncomputable def quotEquiv : (Bₓ ⧸ J) ≃ₐ[A ⧸ Ī] MvPolynomial (Fin 2) (A ⧸ Ī) := by
  refine AlgEquiv.ofAlgHom ((Ideal.Quotient.liftₐ J (quotMap P e Φ) fun b hb => ?_)
    |>.extendScalarsOfSurjective Ideal.Quotient.mk_surjective) (quotBwd P e Φ) ?_ ?_
  · suffices J ≤ RingHom.ker (quotMap P e Φ) from this hb
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, MvPolynomial.algebraMap_apply,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), map_zero]
  · refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, quotBwd, aeval_X, AlgHom.id_apply]
    fin_cases i
    · exact quotMap_X P e Φ 2
    · exact quotMap_X P e Φ 3
  · refine AlgHom.restrictScalars_injective A (Ideal.Quotient.algHom_ext A
      (AlgHom.restrictScalars_injective k (MvPolynomial.algHom_ext fun i => ?_)))
    show quotBwd P e Φ (quotMap P e Φ (X i)) = Ideal.Quotient.mk J (X i)
    rw [quotMap_X]
    fin_cases i
    · show quotBwd P e Φ 0 = _
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact x_mem P e Φ
    · show quotBwd P e Φ (C (Ideal.Quotient.mk Ī (X 1))) = _
      rw [quotBwd, aeval_C, Ideal.Quotient.algebraMap_quotient_map_quotient, Fib.algebraMap_X,
        Fib.ofPoly_apply, Ideal.Quotient.eq]
      have hF : (![Fam.x, Fam.Fφ P e Φ] 1 : MvPolynomial (Fin 4) k) - X 1 =
          X 0 * aeval ![Fam.x, Fam.v P e, Fam.w P e] Φ := by simp [Fam.Fφ, Fam.x, Fam.y]
      exact hF ▸ Ideal.mul_mem_right _ _ (x_mem P e Φ)
    · exact aeval_X (R := A ⧸ Ī) _ (0 : Fin 2)
    · exact aeval_X (R := A ⧸ Ī) _ (1 : Fin 2)

/-- **Proposition 3.5(iii)**, the fibers over the primes containing `s`: if `s ∈ 𝔭`, then
`κ(𝔭) ⊗_A B ≅ κ(𝔭)^[2]`. -/
theorem fiber_of_mem (p : Ideal (MvPolynomial (Fin 2) k)) [p.IsPrime]
    (hp : (X 0 : MvPolynomial (Fin 2) k) ∈ p) :
    Nonempty (p.ResidueField ⊗[MvPolynomial (Fin 2) k] Fib k ![Fam.x, Fam.Fφ P e Φ] ≃ₐ[p.ResidueField]
      MvPolynomial (Fin 2) p.ResidueField) :=
  trivial_residueField_of_quotient Ī ⟨quotEquiv P e Φ⟩ p
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp))

end Fiber

end Stable

end EtaleFibrations
