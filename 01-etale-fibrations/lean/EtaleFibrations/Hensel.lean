/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib

/-!
# Hensel-type iteration modulo powers of `x` (paper, Lemma 3.2, used in Lemmas 3.4, 3.6 and 3.7)

Let `R` be a commutative ring, `x ∈ R`, `N ∈ ℕ`, and let `Σ ∈ R[W]` satisfy `Σ = σ₀ + x Σ₁` with
`σ₀ ∈ R`, `Σ₁ ∈ R[W]` (that is, `Σ(W) - Σ(0) ∈ x R[W]`). Put `W⋆ = Σ^{∘N}(0) ∈ R` (`wStar`).
For a ring homomorphism `φ : R → S`, `Σ(a)` for `a ∈ S` means `Σ.eval₂ φ a`.

* (a) `eval₂_sub_dvd`, `iterate_sub_dvd`: `Σ(a) - Σ(b) ∈ x (a - b) S`, and
  `Σ^{∘j}(a) - Σ^{∘j}(b) ∈ x^j (a - b) S`.
* (b) `exists_comp_wStar`, `M_spec`: `Σ(W⋆ + x^N J) - W⋆ - x^N J = x^N M(J)` with
  `M = Hensel.M Σ x N ∈ R[J]`; `eval₂_M` is this identity evaluated at `J = c ∈ S`.
* (c) `sub_iterate_dvd`: if `w - Σ(w) ∈ x^N S`, then `w - W⋆ ∈ x^N S`.
* (d) `exists_eq`, the Hensel step shared by Lemmas 3.4, 3.6 and 3.7: if `w - Σ(w) = x^N c` in `S`,
  then `w = W⋆ + x^N ζ` for some `ζ ∈ S` with `x^N (M(ζ) + c) = 0`, so `c = -M(ζ)` when `x` is a
  non-zero-divisor on `S`.
-/

open Polynomial

namespace EtaleFibrations

namespace Hensel

variable {R : Type*} [CommRing R]

/-- `W⋆ = Σ^{∘N}(0)`, the `N`-th Hensel approximation of a fixed point of `Σ`. -/
noncomputable def wStar (Sg : R[X]) (N : ℕ) : R := (fun a => Sg.eval a)^[N] 0

variable {x σ₀ : R} {Sg Sg₁ : R[X]}

section Hom

variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem eval₂_wStar (N : ℕ) : φ (wStar Sg N) = (fun c => Sg.eval₂ φ c)^[N] 0 := by
  rw [wStar, ← map_zero φ]
  exact Function.Semiconj.iterate_right (fun a => (eval₂_at_apply φ a).symm) N 0

/-- **(a)** `Σ(a) - Σ(b) ∈ x (a - b) S`. -/
theorem eval₂_sub_dvd (hSg : Sg = C σ₀ + C x * Sg₁) (a b : S) :
    φ x * (a - b) ∣ Sg.eval₂ φ a - Sg.eval₂ φ b := by
  have h : Sg.eval₂ φ a - Sg.eval₂ φ b = φ x * (Sg₁.eval₂ φ a - Sg₁.eval₂ φ b) := by
    rw [hSg]; simp only [eval₂_add, eval₂_mul, eval₂_C]; ring
  rw [h, eval₂_eq_eval_map, eval₂_eq_eval_map]
  exact mul_dvd_mul_left _ (sub_dvd_eval_sub a b (Sg₁.map φ))

/-- **(a), iterated.** `Σ^{∘j}(a) - Σ^{∘j}(b) ∈ x^j (a - b) S`. -/
theorem iterate_sub_dvd (hSg : Sg = C σ₀ + C x * Sg₁) (j : ℕ) (a b : S) :
    φ x ^ j * (a - b) ∣ (fun c => Sg.eval₂ φ c)^[j] a - (fun c => Sg.eval₂ φ c)^[j] b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact dvd_trans (mul_dvd_mul_left _ ih) (eval₂_sub_dvd φ hSg _ _)

theorem sub_iterate_dvd (hSg : Sg = C σ₀ + C x * Sg₁) {N : ℕ} {w : S}
    (hw : φ x ^ N ∣ w - Sg.eval₂ φ w) {j : ℕ} (hj : j ≤ N) :
    φ x ^ j ∣ w - (fun c => Sg.eval₂ φ c)^[j] 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← sub_add_sub_cancel _ (Sg.eval₂ φ w)]
    refine dvd_add (dvd_trans (pow_dvd_pow _ hj) hw) (dvd_trans ?_ (eval₂_sub_dvd φ hSg _ _))
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (Nat.le_of_succ_le hj))

end Hom

/-- **(b)** `Σ(W⋆ + x^N J) - W⋆ - x^N J ∈ x^N R[J]`. -/
theorem exists_comp_wStar (hSg : Sg = C σ₀ + C x * Sg₁) (N : ℕ) :
    ∃ M : R[X], Sg.comp (C (wStar Sg N) + C (x ^ N) * X) - C (wStar Sg N) - C (x ^ N) * X =
      C (x ^ N) * M := by
  -- `Σ(W⋆) - W⋆ = Σ^{∘N}(Σ(0)) - Σ^{∘N}(0) ∈ x^N R`
  have h₀ := iterate_sub_dvd (RingHom.id R) hSg N (Sg.eval₂ (RingHom.id R) 0) 0
  rw [← Function.iterate_succ_apply (fun c => Sg.eval₂ (RingHom.id R) c) N 0,
    Function.iterate_succ_apply'] at h₀
  have h₁ := eval₂_sub_dvd C hSg (C (wStar Sg N) + C (x ^ N) * X) (C (wStar Sg N))
  rw [add_sub_cancel_left, eval₂_at_apply] at h₁
  show C (x ^ N) ∣ _
  rw [show Sg.comp (C (wStar Sg N) + C (x ^ N) * X) - C (wStar Sg N) - C (x ^ N) * X =
    (Sg.eval₂ C (C (wStar Sg N) + C (x ^ N) * X) - C (Sg.eval (wStar Sg N))) +
      C (Sg.eval (wStar Sg N) - wStar Sg N) - C (x ^ N) * X by rw [comp, map_sub]; ring]
  refine dvd_sub (dvd_add (dvd_trans ⟨C x * X, by ring⟩ h₁) ?_)
    (dvd_mul_right _ _)
  exact map_dvd C (dvd_trans (dvd_mul_right _ _) h₀)

open Classical in
/-- `M ∈ R[J]` with `Σ(W⋆ + x^N J) - W⋆ - x^N J = x^N M(J)` (`M_spec`). -/
noncomputable def M (Sg : R[X]) (x : R) (N : ℕ) : R[X] :=
  if h : ∃ M : R[X], Sg.comp (C (wStar Sg N) + C (x ^ N) * X) - C (wStar Sg N) - C (x ^ N) * X =
    C (x ^ N) * M then h.choose else 0

theorem M_spec (hSg : Sg = C σ₀ + C x * Sg₁) (N : ℕ) :
    Sg.comp (C (wStar Sg N) + C (x ^ N) * X) - C (wStar Sg N) - C (x ^ N) * X =
      C (x ^ N) * M Sg x N := by
  have h := exists_comp_wStar hSg N
  rw [M, dif_pos h]
  exact h.choose_spec

section Hom

variable {S : Type*} [CommRing S] (φ : R →+* S)

/-- **(b)**, evaluated: `Σ(W⋆ + x^N c) - (W⋆ + x^N c) = x^N M(c)` for `c ∈ S`. -/
theorem eval₂_M (hSg : Sg = C σ₀ + C x * Sg₁) (N : ℕ) (c : S) :
    Sg.eval₂ φ (φ (wStar Sg N) + φ (x ^ N) * c) - (φ (wStar Sg N) + φ (x ^ N) * c) =
      φ (x ^ N) * (M Sg x N).eval₂ φ c := by
  have h := congrArg (eval₂ φ c) (M_spec hSg N)
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_comp, eval₂_add] at h
  linear_combination h

/-- **(d) The Hensel step.** If `w - Σ(w) = x^N c` in `S`, then `w = W⋆ + x^N ζ` for some
`ζ ∈ S` with `x^N (M(ζ) + c) = 0`. -/
theorem exists_eq (hSg : Sg = C σ₀ + C x * Sg₁) (N : ℕ) {w c : S}
    (h : w - Sg.eval₂ φ w = φ (x ^ N) * c) :
    ∃ ζ : S, w = φ (wStar Sg N) + φ (x ^ N) * ζ ∧ φ (x ^ N) * ((M Sg x N).eval₂ φ ζ + c) = 0 := by
  obtain ⟨ζ, hζ⟩ : φ (x ^ N) ∣ w - φ (wStar Sg N) := by
    rw [eval₂_wStar, map_pow]
    exact sub_iterate_dvd φ hSg ⟨c, by rw [h, map_pow]⟩ le_rfl
  have hw : w = φ (wStar Sg N) + φ (x ^ N) * ζ := by linear_combination hζ
  refine ⟨ζ, hw, ?_⟩
  have h' := eval₂_M φ hSg N ζ
  rw [← hw] at h'
  linear_combination -h' - h

end Hom

end Hensel

end EtaleFibrations
