/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Hensel

/-!
# Stability (paper, Lemma 3.4)

Let `D` be a noetherian ring, `x ∈ D` a non-zero-divisor, `N ∈ ℕ`, `ℓ ∈ D[ξ]` and
`g(ξ) = ξ + x ℓ(ξ)`. **Lemma 3.4** (`exists_stability_aut`): `ξ ↦ g(ξ) + x^N T` extends to a
`D`-algebra automorphism `Φ` of `D[ξ, T]`. (In Lean, `ξ = Y = X₀` and `T = X₁`.)

This is the Hensel lemma (`EtaleFibrations.Hensel`) over `R = D[η]` for `Σ(W) = η - x ℓ(W)`. With
`G(η) = W⋆ = Σ^{∘N}(0)` and `M ∈ R[J]` such that `Σ(G(η) + x^N J) - G(η) - x^N J = x^N M(η, J)`,
and with `D[ξ, T]` an `R`-algebra by `η ↦ g(ξ) + x^N T`, we have `ξ - Σ(ξ) = -x^N T`, so the
Hensel step (`Hensel.exists_eq`) gives `ξ = G(g(ξ) + x^N T) + x^N ζ` with `M(g(ξ) + x^N T, ζ) = T`.
Hence `Φ : (ξ, T) ↦ (g(ξ) + x^N T, ζ)` and `Ψ : (ξ, T) ↦ (G(ξ) + x^N T, M(ξ, T))` satisfy
`Φ ∘ Ψ = id`, checked on `ξ` and `T`, so `Φ` is surjective. The ring `D[ξ, T]` is noetherian
(Hilbert's basis theorem), and a surjective endomorphism of a noetherian ring is injective
(`injective_of_surjective`), so `Φ` is an automorphism.
-/

open Polynomial

namespace EtaleFibrations

namespace Stability

/-- A surjective endomorphism `f` of a noetherian ring is injective: the chain of ideals
`ker f ⊆ ker f² ⊆ ⋯` is stationary from some `n` on, and if `f a = 0`, then `a = fⁿ b` for some
`b ∈ ker fⁿ⁺¹ = ker fⁿ`, so `a = 0`. -/
theorem injective_of_surjective {S : Type*} [CommRing S] [IsNoetherianRing S] (f : S →+* S)
    (hf : Function.Surjective f) : Function.Injective f := by
  have hmono : Monotone fun n => RingHom.ker (f ^ n) := monotone_nat_of_le_succ fun n a ha => by
    rw [RingHom.mem_ker, RingHom.coe_pow] at ha ⊢
    rw [Function.iterate_succ_apply', ha, map_zero]
  obtain ⟨n, hn⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian S S) ⟨_, hmono⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := hf.iterate n a
  have hb : b ∈ RingHom.ker (f ^ (n + 1)) := by
    rw [RingHom.mem_ker, RingHom.coe_pow, Function.iterate_succ_apply', ha]
  rw [← show RingHom.ker (f ^ n) = RingHom.ker (f ^ (n + 1)) from hn (n + 1) n.le_succ,
    RingHom.mem_ker, RingHom.coe_pow] at hb
  exact hb

variable {D : Type*} [CommRing D]

/-- `Σ(W) = η - x ℓ(W) ∈ D[η][W]`. -/
noncomputable def Sg (x : D) (ℓ : D[X]) : D[X][X] := C X - C (C x) * ℓ.map C

theorem eval₂_Sg {S : Type*} [CommRing S] [Algebra D S] (φ : D[X] →ₐ[D] S) (x : D) (ℓ : D[X])
    (a : S) : (Sg x ℓ).eval₂ (φ : D[X] →+* S) a = φ X - φ (C x) * aeval a ℓ := by
  have h : (φ : D[X] →+* S).comp C = algebraMap D S := by
    rw [← Polynomial.algebraMap_eq]; exact φ.comp_algebraMap
  simp [Sg, eval₂_map, h, aeval_def]

variable (x : D) (N : ℕ) (ℓ : D[X])

local notation "Y" => (MvPolynomial.X 0 : MvPolynomial (Fin 2) D)
local notation "T" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) D)
local notation "cx" => (MvPolynomial.C x : MvPolynomial (Fin 2) D)

/-- **Lemma 3.4.** If `D` is noetherian, `x` is a non-zero-divisor of `D` and
`g(ξ) = ξ + x ℓ(ξ)`, then `ξ ↦ g(ξ) + x^N T` extends to a `D`-algebra automorphism of
`D[ξ, T]`. -/
theorem exists_stability_aut [IsNoetherianRing D] (hx : x ∈ nonZeroDivisors D) :
    ∃ Φ : MvPolynomial (Fin 2) D ≃ₐ[D] MvPolynomial (Fin 2) D,
      Φ Y = aeval Y (X + C x * ℓ) + MvPolynomial.C (x ^ N) * T := by
  have hxN (a b : MvPolynomial (Fin 2) D) (h : cx ^ N * a = cx ^ N * b) : a = b := by
    ext m
    rw [← MvPolynomial.C_pow] at h
    simpa only [MvPolynomial.coeff_C_mul, mul_cancel_left_mem_nonZeroDivisors (pow_mem hx N)]
      using congrArg (MvPolynomial.coeff m) h
  have hSg : Sg x ℓ = C X + C (C x) * -(ℓ.map C) := by rw [Sg]; ring
  set G := Hensel.wStar (Sg x ℓ) N
  set M := Hensel.M (Sg x ℓ) (C x) N
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = Y + cx * aeval Y ℓ + cx ^ N * T := ⟨_, rfl⟩
  set φ : D[X] →ₐ[D] MvPolynomial (Fin 2) D := aeval a₁
  obtain ⟨ev, hev⟩ : ∃ f : D[X] →ₐ[D] MvPolynomial (Fin 2) D, f = aeval Y := ⟨_, rfl⟩
  have hφX : φ X = a₁ := aeval_X _
  have hφc : ∀ n, φ (C x ^ n) = cx ^ n := by simp [φ, MvPolynomial.algebraMap_eq]
  -- the Hensel step at `w = ξ`, `c = -T`
  obtain ⟨ζ, hζ, hM⟩ := Hensel.exists_eq (φ : D[X] →+* _) hSg N (w := Y) (c := -T) (by
    rw [eval₂_Sg, RingHom.coe_coe, hφc, hφX, ← pow_one (C x), hφc, ha₁]; ring)
  simp only [RingHom.coe_coe, hφc] at hζ hM
  set Φ : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D := MvPolynomial.aeval ![a₁, ζ]
  set Ψ : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D :=
    MvPolynomial.aeval ![ev G + cx ^ N * T, M.eval₂ (ev : D[X] →+* _) T]
  have hΦev : Φ.comp ev = φ := Polynomial.algHom_ext (by simp [Φ, hev, φ])
  -- `Φ ∘ Ψ = id`, checked on `ξ` and `T`
  have hΦΨ : Φ.comp Ψ = AlgHom.id D _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · show Φ (Ψ Y) = Y
      simp only [Ψ, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_add, map_mul, map_pow,
        ← AlgHom.comp_apply, hΦev]
      simp only [Φ, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hζ.symm
    · show Φ (Ψ T) = T
      simp only [Ψ, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← AlgHom.coe_toRingHom, hom_eval₂, ← AlgHom.comp_toRingHom, hΦev]
      simp only [AlgHom.coe_toRingHom, Φ, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact hxN _ _ (by linear_combination hM)
  have hsurj : Function.Surjective Φ := fun a => ⟨Ψ a, AlgHom.congr_fun hΦΨ a⟩
  -- a surjective endomorphism of the noetherian ring `D[ξ, T]` is injective
  have hinj : Function.Injective Φ := injective_of_surjective Φ.toRingHom hsurj
  exact ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩, by simp [Φ, ha₁, MvPolynomial.algebraMap_eq]⟩

end Stability

end EtaleFibrations
