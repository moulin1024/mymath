/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Family

/-!
# The element `F = y + x φ` of Section 3

`Fam.Fφ P e Φ = y + x Φ(x, v, w)` is the element `F = y + x φ` of Proposition 3.5 and Lemma 3.6,
and `Fam.F_eq_Fφ` shows that `F = y + xⁿ (v L(w) + H)` has this form when `n ≥ 1`. (The generic
`Fam.Qg`, `Fam.Δg` used in Section 3 are in `EtaleFibrations.Family`.)
-/

open MvPolynomial

namespace EtaleFibrations

namespace Fam

section Fphi

variable {R : Type*} [CommRing R]

/-- `F = y + x φ(x, v, w)` with `φ = Φ(x, v, w)` (Proposition 3.5 and Lemma 3.6). -/
noncomputable def Fφ (P : Polynomial R) (e : ℕ) (Φ : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 4) R :=
  y + x * aeval ![x, v P e, w P e] Φ

/-- For `n ≥ 1`, `F = y + xⁿ (v L(w) + H(x, v, w))` equals `y + x φ` with
`φ = xⁿ⁻¹ (v L(w) + H)`. -/
theorem F_eq_Fφ (P : Polynomial R) (e : ℕ) {n : ℕ} (hn : 1 ≤ n) (L : Polynomial R)
    (H : MvPolynomial (Fin 3) R) :
    F P e n L H = Fφ P e (X 0 ^ (n - 1) * (X 1 * Polynomial.aeval (X 2) L + H)) := by
  have hL : aeval ![x, v P e, w P e] (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R) L) =
      Polynomial.aeval (w P e) L := by
    rw [← Polynomial.aeval_algHom_apply]; simp
  rw [F, Fφ, map_mul, map_pow, map_add, map_mul, hL]
  simp only [aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  ring

end Fphi

end Fam

end EtaleFibrations
