/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib

/-!
# Computing fibers by base change

All fibers of the fibrations in the paper are computed by the following lemmas.

* `trivial_of_ringHom`: if `E ⊗_A B ≅ E^[m]` and `E → E'` is compatible with the maps from `A`,
  then `E' ⊗_A B ≅ E'^[m]`.
* `trivial_residueField_of_away`, `trivial_atPrime_of_away`: if `A_g ⊗_A B ≅ A_g^[m]` and `g ∉ 𝔭`,
  then the fiber `κ(𝔭) ⊗_A B` and the localization `A_𝔭 ⊗_A B` are polynomial rings.
* `quotTensorEquiv`: `(A ⧸ I) ⊗_A B ≅ B ⧸ I B`.
* `trivial_residueField_of_quot`: if `(A ⧸ I) ⊗_A B ≅ (A ⧸ I)^[m]` and `I ⊆ 𝔭`, then
  `κ(𝔭) ⊗_A B ≅ κ(𝔭)^[m]`.
-/

open MvPolynomial TensorProduct

namespace EtaleFibrations

section RingHom

variable {A B E E' : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing E] [Algebra A E]
  [CommRing E'] [Algebra A E']

/-- Base change of triviality along a ring homomorphism `f : E → E'` compatible with the
`A`-algebra structures: `E' ⊗_A B ≅ E' ⊗_E (E ⊗_A B) ≅ E' ⊗_E E^[m] ≅ E'^[m]`. -/
theorem trivial_of_ringHom {m : ℕ} (f : E →+* E') (hf : f.comp (algebraMap A E) = algebraMap A E')
    (h : Nonempty (E ⊗[A] B ≃ₐ[E] MvPolynomial (Fin m) E)) :
    Nonempty (E' ⊗[A] B ≃ₐ[E'] MvPolynomial (Fin m) E') := by
  letI : Algebra E E' := f.toAlgebra
  haveI : IsScalarTower A E E' := IsScalarTower.of_algebraMap_eq fun a => (congrArg (· a) hf).symm
  exact h.map fun e => (Algebra.TensorProduct.cancelBaseChange A E E' E' B).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans (algebraTensorAlgEquiv E E'))

/-- If `A_g ⊗_A B ≅ A_g^[m]` and `g` becomes a unit in the `A`-algebra `E'`, then
`E' ⊗_A B ≅ E'^[m]`. -/
theorem trivial_of_away_of_isUnit {m : ℕ} (g : A)
    (h : Nonempty (Localization.Away g ⊗[A] B ≃ₐ[Localization.Away g]
      MvPolynomial (Fin m) (Localization.Away g)))
    (hu : IsUnit (algebraMap A E' g)) :
    Nonempty (E' ⊗[A] B ≃ₐ[E'] MvPolynomial (Fin m) E') :=
  trivial_of_ringHom (IsLocalization.Away.lift (S := Localization.Away g) g hu)
    (IsLocalization.Away.lift_comp g hu) h

/-- If `A_g ⊗_A B ≅ A_g^[m]` and `g ∉ 𝔭`, then the fiber `κ(𝔭) ⊗_A B` is `κ(𝔭)^[m]`. -/
theorem trivial_residueField_of_away {m : ℕ} (g : A)
    (h : Nonempty (Localization.Away g ⊗[A] B ≃ₐ[Localization.Away g]
      MvPolynomial (Fin m) (Localization.Away g)))
    (p : Ideal A) [p.IsPrime] (hg : g ∉ p) :
    Nonempty (p.ResidueField ⊗[A] B ≃ₐ[p.ResidueField] MvPolynomial (Fin m) p.ResidueField) :=
  trivial_of_away_of_isUnit g h <| isUnit_iff_ne_zero.mpr <| by
    rwa [Ne, Ideal.algebraMap_residueField_eq_zero]

/-- If `A_g ⊗_A B ≅ A_g^[m]` and `g ∉ 𝔭`, then `A_𝔭 ⊗_A B ≅ A_𝔭^[m]`. -/
theorem trivial_atPrime_of_away {m : ℕ} (g : A)
    (h : Nonempty (Localization.Away g ⊗[A] B ≃ₐ[Localization.Away g]
      MvPolynomial (Fin m) (Localization.Away g)))
    (p : Ideal A) [p.IsPrime] (hg : g ∉ p) :
    Nonempty (Localization.AtPrime p ⊗[A] B ≃ₐ[Localization.AtPrime p]
      MvPolynomial (Fin m) (Localization.AtPrime p)) :=
  trivial_of_away_of_isUnit g h <|
    IsLocalization.map_units (Localization.AtPrime p) (⟨g, hg⟩ : p.primeCompl)

end RingHom

section Quotient

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- `(A ⧸ I) ⊗_A B ≅ B ⧸ I B` as `A ⧸ I`-algebras. -/
noncomputable def quotTensorEquiv (I : Ideal A) :
    (A ⧸ I) ⊗[A] B ≃ₐ[A ⧸ I] B ⧸ I.map (algebraMap A B) :=
  let e₀ : (A ⧸ I) ⊗[A] B ≃ₐ[A] B ⧸ I.map (algebraMap A B) :=
    (Algebra.TensorProduct.comm A (A ⧸ I) B).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.restrictScalars A)
  AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) (by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B) (Ideal.Quotient.mk I a) =
        algebraMap A ((A ⧸ I) ⊗[A] B) a := rfl
    have h2 : algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)) (Ideal.Quotient.mk I a) =
        algebraMap A (B ⧸ I.map (algebraMap A B)) a := rfl
    rw [h1, h2]
    exact e₀.commutes a)

/-- If `(A ⧸ I) ⊗_A B ≅ (A ⧸ I)^[m]` and `I ⊆ 𝔭`, then the fiber `κ(𝔭) ⊗_A B` is `κ(𝔭)^[m]`. -/
theorem trivial_residueField_of_quot {m : ℕ} (I : Ideal A)
    (h : Nonempty ((A ⧸ I) ⊗[A] B ≃ₐ[A ⧸ I] MvPolynomial (Fin m) (A ⧸ I)))
    (p : Ideal A) [p.IsPrime] (hIp : I ≤ p) :
    Nonempty (p.ResidueField ⊗[A] B ≃ₐ[p.ResidueField] MvPolynomial (Fin m) p.ResidueField) :=
  trivial_of_ringHom (Ideal.Quotient.lift I (algebraMap A p.ResidueField) fun a ha => by
      rw [Ideal.algebraMap_residueField_eq_zero]; exact hIp ha)
    (Ideal.Quotient.lift_comp_mk I _ _) h

/-- If `B ⧸ I B ≅ (A ⧸ I)^[m]` as `A ⧸ I`-algebras and `I ⊆ 𝔭`, then the fiber `κ(𝔭) ⊗_A B` is
`κ(𝔭)^[m]`. -/
theorem trivial_residueField_of_quotient {m : ℕ} (I : Ideal A)
    (h : Nonempty ((B ⧸ I.map (algebraMap A B)) ≃ₐ[A ⧸ I] MvPolynomial (Fin m) (A ⧸ I)))
    (p : Ideal A) [p.IsPrime] (hIp : I ≤ p) :
    Nonempty (p.ResidueField ⊗[A] B ≃ₐ[p.ResidueField] MvPolynomial (Fin m) p.ResidueField) :=
  trivial_residueField_of_quot I (h.map (quotTensorEquiv I).trans) p hIp

end Quotient

end EtaleFibrations
