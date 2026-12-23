/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib

/-!
# Laurent series bookkeeping

We use Laurent series `LaurentSeries S = HahnSeries ℤ S` to encode weighted degrees: an element
`a` of degree `δ` is recorded as `a · ε^(-δ)`. This file provides:

* `LBdd n f`: all coefficients of `f` in degrees below `n` vanish, with its behaviour under sums
  and products (`LBdd.mul`, `LBdd.coeff_mul`);
* `scale q`: the ring endomorphism `ε ↦ ε^q`;
* `mapRingHom φ`: applying a ring homomorphism to the coefficients;
* `Γ q p`: the ring homomorphism `(LaurentSeries S)[T] → LaurentSeries (S[T])` that applies
  `scale q` to coefficients and sends `T` to `ε^p T`.
-/

open HahnSeries

-- `LaurentSeries S` carries two `K`-algebra structures, through `S` and through `S⟦X⟧`; we use
-- only the first one, which is the one used by `HahnSeries.embDomainAlgHom` and its relatives.
attribute [-instance] HahnSeries.powerSeriesAlgebra

namespace EtaleFibrations

section LBdd

variable {S : Type*} [CommRing S]

/-- `LBdd n f` says that all coefficients of `f` in degrees below `n` vanish. -/
def LBdd (n : ℤ) (f : LaurentSeries S) : Prop :=
  ∀ k < n, f.coeff k = 0

namespace LBdd

variable {m n a b : ℤ} {f g : LaurentSeries S}

theorem zero (n : ℤ) : LBdd n (0 : LaurentSeries S) := fun _ _ => coeff_zero

theorem mono (h : LBdd n f) (hmn : m ≤ n) : LBdd m f := fun k hk => h k (lt_of_lt_of_le hk hmn)

theorem add (hf : LBdd n f) (hg : LBdd n g) : LBdd n (f + g) := fun k hk => by
  rw [coeff_add, hf k hk, hg k hk, add_zero]

theorem neg (hf : LBdd n f) : LBdd n (-f) := fun k hk => by rw [coeff_neg, hf k hk, neg_zero]

theorem sub (hf : LBdd n f) (hg : LBdd n g) : LBdd n (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) (F : ι → LaurentSeries S) (h : ∀ i ∈ s, LBdd n (F i)) :
    LBdd n (∑ i ∈ s, F i) := fun k hk => by
  rw [coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi k hk

theorem mul (hf : LBdd a f) (hg : LBdd b g) : LBdd (a + b) (f * g) := by
  intro k hk
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_addAntidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hij
  obtain ⟨h1, h2, h3⟩ := hij
  have ha : a ≤ ij.1 := not_lt.mp fun h => h1 (hf _ h)
  have hb : b ≤ ij.2 := not_lt.mp fun h => h2 (hg _ h)
  omega

theorem coeff_mul (hf : LBdd a f) (hg : LBdd b g) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun ij hij hne => ?_) (fun h => ?_)
  · exfalso
    rw [Finset.mem_addAntidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    have ha : a ≤ ij.1 := not_lt.mp fun h => h1 (hf _ h)
    have hb : b ≤ ij.2 := not_lt.mp fun h => h2 (hg _ h)
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
  · rw [Finset.mem_addAntidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at h
    by_contra hne
    exact h ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, rfl⟩

theorem one : LBdd 0 (1 : LaurentSeries S) := fun k hk => by
  rw [coeff_one, if_neg hk.ne]

theorem pow (hf : LBdd a f) (k : ℕ) :
    LBdd (k * a) (f ^ k) ∧ (f ^ k).coeff (k * a) = f.coeff a ^ k := by
  induction k with
  | zero => exact ⟨by simpa using one, by simp [coeff_one]⟩
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℤ) * a = k * a + a := by push_cast; ring
    rw [e, pow_succ, pow_succ]
    exact ⟨ih.1.mul hf, by rw [ih.1.coeff_mul hf, ih.2]⟩

theorem single (n : ℤ) (r : S) : LBdd n (HahnSeries.single n r) := fun k hk => by
  rw [coeff_single_of_ne (ne_of_lt hk)]

theorem C (r : S) : LBdd 0 (HahnSeries.C r : LaurentSeries S) := by
  rw [C_apply]; exact single 0 r

theorem ofPowerSeries (f : PowerSeries S) : LBdd 0 (HahnSeries.ofPowerSeries ℤ S f) := by
  intro k hk
  simp only [ofPowerSeries_apply]
  rw [embDomain_notin_range]
  rintro ⟨j, hj⟩
  simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk] at hj
  omega

end LBdd

/-! ### Rescaling `ε ↦ ε ^ q` -/

variable (K : Type*) [CommRing K] [Algebra K S]

/-- The `K`-algebra endomorphism `ε ↦ ε ^ q` of `LaurentSeries S`. -/
noncomputable def scale (q : ℕ) (hq : 0 < q) : LaurentSeries S →ₐ[K] LaurentSeries S :=
  embDomainAlgHom (AddMonoidHom.mulLeft (q : ℤ)) (mul_right_injective₀ (by positivity))
    fun _ _ => mul_le_mul_iff_of_pos_left (by positivity)

variable {K}

theorem coeff_scale_mul {q : ℕ} (hq : 0 < q) (f : LaurentSeries S) (k : ℤ) :
    (scale K q hq f).coeff (q * k) = f.coeff k :=
  embDomain_coeff (a := k)

theorem coeff_scale_of_not_dvd {q : ℕ} (hq : 0 < q) (f : LaurentSeries S) {j : ℤ}
    (hj : ¬ (q : ℤ) ∣ j) : (scale K q hq f).coeff j = 0 :=
  embDomain_notin_range fun ⟨k, hk⟩ => hj ⟨k, hk.symm⟩

theorem scale_C {q : ℕ} (hq : 0 < q) (r : S) :
    scale K q hq (HahnSeries.C r) = HahnSeries.C r :=
  embDomainRingHom_C

theorem LBdd.scale {q : ℕ} (hq : 0 < q) {n : ℤ} {f : LaurentSeries S} (hf : LBdd n f) :
    LBdd (q * n) (EtaleFibrations.scale K q hq f) := by
  intro j hj
  by_cases hdvd : (q : ℤ) ∣ j
  · obtain ⟨k, rfl⟩ := hdvd
    rw [coeff_scale_mul]
    exact hf k (lt_of_mul_lt_mul_left hj (by positivity))
  · exact coeff_scale_of_not_dvd hq f hdvd

end LBdd

/-! ### Applying a ring homomorphism to coefficients -/

section Map

variable {S S' : Type*} [CommRing S] [CommRing S']

/-- Applying a ring homomorphism to the coefficients of a Laurent series. -/
noncomputable def mapRingHom (φ : S →+* S') : LaurentSeries S →+* LaurentSeries S' where
  toFun f := f.map φ
  map_one' := by ext k; simp only [map_coeff, coeff_one]; split_ifs <;> simp
  map_mul' f g := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp

@[simp]
theorem coeff_mapRingHom (φ : S →+* S') (f : LaurentSeries S) (k : ℤ) :
    (mapRingHom φ f).coeff k = φ (f.coeff k) := rfl

theorem mapRingHom_C (φ : S →+* S') (r : S) :
    mapRingHom φ (HahnSeries.C r) = HahnSeries.C (φ r) := by
  ext k; simp [C_apply, coeff_single]; split_ifs <;> simp

theorem LBdd.mapRingHom (φ : S →+* S') {n : ℤ} {f : LaurentSeries S} (hf : LBdd n f) :
    LBdd n (EtaleFibrations.mapRingHom φ f) := fun k hk => by
  rw [coeff_mapRingHom, hf k hk, map_zero]

end Map

/-! ### The homomorphism `Γ` -/

section Gamma

open Polynomial

variable (K S : Type*) [CommRing K] [CommRing S] [Algebra K S]

/-- The ring homomorphism `(LaurentSeries S)[T] → LaurentSeries (S[T])` which applies
`ε ↦ ε ^ q` to the coefficients and sends `T` to `ε ^ p T`. -/
noncomputable def Γr (q : ℕ) (hq : 0 < q) (p : ℤ) : (LaurentSeries S)[X] →+* LaurentSeries S[X] :=
  eval₂RingHom ((mapRingHom (Polynomial.C : S →+* S[X])).comp (scale K q hq).toRingHom)
    (HahnSeries.single p Polynomial.X)

/-- `Γr` as a homomorphism of `K`-algebras. -/
noncomputable def Γ (q : ℕ) (hq : 0 < q) (p : ℤ) : (LaurentSeries S)[X] →ₐ[K] LaurentSeries S[X] :=
  { Γr K S q hq p with
    commutes' := fun c => by
      simp only [Γr, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, coe_eval₂RingHom, Polynomial.algebraMap_apply, eval₂_C,
        RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        HahnSeries.algebraMap_apply, scale_C, mapRingHom_C] }

variable {K S}

theorem Γ_C (q : ℕ) (hq : 0 < q) (p : ℤ) (f : LaurentSeries S) :
    Γ K S q hq p (Polynomial.C f) = mapRingHom Polynomial.C (scale K q hq f) := by
  simp [Γ, Γr]

theorem Γ_X (q : ℕ) (hq : 0 < q) (p : ℤ) :
    Γ K S q hq p (Polynomial.X) = HahnSeries.single p Polynomial.X := by
  simp [Γ, Γr]

theorem coeff_mul_single' {R : Type*} [CommRing R] (f : LaurentSeries R) (b a : ℤ) (r : R) :
    (f * HahnSeries.single b r).coeff a = f.coeff (a - b) * r := by
  have := HahnSeries.coeff_mul_single_add (x := f) (r := r) (a := a - b) (b := b)
  rwa [sub_add_cancel] at this

theorem coeff_coeff_Γ (q : ℕ) (hq : 0 < q) (p : ℤ) (F : (LaurentSeries S)[X]) (k : ℤ) (i : ℕ) :
    ((Γ K S q hq p F).coeff k).coeff i = (scale K q hq (F.coeff i)).coeff (k - i * p) := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Γ_C, Γ_X, single_pow, HahnSeries.coeff_sum,
    Polynomial.finset_sum_coeff, coeff_mul_single', coeff_mapRingHom, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero, HahnSeries.coeff_zero]

end Gamma

end EtaleFibrations
