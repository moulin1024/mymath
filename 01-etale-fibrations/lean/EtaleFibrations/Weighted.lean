/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Laurent

/-!
# Weighted degrees through the Rees map

Let `w : σ → ℤ` be integer weights on the variables of `D = K[X_j]`. The Rees map
`rees w : D → LaurentSeries D` sends `X j` to `X j · ε^(-w j)`, so that a weighted homogeneous
element of degree `δ` is sent to itself times `ε^(-δ)`. We define

* `InFilt w δ a`: every monomial of `a` has weight at most `δ`;
* `comp w δ a`: the weighted homogeneous component of `a` of degree `δ`;

and prove the main tool of the formalization, `filtered`: a `K`-algebra homomorphism
`φ : D → LaurentSeries S` which does not lower degrees on the variables does not lower degrees
anywhere, and its coefficient in the top degree is computed by the homomorphism `topHom w φ`
applied to the top component. This is the mechanism behind the leading substitutions of the
paper (Lemma 2.3).
-/

open MvPolynomial

set_option synthInstance.maxHeartbeats 400000

attribute [-instance] HahnSeries.powerSeriesAlgebra

namespace EtaleFibrations

variable {σ K : Type*} [CommRing K] (w : σ → ℤ)

/-- The Rees map `X j ↦ X j · ε^(-w j)`. -/
noncomputable def rees : MvPolynomial σ K →ₐ[K] LaurentSeries (MvPolynomial σ K) :=
  aeval fun j => HahnSeries.single (-w j) (X j)

theorem rees_X (j : σ) : rees w (X j : MvPolynomial σ K) = HahnSeries.single (-w j) (X j) := by
  simp [rees]

theorem rees_C (c : K) : rees w (C c : MvPolynomial σ K) = HahnSeries.C (C c) := by
  rw [← algebraMap_eq, AlgHom.commutes, HahnSeries.algebraMap_apply, algebraMap_eq]

theorem rees_monomial (e : σ →₀ ℕ) (c : K) :
    rees w (monomial e c) = HahnSeries.single (-(Finsupp.weight w e)) (monomial e c) := by
  induction e using Finsupp.induction generalizing c with
  | zero => rw [monomial_zero', rees_C, map_zero, neg_zero, HahnSeries.C_apply]
  | single_add j n e _ _ ih =>
    rw [add_comm, monomial_add_single, map_mul, ih, map_pow, rees_X, HahnSeries.single_pow,
      HahnSeries.single_mul_single, map_add, Finsupp.weight_single]
    congr 1
    rw [smul_neg, neg_add]

theorem coeff_rees (a : MvPolynomial σ K) (k : ℤ) :
    (rees w a).coeff k = weightedHomogeneousComponent w (-k) a := by
  classical
  induction a using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [rees_monomial, HahnSeries.coeff_single, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_monomial w e c rfl))]
    simp only [show (k = -Finsupp.weight w e) ↔ (-k = Finsupp.weight w e) by omega]
  | add a b ha hb => rw [map_add, HahnSeries.coeff_add, ha, hb, map_add]

/-- Every monomial of `a` has weight at most `δ`. -/
def InFilt (δ : ℤ) (a : MvPolynomial σ K) : Prop :=
  LBdd (-δ) (rees w a)

/-- The weighted homogeneous component of `a` of degree `δ`. -/
noncomputable def comp (δ : ℤ) (a : MvPolynomial σ K) : MvPolynomial σ K :=
  (rees w a).coeff (-δ)

theorem comp_eq (δ : ℤ) (a : MvPolynomial σ K) :
    comp w δ a = weightedHomogeneousComponent w δ a := by
  rw [comp, coeff_rees, neg_neg]

theorem inFilt_iff {δ : ℤ} {a : MvPolynomial σ K} :
    InFilt w δ a ↔ ∀ d ∈ a.support, Finsupp.weight w d ≤ δ := by
  classical
  constructor
  · intro h d hd
    by_contra hlt
    have h0 := h (-(Finsupp.weight w d)) (by omega)
    rw [coeff_rees, neg_neg] at h0
    have := congrArg (MvPolynomial.coeff d) h0
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, coeff_zero] at this
    exact (mem_support_iff.mp hd) this
  · intro h k hk
    rw [coeff_rees]
    refine weightedHomogeneousComponent_eq_zero' _ _ fun d hd hdk => ?_
    have := h d hd
    omega

namespace InFilt

variable {w} {δ δ' : ℤ} {a b : MvPolynomial σ K}

theorem zero (δ : ℤ) : InFilt w δ (0 : MvPolynomial σ K) := by
  simp only [InFilt, map_zero]; exact LBdd.zero _

theorem mono (h : InFilt w δ a) (hle : δ ≤ δ') : InFilt w δ' a := LBdd.mono h (by omega)

theorem add (ha : InFilt w δ a) (hb : InFilt w δ b) : InFilt w δ (a + b) := by
  simp only [InFilt, map_add]; exact LBdd.add ha hb

theorem sub (ha : InFilt w δ a) (hb : InFilt w δ b) : InFilt w δ (a - b) := by
  simp only [InFilt, map_sub]; exact LBdd.sub ha hb

theorem mul (ha : InFilt w δ a) (hb : InFilt w δ' b) : InFilt w (δ + δ') (a * b) := by
  simp only [InFilt, map_mul, neg_add]; exact LBdd.mul ha hb

theorem pow (ha : InFilt w δ a) (n : ℕ) : InFilt w (n * δ) (a ^ n) := by
  simp only [InFilt, map_pow, ← mul_neg]; exact (LBdd.pow ha n).1

theorem sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ K)
    (h : ∀ i ∈ s, InFilt w δ (F i)) : InFilt w δ (∑ i ∈ s, F i) := by
  simp only [InFilt, map_sum]; exact LBdd.sum s _ h

theorem X (j : σ) : InFilt w (w j) (X j : MvPolynomial σ K) := by
  simp only [InFilt, rees_X]; exact LBdd.single _ _

theorem C (c : K) : InFilt w 0 (C c : MvPolynomial σ K) := by
  simp only [InFilt, rees_C, neg_zero]; exact LBdd.C _

end InFilt

section comp

variable {w} {δ δ' : ℤ} {a b : MvPolynomial σ K}

theorem comp_add (δ : ℤ) (a b : MvPolynomial σ K) : comp w δ (a + b) = comp w δ a + comp w δ b := by
  simp [comp]

theorem comp_sub (δ : ℤ) (a b : MvPolynomial σ K) : comp w δ (a - b) = comp w δ a - comp w δ b := by
  simp [comp]

theorem comp_mul (ha : InFilt w δ a) (hb : InFilt w δ' b) :
    comp w (δ + δ') (a * b) = comp w δ a * comp w δ' b := by
  simp only [comp, map_mul, neg_add]; exact LBdd.coeff_mul ha hb

theorem comp_pow (ha : InFilt w δ a) (n : ℕ) : comp w (n * δ) (a ^ n) = comp w δ a ^ n := by
  simp only [comp, map_pow, ← mul_neg]; exact (LBdd.pow ha n).2

theorem comp_of_lt (ha : InFilt w δ' a) (h : δ' < δ) : comp w δ a = 0 := ha _ (by omega)

theorem comp_X (j : σ) : comp w (w j) (X j : MvPolynomial σ K) = X j := by
  simp [comp, rees_X]

theorem comp_C (c : K) : comp w 0 (C c : MvPolynomial σ K) = C c := by
  rw [comp, rees_C, neg_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same]

theorem comp_sum {ι : Type*} (s : Finset ι) (δ : ℤ) (F : ι → MvPolynomial σ K) :
    comp w δ (∑ i ∈ s, F i) = ∑ i ∈ s, comp w δ (F i) := by
  simp [comp, HahnSeries.coeff_sum]

/-- A weighted homogeneous component is weighted homogeneous. -/
theorem rees_comp (δ : ℤ) (a : MvPolynomial σ K) :
    rees w (comp w δ a) = HahnSeries.single (-δ) (comp w δ a) := by
  classical
  refine HahnSeries.ext (funext fun k => ?_)
  rw [coeff_rees, HahnSeries.coeff_single, comp_eq, weightedHomogeneousComponent_of_mem
    (weightedHomogeneousComponent_mem w a δ)]
  by_cases h : k = -δ
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- A non-zero homogeneous component of degree `δ` does not lie in a lower filtration step. -/
theorem comp_eq_zero_of_inFilt (h : InFilt w δ' (comp w δ a)) (hlt : δ' < δ) :
    comp w δ a = 0 := by
  have := h (-δ) (by omega)
  rwa [rees_comp, HahnSeries.coeff_single_same] at this

/-- Division by a variable: if `X j * a` has degree at most `δ + w j`, then `a` has degree at
most `δ`, and the top components correspond. -/
theorem inFilt_of_X_mul [IsDomain K] {j : σ} (h : InFilt w (δ + w j) (X j * a)) :
    InFilt w δ a ∧ comp w (δ + w j) (X j * a) = X j * comp w δ a := by
  have hc : ∀ k, (rees w (X j * a)).coeff (k - w j) = X j * (rees w a).coeff k := by
    intro k
    rw [map_mul, rees_X]
    have := HahnSeries.coeff_single_mul_add (r := (X j : MvPolynomial σ K)) (x := rees w a)
      (a := k) (b := -w j)
    rwa [← sub_eq_add_neg] at this
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h (k - w j) (by omega)
    rw [hc] at this
    exact (mul_eq_zero.mp this).resolve_left (X_ne_zero j)
  · rw [comp, comp, ← hc]; congr 1; ring

end comp

/-! ### The top-coefficient homomorphism -/

section Filtered

variable {S : Type*} [CommRing S] [Algebra K S]

/-- The homomorphism which sends `X j` to the coefficient of `φ (X j)` in degree `-w j`. -/
noncomputable def topHom (φ : MvPolynomial σ K →ₐ[K] LaurentSeries S) : MvPolynomial σ K →ₐ[K] S :=
  aeval fun j => (φ (X j)).coeff (-w j)

variable {w}

theorem filtered_monomial (φ : MvPolynomial σ K →ₐ[K] LaurentSeries S)
    (hφ : ∀ j, LBdd (-w j) (φ (X j))) (e : σ →₀ ℕ) (c : K) :
    LBdd (-Finsupp.weight w e) (φ (monomial e c)) ∧
      (φ (monomial e c)).coeff (-Finsupp.weight w e) = topHom w φ (monomial e c) := by
  induction e using Finsupp.induction generalizing c with
  | zero =>
    rw [monomial_zero', ← algebraMap_eq, AlgHom.commutes, HahnSeries.algebraMap_apply, map_zero,
      neg_zero, AlgHom.commutes]
    exact ⟨LBdd.C _, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
  | single_add j n e _ _ ih =>
    rw [add_comm (Finsupp.single j n) e]
    have hw : -Finsupp.weight w (e + Finsupp.single j n) =
        -Finsupp.weight w e + n * (-w j) := by
      rw [map_add, Finsupp.weight_single, nsmul_eq_mul]; ring
    rw [hw, monomial_add_single, map_mul, map_pow]
    have hp := LBdd.pow (hφ j) n
    refine ⟨(ih c).1.mul hp.1, ?_⟩
    rw [LBdd.coeff_mul (ih c).1 hp.1, (ih c).2, hp.2]
    simp only [map_mul, map_pow, topHom, aeval_X]

/-- **The filtered lemma.** If `φ` does not lower the degree of any variable, then it does not
lower degrees, and its coefficient in the top degree is `topHom w φ` of the top component. -/
theorem filtered (φ : MvPolynomial σ K →ₐ[K] LaurentSeries S) (hφ : ∀ j, LBdd (-w j) (φ (X j)))
    {δ : ℤ} {a : MvPolynomial σ K} (ha : InFilt w δ a) :
    LBdd (-δ) (φ a) ∧ (φ a).coeff (-δ) = topHom w φ (comp w δ a) := by
  classical
  have hsupp := (inFilt_iff w).mp ha
  have key : φ a = ∑ d ∈ a.support, φ (monomial d (coeff d a)) := by
    conv_lhs => rw [a.as_sum]
    rw [map_sum]
  rw [key]
  refine ⟨LBdd.sum _ _ fun d hd => (filtered_monomial φ hφ d _).1.mono (by
    have := hsupp d hd; omega), ?_⟩
  rw [HahnSeries.coeff_sum, comp_eq, weightedHomogeneousComponent_apply, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  split_ifs with hdδ
  · rw [← hdδ]; exact (filtered_monomial φ hφ d _).2
  · exact (filtered_monomial φ hφ d _).1 _ (by have := hsupp d hd; omega)

theorem topHom_rees : topHom w (rees w) = AlgHom.id K (MvPolynomial σ K) := by
  ext j; simp [topHom, rees_X]

end Filtered

/-! ### Elements of non-positive degree -/

variable {w}

theorem inFilt_aeval {ι : Type*} {g : ι → MvPolynomial σ K} (hg : ∀ i, InFilt w 0 (g i))
    (h : MvPolynomial ι K) : InFilt w 0 (aeval g h) := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq]; exact InFilt.C a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; simpa using hp.mul (hg i)

/-- Every polynomial has some bounded degree. -/
theorem exists_inFilt (w : σ → ℤ) (f : MvPolynomial σ K) : ∃ β, InFilt w β f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, InFilt.C c⟩
  | add f g hf hg =>
    obtain ⟨β₁, h₁⟩ := hf
    obtain ⟨β₂, h₂⟩ := hg
    exact ⟨max β₁ β₂, (h₁.mono (le_max_left _ _)).add (h₂.mono (le_max_right _ _))⟩
  | mul_X f j hf =>
    obtain ⟨β, h⟩ := hf
    exact ⟨β + w j, h.mul (InFilt.X j)⟩

end EtaleFibrations
