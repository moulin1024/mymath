/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import EtaleFibrations.Substitution
import EtaleFibrations.Defs

/-!
# The family and its leading forms

We work in `B = R[x, y, z, u] = MvPolynomial (Fin 4) R`. For `P ∈ R[z]` of degree `m` and an
exponent `e` we define (paper, Section 1 and Lemma 3.1)

* `p = y u + P(z)`, `v = xᵉ z + y p`,
* `Q(a, b) = ∑ P_i a^(m-i) b^i` and the difference quotient `Δ(a, b₁, b₂)`, both used at `a = xᵉ`,
* `w = x^(em) u - p Δ(xᵉ, v, xᵉ z)`, so that `y w = x^(em) p - Q(xᵉ, v)`,
* `F = y + xⁿ (v L(w) + H(x, v, w))`;

and, for `c ∈ R`, the elements `p₀ = y u + c z^m`, `v₀ = xᵉ z + y p₀` and
`w₀ = x^(em) u - c p₀ ∑_{i<m} v₀^i (xᵉ z)^(m-1-i)`, with `y w₀ = x^(em) p₀ - c v₀^m`.
The argument order is `v P e`, `w P e`, `F P e n L H`, `v₀ c m e`, `G₀ c m e`, `w₀ c m e`.

Over a field, `lead_F` is Lemma 4.1 of the paper: for the weights
`ω = (-(2m-1), -em², e(m-1), em(2m-1))` and `n(2m-1) < em(m-1)`, the element `F` has degree at
most `δ_F = -n(2m-1) - em`, and its component of that degree is `xⁿ v₀ L(w₀)`, provided `H` lies in
the ideal `(xᵉ, x v, v²)` of `R[x, v, w]`. The inequality forces `e ≥ 1` and `m ≥ 2` (`of_ineq`).
-/

open MvPolynomial

attribute [-instance] HahnSeries.powerSeriesAlgebra

set_option synthInstance.maxHeartbeats 400000

namespace EtaleFibrations

/-! ### Leading parts -/

section LeadPart

variable {σ K : Type*} [CommRing K] {w : σ → ℤ}

/-- `a` has degree at most `δ`, and its component of degree `δ` is `b`. -/
def Lead (w : σ → ℤ) (δ : ℤ) (a b : MvPolynomial σ K) : Prop :=
  InFilt w δ a ∧ comp w δ a = b

namespace Lead

variable {δ δ' : ℤ} {a a' b b' : MvPolynomial σ K}

theorem congr_deg (h : Lead w δ a b) (e : δ = δ') : Lead w δ' a b := e ▸ h

theorem mul (h : Lead w δ a b) (h' : Lead w δ' a' b') : Lead w (δ + δ') (a * a') (b * b') :=
  ⟨h.1.mul h'.1, by rw [comp_mul h.1 h'.1, h.2, h'.2]⟩

theorem add (h : Lead w δ a b) (h' : Lead w δ a' b') : Lead w δ (a + a') (b + b') :=
  ⟨h.1.add h'.1, by rw [comp_add, h.2, h'.2]⟩

theorem sub (h : Lead w δ a b) (h' : Lead w δ a' b') : Lead w δ (a - a') (b - b') :=
  ⟨h.1.sub h'.1, by rw [comp_sub, h.2, h'.2]⟩

theorem pow (h : Lead w δ a b) (n : ℕ) : Lead w (n * δ) (a ^ n) (b ^ n) :=
  ⟨h.1.pow n, by rw [comp_pow h.1, h.2]⟩

theorem X (j : σ) : Lead w (w j) (X j : MvPolynomial σ K) (X j) := ⟨InFilt.X j, comp_X j⟩

theorem C (c : K) : Lead w 0 (C c : MvPolynomial σ K) (C c) := ⟨InFilt.C c, comp_C c⟩

theorem C_mul (c : K) (h : Lead w δ a b) : Lead w δ (MvPolynomial.C c * a) (MvPolynomial.C c * b) :=
  ((Lead.C c).mul h).congr_deg (zero_add δ)

theorem of_lt (h : InFilt w δ' a) (hlt : δ' < δ) : Lead w δ a 0 :=
  ⟨h.mono hlt.le, comp_of_lt h hlt⟩

theorem sum {ι : Type*} (s : Finset ι) {A B : ι → MvPolynomial σ K}
    (h : ∀ i ∈ s, Lead w δ (A i) (B i)) : Lead w δ (∑ i ∈ s, A i) (∑ i ∈ s, B i) :=
  ⟨InFilt.sum s A fun i hi => (h i hi).1, by
    rw [comp_sum]; exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩

theorem add_zero_right (h : Lead w δ a b) (h' : Lead w δ a' 0) : Lead w δ (a + a') b := by
  simpa using h.add h'

theorem zero_add_left (h : Lead w δ a 0) (h' : Lead w δ a' b') : Lead w δ (a + a') b' := by
  simpa using h.add h'

/-- A sum `∑_{i ≤ m} A i` whose top term has leading part `b` and whose other terms have smaller
degree has leading part `b`. -/
theorem sum_range_succ {m : ℕ} {A : ℕ → MvPolynomial σ K} (htop : Lead w δ (A m) b)
    (hlow : ∀ i < m, ∃ δ' < δ, InFilt w δ' (A i)) :
    Lead w δ (∑ i ∈ Finset.range (m + 1), A i) b := by
  rw [Finset.sum_range_succ]
  refine Lead.zero_add_left ?_ htop
  have := Lead.sum (B := fun _ => 0) (Finset.range m) fun i hi => by
    obtain ⟨δ', hδ', h⟩ := hlow i (Finset.mem_range.mp hi)
    exact of_lt h hδ'
  simpa using this

/-- Leading parts of degree `0` are compatible with polynomial expressions. -/
theorem aeval (h : Lead w 0 a b) (f : Polynomial K) :
    Lead w 0 (Polynomial.aeval a f) (Polynomial.aeval b f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa using hf.add hg
  | monomial n c =>
    simpa [Polynomial.aeval_monomial, ← map_pow, MvPolynomial.algebraMap_eq] using
      ((Lead.C c).mul (h.pow n)).congr_deg (by ring)

end Lead

end LeadPart

namespace Fam

/-! ### Definitions -/

section Defs

variable {R : Type*} [CommRing R]

/-- `p₀ = y u + c z^m`. -/
noncomputable def p₀ (c : R) (m : ℕ) : MvPolynomial (Fin 4) R := y * u + MvPolynomial.C c * z ^ m

/-- `v₀ = xᵉ z + y p₀`. -/
noncomputable def v₀ (c : R) (m e : ℕ) : MvPolynomial (Fin 4) R := x ^ e * z + y * p₀ c m

/-- `G₀ = ∑_{i < m} v₀^i (xᵉ z)^(m-1-i)`. -/
noncomputable def G₀ (c : R) (m e : ℕ) : MvPolynomial (Fin 4) R :=
  ∑ i ∈ Finset.range m, v₀ c m e ^ i * (x ^ e * z) ^ (m - 1 - i)

/-- `w₀ = x^(em) u - c p₀ G₀`. -/
noncomputable def w₀ (c : R) (m e : ℕ) : MvPolynomial (Fin 4) R :=
  x ^ (e * m) * u - MvPolynomial.C c * p₀ c m * G₀ c m e

end Defs

section Generic

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

/-- `Q(a, b) = ∑_{i ≤ m} P_i a^(m-i) b^i` in an `R`-algebra `S`. -/
noncomputable def Qg (P : Polynomial R) (a b : S) : S :=
  ∑ i ∈ Finset.range (P.natDegree + 1), algebraMap R S (P.coeff i) * a ^ (P.natDegree - i) * b ^ i

/-- The difference quotient `Δ(a, b₁, b₂)` of `Q` in an `R`-algebra `S`. -/
noncomputable def Δg (P : Polynomial R) (a b₁ b₂ : S) : S :=
  ∑ i ∈ Finset.range (P.natDegree + 1), algebraMap R S (P.coeff i) * a ^ (P.natDegree - i) *
    ∑ j ∈ Finset.range i, b₁ ^ j * b₂ ^ (i - 1 - j)

theorem Δg_mul (P : Polynomial R) (a b₁ b₂ : S) :
    (b₁ - b₂) * Δg P a b₁ b₂ = Qg P a b₁ - Qg P a b₂ := by
  rw [Δg, Qg, Qg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := geom_sum₂_mul b₁ b₂ i
  linear_combination (algebraMap R S (P.coeff i) * a ^ (P.natDegree - i)) * this

/-- `Q(a, a c) = a^m P(c)`. -/
theorem Qg_mul (P : Polynomial R) (a c : S) :
    Qg P a (a * c) = a ^ P.natDegree * Polynomial.aeval c P := by
  rw [Qg, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, mul_pow, mul_assoc, ← mul_assoc (a ^ (P.natDegree - i)), ← pow_add,
    Nat.sub_add_cancel hi']
  ring

theorem map_Qg {S' : Type*} [CommRing S'] [Algebra R S'] (f : S →ₐ[R] S') (P : Polynomial R)
    (a b : S) : f (Qg P a b) = Qg P (f a) (f b) := by
  simp [Qg, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem map_Δg {S' : Type*} [CommRing S'] [Algebra R S'] (f : S →ₐ[R] S') (P : Polynomial R)
    (a b₁ b₂ : S) : f (Δg P a b₁ b₂) = Δg P (f a) (f b₁) (f b₂) := by
  simp [Δg, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem Q_eq_Qg (P : Polynomial R) (a b : MvPolynomial (Fin 4) R) : Q P a b = Qg P a b := by
  simp [Q, Qg, MvPolynomial.algebraMap_eq]

theorem Δ_eq_Δg (P : Polynomial R) (a b₁ b₂ : MvPolynomial (Fin 4) R) :
    Δ P a b₁ b₂ = Δg P a b₁ b₂ := by
  simp [Δ, Δg, MvPolynomial.algebraMap_eq]

end Generic

section Identities

variable {R : Type*} [CommRing R]

/-! ### Identities -/

theorem Pz_eq_sum (P : Polynomial R) :
    Pz P = ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff i) * z ^ i := by
  rw [Pz, Polynomial.aeval_eq_sum_range]
  simp only [MvPolynomial.smul_eq_C_mul]

/-- Lemma 3.1 of the paper: `y w = x^(em) p - Q(xᵉ, v)`. -/
theorem y_mul_w (P : Polynomial R) (e : ℕ) :
    y * w P e = x ^ (e * P.natDegree) * p P - Q P (x ^ e) (v P e) := by
  have h := Δg_mul P (x ^ e) (v P e) (x ^ e * z)
  rw [Qg_mul, ← Q_eq_Qg, ← Δ_eq_Δg, show v P e - x ^ e * z = y * p P by rw [v]; ring] at h
  rw [w, pow_mul, p, Pz] at *
  linear_combination (-1 : MvPolynomial (Fin 4) R) * h

/-- `y w₀ = x^(em) p₀ - c v₀^m`. -/
theorem y_mul_w₀ (c : R) (m e : ℕ) :
    y * w₀ c m e = x ^ (e * m) * p₀ c m - MvPolynomial.C c * v₀ c m e ^ m := by
  have h := geom_sum₂_mul (v₀ c m e) (x ^ e * z) m
  have hv : v₀ c m e - x ^ e * z = y * p₀ c m := by rw [v₀]; ring
  rw [hv] at h
  rw [w₀, G₀, pow_mul]
  rw [p₀] at *
  linear_combination (-(MvPolynomial.C c : MvPolynomial (Fin 4) R)) * h

end Identities

/-! ### The weights and Lemma 4.1 -/

/-- The inequality `n(2m-1) < em(m-1)` forces `e ≥ 1` and `m ≥ 2`, and it holds over `ℤ`. -/
theorem of_ineq {m e n : ℕ} (hmn : n * (2 * m - 1) < e * m * (m - 1)) :
    1 ≤ e ∧ 2 ≤ m ∧ (n : ℤ) * (2 * m - 1) < e * m * (m - 1) := by
  have hm2 : 2 ≤ m := by
    by_contra h
    interval_cases m <;> simp at hmn
  have he : 1 ≤ e := by
    by_contra h
    obtain rfl : e = 0 := by omega
    simp at hmn
  refine ⟨he, hm2, ?_⟩
  zify [show 1 ≤ 2 * m by omega, show 1 ≤ m by omega] at hmn
  exact hmn

section Weights

variable {K : Type*} [Field K]

/-- The weights `ω = (-(2m-1), -em², e(m-1), em(2m-1))`. -/
def ω (m e : ℕ) : Fin 4 → ℤ :=
  ![-(2 * m - 1), -(e * m * m), e * (m - 1), e * m * (2 * m - 1)]

variable {m e : ℕ}

theorem lead_x : Lead (ω m e) (-(2 * m - 1)) (x : MvPolynomial (Fin 4) K) x :=
  Lead.X (w := ω m e) 0
theorem lead_y : Lead (ω m e) (-(e * m * m)) (y : MvPolynomial (Fin 4) K) y :=
  Lead.X (w := ω m e) 1
theorem lead_z : Lead (ω m e) (e * (m - 1)) (z : MvPolynomial (Fin 4) K) z :=
  Lead.X (w := ω m e) 2
theorem lead_u : Lead (ω m e) (e * m * (2 * m - 1)) (u : MvPolynomial (Fin 4) K) u :=
  Lead.X (w := ω m e) 3

theorem lead_xe : Lead (ω m e) (-(e * (2 * m - 1))) (x ^ e : MvPolynomial (Fin 4) K) (x ^ e) :=
  ((lead_x (m := m) (e := e)).pow e).congr_deg (by ring)

theorem lead_p₀ (c : K) :
    Lead (ω m e) (e * m * (m - 1)) (p₀ c m : MvPolynomial (Fin 4) K) (p₀ c m) := by
  refine (((lead_y (m := m) (e := e)).mul lead_u).congr_deg (by ring)).add
    ((((lead_z (m := m) (e := e)).pow m).C_mul c).congr_deg (by ring))

theorem lead_v₀ (c : K) :
    Lead (ω m e) (-(e * m)) (v₀ c m e : MvPolynomial (Fin 4) K) (v₀ c m e) := by
  refine (((lead_xe (m := m) (e := e)).mul lead_z).congr_deg (by ring)).add
    (((lead_y (m := m) (e := e)).mul (lead_p₀ c)).congr_deg (by ring))

theorem lead_y_mul_w₀ (c : K) :
    Lead (ω m e) (-(e * m * m)) (y * w₀ c m e : MvPolynomial (Fin 4) K) (y * w₀ c m e) := by
  rw [y_mul_w₀, pow_mul]
  exact ((((lead_xe (m := m) (e := e)).pow m).mul (lead_p₀ c)).congr_deg (by ring)).sub
    ((((lead_v₀ (m := m) (e := e) c).pow m).C_mul c).congr_deg (by ring))

/-- Division by `y` of a leading part. -/
theorem lead_of_y_mul {δ : ℤ} {a b : MvPolynomial (Fin 4) K}
    (h : Lead (ω m e) (δ + -(e * m * m)) (y * a) (y * b)) : Lead (ω m e) δ a b := by
  have h' := inFilt_of_X_mul (w := ω m e) (j := 1) (a := a) (δ := δ) (by simpa [ω] using h.1)
  refine ⟨h'.1, ?_⟩
  have h2 : comp (ω m e) (δ + ω m e 1) (X 1 * a) = X 1 * b := by simpa [ω] using h.2
  rw [h'.2] at h2
  exact mul_left_cancel₀ (X_ne_zero 1) h2

theorem lead_w₀ (c : K) : Lead (ω m e) 0 (w₀ c m e : MvPolynomial (Fin 4) K) (w₀ c m e) :=
  lead_of_y_mul ((lead_y_mul_w₀ c).congr_deg (by ring))

variable {P : Polynomial K}

/-- The terms of `P(z)` below the top one have smaller degree. -/
theorem lead_Pz (hm : P.natDegree = m) (he : 1 ≤ e) (hm2 : 2 ≤ m) :
    Lead (ω m e) (e * m * (m - 1)) (Pz P) (MvPolynomial.C P.leadingCoeff * z ^ m) := by
  rw [Pz_eq_sum, hm]
  refine Lead.sum_range_succ ?_ fun i hi => ⟨_, ?_, (((lead_z (m := m) (e := e)).pow i).C_mul _).1⟩
  · rw [Polynomial.leadingCoeff, hm]
    exact (((lead_z (m := m) (e := e)).pow m).C_mul _).congr_deg (by ring)
  · have : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hm2' : (2 : ℤ) ≤ m := by exact_mod_cast hm2
    have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
    nlinarith [mul_pos (mul_pos (show (0 : ℤ) < m - i by linarith)
      (show (0 : ℤ) < m - 1 by linarith)) (show (0 : ℤ) < e by linarith)]

theorem lead_p (hm : P.natDegree = m) (he : 1 ≤ e) (hm2 : 2 ≤ m) :
    Lead (ω m e) (e * m * (m - 1)) (p P) (p₀ P.leadingCoeff m) := by
  rw [p, p₀]
  exact (((lead_y (m := m) (e := e)).mul lead_u).congr_deg (by ring)).add (lead_Pz hm he hm2)

theorem lead_v (hm : P.natDegree = m) (he : 1 ≤ e) (hm2 : 2 ≤ m) :
    Lead (ω m e) (-(e * m)) (v P e) (v₀ P.leadingCoeff m e) := by
  rw [v, v₀]
  exact (((lead_xe (m := m) (e := e)).mul lead_z).congr_deg (by ring)).add
    (((lead_y (m := m) (e := e)).mul (lead_p hm he hm2)).congr_deg (by ring))

theorem lead_Q (hm : P.natDegree = m) (he : 1 ≤ e) (hm2 : 2 ≤ m) :
    Lead (ω m e) (-(e * m * m)) (Q P (x ^ e) (v P e))
      (MvPolynomial.C P.leadingCoeff * v₀ P.leadingCoeff m e ^ m) := by
  rw [Q, hm]
  refine Lead.sum_range_succ ?_ fun i hi =>
    ⟨_, ?_, ((((lead_xe (m := m) (e := e)).pow (m - i)).C_mul (P.coeff i)).mul
      ((lead_v hm he hm2).pow i)).1⟩
  · rw [Nat.sub_self, pow_zero, mul_one, show P.coeff m = P.leadingCoeff by
      rw [Polynomial.leadingCoeff, hm]]
    exact (((lead_v hm he hm2).pow m).C_mul _).congr_deg (by ring)
  · have : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hm2' : (2 : ℤ) ≤ m := by exact_mod_cast hm2
    have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
    push_cast [Nat.cast_sub hi.le]
    nlinarith [mul_pos (mul_pos (show (0 : ℤ) < m - i by linarith)
      (show (0 : ℤ) < m - 1 by linarith)) (show (0 : ℤ) < e by linarith)]

theorem lead_w (hm : P.natDegree = m) (he : 1 ≤ e) (hm2 : 2 ≤ m) :
    Lead (ω m e) 0 (w P e) (w₀ P.leadingCoeff m e) := by
  refine lead_of_y_mul ?_
  rw [y_mul_w, y_mul_w₀, hm, pow_mul]
  exact ((((lead_xe (m := m) (e := e)).pow m).mul (lead_p hm he hm2)).congr_deg (by ring)).sub
    ((lead_Q hm he hm2).congr_deg (by ring))

/-- Elements of the ideal `(xᵉ, x v, v²)` of `R[x, v, w]` have degree less than `-em`. -/
theorem lead_H (hm : P.natDegree = m) (he : 1 ≤ e) (hm2 : 2 ≤ m) {e₁ : ℕ}
    (he₁ : e * m < e₁ * (2 * m - 1)) {H : MvPolynomial (Fin 3) K}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ e₁, X 0 * X 1, X 1 ^ 2}) :
    Lead (ω m e) (-(e * m)) (aeval ![x, v P e, w P e] H) 0 := by
  have hm2' : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
  have he₁' : (e : ℤ) * m < e₁ * (2 * m - 1) := by
    have : ((2 * m - 1 : ℕ) : ℤ) = 2 * m - 1 := by omega
    rw [← this]; exact_mod_cast he₁
  have hx0 : InFilt (ω m e) 0 (x : MvPolynomial (Fin 4) K) :=
    (lead_x (m := m) (e := e)).1.mono (by linarith)
  have hv0 : InFilt (ω m e) 0 (v P e) := (lead_v hm he hm2).1.mono (by nlinarith)
  have hw0 : InFilt (ω m e) 0 (w P e) := (lead_w hm he hm2).1
  have hg : ∀ i, InFilt (ω m e) 0 (![x, v P e, w P e] i) := by
    intro i
    fin_cases i
    exacts [hx0, hv0, hw0]
  have key : InFilt (ω m e) (-(e * m) - 1) (aeval ![x, v P e, w P e] H) := by
    induction hH using Submodule.span_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · rw [map_pow, aeval_X]
        exact ((lead_x (m := m) (e := e)).pow e₁).1.mono (by nlinarith)
      · rw [map_mul, aeval_X, aeval_X]
        exact ((lead_x (m := m) (e := e)).1.mul (lead_v hm he hm2).1).mono (by linarith)
      · rw [map_pow, aeval_X]
        exact ((lead_v hm he hm2).pow 2).1.mono (by push_cast; nlinarith)
    | zero => rw [map_zero]; exact InFilt.zero _
    | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul]
      simpa using (inFilt_aeval hg a).mul hb
  exact Lead.of_lt key (by linarith)

/-- **Lemma 4.1**, for `H` in the larger ideal `(x^e₁, x v, v²)` with `e m < e₁ (2m - 1)`. -/
theorem lead_F' (hm : P.natDegree = m) {n : ℕ} (hmn : n * (2 * m - 1) < e * m * (m - 1))
    (L : Polynomial K) {e₁ : ℕ} (he₁ : e * m < e₁ * (2 * m - 1)) {H : MvPolynomial (Fin 3) K}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ e₁, X 0 * X 1, X 1 ^ 2}) :
    Lead (ω m e) (-(n * (2 * m - 1) + e * m)) (F P e n L H)
      (x ^ n * (v₀ P.leadingCoeff m e * Polynomial.aeval (w₀ P.leadingCoeff m e) L)) := by
  obtain ⟨he, hm2, hmn'⟩ := of_ineq hmn
  have hvL : Lead (ω m e) (-(e * m)) (v P e * Polynomial.aeval (w P e) L)
      (v₀ P.leadingCoeff m e * Polynomial.aeval (w₀ P.leadingCoeff m e) L) :=
    ((lead_v hm he hm2).mul ((lead_w hm he hm2).aeval L)).congr_deg (by ring)
  have hrest := (((lead_x (m := m) (e := e)).pow n).mul
    (hvL.add_zero_right (lead_H hm he hm2 he₁ hH))).congr_deg
    (show (n : ℤ) * -(2 * m - 1) + -(e * m) = -(n * (2 * m - 1) + e * m) by ring)
  refine Lead.zero_add_left (Lead.of_lt (lead_y (m := m) (e := e)).1 ?_) hrest
  nlinarith

/-- **Lemma 4.1.** The leading part of `F`. -/
theorem lead_F (hm : P.natDegree = m) {n : ℕ} (hmn : n * (2 * m - 1) < e * m * (m - 1))
    (L : Polynomial K) {H : MvPolynomial (Fin 3) K}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ e, X 0 * X 1, X 1 ^ 2}) :
    Lead (ω m e) (-(n * (2 * m - 1) + e * m)) (F P e n L H)
      (x ^ n * (v₀ P.leadingCoeff m e * Polynomial.aeval (w₀ P.leadingCoeff m e) L)) := by
  obtain ⟨he, hm2, -⟩ := of_ineq hmn
  exact lead_F' hm hmn L (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hH

theorem v₀_ne_zero (c : K) (m e : ℕ) : v₀ c m e ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) h
  simp [v₀, p₀] at this

theorem aeval_w₀_ne_zero (c : K) (hm : 1 ≤ m) {L : Polynomial K} (hL : L ≠ 0) :
    Polynomial.aeval (w₀ c m e) L ≠ 0 := by
  let ψ : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K := aeval ![1, 0, 0, Polynomial.X]
  have hp : ψ (p₀ c m) = 0 := by
    simp [ψ, p₀, zero_pow (by omega : m ≠ 0)]
  have hw : ψ (w₀ c m e) = Polynomial.X := by
    rw [w₀, map_sub, map_mul, map_mul, map_mul, hp]
    simp [ψ]
  intro h
  have := congrArg ψ h
  rw [← Polynomial.aeval_algHom_apply, hw, Polynomial.aeval_X_left, AlgHom.id_apply,
    map_zero] at this
  exact hL this

end Weights

/-! ### Base change -/

section Map

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (hf : Function.Injective f)
include hf

omit hf in
theorem map_aeval_poly (a : MvPolynomial (Fin 4) R) (P : Polynomial R) :
    MvPolynomial.map f (Polynomial.aeval a P) =
      Polynomial.aeval (MvPolynomial.map f a) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map,
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_comp_C]

omit hf in
theorem map_v (P : Polynomial R) (e : ℕ) : MvPolynomial.map f (v P e) = v (P.map f) e := by
  simp [v, p, Pz, map_aeval_poly]

theorem map_w (P : Polynomial R) (e : ℕ) : MvPolynomial.map f (w P e) = w (P.map f) e := by
  simp [w, Δ, p, Pz, map_aeval_poly, map_v f, Polynomial.natDegree_map_eq_of_injective hf,
    map_sum, Polynomial.coeff_map]

theorem map_F (P : Polynomial R) (e n : ℕ) (L : Polynomial R) (H : MvPolynomial (Fin 3) R) :
    MvPolynomial.map f (F P e n L H) = F (P.map f) e n (L.map f) (MvPolynomial.map f H) := by
  simp only [F, map_add, map_mul, map_pow, map_aeval_poly, map_v f, map_w f hf, MvPolynomial.map_X,
    aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_comp_C]
  congr 4
  funext i; fin_cases i <;> simp [map_v f, map_w f hf]

omit hf in
/-- The ideal `(xᵉ, x v, v²)` is preserved by base change. -/
theorem map_mem_span {H : MvPolynomial (Fin 3) R} {e : ℕ}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) R) ^ e, X 0 * X 1, X 1 ^ 2}) :
    MvPolynomial.map f H ∈
      Ideal.span {(X 0 : MvPolynomial (Fin 3) R') ^ e, X 0 * X 1, X 1 ^ 2} := by
  have := Ideal.mem_map_of_mem (MvPolynomial.map f) hH
  rw [Ideal.map_span] at this
  convert this using 2
  simp [Set.image_insert_eq, Set.image_singleton]

end Map

end Fam

end EtaleFibrations
