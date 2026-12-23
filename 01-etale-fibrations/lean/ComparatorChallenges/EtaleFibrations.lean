/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib

/-!
# Statement of the main results (Comparator challenge)

This file states Theorem 1.1, Corollary 1.2 and the quartic case of *Étale Nontrivial
𝔸²-Fibrations over the Affine Plane* with `sorry`, using only Mathlib and the definitions below,
which are a verbatim copy of the body of `EtaleFibrations.Defs`. Comparator
(`ComparatorChallenges/EtaleFibrations.json`) checks that `EtaleFibrations.Main` proves exactly these
statements, that every definition they use is identical in both files, and that the proofs use only
the axioms `propext`, `Quot.sound` and `Classical.choice`.

To read the statements: `k` is a field, `B = k[x, y, z, u] = MvPolynomial (Fin 4) k` with
`x = X 0`, `y = X 1`, `z = X 2`, `u = X 3`, `P ∈ k[z]` has degree `m`, and
`Fam.F P e n L H = y + xⁿ (v L(w) + H(x, v, w))` with `v = xᵉ z + y p`, `p = y u + P(z)` and
`w = x^(em) u - p Δ(xᵉ, v, xᵉ z)` (equivalently `y w = x^(em) p - Q(x, v)`). `A₂ = k[s, t]` acts on
`B` by `s ↦ x`, `t ↦ F` (`FibB k F`), `A₁ = k[t]` acts by `t ↦ F` (`Fib k ![F]`), and `𝔪 = (s, t)`.
-/

open MvPolynomial TensorProduct

namespace EtaleFibrations

/-- `f` is a variable of `MvPolynomial σ R` over `R`: some `R`-algebra automorphism maps some
`X i` to `f`. -/
def IsVar {R σ : Type*} [CommRing R] (f : MvPolynomial σ R) : Prop :=
  ∃ (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (i : σ), φ (X i) = f

/-- `f` is a `1`-stable `x`-variable of `B`: some `k`-automorphism of `B[T] = k[X₀, …, X₄]` fixes
`x = X₀` and maps `y = X₁` to `f`. -/
def IsStableXVar {k : Type*} [Field k] (f : MvPolynomial (Fin 4) k) : Prop :=
  ∃ φ : MvPolynomial (Fin 5) k ≃ₐ[k] MvPolynomial (Fin 5) k,
    φ (X 0) = X 0 ∧ φ (X 1) = rename Fin.castSucc f

/-- `B = k[x, y, z, u]` viewed as an algebra over `k[t₀, …, t_{d-1}]` through `tᵢ ↦ g i`. Used
with `g = ![x]` (over `k[x]`), `g = ![x, F]` (over `A = k[s, t]`) and `g = ![F]` (over `k[t]`). -/
def Fib (k : Type*) [Field k] {d : ℕ} (_g : Fin d → MvPolynomial (Fin 4) k) : Type _ :=
  MvPolynomial (Fin 4) k

namespace Fib

variable {k : Type*} [Field k] {d : ℕ} (g : Fin d → MvPolynomial (Fin 4) k)

noncomputable instance : CommRing (Fib k g) := inferInstanceAs (CommRing (MvPolynomial (Fin 4) k))

noncomputable instance : Algebra k (Fib k g) := inferInstanceAs (Algebra k (MvPolynomial (Fin 4) k))

noncomputable instance : Algebra (MvPolynomial (Fin d) k) (Fib k g) :=
  (aeval g : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin 4) k).toRingHom.toAlgebra

/-- The identity of `k[x, y, z, u]`, as a `k`-algebra isomorphism onto `Fib k g`. -/
def ofPoly : MvPolynomial (Fin 4) k ≃ₐ[k] Fib k g := AlgEquiv.refl

@[simp]
theorem ofPoly_apply (b : MvPolynomial (Fin 4) k) : ofPoly g b = b := rfl

theorem algebraMap_eq (a : MvPolynomial (Fin d) k) :
    algebraMap (MvPolynomial (Fin d) k) (Fib k g) a = ofPoly g (aeval g a) :=
  rfl

@[simp]
theorem algebraMap_X (i : Fin d) :
    algebraMap (MvPolynomial (Fin d) k) (Fib k g) (X i) = ofPoly g (g i) := by
  rw [algebraMap_eq, aeval_X]

instance : IsScalarTower k (MvPolynomial (Fin d) k) (Fib k g) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_eq, MvPolynomial.algebraMap_eq, aeval_C]
    rfl

end Fib

/-- `k[x]_x`, the localization of `k[x] = MvPolynomial (Fin 1) k` at `x`. -/
abbrev Lx (k : Type*) [Field k] : Type _ := Localization.Away (X 0 : MvPolynomial (Fin 1) k)

/-- `f` is a strongly residual `x`-variable of `B = k[x, y, z, u]`: its image under `x ↦ 0` is a
variable of `k[y, z, u]`, and `1 ⊗ f` is a variable of `k[x]_x ⊗_{k[x]} B` over `k[x]_x`. -/
def IsStronglyResidualXVar {k : Type*} [Field k] (f : MvPolynomial (Fin 4) k) : Prop :=
  IsVar (aeval ![0, X 0, X 1, X 2] f : MvPolynomial (Fin 3) k) ∧
    ∃ φ : MvPolynomial (Fin 3) (Lx k) ≃ₐ[Lx k] Lx k ⊗[MvPolynomial (Fin 1) k] Fib k ![X 0],
      φ (X 0) = 1 ⊗ₜ Fib.ofPoly ![X 0] f

/-- `B` is an `𝔸ᵐ`-fibration over `A`: `B` is of finite type and flat over `A`, and every fiber
`κ(𝔭) ⊗_A B` is a polynomial ring in `m` variables over `κ(𝔭)`. -/
structure IsAffineFibration (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    Prop where
  finiteType : Algebra.FiniteType A B
  flat : Module.Flat A B
  fiber : ∀ (p : Ideal A) [p.IsPrime],
    Nonempty (p.ResidueField ⊗[A] B ≃ₐ[p.ResidueField] MvPolynomial (Fin m) p.ResidueField)

/-- `B` is trivial over the `A`-algebra `E`: `E ⊗_A B ≅ E^[m]` as `E`-algebras. -/
def TrivialOver (A B E : Type*) [CommRing A] [CommRing B] [Algebra A B] [CommRing E] [Algebra A E]
    (m : ℕ) : Prop :=
  Nonempty (E ⊗[A] B ≃ₐ[E] MvPolynomial (Fin m) E)

section Ideals

variable {k : Type*} [Field k]

/-- The ideal of the variables is the kernel of the constant coefficient. -/
theorem span_range_X_eq_ker {σ : Type*} :
    Ideal.span (Set.range (X : σ → MvPolynomial σ k)) =
      RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) := by
  classical
  refine le_antisymm (Ideal.span_le.mpr ?_) fun a ha => ?_
  · rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro μ hμ
    by_contra! h0
    obtain rfl : μ = 0 := Finsupp.ext fun i => h0 i (Set.mem_univ _)
    exact (mem_support_iff.mp hμ) (by rwa [← constantCoeff_eq, ← RingHom.mem_ker])

/-- The ideal of the variables is maximal. -/
instance isMaximal_span_range_X {σ : Type*} :
    (Ideal.span (Set.range (X : σ → MvPolynomial σ k))).IsMaximal := by
  rw [span_range_X_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, constantCoeff_C _ _⟩

/-- In `k[t]`, the ideal `(t)` is the ideal of the variables. -/
theorem span_X_zero_eq_span_range :
    Ideal.span {(X 0 : MvPolynomial (Fin 1) k)} =
      Ideal.span (Set.range (X : Fin 1 → MvPolynomial (Fin 1) k)) := by
  rw [Set.range_unique]
  rfl

/-- The ideal `(t)` of `k[t]` is prime. -/
instance isPrime_span_X_zero : (Ideal.span {(X 0 : MvPolynomial (Fin 1) k)}).IsPrime := by
  rw [span_X_zero_eq_span_range]
  infer_instance

end Ideals

/-! ### The family

The elements of `B = R[x, y, z, u]` that define the family; the paper's notation is explained in
`EtaleFibrations.Family`. -/

namespace Fam

attribute [-instance] HahnSeries.powerSeriesAlgebra

section Defs

variable {R : Type*} [CommRing R]

/-- The coordinates of `B = R[x, y, z, u]`. -/
noncomputable abbrev x : MvPolynomial (Fin 4) R := X 0
noncomputable abbrev y : MvPolynomial (Fin 4) R := X 1
noncomputable abbrev z : MvPolynomial (Fin 4) R := X 2
noncomputable abbrev u : MvPolynomial (Fin 4) R := X 3

/-- `P(z)`. -/
noncomputable def Pz (P : Polynomial R) : MvPolynomial (Fin 4) R := Polynomial.aeval z P

/-- `p = y u + P(z)`. -/
noncomputable def p (P : Polynomial R) : MvPolynomial (Fin 4) R := y * u + Pz P

/-- `v = xᵉ z + y p`. -/
noncomputable def v (P : Polynomial R) (e : ℕ) : MvPolynomial (Fin 4) R := x ^ e * z + y * p P

/-- `Q(a, b) = ∑_{i ≤ m} P_i a^(m-i) b^i`, where `m` is the degree of `P`. -/
noncomputable def Q (P : Polynomial R) (a b : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff i) * a ^ (P.natDegree - i) * b ^ i

/-- The difference quotient `Δ(a, b₁, b₂)` of `Q`. -/
noncomputable def Δ (P : Polynomial R) (a b₁ b₂ : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff i) * a ^ (P.natDegree - i) *
    ∑ j ∈ Finset.range i, b₁ ^ j * b₂ ^ (i - 1 - j)

/-- `w = x^(em) u - p Δ(xᵉ, v, xᵉ z)`. -/
noncomputable def w (P : Polynomial R) (e : ℕ) : MvPolynomial (Fin 4) R :=
  x ^ (e * P.natDegree) * u - p P * Δ P (x ^ e) (v P e) (x ^ e * z)

/-- `F = y + xⁿ (v L(w) + H(x, v, w))`. -/
noncomputable def F (P : Polynomial R) (e n : ℕ) (L : Polynomial R) (H : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 4) R :=
  y + x ^ n * (v P e * Polynomial.aeval (w P e) L + aeval ![x, v P e, w P e] H)

end Defs

end Fam

/-! ### Base change to `k[s, t]` -/

/-- `B = k[x, y, z, u]`, viewed as an algebra over `A = k[s, t]` through `s ↦ x`, `t ↦ F`. It is
reducible, so that `FibB k F` and `Fib k ![X 0, F]` denote the same algebra. -/
abbrev FibB (k : Type*) [Field k] (F : MvPolynomial (Fin 4) k) : Type _ := Fib k ![X 0, F]


/-! ### Vénéreau's polynomials -/

section Venereau

variable {k : Type*} [Field k]

variable (k) in
/-- Vénéreau's polynomial `g = y + x (xᵉ z + y (y u + z^m))` in `B = k[x, y, z, u]`. -/
noncomputable def venereauPoly (e m : ℕ) : MvPolynomial (Fin 4) k :=
  X 1 + X 0 * (X 0 ^ e * X 2 + X 1 * (X 1 * X 3 + X 2 ^ m))

variable (k) in
/-- The quartic `f_{z²,1,2} = y + x³ z + x y² u + x y z²`. -/
noncomputable def quartic : MvPolynomial (Fin 4) k :=
  X 1 + X 0 ^ 3 * X 2 + X 0 * X 1 ^ 2 * X 3 + X 0 * X 1 * X 2 ^ 2

end Venereau

/-! ### The main results (copied from `EtaleFibrations.Main`) -/

universe u

variable {k : Type*} [Field k]

local notation "A₂" => MvPolynomial (Fin 2) k
local notation "𝔪" => Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))
local notation "A₁" => MvPolynomial (Fin 1) k

/-- **Theorem 1.1(i).** `F` is a strongly residual and a `1`-stable `x`-variable of `B`, and it is
not a variable of `B`. -/
theorem theorem_1_1_i (P : Polynomial k) {m n e : ℕ} (hm : P.natDegree = m) (hn : 1 ≤ n)
    (hmn : n * (2 * m - 1) < e * m * (m - 1)) {L : Polynomial k} (hL : L ≠ 0)
    {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) ^ e, X 0 * X 1, X 1 ^ 2}) :
    IsStronglyResidualXVar (Fam.F P e n L H) ∧ IsStableXVar (Fam.F P e n L H) ∧
      ¬ IsVar (Fam.F P e n L H) := by
  sorry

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
  sorry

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
        MvPolynomial (Fin 3) k)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end EtaleFibrations
