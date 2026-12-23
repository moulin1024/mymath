/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Mathlib

/-!
# Basic definitions for the paper

`k` is a field and `B = k[x, y, z, u] = MvPolynomial (Fin 4) k` with `x = X 0`, `y = X 1`,
`z = X 2`, `u = X 3`.

* `IsVar f`: `f` is a variable (coordinate) of `MvPolynomial σ R` over `R`.
* `IsStableXVar f`: `f` is a `1`-stable `x`-variable of `B`.
* `IsStronglyResidualXVar f`: `f` is a strongly residual `x`-variable of `B`.
* `Fib k g`: `B` viewed as an algebra over `k[t₁, …, t_d]` through `tᵢ ↦ gᵢ`.
* `IsAffineFibration A B m`: `B` is an `𝔸ᵐ`-fibration over `A`.
* `TrivialOver A B E m`: `E ⊗_A B ≅ E^[m]` as `E`-algebras.
* `Fam.x`, …, `Fam.F`: the coordinates and the elements `p`, `v`, `w`, `F` of the family
  (see `EtaleFibrations.Family`); `FibB k F`: `B` over `k[s, t]` through `s ↦ x`, `t ↦ F`.
* `venereauPoly k e m`, `quartic k`: Vénéreau's polynomials `y + x(xᵉz + y(yu + z^m))` and the
  quartic `y + x³z + xy²u + xyz²`.
* `isMaximal_span_range_X`, `isPrime_span_X_zero`: the ideals `(t₁, …, t_d)` and `(t)` are maximal,
  respectively prime, so that the statements can localize at them.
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

end EtaleFibrations
