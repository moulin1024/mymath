# Lean formalization

This directory contains a Lean 4 formalization of every numbered result of
[*Étale Nontrivial 𝔸²-Fibrations over the Affine Plane*](../paper/paper.pdf), over every field and
with exactly the hypotheses of the paper. All declarations lie in the namespace `EtaleFibrations`.
The main results depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and no
file of the library contains `sorry`, `admit`, `axiom` or `native_decide`.

Lean `v4.28.0`, Mathlib `v4.28.0`; no other dependency.

## Building

```sh
lake exe cache get   # download Mathlib's compiled files
lake build           # the library and the Comparator challenge
lake env lean Audit.lean
```

`lake build` compiles the library `EtaleFibrations` (about 6,200 lines) in a few minutes on a
laptop once the Mathlib cache is in place. The challenge module prints a `sorry` warning for each
theorem it states; this is intended. `Audit.lean` specializes the main results to the cubic
`y + x(xz + y(yu + z³))` and the quartic `y + x³z + xy²u + xyz²`, and prints the axioms of every
result in the table below.

## Checking the statements

[`ComparatorChallenges/EtaleFibrations.lean`](ComparatorChallenges/EtaleFibrations.lean) states
Theorem 1.1, Corollary 1.2 and the case of the quartic with `sorry`, importing only Mathlib. The
definitions these statements use (variables, stable and strongly residual variables, affine
fibrations, trivializations, the family `F`) are a verbatim copy of the body of
[`EtaleFibrations/Defs.lean`](EtaleFibrations/Defs.lean), so the file can be read on its own, and
Comparator confirms that the library uses exactly these definitions. [Comparator](https://github.com/leanprover/comparator) checks that the library proves
exactly these statements using only the permitted axioms. It runs on Linux:

```sh
lake env comparator ComparatorChallenges/EtaleFibrations.json
```

On other systems, [`scripts/CheckChallenge.lean`](scripts/CheckChallenge.lean) performs the same
comparison without Comparator's sandbox. It imports the challenge and the library into two
separate environments, checks that the six theorems have identical statements, that every constant
these statements use (recursively) is identical on both sides, and that the proofs use only the
permitted axioms:

```sh
lake env lean --run scripts/CheckChallenge.lean ComparatorChallenges/EtaleFibrations.json
```

## Main results

| Paper | Lean (`EtaleFibrations.…`) |
|---|---|
| Theorem 1.1(i): `F` is a strongly residual and a 1-stable `x`-variable, not a variable | `theorem_1_1_i` |
| Theorem 1.1(ii): the `𝔸²`-fibration `(x, F)`, trivial off the origin, not trivial étale-locally or over the local ring at the origin | `theorem_1_1_ii` |
| Theorem 1.1(iii): no automorphism maps `F = γ` onto `x = 0`; the fibers `B/(F − γ)` | `theorem_1_1_iii` |
| Theorem 1.1(iv): `B` over `k[F]`; the `𝔸³`-fibration `f : 𝔸⁴ → 𝔸¹` | `theorem_1_1_iv` |
| Corollary 1.2: Vénéreau's polynomials `y + x(xᵉz + y(yu + z^m))`, `(e, m) ≠ (1, 2)` | `corollary_1_1` |
| The quartic `y + x³z + xy²u + xyz²` | `quartic_1_1` |

Table 1 in Section 7 of the paper lists the declarations for every numbered result.

## Files

| File | Lines | Content |
|---|---|---|
| `Defs` | 219 | every definition the main statements use: variables, stable and strongly residual variables, `𝔸ᵐ`-fibrations, trivializations, the family `F`, Vénéreau's polynomials |
| `Laurent`, `Weighted`, `Substitution` | 223, 271, 237 | weighted filtrations, Rees map, substitutions (Lemmas 2.2, 2.3) |
| `TrDeg` | 157 | the transcendence-degree fact of Section 2 |
| `CompleteHenselian`, `PowerSeriesComplete`, `HenselianLift` | 27, 235, 224 | Theorem 2.1: complete local rings and `k[[t₁, …, t_d]]` are henselian; lifting from étale algebras (Stacks 04GM, 08HQ) |
| `Family`, `General` | 457, 49 | weights and leading forms of the family (Lemma 4.1); `F = y + xφ` |
| `Coords` | 338 | Lemma 3.1, Proposition 3.5(i) |
| `Hensel` | 137 | Lemma 3.2 |
| `Translation`, `Stability`, `Stable` | 274, 117, 301 | Lemmas 3.3 and 3.4, Proposition 3.5(ii),(iii) |
| `Flat`, `FiberLemmas`, `AlgIso` | 40, 111, 167 | flatness; fibers; polynomial rings from universal properties |
| `LocalizationF` | 587 | Lemma 3.6: `B_F = k[x, F^{±1}, v, ζ]`, the fibers `F = γ ≠ 0` |
| `ZeroFiber` | 504 | Lemma 3.7: `B/(f) ≅ k^[3]` |
| `Pole` | 476 | Lemma 4.2 |
| `Formal`, `Etale`, `Line` | 508, 138, 134 | Proposition 5.1, Lemma 5.2, Corollary 5.3 |
| `Main` | 339 | Theorem 1.1, Corollary 1.2, the quartic |

## License

MIT, see [LICENSE](LICENSE).
