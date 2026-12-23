# [Étale Nontrivial 𝔸²-Fibrations over the Affine Plane](paper/paper.pdf)

**Author:** Mou Lin, Max Planck Computing and Data Facility, Garching, Germany

**Date:** December 23, 2026 (version 1.0, see [history](history.md))

**Formal verification:** every numbered result is proved in Lean 4 with Mathlib, over every field
([`lean/`](lean/README.md)).

## Summary

Let $k$ be a field, let $B=k[x,y,z,u]$, and for integers $e,n\ge1$ and a polynomial $P\in k[z]$ of
degree $m$ let

$$f=y+x^n\bigl(x^ez+y(yu+P(z))\bigr).$$

If $n(2m-1)<em(m-1)$, then:

- $f$ is a strongly residual variable of $k[x][y,z,u]$ and becomes a variable of $B[T]$, but $f$
  is not a variable of $B$;
- the $\mathbb{A}^2$-fibration $(x,f)\colon\mathbb{A}^4\to\mathbb{A}^2$ is locally trivial over
  $\mathbb{A}^2\setminus\{0\}$ but trivial over no étale neighborhood of the origin, which disproves
  the Dolgachev–Weisfeiler Conjecture for fibers $\mathbb{A}^2$ in characteristic zero;
- $f\colon\mathbb{A}^4\to\mathbb{A}^1$ is an $\mathbb{A}^3$-fibration that is not locally trivial
  in the étale topology, and every hypersurface $f=\gamma$ is isomorphic to $\mathbb{A}^3$ without
  being a coordinate hyperplane.

The theorem covers a perturbed family $F=y+x^n(vL(w)+h)$ as well (Theorem 1.1). It includes all
but one of the polynomials $y+x(x^ez+y(yu+z^m))$ that Vénéreau listed as possible non-variables
(Corollary 1.2), the smallest being the quartic $y+x^3z+xy^2u+xyz^2$, and it disproves conjectures
of Vénéreau and of Lewis on residual variables. The proof replaces locally nilpotent derivations by
substitutions $B\to B[T]$, which work in every characteristic, and reaches étale neighborhoods
through the formal neighborhood of the origin.

## Contents

| Path | Content |
|---|---|
| [`paper/paper.pdf`](paper/paper.pdf) | the paper (12 pages) |
| [`paper/build/`](paper/build) | LaTeX sources: `main.tex`, `preamble.tex`, `sections/`, `references.tex` |
| [`lean/`](lean/README.md) | the Lean 4 formalization (library `EtaleFibrations`) |
| [`lean/ComparatorChallenges/EtaleFibrations.lean`](lean/ComparatorChallenges/EtaleFibrations.lean) | the main statements, using only Mathlib, for checking with Comparator |
| [`lean/formalization.yaml`](lean/formalization.yaml) | catalogue of the formalization ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) schema v0.4) |

## Reproducing

The paper:

```sh
cd paper/build
latexmk -pdf main.tex
```

The formal proofs (Lean is installed with [elan](https://github.com/leanprover/elan)):

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run scripts/CheckChallenge.lean ComparatorChallenges/EtaleFibrations.json
```

The last command checks that the library proves exactly the statements of the challenge file with
the axioms `propext`, `Classical.choice` and `Quot.sound`; on Linux,
`lake env comparator ComparatorChallenges/EtaleFibrations.json` runs the same check with
[Comparator](https://github.com/leanprover/comparator). See [`lean/README.md`](lean/README.md).

## How this work was produced

The example $f_{z^3,1}=y+x(xz+y(yu+z^3))$ and a first proof that it is not a variable were found by
ProveX, a multi-agent AI proving system, working from Family 049 of
[OpenAI's problem collection](https://github.com/openai/math). AI tools also assisted in extending
that proof, in the literature review and in the writing, and all identities were checked by computer
algebra. Every numbered result of the paper, including Theorem 1.1 and Corollary 1.2, was formally
verified over every field in Lean 4 with the Mathlib library, with the help of Claude Opus 5.5. The
author takes full responsibility for the content.

## Citation

```bibtex
@misc{Lin2026EtaleFibrations,
  author       = {Lin, Mou},
  title        = {{\'E}tale Nontrivial {$\mathbb{A}^2$}-Fibrations over the Affine Plane},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/moulin1024/mymath/tree/main/01-etale-fibrations}},
  note         = {Preprint, version 1.0, with a Lean 4 formalization}
}
```

## License

The paper (`paper/paper.pdf` and the sources in `paper/build/`) is licensed under
[CC BY 4.0](paper/LICENSE). The Lean code and scripts are licensed under the [MIT license](lean/LICENSE).
