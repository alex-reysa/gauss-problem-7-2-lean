# Complete Formal Resolution of Problem 7.2 (`arXiv:2611.36760`) in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-v4.35.0-blue)](https://lean-lang.org)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green)](LICENSE)
[![arXiv](https://img.shields.io/badge/arXiv-2611.36760-b31b1b)](https://arxiv.org/abs/2611.36760)

Machine-checked Lean 4 proof unconditionally resolving **Problem 7.2** of
Alejandro Rey Sanchez, *Accumulation points and small values of the
group-theoretical Gauss function* ([arXiv:2611.36760v1](https://arxiv.org/abs/2611.36760),
companion repository [`alex-reysa/gauss-group-function-lean`](https://github.com/alex-reysa/gauss-group-function-lean)),
together with **Conjecture 7.1** in the same Lean `v4.35.0` project.

## Main Theorem (`GaussProblem72.lean`)

For a finite group $G$, define the subgroup-automorphism sum and
group-theoretical Gauss function
$$S(G) = \sum_{H \le G} |\operatorname{Aut}(H)|, \qquad f(G) = \frac{S(G)}{|G|}.$$

`GaussProblem72.problem_7_2_classification` (over $\mathbb{Q}$) and
`GaussProblem72.problem_7_2_classification_real` (over $\mathbb{R}$) prove,
for **every** finite group $G$ (with no solvability, supersolvability, or
odd-Sylow hypotheses):

$$f(G) < 3 \iff G \text{ is isomorphic to one of the four families:}$$
1. a cyclic group $C_m$ ($f(G) = 1$);
2. $(\mathbb{Z}_{2^k} \times \mathbb{Z}_2) \times \mathbb{Z}_m$ with $k \ge 1$ and $m$ odd ($f(G) = 3 - 2^{-k}$);
3. $M_{2^n} \times \mathbb{Z}_m$ with $n \ge 4$ and $m$ odd ($f(G) = 3 - 2^{-(n-1)}$);
4. $(\mathbb{Z}_3 \rtimes_{-1} \mathbb{Z}_{2^k}) \times \mathbb{Z}_m$ with $k \ge 1$ and $\gcd(m, 6) = 1$ ($f(G) = 2$).

## Proof Architecture & Attribution

This formalization synthesizes two independent, permissively licensed Lean 4
follow-up works that both build on `arXiv:2611.36760v1`, connected via a short
glue module (`GaussProblem72.lean`):

1. **Structural dichotomy below $3$ (`GaussKim.lean`, `OMAStatements/`)** —
   Doyeon Kim (`@DoyeonKim3604`),
   [`lefttosolve2/open-math-agents` PR #374405](https://github.com/lefttosolve2/open-math-agents/pull/374405)
   (commit `d801caf83993adeeb73f173da0bcb09617562bd6`, **Apache-2.0**,
   license in `ThirdParty/LICENSE-open-math-agents-Apache-2.0.txt`).
   Proves Conjecture 7.1 (`Gauss.allValues`) and supplies the structural lemmas
   showing that whenever $f(G) < 7/2$ and $f(G) \ne 3$, either every Sylow
   subgroup of $G$ is cyclic (`IsZGroup G`) or `Gauss.QuietOdd G` holds, in
   which case a Sylow $2$-subgroup $P \le G$ admits a central odd-order cyclic
   complement $J$ with $P \times J \simeq^* G$.
2. **Complete $< 3$ classifications on $Z$-groups and nilpotent groups (`TruthMines/`)** —
   Tanaka, [`tomato414941/truth-mines`](https://github.com/tomato414941/truth-mines)
   (commit `1db91fbed0a140df1f072338c0122b0679328a7a`, preprint
   `hexagonmath.org/2612.08587v1`, **MIT**, license in
   `ThirdParty/LICENSE-truth-mines-MIT.txt`).
   We include verbatim the 7 minimal modules needed for
   `nilpotent_gaussFun_lt_three_iff`, `nilpotent_gaussFun_values_lt_three`,
   `allSylowCyclic_gaussFun_lt_three_iff`, and
   `allSylowCyclic_gaussFun_no_gap_below_four`.
3. **Glue module (`GaussProblem72.lean`)** —
   - Proves definitional/cast agreement between `OMA`'s `S`, `f : ℝ` and
     `TruthMines`'s `gaussSum`, `gaussFun : ℚ`.
   - Extracts `quiet_isNilpotent` directly from the `P × J ≃* G` product
     decomposition in Kim's `Gauss.quiet_value` (since $P$ is a $2$-group and
     $J$ is cyclic, $P \times J$ and hence $G$ is nilpotent).
   - Combines the two branches in `lt_three_zgroup_or_nilpotent`: every finite
     group $G$ with $f(G) < 3$ is either a $Z$-group or nilpotent.
   - Applies Tanaka's two unconditional classifications to close Problem 7.2
     (`problem_7_2_classification`, `problem_7_2_classification_real`, and
     `problem_7_2_values_below_three`).

### Modifications to Upstream Files (Apache-2.0 Disclosure)
- `TruthMines/Results/GaussGroupFunction/*.lean`: unmodified verbatim copies of
  the 7 required modules from `truth-mines` (`1db91fbed0a140df1f072338c0122b0679328a7a`).
- `OMAStatements/S_gauss_group_values_below_seven_halves.lean`: retains the exact
  definitions of `S`, `f`, and `I` from `open-math-agents` (`d801caf83993adeeb73f173da0bcb09617562bd6`);
  replaces the monolithic `import Mathlib` with explicit targeted Mathlib
  imports and omits the statement-file `sorry` placeholder theorem `main`.
- `GaussKim.lean`: copied from `proofs/gauss-group-values-below-seven-halves.lean`
  (`d801caf83993adeeb73f173da0bcb09617562bd6`) with three minimal Lean `v4.33.1`
  $\to$ `v4.35.0` compatibility edits:
  1. Added `set_option autoImplicit true` at the top of `GaussKim.lean`
     (matching `open-math-agents`'s default setting while keeping
     `autoImplicit false` in `GaussProblem72.lean` and `TruthMines`).
  2. Disambiguated `smul_bot` to `Subgroup.smul_bot` in `fixed_noncentral`.
  3. Removed the trailing 2-line `OMA.solution` alias referencing the omitted
     `sorry` placeholder `main` (`Gauss.allValues` remains intact and verified).

## Verification

Toolchain: Lean `4.35.0` (`lean-toolchain`), Mathlib pinned at
`56a005855ea17e0b0958f73ec801ae140b0a1679` (`lake-manifest.json`).

```bash
lake build GaussProblem72
lake env lean Axioms.lean
```

Audit guarantees:
- **0 errors** across the full build (`GaussProblem72.lean` builds with **0 warnings**).
- **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, or `extern` across all project `.lean` files.
- Every headline theorem in `Axioms.lean` depends **only** on the three standard
  Lean axioms `[propext, Classical.choice, Quot.sound]` (recorded in `Axioms.out`).

## License

- Original glue code (`GaussProblem72.lean`, `Axioms.lean`, `README.md`): Apache-2.0.
- `GaussKim.lean`, `OMAStatements/`: Apache-2.0 (see `ThirdParty/LICENSE-open-math-agents-Apache-2.0.txt`).
- `TruthMines/`: MIT (see `ThirdParty/LICENSE-truth-mines-MIT.txt`).
