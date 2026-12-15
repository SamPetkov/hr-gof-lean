# Lean 4 formalization and scripts for the Hüsler–Reiss goodness-of-fit impossibility theorem

Companion repository for the preprint *Unconditional Impossibility of Consistent and
Everywhere-Nontrivial Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction*
(Samuil Petkov).

<!-- mathematical-illustration -->
## Can two rivers look alike in every ordinary flood and differ in the extremes?

Suppose we want to know whether the largest flows in two rivers, suitably rescaled, eventually follow a Hüsler–Reiss model of joint extremes. Two models can give each river exactly the same distribution and differ in how the rivers move together only when a hidden storm intensity reaches $R$. In the paper’s construction that happens with probability $1/R$. With 100 independent storms and $R=10{,}000$, the models’ rejection probabilities for **any** test differ by at most one percentage point.

A rare event can eventually show up. The key step is to arrange changes farther and farther into the tail to build a single fixed alternative. For the testing problem posed by Engelke, Lalancette and Volgushev, Petkov’s Lean-verified theorem shows that without assumptions on how fast the tails converge, every test controlling its asymptotic false-alarm rate at $\alpha$ has some alternative for which the lower limit of its rejection probability is at most $\alpha$. This leaves open what can be guaranteed under additional rate assumptions.

![As the hidden threshold rises, fewer of 200 simulated samples contain a qualifying storm, and the exact probability drops below the 100/R bound.](docs/intuition/motion.gif)

Each dot represents one simulated batch of 100 Pareto draws, and the curves give the exact chance of reaching the threshold and its upper bound for this single step of the proof.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Contents

| File | What it is |
|---|---|
| `Proof.lean` | Self-contained Lean 4 formalization (13,111 lines). SHA-256 `0d5d086a73074f77e21309b00c47b7803cc70115aa73c2aa8b29bf701b5f4ab0`, as cited in the paper. |
| `CheckAxioms.lean` | Prints the axioms used by the main theorem. |
| `scripts/scout.py`, `scripts/explore.py` | Python scripts for the numerical illustrations in Section 7 of the paper (not formally verified). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean 4.27.0 with Mathlib `v4.27.0` (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). |

## Main theorem

`SolveAll.HuslerReissDomainGoodnessOfFit` states Theorem 1.4 of the paper: for `d ≥ 2` and
`0 < α < 1`, no sequence of Borel-measurable `[0,1]`-valued tests with pointwise asymptotic size at
most `α` on standardization-invariant strict Hüsler–Reiss null laws can (1) attain limsup power at
least `β`, for some `β > α`, at every alternative in the max-domain of attraction of a continuous
max-stable law outside the Hüsler–Reiss domain, or (2) attain liminf power `> α` at every
alternative outside the Hüsler–Reiss domain.

The file builds its own elementary foundations (real exponential and logarithm, Riemann
integration, a Borel σ-algebra on ℝ, σ-additive sub-probability measures, a dyadic layer-cake
expectation, i.i.d. product measures, Carathéodory extension from a continuous CDF, Gaussian
vectors) instead of importing Mathlib's measure-theory and probability libraries. The paper
(Section 6) explains how these objects correspond to the standard ones. Section 7 of the paper and
the Python scripts are not formalized.

## Checking

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected axiom output: `[propext, Classical.choice, Quot.sound]`. The file contains no `sorry`,
`admit`, `axiom`, `native_decide`, `implemented_by` or `extern`.

This repository is not registered on the Palomar registry: its statement depends on the custom
foundations above, which exceed Palomar's Challenge-file limits.

## AI use

The formalization, scripts and paper were produced with substantial assistance from AI systems
(Google Gemini via Google Antigravity agents; Anthropic Claude for read-only audits) under the
author's direction. See the AI-use statement in the paper.
