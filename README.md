# A Fisher–Rao gradient flow for entropy-regularised MDPs: Lean formalisation

This repository contains a formalisation in [Lean 4](https://lean-lang.org), using [Mathlib](https://github.com/leanprover-community/mathlib4), of the main results of the paper

> B. Kerimkulov, J.-M. Leahy, D. Siska, L. Szpruch and Y. Zhang, *A Fisher–Rao gradient flow for entropy-regularised Markov decision processes in Polish spaces*, Foundations of Computational Mathematics 26 (2025), no. 4, 2395–2469. [doi:10.1007/s10208-025-09729-3](https://doi.org/10.1007/s10208-025-09729-3), [arXiv:2310.02951](https://arxiv.org/abs/2310.02951)

The paper studies a Fisher–Rao policy gradient flow for infinite-horizon Markov decision processes with entropy regularisation and Polish state and action spaces. It shows that the flow is globally well-posed and converges exponentially to the optimal policy.

## Contents

| Path | Contents |
|---|---|
| [`lean-fisher-rao-grad-flow-for-MDPs`](lean-fisher-rao-grad-flow-for-MDPs) | the Lean project |
| [`article-fisher-rao-grad-flow-for-MDPs`](article-fisher-rao-grad-flow-for-MDPs) | the LaTeX source of the paper, with an additional Appendix E on the formalisation |
| [`fisher-rao-MDPs-with-lean-appendix.pdf`](article-fisher-rao-grad-flow-for-MDPs/fisher-rao-MDPs-with-lean-appendix.pdf) | a compiled version of the paper with Appendix E, updated occasionally |

**Appendix E is not part of the published paper.** For each formalised result it gives the Lean statement, a reference to the corresponding result of the paper, and the places where the formal proof differs from the one in the paper. It also has a table translating the Lean notation into that of the paper. Corrections to the rest of the text are marked in magenta.

## What has been formalised

The numbers are those of the version of the paper in this repository. There, (2.9) is the Fisher–Rao flow, an equation for the policy, and (2.10) is the corresponding mirror descent flow, an equation for its log-density.

| Result | Name in Lean | File |
|---|---|---|
| Lemma 2.3, performance difference | `performance_difference` | [PerformanceDifference](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/PerformanceDifference.lean) |
| Lemma 2.4, equivalence of the two flows | `IsMDFlow.isFRFlow`, <br>`IsFRFlow.exists_mdFlow` | [FisherRaoFlow](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FisherRaoFlow.lean), <br>[FisherRaoUniqueness](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FisherRaoUniqueness.lean) |
| Proposition 2.6, the value function decreases along the flow | `value_monotone` | [MirrorFlow](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/MirrorFlow.lean) |
| Theorem 2.7, global existence and uniqueness, for (2.10) | `exists_unique_mdFlow` | [WellPosedness](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/WellPosedness.lean) |
| Theorem 2.7, global existence and uniqueness, for (2.9) | `exists_unique_frFlow` | [FisherRaoUniqueness](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FisherRaoUniqueness.lean) |
| Theorem 2.8, exponential convergence, for (2.10) | `linear_convergence` | [FlowConvergence](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FlowConvergence.lean) |
| Theorem 2.8, exponential convergence, for (2.9) | `linear_convergence_frFlow` | [FisherRaoUniqueness](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FisherRaoUniqueness.lean) |
| Remark 2.9, pointwise convergence of the value function, for (2.10) and (2.9) | `tendsto_V`, <br>`tendsto_V_frFlow` | [FlowConvergence](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FlowConvergence.lean), <br>[FisherRaoUniqueness](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/FisherRaoUniqueness.lean) |
| Theorem 2.10, stability under approximate Q-functions | `stability` | [Stability](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/Stability.lean) |
| Theorem 2.12, natural policy gradient flow for log-linear policies | `exists_unique_npgFlow`, <br>`npg_stability` | [NaturalGradient](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/NaturalGradient.lean) |
| Theorem 2.14, convergence of policy mirror descent | `convergence_mirror_descent` | [Convergence](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/Convergence.lean) |
| Lemma 4.9, three point lemma | `three_point` | [ThreePoint](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/ThreePoint.lean) |
| Proposition A.1, policy gradient formula | `policy_gradient`, <br>`policy_gradient_density` | [PolicyGradient](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/PolicyGradient.lean) |
| Theorem B.1, dynamic programming principle | `dpp` | [Main](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/Main.lean) |
| Lemma B.2, on-policy Bellman equation | `on_policy` | [Main](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/Main.lean) |

All names are in the namespace `FisherRaoMDP.RegMDP`, except for `three_point`, which is in `FisherRaoMDP`, and the basic definitions are in [Defs](lean-fisher-rao-grad-flow-for-MDPs/FisherRaoMDP/Defs.lean). Table 1 in Appendix E is the complete list, including the auxiliary results.

Theorems 2.10 and 2.12 are formalised with corrected assumptions, which are marked in magenta in the paper. The table covers all theorems of the paper. The formal model assumes τ > 0, so the case τ = 0 of Proposition A.1 has not been formalised, and a few auxiliary results that the formal proofs do not need have been left out. They are listed at the beginning of Appendix E.

## Checking the proofs

Install Lean's version manager [elan](https://github.com/leanprover/elan) and run

```sh
cd lean-fisher-rao-grad-flow-for-MDPs
lake exe cache get   # downloads the compiled Mathlib; needs several GB of disk space
lake build
```

The correct versions of Lean and Mathlib (both 4.37.1) are selected automatically. A successful build means that Lean has checked all proofs. They do not use the placeholder `sorry`, and they depend only on Lean's three standard axioms. To confirm this for a given theorem, run for example

```sh
echo 'import FisherRaoMDP
#print axioms FisherRaoMDP.RegMDP.linear_convergence_frFlow' | lake env lean --stdin
```

which should list only `propext`, `Classical.choice` and `Quot.sound`.

Lean cannot check that the definitions and statements say the same as the paper. This has to be judged by reading them, and Appendix E is meant to make that easier.

## Building the paper

```sh
cd article-fisher-rao-grad-flow-for-MDPs
latexmk -pdf main.tex
```

The file names in Appendix E are links to the Lean files in this repository on GitHub. To link to the local copy instead, change `\leanonlinetrue` to `\leanonlinefalse` at the top of `main.tex`.

Compiled PDFs are not tracked by git, except for the copy listed above. To update it, run

```sh
cp main.pdf fisher-rao-MDPs-with-lean-appendix.pdf
git add fisher-rao-MDPs-with-lean-appendix.pdf
```

and commit.

## Use of AI

The Lean code, Appendix E and this README were written by an AI system, Claude (Anthropic).

## Licence

The Lean code is available under the [MIT licence](LICENSE). The paper was published under the [Creative Commons Attribution 4.0 licence](https://creativecommons.org/licenses/by/4.0/). The version in this repository contains, in addition, the corrections marked in magenta and Appendix E.
