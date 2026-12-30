# Quadratic influence beyond the Boolean cube

Devin J. Wright — NIGHTFALL Research. AI-assisted research and formalization.

For bounded degree-two functions on product probability spaces, write V for the variance and Iᵢ for the L² squared residual after conditioning away coordinate i. If |G| ≤ B almost everywhere, and each Iᵢ ≤ M, the formal theorem establishes

**V² ≤ C B² M**, with the exact coefficient

`C = (2 (1 + sqrt 2) sqrt 3 + 11901/6250)^2 = 105.41623982…`.

This bound does not depend on alphabet size, number of coordinates, or positive lower bounds on atom probabilities. It is not an optimality claim. The general endpoint uses the L²-closed span of Hoeffding components supported on at most two coordinates, each degenerate in each of its own coordinates. The source supports arbitrary index types and heterogeneous measurable coordinate probability spaces. The finite native endpoint uses mixed third differences and the magnitude bound only on the positive support of the product law. The common-alphabet finite endpoint uses canonical finite Efron–Stein degree ≤2 and a pointwise magnitude bound. These are explicit, separately verified hypotheses, not a claim that every informal notion of degree is equivalent in arbitrary products.

## Exact endpoints

| Comparator target | Historical proved theorem |
|---|---|
| `Nightfall.Palomar.QuadraticInfluence.commonFinite` | `Nightfall.Observability.ActualSourceQ223802Terminal.actual_source_q2_23802_unconditional` |
| `Nightfall.Palomar.QuadraticInfluence.nativeFiniteSupported` | `Nightfall.InfinitePiQ2NativeSupportedTerminal.native_heterogeneous_q2_105416_supported_unconditional` |
| `Nightfall.Palomar.QuadraticInfluence.generalProduct` | `Nightfall.InfinitePiQ2HoeffdingDegree.infinitePi_q2_105416_hoeffding` |

The exact development is preserved from [NIGHTFALL source pin 4648e6d](https://github.com/d3lefts/d3lefts/tree/4648e6da919b0fc1da91d47480cddc45c424233a/research/nightfall/formalization). Source provenance and historical CI are in SOURCE_PINS.json and receipts/HISTORICAL_VERIFICATION.md. The manuscript is available at [Zenodo record 24516569](https://zenodo.org/records/24516569). This source package does not relicense the manuscript.

## Verification

Lean 4.36.0-rc2 and exact Mathlib commit 9d581dfff2e41de989072ea63abf3daf69311520. Original source had three named standard-axiom receipts; the module-system port and isolated Challenge/Solution wrappers remain subject to full separate registry preflight. The first preflight (run 52656049816) exported Challenge successfully but stopped at Solution elaboration: a scoped heartbeat increase and two helper-definition visibility changes preserve the source proof bodies. SOURCE_PINS.json records these reversible port patches. No claim of a registered Palomar result is made until that completes. The historical code uses the normalized real conditional expectation, canonical source variance, and genuine original-law influences, not a model with synthetic independent neighbors.

```bash
lake exe cache get
lake build
bash scripts/compare-exact.sh
```

The dispatch-only workflow runs Palomar's pinned full preflight. Challenge has three deliberate proof holes; Solution imports only proved source modules. Comparator lists three theorem targets and 24 concrete definitions. The supplemental equality audit compares expression types and concrete definition bodies with binder labels and metadata ignored.

## Context and scope

The fair Boolean degree-two influence question was addressed by Defant, Mastyło and Pérez (arXiv:1706.03670); the scope here is the explicit arbitrary-product bound. See the manuscript for detailed relation to earlier work. The result does not assert unrestricted higher degree, an optimal coefficient, or an existence/uniqueness theorem for infinite Hoeffding decompositions. The source proofs are under Apache-2.0 with author approval; see LICENSE.
