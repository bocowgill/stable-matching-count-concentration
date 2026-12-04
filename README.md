# Concentration of the number of stable matchings in a random market

A working paper is forthcoming.

Consider a one-to-one market with two sides of size *n*. Everyone ranks all potential partners, independently and uniformly. An assignment is stable if there is no pair who would both prefer each other to their assigned partners. Write $S_n$ for the number of stable complete assignments and $\mu_n=\mathbb E[S_n]$ for its mean under this same law.

**Result.** $\mathbb E\lvert S_n/\mu_n-1\rvert\to0$. In particular, for every fixed $\delta>0$, the probability that $|S_n/\mu_n-1|\ge\delta$ tends to zero. For example, the probability of a market having fewer than 90% or more than 110% of the mean goes to zero. The assertion concerns relative deviations as the market grows, not how fast they vanish.

**Consequence for Gaussianity.** The logarithm of the ratio cannot converge in law to a Gaussian with any fixed mean and strictly positive fixed variance. This does not preclude an approximately Gaussian shape at finite sizes, or a Gaussian limit after centering and magnifying smaller fluctuations. These are different claims.

## Where the concentration comes from

Direct second-moment estimates on the *full* count need not yield concentration. Instead, keep only the stable matchings satisfying score bounds and a cap on short cycles. The first estimate shows that discarding the others loses a vanishing fraction of the **expected** count. For the retained count, expand its square as a sum over pairs. Two matchings are comparable if all workers weakly prefer the same matching. Comparable pairs have a sharp upper bound, while the cap makes the contribution from retained incomparable pairs negligible on the squared-mean scale. This gives mean-square control for the retained count. Adding back the discarded count in mean absolute deviation gives the stated result for the full count, without asserting mean-square convergence for the full count.

The [earlier Lennon–Pittel result](https://palomar-registry.org/entry?id=PALOMAR-2026-11-07-000001&version=3) rules out counts below a vanishing fraction of the mean with high probability. [Cowgill and Cook's quantitative bound](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000048&version=2) controls the lower tail at small fixed multiples of $n\log n$. Neither statement says that the count is within any prescribed relative error of its own mean with high probability. The present result does.

## What to check

- [Challenge.lean](Challenge.lean) states the two results and defines the model using only mathlib. Its two placeholders are intentional.
- [Solution.lean](Solution.lean) proves the same two statements. [Full.lean](StableMatchingRefutation/Full.lean) assembles concentration; [Gaussian.lean](StableMatchingRefutation/Gaussian.lean) proves the Gaussian exclusion from a fixed-gap bound.
- [formalization.yaml](formalization.yaml) gives the abstract, sources and related formalizations. [comparator.json](comparator.json) selects both statements; [Verification.lean](Verification.lean) checks that neither proof uses an admission.

With the pinned Lean toolchain and manifest, run from the repository root:

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean -DwarningAsError=true Verification.lean
lake comparator --config comparator.json
```

The final command is intended for a supported sandboxed environment. On macOS, **only for sources you trust**, `bash scripts/verify-local.sh` invokes Comparator on fresh local exports and requests Lean, NanoDa, and con-ron. Local-export mode disables sandboxing; passing it is not an official Palomar receipt. The published proof sources do not require the unpublished manuscript or any private Lean dependency.
