# Erdős problem 1144

Give each prime an independent fair sign and extend the signs completely multiplicatively. For the resulting function $f$, the answer to [Erdős problem 1144](https://www.erdosproblems.com/1144) is yes.

$$
\mathbb P\!\left(\limsup_{N\to\infty}
\frac{\sum_{m=1}^{N} f(m)}{\sqrt{N}}=+\infty\right)=1.
$$

The single comparison target is [`Erdos1144.erdos_1144`](Solution.lean). It applies on any probability space. Positive excursions matter here. An absolute-value bound alone would leave the sign undecided.

## Reading the statement

[Challenge.lean](Challenge.lean) uses only Mathlib. Its statement has no project-defined predicates.

* `P` has mass one. On one event of full measure, `F ω 1 = 1` and the product rule holds for every pair of positive naturals. Repeated primes count with multiplicity, so in particular the value on a positive square is almost surely one.
* `Nat.Primes` indexes the coordinates. `iIndepFun` requires joint independence. `HasLaw` includes almost-everywhere measurability and gives each prime the sum of two half-mass Dirac measures at −1 and 1.
* `Finset.Icc 1 N` includes both endpoints. The value at zero is never used. At cutoff zero the empty sum divided by zero is zero in Lean. This initial term does not affect `atTop`.
* The quotient is formed in the reals and then included in `EReal`. The top element in `Filter.limsup` expresses positive infinity. Almost surely every real threshold is crossed at arbitrarily late cutoffs.

## Proof guide

1. [Model](Erdos/Problem1144/Model.lean) uses a product of fair Boolean coordinates indexed by all naturals. Only primes of odd valuation contribute to the complete sign. [Statistics](Erdos/Problem1144/Statistics.lean) and [Targets](Erdos/Problem1144/Targets.lean) use positive cutoffs indexed by `N + 1`.
2. The auxiliary squarefree process supplies a [Gaussian grid crossing](Erdos/Problem1144/HarperCandidateGaussianWhiteGridLower.lean) through a variance floor and a bound on how many coordinates can have large covariance with a given one. [Conditioning on finitely many signs](Erdos/Problem1144/HarperCandidateEnergyCylinder.lean) preserves the probability lower bound while reducing the energy threshold. The new divisor is the product of $((1+p^{-1/2})/(1-p^{-1/2}))^2$ over the specified primes. Each factor is below 34. The earlier bound charged 49 for every coordinate.
3. [Stationary comparison](Erdos/Problem1144/HarperCandidateScheduledCompleteWhite.lean) transfers the crossing to the complete process with controlled tails. The [fresh-prime Gaussian certificate](Erdos/Problem1144/HarperCandidateFinalCertificate.lean) gives one positive mass for all admissible schedules. Its strict window inequalities admit a choice precisely when $\kappa>6$. The proof specializes to $(\alpha,\beta,\kappa,\rho)=(7/6,5/4,18,1/2)$.
4. [Gaussian replacement](Erdos/Problem1144/HarperCandidateGaussianAssembly.lean) transfers an absolute crossing to fresh signs. [The schedule](Erdos/Problem1144/HarperCandidateScheduleAssembly.lean) controls negative contributions from the old signs. [Sign symmetry on the fresh primes](Erdos/Problem1144/HarperCandidatePositiveScreen.lean) gives a uniform probability gap for each fixed upper envelope under every finite conditioning. [Cylinder approximation](Erdos/Problem1144/HarperCandidateEnvelope.lean) then shows that a bounded upper envelope has probability zero. [Final](Erdos/Problem1144/Final.lean) retains the unconditional product-space theorem `Erdos.Problem1144.erdos1144`.
5. [PrimeLaw](Erdos/Problem1144/PrimeLaw.lean) reconstructs values from the list of prime factors and proves measurability of the limsup event on the prime sequence space. Equality of the joint prime laws transfers the event to the given probability space.

The proof uses parts of the [Erdős 520 development](https://github.com/saasom/Erdos520) for moments, primes, Euler products and Gaussian comparisons. Its squarefree model serves as an auxiliary process. This release makes no separate claim about problem 520, a quantitative growth rate or a negative liminf.

## Verification

Lean is pinned to `leanprover/lean4:v4.35.0`. The only direct package dependency is [Mathlib at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). In a clean checkout with Git and Elan installed, run

```sh
lake exe cache get
lake --wfail build
```

The build includes [MathMoonshots.Audit](MathMoonshots/Audit.lean). It recursively checks all local declarations imported by Solution, including private proofs. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Challenge uses a private specification axiom solely to present the reference theorem to Comparator. Solution never imports Challenge. [comparator.json](comparator.json) lists only the headline theorem. The [manual preflight workflow](.github/workflows/palomar-preflight.yml) requests full verification for the dispatched commit.

## Sources and credit

This is a port of [Sigurd Høystad’s September 2026 development](https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6). The original [citation record](https://github.com/saasom/Erdos1144/blob/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/CITATION.cff), [proof guide](https://github.com/saasom/Erdos1144/blob/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/notes/1144/complete_proof.md) and [informal candidate](https://github.com/saasom/Erdos1144/blob/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/paper/erdos1144_proof_candidate.md) remain available. The dated exposition cites Harper, Atherfold and Leong. The formal verification covers the Lean proof. The exposition has no line-by-line verification claim.

Sigurd Høystad directs the project and is responsible for verification. Gemini Neon and GPT 6.3 Astra assisted the work. [formalization.yaml](formalization.yaml) gives the source relationships, literature, automation and scope of review. See [third-party notices](THIRD_PARTY_NOTICES.md) and the [Apache-2.0 license](LICENSE).
