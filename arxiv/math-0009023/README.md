# Classical Versions of $q$-Gaussian Processes: Conditional Moments and Bell's Inequality

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classical versions of q-Gaussian processes: conditional moments and Bell's inequality*
- **Author(s)**: Wlodzimierz Bryc
- **Copyright**: Copyright © 2000 Wlodzimierz Bryc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/math/0009023v3 (`arXiv:math/0009023v3`, 2024-04-14 arXiv revision); DOI: https://doi.org/10.1007/s002200100401; Comm. Math. Phys., 219 (2001), pp. 259-270
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and examples of Bryc (`arXiv:math/0009023v3`, 2024-04-14 revision; Comm. Math. Phys., 219 (2001), pp. 259-270), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

All main results match the pinned `arXiv:math/0009023v3` source directly. An additional historical note on the superseded 2001 *Comm. Math. Phys.* printed typo in Section 3.2, Proposition 2 (already corrected by the author in `arXiv:math/0009023v3`) is documented under [Formalization Notes](#formalization-notes).

All paper declarations live in `namespace Papers.arxiv_math_0009023` and are built directly on reusable $q$-Gaussian Fock-space, Wick-product, $q$-Hermite polynomial, bivariate $q$-Gaussian measure, and noncommutative conditional expectation libraries in `PaperLib/Probability/FreeProbability/QGaussian/`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_math_0009023`) |
|---|---|---|
| Section 2.1–2.2 ($q$-Fock space, $q$-commutation, Wick products, $q$-Hermite polynomials, $q$-Gaussian measures, BKS conditional expectation) | `PaperLib.Probability.FreeProbability.QGaussian.*` (`FockSpace`, `Operators`, `Wick`, `QHermite`, `Measure`, `ConditionalExpectation`) | `QFockSpace`, `qCreate`, `qAnnih`, `qField`, `qWick`, `qHermite`, `qGaussianMeasure`, `qBivariateMeasure`, `IsQNoncommCondExp`, `isQNoncommCondExp_qWick` |
| Section 2.3 (Definition 1: $q$-Gaussian process & covariance) | [NoncommRegression.lean](Papers/arxiv_math_0009023/NoncommRegression.lean) | `IsQGaussianProcess`, `qGaussianProcess_cov` |
| Section 2.4, Theorem 1 | [NoncommRegression.lean](Papers/arxiv_math_0009023/NoncommRegression.lean) | `qWick_condExp` |
| Section 2.4, Corollary 1 | [NoncommRegression.lean](Papers/arxiv_math_0009023/NoncommRegression.lean) | `isQNoncommCondExp_aeval_qHermite`, `eq_smul_aeval_qHermite_of_isQNoncommCondExp` |
| Section 2.4, Proposition 1 | [NoncommRegression.lean](Papers/arxiv_math_0009023/NoncommRegression.lean) | `exists_starProjection_eq_sum`, `qNoncommRegression_linear`, `qNoncommRegression_quad`, `qNoncommRegression_condVar`, `qNoncommRegression_unique_coeffs`, `qNoncommRegression_unique_condExp_coeffs` |
| Section 2.4, Corollary 2 & determinant remark | [NoncommRegression.lean](Papers/arxiv_math_0009023/NoncommRegression.lean) | `qRegCoeffA`, `qRegCoeffB`, `qRegVarC`, `qRegVarC_nonneg`, `qRegVarC_eq_of_norm_eq_one`, `qRegVarC_eq_det_div`, `qNoncommRegression3_linear`, `qNoncommRegression3_quad`, `qNoncommRegression3_condVar` |
| Section 3, Definition 2 & bivariate law of $(X, Z)$ | [ClassicalVersion.lean](Papers/arxiv_math_0009023/ClassicalVersion.lean) | `IsClassicalVersion`, `IsClassicalVersionTriplet`, `ae_abs_le_of_qGaussian_moments`, `ae_sq_eq_one_of_fermionic_moments`, `measure_eq_of_forall_poly_prod_integral_eq`, `ae_eq_condExp_of_forall_poly_prod_integral_eq`, `map_pair_eq_qBivariateMeasure` |
| Section 3.1, Lemma 1 | [SwitchMoments.lean](Papers/arxiv_math_0009023/SwitchMoments.lean) | `qVacuumExpectation_qHermite_mul_qHermite`, `qVacuumExpectation_qHermite_mul_X_sq_mul_qHermite`, `qVacuumExpectation_qHermite_mul_Z_sq_mul_qHermite`, `qVacuumExpectation_qHermite_mul_X_mul_Z_mul_qHermite`, `qVacuumExpectation_qHermite_mul_Z_mul_X_mul_qHermite` |
| Section 3.1, Theorem 2 & Section 4, Eq. (37) | [ClassicalRegression.lean](Papers/arxiv_math_0009023/ClassicalRegression.lean) | `qClassicalCoeffA`–`qClassicalCoeffD`, `qClassicalCondVarPoly`, `qClassicalCondVarPoly_eq_foo1`, `qVacuumExpectation_quad_eq_classical_coeffs`, `classicalRegression3_linear`, `classicalRegression3_quad`, `classicalCondVar3_sub_sq_eq`, `classicalCondVar3_eq` |
| Section 3.2, Markov triplet realization & non-vacuity | [MarkovTriplet.lean](Papers/arxiv_math_0009023/MarkovTriplet.lean) | `qMarkovTripletMeasure`, `isProbabilityMeasure_qMarkovTripletMeasure`, `integral_qHermite_mul_qMarkovTripletMeasure`, `isClassicalVersionTriplet_qMarkovTripletMeasure`, `exists_classicalVersionTriplet_nonvacuous` |
| Section 3.2, Proposition 2 & dependent increments | [QBrownianMotion.lean](Papers/arxiv_math_0009023/QBrownianMotion.lean) | `qBrownian_condExp_linear`, `qBrownian_condExp_quad`, `qBrownian_condVar`, `qBrownian_not_indepIncrements` |
| Section 3.2, Proposition 2 (historical 2001 CMP typo counterexample) & non-vacuity | [QBrownianCounterexample.lean](Papers/arxiv_math_0009023/QBrownianCounterexample.lean) | `proposition_WWW_printed_counterexample`, `exists_qBrownian_classicalVersion_nonvacuous` |
| Section 4, Theorem 3 & Eq. (38) | [BellInequality.lean](Papers/arxiv_math_0009023/BellInequality.lean) | `qClassicalCondVarPoly_nonneg_on_box`, `qClassicalCondVarPoly_eval_sqrt2_identity`, `bell_inequality_fermionic`, `qGaussian_bell_inequality`, `exists_classicalVersionTriplet_fermionic_nonvacuous` |
| Section 4.1, Example 1 | [BellInequality.lean](Papers/arxiv_math_0009023/BellInequality.lean) | `example_E1_psd_necessary`, `example_E1_vectors_exist`, `example_E1_no_classical_version`, `example_E1_exists_no_classical_version` |
| Section 4.1, Example 2 | [BellInequality.lean](Papers/arxiv_math_0009023/BellInequality.lean) | `example_E2_bell_bound`, `example_E2_stronger_bound`, `example_E2_exists_no_classical_version` |

## Formalization Notes

### Section 3.2, Proposition 2 and the Historical 2001 *Comm. Math. Phys.* Typo

- **Source location**: Section 3.2, Proposition 2 in `arXiv:math/0009023v3` (2024-04-14 revision).
- **Direct match with `arXiv:math/0009023v3`**: In `arXiv:math/0009023v3`, the author's April 14, 2024 revision note explicitly records the correction to Proposition 2, and `main.tex` prints the exact conditional variance formula
  $$\mathrm{Var}(\tilde{X}_s \mid \tilde{X}_{t_1}, \dots, \tilde{X}_{t_n}, \tilde{X}_t) = \frac{(t - s)(s - t_n)}{t - q t_n}\left(1 + \frac{(\tilde{X}_t - \tilde{X}_{t_n})(t_n \tilde{X}_t - t \tilde{X}_{t_n})(1 - q)}{(t - t_n)^2}\right).$$
  `Papers.arxiv_math_0009023.qBrownian_condVar` in [QBrownianMotion.lean](Papers/arxiv_math_0009023/QBrownianMotion.lean) directly proves this exact formula from `main.tex` for all $-1 < q < 1$, all $n \ge 0$, and all $0 \le t_0 < \dots < t_n < s < t$, and `Papers.arxiv_math_0009023.qBrownian_not_indepIncrements` proves the dependent-increments corollary immediately following Proposition 2.
- **Historical note on the superseded 2001 *Comm. Math. Phys.* printed version**: An earlier printed version of the paper in *Comm. Math. Phys.* 219 (2001) contained a coefficient transposition $(t \tilde{X}_t - t_n \tilde{X}_{t_n})$ in place of $(t_n \tilde{X}_t - t \tilde{X}_{t_n})$, which exceeded the exact conditional variance by
  $$\frac{(1 - q)(t - s)(s - t_n)}{(t - t_n)(t - q t_n)}\bigl(\tilde{X}_t^2 - \tilde{X}_{t_n}^2\bigr),$$
  with unconditional expectation $(1 - q)(t - s)(s - t_n)/(t - q t_n) > 0$ for $-1 < q < 1$ and $0 \le t_n < s < t$. For completeness with respect to that superseded 2001 printed typo, `Papers.arxiv_math_0009023.proposition_WWW_printed_counterexample` in [QBrownianCounterexample.lean](Papers/arxiv_math_0009023/QBrownianCounterexample.lean) constructs, for every $-1 < q < 1$, a classical version of $q$-Brownian motion on $T = \{1, 2, 4\} \subset [0, \infty)$ using the explicit Markov probability measure `qMarkovTripletMeasure q (1 / √2) (1 / √2)` and proves that the older 2001 printed expression fails at $t_0 = 1 < s = 2 < t = 4$ (with unconditional expectation discrepancy $2(1 - q)/(4 - q) > 0$), alongside the standing-hypothesis non-vacuity witness `Papers.arxiv_math_0009023.exists_qBrownian_classicalVersion_nonvacuous`.

## Building

```bash
lake build
```
