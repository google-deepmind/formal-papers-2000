module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodzimierz Bryc, "Classical versions of
   q-Gaussian processes: conditional moments and Bell's inequality", arXiv:math/0009023,
   https://arxiv.org/abs/math/0009023, DOI: https://doi.org/10.1007/s002200100401. Original
   paper copyright (c) 2000 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_math_0009023/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_math_0009023.ClassicalRegression

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Markov Classical Versions of $q$-Gaussian Triplets and Non-Vacuity

This module constructs the explicit Markov classical version measure `qMarkovTripletMeasure`
for ordered $q$-Gaussian triplets $(X_f, X_g, X_h)$ satisfying $\langle f, h \rangle =
\langle f, g \rangle \langle g, h \rangle$ with $|\rho_1|, |\rho_2| < 1$ and $|q| < 1$, and
constructs a concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for the hypotheses of
Theorem `\lbl{q-reg classic}` in Włodzimierz Bryc, *Classical Versions of $q$-Gaussian Processes:
Conditional Moments and Bell's Inequality*, Comm. Math. Phys. 219 (2001), pp. 259–270
(`arXiv:math/0009023`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_math_0009023.qMarkovTripletThetaMeasure`,
  `Papers.arxiv_math_0009023.qMarkovTripletMeasure`: angular and real-valued Markov
  $q$-Gaussian triplet probability measures on `ℝ × ℝ × ℝ`.
* `Papers.arxiv_math_0009023.isProbabilityMeasure_qMarkovTripletMeasure`: probability
  normalization for `|q| < 1`, `|ρ₁| < 1`, `|ρ₂| < 1`.
* `Papers.arxiv_math_0009023.integral_qHermite_mul_qMarkovTripletMeasure`: mixed $q$-Hermite
  moments under `qMarkovTripletMeasure q ρ₁ ρ₂`.
* `Papers.arxiv_math_0009023.isClassicalVersionTriplet_qMarkovTripletMeasure`: verification of
  `IsClassicalVersionTriplet` for any Markov unit-vector triplet `(f, g, h)`.
* `Papers.arxiv_math_0009023.exists_classicalVersionTriplet_nonvacuous`: concrete non-vacuity
  witness on `EuclideanSpace ℝ (Fin 3)` with `⟪f, g⟫ = 1 / 2`, `⟪g, h⟫ = 1 / 2`, `⟪f, h⟫ = 1 / 4`.

## Source correspondence

* `main.tex`: Section 3 (`IsClassicalVersionTriplet`) and
  Section 3.1 (intended-domain non-vacuity for Theorem `\lbl{q-reg classic}`).
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace Polynomial

/-! ### Explicit Markov $q$-Gaussian Triplet Measure -/

section MarkovTripletMeasure

/-- The angular Markov $q$-Gaussian triplet measure on `[0, π]³` with density
$p_{q, \rho_1}(\theta_1, \theta_2)\, p_{q, \rho_2}(\theta_2, \theta_3)$ with respect to
`ν_θ ⊗ ν_θ ⊗ ν_θ`. -/
def qMarkovTripletThetaMeasure (q ρ₁ ρ₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  ((qGaussianThetaMeasure q).prod
    ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q))).withDensity fun p ↦
    ENNReal.ofReal (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2)

/-- Definitional equation for `qMarkovTripletThetaMeasure`. -/
theorem qMarkovTripletThetaMeasure_def (q ρ₁ ρ₂ : ℝ) :
    qMarkovTripletThetaMeasure q ρ₁ ρ₂ =
      ((qGaussianThetaMeasure q).prod
        ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q))).withDensity fun p ↦
        ENNReal.ofReal
          (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2) := by
  rfl

/-- The real-valued Markov $q$-Gaussian triplet measure on `ℝ × ℝ × ℝ` obtained by pushing forward
`qMarkovTripletThetaMeasure q ρ₁ ρ₂` along
$(\theta_1, \theta_2, \theta_3) \mapsto (2\cos\theta_1 / \sqrt{1 - q},
2\cos\theta_2 / \sqrt{1 - q}, 2\cos\theta_3 / \sqrt{1 - q})$. -/
def qMarkovTripletMeasure (q ρ₁ ρ₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  Measure.map
    (fun p : ℝ × ℝ × ℝ ↦
      (2 * Real.cos p.1 / Real.sqrt (1 - q),
       2 * Real.cos p.2.1 / Real.sqrt (1 - q),
       2 * Real.cos p.2.2 / Real.sqrt (1 - q)))
    (qMarkovTripletThetaMeasure q ρ₁ ρ₂)

/-- Definitional equation for `qMarkovTripletMeasure`. -/
theorem qMarkovTripletMeasure_def (q ρ₁ ρ₂ : ℝ) :
    qMarkovTripletMeasure q ρ₁ ρ₂ =
      Measure.map
        (fun p : ℝ × ℝ × ℝ ↦
          (2 * Real.cos p.1 / Real.sqrt (1 - q),
           2 * Real.cos p.2.1 / Real.sqrt (1 - q),
           2 * Real.cos p.2.2 / Real.sqrt (1 - q)))
        (qMarkovTripletThetaMeasure q ρ₁ ρ₂) := by rfl

private lemma integral_qGaussianThetaMeasure_eq {q : ℝ} (hq : |q| < 1) (g : ℝ → ℝ) :
    ∫ θ, g θ ∂(qGaussianThetaMeasure q) =
      ∫ θ in (0 : ℝ)..Real.pi, g θ * qGaussianThetaDensity q θ := by
  rw [qGaussianThetaMeasure_def]
  have hf_meas : Measurable fun θ ↦ ENNReal.ofReal (qGaussianThetaDensity q θ) :=
    ENNReal.measurable_ofReal.comp (continuous_qGaussianThetaDensity hq).measurable
  have hf_top : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      ENNReal.ofReal (qGaussianThetaDensity q θ) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
  have hcongr : (fun θ ↦ (ENNReal.ofReal (qGaussianThetaDensity q θ)).toReal • g θ) =
      fun θ ↦ g θ * qGaussianThetaDensity q θ := by
    ext θ
    rw [ENNReal.toReal_ofReal (qGaussianThetaDensity_nonneg hq θ), smul_eq_mul, mul_comm]
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]

private lemma qPoissonKernelTheta_symm {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) (θ φ : ℝ) :
    qPoissonKernelTheta q ρ θ φ = qPoissonKernelTheta q ρ φ θ := by
  have h1 := hasSum_qPoissonKernelTheta hq hρ θ φ
  have h2 : HasSum
      (fun n : ℕ ↦ (continuousQHermite q n).eval (Real.cos θ) *
        (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n)
      (qPoissonKernelTheta q ρ φ θ) :=
    (hasSum_qPoissonKernelTheta hq hρ φ θ).congr_fun fun n ↦ by ring
  exact h1.unique h2

private lemma integral_continuousQHermite_mul_qPoissonKernelTheta {q ρ : ℝ}
    (hq : |q| < 1) (hρ : |ρ| < 1) (n : ℕ) (φ : ℝ) :
    ∫ θ, (continuousQHermite q n).eval (Real.cos θ) * qPoissonKernelTheta q ρ θ φ
        ∂(qGaussianThetaMeasure q) =
      ρ ^ n * (continuousQHermite q n).eval (Real.cos φ) := by
  have _ : IsProbabilityMeasure (qGaussianThetaMeasure q) :=
    isProbabilityMeasure_qGaussianThetaMeasure hq
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_eval_continuousQHermite hq
  obtain ⟨m_lo, hm_pos, hlo⟩ := exists_pos_le_qPochhammer_self hq
  let bound : ℕ → ℝ → ℝ := fun j _ ↦
    (C * (n + 1)) * ((C ^ 2 / m_lo) * ((j : ℝ) + 1) ^ 2 * |ρ| ^ j)
  let F : ℕ → ℝ → ℝ := fun j θ ↦
    ((continuousQHermite q n).eval (Real.cos θ) * (continuousQHermite q j).eval (Real.cos θ)) *
      ((continuousQHermite q j).eval (Real.cos φ) * ρ ^ j / TauCeti.qPochhammer q q j)
  have hbound_sum : Summable fun j : ℕ ↦ bound j 0 := by
    have hnorm : ‖|ρ|‖ < 1 := by simpa [Real.norm_eq_abs] using hρ
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (r := |ρ|) 2 hnorm
    have h1 : Summable fun j : ℕ ↦ (j : ℝ) * |ρ| ^ j :=
      (summable_pow_mul_geometric_of_norm_lt_one (r := |ρ|) 1 hnorm).congr fun j ↦ by simp
    have h0 := summable_geometric_of_lt_one (abs_nonneg ρ) hρ
    have hsq : Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * |ρ| ^ j :=
      ((h2.add (h1.mul_left 2)).add h0).congr fun j ↦ by ring
    exact ((hsq.mul_left (C ^ 2 / m_lo)).mul_left (C * (n + 1))).congr
      fun j ↦ by dsimp only [bound]; ring
  have hsum_F : HasSum (fun j : ℕ ↦ ∫ θ, F j θ ∂(qGaussianThetaMeasure q))
      (∫ θ, (continuousQHermite q n).eval (Real.cos θ) * qPoissonKernelTheta q ρ θ φ
        ∂(qGaussianThetaMeasure q)) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun j ↦ (by fun_prop : Continuous fun θ : ℝ ↦ F j θ).aestronglyMeasurable)
      (fun j ↦ Filter.Eventually.of_forall fun θ ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ hbound_sum)
      (integrable_const (∑' j : ℕ, bound j 0))
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    · dsimp only [F, bound]
      have hqp_pos := qPochhammer_self_pos_of_abs_lt_one hq j
      have hnn_div : 0 ≤ |(continuousQHermite q j).eval (Real.cos φ)| * |ρ| ^ j /
          TauCeti.qPochhammer q q j :=
        div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg ρ) j)) hqp_pos.le
      have hdiv : |ρ| ^ j / TauCeti.qPochhammer q q j ≤ |ρ| ^ j / m_lo :=
        div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg ρ) j) hm_pos (hlo j)
      have h12 : |(continuousQHermite q n).eval (Real.cos θ)| *
            |(continuousQHermite q j).eval (Real.cos θ)| ≤
          (C * (n + 1)) * (C * (j + 1)) :=
        mul_le_mul (hC n θ) (hC j θ) (abs_nonneg _) (mul_nonneg hC_pos.le (by positivity))
      have hstep : |(continuousQHermite q j).eval (Real.cos φ)| * |ρ| ^ j /
            TauCeti.qPochhammer q q j ≤ (C * (j + 1)) * |ρ| ^ j / m_lo := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul (hC j φ) hdiv (div_nonneg (pow_nonneg (abs_nonneg ρ) j) hqp_pos.le)
          (mul_nonneg hC_pos.le (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hqp_pos]
      exact (mul_le_mul h12 hstep hnn_div (mul_nonneg (mul_nonneg hC_pos.le (by positivity))
        (mul_nonneg hC_pos.le (by positivity)))).trans_eq (by ring)
    · exact ((hasSum_qPoissonKernelTheta hq hρ θ φ).mul_left
        ((continuousQHermite q n).eval (Real.cos θ))).congr_fun fun j ↦ by dsimp only [F]; ring
  have hterm : ∀ j : ℕ, ∫ θ, F j θ ∂(qGaussianThetaMeasure q) =
      (if n = j then TauCeti.qPochhammer q q n else 0) *
        ((continuousQHermite q j).eval (Real.cos φ) * ρ ^ j / TauCeti.qPochhammer q q j) :=
    fun j ↦ by
      have hF_eq : (fun θ : ℝ ↦ F j θ) =
          fun θ : ℝ ↦ ((continuousQHermite q j).eval (Real.cos φ) * ρ ^ j /
            TauCeti.qPochhammer q q j) *
            ((continuousQHermite q n).eval (Real.cos θ) *
              (continuousQHermite q j).eval (Real.cos θ)) := by ext θ; dsimp only [F]; ring
      rw [hF_eq, integral_const_mul, integral_qGaussianThetaMeasure_eq hq,
        integral_continuousQHermite_mul_qGaussianThetaDensity hq n j]
      ring
  have htot : ∑' j : ℕ, (∫ θ, F j θ ∂(qGaussianThetaMeasure q)) =
      ρ ^ n * (continuousQHermite q n).eval (Real.cos φ) := by
    simp_rw [hterm]
    rw [tsum_eq_single n]
    · simp only [↓reduceIte]
      field_simp [(qPochhammer_self_pos_of_abs_lt_one hq n).ne']
    · intro j hj; simp [hj.symm]
  exact hsum_F.tsum_eq.symm.trans htot

private lemma integral_continuousQHermite_mul_qMarkovTripletTheta {q ρ₁ ρ₂ : ℝ}
    (hq : |q| < 1) (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1) (n m k : ℕ) :
    ∫ p : ℝ × ℝ × ℝ,
        (continuousQHermite q n).eval (Real.cos p.1) *
          (continuousQHermite q m).eval (Real.cos p.2.1) *
          (continuousQHermite q k).eval (Real.cos p.2.2) *
          (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2)
        ∂((qGaussianThetaMeasure q).prod
          ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q))) =
      ρ₁ ^ n * ρ₂ ^ k *
        ∫ θ, (continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q m).eval (Real.cos θ) *
          (continuousQHermite q k).eval (Real.cos θ) ∂(qGaussianThetaMeasure q) := by
  let μ := qGaussianThetaMeasure q
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_qGaussianThetaMeasure hq
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_eval_continuousQHermite hq
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_qPoissonKernelTheta_le hq hρ₁
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_qPoissonKernelTheta_le hq hρ₂
  let hn : ℝ → ℝ := fun θ ↦ (continuousQHermite q n).eval (Real.cos θ)
  let hm : ℝ → ℝ := fun θ ↦ (continuousQHermite q m).eval (Real.cos θ)
  let hk : ℝ → ℝ := fun θ ↦ (continuousQHermite q k).eval (Real.cos θ)
  have hc1 := continuous_qPoissonKernelTheta hq hρ₁
  have hc2 := continuous_qPoissonKernelTheta hq hρ₂
  have hcont_full : Continuous fun p : ℝ × ℝ × ℝ ↦
      hn p.1 * hm p.2.1 * hk p.2.2 *
        (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2) := by
    fun_prop (disch := first | exact hc1 | exact hc2)
  have hint_full : Integrable (fun p : ℝ × ℝ × ℝ ↦
      hn p.1 * hm p.2.1 * hk p.2.2 *
        (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2))
      (μ.prod (μ.prod μ)) := by
    refine Integrable.of_bound hcont_full.aestronglyMeasurable
      ((C * (n + 1)) * (C * (m + 1)) * (C * (k + 1)) * (M₁ * M₂))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hCn : 0 ≤ C * (n + 1) := mul_nonneg hC_pos.le (by positivity)
    have hCm : 0 ≤ C * (m + 1) := mul_nonneg hC_pos.le (by positivity)
    have hCk : 0 ≤ C * (k + 1) := mul_nonneg hC_pos.le (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (qPoissonKernelTheta_pos hq hρ₁ p.1 p.2.1),
      abs_of_pos (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2)]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hC n p.1) (hC m p.2.1) (abs_nonneg _) hCn)
      (hC k p.2.2) (abs_nonneg _) (mul_nonneg hCn hCm))
      (mul_le_mul (hM₁ p.1 p.2.1) (hM₂ p.2.1 p.2.2)
        (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2).le hM₁_pos.le)
      (mul_nonneg (qPoissonKernelTheta_pos hq hρ₁ p.1 p.2.1).le
        (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2).le)
      (mul_nonneg (mul_nonneg hCn hCm) hCk)
  rw [integral_prod_symm _ hint_full]
  have hstep1 : ∀ p₂ : ℝ × ℝ,
      (∫ θ₁ : ℝ, hn θ₁ * hm p₂.1 * hk p₂.2 *
        (qPoissonKernelTheta q ρ₁ θ₁ p₂.1 * qPoissonKernelTheta q ρ₂ p₂.1 p₂.2) ∂μ) =
      ρ₁ ^ n * (hn p₂.1 * hm p₂.1) * (hk p₂.2 * qPoissonKernelTheta q ρ₂ p₂.1 p₂.2) := fun p₂ ↦ by
    have hfun : (fun θ₁ : ℝ ↦ hn θ₁ * hm p₂.1 * hk p₂.2 *
          (qPoissonKernelTheta q ρ₁ θ₁ p₂.1 * qPoissonKernelTheta q ρ₂ p₂.1 p₂.2)) =
        fun θ₁ : ℝ ↦ (hm p₂.1 * hk p₂.2 * qPoissonKernelTheta q ρ₂ p₂.1 p₂.2) *
          (hn θ₁ * qPoissonKernelTheta q ρ₁ θ₁ p₂.1) := by ext θ₁; ring
    rw [hfun, integral_const_mul, integral_continuousQHermite_mul_qPoissonKernelTheta hq hρ₁ n p₂.1]
    ring
  simp_rw [hstep1]
  have hcont_mid : Continuous fun p₂ : ℝ × ℝ ↦
      ρ₁ ^ n * (hn p₂.1 * hm p₂.1) * (hk p₂.2 * qPoissonKernelTheta q ρ₂ p₂.1 p₂.2) := by
    fun_prop (disch := exact hc2)
  have hint_mid : Integrable (fun p₂ : ℝ × ℝ ↦
      ρ₁ ^ n * (hn p₂.1 * hm p₂.1) * (hk p₂.2 * qPoissonKernelTheta q ρ₂ p₂.1 p₂.2))
      (μ.prod μ) := by
    refine Integrable.of_bound hcont_mid.aestronglyMeasurable
      (|ρ₁| ^ n * ((C * (n + 1)) * (C * (m + 1))) * ((C * (k + 1)) * M₂))
      (Filter.Eventually.of_forall fun p₂ ↦ ?_)
    have hCn : 0 ≤ C * (n + 1) := mul_nonneg hC_pos.le (by positivity)
    have hCm : 0 ≤ C * (m + 1) := mul_nonneg hC_pos.le (by positivity)
    have hCk : 0 ≤ C * (k + 1) := mul_nonneg hC_pos.le (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (qPoissonKernelTheta_pos hq hρ₂ p₂.1 p₂.2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul (hC n p₂.1) (hC m p₂.1) (abs_nonneg _) hCn) (pow_nonneg (abs_nonneg _) _))
      (mul_le_mul (hC k p₂.2) (hM₂ p₂.1 p₂.2) (qPoissonKernelTheta_pos hq hρ₂ p₂.1 p₂.2).le hCk)
      (mul_nonneg (abs_nonneg _) (qPoissonKernelTheta_pos hq hρ₂ p₂.1 p₂.2).le)
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (mul_nonneg hCn hCm))
  rw [integral_prod _ hint_mid]
  have hstep2 : ∀ θ₂ : ℝ,
      (∫ θ₃ : ℝ, ρ₁ ^ n * (hn θ₂ * hm θ₂) * (hk θ₃ * qPoissonKernelTheta q ρ₂ θ₂ θ₃) ∂μ) =
      (ρ₁ ^ n * ρ₂ ^ k) * (hn θ₂ * hm θ₂ * hk θ₂) := fun θ₂ ↦ by
    have hfun : (fun θ₃ : ℝ ↦
          ρ₁ ^ n * (hn θ₂ * hm θ₂) * (hk θ₃ * qPoissonKernelTheta q ρ₂ θ₂ θ₃)) =
        fun θ₃ : ℝ ↦ (ρ₁ ^ n * (hn θ₂ * hm θ₂)) *
          (hk θ₃ * qPoissonKernelTheta q ρ₂ θ₃ θ₂) := by
      ext θ₃; rw [qPoissonKernelTheta_symm hq hρ₂ θ₂ θ₃]
    rw [hfun, integral_const_mul, integral_continuousQHermite_mul_qPoissonKernelTheta hq hρ₂ k θ₂]
    ring
  simp_rw [hstep2, integral_const_mul]
  rfl

/-- `qMarkovTripletThetaMeasure q ρ₁ ρ₂` is a probability measure for `|q| < 1`, `|ρ₁| < 1`, and
`|ρ₂| < 1`. -/
theorem isProbabilityMeasure_qMarkovTripletThetaMeasure {q ρ₁ ρ₂ : ℝ}
    (hq : |q| < 1) (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1) :
    IsProbabilityMeasure (qMarkovTripletThetaMeasure q ρ₁ ρ₂) := by
  have _ : IsProbabilityMeasure (qGaussianThetaMeasure q) :=
    isProbabilityMeasure_qGaussianThetaMeasure hq
  refine ⟨?_⟩
  rw [qMarkovTripletThetaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_qPoissonKernelTheta_le hq hρ₁
  obtain ⟨M₂, _, hM₂⟩ := exists_qPoissonKernelTheta_le hq hρ₂
  have hc1 := continuous_qPoissonKernelTheta hq hρ₁
  have hc2 := continuous_qPoissonKernelTheta hq hρ₂
  have hc : Continuous fun p : ℝ × ℝ × ℝ ↦
      qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2 := by
    fun_prop (disch := first | exact hc1 | exact hc2)
  have hint : Integrable (fun p : ℝ × ℝ × ℝ ↦
      qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2)
      ((qGaussianThetaMeasure q).prod ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q))) :=
    Integrable.of_bound hc.aestronglyMeasurable (M₁ * M₂) (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (mul_pos (qPoissonKernelTheta_pos hq hρ₁ p.1 p.2.1)
        (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2)).le]
      exact mul_le_mul (hM₁ p.1 p.2.1) (hM₂ p.2.1 p.2.2)
        (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2).le hM₁_pos.le)
  have hnn : 0 ≤ᵐ[(qGaussianThetaMeasure q).prod
      ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q))]
      fun p : ℝ × ℝ × ℝ ↦
        qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2 :=
    Filter.Eventually.of_forall fun p ↦
      (mul_pos (qPoissonKernelTheta_pos hq hρ₁ p.1 p.2.1)
        (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have h0 := integral_continuousQHermite_mul_qMarkovTripletTheta hq hρ₁ hρ₂ 0 0 0
  simp only [continuousQHermite_zero, eval_one, one_mul, pow_zero, mul_one,
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one] at h0
  rw [h0, ENNReal.ofReal_one]

/-- `qMarkovTripletMeasure q ρ₁ ρ₂` is a probability measure for `|q| < 1`, `|ρ₁| < 1`, and
`|ρ₂| < 1`. -/
theorem isProbabilityMeasure_qMarkovTripletMeasure {q ρ₁ ρ₂ : ℝ}
    (hq : |q| < 1) (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1) :
    IsProbabilityMeasure (qMarkovTripletMeasure q ρ₁ ρ₂) := by
  have _ : IsProbabilityMeasure (qMarkovTripletThetaMeasure q ρ₁ ρ₂) :=
    isProbabilityMeasure_qMarkovTripletThetaMeasure hq hρ₁ hρ₂
  rw [qMarkovTripletMeasure_def]
  infer_instance

private lemma qMarkovTripletMeasure_compl_cube_eq_zero {q ρ₁ ρ₂ : ℝ} (hq : |q| < 1) :
    qMarkovTripletMeasure q ρ₁ ρ₂
      {p : ℝ × ℝ × ℝ |
        ¬ (|p.1| ≤ 2 / Real.sqrt (1 - q) ∧ |p.2.1| ≤ 2 / Real.sqrt (1 - q) ∧
          |p.2.2| ≤ 2 / Real.sqrt (1 - q))} = 0 := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
    (2 * Real.cos p.1 / Real.sqrt (1 - q),
     2 * Real.cos p.2.1 / Real.sqrt (1 - q),
     2 * Real.cos p.2.2 / Real.sqrt (1 - q))
  have hφ : Measurable φ := by fun_prop
  have hset : {p : ℝ × ℝ × ℝ |
        ¬ (|p.1| ≤ 2 / Real.sqrt (1 - q) ∧ |p.2.1| ≤ 2 / Real.sqrt (1 - q) ∧
          |p.2.2| ≤ 2 / Real.sqrt (1 - q))} =
      ((Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) ×ˢ
        ((Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) ×ˢ
          (Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)))))ᶜ := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, abs_le, neg_div]
  have hpre : φ ⁻¹' ((Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) ×ˢ
      ((Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) ×ˢ
        (Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)))))ᶜ = ∅ := by
    ext ⟨θ₁, θ₂, θ₃⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_not, φ]
    exact ⟨⟨div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ₁]) hs_pos.le,
        div_le_div_of_nonneg_right (by linarith [Real.cos_le_one θ₁]) hs_pos.le⟩,
      ⟨div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ₂]) hs_pos.le,
        div_le_div_of_nonneg_right (by linarith [Real.cos_le_one θ₂]) hs_pos.le⟩,
      ⟨div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ₃]) hs_pos.le,
        div_le_div_of_nonneg_right (by linarith [Real.cos_le_one θ₃]) hs_pos.le⟩⟩
  rw [hset, qMarkovTripletMeasure_def, Measure.map_apply hφ
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).isOpen_compl.measurableSet,
    hpre, measure_empty]

private lemma integrable_of_continuous_qMarkovTripletMeasure {q ρ₁ ρ₂ : ℝ}
    (hq : |q| < 1) (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) :
    Integrable g (qMarkovTripletMeasure q ρ₁ ρ₂) := by
  have _ : IsProbabilityMeasure (qMarkovTripletMeasure q ρ₁ ρ₂) :=
    isProbabilityMeasure_qMarkovTripletMeasure hq hρ₁ hρ₂
  let M : ℝ := 2 / Real.sqrt (1 - q)
  have hK : IsCompact (Set.Icc (-M) M ×ˢ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable B ?_
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) (qMarkovTripletMeasure_compl_cube_eq_zero hq)
  simp only [Set.mem_ofPred_eq, not_le] at hp
  simp only [Set.mem_ofPred_eq]
  intro ⟨h1, h2, h3⟩
  have hpK : p ∈ Set.Icc (-M) M ×ˢ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M) := by
    simp only [Set.mem_prod, Set.mem_Icc, M]
    exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
  exact not_lt_of_ge (hB p hpK) hp

/-- **Mixed $q$-Hermite moment identity** under the Markov triplet measure
`qMarkovTripletMeasure q ρ₁ ρ₂` for `|q| < 1`, `|ρ₁| < 1`, `|ρ₂| < 1`:
$$\int H_n(x_1 \mid q)\, H_m(x_2 \mid q)\, H_k(x_3 \mid q)\, d\mu_{q, \rho_1, \rho_2}
  = \rho_1^n \rho_2^k \int H_n(x \mid q)\, H_m(x \mid q)\, H_k(x \mid q)\, d\nu_q(x).$$ -/
theorem integral_qHermite_mul_qMarkovTripletMeasure {q ρ₁ ρ₂ : ℝ}
    (hq : |q| < 1) (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1) (n m k : ℕ) :
    ∫ p : ℝ × ℝ × ℝ,
        (qHermite q n).eval p.1 * (qHermite q m).eval p.2.1 * (qHermite q k).eval p.2.2
        ∂(qMarkovTripletMeasure q ρ₁ ρ₂) =
      ρ₁ ^ n * ρ₂ ^ k *
        ∫ x, (qHermite q n).eval x * (qHermite q m).eval x * (qHermite q k).eval x
          ∂(qGaussianMeasure q) := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  let φ₃ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
    (2 * Real.cos p.1 / Real.sqrt (1 - q),
     2 * Real.cos p.2.1 / Real.sqrt (1 - q),
     2 * Real.cos p.2.2 / Real.sqrt (1 - q))
  have hφ₃ : Continuous φ₃ := by fun_prop
  have hg_cont : Continuous fun p : ℝ × ℝ × ℝ ↦
      (qHermite q n).eval p.1 * (qHermite q m).eval p.2.1 * (qHermite q k).eval p.2.2 := by
    fun_prop
  have hmap_lhs :
      ∫ p : ℝ × ℝ × ℝ,
          (qHermite q n).eval p.1 * (qHermite q m).eval p.2.1 * (qHermite q k).eval p.2.2
          ∂(qMarkovTripletMeasure q ρ₁ ρ₂) =
        ∫ p : ℝ × ℝ × ℝ,
          (qHermite q n).eval (φ₃ p).1 * (qHermite q m).eval (φ₃ p).2.1 *
            (qHermite q k).eval (φ₃ p).2.2 ∂(qMarkovTripletThetaMeasure q ρ₁ ρ₂) := by
    rw [qMarkovTripletMeasure_def]
    exact integral_map hφ₃.aemeasurable hg_cont.aestronglyMeasurable
  rw [hmap_lhs, qMarkovTripletThetaMeasure_def]
  have hf_meas : Measurable fun p : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_qPoissonKernelTheta hq hρ₁).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).mul
      ((continuous_qPoissonKernelTheta hq hρ₂).comp continuous_snd)).measurable
  have hf_top : ∀ᵐ p ∂((qGaussianThetaMeasure q).prod
      ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q))),
      ENNReal.ofReal (qPoissonKernelTheta q ρ₁ p.1 p.2.1 *
        qPoissonKernelTheta q ρ₂ p.2.1 p.2.2) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
  let c : ℝ := (Real.sqrt (1 - q) ^ n * Real.sqrt (1 - q) ^ m * Real.sqrt (1 - q) ^ k)⁻¹
  have hscale_lhs :
      (fun p : ℝ × ℝ × ℝ ↦
        (ENNReal.ofReal (qPoissonKernelTheta q ρ₁ p.1 p.2.1 *
          qPoissonKernelTheta q ρ₂ p.2.1 p.2.2)).toReal •
          ((qHermite q n).eval (φ₃ p).1 * (qHermite q m).eval (φ₃ p).2.1 *
            (qHermite q k).eval (φ₃ p).2.2)) =
      fun p : ℝ × ℝ × ℝ ↦
        c * ((continuousQHermite q n).eval (Real.cos p.1) *
          (continuousQHermite q m).eval (Real.cos p.2.1) *
          (continuousQHermite q k).eval (Real.cos p.2.2) *
          (qPoissonKernelTheta q ρ₁ p.1 p.2.1 * qPoissonKernelTheta q ρ₂ p.2.1 p.2.2)) := by
    ext p
    rw [ENNReal.toReal_ofReal (mul_pos (qPoissonKernelTheta_pos hq hρ₁ p.1 p.2.1)
      (qPoissonKernelTheta_pos hq hρ₂ p.2.1 p.2.2)).le, smul_eq_mul]
    dsimp only [φ₃, c]
    rw [eval_qHermite_eq_eval_continuousQHermite_div hq1,
      eval_qHermite_eq_eval_continuousQHermite_div hq1,
      eval_qHermite_eq_eval_continuousQHermite_div hq1]
    ring
  rw [hscale_lhs, integral_const_mul,
    integral_continuousQHermite_mul_qMarkovTripletTheta hq hρ₁ hρ₂ n m k]
  let φ : ℝ → ℝ := fun θ ↦ 2 * Real.cos θ / Real.sqrt (1 - q)
  have hφ_cont : Continuous φ := continuous_const.mul Real.continuous_cos |>.div_const _
  have hg1_cont : Continuous fun x : ℝ ↦
      (qHermite q n).eval x * (qHermite q m).eval x * (qHermite q k).eval x := by fun_prop
  have hmap_rhs :
      ∫ x, (qHermite q n).eval x * (qHermite q m).eval x * (qHermite q k).eval x
          ∂(qGaussianMeasure q) =
        ∫ θ, (qHermite q n).eval (φ θ) * (qHermite q m).eval (φ θ) *
          (qHermite q k).eval (φ θ) ∂(qGaussianThetaMeasure q) := by
    rw [qGaussianMeasure_def]
    exact integral_map hφ_cont.aemeasurable hg1_cont.aestronglyMeasurable
  have hscale_rhs :
      (fun θ : ℝ ↦ (qHermite q n).eval (φ θ) * (qHermite q m).eval (φ θ) *
        (qHermite q k).eval (φ θ)) =
      fun θ : ℝ ↦ c * ((continuousQHermite q n).eval (Real.cos θ) *
        (continuousQHermite q m).eval (Real.cos θ) *
        (continuousQHermite q k).eval (Real.cos θ)) := by
    ext θ
    dsimp only [φ, c]
    rw [eval_qHermite_eq_eval_continuousQHermite_div hq1,
      eval_qHermite_eq_eval_continuousQHermite_div hq1,
      eval_qHermite_eq_eval_continuousQHermite_div hq1]
    ring
  rw [hmap_rhs, hscale_rhs, integral_const_mul]
  ring

private lemma eraseIdx_replicate_lt {α : Type*} (k : ℕ) (a : α) {j : ℕ} (hj : j < k) :
    (List.replicate k a).eraseIdx j = List.replicate (k - 1) a := by
  rw [List.eraseIdx_replicate]; simp [hj]

private lemma qWick_replicate_smul (q : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (g : H) (k : ℕ) :
    qWick q (List.replicate k (c • g)) = ((c ^ k : ℝ) : ℂ) • qWick q (List.replicate k g) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hrep : ∀ a : H, List.replicate (k + 1) a = a :: List.replicate k a := fun _ ↦ rfl
      rw [hrep (c • g), hrep g, qWick_cons, qWick_cons, qField_smul, ih k (by omega),
        smul_mul_smul_comm, ← Complex.ofReal_mul, ← pow_succ', smul_sub]
      congr 1
      rw [Finset.smul_sum]
      have hlen : (List.replicate k (c • g)).length = (List.replicate k g).length := by simp
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
      have hj : (j : ℕ) < k := by simpa using j.2
      have hget1 : (List.replicate k (c • g))[j] = c • g := by simp
      have hget2 : (List.replicate k g)[finCongr hlen j] = g := by simp
      have her1 : (List.replicate k (c • g)).eraseIdx j = List.replicate (k - 1) (c • g) :=
        eraseIdx_replicate_lt k (c • g) hj
      have her2 : (List.replicate k g).eraseIdx (finCongr hlen j) = List.replicate (k - 1) g :=
        eraseIdx_replicate_lt k g hj
      rw [hget1, hget2, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        her1, her2, ih (k - 1) (by omega), smul_smul, smul_smul]
      congr 1
      have hidx : ((finCongr hlen j : Fin (List.replicate k g).length) : ℕ) = (j : ℕ) := rfl
      have hpow : (c : ℂ) * ((c : ℂ) * (c : ℂ) ^ (k - 1)) = (c : ℂ) ^ (k + 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k), ← pow_succ']
      rw [hidx]
      push_cast
      rw [show (c : ℂ) ^ (k + 1) = (c : ℂ) * (c : ℂ) ^ k by rw [pow_succ']] at hpow
      linear_combination ((q : ℂ) ^ (j : ℕ) * (⟪g, g⟫_ℝ : ℂ)) * hpow

private lemma hasOrthogonalProjection_span_singleton' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H) :
    (Submodule.span ℝ ({g} : Set H)).HasOrthogonalProjection := by
  have hset : ({g} : Set H) = Set.range (fun _ : Unit ↦ g) := by ext x; simp
  exact hset ▸ PaperLib.ProbabilityTheory.hasOrthogonalProjection_span_range (fun _ : Unit ↦ g)

private lemma integral_finset_sum_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b u hb iht =>
      intro hfu
      simp_rw [Finset.sum_insert hb]
      exact (hfu b (Finset.mem_insert_self b u)).add
        (iht fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a (hsum_int s hf_s), ih hf_s]

private lemma eval_finset_sum_poly' {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha, eval_add, ih]

private lemma sum_mul_sum_mul_sum {R : Type*} [NonUnitalNonAssocSemiring R] {s₁ s₂ s₃ : Finset ℕ}
    (f₁ f₂ f₃ : ℕ → R) :
    (∑ i₁ ∈ s₁, f₁ i₁) * (∑ i₂ ∈ s₂, f₂ i₂) * (∑ i₃ ∈ s₃, f₃ i₃) =
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, f₁ i₁ * f₂ i₂ * f₃ i₃ := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [show f₁ i₁ * ∑ i₂ ∈ s₂, f₂ i₂ = ∑ i₂ ∈ s₂, f₁ i₁ * f₂ i₂ from Finset.mul_sum _ _ _,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.mul_sum _ _ _

/-- **Explicit Markov classical triplet realization**: for `-1 < q < 1` and unit vectors
`f, g, h` satisfying $\langle f, g\rangle = \rho_1$, $\langle g, h\rangle = \rho_2$,
$\langle f, h\rangle = \rho_1 \rho_2$ with $|\rho_1|, |\rho_2| < 1$, the coordinate projections on
`qMarkovTripletMeasure q ρ₁ ρ₂` form a classical version of the ordered triplet
$(X_f, X_g, X_h)$. -/
theorem isClassicalVersionTriplet_qMarkovTripletMeasure {q ρ₁ ρ₂ : ℝ}
    (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hfg : ⟪f, g⟫_ℝ = ρ₁) (hgh : ⟪g, h⟫_ℝ = ρ₂) (hfh : ⟪f, h⟫_ℝ = ρ₁ * ρ₂)
    (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1) :
    have _ : IsProbabilityMeasure (qMarkovTripletMeasure q ρ₁ ρ₂) :=
      isProbabilityMeasure_qMarkovTripletMeasure (abs_lt.mpr ⟨hq1, hq2⟩) hρ₁ hρ₂
    IsClassicalVersionTriplet (q := q) f g h (qMarkovTripletMeasure q ρ₁ ρ₂)
      Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
  intro _
  have hq : |q| < 1 := abs_lt.mpr ⟨hq1, hq2⟩
  rw [isClassicalVersionTriplet_def]
  refine ⟨continuous_fst.measurable, (continuous_fst.comp continuous_snd).measurable,
    (continuous_snd.comp continuous_snd).measurable, fun P₁ P₂ P₃ ↦ ?_⟩
  refine ⟨integrable_of_continuous_qMarkovTripletMeasure hq hρ₁ hρ₂ (by fun_prop), ?_⟩
  let K₁₂ : Submodule ℝ H := Submodule.span ℝ ({f, g} : Set H)
  let _ : K₁₂.HasOrthogonalProjection := hasOrthogonalProjection_span_pair f g
  have hproj_h : (K₁₂.starProjection h : H) = ρ₂ • g := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem f rfl))) fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · rw [hx, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_comm f h, real_inner_comm f g, hfh, hfg]
        ring
      · rw [hx, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_comm g h, real_inner_self_eq_norm_sq, hg, one_pow, mul_one, hgh, sub_self]
    | zero => simp
    | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
  have hbasis : ∀ n m k : ℕ,
      qVacuumExpectation q H
          (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
            Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ)) *
            Polynomial.aeval (qField q h) ((qHermite q k).map (algebraMap ℝ ℂ))) =
        ((∫ p : ℝ × ℝ × ℝ,
            (qHermite q n).eval p.1 * (qHermite q m).eval p.2.1 * (qHermite q k).eval p.2.2
            ∂(qMarkovTripletMeasure q ρ₁ ρ₂) : ℝ) : ℂ) := fun n m k ↦ by
    have hcond_h := isQNoncommCondExp_qWick (H := H) hq1.le hq2 (K := K₁₂) (List.replicate k h)
    rw [qWick_replicate q hh k, List.map_replicate, hproj_h,
      qWick_replicate_smul q ρ₂ g k, qWick_replicate q hg k] at hcond_h
    have hf_mem : Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) ∈
        qGaussianSubCStarAlg q K₁₂ :=
      aeval_map_ofReal_mem_starSubalgebra _
        (qField_mem_qGaussianSubCStarAlg q (Submodule.subset_span (Set.mem_insert f _))) _
    have hg_mem : Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ)) ∈
        qGaussianSubCStarAlg q K₁₂ :=
      aeval_map_ofReal_mem_starSubalgebra _
        (qField_mem_qGaussianSubCStarAlg q (Submodule.subset_span (Set.mem_insert_of_mem f rfl))) _
    have hstep_h := hcond_h.2 _ (mul_mem hf_mem hg_mem) 1 (one_mem _)
    simp only [mul_one, mul_smul_comm, map_smul, smul_eq_mul] at hstep_h
    let _ : (Submodule.span ℝ ({g} : Set H)).HasOrthogonalProjection :=
      hasOrthogonalProjection_span_singleton' g
    have hcond_f := isQNoncommCondExp_aeval_qHermite (H := H) hq1.le hq2 hg hf n
    have hg_m_mem : Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ)) ∈
        qGaussianSubCStarAlg q (Submodule.span ℝ ({g} : Set H)) :=
      aeval_map_ofReal_mem_starSubalgebra _
        (qField_mem_qGaussianSubCStarAlg q (Submodule.mem_span_singleton_self g)) _
    have hg_k_mem : Polynomial.aeval (qField q g) ((qHermite q k).map (algebraMap ℝ ℂ)) ∈
        qGaussianSubCStarAlg q (Submodule.span ℝ ({g} : Set H)) :=
      aeval_map_ofReal_mem_starSubalgebra _
        (qField_mem_qGaussianSubCStarAlg q (Submodule.mem_span_singleton_self g)) _
    have hstep_f := hcond_f.2 1 (one_mem _) _ (mul_mem hg_m_mem hg_k_mem)
    simp only [one_mul, smul_mul_assoc, map_smul, smul_eq_mul] at hstep_f
    rw [real_inner_comm f g, hfg] at hstep_f
    rw [hstep_h, mul_assoc (Polynomial.aeval (qField q f) _), hstep_f]
    have hprod_poly :
        Polynomial.aeval (qField q g) ((qHermite q n).map (algebraMap ℝ ℂ)) *
          (Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ)) *
            Polynomial.aeval (qField q g) ((qHermite q k).map (algebraMap ℝ ℂ))) =
        Polynomial.aeval (qField q g)
          (((qHermite q n * qHermite q m * qHermite q k)).map (algebraMap ℝ ℂ)) := by
      simp only [Polynomial.map_mul, map_mul, mul_assoc]
    rw [hprod_poly, qVacuumExpectation_aeval_eq_integral hq hg,
      integral_qHermite_mul_qMarkovTripletMeasure hq hρ₁ hρ₂ n m k]
    simp only [eval_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  obtain ⟨c₁, hc₁⟩ := exists_eq_sum_qHermite q P₁
  obtain ⟨c₂, hc₂⟩ := exists_eq_sum_qHermite q P₂
  obtain ⟨c₃, hc₃⟩ := exists_eq_sum_qHermite q P₃
  have hC_map : ∀ (r : ℝ) (R : ℝ[X]),
      (C r * R).map (algebraMap ℝ ℂ) = (r : ℂ) • R.map (algebraMap ℝ ℂ) := fun r R ↦ by
    ext j; simp
  have hint_eq :
      (∫ p : ℝ × ℝ × ℝ, P₁.eval p.1 * P₂.eval p.2.1 * P₃.eval p.2.2
          ∂(qMarkovTripletMeasure q ρ₁ ρ₂)) =
        ∑ i₁ ∈ Finset.range (P₁.natDegree + 1), ∑ i₂ ∈ Finset.range (P₂.natDegree + 1),
          ∑ i₃ ∈ Finset.range (P₃.natDegree + 1), c₁ i₁ * c₂ i₂ * c₃ i₃ *
            ∫ p : ℝ × ℝ × ℝ,
              (qHermite q i₁).eval p.1 * (qHermite q i₂).eval p.2.1 * (qHermite q i₃).eval p.2.2
              ∂(qMarkovTripletMeasure q ρ₁ ρ₂) := by
    have hpt : (fun p : ℝ × ℝ × ℝ ↦ P₁.eval p.1 * P₂.eval p.2.1 * P₃.eval p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ ∑ i₁ ∈ Finset.range (P₁.natDegree + 1),
          ∑ i₂ ∈ Finset.range (P₂.natDegree + 1), ∑ i₃ ∈ Finset.range (P₃.natDegree + 1),
            c₁ i₁ * c₂ i₂ * c₃ i₃ * ((qHermite q i₁).eval p.1 *
              (qHermite q i₂).eval p.2.1 * (qHermite q i₃).eval p.2.2) := by
      ext p
      conv_lhs => rw [hc₁, hc₂, hc₃]
      simp only [eval_finset_sum_poly', eval_mul, eval_C]
      rw [sum_mul_sum_mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun i₃ _ ↦ by ring
    rw [hpt, integral_finset_sum_integrable _ _ _ fun i₁ _ ↦
      integrable_of_continuous_qMarkovTripletMeasure hq hρ₁ hρ₂ (by fun_prop)]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finset_sum_integrable _ _ _ fun i₂ _ ↦
      integrable_of_continuous_qMarkovTripletMeasure hq hρ₁ hρ₂ (by fun_prop)]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [integral_finset_sum_integrable _ _ _ fun i₃ _ ↦
      integrable_of_continuous_qMarkovTripletMeasure hq hρ₁ hρ₂ (by fun_prop)]
    refine Finset.sum_congr rfl fun i₃ _ ↦ integral_const_mul _ _
  conv_lhs => rw [hc₁, hc₂, hc₃]
  rw [Polynomial.map_sum, Polynomial.map_sum, Polynomial.map_sum, map_sum, map_sum, map_sum,
    sum_mul_sum_mul_sum, map_sum]
  rw [hint_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [hC_map, hC_map, hC_map, map_smul, map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm,
    map_smul, hbasis i₁ i₂ i₃, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    smul_eq_mul]

end MarkovTripletMeasure

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness** for Theorem `\lbl{q-reg classic}` and Section 4:
for every `-1 < q < 1`, there exist unit vectors `f, g, h : EuclideanSpace ℝ (Fin 3)` with `f, h`
linearly independent, `⟪f, g⟫ = 1 / 2`, `⟪g, h⟫ = 1 / 2`, `⟪f, h⟫ = 1 / 4`, and a probability
measure `μ` on `ℝ × ℝ × ℝ` realizing `(f, g, h)` as an ordered classical version triplet. -/
theorem exists_classicalVersionTriplet_nonvacuous {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) :
    ∃ (f g h : EuclideanSpace ℝ (Fin 3)) (μ : Measure (ℝ × ℝ × ℝ)),
      IsProbabilityMeasure μ ∧
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖h‖ = 1 ∧ LinearIndependent ℝ ![f, h] ∧
      ⟪f, g⟫_ℝ = 1 / 2 ∧ ⟪g, h⟫_ℝ = 1 / 2 ∧ ⟪f, h⟫_ℝ = 1 / 4 ∧
      IsClassicalVersionTriplet (q := q) f g h μ
        Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
  let f : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0]
  let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, Real.sqrt 3 / 2]
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪u, v⟫_ℝ = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm, add_assoc]
  have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin 3),
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner v v]
      linarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact hpos
    · linarith [norm_nonneg v]
  have hf : ‖f‖ = 1 := hnorm_eq f (by
    dsimp only [f]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num)
  have hg : ‖g‖ = 1 := hnorm_eq g (by dsimp only [g]; norm_num)
  have hh : ‖h‖ = 1 := hnorm_eq h (by
    dsimp only [h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num)
  have hfg : ⟪f, g⟫_ℝ = 1 / 2 := by rw [hinner]; dsimp only [f, g]; norm_num
  have hgh : ⟪g, h⟫_ℝ = 1 / 2 := by rw [hinner]; dsimp only [g, h]; norm_num
  have hfh : ⟪f, h⟫_ℝ = 1 / 4 := by rw [hinner]; dsimp only [f, h]; norm_num
  have hli : LinearIndependent ℝ ![f, h] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • f + c 1 • h = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 0 * (Real.sqrt 3 / 2) = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsum
      simpa [f, h] using h0
    have hc2 : c 1 * (Real.sqrt 3 / 2) = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum
      simpa [f, h] using h0
    have hs3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have h0 : c 0 = 0 := (mul_eq_zero.mp hc1).resolve_right hs3
    have h1 : c 1 = 0 := (mul_eq_zero.mp hc2).resolve_right hs3
    intro i; fin_cases i <;> assumption
  have _ : IsProbabilityMeasure (qMarkovTripletMeasure q (1 / 2) (1 / 2)) :=
    isProbabilityMeasure_qMarkovTripletMeasure (abs_lt.mpr ⟨hq1, hq2⟩) (by norm_num) (by norm_num)
  have hcv := isClassicalVersionTriplet_qMarkovTripletMeasure hq1 hq2 hf hg hh hfg hgh
    (by rw [hfh]; norm_num) (by norm_num) (by norm_num)
  exact ⟨f, g, h, qMarkovTripletMeasure q (1 / 2) (1 / 2), inferInstance,
    hf, hg, hh, hli, hfg, hgh, hfh, hcv⟩

end NonVacuity

end Papers.arxiv_math_0009023
