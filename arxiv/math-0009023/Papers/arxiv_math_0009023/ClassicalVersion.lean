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

public import PaperLib.Probability.FreeProbability.QGaussian.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Papers.arxiv_math_0009023.NoncommRegression

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Classical Versions of $q$-Gaussian Processes and Moment Determinacy

Formalization of Section 3 (Definition `\lbl{CV-def}` and ordered triplet classical versions) of
Włodzimierz Bryc, *Classical Versions of $q$-Gaussian Processes: Conditional Moments and Bell's
Inequality*, Comm. Math. Phys. 219 (2001), pp. 259–270 (`arXiv:math/0009023`), under standard
Lean axioms, together with the measure-theoretic tools connecting noncommutative polynomial
moments to classical conditional expectations and bivariate $q$-Gaussian distributions.

## Main declarations

* `Papers.arxiv_math_0009023.IsClassicalVersion`: classical version of a noncommutative
  $q$-Gaussian process indexed by a preordered set `T` (Definition `\lbl{CV-def}`,
  Eq. `\lbl{C-ver}`).
* `Papers.arxiv_math_0009023.IsClassicalVersionTriplet`: classical version of an ordered
  $q$-Gaussian triplet $(X_f, X_g, X_h)$ (Section 3).
* `Papers.arxiv_math_0009023.ae_abs_le_of_qGaussian_moments` and
  `Papers.arxiv_math_0009023.ae_sq_eq_one_of_fermionic_moments`: automatic almost-sure support
  bounds derived directly from polynomial moments (`|X| ≤ 2‖f‖ / √(1 - q)` for `-1 < q < 1` and
  `X^2 = 1` for `q = -1`, `‖f‖ = 1`).
* `Papers.arxiv_math_0009023.measure_eq_of_forall_poly_prod_integral_eq`: moment determinacy for
  finite Borel measures supported on a compact cube `[-M, M]^k`.
* `Papers.arxiv_math_0009023.ae_eq_condExp_of_forall_poly_prod_integral_eq` and
  `Papers.arxiv_math_0009023.ae_eq_condExp_pair_of_forall_poly_integral_eq`: conditional
  expectation identification from polynomial test functions for a.e.-bounded random vectors.
* `Papers.arxiv_math_0009023.map_pair_eq_qBivariateMeasure`: for `-1 < q < 1` and linearly
  independent unit vectors `f, h`, the joint distribution of `(X, Z)` in any classical version
  `(X, Y, Z)` of `(X_f, X_g, X_h)` equals `qBivariateMeasure q ⟪f, h⟫_ℝ`.

## Source correspondence

* `main.tex`:
  * Section 3, Definition `\lbl{CV-def}` (lines 433–443) and triplet definition (lines 447–452).
  * Section 4, joint bivariate distribution of `(X, Z)` (lines 835–844).
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace Polynomial

/-! ### Section 3: Definition of Classical Versions -/

section Definitions

/-- A **classical version** of the noncommutative $q$-Gaussian process $\{X_{h(t)} : t \in T\}$
indexed by a preordered set `T` (Bryc 2001, Definition `\lbl{CV-def}`, Eq. `\lbl{C-ver}`) is a
family of measurable real-valued random variables `X : T → Ω → ℝ` on a classical probability space
`(Ω, μ)` such that for every finite strictly increasing tuple $t_1 < \dots < t_k$ and real
polynomials $P_1, \dots, P_k$, the product $\prod_i P_i(\tilde X(t_i))$ is integrable and satisfies
$$\mathbb{E}\bigl(P_1(X_{h(t_1)}) \cdots P_k(X_{h(t_k)})\bigr) =
  E\bigl(P_1(\tilde X(t_1)) \cdots P_k(\tilde X(t_k))\bigr).$$ -/
def IsClassicalVersion {q : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Type*} [Preorder T] (h : T → H)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : T → Ω → ℝ) : Prop :=
  (∀ t : T, Measurable (X t)) ∧
  (∀ (k : ℕ) (ts : Fin k → T), StrictMono ts → ∀ P : Fin k → ℝ[X],
    Integrable (fun ω ↦ ∏ i : Fin k, (P i).eval (X (ts i) ω)) μ ∧
    qVacuumExpectation q H
        (List.ofFn fun i : Fin k ↦
          Polynomial.aeval (qField q (h (ts i))) ((P i).map (algebraMap ℝ ℂ))).prod =
      ((∫ ω, ∏ i : Fin k, (P i).eval (X (ts i) ω) ∂μ : ℝ) : ℂ))

/-- Definitional characterization of `IsClassicalVersion`. -/
theorem isClassicalVersion_def {q : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Type*} [Preorder T] (h : T → H)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : T → Ω → ℝ) :
    IsClassicalVersion (q := q) h μ X ↔
      (∀ t : T, Measurable (X t)) ∧
      (∀ (k : ℕ) (ts : Fin k → T), StrictMono ts → ∀ P : Fin k → ℝ[X],
        Integrable (fun ω ↦ ∏ i : Fin k, (P i).eval (X (ts i) ω)) μ ∧
        qVacuumExpectation q H
            (List.ofFn fun i : Fin k ↦
              Polynomial.aeval (qField q (h (ts i))) ((P i).map (algebraMap ℝ ℂ))).prod =
          ((∫ ω, ∏ i : Fin k, (P i).eval (X (ts i) ω) ∂μ : ℝ) : ℂ)) := by
  rfl

/-- A **classical version of an ordered $q$-Gaussian triplet** $(X_f, X_g, X_h)$
(Bryc 2001, Section 3) is a triple of measurable real-valued random variables `(X, Y, Z)` on a
classical probability space `(Ω, μ)` matching all ordered triple polynomial moments:
$$\mathbb{E}\bigl(P_1(X_f)\, P_2(X_g)\, P_3(X_h)\bigr) =
  E\bigl(P_1(\tilde X)\, P_2(\tilde Y)\, P_3(\tilde Z)\bigr).$$ -/
def IsClassicalVersionTriplet {q : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y Z : Ω → ℝ) : Prop :=
  Measurable X ∧ Measurable Y ∧ Measurable Z ∧
  (∀ P₁ P₂ P₃ : ℝ[X],
    Integrable (fun ω ↦ P₁.eval (X ω) * P₂.eval (Y ω) * P₃.eval (Z ω)) μ ∧
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) (P₁.map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField q g) (P₂.map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField q h) (P₃.map (algebraMap ℝ ℂ))) =
      ((∫ ω, P₁.eval (X ω) * P₂.eval (Y ω) * P₃.eval (Z ω) ∂μ : ℝ) : ℂ))

/-- Definitional characterization of `IsClassicalVersionTriplet`. -/
theorem isClassicalVersionTriplet_def {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g h : H) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y Z : Ω → ℝ) :
    IsClassicalVersionTriplet (q := q) f g h μ X Y Z ↔
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      (∀ P₁ P₂ P₃ : ℝ[X],
        Integrable (fun ω ↦ P₁.eval (X ω) * P₂.eval (Y ω) * P₃.eval (Z ω)) μ ∧
        qVacuumExpectation q H
            (Polynomial.aeval (qField q f) (P₁.map (algebraMap ℝ ℂ)) *
              Polynomial.aeval (qField q g) (P₂.map (algebraMap ℝ ℂ)) *
              Polynomial.aeval (qField q h) (P₃.map (algebraMap ℝ ℂ))) =
          ((∫ ω, P₁.eval (X ω) * P₂.eval (Y ω) * P₃.eval (Z ω) ∂μ : ℝ) : ℂ)) := by
  rfl

/-- Any three strictly ordered times $t_1 < t_2 < t_3$ in a classical version of a $q$-Gaussian
process yield a classical version of the ordered triplet $(X_{h(t_1)}, X_{h(t_2)}, X_{h(t_3)})$. -/
theorem IsClassicalVersion.triplet {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Type*} [Preorder T] {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {t₁ t₂ t₃ : T} (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    IsClassicalVersionTriplet (q := q) (h t₁) (h t₂) (h t₃) μ (X t₁) (X t₂) (X t₃) := by
  rw [isClassicalVersion_def] at hcv
  rw [isClassicalVersionTriplet_def]
  refine ⟨hcv.1 t₁, hcv.1 t₂, hcv.1 t₃, fun P₁ P₂ P₃ ↦ ?_⟩
  have hmono : StrictMono ![t₁, t₂, t₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [h12.trans h23]
  have hspec := hcv.2 3 ![t₁, t₂, t₃] hmono ![P₁, P₂, P₃]
  simpa [Fin.prod_univ_three, List.ofFn_succ, mul_assoc] using hspec

end Definitions

/-! ### Support Bounds from $q$-Gaussian Moments -/

section SupportBounds

private lemma qField_pow_scale {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H} (hf0 : f ≠ 0) (n : ℕ) :
    qField q f ^ n = ((‖f‖ ^ n : ℝ) : ℂ) • qField q (‖f‖⁻¹ • f) ^ n := by
  have hfn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
  have hf_eq : f = ‖f‖ • (‖f‖⁻¹ • f) := by rw [smul_smul, mul_inv_cancel₀ hfn, one_smul]
  conv_lhs => rw [hf_eq]
  rw [qField_smul, smul_pow, Complex.ofReal_pow]

/-- **Automatic almost-sure boundedness** for any real random variable matching the univariate
polynomial moments of $X_f$ when `-1 < q < 1`:
`∀ᵐ ω ∂μ, |X ω| ≤ 2 * ‖f‖ / √(1 - q)`. -/
theorem ae_abs_le_of_qGaussian_moments {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ}
    (hmom : ∀ P : ℝ[X], Integrable (fun ω ↦ P.eval (X ω)) μ ∧
      qVacuumExpectation q H (Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ))) =
        ((∫ ω, P.eval (X ω) ∂μ : ℝ) : ℂ)) :
    ∀ᵐ ω ∂μ, |X ω| ≤ 2 * ‖f‖ / Real.sqrt (1 - q) := by
  have hq_abs : |q| < 1 := abs_lt.mpr ⟨hq1, hq2⟩
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq2)
  by_cases hf0 : f = 0
  · subst hf0
    have h2 := hmom (Polynomial.X ^ 2)
    have h0_eq : (∫ ω, (X ω) ^ 2 ∂μ) = 0 := by
      have hspec := h2.2
      simp only [Polynomial.map_pow, Polynomial.map_X, map_pow, Polynomial.aeval_X,
        qField_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero,
        eval_pow, eval_X] at hspec
      exact Complex.ofReal_injective hspec.symm
    have h2_int : Integrable (fun ω ↦ (X ω) ^ 2) μ :=
      h2.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_pow, eval_X])
    have hae_sq : (fun ω ↦ (X ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X ω)) h2_int).mp h0_eq
    filter_upwards [hae_sq] with ω hω
    have hx0 : X ω = 0 := sq_eq_zero_iff.mp hω
    simp [hx0]
  · set M : ℝ := 2 * ‖f‖ / Real.sqrt (1 - q)
    have hM_pos : 0 < M := div_pos (mul_pos two_pos (norm_pos_iff.mpr hf0)) hs_pos
    set u : H := ‖f‖⁻¹ • f
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf0)
    have hpow_le : ∀ n : ℕ, ∫ ω, (X ω) ^ (2 * n) ∂μ ≤ M ^ (2 * n) := fun n ↦ by
      have hspec := (hmom (Polynomial.X ^ (2 * n))).2
      have hscale : Polynomial.aeval (qField q f)
            ((Polynomial.X ^ (2 * n) : ℝ[X]).map (algebraMap ℝ ℂ)) =
          ((‖f‖ ^ (2 * n) : ℝ) : ℂ) •
            Polynomial.aeval (qField q u)
              ((Polynomial.X ^ (2 * n) : ℝ[X]).map (algebraMap ℝ ℂ)) := by
        simp only [Polynomial.map_pow, Polynomial.map_X, map_pow, Polynomial.aeval_X]
        exact qField_pow_scale hf0 (2 * n)
      rw [hscale, map_smul, qVacuumExpectation_aeval_eq_integral hq_abs hu, smul_eq_mul,
        ← Complex.ofReal_mul] at hspec
      have hint_eq : ∫ ω, (X ω) ^ (2 * n) ∂μ =
          ‖f‖ ^ (2 * n) * ∫ x, x ^ (2 * n) ∂(qGaussianMeasure q) := by
        have h1 := Complex.ofReal_injective hspec.symm
        simpa only [eval_pow, eval_X] using h1
      rw [hint_eq]
      have _ : IsProbabilityMeasure (qGaussianMeasure q) :=
        isProbabilityMeasure_qGaussianMeasure hq_abs
      have hle_nu : ∫ x, x ^ (2 * n) ∂(qGaussianMeasure q) ≤
          (2 / Real.sqrt (1 - q)) ^ (2 * n) := by
        have hae_le : ∀ᵐ x ∂(qGaussianMeasure q),
            x ^ (2 * n) ≤ (2 / Real.sqrt (1 - q)) ^ (2 * n) := by
          rw [ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) (qGaussianMeasure_compl_Icc_eq_zero hq_abs)
          simp only [Set.mem_ofPred_eq, not_le] at hx
          intro hxI
          have habs : |x| ≤ 2 / Real.sqrt (1 - q) :=
            abs_le.mpr ⟨by rw [← neg_div]; exact hxI.1, hxI.2⟩
          have hpow : x ^ (2 * n) ≤ (2 / Real.sqrt (1 - q)) ^ (2 * n) := by
            calc
              x ^ (2 * n) = (x ^ 2) ^ n := by rw [pow_mul]
              _ = (|x| ^ 2) ^ n := by rw [sq_abs]
              _ = |x| ^ (2 * n) := by rw [← pow_mul]
              _ ≤ (2 / Real.sqrt (1 - q)) ^ (2 * n) :=
                pow_le_pow_left₀ (abs_nonneg x) habs (2 * n)
          exact not_lt_of_ge hpow hx
        have hint_x : Integrable (fun x : ℝ ↦ x ^ (2 * n)) (qGaussianMeasure q) :=
          integrable_of_continuous_qGaussianMeasure hq_abs (continuous_pow (2 * n))
        calc
          ∫ x, x ^ (2 * n) ∂(qGaussianMeasure q)
            ≤ ∫ _x, (2 / Real.sqrt (1 - q)) ^ (2 * n) ∂(qGaussianMeasure q) :=
              integral_mono_ae hint_x (integrable_const _) hae_le
          _ = (2 / Real.sqrt (1 - q)) ^ (2 * n) := by simp
      calc
        ‖f‖ ^ (2 * n) * ∫ x, x ^ (2 * n) ∂(qGaussianMeasure q)
          ≤ ‖f‖ ^ (2 * n) * (2 / Real.sqrt (1 - q)) ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hle_nu (pow_nonneg (norm_nonneg f) _)
        _ = M ^ (2 * n) := by
            rw [← mul_pow]; congr 1; simp only [M]; ring
    have hnull_eps : ∀ ε : ℝ, 0 < ε → μ {ω | M + ε ≤ |X ω|} = 0 := fun ε hε ↦ by
      have hpos : 0 < M + ε := add_pos hM_pos hε
      have hratio_lt : M / (M + ε) < 1 := (div_lt_one hpos).mpr (by linarith)
      have hratio_nn : 0 ≤ M / (M + ε) := div_nonneg hM_pos.le hpos.le
      have hle_pow : ∀ n : ℕ,
          (μ {ω | M + ε ≤ |X ω|}).toReal ≤ (M / (M + ε)) ^ (2 * n) := fun n ↦ by
        have hint_2n : Integrable (fun ω ↦ (X ω) ^ (2 * n)) μ :=
          (hmom (Polynomial.X ^ (2 * n))).1.congr
            (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_pow, eval_X])
        have hsub : {ω | M + ε ≤ |X ω|} ⊆ {ω | (M + ε) ^ (2 * n) ≤ (X ω) ^ (2 * n)} := by
          intro ω hω
          change (M + ε) ^ (2 * n) ≤ (X ω) ^ (2 * n)
          calc
            (M + ε) ^ (2 * n) ≤ |X ω| ^ (2 * n) := pow_le_pow_left₀ hpos.le hω (2 * n)
            _ = (|X ω| ^ 2) ^ n := by rw [pow_mul]
            _ = ((X ω) ^ 2) ^ n := by rw [sq_abs]
            _ = (X ω) ^ (2 * n) := by rw [← pow_mul]
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg (X ω)) n)
          hint_2n ((M + ε) ^ (2 * n))
        have hmeas_le : (μ {ω | M + ε ≤ |X ω|}).toReal ≤
            (μ {ω | (M + ε) ^ (2 * n) ≤ (X ω) ^ (2 * n)}).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        have h1 : (M + ε) ^ (2 * n) * (μ {ω | M + ε ≤ |X ω|}).toReal ≤ M ^ (2 * n) :=
          calc
            (M + ε) ^ (2 * n) * (μ {ω | M + ε ≤ |X ω|}).toReal
              ≤ (M + ε) ^ (2 * n) *
                  (μ {ω | (M + ε) ^ (2 * n) ≤ (X ω) ^ (2 * n)}).toReal :=
                mul_le_mul_of_nonneg_left hmeas_le (pow_nonneg hpos.le _)
            _ = (M + ε) ^ (2 * n) * μ.real {ω | (M + ε) ^ (2 * n) ≤ (X ω) ^ (2 * n)} := rfl
            _ ≤ ∫ ω, (X ω) ^ (2 * n) ∂μ := hmarkov
            _ ≤ M ^ (2 * n) := hpow_le n
        rw [div_pow, le_div_iff₀ (pow_pos hpos _)]
        linarith
      have hsq_lt : (M / (M + ε)) ^ 2 < 1 := by nlinarith
      have htend : Filter.Tendsto (fun n : ℕ ↦ (M / (M + ε)) ^ (2 * n)) Filter.atTop (nhds 0) := by
        simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (M / (M + ε))) hsq_lt
      have htoReal_le : (μ {ω | M + ε ≤ |X ω|}).toReal ≤ 0 :=
        ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)
      have htoReal_eq : (μ {ω | M + ε ≤ |X ω|}).toReal = 0 :=
        le_antisymm htoReal_le ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_eq |>.resolve_right (measure_ne_top μ _)
    have hgt_zero : μ {ω | M < |X ω|} = 0 := by
      have hsub : {ω | M < |X ω|} ⊆ ⋃ k : ℕ, {ω | M + (1 / ((k : ℝ) + 1)) ≤ |X ω|} := by
        intro ω hω
        have hlt : M < |X ω| := hω
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        change M + 1 / ((k : ℝ) + 1) ≤ |X ω|
        linarith
      exact measure_mono_null hsub
        (measure_iUnion_null fun k ↦ hnull_eps _ (by positivity))
    rw [ae_iff]
    simpa [not_le] using hgt_zero

/-- **Fermionic $\pm 1$-valuedness** (`q = -1`, `‖f‖ = 1`): any real random variable matching the
univariate polynomial moments of `qField (-1) f` satisfies `X ω ^ 2 = 1` almost surely. -/
theorem ae_sq_eq_one_of_fermionic_moments {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H} (hf : ‖f‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ}
    (hmom : ∀ P : ℝ[X], Integrable (fun ω ↦ P.eval (X ω)) μ ∧
      qVacuumExpectation (-1) H (Polynomial.aeval (qField (-1) f) (P.map (algebraMap ℝ ℂ))) =
        ((∫ ω, P.eval (X ω) ∂μ : ℝ) : ℂ)) :
    ∀ᵐ ω ∂μ, X ω ^ 2 = 1 := by
  let P : ℝ[X] := (Polynomial.X ^ 2 - 1) ^ 2
  have hP := hmom P
  have hH2 : qHermite (-1 : ℝ) 2 = Polynomial.X ^ 2 - 1 := by
    rw [qHermite_add_two, qHermite_one, qHermite_zero, QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    simp [sq]
  have hvac : qVacuumExpectation (-1) H
      (Polynomial.aeval (qField (-1) f) (P.map (algebraMap ℝ ℂ))) = 0 := by
    have hP_eq : Polynomial.aeval (qField (-1) f) (P.map (algebraMap ℝ ℂ)) =
        Polynomial.aeval (qField (-1) f) ((qHermite (-1 : ℝ) 2).map (algebraMap ℝ ℂ)) ^ 2 := by
      simp [P, hH2]
    rw [hP_eq, qVacuumExpectation_aeval_qHermite_sq (le_rfl) (by norm_num) hf 2]
    simp [QAnalogue.qFactorial_succ, QAnalogue.qInt_succ]
  have hint_zero : ∫ ω, (X ω ^ 2 - 1) ^ 2 ∂μ = 0 := by
    have hEq := hP.2
    rw [hvac] at hEq
    have hreal := Complex.ofReal_injective hEq.symm
    simpa only [P, eval_pow, eval_sub, eval_X, eval_one] using hreal
  have hint_int : Integrable (fun ω ↦ (X ω ^ 2 - 1) ^ 2) μ :=
    hP.1.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp only [P, eval_pow, eval_sub, eval_X, eval_one])
  have hae : (fun ω ↦ (X ω ^ 2 - 1) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hint_int).mp hint_zero
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- First coordinate of a classical version triplet is a.e. bounded by `2‖f‖ / √(1 - q)`. -/
theorem IsClassicalVersionTriplet.ae_abs_le_fst {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g h : H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    ∀ᵐ ω ∂μ, |X ω| ≤ 2 * ‖f‖ / Real.sqrt (1 - q) :=
  ae_abs_le_of_qGaussian_moments hq1 hq2 f fun P ↦ by
    rw [isClassicalVersionTriplet_def] at hcv
    simpa using hcv.2.2.2 P 1 1

/-- Second coordinate of a classical version triplet is a.e. bounded by `2‖g‖ / √(1 - q)`. -/
theorem IsClassicalVersionTriplet.ae_abs_le_snd {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g h : H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    ∀ᵐ ω ∂μ, |Y ω| ≤ 2 * ‖g‖ / Real.sqrt (1 - q) :=
  ae_abs_le_of_qGaussian_moments hq1 hq2 g fun P ↦ by
    rw [isClassicalVersionTriplet_def] at hcv
    simpa using hcv.2.2.2 1 P 1

/-- Third coordinate of a classical version triplet is a.e. bounded by `2‖h‖ / √(1 - q)`. -/
theorem IsClassicalVersionTriplet.ae_abs_le_thd {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g h : H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    ∀ᵐ ω ∂μ, |Z ω| ≤ 2 * ‖h‖ / Real.sqrt (1 - q) :=
  ae_abs_le_of_qGaussian_moments hq1 hq2 h fun P ↦ by
    rw [isClassicalVersionTriplet_def] at hcv
    simpa using hcv.2.2.2 1 1 P

/-- Every marginal `X t` of a classical version of a $q$-Gaussian process (`-1 < q < 1`) is a.e.
bounded by `2‖h t‖ / √(1 - q)`. -/
theorem IsClassicalVersion.ae_abs_le {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Type*} [Preorder T] {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X) (t : T) :
    ∀ᵐ ω ∂μ, |X t ω| ≤ 2 * ‖h t‖ / Real.sqrt (1 - q) :=
  ae_abs_le_of_qGaussian_moments hq1 hq2 (h t) fun P ↦ by
    rw [isClassicalVersion_def] at hcv
    have hmono : StrictMono (fun _ : Fin 1 ↦ t) := fun i j hij ↦ by omega
    simpa [Fin.prod_univ_one, List.ofFn_succ] using hcv.2 1 (fun _ ↦ t) hmono (fun _ ↦ P)

end SupportBounds

/-! ### Moment Determinacy and Conditional Expectation Identification -/

section MomentDeterminacy

private lemma integral_eq_of_poly_prod_on_compact_cube {k : ℕ} {M : ℝ}
    {ν₁ ν₂ : Measure (Fin k → ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hK₁ : ν₁ (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M)ᶜ = 0)
    (hK₂ : ν₂ (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M)ᶜ = 0)
    (hpoly : ∀ P : Fin k → ℝ[X],
      ∫ x, ∏ i : Fin k, (P i).eval (x i) ∂ν₁ = ∫ x, ∏ i : Fin k, (P i).eval (x i) ∂ν₂)
    (f : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
    ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂ := by
  classical
  let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let S : Set C(K, ℝ) :=
    {g : C(K, ℝ) | ∃ P : Fin k → ℝ[X], ∀ x : K, g x = ∏ i : Fin k, (P i).eval (x.1 i)}
  have hS_one : (1 : C(K, ℝ)) ∈ S := ⟨fun _ ↦ 1, fun _ ↦ by simp⟩
  have hS_mul : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ * g₂ ∈ S := by
    rintro g₁ ⟨P₁, hP₁⟩ g₂ ⟨P₂, hP₂⟩
    refine ⟨fun i ↦ P₁ i * P₂ i, fun x ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, hP₁ x, hP₂ x, eval_mul, Finset.prod_mul_distrib]
  let A_mod : Submodule ℝ C(K, ℝ) := Submodule.span ℝ S
  have hA_mul : ∀ a ∈ A_mod, ∀ b ∈ A_mod, a * b ∈ A_mod := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (hS_mul x hx y hy)
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := A_mod
      mul_mem' := fun {a b} ha hb ↦ hA_mul a ha b hb
      one_mem' := Submodule.subset_span hS_one
      add_mem' := fun {a b} ha hb ↦ A_mod.add_mem ha hb
      zero_mem' := A_mod.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact A_mod.smul_mem r (Submodule.subset_span hS_one) }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i : Fin k, x.1 i ≠ y.1 i := Function.ne_iff.mp hne
    let coord : C(K, ℝ) := ⟨fun z : K ↦ z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
    refine ⟨coord, ⟨coord, Submodule.subset_span ?_, rfl⟩, hi⟩
    refine ⟨fun j ↦ if j = i then Polynomial.X else 1, fun z ↦ ?_⟩
    simp only [coord, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let extK : C(K, ℝ) → (Fin k → ℝ) → ℝ := fun g x ↦
    if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hext_int : ∀ (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν] (g : C(K, ℝ)),
      Integrable (extK g) ν := fun ν _ g ↦ by
    have hbound : ∀ x, ‖extK g x‖ ≤ ‖g‖ := fun x ↦ by
      dsimp only [extK]
      split_ifs with hx
      · exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩
      · simp
    have hmeas : Measurable (extK g) := by
      refine measurable_of_isOpen fun U hU ↦ ?_
      have hpre : extK g ⁻¹' U =
          (Subtype.val '' (g ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then Kᶜ else ∅) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
        by_cases hx : x ∈ K
        · simp only [extK, hx, ↓reduceDIte]
          constructor
          · intro h; left; exact ⟨⟨x, hx⟩, h, rfl⟩
          · rintro (⟨⟨y, hy⟩, hyU, hyx⟩ | h0)
            · subst hyx; exact hyU
            · split_ifs at h0 with h0'
              · exact absurd hx h0
              · exact False.elim h0
        · simp only [extK, hx, ↓reduceDIte]
          constructor
          · intro h0; right; simp [h0, hx]
          · rintro (⟨⟨y, hy⟩, _, rfl⟩ | h0)
            · exact absurd hy hx
            · split_ifs at h0 with h0'
              · exact h0'
              · exact False.elim h0
      rw [hpre]
      refine MeasurableSet.union ?_ (by split_ifs <;> simp [hK_meas])
      have hopen_sub : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
      obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen_sub
      have himg : Subtype.val '' (g ⁻¹' U) = V ∩ K := by
        rw [← hVeq]
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
        exact ⟨fun ⟨y, hyK, hyV, hyx⟩ ↦ hyx ▸ ⟨hyV, hyK⟩, fun ⟨hxV, hxK⟩ ↦ ⟨x, hxK, hxV, rfl⟩⟩
      rw [himg]
      exact hVopen.measurableSet.inter hK_meas
    exact Integrable.of_bound hmeas.aestronglyMeasurable ‖g‖ (Filter.Eventually.of_forall hbound)
  have hA_eq : ∀ g ∈ A, ∫ x, extK g x ∂ν₁ = ∫ x, extK g x ∂ν₂ := by
    intro g hg
    change g ∈ A_mod at hg
    induction hg using Submodule.span_induction with
    | mem g' hg' =>
      rcases hg' with ⟨P, hP⟩
      have hae₁ : extK g' =ᵐ[ν₁] fun x ↦ ∏ i : Fin k, (P i).eval (x i) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hK₁
        intro hxK
        have hxK' : x ∈ K := hxK
        exact hx (by simp only [extK, hxK', ↓reduceDIte, hP ⟨x, hxK'⟩])
      have hae₂ : extK g' =ᵐ[ν₂] fun x ↦ ∏ i : Fin k, (P i).eval (x i) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hK₂
        intro hxK
        have hxK' : x ∈ K := hxK
        exact hx (by simp only [extK, hxK', ↓reduceDIte, hP ⟨x, hxK'⟩])
      rw [integral_congr_ae hae₁, integral_congr_ae hae₂]
      exact hpoly P
    | zero =>
      have h0 : extK 0 = 0 := by ext x; simp [extK]
      simp [h0]
    | add a b _ _ ha hb =>
      have hadd : extK (a + b) = fun x ↦ extK a x + extK b x := by
        ext x; dsimp only [extK]; split_ifs <;> simp
      rw [hadd, integral_add (hext_int ν₁ a) (hext_int ν₁ b),
        integral_add (hext_int ν₂ a) (hext_int ν₂ b), ha, hb]
    | smul r a _ ha =>
      have hsmul : extK (r • a) = fun x ↦ r * extK a x := by
        ext x; dsimp only [extK]; split_ifs <;> simp
      rw [hsmul, integral_const_mul, integral_const_mul, ha]
  let fK : C(K, ℝ) := ⟨fun x : K ↦ f x.1, f.continuous.comp continuous_subtype_val⟩
  have hfK_mem : fK ∈ A.topologicalClosure := hdense ▸ Algebra.mem_top
  have hdiff_zero : |∫ x, extK fK x ∂ν₁ - ∫ x, extK fK x ∂ν₂| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    set C : ℝ := ν₁.real Set.univ + ν₂.real Set.univ + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ ν₁.real Set.univ := ENNReal.toReal_nonneg
      have h2 : 0 ≤ ν₂.real Set.univ := ENNReal.toReal_nonneg
      linarith
    have hmem_cl : fK ∈ closure (A : Set C(K, ℝ)) := hfK_mem
    obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / C) (div_pos hε hC_pos)
    have hnorm : ‖fK - g‖ < ε / C := by rwa [dist_eq_norm] at hdist
    have hbd : ∀ (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν],
        |∫ x, extK fK x ∂ν - ∫ x, extK g x ∂ν| ≤ (ε / C) * ν.real Set.univ := fun ν _ ↦ by
      rw [← integral_sub (hext_int ν fK) (hext_int ν g)]
      calc
        |∫ x, (extK fK x - extK g x) ∂ν|
          ≤ ∫ x, |extK fK x - extK g x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _x, (ε / C) ∂ν := by
            refine integral_mono ((hext_int ν fK).sub (hext_int ν g)).abs (integrable_const _) ?_
            intro x
            dsimp only [extK]
            split_ifs with hx
            · calc
                |fK ⟨x, hx⟩ - g ⟨x, hx⟩| = ‖(fK - g) ⟨x, hx⟩‖ := rfl
                _ ≤ ‖fK - g‖ := ContinuousMap.norm_coe_le_norm (fK - g) ⟨x, hx⟩
                _ ≤ ε / C := hnorm.le
            · simpa using (div_pos hε hC_pos).le
        _ = (ε / C) * ν.real Set.univ := by simp [mul_comm]
    have h1 := hbd ν₁
    have h2 := hbd ν₂
    have htri : |∫ x, extK fK x ∂ν₁ - ∫ x, extK fK x ∂ν₂| ≤
        |∫ x, extK fK x ∂ν₁ - ∫ x, extK g x ∂ν₁| +
        |∫ x, extK fK x ∂ν₂ - ∫ x, extK g x ∂ν₂| := by
      have hsplit : (∫ x, extK fK x ∂ν₁) - ∫ x, extK fK x ∂ν₂ =
          ((∫ x, extK fK x ∂ν₁) - ∫ x, extK g x ∂ν₁) -
          ((∫ x, extK fK x ∂ν₂) - ∫ x, extK g x ∂ν₂) := by
        rw [hA_eq g hgA]; ring
      rw [hsplit]
      exact abs_sub _ _
    have hsum_le : (ε / C) * ν₁.real Set.univ + (ε / C) * ν₂.real Set.univ ≤ ε := by
      have hlt : ν₁.real Set.univ + ν₂.real Set.univ ≤ C := by simp only [C]; linarith
      calc
        (ε / C) * ν₁.real Set.univ + (ε / C) * ν₂.real Set.univ
          = (ε / C) * (ν₁.real Set.univ + ν₂.real Set.univ) := by ring
        _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_left hlt (div_pos hε hC_pos).le
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    linarith
  have hext_f₁ : extK fK =ᵐ[ν₁] fun x ↦ f x := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hK₁
    intro hxK
    have hxK' : x ∈ K := hxK
    exact hx (by simp only [extK, fK, hxK', ↓reduceDIte, ContinuousMap.coe_mk])
  have hext_f₂ : extK fK =ᵐ[ν₂] fun x ↦ f x := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hK₂
    intro hxK
    have hxK' : x ∈ K := hxK
    exact hx (by simp only [extK, fK, hxK', ↓reduceDIte, ContinuousMap.coe_mk])
  rw [← integral_congr_ae hext_f₁, ← integral_congr_ae hext_f₂]
  exact sub_eq_zero.mp (abs_eq_zero.mp hdiff_zero)

/-- **Compact-support moment determinacy**: two finite Borel measures on `Fin k → ℝ` concentrated
on a compact cube `[-M, M]^k` with identical integrals of all univariate polynomial products
`∏ i, P_i(x_i)` are equal. -/
theorem measure_eq_of_forall_poly_prod_integral_eq {k : ℕ} {M : ℝ}
    {ν₁ ν₂ : Measure (Fin k → ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hK₁ : ν₁ (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M)ᶜ = 0)
    (hK₂ : ν₂ (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M)ᶜ = 0)
    (hpoly : ∀ P : Fin k → ℝ[X],
      ∫ x, ∏ i : Fin k, (P i).eval (x i) ∂ν₁ = ∫ x, ∏ i : Fin k, (P i).eval (x i) ∂ν₂) :
    ν₁ = ν₂ :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure
    (integral_eq_of_poly_prod_on_compact_cube hK₁ hK₂ hpoly)

/-- **Conditional expectation identification from polynomial tests**: if `W : Fin k → Ω → ℝ` are
measurable and almost surely bounded, `Y` and `g` are integrable with `g` strongly measurable with
respect to `σ(W)`, and `E[(∏_i P_i(W_i)) Y] = E[(∏_i P_i(W_i)) g]` for all polynomials `P_i`, then
`μ[Y | σ(W)] =ᵐ[μ] g`. -/
theorem ae_eq_condExp_of_forall_poly_prod_integral_eq {k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Fin k → Ω → ℝ} (hW : ∀ i, Measurable (W i))
    {M : ℝ} (hW_bd : ∀ i, ∀ᵐ ω ∂μ, |W i ω| ≤ M)
    {Y g : Ω → ℝ} (hY : Integrable Y μ) (hg : Integrable g μ)
    (hg_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω i ↦ W i ω) inferInstance] g)
    (htest : ∀ P : Fin k → ℝ[X],
      ∫ ω, (∏ i : Fin k, (P i).eval (W i ω)) * Y ω ∂μ =
        ∫ ω, (∏ i : Fin k, (P i).eval (W i ω)) * g ω ∂μ) :
    μ[Y | MeasurableSpace.comap (fun ω i ↦ W i ω) inferInstance] =ᵐ[μ] g := by
  let φ : Ω → (Fin k → ℝ) := fun ω i ↦ W i ω
  have hφ : Measurable φ := measurable_pi_iff.mpr hW
  have hmW : MeasurableSpace.comap φ inferInstance ≤ ‹MeasurableSpace Ω› := hφ.comap_le
  have _ : IsFiniteMeasure (μ.trim hmW) := isFiniteMeasure_trim hmW
  let F : Ω → ℝ := fun ω ↦ Y ω - g ω
  have hF_int : Integrable F μ := hY.sub hg
  let Fpos : Ω → ℝ := fun ω ↦ max (F ω) 0
  let Fneg : Ω → ℝ := fun ω ↦ max (-F ω) 0
  have hFpos_int : Integrable Fpos μ := hF_int.pos_part
  have hFneg_int : Integrable Fneg μ := hF_int.neg.pos_part
  let μ₁ : Measure Ω := μ.withDensity fun ω ↦ ENNReal.ofReal (Fpos ω)
  let μ₂ : Measure Ω := μ.withDensity fun ω ↦ ENNReal.ofReal (Fneg ω)
  have _ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
      hFpos_int.hasFiniteIntegral
  have _ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
      hFneg_int.hasFiniteIntegral
  let ν₁ : Measure (Fin k → ℝ) := μ₁.map φ
  let ν₂ : Measure (Fin k → ℝ) := μ₂.map φ
  have _ : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map μ₁ φ
  have _ : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map μ₂ φ
  let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hφ_mem : ∀ᵐ ω ∂μ, φ ω ∈ K := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin k, |W i ω| ≤ M := ae_all_iff.mpr hW_bd
    filter_upwards [hall] with ω hω i _
    exact abs_le.mp (hω i)
  have hK_null : ∀ (μ' : Measure Ω), μ' ≪ μ → (μ'.map φ) Kᶜ = 0 := fun μ' hll ↦ by
    rw [Measure.map_apply hφ hK_meas.compl]
    exact hll (ae_iff.mp hφ_mem)
  have hν_eq : ν₁ = ν₂ := by
    refine measure_eq_of_forall_poly_prod_integral_eq
      (hK_null μ₁ (withDensity_absolutelyContinuous _ _))
      (hK_null μ₂ (withDensity_absolutelyContinuous _ _)) fun P ↦ ?_
    let qP : (Fin k → ℝ) → ℝ := fun x ↦ ∏ i : Fin k, (P i).eval (x i)
    have hqP_cont : Continuous qP := by
      dsimp only [qP]
      fun_prop
    have hK_cpct : IsCompact (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-M) M) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨C, hC⟩ := hK_cpct.exists_bound_of_continuousOn hqP_cont.continuousOn
    have hqP_bd : ∀ᵐ ω ∂μ, |qP (φ ω)| ≤ C := by
      filter_upwards [hφ_mem] with ω hω
      simpa [Real.norm_eq_abs] using hC (φ ω) hω
    have hint_mul : ∀ {G : Ω → ℝ}, Integrable G μ → Integrable (fun ω ↦ qP (φ ω) * G ω) μ :=
      fun {G} hG ↦ by
        refine Integrable.mono' (hG.norm.const_mul (max C 0))
          ((hqP_cont.measurable.comp hφ).aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
        filter_upwards [hqP_bd] with ω hω
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _)
    have hcalc : ∀ (G : Ω → ℝ) (hG_nn : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G μ),
        ∫ x, qP x ∂((μ.withDensity fun ω ↦ ENNReal.ofReal (G ω)).map φ) =
          ∫ ω, qP (φ ω) * G ω ∂μ := fun G hG_nn hG_int ↦ by
      rw [integral_map hφ.aemeasurable hqP_cont.aestronglyMeasurable]
      have hf_top : ∀ᵐ ω ∂μ, ENNReal.ofReal (G ω) < ⊤ :=
        Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      have hG_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (G ω)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hG_int.aemeasurable
      rw [integral_withDensity_eq_integral_toReal_smul₀ hG_meas hf_top]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hG_nn ω), smul_eq_mul, mul_comm]
    rw [hcalc Fpos (fun _ ↦ le_max_right _ _) hFpos_int,
      hcalc Fneg (fun _ ↦ le_max_right _ _) hFneg_int]
    have hsub_eq : (∫ ω, qP (φ ω) * Fpos ω ∂μ) - ∫ ω, qP (φ ω) * Fneg ω ∂μ = 0 := by
      rw [← integral_sub (hint_mul hFpos_int) (hint_mul hFneg_int)]
      have hpt : (fun ω ↦ qP (φ ω) * Fpos ω - qP (φ ω) * Fneg ω) =
          fun ω ↦ qP (φ ω) * Y ω - qP (φ ω) * g ω := by
        ext ω
        have hFsplit : Fpos ω - Fneg ω = F ω := max_zero_sub_max_neg_zero_eq_self (F ω)
        calc
          qP (φ ω) * Fpos ω - qP (φ ω) * Fneg ω
            = qP (φ ω) * (Fpos ω - Fneg ω) := by ring
          _ = qP (φ ω) * (Y ω - g ω) := by rw [hFsplit]
          _ = qP (φ ω) * Y ω - qP (φ ω) * g ω := by ring
      rw [hpt, integral_sub (hint_mul hY) (hint_mul hg), htest P, sub_self]
    exact sub_eq_zero.mp hsub_eq
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmW hY (fun s _ _ ↦ hg.integrableOn)
    (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  rcases hs with ⟨B, hB, rfl⟩
  have hB_eq : ν₁ B = ν₂ B := by rw [hν_eq]
  rw [Measure.map_apply hφ hB, Measure.map_apply hφ hB,
    withDensity_apply _ (hφ hB), withDensity_apply _ (hφ hB)] at hB_eq
  have h1 : ENNReal.ofReal (∫ ω in φ ⁻¹' B, Fpos ω ∂μ) =
      ∫⁻ ω in φ ⁻¹' B, ENNReal.ofReal (Fpos ω) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hFpos_int.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
  have h2 : ENNReal.ofReal (∫ ω in φ ⁻¹' B, Fneg ω ∂μ) =
      ∫⁻ ω in φ ⁻¹' B, ENNReal.ofReal (Fneg ω) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hFneg_int.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
  have hint_eq : ∫ ω in φ ⁻¹' B, Fpos ω ∂μ = ∫ ω in φ ⁻¹' B, Fneg ω ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (hφ hB) fun _ _ ↦ le_max_right _ _)
      (setIntegral_nonneg (hφ hB) fun _ _ ↦ le_max_right _ _)).mp (h1.trans (hB_eq.trans h2.symm))
  have hF_zero : ∫ ω in φ ⁻¹' B, (Y ω - g ω) ∂μ = 0 := by
    have hsplit : (fun ω ↦ Y ω - g ω) = fun ω ↦ Fpos ω - Fneg ω := by
      ext ω; exact (max_zero_sub_max_neg_zero_eq_self (F ω)).symm
    rw [hsplit, integral_sub hFpos_int.integrableOn hFneg_int.integrableOn, hint_eq, sub_self]
  rw [integral_sub hY.integrableOn hg.integrableOn, sub_eq_zero] at hF_zero
  exact hF_zero.symm

/-- Two-variable specialization of `ae_eq_condExp_of_forall_poly_prod_integral_eq` for the
$\sigma$-algebra `σ(X, Z) = MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance`. -/
theorem ae_eq_condExp_pair_of_forall_poly_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Z : Ω → ℝ} (hX : Measurable X) (hZ : Measurable Z)
    {M : ℝ} (hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ M)
    {Y g : Ω → ℝ} (hY : Integrable Y μ) (hg : Integrable g μ)
    (hg_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] g)
    (htest : ∀ P Q : ℝ[X],
      ∫ ω, P.eval (X ω) * Q.eval (Z ω) * Y ω ∂μ =
        ∫ ω, P.eval (X ω) * Q.eval (Z ω) * g ω ∂μ) :
    μ[Y | MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] =ᵐ[μ] g := by
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hm_eq : MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance =
      MeasurableSpace.comap (fun ω (i : Fin 2) ↦ ![X, Z] i ω) inferInstance := by
    have hcomp : (fun ω (i : Fin 2) ↦ ![X, Z] i ω) = e ∘ (fun ω ↦ (X ω, Z ω)) := by
      ext ω i
      fin_cases i <;> rfl
    rw [hcomp, ← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
  rw [hm_eq]
  refine ae_eq_condExp_of_forall_poly_prod_integral_eq
    (W := fun i ω ↦ ![X, Z] i ω) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) hY hg (hm_eq ▸ hg_meas) fun P ↦ ?_
  simpa [Fin.prod_univ_two] using htest (P 0) (P 1)

/-- **Joint bivariate law of `(X, Z)`**: for `-1 < q < 1` and linearly independent unit vectors
`f, h`, the joint distribution `μ.map (fun ω ↦ (X ω, Z ω))` in any classical version `(X, Y, Z)`
of `(X_f, X_g, X_h)` equals `qBivariateMeasure q ⟪f, h⟫_ℝ`. -/
theorem map_pair_eq_qBivariateMeasure {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    μ.map (fun ω ↦ (X ω, Z ω)) = qBivariateMeasure q ⟪f, h⟫_ℝ := by
  have hcv' := hcv
  rw [isClassicalVersionTriplet_def] at hcv'
  have hq_abs : |q| < 1 := abs_lt.mpr ⟨hq1, hq2⟩
  have hρ_abs : |⟪f, h⟫_ℝ| < 1 := by
    have hpos := one_sub_inner_sq_pos hf hh hli
    have hsq : |⟪f, h⟫_ℝ| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; linarith
    nlinarith [abs_nonneg ⟪f, h⟫_ℝ]
  have _ : IsProbabilityMeasure (qBivariateMeasure q ⟪f, h⟫_ℝ) :=
    isProbabilityMeasure_qBivariateMeasure hq_abs hρ_abs
  have _ : IsProbabilityMeasure (μ.map (fun ω ↦ (X ω, Z ω))) :=
    ⟨by rw [Measure.map_apply (hcv'.1.prodMk hcv'.2.2.1) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he_inj : Function.Injective (Measure.map e) := fun μ₁ μ₂ hμ ↦ by
    have h1 := congrArg (Measure.map e.symm) hμ
    simpa [Measure.map_map e.symm.measurable e.measurable] using h1
  apply he_inj
  set M : ℝ := 2 / Real.sqrt (1 - q)
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-M) M
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hK_pre : e ⁻¹' K = Set.Icc (-M) M ×ˢ Set.Icc (-M) M := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, K, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_two,
      Set.mem_prod, e, MeasurableEquiv.finTwoArrow_symm_apply]
    rfl
  have hK₁ : ((μ.map fun ω ↦ (X ω, Z ω)).map e) Kᶜ = 0 := by
    rw [Measure.map_map e.measurable (hcv'.1.prodMk hcv'.2.2.1),
      Measure.map_apply (e.measurable.comp (hcv'.1.prodMk hcv'.2.2.1)) hK_meas.compl]
    have hpre : ((e ∘ fun ω ↦ (X ω, Z ω)) ⁻¹' Kᶜ) =
        {ω | ¬ (|X ω| ≤ M ∧ |Z ω| ≤ M)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Function.comp_apply]
      rw [← Set.mem_preimage, hK_pre]
      simp only [Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hpre]
    have hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ M := by
      simpa [M, hf] using hcv.ae_abs_le_fst hq1 hq2
    have hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ M := by
      simpa [M, hh] using hcv.ae_abs_le_thd hq1 hq2
    exact ae_iff.mp (hX_bd.and hZ_bd)
  have hK₂ : ((qBivariateMeasure q ⟪f, h⟫_ℝ).map e) Kᶜ = 0 := by
    rw [Measure.map_apply e.measurable hK_meas.compl, Set.preimage_compl, hK_pre]
    simpa [M, neg_div] using qBivariateMeasure_compl_box_eq_zero (ρ := ⟪f, h⟫_ℝ) hq_abs
  refine measure_eq_of_forall_poly_prod_integral_eq hK₁ hK₂ fun P ↦ ?_
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, (P i).eval (x i)) := by
    fun_prop
  rw [Measure.map_map e.measurable (hcv'.1.prodMk hcv'.2.2.1),
    integral_map (e.measurable.comp (hcv'.1.prodMk hcv'.2.2.1)).aemeasurable
      hcont.aestronglyMeasurable,
    integral_map e.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hspec := (hcv'.2.2.2 (P 0) 1 (P 1)).2
  simp only [Polynomial.map_one, map_one, mul_one, eval_one] at hspec
  rw [qVacuumExpectation_aeval_mul_aeval_eq_integral hq_abs hf hh hρ_abs (P 0) (P 1)] at hspec
  have hreal := Complex.ofReal_injective hspec
  simpa [Fin.prod_univ_two, e, Function.comp_apply] using hreal.symm

end MomentDeterminacy

end Papers.arxiv_math_0009023
