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

/-!
# Bell's Inequality for Classical Versions of $q$-Gaussian Triplets

Formalization of Section 4 (Theorem `\lbl{q-Bell}`, fermionic `q = -1` case, Eq. `\lbl{foo2}`)
and Section 4.1 (Examples `\lbl{E1}` and `\lbl{E2}`) of Włodzimierz Bryc, *Classical Versions of
$q$-Gaussian Processes: Conditional Moments and Bell's Inequality*, Comm. Math. Phys. 219 (2001),
pp. 259–270 (`arXiv:math/0009023`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_math_0009023.qClassicalCondVarPoly_nonneg_on_box`: pointwise nonnegativity of
  `qClassicalCondVarPoly q f g h` on the full support box `[-2 / √(1 - q), 2 / √(1 - q)]²`.
* `Papers.arxiv_math_0009023.qClassicalCondVarPoly_eval_sqrt2_identity`: rational factorization
  at `(√2 / √(1 - q), -√2 / √(1 - q))` (Eq. `\lbl{foo2}`).
* `Papers.arxiv_math_0009023.bell_inequality_fermionic`: Bell's inequality at `q = -1`
  (Eq. `\lbl{Bell}`), together with the explicit non-vacuity witness
  `Papers.arxiv_math_0009023.exists_classicalVersionTriplet_fermionic_nonvacuous`.
* `Papers.arxiv_math_0009023.qGaussian_bell_inequality`: Theorem `\lbl{q-Bell}` for `-1 ≤ q < 1`.
* `Papers.arxiv_math_0009023.linearIndependent_pair_of_abs_inner_lt_one`,
  `Papers.arxiv_math_0009023.example_E1_psd_necessary`,
  `Papers.arxiv_math_0009023.example_E1_vectors_exist`,
  `Papers.arxiv_math_0009023.example_E1_no_classical_version`,
  `Papers.arxiv_math_0009023.example_E1_exists_no_classical_version`: Example `\lbl{E1}`.
* `Papers.arxiv_math_0009023.example_E2_bell_bound`,
  `Papers.arxiv_math_0009023.example_E2_stronger_bound`, and
  `Papers.arxiv_math_0009023.example_E2_exists_no_classical_version`: Example `\lbl{E2}`.

## Source correspondence

* `main.tex`:
  * Section 4, Eq. `\lbl{Bell}`, Theorem `\lbl{q-Bell}`, and Eq. `\lbl{foo2}` (lines 792–864).
  * Section 4.1, Examples `\lbl{E1}` and `\lbl{E2}` (lines 868–891).
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
open scoped InnerProductSpace

/-! ### Section 4: Box Nonnegativity, Eq. `foo2`, and Theorem `q-Bell` -/

section BellTheorem

private lemma abs_inner_lt_one_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h]) : |⟪f, h⟫_ℝ| < 1 := by
  have hpos := one_sub_inner_sq_pos hf hh hli
  have hsq : |⟪f, h⟫_ℝ| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; linarith
  nlinarith [abs_nonneg ⟪f, h⟫_ℝ]

private lemma abs_inner_le_one_of_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    |⟪f, g⟫_ℝ| ≤ 1 := by
  simpa [hf, hg] using abs_real_inner_le_norm f g

/-- Nonnegativity of `qClassicalCondVarPoly q f g h` everywhere on the bivariate support box
`[-2 / √(1 - q), 2 / √(1 - q)] × [-2 / √(1 - q), 2 / √(1 - q)]` for any classical version
`(X, Y, Z)` of `(X_f, X_g, X_h)` with `-1 < q < 1`. -/
theorem qClassicalCondVarPoly_nonneg_on_box {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z)
    {x z : ℝ}
    (hx : x ∈ Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)))
    (hz : z ∈ Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) :
    0 ≤ qClassicalCondVarPoly q f g h (x, z) := by
  have hcv' := hcv
  rw [isClassicalVersionTriplet_def] at hcv'
  have hce_nn :
      0 ≤ᵐ[μ] μ[fun ω ↦
          (Y ω - μ[Y | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω) ^ 2 |
        MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
  have hae_mu : ∀ᵐ ω ∂μ, 0 ≤ qClassicalCondVarPoly q f g h (X ω, Z ω) := by
    filter_upwards [hce_nn, classicalCondVar3_eq hq1 hq2 hf hg hh hli hcv] with ω h1 h2
    change (0 : ℝ) ≤ _ at h1
    rwa [← h2]
  have hXZ : Measurable (fun ω ↦ (X ω, Z ω)) := hcv'.1.prodMk hcv'.2.2.1
  have hcont := continuous_qClassicalCondVarPoly q f g h
  have hs_meas : MeasurableSet {xz : ℝ × ℝ | 0 ≤ qClassicalCondVarPoly q f g h xz} :=
    (isClosed_le continuous_const hcont).measurableSet
  have hae_map : ∀ᵐ xz ∂(μ.map fun ω ↦ (X ω, Z ω)), 0 ≤ qClassicalCondVarPoly q f g h xz :=
    (ae_map_iff hXZ.aemeasurable hs_meas).mpr hae_mu
  have hae_biv : 0 ≤ᵐ[qBivariateMeasure q ⟪f, h⟫_ℝ] qClassicalCondVarPoly q f g h := by
    rwa [map_pair_eq_qBivariateMeasure hq1 hq2 hf hh hli hcv] at hae_map
  exact nonneg_on_box_of_ae_nonneg_qBivariateMeasure
    (abs_lt.mpr ⟨hq1, hq2⟩) (abs_inner_lt_one_of_linearIndependent hf hh hli)
    hcont hae_biv hx hz

/-- Rational identity evaluating `qClassicalCondVarPoly` at
`(√2 / √(1 - q), -√2 / √(1 - q))` (Bryc 2001, Section 4, Eq. `\lbl{foo2}`). -/
theorem qClassicalCondVarPoly_eval_sqrt2_identity {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) :
    (1 - q * ⟪f, h⟫_ℝ ^ 2) * (1 - ⟪f, h⟫_ℝ) ^ 2 *
        qClassicalCondVarPoly q f g h
          (Real.sqrt 2 / Real.sqrt (1 - q), -(Real.sqrt 2 / Real.sqrt (1 - q))) =
      (1 - ⟪f, h⟫_ℝ) ^ 2 *
          (1 - q * ⟪f, h⟫_ℝ ^ 2 + (1 + q) * ⟪f, h⟫_ℝ * ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ) -
        (⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ) ^ 2 * (1 + ⟪f, h⟫_ℝ ^ 2) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq2
  have hqden : 1 - q * ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_q_mul_inner_sq_pos hq1 hq2 hf hh).ne'
  have hden : 1 - ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_inner_sq_pos hf hh hli).ne'
  have hxz :
      (-(Real.sqrt 2 / Real.sqrt (1 - q)) * ⟪f, h⟫_ℝ - Real.sqrt 2 / Real.sqrt (1 - q)) *
          (⟪f, h⟫_ℝ * (Real.sqrt 2 / Real.sqrt (1 - q)) - -(Real.sqrt 2 / Real.sqrt (1 - q))) =
        -(2 / (1 - q)) * (1 + ⟪f, h⟫_ℝ) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
    calc
      (-(Real.sqrt 2 / Real.sqrt (1 - q)) * ⟪f, h⟫_ℝ - Real.sqrt 2 / Real.sqrt (1 - q)) *
          (⟪f, h⟫_ℝ * (Real.sqrt 2 / Real.sqrt (1 - q)) - -(Real.sqrt 2 / Real.sqrt (1 - q)))
        = -(Real.sqrt 2 ^ 2 / Real.sqrt (1 - q) ^ 2) * (1 + ⟪f, h⟫_ℝ) ^ 2 := by ring
      _ = -(2 / (1 - q)) * (1 + ⟪f, h⟫_ℝ) ^ 2 := by rw [hsq2, hsqq]
  rw [qClassicalCondVarPoly_eq_foo1 hq1 hq2 hf hh,
    mul_assoc _ (-(Real.sqrt 2 / Real.sqrt (1 - q)) * ⟪f, h⟫_ℝ - Real.sqrt 2 / Real.sqrt (1 - q)),
    hxz, qRegCoeffA_def, qRegCoeffB_def]
  field_simp [h1q.ne', hqden, hden]
  ring

private lemma abs_sub_mul_le_of_sq_eq_one {x y z : ℝ}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) :
    |x * y - y * z| ≤ 1 - x * z := by
  have hb : ∀ {t : ℝ}, t ^ 2 = 1 → |t| ≤ 1 := fun {t} ht ↦ by nlinarith [sq_abs t]
  have hxy : |x * y| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul (hb hx) (hb hy) (abs_nonneg y) zero_le_one
  have hyz : |y * z| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul (hb hy) (hb hz) (abs_nonneg z) zero_le_one
  have hpos : (1 - x * z) - (x * y - y * z) =
      (1 - x * y) * (1 + y * z) + x * z * (y ^ 2 - 1) := by ring
  have hneg : (1 - x * z) + (x * y - y * z) =
      (1 + x * y) * (1 - y * z) + x * z * (y ^ 2 - 1) := by ring
  rw [hy, sub_self, mul_zero, add_zero] at hpos hneg
  have hp1 : 0 ≤ (1 - x * y) * (1 + y * z) :=
    mul_nonneg (by linarith [(abs_le.mp hxy).2]) (by linarith [(abs_le.mp hyz).1])
  have hp2 : 0 ≤ (1 + x * y) * (1 - y * z) :=
    mul_nonneg (by linarith [(abs_le.mp hxy).1]) (by linarith [(abs_le.mp hyz).2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Fermionic Bell's inequality** (`q = -1`, Bryc 2001, Section 4, Eq. `\lbl{Bell}`):
any classical version `(X, Y, Z)` of `(X_f, X_g, X_h)` at `q = -1` for unit vectors `f, g, h`
satisfies `|⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ`. -/
theorem bell_inequality_fermionic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := -1) f g h μ X Y Z) :
    |⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ := by
  have hcv' := hcv
  rw [isClassicalVersionTriplet_def] at hcv'
  have hX2 : ∀ᵐ ω ∂μ, X ω ^ 2 = 1 := ae_sq_eq_one_of_fermionic_moments hf fun P ↦ by
    simpa using hcv'.2.2.2 P 1 1
  have hY2 : ∀ᵐ ω ∂μ, Y ω ^ 2 = 1 := ae_sq_eq_one_of_fermionic_moments hg fun P ↦ by
    simpa using hcv'.2.2.2 1 P 1
  have hZ2 : ∀ᵐ ω ∂μ, Z ω ^ 2 = 1 := ae_sq_eq_one_of_fermionic_moments hh fun P ↦ by
    simpa using hcv'.2.2.2 1 1 P
  have hae_le : ∀ᵐ ω ∂μ, |X ω * Y ω - Y ω * Z ω| ≤ 1 - X ω * Z ω := by
    filter_upwards [hX2, hY2, hZ2] with ω hx hy hz
    exact abs_sub_mul_le_of_sq_eq_one hx hy hz
  have hXZ_pair := hcv'.2.2.2 Polynomial.X 1 Polynomial.X
  have hXY_pair := hcv'.2.2.2 Polynomial.X Polynomial.X 1
  have hYZ_pair := hcv'.2.2.2 1 Polynomial.X Polynomial.X
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) μ :=
    hXZ_pair.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ :=
    hXY_pair.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hYZ_int : Integrable (fun ω ↦ Y ω * Z ω) μ :=
    hYZ_pair.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hXZ_eq : ∫ ω, X ω * Z ω ∂μ = ⟪f, h⟫_ℝ := by
    have hs := hXZ_pair.2
    simp only [Polynomial.map_X, Polynomial.map_one, Polynomial.aeval_X, map_one, mul_one,
      Polynomial.eval_X, Polynomial.eval_one] at hs
    rw [qVacuumExpectation_qField_mul_qField le_rfl (by norm_num) f h] at hs
    exact (Complex.ofReal_injective hs).symm
  have hXY_eq : ∫ ω, X ω * Y ω ∂μ = ⟪f, g⟫_ℝ := by
    have hs := hXY_pair.2
    simp only [Polynomial.map_X, Polynomial.map_one, Polynomial.aeval_X, map_one, mul_one,
      Polynomial.eval_X, Polynomial.eval_one] at hs
    rw [qVacuumExpectation_qField_mul_qField le_rfl (by norm_num) f g] at hs
    exact (Complex.ofReal_injective hs).symm
  have hYZ_eq : ∫ ω, Y ω * Z ω ∂μ = ⟪g, h⟫_ℝ := by
    have hs := hYZ_pair.2
    simp only [Polynomial.map_X, Polynomial.map_one, Polynomial.aeval_X, map_one, one_mul,
      Polynomial.eval_X, Polynomial.eval_one] at hs
    rw [qVacuumExpectation_qField_mul_qField le_rfl (by norm_num) g h] at hs
    exact (Complex.ofReal_injective hs).symm
  have hpos_int :
      ∫ ω, (X ω * Y ω - Y ω * Z ω) ∂μ ≤ ∫ ω, (1 - X ω * Z ω) ∂μ :=
    integral_mono_ae (hXY_int.sub hYZ_int) ((integrable_const 1).sub hXZ_int)
      (by filter_upwards [hae_le] with ω hω; exact (abs_le.mp hω).2)
  have hneg_int :
      ∫ ω, -(X ω * Y ω - Y ω * Z ω) ∂μ ≤ ∫ ω, (1 - X ω * Z ω) ∂μ :=
    integral_mono_ae (hXY_int.sub hYZ_int).neg ((integrable_const 1).sub hXZ_int)
      (by filter_upwards [hae_le] with ω hω; linarith [(abs_le.mp hω).1])
  rw [integral_sub hXY_int hYZ_int, hXY_eq, hYZ_eq,
    integral_sub (integrable_const 1) hXZ_int, integral_const, smul_eq_mul,
    probReal_univ, mul_one, hXZ_eq] at hpos_int
  rw [integral_neg, integral_sub hXY_int hYZ_int, hXY_eq, hYZ_eq,
    integral_sub (integrable_const 1) hXZ_int, integral_const, smul_eq_mul,
    probReal_univ, mul_one, hXZ_eq] at hneg_int
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma qField_fermionic_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} (hu : ‖u‖ = 1) :
    qField (-1) u ^ 2 = 1 := by
  have hq1 : (-1 : ℝ) ≤ -1 := le_rfl
  have hq2 : (-1 : ℝ) < 1 := by norm_num
  have hwick : qWick (-1) [u, u] = qField (-1) u ^ 2 - 1 := by
    rw [qWick_cons, qWick_singleton]
    simp [hu, sq]
  have hpure : qPureTensor (-1) [u, u] = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_qPureTensor hq1 hq2.le [u, u] [u, u]]
    simp only [List.length_cons, List.length_nil, ↓reduceDIte]
    have hget : ∀ (k : ℕ) (hk : k < 2), ([u, u] : List H)[k] = u := fun k hk ↦ by
      rcases k with _ | _ | k <;> [rfl; rfl; omega]
    have hterm : ∀ σ : Equiv.Perm (Fin 2),
        (∏ j : Fin 2, (⟪([u, u] : List H)[j], ([u, u] : List H)[(σ j : ℕ)]⟫_ℝ : ℂ)) = 1 := by
      intro σ
      rw [Fin.prod_univ_two]
      simp [hget, hu]
    simp_rw [hterm, mul_one, Complex.ofReal_neg, Complex.ofReal_one,
      PaperLib.Equiv.Perm.sum_pow_invCount]
    norm_num [Finset.prod_Icc_succ_top]
  have hvac :
      (qField (-1) u ^ 2 - (1 : QFockSpace (-1) H →L[ℂ] QFockSpace (-1) H)) (qVacuum (-1) H) =
        0 := by
    rw [← hwick, qWick_qVacuum hq1 hq2, hpure]
  have hmem : qField (-1) u ^ 2 - 1 ∈ qGaussianCStarAlg (-1) H :=
    sub_mem (pow_mem (qField_mem_qGaussianCStarAlg (-1) u) 2) (one_mem _)
  exact sub_eq_zero.mp (qGaussianCStarAlg_separating hq1 hq2 hmem hvac)

private lemma aeval_qField_fermionic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} (hu : ‖u‖ = 1) (P : Polynomial ℝ) :
    Polynomial.aeval (qField (-1) u) (P.map (algebraMap ℝ ℂ)) =
      (((P.eval 1 + P.eval (-1)) / 2 : ℝ) : ℂ) •
          (1 : QFockSpace (-1) H →L[ℂ] QFockSpace (-1) H) +
        (((P.eval 1 - P.eval (-1)) / 2 : ℝ) : ℂ) • qField (-1) u := by
  set x : QFockSpace (-1) H →L[ℂ] QFockSpace (-1) H := qField (-1) u
  have hx2 : x ^ 2 = 1 := qField_fermionic_sq hu
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, Polynomial.aeval_C, IsScalarTower.algebraMap_apply ℝ ℂ,
      Algebra.algebraMap_eq_smul_one]
    simp only [Polynomial.eval_C]
    have h1 : (a + a) / 2 = a := by ring
    have h2 : (a - a) / 2 = 0 := by ring
    rw [h1, h2, Complex.ofReal_zero, zero_smul, add_zero]
    rfl
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq, Polynomial.eval_add]
    have h1 : ((p.eval 1 + q.eval 1 + (p.eval (-1) + q.eval (-1))) / 2 : ℝ) =
        (p.eval 1 + p.eval (-1)) / 2 + (q.eval 1 + q.eval (-1)) / 2 := by ring
    have h2 : ((p.eval 1 + q.eval 1 - (p.eval (-1) + q.eval (-1))) / 2 : ℝ) =
        (p.eval 1 - p.eval (-1)) / 2 + (q.eval 1 - q.eval (-1)) / 2 := by ring
    rw [h1, h2, Complex.ofReal_add, Complex.ofReal_add, add_smul, add_smul]
    abel
  | monomial n a ih =>
    set p : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ n
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) = p * Polynomial.X := by
      rw [pow_succ, ← mul_assoc]
    rw [hmul, Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X, ih,
      add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, hx2, add_comm]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_one, mul_neg]
    have h1 : (p.eval 1 + -p.eval (-1)) / 2 = (p.eval 1 - p.eval (-1)) / 2 := by ring
    have h2 : (p.eval 1 - -p.eval (-1)) / 2 = (p.eval 1 + p.eval (-1)) / 2 := by ring
    rw [h1, h2]

private lemma qVacuumExpectation_qField {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    qVacuumExpectation q H (qField q f) = 0 := by
  rw [qVacuumExpectation_apply, qField_def, add_apply, qAnnih_qVacuum hq1 hq2 f,
    qCreate_qVacuum hq1 hq2 f, zero_add, ← qPureTensor_nil,
    inner_qPureTensor hq1 hq2.le [] [f]]
  simp

private lemma qVacuumExpectation_fermionic_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hfh : ⟪f, h⟫_ℝ = 0)
    (P Q : Polynomial ℝ) :
    qVacuumExpectation (-1) H
        (Polynomial.aeval (qField (-1) f) (P.map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField (-1) h) (Q.map (algebraMap ℝ ℂ))) =
      (((P.eval 1 + P.eval (-1)) / 2 * ((Q.eval 1 + Q.eval (-1)) / 2) : ℝ) : ℂ) := by
  rw [aeval_qField_fermionic hf P, aeval_qField_fermionic hh Q, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, Complex.ofReal_mul]
  simp only [map_add, map_smul, qVacuumExpectation_one,
    qVacuumExpectation_qField le_rfl (by norm_num : (-1 : ℝ) < 1),
    qVacuumExpectation_qField_mul_qField le_rfl (by norm_num : (-1 : ℝ) < 1) f h, hfh]
  simp [mul_comm]

/-- **Non-vacuity witness for the fermionic Bell inequality** (`q = -1`): orthogonal unit
vectors `f = g = (1, 0)` and `h = (0, 1)` in `ℝ²` admit an explicit classical version triplet on
`Bool × Bool` with uniform probability measure `(1 / 4) • Measure.count`. -/
theorem exists_classicalVersionTriplet_fermionic_nonvacuous :
    ∃ (f g h : EuclideanSpace ℝ (Fin 2)) (μ : Measure (Bool × Bool)),
      IsProbabilityMeasure μ ∧
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖h‖ = 1 ∧ LinearIndependent ℝ ![f, h] ∧
      ⟪f, h⟫_ℝ = 0 ∧ ⟪f, g⟫_ℝ = 1 ∧ ⟪g, h⟫_ℝ = 0 ∧
      IsClassicalVersionTriplet (q := -1) f g h μ
        (fun ω ↦ if ω.1 then 1 else -1)
        (fun ω ↦ if ω.1 then 1 else -1)
        (fun ω ↦ if ω.2 then 1 else -1) := by
  let f : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let g : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let h : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let μ : Measure (Bool × Bool) := (1 / 4 : ENNReal) • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, smul_eq_mul]
    have hcard : Fintype.card (Bool × Bool) = 4 := by decide
    rw [hcard, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hf : ‖f‖ = 1 := by
    have hn : ‖f‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [f]
    nlinarith [norm_nonneg f]
  have hg : ‖g‖ = 1 := hf
  have hh : ‖h‖ = 1 := by
    have hn : ‖h‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [h]
    nlinarith [norm_nonneg h]
  have hfh : ⟪f, h⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f, h]
  have hfg : ⟪f, g⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f, g]
  have hgh : ⟪g, h⟫_ℝ = 0 := hfh
  have hli : LinearIndependent ℝ ![f, h] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc0 : c 0 = 0 := by simpa [f, h] using congrArg (fun v ↦ v 0) hc
    have hc1 : c 1 = 0 := by simpa [f, h] using congrArg (fun v ↦ v 1) hc
    fin_cases i <;> assumption
  refine ⟨f, g, h, μ, hprob, hf, hg, hh, hli, hfh, hfg, hgh, ?_⟩
  rw [isClassicalVersionTriplet_def]
  refine ⟨Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, fun P₁ P₂ P₃ ↦ ?_⟩
  refine ⟨Integrable.of_finite, ?_⟩
  have hg_eq : g = f := rfl
  have hlhs :
      qVacuumExpectation (-1) (EuclideanSpace ℝ (Fin 2))
          (Polynomial.aeval (qField (-1) f) (P₁.map (algebraMap ℝ ℂ)) *
            Polynomial.aeval (qField (-1) g) (P₂.map (algebraMap ℝ ℂ)) *
            Polynomial.aeval (qField (-1) h) (P₃.map (algebraMap ℝ ℂ))) =
        ((((P₁ * P₂).eval 1 + (P₁ * P₂).eval (-1)) / 2 *
          ((P₃.eval 1 + P₃.eval (-1)) / 2) : ℝ) : ℂ) := by
    rw [hg_eq, ← map_mul, ← Polynomial.map_mul]
    exact qVacuumExpectation_fermionic_prod hf hh hfh (P₁ * P₂) P₃
  have hmeas_pt : ∀ ω : Bool × Bool, μ.real {ω} = 1 / 4 := fun ω ↦ by
    simp [μ, Measure.real]
  have hrhs :
      (∫ ω, P₁.eval (if ω.1 then 1 else -1) * P₂.eval (if ω.1 then 1 else -1) *
          P₃.eval (if ω.2 then 1 else -1) ∂μ) =
        ((P₁ * P₂).eval 1 + (P₁ * P₂).eval (-1)) / 2 * ((P₃.eval 1 + P₃.eval (-1)) / 2) := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hmeas_pt, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Polynomial.eval_mul]
    ring
  rw [hlhs, hrhs]

/-- **Theorem `\lbl{q-Bell}`** (Bryc 2001, Section 4): for `-1 ≤ q < 1`, unit vectors `f, g, h`
with `f, h` linearly independent, and any classical version `(X, Y, Z)` of `(X_f, X_g, X_h)`,
if either `⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ ≤ ⟪f, h⟫_ℝ` with `0 < ⟪f, h⟫_ℝ < 1`, or `⟪f, h⟫_ℝ = 0`, or
`q = -1`, then `|⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ`. -/
theorem qGaussian_bell_inequality {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z)
    (hcond : (⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ ≤ ⟪f, h⟫_ℝ ∧ 0 < ⟪f, h⟫_ℝ ∧ ⟪f, h⟫_ℝ < 1) ∨
      ⟪f, h⟫_ℝ = 0 ∨ q = -1) :
    |⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ := by
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · exact bell_inequality_fermionic hf hg hh hcv
  · have hdiff_nn : 0 ≤ (1 + q) * ⟪f, h⟫_ℝ * (⟪f, h⟫_ℝ - ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ) := by
      rcases hcond with ⟨hsub, hpos, _⟩ | hzero | hneg1
      · exact mul_nonneg (mul_nonneg (by linarith) hpos.le) (sub_nonneg.mpr hsub)
      · simp [hzero]
      · exact absurd hneg1 hq1_lt.ne'
    have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq2)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hx : Real.sqrt 2 / Real.sqrt (1 - q) ∈
        Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)) :=
      ⟨div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg 2]) hs_pos.le,
        div_le_div_of_nonneg_right hsqrt2 hs_pos.le⟩
    have hz : -(Real.sqrt 2 / Real.sqrt (1 - q)) ∈
        Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)) := by
      rw [← neg_div]
      exact ⟨div_le_div_of_nonneg_right (by linarith) hs_pos.le,
        div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg 2]) hs_pos.le⟩
    have hV := qClassicalCondVarPoly_nonneg_on_box hq1_lt hq2 hf hg hh hli hcv hx hz
    have hden_pos : 0 < 1 - q * ⟪f, h⟫_ℝ ^ 2 := one_sub_q_mul_inner_sq_pos hq1_lt hq2 hf hh
    have hmul_nn : 0 ≤ (1 - q * ⟪f, h⟫_ℝ ^ 2) * (1 - ⟪f, h⟫_ℝ) ^ 2 *
        qClassicalCondVarPoly q f g h
          (Real.sqrt 2 / Real.sqrt (1 - q), -(Real.sqrt 2 / Real.sqrt (1 - q))) :=
      mul_nonneg (mul_nonneg hden_pos.le (sq_nonneg _)) hV
    rw [qClassicalCondVarPoly_eval_sqrt2_identity hq1_lt hq2 hf hh hli] at hmul_nn
    have hbound : 1 - q * ⟪f, h⟫_ℝ ^ 2 + (1 + q) * ⟪f, h⟫_ℝ * ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ ≤
        1 + ⟪f, h⟫_ℝ ^ 2 := by linarith
    have hsq_mul : (⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ) ^ 2 * (1 + ⟪f, h⟫_ℝ ^ 2) ≤
        (1 - ⟪f, h⟫_ℝ) ^ 2 * (1 + ⟪f, h⟫_ℝ ^ 2) :=
      (show (⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ) ^ 2 * (1 + ⟪f, h⟫_ℝ ^ 2) ≤ (1 - ⟪f, h⟫_ℝ) ^ 2 *
          (1 - q * ⟪f, h⟫_ℝ ^ 2 + (1 + q) * ⟪f, h⟫_ℝ * ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ) by linarith).trans
        (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
    have hsq : (⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ) ^ 2 ≤ (1 - ⟪f, h⟫_ℝ) ^ 2 :=
      le_of_mul_le_mul_right hsq_mul (by positivity)
    have h1_sub : 0 ≤ 1 - ⟪f, h⟫_ℝ :=
      sub_nonneg.mpr (abs_le.mp (abs_inner_le_one_of_norm_eq_one hf hh)).2
    calc |⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ |1 - ⟪f, h⟫_ℝ| := sq_le_sq.mp hsq
      _ = 1 - ⟪f, h⟫_ℝ := abs_of_nonneg h1_sub

end BellTheorem

/-! ### Section 4.1: Examples `E1` and `E2` -/

section Examples

/-- Unit vectors `f, h` with `|⟪f, h⟫_ℝ| < 1` are linearly independent over `ℝ`. -/
theorem linearIndependent_pair_of_abs_inner_lt_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hfh : |⟪f, h⟫_ℝ| < 1) :
    LinearIndependent ℝ ![f, h] := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hc
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
  have hhf : ⟪h, f⟫_ℝ = ⟪f, h⟫_ℝ := real_inner_comm f h
  have h0 : ‖c 0 • f + c 1 • h‖ ^ 2 = 0 := by rw [hc, norm_zero, sq, mul_zero]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    hff, hhh, hhf] at h0
  have hsq_lt : ⟪f, h⟫_ℝ ^ 2 < 1 := by
    have h1 : |⟪f, h⟫_ℝ| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hfh (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  have hsplit : (c 0 + ⟪f, h⟫_ℝ * c 1) ^ 2 + (1 - ⟪f, h⟫_ℝ ^ 2) * c 1 ^ 2 = 0 := by linarith
  have hterm1 : 0 ≤ (c 0 + ⟪f, h⟫_ℝ * c 1) ^ 2 := sq_nonneg _
  have hterm2 : 0 ≤ (1 - ⟪f, h⟫_ℝ ^ 2) * c 1 ^ 2 :=
    mul_nonneg (sub_pos.mpr hsq_lt).le (sq_nonneg _)
  have hc1 : c 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (sub_pos.mpr hsq_lt).ne')
  have hc0 : c 0 = 0 := by
    have hlin : (c 0 + ⟪f, h⟫_ℝ * c 1) ^ 2 = 0 := by linarith
    have hlin' := sq_eq_zero_iff.mp hlin
    rw [hc1, mul_zero, add_zero] at hlin'
    exact hlin'
  fin_cases i <;> assumption

/-- **Positive semidefiniteness condition in Example `\lbl{E1}`** (Bryc 2001, Section 4.1):
for unit vectors `f, g, h` with `⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ`, `2 * ⟪f, h⟫_ℝ ^ 2 ≤ 1 + ⟪f, g⟫_ℝ`. -/
theorem example_E1_psd_necessary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (heq : ⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ) :
    2 * ⟪f, h⟫_ℝ ^ 2 ≤ 1 + ⟪f, g⟫_ℝ := by
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hgg : ⟪g, g⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hg, one_pow]
  have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
  have hgf : ⟪g, f⟫_ℝ = ⟪f, g⟫_ℝ := real_inner_comm f g
  have hhf : ⟪h, f⟫_ℝ = ⟪f, h⟫_ℝ := real_inner_comm f h
  have hhg : ⟪h, g⟫_ℝ = ⟪g, h⟫_ℝ := real_inner_comm g h
  have hnn : 0 ≤ ‖f + g - (2 * ⟪f, h⟫_ℝ) • h‖ ^ 2 := sq_nonneg _
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    hff, hgg, hhh, hgf, hhf, hhg, ← heq] at hnn
  linarith

/-- **Explicit $\mathbb{R}^3$ realization in Example `\lbl{E1}`** (Bryc 2001, Section 4.1):
whenever `0 < r < 1` and `2 * r ^ 2 - 1 ≤ α ≤ 1`, there exist unit vectors
`f, g, h : EuclideanSpace ℝ (Fin 3)` with `⟪f, h⟫_ℝ = r`, `⟪g, h⟫_ℝ = r`, `⟪f, g⟫_ℝ = α`,
and `f, h` linearly independent. -/
theorem example_E1_vectors_exist {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlo : 2 * r ^ 2 - 1 ≤ α) (hhi : α ≤ 1) :
    ∃ f g h : EuclideanSpace ℝ (Fin 3),
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖h‖ = 1 ∧
      ⟪f, h⟫_ℝ = r ∧ ⟪g, h⟫_ℝ = r ∧ ⟪f, g⟫_ℝ = α ∧
      LinearIndependent ℝ ![f, h] := by
  have hr_sq : r ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hr1 hr0.le (by norm_num : 2 ≠ 0)
  have hden : 0 < 1 - r ^ 2 := sub_pos.mpr hr_sq
  have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hden
  have hz_nn : 0 ≤ (1 - α) * (1 + α - 2 * r ^ 2) / (1 - r ^ 2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hhi) (by linarith)) hden.le
  let h : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let f : EuclideanSpace ℝ (Fin 3) := !₂[r, Real.sqrt (1 - r ^ 2), 0]
  let g : EuclideanSpace ℝ (Fin 3) :=
    !₂[r, (α - r ^ 2) / Real.sqrt (1 - r ^ 2),
      Real.sqrt ((1 - α) * (1 + α - 2 * r ^ 2) / (1 - r ^ 2))]
  have hsq1 : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hden.le
  have hsq2 : Real.sqrt ((1 - α) * (1 + α - 2 * r ^ 2) / (1 - r ^ 2)) ^ 2 =
      (1 - α) * (1 + α - 2 * r ^ 2) / (1 - r ^ 2) := Real.sq_sqrt hz_nn
  have hh : ‖h‖ = 1 := by
    nlinarith [norm_nonneg h,
      show ‖h‖ ^ 2 = 1 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [h]]
  have hf : ‖f‖ = 1 := by
    have hn : ‖f‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [hsq1]; ring
    nlinarith [norm_nonneg f]
  have hg : ‖g‖ = 1 := by
    have hn : ‖g‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [div_pow, hsq1, hsq2]
      field_simp [hden.ne']; ring
    nlinarith [norm_nonneg g]
  have hfh : ⟪f, h⟫_ℝ = r := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [f, h]
  have hgh : ⟪g, h⟫_ℝ = r := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [g, h]
  have hfg : ⟪f, g⟫_ℝ = α := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
    field_simp [hs_pos.ne']; ring
  have hli : LinearIndependent ℝ ![f, h] :=
    linearIndependent_pair_of_abs_inner_lt_one hf hh (by rw [hfh, abs_of_pos hr0]; exact hr1)
  exact ⟨f, g, h, hf, hg, hh, hfh, hgh, hfg, hli⟩

/-- **Non-existence of classical versions in Example `\lbl{E1}`** (Bryc 2001, Section 4.1):
for `-1 ≤ q < 1` and unit vectors `f, g, h` with `⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ`, `0 < ⟪f, h⟫_ℝ < 1`,
and `⟪f, g⟫_ℝ < 2 * ⟪f, h⟫_ℝ - 1`, `(X_f, X_g, X_h)` admits no classical version. -/
theorem example_E1_no_classical_version {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (heq : ⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ) (hpos : 0 < ⟪f, h⟫_ℝ) (hlt1 : ⟪f, h⟫_ℝ < 1)
    (hlt : ⟪f, g⟫_ℝ < 2 * ⟪f, h⟫_ℝ - 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} :
    ¬ IsClassicalVersionTriplet (q := q) f g h μ X Y Z := by
  intro hcv
  have hli : LinearIndependent ℝ ![f, h] :=
    linearIndependent_pair_of_abs_inner_lt_one hf hh (abs_lt.mpr ⟨by linarith, hlt1⟩)
  have hfg_le : ⟪f, g⟫_ℝ ≤ 1 := (abs_le.mp (abs_inner_le_one_of_norm_eq_one hf hg)).2
  have hsubM : ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ ≤ ⟪f, h⟫_ℝ := by nlinarith
  have hbell := qGaussian_bell_inequality hq1 hq2 hf hg hh hli hcv
    (Or.inl ⟨hsubM, hpos, hlt1⟩)
  have hge : -(1 - ⟪f, h⟫_ℝ) ≤ ⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ := (abs_le.mp hbell).1
  linarith

/-- **Universal counterexample family in Example `\lbl{E1}`** (Bryc 2001, Section 4.1):
for every `0 < r < 1` and `2 * r ^ 2 - 1 < α < 2 * r - 1`, there exist unit vectors
`f, g, h : EuclideanSpace ℝ (Fin 3)` with `⟪f, h⟫_ℝ = r`, `⟪g, h⟫_ℝ = r`, `⟪f, g⟫_ℝ = α` such
that `(X_f, X_g, X_h)` has no classical version for any `-1 ≤ q < 1`. -/
theorem example_E1_exists_no_classical_version {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlo : 2 * r ^ 2 - 1 < α) (hhi : α < 2 * r - 1) :
    ∃ f g h : EuclideanSpace ℝ (Fin 3),
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖h‖ = 1 ∧
      ⟪f, h⟫_ℝ = r ∧ ⟪g, h⟫_ℝ = r ∧ ⟪f, g⟫_ℝ = α ∧
      ∀ {q : ℝ}, -1 ≤ q → q < 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X Y Z : Ω → ℝ), ¬ IsClassicalVersionTriplet (q := q) f g h μ X Y Z := by
  obtain ⟨f, g, h, hf, hg, hh, hfh, hgh, hfg, _⟩ :=
    example_E1_vectors_exist hr0 hr1 hlo.le (by linarith)
  refine ⟨f, g, h, hf, hg, hh, hfh, hgh, hfg, fun {q} hq1 hq2 {Ω} _ μ _ X Y Z ↦ ?_⟩
  exact example_E1_no_classical_version hq1 hq2 hf hg hh (hfh.trans hgh.symm)
    (hfh ▸ hr0) (hfh ▸ hr1) (by linarith)

/-- **Bell's inequality bound in Example `\lbl{E2}`** (Bryc 2001, Section 4.1):
for `-1 ≤ q < 1` and unit vectors `f, g, h` with `⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ = 1 / 2`, any classical
version of `(X_f, X_g, X_h)` forces `0 ≤ ⟪f, g⟫_ℝ`. -/
theorem example_E2_bell_bound {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hfh : ⟪f, h⟫_ℝ = 1 / 2) (hgh : ⟪g, h⟫_ℝ = 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    0 ≤ ⟪f, g⟫_ℝ := by
  have hli : LinearIndependent ℝ ![f, h] :=
    linearIndependent_pair_of_abs_inner_lt_one hf hh (by rw [hfh]; norm_num)
  have hfg_le : ⟪f, g⟫_ℝ ≤ 1 := (abs_le.mp (abs_inner_le_one_of_norm_eq_one hf hg)).2
  have hsubM : ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ ≤ ⟪f, h⟫_ℝ := by rw [hfh, hgh]; linarith
  have hbell := qGaussian_bell_inequality hq1 hq2 hf hg hh hli hcv
    (Or.inl ⟨hsubM, by rw [hfh]; norm_num, by rw [hfh]; norm_num⟩)
  have hge := (abs_le.mp hbell).1
  rw [hfh, hgh] at hge
  linarith

/-- **Stronger $q$-dependent bound in Example `\lbl{E2}`** (Bryc 2001, Section 4.1):
for `-1 < q < 1` and unit vectors `f, g, h` with `⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ = 1 / 2`, evaluating
`qClassicalCondVarPoly` at `(2 / √(1 - q), -2 / √(1 - q))` yields `(q + 5) / 36 ≤ ⟪f, g⟫_ℝ`. -/
theorem example_E2_stronger_bound {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hfh : ⟪f, h⟫_ℝ = 1 / 2) (hgh : ⟪g, h⟫_ℝ = 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    (q + 5) / 36 ≤ ⟪f, g⟫_ℝ := by
  have hli : LinearIndependent ℝ ![f, h] :=
    linearIndependent_pair_of_abs_inner_lt_one hf hh (by rw [hfh]; norm_num)
  have h1q : 0 < 1 - q := sub_pos.mpr hq2
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  have hx : 2 / Real.sqrt (1 - q) ∈
      Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)) := by
    rw [neg_div]; exact ⟨by linarith [div_pos two_pos hs_pos], le_rfl⟩
  have hz : -(2 / Real.sqrt (1 - q)) ∈
      Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)) := by
    rw [neg_div]; exact ⟨le_rfl, by linarith [div_pos two_pos hs_pos]⟩
  have hV := qClassicalCondVarPoly_nonneg_on_box hq1 hq2 hf hg hh hli hcv hx hz
  have hxz : (-(2 / Real.sqrt (1 - q)) * ⟪f, h⟫_ℝ - 2 / Real.sqrt (1 - q)) *
      (⟪f, h⟫_ℝ * (2 / Real.sqrt (1 - q)) - -(2 / Real.sqrt (1 - q))) = -(9 / (1 - q)) := by
    have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
    calc (-(2 / Real.sqrt (1 - q)) * ⟪f, h⟫_ℝ - 2 / Real.sqrt (1 - q)) *
          (⟪f, h⟫_ℝ * (2 / Real.sqrt (1 - q)) - -(2 / Real.sqrt (1 - q)))
        = -(9 * (2 ^ 2 / Real.sqrt (1 - q) ^ 2) / 4) := by rw [hfh]; ring
      _ = -(9 / (1 - q)) := by rw [hsq]; ring
  have hV_eq : qClassicalCondVarPoly q f g h (2 / Real.sqrt (1 - q), -(2 / Real.sqrt (1 - q))) =
      (1 - ⟪f, g⟫_ℝ) * (36 * ⟪f, g⟫_ℝ - (q + 5)) / (4 - q) := by
    rw [qClassicalCondVarPoly_eq_foo1 hq1 hq2 hf hh,
      mul_assoc _ (-(2 / Real.sqrt (1 - q)) * ⟪f, h⟫_ℝ - 2 / Real.sqrt (1 - q)),
      hxz, qRegCoeffA_def, qRegCoeffB_def, hfh, hgh]
    have h4q : 4 - q ≠ 0 := by linarith
    have hq_den_eq : 1 - q * (1 / 2 : ℝ) ^ 2 = (4 - q) / 4 := by ring
    rw [hq_den_eq]
    field_simp [h1q.ne', h4q]; ring
  rw [hV_eq] at hV
  have h4q_pos : 0 < 4 - q := by linarith
  have hprod : 0 ≤ (1 - ⟪f, g⟫_ℝ) * (36 * ⟪f, g⟫_ℝ - (q + 5)) :=
    (div_nonneg_iff.mp hV).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt h4q_pos))
  have hfg_le : ⟪f, g⟫_ℝ ≤ 1 := (abs_le.mp (abs_inner_le_one_of_norm_eq_one hf hg)).2
  rcases eq_or_lt_of_le hfg_le with heq | hlt
  · linarith
  · have h36 : 0 ≤ 36 * ⟪f, g⟫_ℝ - (q + 5) :=
      nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    linarith

/-- **Explicit $\mathbb{R}^3$ counterexample family in Example `\lbl{E2}`** (Bryc 2001, Section
4.1, lines 885–891): for every `-1 < q < 1` and `0 ≤ α < (q + 5) / 36`, there exist unit vectors
`f, g, h : EuclideanSpace ℝ (Fin 3)` with `⟪f, h⟫_ℝ = ⟪g, h⟫_ℝ = 1 / 2` and `⟪f, g⟫_ℝ = α`
satisfying Bell's inequality `|⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ`, yet `(X_f, X_g, X_h)`
admits no classical version at parameter `q`. -/
theorem example_E2_exists_no_classical_version {q α : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    (hlo : 0 ≤ α) (hhi : α < (q + 5) / 36) :
    ∃ f g h : EuclideanSpace ℝ (Fin 3),
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖h‖ = 1 ∧
      ⟪f, h⟫_ℝ = 1 / 2 ∧ ⟪g, h⟫_ℝ = 1 / 2 ∧ ⟪f, g⟫_ℝ = α ∧
      |⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X Y Z : Ω → ℝ), ¬ IsClassicalVersionTriplet (q := q) f g h μ X Y Z := by
  obtain ⟨f, g, h, hf, hg, hh, hfh, hgh, hfg, _⟩ :=
    example_E1_vectors_exist (r := 1 / 2) (α := α) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by linarith)
  have hbell : |⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ| ≤ 1 - ⟪f, h⟫_ℝ := by
    rw [hfh, hgh, hfg]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨f, g, h, hf, hg, hh, hfh, hgh, hfg, hbell, fun {Ω} _ μ _ X Y Z hcv ↦ ?_⟩
  have hbound := example_E2_stronger_bound hq1 hq2 hf hg hh hfh hgh hcv
  linarith

end Examples

end Papers.arxiv_math_0009023
