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

public import Papers.arxiv_math_0009023.ClassicalVersion
public import Papers.arxiv_math_0009023.NoncommRegression

import Papers.arxiv_math_0009023.SwitchMoments

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Algebra.Polynomial

/-!
# Conditional Moments of Classical Versions of $q$-Gaussian Triplets

Formalization of Section 3.1 (Theorem `\lbl{q-reg classic}`) and Section 4 (Eq. `\lbl{foo1}`) of
Włodzimierz Bryc, *Classical Versions of $q$-Gaussian Processes: Conditional Moments and Bell's
Inequality*, Comm. Math. Phys. 219 (2001), pp. 259–270 (`arXiv:math/0009023`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_math_0009023.qClassicalCoeffA`,
  `Papers.arxiv_math_0009023.qClassicalCoeffB`,
  `Papers.arxiv_math_0009023.qClassicalCoeffC`,
  `Papers.arxiv_math_0009023.qClassicalCoeffD`,
  `Papers.arxiv_math_0009023.qClassicalCondVarPoly`: quadratic conditional moment and variance
  coefficients (Equations `\lbl{A}`–`\lbl{D}` and `\lbl{foo1}`).
* `Papers.arxiv_math_0009023.qClassicalCondVarPoly_eq_foo1`: factored conditional variance formula
  (Eq. `\lbl{foo1}`).
* `Papers.arxiv_math_0009023.qVacuumExpectation_quad_eq_classical_coeffs`: noncommutative
  polynomial identity Eq. `\lbl{QV-nc}`.
* `Papers.arxiv_math_0009023.classicalRegression3_linear`: Theorem `\lbl{q-reg classic}`,
  linear regression Eq. `\lbl{LR-c}`.
* `Papers.arxiv_math_0009023.classicalRegression3_quad`: Theorem `\lbl{q-reg classic}`,
  quadratic conditional second moment Eq. `\lbl{QV-c}`.
* `Papers.arxiv_math_0009023.classicalCondVar3_sub_sq_eq` and
  `Papers.arxiv_math_0009023.classicalCondVar3_eq`: both standard forms of the conditional
  variance `E[Y^2 | X, Z] - (E[Y | X, Z])^2` and `E[(Y - E[Y | X, Z])^2 | X, Z]`.

## Source correspondence

* `main.tex`:
  * Section 3.1, Theorem `\lbl{q-reg classic}` (lines 485–506; proof lines 555–656).
  * Section 4, Eq. `\lbl{foo1}` (lines 826–833).
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace Polynomial

/-! ### Section 3.1: Quadratic Conditional Moment Coefficients -/

section Coefficients

/-- Coefficient $A$ in Theorem `\lbl{q-reg classic}`, Eq. `\lbl{A}`:
$$A = \frac{a b (1 - q)\langle f, h\rangle + a^2(1 - q\langle f, h\rangle^2)}
  {1 - q\langle f, h\rangle^2}.$$ -/
def qClassicalCoeffA (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  (qRegCoeffA f g h * qRegCoeffB f g h * (1 - q) * ⟪f, h⟫_ℝ +
    qRegCoeffA f g h ^ 2 * (1 - q * ⟪f, h⟫_ℝ ^ 2)) / (1 - q * ⟪f, h⟫_ℝ ^ 2)

/-- Coefficient $B$ in Theorem `\lbl{q-reg classic}`, Eq. `\lbl{B}`:
$$B = \frac{a b (1 + q)(1 - \langle f, h\rangle^2)}{1 - q\langle f, h\rangle^2}.$$ -/
def qClassicalCoeffB (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  qRegCoeffA f g h * qRegCoeffB f g h * (1 + q) * (1 - ⟪f, h⟫_ℝ ^ 2) / (1 - q * ⟪f, h⟫_ℝ ^ 2)

/-- Coefficient $C$ in Theorem `\lbl{q-reg classic}`, Eq. `\lbl{C}`:
$$C = \frac{a b (1 - q)\langle f, h\rangle + b^2(1 - q\langle f, h\rangle^2)}
  {1 - q\langle f, h\rangle^2}.$$ -/
def qClassicalCoeffC (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  (qRegCoeffA f g h * qRegCoeffB f g h * (1 - q) * ⟪f, h⟫_ℝ +
    qRegCoeffB f g h ^ 2 * (1 - q * ⟪f, h⟫_ℝ ^ 2)) / (1 - q * ⟪f, h⟫_ℝ ^ 2)

/-- Coefficient $D$ in Theorem `\lbl{q-reg classic}`, Eq. `\lbl{D}`:
$$D = 1 - A - B\langle f, h\rangle - C.$$ -/
def qClassicalCoeffD (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  1 - qClassicalCoeffA q f g h - qClassicalCoeffB q f g h * ⟪f, h⟫_ℝ -
    qClassicalCoeffC q f g h

/-- Quadratic conditional variance polynomial $V(x, z) = A x^2 + B x z + C z^2 + D - (a x + b z)^2$
associated with a standardized $q$-Gaussian triplet $(X_f, X_g, X_h)$. -/
def qClassicalCondVarPoly (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) (xz : ℝ × ℝ) : ℝ :=
  qClassicalCoeffA q f g h * xz.1 ^ 2 +
    qClassicalCoeffB q f g h * xz.1 * xz.2 +
    qClassicalCoeffC q f g h * xz.2 ^ 2 +
    qClassicalCoeffD q f g h -
    (qRegCoeffA f g h * xz.1 + qRegCoeffB f g h * xz.2) ^ 2

/-- Definitional equation for `qClassicalCoeffA`. -/
theorem qClassicalCoeffA_def (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qClassicalCoeffA q f g h =
      (qRegCoeffA f g h * qRegCoeffB f g h * (1 - q) * ⟪f, h⟫_ℝ +
        qRegCoeffA f g h ^ 2 * (1 - q * ⟪f, h⟫_ℝ ^ 2)) / (1 - q * ⟪f, h⟫_ℝ ^ 2) := by
  rfl

/-- Definitional equation for `qClassicalCoeffB`. -/
theorem qClassicalCoeffB_def (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qClassicalCoeffB q f g h =
      qRegCoeffA f g h * qRegCoeffB f g h * (1 + q) * (1 - ⟪f, h⟫_ℝ ^ 2) /
        (1 - q * ⟪f, h⟫_ℝ ^ 2) := by
  rfl

/-- Definitional equation for `qClassicalCoeffC`. -/
theorem qClassicalCoeffC_def (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qClassicalCoeffC q f g h =
      (qRegCoeffA f g h * qRegCoeffB f g h * (1 - q) * ⟪f, h⟫_ℝ +
        qRegCoeffB f g h ^ 2 * (1 - q * ⟪f, h⟫_ℝ ^ 2)) / (1 - q * ⟪f, h⟫_ℝ ^ 2) := by
  rfl

/-- Definitional equation for `qClassicalCoeffD`. -/
theorem qClassicalCoeffD_def (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qClassicalCoeffD q f g h =
      1 - qClassicalCoeffA q f g h - qClassicalCoeffB q f g h * ⟪f, h⟫_ℝ -
        qClassicalCoeffC q f g h := by
  rfl

/-- Definitional equation for `qClassicalCondVarPoly`. -/
theorem qClassicalCondVarPoly_def (q : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g h : H) (xz : ℝ × ℝ) :
    qClassicalCondVarPoly q f g h xz =
      qClassicalCoeffA q f g h * xz.1 ^ 2 +
        qClassicalCoeffB q f g h * xz.1 * xz.2 +
        qClassicalCoeffC q f g h * xz.2 ^ 2 +
        qClassicalCoeffD q f g h -
        (qRegCoeffA f g h * xz.1 + qRegCoeffB f g h * xz.2) ^ 2 := by
  rfl

/-- Continuity of the conditional variance polynomial `qClassicalCondVarPoly q f g h`. -/
theorem continuous_qClassicalCondVarPoly (q : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g h : H) :
    Continuous (qClassicalCondVarPoly q f g h) := by
  unfold qClassicalCondVarPoly
  fun_prop

/-- Positivity of the denominator $1 - q \langle f, h\rangle^2 > 0$ for `-1 < q < 1` and unit
vectors `f, h`. -/
theorem one_sub_q_mul_inner_sq_pos {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) :
    0 < 1 - q * ⟪f, h⟫_ℝ ^ 2 := by
  have hcs : |⟪f, h⟫_ℝ| ≤ 1 := by simpa [hf, hh] using abs_real_inner_le_norm f h
  have hsq_le : ⟪f, h⟫_ℝ ^ 2 ≤ 1 := by
    have h1 : |⟪f, h⟫_ℝ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa [sq_abs] using h1
  nlinarith [sq_nonneg ⟪f, h⟫_ℝ]

/-- **Factored conditional variance formula** (Bryc 2001, Section 4, Eq. `\lbl{foo1}`):
$$V(x, z) = 1 - a^2 - b^2 - a b \rho \frac{(1 + q)(1 - \rho^2) + 2(1 - q)}{1 - q \rho^2}
  - \frac{a b (1 - q)}{1 - q \rho^2}(z \rho - x)(\rho x - z).$$ -/
theorem qClassicalCondVarPoly_eq_foo1 {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (x z : ℝ) :
    qClassicalCondVarPoly q f g h (x, z) =
      1 - qRegCoeffA f g h ^ 2 - qRegCoeffB f g h ^ 2 -
        qRegCoeffA f g h * qRegCoeffB f g h * ⟪f, h⟫_ℝ *
          (((1 + q) * (1 - ⟪f, h⟫_ℝ ^ 2) + 2 * (1 - q)) / (1 - q * ⟪f, h⟫_ℝ ^ 2)) -
        (qRegCoeffA f g h * qRegCoeffB f g h * (1 - q) / (1 - q * ⟪f, h⟫_ℝ ^ 2)) *
          (z * ⟪f, h⟫_ℝ - x) * (⟪f, h⟫_ℝ * x - z) := by
  have hden : 1 - q * ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_q_mul_inner_sq_pos hq1 hq2 hf hh).ne'
  rw [qClassicalCondVarPoly_def, qClassicalCoeffD_def, qClassicalCoeffA_def, qClassicalCoeffB_def,
    qClassicalCoeffC_def]
  field_simp [hden]
  ring

end Coefficients

/-! ### Section 3.1: Noncommutative Identity `QV-nc` and Theorem `q-reg classic` -/

section TripletTheorem

private lemma qRegVarC_add_quad_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) :
    qRegVarC f g h + qRegCoeffA f g h ^ 2 + qRegCoeffB f g h ^ 2 +
      2 * qRegCoeffA f g h * qRegCoeffB f g h * ⟪f, h⟫_ℝ = 1 := by
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
  rw [qRegVarC_def, hg, one_pow, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
    hff, hhh, real_inner_comm h f]
  ring

private lemma qVacuumExpectation_quad_qHermite_eq {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h]) (n m : ℕ) :
    let X : QFockSpace q H →L[ℂ] QFockSpace q H := qField q f
    let Y : QFockSpace q H →L[ℂ] QFockSpace q H := qField q g
    let Z : QFockSpace q H →L[ℂ] QFockSpace q H := qField q h
    let Hn := Polynomial.aeval X ((qHermite q n).map (algebraMap ℝ ℂ))
    let Hm := Polynomial.aeval Z ((qHermite q m).map (algebraMap ℝ ℂ))
    qVacuumExpectation q H (Hn * Y ^ 2 * Hm) =
      qVacuumExpectation q H (Hn *
        ((qClassicalCoeffA q f g h : ℂ) • X ^ 2 +
          (qClassicalCoeffB q f g h : ℂ) • (X * Z) +
          (qClassicalCoeffC q f g h : ℂ) • Z ^ 2 +
          (qClassicalCoeffD q f g h : ℂ) • 1) * Hm) := by
  intro X Y Z Hn Hm
  have hden : 1 - q * ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_q_mul_inner_sq_pos hq1 hq2 hf hh).ne'
  set a : ℝ := qRegCoeffA f g h
  set b : ℝ := qRegCoeffB f g h
  set c : ℝ := qRegVarC f g h
  set A : ℝ := qClassicalCoeffA q f g h
  set B : ℝ := qClassicalCoeffB q f g h
  set C : ℝ := qClassicalCoeffC q f g h
  set D : ℝ := qClassicalCoeffD q f g h
  set ρ : ℝ := ⟪f, h⟫_ℝ
  have hHn_mem : Hn ∈ qGaussianSubCStarAlg q (Submodule.span ℝ ({f, h} : Set H)) :=
    aeval_map_ofReal_mem_starSubalgebra _
      (qField_mem_qGaussianSubCStarAlg q (Submodule.subset_span (Set.mem_insert f _))) _
  have hHm_mem : Hm ∈ qGaussianSubCStarAlg q (Submodule.span ℝ ({f, h} : Set H)) :=
    aeval_map_ofReal_mem_starSubalgebra _
      (qField_mem_qGaussianSubCStarAlg q (Submodule.subset_span (Set.mem_insert_of_mem f rfl))) _
  have hcond := (qNoncommRegression3_quad hq1.le hq2 hf hh hli g).2 Hn hHn_mem Hm hHm_mem
  rw [hcond]
  have hsq_exp : ((a : ℂ) • X + (b : ℂ) • Z) ^ 2 + (c : ℂ) • 1 =
      (a ^ 2 : ℂ) • X ^ 2 + (b ^ 2 : ℂ) • Z ^ 2 +
      (a * b : ℂ) • (X * Z) + (a * b : ℂ) • (Z * X) + (c : ℂ) • 1 := by
    rw [sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, ← sq, ← sq, ← sq, ← sq, mul_comm (b : ℂ) (a : ℂ)]
    abel
  have hlhs_exp : Hn * (((a : ℂ) • X + (b : ℂ) • Z) ^ 2 + (c : ℂ) • 1) * Hm =
      (a ^ 2 : ℂ) • (Hn * X ^ 2 * Hm) + (b ^ 2 : ℂ) • (Hn * Z ^ 2 * Hm) +
      (a * b : ℂ) • (Hn * X * Z * Hm) + (a * b : ℂ) • (Hn * Z * X * Hm) +
      (c : ℂ) • (Hn * Hm) := by
    rw [hsq_exp]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  have hrhs_exp : Hn *
        ((A : ℂ) • X ^ 2 + (B : ℂ) • (X * Z) + (C : ℂ) • Z ^ 2 + (D : ℂ) • 1) * Hm =
      (A : ℂ) • (Hn * X ^ 2 * Hm) + (B : ℂ) • (Hn * X * Z * Hm) +
      (C : ℂ) • (Hn * Z ^ 2 * Hm) + (D : ℂ) • (Hn * Hm) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  rw [hlhs_exp, hrhs_exp]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [qVacuumExpectation_qHermite_mul_X_sq_mul_qHermite hq1.le hq2 hf hh n m,
    qVacuumExpectation_qHermite_mul_Z_sq_mul_qHermite hq1.le hq2 hf hh m n,
    qVacuumExpectation_qHermite_mul_X_mul_Z_mul_qHermite hq1.le hq2 hf hh n m,
    qVacuumExpectation_qHermite_mul_Z_mul_X_mul_qHermite hq1.le hq2 hf hh n m,
    qVacuumExpectation_qHermite_mul_qHermite hq1.le hq2 hf hh n m]
  have hden' : 1 - q * ⟪f, h⟫_ℝ ^ 2 ≠ 0 := hden
  have hABC1 : A * ρ ^ 2 + B * ρ + C = a ^ 2 * ρ ^ 2 + 2 * a * b * ρ + b ^ 2 := by
    simp only [A, B, C, qClassicalCoeffA_def, qClassicalCoeffB_def, qClassicalCoeffC_def, a, b, ρ]
    field_simp [hden']; ring
  have hABC2 : A + B * ρ + C * ρ ^ 2 = a ^ 2 + 2 * a * b * ρ + b ^ 2 * ρ ^ 2 := by
    simp only [A, B, C, qClassicalCoeffA_def, qClassicalCoeffB_def, qClassicalCoeffC_def, a, b, ρ]
    field_simp [hden']; ring
  have hABC3 : (1 + q) * ρ * (A + C) + B * (q * ρ ^ 2 + 1) =
      (1 + q) * ((a ^ 2 + b ^ 2) * ρ + a * b * (ρ ^ 2 + 1)) := by
    simp only [A, B, C, qClassicalCoeffA_def, qClassicalCoeffB_def, qClassicalCoeffC_def, a, b, ρ]
    field_simp [hden']; ring
  have hD_sum : A + B * ρ + C + D = 1 := by
    simp only [D, qClassicalCoeffD_def, A, B, C, ρ]; ring
  have hc_sum : c + a ^ 2 + b ^ 2 + 2 * a * b * ρ = 1 :=
    qRegVarC_add_quad_eq_one hf hg hh
  by_cases h1 : m = n + 2
  · subst h1
    split_ifs <;> try omega
    have hreal : (a ^ 2 * (ρ ^ (n + 2) * QAnalogue.qFactorial q (n + 2)) +
        b ^ 2 * (ρ ^ n * QAnalogue.qFactorial q (n + 2)) +
        a * b * (ρ ^ (n + 1) * QAnalogue.qFactorial q (n + 2)) +
        a * b * (ρ ^ (n + 1) * QAnalogue.qFactorial q (n + 2)) + c * 0) =
      (A * (ρ ^ (n + 2) * QAnalogue.qFactorial q (n + 2)) +
        B * (ρ ^ (n + 1) * QAnalogue.qFactorial q (n + 2)) +
        C * (ρ ^ n * QAnalogue.qFactorial q (n + 2)) + D * 0) := by
      have hfactor :
          (a ^ 2 * ρ ^ 2 + 2 * a * b * ρ + b ^ 2) * (ρ ^ n * QAnalogue.qFactorial q (n + 2)) =
          (A * ρ ^ 2 + B * ρ + C) * (ρ ^ n * QAnalogue.qFactorial q (n + 2)) := by
        rw [hABC1]
      linear_combination hfactor
    exact_mod_cast hreal
  · by_cases h2 : n = m + 2
    · subst h2
      split_ifs <;> try omega
      have hsub : m + 2 - 2 = m := by omega
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [hsub, hsub1]
      have hreal : (a ^ 2 * (ρ ^ m * QAnalogue.qFactorial q (m + 2)) +
          b ^ 2 * (ρ ^ (m + 2) * QAnalogue.qFactorial q (m + 2)) +
          a * b * (ρ ^ (m + 1) * QAnalogue.qFactorial q (m + 2)) +
          a * b * (ρ ^ (m + 1) * QAnalogue.qFactorial q (m + 2)) + c * 0) =
        (A * (ρ ^ m * QAnalogue.qFactorial q (m + 2)) +
          B * (ρ ^ (m + 1) * QAnalogue.qFactorial q (m + 2)) +
          C * (ρ ^ (m + 2) * QAnalogue.qFactorial q (m + 2)) + D * 0) := by
        have hfactor :
            (a ^ 2 + 2 * a * b * ρ + b ^ 2 * ρ ^ 2) * (ρ ^ m * QAnalogue.qFactorial q (m + 2)) =
            (A + B * ρ + C * ρ ^ 2) * (ρ ^ m * QAnalogue.qFactorial q (m + 2)) := by
          rw [hABC2]
        linear_combination hfactor
      exact_mod_cast hreal
    · by_cases h3 : m = n
      · subst h3
        split_ifs <;> try omega
        · rename_i hm0
          subst hm0
          have hq1_val : QAnalogue.qInt q 1 = 1 := by
            rw [QAnalogue.qInt_succ, QAnalogue.qInt_zero]; simp
          simp only [pow_zero, zero_add, hq1_val, QAnalogue.qInt_zero, add_zero,
            QAnalogue.qFactorial_zero, mul_one]
          have hreal : a ^ 2 * 1 + b ^ 2 * 1 + a * b * ρ + a * b * ρ + c * 1 =
              A * 1 + B * ρ + C * 1 + D * 1 := by
            linarith [hc_sum, hD_sum]
          exact_mod_cast hreal
        · rename_i hmne
          have hpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hmne
          have hpow : ρ ^ m = ρ ^ (m - 1) * ρ := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
          have hqsucc : QAnalogue.qInt q (m + 1) = 1 + q * QAnalogue.qInt q m := by
            rw [QAnalogue.qInt_def, Finset.sum_range_succ', pow_zero, add_comm]
            simp only [pow_succ', ← Finset.mul_sum, ← QAnalogue.qInt_def]
          have hreal :
              (a ^ 2 * (ρ ^ m * (QAnalogue.qInt q (m + 1) + QAnalogue.qInt q m) *
                  QAnalogue.qFactorial q m) +
                b ^ 2 * (ρ ^ m * (QAnalogue.qInt q (m + 1) + QAnalogue.qInt q m) *
                  QAnalogue.qFactorial q m) +
                a * b * (ρ ^ (m - 1) * (QAnalogue.qInt q (m + 1) * ρ ^ 2 + QAnalogue.qInt q m) *
                  QAnalogue.qFactorial q m) +
                a * b * (ρ ^ (m - 1) * ((QAnalogue.qInt q m + 1) * ρ ^ 2 +
                  q * QAnalogue.qInt q m) * QAnalogue.qFactorial q m) +
                c * (ρ ^ m * QAnalogue.qFactorial q m)) =
              (A * (ρ ^ m * (QAnalogue.qInt q (m + 1) + QAnalogue.qInt q m) *
                  QAnalogue.qFactorial q m) +
                B * (ρ ^ (m - 1) * (QAnalogue.qInt q (m + 1) * ρ ^ 2 + QAnalogue.qInt q m) *
                  QAnalogue.qFactorial q m) +
                C * (ρ ^ m * (QAnalogue.qInt q (m + 1) + QAnalogue.qInt q m) *
                  QAnalogue.qFactorial q m) +
                D * (ρ ^ m * QAnalogue.qFactorial q m)) := by
            rw [hpow, hqsucc]
            linear_combination
              ρ ^ (m - 1) * QAnalogue.qFactorial q m *
                (ρ * (hc_sum - hD_sum) - QAnalogue.qInt q m * hABC3)
          exact_mod_cast hreal
      · split_ifs <;> first | omega | simp

/-- **Noncommutative quadratic conditional moment identity** (Bryc 2001, Eq. `\lbl{QV-nc}`):
for `-1 < q < 1`, unit vectors `f, g, h` with `f, h` linearly independent, and arbitrary real
polynomials `P, Q : ℝ[X]`,
$$\mathbb{E}\bigl(P(X_f)\, X_g^2\, Q(X_h)\bigr) =
  \mathbb{E}\bigl(P(X_f)\,(A X_f^2 + B X_f X_h + C X_h^2 + D I)\, Q(X_h)\bigr).$$ -/
theorem qVacuumExpectation_quad_eq_classical_coeffs {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h]) (P Q : ℝ[X]) :
    let X : QFockSpace q H →L[ℂ] QFockSpace q H := qField q f
    let Y : QFockSpace q H →L[ℂ] QFockSpace q H := qField q g
    let Z : QFockSpace q H →L[ℂ] QFockSpace q H := qField q h
    qVacuumExpectation q H
        (Polynomial.aeval X (P.map (algebraMap ℝ ℂ)) * Y ^ 2 *
          Polynomial.aeval Z (Q.map (algebraMap ℝ ℂ))) =
      qVacuumExpectation q H
        (Polynomial.aeval X (P.map (algebraMap ℝ ℂ)) *
          ((qClassicalCoeffA q f g h : ℂ) • X ^ 2 +
            (qClassicalCoeffB q f g h : ℂ) • (X * Z) +
            (qClassicalCoeffC q f g h : ℂ) • Z ^ 2 +
            (qClassicalCoeffD q f g h : ℂ) • 1) *
          Polynomial.aeval Z (Q.map (algebraMap ℝ ℂ))) := by
  intro X Y Z
  obtain ⟨cP, hcP⟩ := exists_eq_sum_qHermite q P
  obtain ⟨cQ, hcQ⟩ := exists_eq_sum_qHermite q Q
  have hC_map : ∀ (r : ℝ) (R : ℝ[X]),
      (C r * R).map (algebraMap ℝ ℂ) = (r : ℂ) • R.map (algebraMap ℝ ℂ) := fun r R ↦ by
    ext k; simp
  rw [hcP, hcQ, Polynomial.map_sum, Polynomial.map_sum, map_sum, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hC_map, hC_map, map_smul, map_smul]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul]
  rw [qVacuumExpectation_quad_qHermite_eq hq1 hq2 hf hg hh hli i j]

/-- **Theorem `\lbl{q-reg classic}`, linear regression (Eq. `\lbl{LR-c}`)**:
if `(X, Y, Z)` is a classical version of the standardized $q$-Gaussian triplet `(X_f, X_g, X_h)`
with `-1 < q < 1` and `f, h` linearly independent, then
$$E(\tilde Y \mid \tilde X, \tilde Z) = a \tilde X + b \tilde Z.$$ -/
theorem classicalRegression3_linear {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    μ[Y | MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ qRegCoeffA f g h * X ω + qRegCoeffB f g h * Z ω := by
  have hcv' := hcv
  rw [isClassicalVersionTriplet_def] at hcv'
  set a : ℝ := qRegCoeffA f g h
  set b : ℝ := qRegCoeffB f g h
  set M : ℝ := 2 / Real.sqrt (1 - q)
  have hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ M := by simpa [M, hf] using hcv.ae_abs_le_fst hq1 hq2
  have hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ M := by simpa [M, hh] using hcv.ae_abs_le_thd hq1 hq2
  have hX_int : Integrable X μ :=
    (hcv'.2.2.2 Polynomial.X 1 1).1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hY_int : Integrable Y μ :=
    (hcv'.2.2.2 1 Polynomial.X 1).1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hZ_int : Integrable Z μ :=
    (hcv'.2.2.2 1 1 Polynomial.X).1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hg_int : Integrable (fun ω ↦ a * X ω + b * Z ω) μ :=
    (hX_int.const_mul a).add (hZ_int.const_mul b)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance]
      (fun ω ↦ a * X ω + b * Z ω) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 := by fun_prop
    exact hcont.measurable.comp (Measurable.of_comap_le le_rfl) |>.stronglyMeasurable
  refine ae_eq_condExp_pair_of_forall_poly_integral_eq hcv'.1 hcv'.2.2.1 hX_bd hZ_bd
    hY_int hg_int hg_meas fun P Q ↦ ?_
  have hlhs_eq : ∫ ω, P.eval (X ω) * Q.eval (Z ω) * Y ω ∂μ =
      ∫ ω, P.eval (X ω) * Y ω * Q.eval (Z ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  have hPX : Integrable (fun ω ↦ (P * Polynomial.X).eval (X ω) * Q.eval (Z ω)) μ :=
    (hcv'.2.2.2 (P * Polynomial.X) 1 Q).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, mul_one])
  have hQX : Integrable (fun ω ↦ P.eval (X ω) * (Polynomial.X * Q).eval (Z ω)) μ :=
    (hcv'.2.2.2 P 1 (Polynomial.X * Q)).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, mul_one])
  have hrhs_eq : ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (a * X ω + b * Z ω) ∂μ =
      a * ∫ ω, (P * Polynomial.X).eval (X ω) * Q.eval (Z ω) ∂μ +
      b * ∫ ω, P.eval (X ω) * (Polynomial.X * Q).eval (Z ω) ∂μ := by
    have hfun : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (a * X ω + b * Z ω)) =
        fun ω ↦ a * ((P * Polynomial.X).eval (X ω) * Q.eval (Z ω)) +
          b * (P.eval (X ω) * (Polynomial.X * Q).eval (Z ω)) := by
      ext ω; simp only [eval_mul, eval_X]; ring
    rw [hfun, integral_add (hPX.const_mul a) (hQX.const_mul b),
      integral_const_mul, integral_const_mul]
  rw [hlhs_eq, hrhs_eq]
  have h1 := (hcv'.2.2.2 P Polynomial.X Q).2
  have h2 := (hcv'.2.2.2 (P * Polynomial.X) 1 Q).2
  have h3 := (hcv'.2.2.2 P 1 (Polynomial.X * Q)).2
  have hP_mem : Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) ∈
      qGaussianSubCStarAlg q (Submodule.span ℝ ({f, h} : Set H)) :=
    aeval_map_ofReal_mem_starSubalgebra _
      (qField_mem_qGaussianSubCStarAlg q (Submodule.subset_span (Set.mem_insert f _))) P
  have hQ_mem : Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ)) ∈
      qGaussianSubCStarAlg q (Submodule.span ℝ ({f, h} : Set H)) :=
    aeval_map_ofReal_mem_starSubalgebra _
      (qField_mem_qGaussianSubCStarAlg q (Submodule.subset_span (Set.mem_insert_of_mem f rfl))) Q
  have hnc := (qNoncommRegression3_linear hq1.le hq2 hf hh hli g).2 _ hP_mem _ hQ_mem
  simp only [Polynomial.map_X, Polynomial.aeval_X, eval_X] at h1
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one, map_mul, map_one,
    Polynomial.aeval_X, mul_one, eval_one] at h2 h3
  have hcomb : ((∫ ω, P.eval (X ω) * Y ω * Q.eval (Z ω) ∂μ : ℝ) : ℂ) =
      ((a * ∫ ω, (P * Polynomial.X).eval (X ω) * Q.eval (Z ω) ∂μ +
        b * ∫ ω, P.eval (X ω) * (Polynomial.X * Q).eval (Z ω) ∂μ : ℝ) : ℂ) := by
    rw [← h1, hnc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, map_add, map_smul, map_smul]
    have ht3 : Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) * qField q h *
        Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ)) =
        Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) *
        (qField q h * Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ))) := by
      rw [mul_assoc]
    rw [ht3, h2, h3]
    simp only [a, b, smul_eq_mul]
    push_cast
    rfl
  exact Complex.ofReal_injective hcomb

/-- **Theorem `\lbl{q-reg classic}`, quadratic conditional moment (Eq. `\lbl{QV-c}`)**:
if `(X, Y, Z)` is a classical version of the standardized $q$-Gaussian triplet `(X_f, X_g, X_h)`
with `-1 < q < 1` and `f, h` linearly independent, then
$$E(\tilde Y^2 \mid \tilde X, \tilde Z) =
  A \tilde X^2 + B \tilde X \tilde Z + C \tilde Z^2 + D.$$ -/
theorem classicalRegression3_quad {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    μ[fun ω ↦ Y ω ^ 2 | MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ qClassicalCoeffA q f g h * X ω ^ 2 +
        qClassicalCoeffB q f g h * X ω * Z ω +
        qClassicalCoeffC q f g h * Z ω ^ 2 +
        qClassicalCoeffD q f g h := by
  have hcv' := hcv
  rw [isClassicalVersionTriplet_def] at hcv'
  set A : ℝ := qClassicalCoeffA q f g h
  set B : ℝ := qClassicalCoeffB q f g h
  set C : ℝ := qClassicalCoeffC q f g h
  set D : ℝ := qClassicalCoeffD q f g h
  set M : ℝ := 2 / Real.sqrt (1 - q)
  have hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ M := by simpa [M, hf] using hcv.ae_abs_le_fst hq1 hq2
  have hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ M := by simpa [M, hh] using hcv.ae_abs_le_thd hq1 hq2
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    (hcv'.2.2.2 1 (Polynomial.X ^ 2) 1).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [eval_one, eval_pow, eval_X, one_mul, mul_one])
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ :=
    (hcv'.2.2.2 (Polynomial.X ^ 2) 1 1).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_pow, eval_X, mul_one])
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) μ :=
    (hcv'.2.2.2 Polynomial.X 1 Polynomial.X).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_X, mul_one])
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    (hcv'.2.2.2 1 1 (Polynomial.X ^ 2)).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_pow, eval_X, one_mul])
  have hBXZ_int : Integrable (fun ω ↦ B * X ω * Z ω) μ :=
    (hXZ_int.const_mul B).congr (Filter.Eventually.of_forall fun ω ↦ by ring)
  have hg_int : Integrable (fun ω ↦ A * X ω ^ 2 + B * X ω * Z ω + C * Z ω ^ 2 + D) μ :=
    (((hX2_int.const_mul A).add hBXZ_int).add (hZ2_int.const_mul C)).add (integrable_const D)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance]
      (fun ω ↦ A * X ω ^ 2 + B * X ω * Z ω + C * Z ω ^ 2 + D) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 + D := by
      fun_prop
    exact hcont.measurable.comp (Measurable.of_comap_le le_rfl) |>.stronglyMeasurable
  refine ae_eq_condExp_pair_of_forall_poly_integral_eq hcv'.1 hcv'.2.2.1 hX_bd hZ_bd
    hY2_int hg_int hg_meas fun P Q ↦ ?_
  have hlhs_eq : ∫ ω, P.eval (X ω) * Q.eval (Z ω) * Y ω ^ 2 ∂μ =
      ∫ ω, P.eval (X ω) * Y ω ^ 2 * Q.eval (Z ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  have h1 := (hcv'.2.2.2 P (Polynomial.X ^ 2) Q).2
  have hA := hcv'.2.2.2 (P * Polynomial.X ^ 2) 1 Q
  have hB := hcv'.2.2.2 (P * Polynomial.X) 1 (Polynomial.X * Q)
  have hC := hcv'.2.2.2 P 1 (Polynomial.X ^ 2 * Q)
  have hD := hcv'.2.2.2 P 1 Q
  have hA_int : Integrable (fun ω ↦ (P * Polynomial.X ^ 2).eval (X ω) * Q.eval (Z ω)) μ :=
    hA.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, mul_one])
  have hB_int : Integrable
      (fun ω ↦ (P * Polynomial.X).eval (X ω) * (Polynomial.X * Q).eval (Z ω)) μ :=
    hB.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, mul_one])
  have hC_int : Integrable (fun ω ↦ P.eval (X ω) * (Polynomial.X ^ 2 * Q).eval (Z ω)) μ :=
    hC.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, mul_one])
  have hD_int : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω)) μ :=
    hD.1.congr (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, mul_one])
  have hrhs_eq :
      ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (A * X ω ^ 2 + B * X ω * Z ω + C * Z ω ^ 2 + D) ∂μ =
        A * ∫ ω, (P * Polynomial.X ^ 2).eval (X ω) * Q.eval (Z ω) ∂μ +
        B * ∫ ω, (P * Polynomial.X).eval (X ω) * (Polynomial.X * Q).eval (Z ω) ∂μ +
        C * ∫ ω, P.eval (X ω) * (Polynomial.X ^ 2 * Q).eval (Z ω) ∂μ +
        D * ∫ ω, P.eval (X ω) * Q.eval (Z ω) ∂μ := by
    let fA : Ω → ℝ := fun ω ↦ A * ((P * Polynomial.X ^ 2).eval (X ω) * Q.eval (Z ω))
    let fB : Ω → ℝ := fun ω ↦ B * ((P * Polynomial.X).eval (X ω) * (Polynomial.X * Q).eval (Z ω))
    let fC : Ω → ℝ := fun ω ↦ C * (P.eval (X ω) * (Polynomial.X ^ 2 * Q).eval (Z ω))
    let fD : Ω → ℝ := fun ω ↦ D * (P.eval (X ω) * Q.eval (Z ω))
    have hfA : Integrable fA μ := hA_int.const_mul A
    have hfB : Integrable fB μ := hB_int.const_mul B
    have hfC : Integrable fC μ := hC_int.const_mul C
    have hfD : Integrable fD μ := hD_int.const_mul D
    have hfAB : Integrable (fun ω ↦ fA ω + fB ω) μ := hfA.add hfB
    have hfABC : Integrable (fun ω ↦ fA ω + fB ω + fC ω) μ := hfAB.add hfC
    have hfun : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) *
          (A * X ω ^ 2 + B * X ω * Z ω + C * Z ω ^ 2 + D)) =
        fun ω ↦ ((fA ω + fB ω) + fC ω) + fD ω := by
      ext ω; simp only [fA, fB, fC, fD, eval_mul, eval_pow, eval_X]; ring
    rw [hfun, integral_add hfABC hfD, integral_add hfAB hfC, integral_add hfA hfB]
    simp only [fA, fB, fC, fD, integral_const_mul]
  rw [hlhs_eq, hrhs_eq]
  have hnc := qVacuumExpectation_quad_eq_classical_coeffs hq1 hq2 hf hg hh hli P Q
  have h1' := h1
  have hA' := hA.2
  have hB' := hB.2
  have hC' := hC.2
  have hD' := hD.2
  simp only [Polynomial.map_pow, Polynomial.map_X, map_pow, Polynomial.aeval_X,
    eval_pow, eval_X] at h1'
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    map_mul, map_pow, map_one, Polynomial.aeval_X, mul_one, eval_one] at hA' hB' hC' hD'
  have hcomb : ((∫ ω, P.eval (X ω) * Y ω ^ 2 * Q.eval (Z ω) ∂μ : ℝ) : ℂ) =
      ((A * ∫ ω, (P * Polynomial.X ^ 2).eval (X ω) * Q.eval (Z ω) ∂μ +
        B * ∫ ω, (P * Polynomial.X).eval (X ω) * (Polynomial.X * Q).eval (Z ω) ∂μ +
        C * ∫ ω, P.eval (X ω) * (Polynomial.X ^ 2 * Q).eval (Z ω) ∂μ +
        D * ∫ ω, P.eval (X ω) * Q.eval (Z ω) ∂μ : ℝ) : ℂ) := by
    rw [← h1', hnc]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, map_add, map_smul]
    have htB : Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) *
        (qField q f * qField q h) *
        Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ)) =
        Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) * qField q f *
        (qField q h * Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ))) := by
      simp only [mul_assoc]
    have htC : Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) * qField q h ^ 2 *
        Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ)) =
        Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) *
        (qField q h ^ 2 * Polynomial.aeval (qField q h) (Q.map (algebraMap ℝ ℂ))) := by
      rw [mul_assoc]
    rw [htB, htC, hA', hB', hC', hD']
    simp only [A, B, C, D, smul_eq_mul]
    push_cast
    rfl
  exact Complex.ofReal_injective hcomb

/-- **Conditional variance identity (`E[Y^2 | X, Z] - (E[Y | X, Z])^2` form)**:
for a classical version `(X, Y, Z)` of `(X_f, X_g, X_h)` with `-1 < q < 1` and linearly
independent unit vectors `f, h`,
$$E(\tilde Y^2 \mid \tilde X, \tilde Z) - \bigl(E(\tilde Y \mid \tilde X, \tilde Z)\bigr)^2 =
  V(\tilde X, \tilde Z).$$ -/
theorem classicalCondVar3_sub_sq_eq {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    (fun ω ↦ μ[fun ω' ↦ Y ω' ^ 2 | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω -
      (μ[Y | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω) ^ 2) =ᵐ[μ]
      fun ω ↦ qClassicalCondVarPoly q f g h (X ω, Z ω) := by
  filter_upwards [classicalRegression3_quad hq1 hq2 hf hg hh hli hcv,
    classicalRegression3_linear hq1 hq2 hf hh hli hcv] with ω h2 h1
  rw [h2, h1, qClassicalCondVarPoly_def]

/-- **Conditional variance identity (`E[(Y - E[Y | X, Z])^2 | X, Z]` form)**:
for a classical version `(X, Y, Z)` of `(X_f, X_g, X_h)` with `-1 < q < 1` and linearly
independent unit vectors `f, h`,
$$E\bigl((\tilde Y - E(\tilde Y \mid \tilde X, \tilde Z))^2 \mid \tilde X, \tilde Z\bigr) =
  V(\tilde X, \tilde Z).$$ -/
theorem classicalCondVar3_eq {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h])
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ} (hcv : IsClassicalVersionTriplet (q := q) f g h μ X Y Z) :
    μ[fun ω ↦ (Y ω - μ[Y | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω) ^ 2 |
        MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] =ᵐ[μ]
      fun ω ↦ qClassicalCondVarPoly q f g h (X ω, Z ω) := by
  have hcv' := hcv
  rw [isClassicalVersionTriplet_def] at hcv'
  set a : ℝ := qRegCoeffA f g h
  set b : ℝ := qRegCoeffB f g h
  let L : Ω → ℝ := fun ω ↦ a * X ω + b * Z ω
  have hlin : μ[Y | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] =ᵐ[μ] L :=
    classicalRegression3_linear hq1 hq2 hf hh hli hcv
  have hcongr : μ[fun ω ↦ (Y ω -
        μ[Y | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω) ^ 2 |
        MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] =ᵐ[μ]
      μ[fun ω ↦ (Y ω - L ω) ^ 2 |
        MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] :=
    condExp_congr_ae (by filter_upwards [hlin] with ω hω; rw [hω])
  refine hcongr.trans ?_
  set M : ℝ := 2 / Real.sqrt (1 - q)
  have hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ M := by simpa [M, hf] using hcv.ae_abs_le_fst hq1 hq2
  have hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ M := by simpa [M, hh] using hcv.ae_abs_le_thd hq1 hq2
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    (hcv'.2.2.2 1 (Polynomial.X ^ 2) 1).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [eval_one, eval_pow, eval_X, one_mul, mul_one])
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ :=
    (hcv'.2.2.2 (Polynomial.X ^ 2) 1 1).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_pow, eval_X, mul_one])
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) μ :=
    (hcv'.2.2.2 Polynomial.X 1 Polynomial.X).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_X, mul_one])
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    (hcv'.2.2.2 1 1 (Polynomial.X ^ 2)).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_pow, eval_X, one_mul])
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ :=
    (hcv'.2.2.2 Polynomial.X Polynomial.X 1).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_X, mul_one])
  have hYZ_int : Integrable (fun ω ↦ Y ω * Z ω) μ :=
    (hcv'.2.2.2 1 Polynomial.X Polynomial.X).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_X, one_mul])
  have hL2_int : Integrable (fun ω ↦ L ω ^ 2) μ := by
    have hfun : (fun ω ↦ L ω ^ 2) =
        fun ω ↦ a ^ 2 * X ω ^ 2 + (2 * a * b) * (X ω * Z ω) + b ^ 2 * Z ω ^ 2 := by
      ext ω; simp only [L]; ring
    rw [hfun]
    exact ((hX2_int.const_mul (a ^ 2)).add (hXZ_int.const_mul (2 * a * b))).add
      (hZ2_int.const_mul (b ^ 2))
  have hYL_int : Integrable (fun ω ↦ (Y ω - L ω) ^ 2) μ := by
    have hfun : (fun ω ↦ (Y ω - L ω) ^ 2) =
        fun ω ↦ Y ω ^ 2 - 2 * a * (X ω * Y ω) - 2 * b * (Y ω * Z ω) + L ω ^ 2 := by
      ext ω; simp only [L]; ring
    rw [hfun]
    exact ((hY2_int.sub (hXY_int.const_mul (2 * a))).sub (hYZ_int.const_mul (2 * b))).add hL2_int
  have hV_int : Integrable (fun ω ↦ qClassicalCondVarPoly q f g h (X ω, Z ω)) μ := by
    have hfun : (fun ω ↦ qClassicalCondVarPoly q f g h (X ω, Z ω)) =
        fun ω ↦ (qClassicalCoeffA q f g h * X ω ^ 2 +
          qClassicalCoeffB q f g h * (X ω * Z ω) +
          qClassicalCoeffC q f g h * Z ω ^ 2 + qClassicalCoeffD q f g h) - L ω ^ 2 := by
      ext ω; simp only [qClassicalCondVarPoly_def, L]; ring
    rw [hfun]
    exact ((((hX2_int.const_mul _).add (hXZ_int.const_mul _)).add (hZ2_int.const_mul _)).add
      (integrable_const _)).sub hL2_int
  have hV_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance]
      (fun ω ↦ qClassicalCondVarPoly q f g h (X ω, Z ω)) :=
    ((continuous_qClassicalCondVarPoly q f g h).measurable.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  refine ae_eq_condExp_pair_of_forall_poly_integral_eq hcv'.1 hcv'.2.2.1 hX_bd hZ_bd
    hYL_int hV_int hV_meas fun P Q ↦ ?_
  have hquad := classicalRegression3_quad hq1 hq2 hf hg hh hli hcv
  have hmXZ : MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance ≤
      ‹MeasurableSpace Ω› := (hcv'.1.prodMk hcv'.2.2.1).comap_le
  have hPQ_int_Y2 : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * Y ω ^ 2) μ :=
    (hcv'.2.2.2 P (Polynomial.X ^ 2) Q).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_pow, eval_X]; ring)
  have hPQ_int_XY : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (X ω * Y ω)) μ :=
    (hcv'.2.2.2 (P * Polynomial.X) Polynomial.X Q).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_mul, eval_X]; ring)
  have hPQ_int_YZ : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (Y ω * Z ω)) μ :=
    (hcv'.2.2.2 P Polynomial.X (Polynomial.X * Q)).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_mul, eval_X]; ring)
  have hPQ_int_L2 : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * L ω ^ 2) μ := by
    have h1 := (hcv'.2.2.2 (P * Polynomial.X ^ 2) 1 Q).1
    have h2 := (hcv'.2.2.2 (P * Polynomial.X) 1 (Polynomial.X * Q)).1
    have h3 := (hcv'.2.2.2 P 1 (Polynomial.X ^ 2 * Q)).1
    have hfun : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * L ω ^ 2) =
        fun ω ↦ a ^ 2 * ((P * Polynomial.X ^ 2).eval (X ω) * (1 : ℝ[X]).eval (Y ω) * Q.eval (Z ω)) +
          (2 * a * b) * ((P * Polynomial.X).eval (X ω) * (1 : ℝ[X]).eval (Y ω) *
            (Polynomial.X * Q).eval (Z ω)) +
          b ^ 2 * (P.eval (X ω) * (1 : ℝ[X]).eval (Y ω) * (Polynomial.X ^ 2 * Q).eval (Z ω)) := by
      ext ω; simp only [L, eval_mul, eval_pow, eval_X, eval_one, mul_one]; ring
    rw [hfun]
    exact ((h1.const_mul (a ^ 2)).add (h2.const_mul (2 * a * b))).add (h3.const_mul (b ^ 2))
  have hPQ_int_Q : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) *
      (qClassicalCoeffA q f g h * X ω ^ 2 + qClassicalCoeffB q f g h * X ω * Z ω +
        qClassicalCoeffC q f g h * Z ω ^ 2 + qClassicalCoeffD q f g h)) μ := by
    have h1 := (hcv'.2.2.2 (P * Polynomial.X ^ 2) 1 Q).1
    have h2 := (hcv'.2.2.2 (P * Polynomial.X) 1 (Polynomial.X * Q)).1
    have h3 := (hcv'.2.2.2 P 1 (Polynomial.X ^ 2 * Q)).1
    have h4 := (hcv'.2.2.2 P 1 Q).1
    have hfun : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) *
          (qClassicalCoeffA q f g h * X ω ^ 2 + qClassicalCoeffB q f g h * X ω * Z ω +
            qClassicalCoeffC q f g h * Z ω ^ 2 + qClassicalCoeffD q f g h)) =
        fun ω ↦ qClassicalCoeffA q f g h *
            ((P * Polynomial.X ^ 2).eval (X ω) * (1 : ℝ[X]).eval (Y ω) * Q.eval (Z ω)) +
          qClassicalCoeffB q f g h *
            ((P * Polynomial.X).eval (X ω) * (1 : ℝ[X]).eval (Y ω) *
              (Polynomial.X * Q).eval (Z ω)) +
          qClassicalCoeffC q f g h *
            (P.eval (X ω) * (1 : ℝ[X]).eval (Y ω) * (Polynomial.X ^ 2 * Q).eval (Z ω)) +
          qClassicalCoeffD q f g h *
            (P.eval (X ω) * (1 : ℝ[X]).eval (Y ω) * Q.eval (Z ω)) := by
      ext ω; simp only [eval_mul, eval_pow, eval_X, eval_one, mul_one]; ring
    rw [hfun]
    exact (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)
  have htest_cond : ∀ (R S : ℝ[X]) {U V : Ω → ℝ}
      (hU_int : Integrable U μ)
      (hU_eq : μ[U | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] =ᵐ[μ] V)
      (hRSU : Integrable (fun ω ↦ R.eval (X ω) * S.eval (Z ω) * U ω) μ),
      ∫ ω, R.eval (X ω) * S.eval (Z ω) * U ω ∂μ =
        ∫ ω, R.eval (X ω) * S.eval (Z ω) * V ω ∂μ := by
    intro R S U V hU_int hU_eq hRSU
    have hRS_meas :
        StronglyMeasurable[MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance]
          (fun ω ↦ R.eval (X ω) * S.eval (Z ω)) := by
      have hcont : Continuous fun p : ℝ × ℝ ↦ R.eval p.1 * S.eval p.2 :=
        (R.continuous.comp continuous_fst).mul (S.continuous.comp continuous_snd)
      exact (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    calc
      ∫ ω, R.eval (X ω) * S.eval (Z ω) * U ω ∂μ
        = ∫ ω, μ[fun ω' ↦ R.eval (X ω') * S.eval (Z ω') * U ω' |
            MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω ∂μ :=
          (integral_condExp hmXZ).symm
      _ = ∫ ω, R.eval (X ω) * S.eval (Z ω) *
            μ[U | MeasurableSpace.comap (fun ω' ↦ (X ω', Z ω')) inferInstance] ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hRS_meas hRSU hU_int)
      _ = ∫ ω, R.eval (X ω) * S.eval (Z ω) * V ω ∂μ :=
          integral_congr_ae (by filter_upwards [hU_eq] with ω hω; rw [hω])
  have hY_int : Integrable Y μ :=
    (hcv'.2.2.2 1 Polynomial.X 1).1.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hY2_eq := htest_cond P Q hY2_int hquad hPQ_int_Y2
  have hXY_eq : ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (X ω * Y ω) ∂μ =
      ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (X ω * L ω) ∂μ := by
    have h1 : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (X ω * Y ω)) =
        fun ω ↦ (P * Polynomial.X).eval (X ω) * Q.eval (Z ω) * Y ω := by
      ext ω; simp only [eval_mul, eval_X]; ring
    have h2 : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (X ω * L ω)) =
        fun ω ↦ (P * Polynomial.X).eval (X ω) * Q.eval (Z ω) * L ω := by
      ext ω; simp only [eval_mul, eval_X]; ring
    rw [h1, h2]
    exact htest_cond (P * Polynomial.X) Q hY_int hlin (h1 ▸ hPQ_int_XY)
  have hYZ_eq : ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (Y ω * Z ω) ∂μ =
      ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (Z ω * L ω) ∂μ := by
    have h1 : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (Y ω * Z ω)) =
        fun ω ↦ P.eval (X ω) * (Polynomial.X * Q).eval (Z ω) * Y ω := by
      ext ω; simp only [eval_mul, eval_X]; ring
    have h2 : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (Z ω * L ω)) =
        fun ω ↦ P.eval (X ω) * (Polynomial.X * Q).eval (Z ω) * L ω := by
      ext ω; simp only [eval_mul, eval_X]; ring
    rw [h1, h2]
    exact htest_cond P (Polynomial.X * Q) hY_int hlin (h1 ▸ hPQ_int_YZ)
  have hXL_int' : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (X ω * L ω)) μ := by
    have ha_int := (hcv'.2.2.2 (P * Polynomial.X ^ 2) 1 Q).1
    have hb_int := (hcv'.2.2.2 (P * Polynomial.X) 1 (Polynomial.X * Q)).1
    have hfun : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (X ω * L ω)) =
        fun ω ↦ a * ((P * Polynomial.X ^ 2).eval (X ω) * (1 : ℝ[X]).eval (Y ω) * Q.eval (Z ω)) +
          b * ((P * Polynomial.X).eval (X ω) * (1 : ℝ[X]).eval (Y ω) *
            (Polynomial.X * Q).eval (Z ω)) := by
      ext ω; simp only [L, eval_mul, eval_pow, eval_X, eval_one, mul_one]; ring
    rw [hfun]
    exact (ha_int.const_mul a).add (hb_int.const_mul b)
  have hZL_int' : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (Z ω * L ω)) μ := by
    have ha_int := (hcv'.2.2.2 (P * Polynomial.X) 1 (Polynomial.X * Q)).1
    have hb_int := (hcv'.2.2.2 P 1 (Polynomial.X ^ 2 * Q)).1
    have hfun : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (Z ω * L ω)) =
        fun ω ↦ a * ((P * Polynomial.X).eval (X ω) * (1 : ℝ[X]).eval (Y ω) *
            (Polynomial.X * Q).eval (Z ω)) +
          b * (P.eval (X ω) * (1 : ℝ[X]).eval (Y ω) * (Polynomial.X ^ 2 * Q).eval (Z ω)) := by
      ext ω; simp only [L, eval_mul, eval_pow, eval_X, eval_one, mul_one]; ring
    rw [hfun]
    exact (ha_int.const_mul a).add (hb_int.const_mul b)
  have hlhs_split : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * (Y ω - L ω) ^ 2) =
      fun ω ↦ ((P.eval (X ω) * Q.eval (Z ω) * Y ω ^ 2 -
        2 * a * (P.eval (X ω) * Q.eval (Z ω) * (X ω * Y ω))) -
        2 * b * (P.eval (X ω) * Q.eval (Z ω) * (Y ω * Z ω))) +
        P.eval (X ω) * Q.eval (Z ω) * L ω ^ 2 := by
    ext ω; simp only [L]; ring
  have hrhs_split : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) *
        qClassicalCondVarPoly q f g h (X ω, Z ω)) =
      fun ω ↦ P.eval (X ω) * Q.eval (Z ω) *
        (qClassicalCoeffA q f g h * X ω ^ 2 + qClassicalCoeffB q f g h * X ω * Z ω +
          qClassicalCoeffC q f g h * Z ω ^ 2 + qClassicalCoeffD q f g h) -
        P.eval (X ω) * Q.eval (Z ω) * L ω ^ 2 := by
    ext ω; simp only [qClassicalCondVarPoly_def, L]; ring
  have hL2_id : (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * L ω ^ 2) =
      fun ω ↦ a * (P.eval (X ω) * Q.eval (Z ω) * (X ω * L ω)) +
        b * (P.eval (X ω) * Q.eval (Z ω) * (Z ω * L ω)) := by
    ext ω; simp only [L]; ring
  have hL2_int_eq : ∫ ω, P.eval (X ω) * Q.eval (Z ω) * L ω ^ 2 ∂μ =
      a * ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (X ω * L ω) ∂μ +
      b * ∫ ω, P.eval (X ω) * Q.eval (Z ω) * (Z ω * L ω) ∂μ := by
    rw [hL2_id, integral_add (hXL_int'.const_mul a) (hZL_int'.const_mul b),
      integral_const_mul, integral_const_mul]
  have hsub1_int : Integrable (fun ω ↦ P.eval (X ω) * Q.eval (Z ω) * Y ω ^ 2 -
      2 * a * (P.eval (X ω) * Q.eval (Z ω) * (X ω * Y ω))) μ :=
    hPQ_int_Y2.sub (hPQ_int_XY.const_mul (2 * a))
  have hsub2_int : Integrable (fun ω ↦ (P.eval (X ω) * Q.eval (Z ω) * Y ω ^ 2 -
      2 * a * (P.eval (X ω) * Q.eval (Z ω) * (X ω * Y ω))) -
      2 * b * (P.eval (X ω) * Q.eval (Z ω) * (Y ω * Z ω))) μ :=
    hsub1_int.sub (hPQ_int_YZ.const_mul (2 * b))
  rw [hlhs_split, hrhs_split,
    integral_add hsub2_int hPQ_int_L2,
    integral_sub hsub1_int (hPQ_int_YZ.const_mul (2 * b)),
    integral_sub hPQ_int_Y2 (hPQ_int_XY.const_mul (2 * a)),
    integral_const_mul, integral_const_mul,
    integral_sub hPQ_int_Q hPQ_int_L2,
    hY2_eq, hXY_eq, hYZ_eq, hL2_int_eq]
  ring

end TripletTheorem

end Papers.arxiv_math_0009023
