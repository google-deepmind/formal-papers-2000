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
public import Papers.arxiv_math_0009023.QBrownianMotion

import Papers.arxiv_math_0009023.MarkovTriplet

/-!
# Counterexample to Printed Proposition `\lbl{WWW}` and Non-Vacuity Witness for $q$-Brownian Motion

Formalization of the explicit three-point Markov realization of $q$-Brownian motion on
`T = {1, 2, 4}` for Włodzimierz Bryc, *Classical Versions of $q$-Gaussian Processes: Conditional
Moments and Bell's Inequality*, Comm. Math. Phys. 219 (2001), pp. 259–270 (`arXiv:math/0009023`),
under standard Lean axioms:

1. **Printed-formula counterexample**: `proposition_WWW_printed_counterexample` constructing a
   genuine classical version of $q$-Brownian motion on `{1, 2, 4}` for every `-1 < q < 1` and
   refuting the printed formula containing $(t \tilde{X}_t - t_n \tilde{X}_{t_n})$.
2. **Non-vacuity witness**: `exists_qBrownian_classicalVersion_nonvacuous` showing that for every
   `-1 < q < 1`, there exist a time set `T`, covariance realization `h`, probability measure `μ`,
   classical version `X`, and positive times $0 < t_1 < s < t$ jointly satisfying all hypotheses
   of `qBrownian_condExp_linear`, `qBrownian_condExp_quad`, `qBrownian_condVar`, and
   `qBrownian_not_indepIncrements`.

## Main declarations

* `Papers.arxiv_math_0009023.proposition_WWW_printed_counterexample`: counterexample to the
  printed formula in Proposition `\lbl{WWW}`.
* `Papers.arxiv_math_0009023.exists_qBrownian_classicalVersion_nonvacuous`: unconditional
  non-vacuity witness for the Section 3.2 $q$-Brownian motion results.

## Source correspondence

* `main.tex`: Section 3.2, Proposition `\lbl{WWW}`
  (lines 769–782).

## Formalization notes

* Section 3.2, Proposition `\lbl{WWW}` (`arXiv:math/0009023v3` `main.tex` lines 769–782):
  the superseded 2001 *Comm. Math. Phys.* printed version contained
  $(t \tilde{X}_t - t_n \tilde{X}_{t_n})$ with $t$ and $t_n$ transposed; the exact conditional
  variance has $(t_n \tilde{X}_t - t \tilde{X}_{t_n})$, proved in `qBrownian_condVar` (matching
  `arXiv:math/0009023v3` directly), while the 2001 printed formula is refuted in
  `proposition_WWW_printed_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace Polynomial

/-! ### Three-Point Markov Realization and Counterexample to Printed Proposition `\lbl{WWW}` -/

section Counterexample

private lemma norm_h_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) (u : T) :
    ‖h u‖ ^ 2 = (u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, hcov u u, min_self]

private lemma norm_h_eq_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) (u : T) :
    ‖h u‖ = Real.sqrt (u : ℝ) := by
  rw [← norm_h_sq_eq hcov u, Real.sqrt_sq (norm_nonneg _)]

private lemma aeval_comp_smul_X {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (u : H) (Q : ℝ[X]) :
    aeval (qField q (c • u)) (Q.map (algebraMap ℝ ℂ)) =
      aeval (qField q u) ((Q.comp (C c * Polynomial.X)).map (algebraMap ℝ ℂ)) := by
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.aeval_comp, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, qField_smul]
  rfl

private lemma threePoint_strictMono_three {T : Set ℝ} {t₁ t₂ t₄ : T}
    (ht_cases : ∀ u : T, u = t₁ ∨ u = t₂ ∨ u = t₄)
    (ht1 : (t₁ : ℝ) = 1) (ht2 : (t₂ : ℝ) = 2) (ht4 : (t₄ : ℝ) = 4)
    {us : Fin 3 → T} (hus : StrictMono us) :
    us 0 = t₁ ∧ us 1 = t₂ ∧ us 2 = t₄ := by
  have h01 : (us 0 : ℝ) < (us 1 : ℝ) := hus (by decide : (0 : Fin 3) < 1)
  have h12 : (us 1 : ℝ) < (us 2 : ℝ) := hus (by decide : (1 : Fin 3) < 2)
  have h_u1 : us 1 = t₂ := by
    rcases ht_cases (us 1) with h1 | h1 | h1
    · exfalso; rcases ht_cases (us 0) with h0 | h0 | h0 <;>
        (simp only [h0, h1, ht1, ht2, ht4] at h01; norm_num at h01)
    · exact h1
    · exfalso; rcases ht_cases (us 2) with h2 | h2 | h2 <;>
        (simp only [h1, h2, ht1, ht2, ht4] at h12; norm_num at h12)
  have h_u0 : us 0 = t₁ := by
    rcases ht_cases (us 0) with h0 | h0 | h0
    · exact h0
    · exfalso; rw [h0, h_u1, ht2] at h01; linarith
    · exfalso; rw [h0, h_u1, ht2, ht4] at h01; linarith
  have h_u2 : us 2 = t₄ := by
    rcases ht_cases (us 2) with h2 | h2 | h2
    · exfalso; rw [h_u1, h2, ht1, ht2] at h12; linarith
    · exfalso; rw [h_u1, h2, ht2] at h12; linarith
    · exact h2
  exact ⟨h_u0, h_u1, h_u2⟩

private lemma qBrownian_threePoint_isClassical {q : ℝ}
    {T : Set ℝ} {t₁ t₂ t₄ : T} (ht_cases : ∀ u : T, u = t₁ ∨ u = t₂ ∨ u = t₄)
    (ht1 : (t₁ : ℝ) = 1) (ht2 : (t₂ : ℝ) = 2) (ht4 : (t₄ : ℝ) = 4)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ}
    (hX_meas : ∀ u : T, Measurable (X u))
    (h3 : ∀ Q₁ Q₂ Q₃ : ℝ[X],
      Integrable (fun p ↦ Q₁.eval (X t₁ p) * Q₂.eval (X t₂ p) * Q₃.eval (X t₄ p)) μ ∧
      qVacuumExpectation q H
          (aeval (qField q (h t₁)) (Q₁.map (algebraMap ℝ ℂ)) *
            aeval (qField q (h t₂)) (Q₂.map (algebraMap ℝ ℂ)) *
            aeval (qField q (h t₄)) (Q₃.map (algebraMap ℝ ℂ))) =
        ((∫ p, Q₁.eval (X t₁ p) * Q₂.eval (X t₂ p) * Q₃.eval (X t₄ p) ∂μ : ℝ) : ℂ)) :
    IsClassicalVersion (q := q) h μ X := by
  rw [isClassicalVersion_def]
  refine ⟨hX_meas, fun k us hus P ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hk1 : k = 1
  · subst hk1; rcases ht_cases (us 0) with h0 | h0 | h0
    · simpa [Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero, h0] using h3 (P 0) 1 1
    · simpa [Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero, h0] using h3 1 (P 0) 1
    · simpa [Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero, h0] using h3 1 1 (P 0)
  by_cases hk2 : k = 2
  · subst hk2
    have h01 : (us 0 : ℝ) < (us 1 : ℝ) := hus (by decide : (0 : Fin 2) < 1)
    rcases ht_cases (us 0) with h0 | h0 | h0 <;> rcases ht_cases (us 1) with h1 | h1 | h1
    all_goals try (exfalso; simp only [h0, h1, ht1, ht2, ht4] at h01; linarith)
    · simpa [Fin.prod_univ_two, List.ofFn_succ, List.ofFn_zero, h0, h1] using h3 (P 0) (P 1) 1
    · simpa [Fin.prod_univ_two, List.ofFn_succ, List.ofFn_zero, h0, h1] using h3 (P 0) 1 (P 1)
    · simpa [Fin.prod_univ_two, List.ofFn_succ, List.ofFn_zero, h0, h1] using h3 1 (P 0) (P 1)
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨h0, h1, h2⟩ := threePoint_strictMono_three ht_cases ht1 ht2 ht4 hus
    simpa [Fin.prod_univ_three, List.ofFn_succ, List.ofFn_zero, h0, h1, h2, mul_assoc] using
      h3 (P 0) (P 1) (P 2)
  exfalso
  let φ : T → Fin 3 := fun u ↦ if (u : ℝ) = 1 then 0 else if (u : ℝ) = 2 then 1 else 2
  have hφ : StrictMono φ := fun a b hab ↦ by
    have hab' : (a : ℝ) < (b : ℝ) := hab
    rcases ht_cases a with rfl | rfl | rfl <;> rcases ht_cases b with rfl | rfl | rfl <;>
      (simp only [ht1, ht2, ht4] at hab'; norm_num at hab') <;>
      dsimp only [φ] <;> simp [ht1, ht2, ht4]
  have hcard := Fintype.card_le_of_injective _ (hφ.comp hus).injective
  simp only [Fintype.card_fin] at hcard; omega

private lemma qBrownian_threePoint_witness {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) :
    let T : Set ℝ := {1, 2, 4}
    ∃ (h : T → EuclideanSpace ℝ (Fin 3)) (μ : Measure (ℝ × ℝ × ℝ))
      (X : T → (ℝ × ℝ × ℝ) → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) ∧
      IsClassicalVersion (q := q) h μ X ∧
      Integrable (fun ω ↦ X ⟨1, by simp [T]⟩ ω ^ 2) μ ∧
      Integrable (fun ω ↦ X ⟨4, by simp [T]⟩ ω ^ 2) μ ∧
      ∫ ω, X ⟨1, by simp [T]⟩ ω ^ 2 ∂μ = 1 ∧
      ∫ ω, X ⟨4, by simp [T]⟩ ω ^ 2 ∂μ = 4 := by
  let T : Set ℝ := {1, 2, 4}
  let t₁ : T := ⟨1, by simp [T]⟩; let t₂ : T := ⟨2, by simp [T]⟩; let t₄ : T := ⟨4, by simp [T]⟩
  have ht_cases : ∀ u : T, u = t₁ ∨ u = t₂ ∨ u = t₄ := fun ⟨u, hu⟩ ↦ by
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  let h : T → EuclideanSpace ℝ (Fin 3) := fun u ↦
    if (u : ℝ) = 1 then WithLp.toLp 2 ![1, 0, 0]
    else if (u : ℝ) = 2 then WithLp.toLp 2 ![1, 1, 0] else WithLp.toLp 2 ![1, 1, Real.sqrt 2]
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪u, v⟫_ℝ = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]
  have hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ) := fun u v ↦ by
    rcases ht_cases u with rfl | rfl | rfl <;> rcases ht_cases v with rfl | rfl | rfl <;>
      · rw [hinner]; dsimp only [h, t₁, t₂, t₄]
        norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let ρ : ℝ := 1 / Real.sqrt 2
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos (by positivity : 0 < ρ)]; change 1 / Real.sqrt 2 < 1
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  let μ : Measure (ℝ × ℝ × ℝ) := qMarkovTripletMeasure q ρ ρ
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_qMarkovTripletMeasure (abs_lt.mpr ⟨hq1, hq2⟩) hρ_abs hρ_abs
  let X : T → (ℝ × ℝ × ℝ) → ℝ := fun u p ↦
    if (u : ℝ) = 1 then p.1 else if (u : ℝ) = 2 then Real.sqrt 2 * p.2.1 else 2 * p.2.2
  have hX_meas : ∀ u : T, Measurable (X u) := fun u ↦ by
    rcases ht_cases u with rfl | rfl | rfl <;> · dsimp only [X, t₁, t₂, t₄]; norm_num; fun_prop
  let f₁ := h t₁; let f₂ := (Real.sqrt 2)⁻¹ • h t₂; let f₄ := (2 : ℝ)⁻¹ • h t₄
  have hnorm1 : ‖f₁‖ = 1 :=
    (sq_eq_one_iff.mp (by simpa [f₁, t₁] using norm_h_sq_eq hcov t₁)).resolve_right
      (by linarith [norm_nonneg f₁])
  have hnorm2 : ‖f₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_h_eq_sqrt hcov t₂]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnorm4 : ‖f₄‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_h_eq_sqrt hcov t₄,
      show (t₄ : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hf12 : ⟪f₁, f₂⟫_ℝ = ρ := by
    rw [inner_smul_right, hcov t₁ t₂]; dsimp only [t₁, t₂, ρ]; norm_num
  have hf24 : ⟪f₂, f₄⟫_ℝ = ρ := by
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hcov t₂ t₄]
    dsimp only [t₂, t₄, ρ]; norm_num
  have hf14 : ⟪f₁, f₄⟫_ℝ = ρ * ρ := by
    rw [inner_smul_right, hcov t₁ t₄]; dsimp only [t₁, t₄, ρ]
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 4), mul_one, one_div, ← mul_inv_rev,
      Real.mul_self_sqrt (by norm_num)]
  have htri := isClassicalVersionTriplet_qMarkovTripletMeasure hq1 hq2 hnorm1 hnorm2 hnorm4
    hf12 hf24 hf14 hρ_abs hρ_abs
  rw [isClassicalVersionTriplet_def] at htri
  have h3 : ∀ Q₁ Q₂ Q₃ : ℝ[X],
      Integrable (fun p ↦ Q₁.eval (X t₁ p) * Q₂.eval (X t₂ p) * Q₃.eval (X t₄ p)) μ ∧
      qVacuumExpectation q (EuclideanSpace ℝ (Fin 3))
          (aeval (qField q (h t₁)) (Q₁.map (algebraMap ℝ ℂ)) *
            aeval (qField q (h t₂)) (Q₂.map (algebraMap ℝ ℂ)) *
            aeval (qField q (h t₄)) (Q₃.map (algebraMap ℝ ℂ))) =
        ((∫ p, Q₁.eval (X t₁ p) * Q₂.eval (X t₂ p) * Q₃.eval (X t₄ p) ∂μ : ℝ) : ℂ) := by
    intro Q₁ Q₂ Q₃
    let Q₂' := Q₂.comp (C (Real.sqrt 2) * Polynomial.X)
    let Q₃' := Q₃.comp (C (2 : ℝ) * Polynomial.X)
    have hae2 : aeval (qField q (h t₂)) (Q₂.map (algebraMap ℝ ℂ)) =
        aeval (qField q f₂) (Q₂'.map (algebraMap ℝ ℂ)) := by
      rw [show h t₂ = Real.sqrt 2 • f₂ by
        dsimp only [f₂]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          one_smul]]
      exact aeval_comp_smul_X (Real.sqrt 2) f₂ Q₂
    have hae4 : aeval (qField q (h t₄)) (Q₃.map (algebraMap ℝ ℂ)) =
        aeval (qField q f₄) (Q₃'.map (algebraMap ℝ ℂ)) := by
      rw [show h t₄ = (2 : ℝ) • f₄ by
        dsimp only [f₄]; rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]]
      exact aeval_comp_smul_X (2 : ℝ) f₄ Q₃
    have hev : (fun p : ℝ × ℝ × ℝ ↦ Q₁.eval (X t₁ p) * Q₂.eval (X t₂ p) * Q₃.eval (X t₄ p)) =
        fun p : ℝ × ℝ × ℝ ↦ Q₁.eval p.1 * Q₂'.eval p.2.1 * Q₃'.eval p.2.2 := by
      ext p; simp only [X, t₁, t₂, t₄, Q₂', Q₃', eval_comp, eval_mul, eval_C, eval_X]
      norm_num
    rw [hae2, hae4, hev]; exact htri.2.2.2 Q₁ Q₂' Q₃'
  have hcv := qBrownian_threePoint_isClassical ht_cases rfl rfl rfl hX_meas h3
  have hX1_int : Integrable (fun ω ↦ X t₁ ω ^ 2) μ :=
    (h3 (Polynomial.X ^ 2) 1 1).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_pow, eval_X, eval_one, mul_one])
  have hX4_int : Integrable (fun ω ↦ X t₄ ω ^ 2) μ :=
    (h3 1 1 (Polynomial.X ^ 2)).1.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [eval_one, eval_pow, eval_X, one_mul])
  have hX1_val : ∫ ω, X t₁ ω ^ 2 ∂μ = 1 := by
    have hm := ((h3 (Polynomial.X ^ 2) 1 1).2).symm
    have hvac := qVacuumExpectation_qField_mul_qField hq1.le hq2 (h t₁) (h t₁)
    rw [← sq, hcov t₁ t₁] at hvac
    simp only [eval_pow, eval_X, eval_one, mul_one, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, map_pow, aeval_X, map_one] at hm
    exact Complex.ofReal_injective (by rw [hm, hvac]; simp [t₁])
  have hX4_val : ∫ ω, X t₄ ω ^ 2 ∂μ = 4 := by
    have hm := ((h3 1 1 (Polynomial.X ^ 2)).2).symm
    have hvac := qVacuumExpectation_qField_mul_qField hq1.le hq2 (h t₄) (h t₄)
    rw [← sq, hcov t₄ t₄] at hvac
    simp only [eval_one, eval_pow, eval_X, one_mul, Polynomial.map_one, map_one,
      Polynomial.map_pow, Polynomial.map_X, map_pow, aeval_X] at hm
    exact Complex.ofReal_injective (by rw [hm, hvac]; simp [t₄])
  exact ⟨h, μ, X, inferInstance, hcov, hcv, hX1_int, hX4_int, hX1_val, hX4_val⟩

/-- Counterexample to the transposed factor $(t \tilde{X}_t - t_0 \tilde{X}_{t_0})$: for every
$-1 < q < 1$, on `T = {1, 2, 4} ⊆ [0, ∞)` with $t_0 = 1 < s = 2 < t = 4$, the Markov triplet
measure `qMarkovTripletMeasure q (1/√2) (1/√2)` gives a classical version of $q$-Brownian motion
whose conditional variance differs from the transposed formula in expectation by
$2(1 - q)/(4 - q) > 0$. -/
theorem proposition_WWW_printed_counterexample {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) :
    ∃ (T : Set ℝ) (_ : ∀ x ∈ T, 0 ≤ x) (h : T → EuclideanSpace ℝ (Fin 3))
      (μ : Measure (ℝ × ℝ × ℝ)) (X : T → (ℝ × ℝ × ℝ) → ℝ) (ts : Fin 1 → T) (s t : T),
      IsProbabilityMeasure μ ∧
      StrictMono ts ∧ ts (Fin.last 0) < s ∧ s < t ∧
      (∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) ∧
      IsClassicalVersion (q := q) h μ X ∧
      ¬ (μ[fun ω ↦ (X s ω -
            μ[X s | MeasurableSpace.comap
              (fun ω' (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω') inferInstance] ω) ^ 2 |
            MeasurableSpace.comap
              (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance]
          =ᵐ[μ]
          fun ω ↦
            (((t : ℝ) - (s : ℝ)) * ((s : ℝ) - (ts (Fin.last 0) : ℝ)) /
                ((t : ℝ) - q * (ts (Fin.last 0) : ℝ))) *
              (1 + (X t ω - X (ts (Fin.last 0)) ω) *
                ((t : ℝ) * X t ω - (ts (Fin.last 0) : ℝ) * X (ts (Fin.last 0)) ω) * (1 - q) /
                ((t : ℝ) - (ts (Fin.last 0) : ℝ)) ^ 2)) := by
  let T : Set ℝ := {1, 2, 4}
  have hT : ∀ x ∈ T, 0 ≤ x := by rintro x (rfl | rfl | rfl) <;> norm_num
  let t₁ : T := ⟨1, by simp [T]⟩; let t₂ : T := ⟨2, by simp [T]⟩; let t₄ : T := ⟨4, by simp [T]⟩
  obtain ⟨h, μ, X, hμ, hcov, hcv, hX1_int, hX4_int, hX1_val, hX4_val⟩ :=
    qBrownian_threePoint_witness hq1 hq2
  let ts : Fin 1 → T := ![t₁]
  have hts_mono : StrictMono ts := fun i j hij ↦ by omega
  have hts : ts (Fin.last 0) < t₂ := by change (1 : ℝ) < 2; norm_num
  have hst : t₂ < t₄ := by change (2 : ℝ) < 4; norm_num
  refine ⟨T, hT, h, μ, X, ts, t₂, t₄, hμ, hts_mono, hts, hst, hcov, hcv, fun hbad ↦ ?_⟩
  have heq_ae := (qBrownian_condVar hq1 hq2 hcov hcv ts hts_mono hts hst).symm.trans hbad
  have hdiff_zero : (∫ ω, (X t₄ ω ^ 2 - X t₁ ω ^ 2) ∂μ) = 0 := by
    have h4q : (4 : ℝ) - q ≠ 0 := by linarith
    have h1q : 1 - q ≠ 0 := by linarith
    have hae_diff :
        (fun ω ↦ (2 * (1 - q) / (3 * (4 - q))) * (X t₄ ω ^ 2 - X t₁ ω ^ 2)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [heq_ae] with ω hω
      simp only [ts, Fin.last_zero, Matrix.cons_val_zero, show (t₁ : ℝ) = 1 from rfl,
        show (t₂ : ℝ) = 2 from rfl, show (t₄ : ℝ) = 4 from rfl] at hω
      have hsub_eq : (2 * (1 - q) / (3 * (4 - q))) * (X t₄ ω ^ 2 - X t₁ ω ^ 2) =
          (((4 - 2) * (2 - 1) / (4 - q * 1)) *
            (1 + (X t₄ ω - X t₁ ω) * (4 * X t₄ ω - 1 * X t₁ ω) * (1 - q) / (4 - 1) ^ 2)) -
          (((4 - 2) * (2 - 1) / (4 - q * 1)) *
            (1 + (X t₄ ω - X t₁ ω) * (1 * X t₄ ω - 4 * X t₁ ω) * (1 - q) / (4 - 1) ^ 2)) := by
        field_simp [h4q]; ring
      rw [hsub_eq, hω, sub_self]
    have hint_zero : ∫ ω, (2 * (1 - q) / (3 * (4 - q))) * (X t₄ ω ^ 2 - X t₁ ω ^ 2) ∂μ = 0 := by
      rw [integral_congr_ae hae_diff, integral_zero]
    rw [integral_const_mul, mul_eq_zero] at hint_zero
    exact hint_zero.resolve_left (div_ne_zero (mul_ne_zero two_ne_zero h1q)
      (mul_ne_zero three_ne_zero h4q))
  rw [integral_sub hX4_int hX1_int, hX4_val, hX1_val] at hdiff_zero; norm_num at hdiff_zero

/-- Non-vacuity witness for the $q$-Brownian motion conditional moment and dependent-increment
theorems: for every `-1 < q < 1`, there exist a time set `T : Set ℝ`, a covariance realization
`h : T → EuclideanSpace ℝ (Fin 3)`, a probability measure `μ` on `ℝ × ℝ × ℝ`, a classical version
`X` of $q$-Brownian motion, and strictly ordered positive times `t₁ < s < t` satisfying all
hypotheses of `qBrownian_condExp_linear`, `qBrownian_condExp_quad`, `qBrownian_condVar`, and
`qBrownian_not_indepIncrements`. -/
theorem exists_qBrownian_classicalVersion_nonvacuous {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) :
    ∃ (T : Set ℝ) (h : T → EuclideanSpace ℝ (Fin 3))
      (μ : Measure (ℝ × ℝ × ℝ)) (X : T → (ℝ × ℝ × ℝ) → ℝ) (t₁ s t : T),
      IsProbabilityMeasure μ ∧
      0 < (t₁ : ℝ) ∧ t₁ < s ∧ s < t ∧
      (∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) ∧
      IsClassicalVersion (q := q) h μ X := by
  let T : Set ℝ := {1, 2, 4}
  let t₁ : T := ⟨1, by simp [T]⟩; let t₂ : T := ⟨2, by simp [T]⟩; let t₄ : T := ⟨4, by simp [T]⟩
  obtain ⟨h, μ, X, hμ, hcov, hcv, _, _, _, _⟩ := qBrownian_threePoint_witness hq1 hq2
  exact ⟨T, h, μ, X, t₁, t₂, t₄, hμ, by change (0 : ℝ) < 1; norm_num,
    by change (1 : ℝ) < 2; norm_num, by change (2 : ℝ) < 4; norm_num, hcov, hcv⟩

end Counterexample

end Papers.arxiv_math_0009023
