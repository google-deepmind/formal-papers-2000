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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Noncommutative $q$-Gaussian Regression and Conditional Moments

Formalization of Sections 2.3 and 2.4 of Włodzimierz Bryc, *Classical Versions of $q$-Gaussian
Processes: Conditional Moments and Bell's Inequality*, Comm. Math. Phys. 219 (2001), pp. 259–270
(`arXiv:math/0009023`), under standard Lean axioms:

1. **$q$-Gaussian noncommutative processes** (Section 2.3): `IsQGaussianProcess` defining a
   process $\{X(t) : t \in T\}$ via $X(t) = X_{h(t)}$ on $\Gamma_q(\mathcal{H})$ for
   $-1 \le q < 1$, and its covariance identity `qGaussianProcess_cov`:
   $\mathbb{E}(X(t) X(s)) = \langle h(t), h(s) \rangle$.
2. **$q$-Hermite conditional eigenvectors** (Section 2.4, Corollary `eigen vectors`): for unit
   vectors $f, g \in \mathcal{H}$,
   $\mathbb{E}(H_n(X_g \mid q) \mid X_f) = \langle f, g \rangle^n H_n(X_f \mid q)$.
3. **General noncommutative linear regression and quadratic conditional variance**
   (Section 2.4, Proposition `q-regression`): for $f_0, f_1, \dots, f_k \in \mathcal{H}$ with
   orthogonal projection $g = P_{\mathrm{span}\{f_1,\dots,f_k\}} f_0 = \sum_{j=1}^k a_j f_j$,
   $$\mathbb{E}(X_{f_0} \mid X_{f_1}, \dots, X_{f_k}) = \sum_{j=1}^k a_j X_{f_j}, \qquad
     \mathbb{E}(X_{f_0}^2 \mid X_{f_1}, \dots, X_{f_k}) =
       \Bigl(\sum_{j=1}^k a_j X_{f_j}\Bigr)^2 + (\|f_0\|^2 - \|g\|^2) I,$$
   together with constant conditional variance $\mathrm{Var}(X_{f_0} \mid X_{f_1}, \dots, X_{f_k})
   = c I$, nonnegativity $c \ge 0$, and uniqueness of $(a_1, \dots, a_k, c)$ from the Gram
   covariance matrix when $f_1, \dots, f_k$ are linearly independent.
4. **Explicit two-regressor formulas for standardized triplets** (Section 2.4, Corollary `q-reg3`):
   explicit coefficients `qRegCoeffA`, `qRegCoeffB`, and conditional variance `qRegVarC` for
   conditioning $X_g$ on linearly independent unit vectors $f, h \in \mathcal{H}$.

## Main declarations

* `Papers.arxiv_math_0009023.IsQGaussianProcess`,
  `Papers.arxiv_math_0009023.isQGaussianProcess_def`,
  `Papers.arxiv_math_0009023.IsQGaussianProcess.apply`,
  `Papers.arxiv_math_0009023.qGaussianProcess_cov`.
* `Papers.arxiv_math_0009023.qWick_condExp`,
  `Papers.arxiv_math_0009023.isQNoncommCondExp_aeval_qHermite`,
  `Papers.arxiv_math_0009023.eq_smul_aeval_qHermite_of_isQNoncommCondExp`.
* `Papers.arxiv_math_0009023.exists_starProjection_eq_sum`,
  `Papers.arxiv_math_0009023.qNoncommRegression_linear`,
  `Papers.arxiv_math_0009023.qNoncommRegression_quad`,
  `Papers.arxiv_math_0009023.qNoncommRegression_condVar`,
  `Papers.arxiv_math_0009023.qNoncommRegression_unique_coeffs`,
  `Papers.arxiv_math_0009023.qNoncommRegression_unique_condExp_coeffs`.
* `Papers.arxiv_math_0009023.qRegCoeffA`, `Papers.arxiv_math_0009023.qRegCoeffB`,
  `Papers.arxiv_math_0009023.qRegVarC`,
  `Papers.arxiv_math_0009023.one_sub_inner_sq_pos`,
  `Papers.arxiv_math_0009023.starProjection_span_pair_eq`,
  `Papers.arxiv_math_0009023.qRegVarC_nonneg`,
  `Papers.arxiv_math_0009023.qRegVarC_eq_of_norm_eq_one`,
  `Papers.arxiv_math_0009023.qNoncommRegression3_linear`,
  `Papers.arxiv_math_0009023.qNoncommRegression3_quad`,
  `Papers.arxiv_math_0009023.qNoncommRegression3_condVar`.

## Source correspondence

* Bryc (2001), *Classical Versions of $q$-Gaussian Processes: Conditional Moments and Bell's
  Inequality*, Comm. Math. Phys. 219, Section 2.3 (Definition and covariance formula) and
  Section 2.4 (Theorem `psi-conditionals`, Corollary `eigen vectors`, Proposition `q-regression`,
  Corollary `q-reg3`).
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open PaperLib.ProbabilityTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace Polynomial Matrix

local instance instHasOrthogonalProjectionSpanRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Finite ι] (fs : ι → H) :
    (Submodule.span ℝ (Set.range fs)).HasOrthogonalProjection :=
  PaperLib.ProbabilityTheory.hasOrthogonalProjection_span_range fs

/-! ### Section 2.3: Noncommutative $q$-Gaussian Processes and Covariance -/

section Process

/-- A family $\{X(t) : t \in T\}$ of bounded operators on $\Gamma_q(\mathcal{H})$ is a
**noncommutative $q$-Gaussian process** (Bryc 2001, Section 2.3) if there exists a map
$h : T \to \mathcal{H}$ such that $X(t) = X_{h(t)}$ for every $t \in T$. -/
@[expose] def IsQGaussianProcess (q : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Type*} (h : T → H)
    (X : T → (QFockSpace q H →L[ℂ] QFockSpace q H)) : Prop :=
  ∀ t : T, X t = qField q (h t)

/-- Definitional characterization of `IsQGaussianProcess`. -/
theorem isQGaussianProcess_def (q : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Type*} (h : T → H)
    (X : T → (QFockSpace q H →L[ℂ] QFockSpace q H)) :
    IsQGaussianProcess q H h X ↔ ∀ t : T, X t = qField q (h t) :=
  Iff.rfl

/-- Pointwise evaluation of a $q$-Gaussian process: $X(t) = X_{h(t)}$. -/
theorem IsQGaussianProcess.apply {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Type*} {h : T → H}
    {X : T → (QFockSpace q H →L[ℂ] QFockSpace q H)}
    (hX : IsQGaussianProcess q H h X) (t : T) :
    X t = qField q (h t) :=
  hX t

/-- Canonical realization of a noncommutative $q$-Gaussian process via $X(t) = X_{h(t)}$. -/
theorem qGaussianProcess_of_qField (q : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Type*} (h : T → H) :
    IsQGaussianProcess q H h (fun t ↦ qField q (h t)) :=
  fun _ ↦ rfl

/-- **Covariance identity** for a noncommutative $q$-Gaussian process when $-1 \le q < 1$:
$c_{t, s} := \mathbb{E}(X(t) X(s)) = \langle h(t), h(s) \rangle$ (Bryc 2001, Section 2.3). -/
theorem qGaussianProcess_cov {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Type*} {h : T → H} {X : T → (QFockSpace q H →L[ℂ] QFockSpace q H)}
    (hX : IsQGaussianProcess q H h X) (t s : T) :
    qVacuumExpectation q H (X t * X s) = ((⟪h t, h s⟫_ℝ : ℝ) : ℂ) := by
  rw [hX t, hX s, qVacuumExpectation_qField_mul_qField hq1 hq2 (h t) (h s)]

end Process

/-! ### Section 2.4: Conditional Expectation of Wick Products and $q$-Hermite Eigenvectors -/

section QHermiteEigenvectors

/-- **Conditional expectation of Wick products** (Bryc 2001, Section 2.4, Theorem
`psi-conditionals`, citing Bożejko–Kümmerer–Speicher 1997, Theorem 2.13): for $-1 \le q < 1$,
$f_1, \dots, f_k \in \mathcal{H}$, and $g_1, \dots, g_m \in \mathcal{H}$,
$$\mathbb{E}\bigl(\psi(g_1 \otimes \dots \otimes g_m) \mid X_{f_1}, \dots, X_{f_k}\bigr)
  = \psi(P g_1 \otimes \dots \otimes P g_m),$$
where $P$ is the orthogonal projection onto $\mathrm{span}\{f_1, \dots, f_k\}$. -/
theorem qWick_condExp {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (fs : Fin k → H) (gs : List H) :
    IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qWick q gs)
      (qWick q (gs.map fun g ↦ ((Submodule.span ℝ (Set.range fs)).starProjection g : H))) :=
  isQNoncommCondExp_qWick hq1 hq2 gs

private lemma qWick_map_smul (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) : ∀ gs : List H, qWick q (gs.map (c • ·)) = (c : ℂ) ^ gs.length • qWick q gs
  | [] => by simp
  | g :: gs => by
    simp only [List.map_cons, List.length_cons]
    rw [qWick_cons, qWick_cons, qField_smul, qWick_map_smul q c gs, smul_mul_smul_comm,
      ← pow_succ', smul_sub]
    congr 1
    rw [Finset.smul_sum]
    have hlen : (gs.map (c • ·)).length = gs.length := List.length_map (f := (c • ·))
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
    have hj : (j : ℕ) < gs.length := hlen ▸ j.2
    have hget : (gs.map (c • ·))[j] = c • gs[(⟨(j : ℕ), hj⟩ : Fin gs.length)] := by simp
    have herase : (gs.map (c • ·)).eraseIdx j =
        (gs.eraseIdx (⟨(j : ℕ), hj⟩ : Fin gs.length)).map (c • ·) :=
      List.eraseIdx_map (c • ·) gs (j : ℕ)
    have herase_len : (gs.eraseIdx (⟨(j : ℕ), hj⟩ : Fin gs.length)).length = gs.length - 1 :=
      List.length_eraseIdx_of_lt hj
    rw [hget, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      Complex.ofReal_mul, Complex.ofReal_mul, herase, qWick_map_smul q c _, herase_len,
      smul_smul, smul_smul]
    congr 1
    have h1 : (c : ℂ) * (c : ℂ) ^ (gs.length - 1) = (c : ℂ) ^ (gs.length - 1 + 1) := by
      rw [pow_succ']
    have hpow : (c : ℂ) * ((c : ℂ) * (c : ℂ) ^ (gs.length - 1)) = (c : ℂ) ^ (gs.length + 1) := by
      rw [h1, Nat.sub_add_cancel (m := 1) (by omega), ← pow_succ']
    calc
      (q : ℂ) ^ (j : ℕ) * ((c : ℂ) * ((c : ℂ) * (⟪g, gs[(⟨(j : ℕ), hj⟩ : Fin gs.length)]⟫_ℝ : ℂ))) *
          (c : ℂ) ^ (gs.length - 1)
        = ((c : ℂ) * ((c : ℂ) * (c : ℂ) ^ (gs.length - 1))) *
            ((q : ℂ) ^ (j : ℕ) * (⟪g, gs[(⟨(j : ℕ), hj⟩ : Fin gs.length)]⟫_ℝ : ℂ)) := by ring
      _ = (c : ℂ) ^ (gs.length + 1) *
            ((q : ℂ) ^ ((⟨(j : ℕ), hj⟩ : Fin gs.length) : ℕ) *
              (⟪g, gs[(⟨(j : ℕ), hj⟩ : Fin gs.length)]⟫_ℝ : ℂ)) := by rw [hpow]
termination_by gs => gs.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    try rw [List.length_eraseIdx_of_lt hj]
    omega

private lemma hasOrthogonalProjection_span_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) :
    (Submodule.span ℝ ({f} : Set H)).HasOrthogonalProjection := by
  have hset : ({f} : Set H) = Set.range (fun _ : Unit ↦ f) := by ext x; simp
  exact hset ▸ PaperLib.ProbabilityTheory.hasOrthogonalProjection_span_range (fun _ : Unit ↦ f)

private lemma starProjection_span_singleton_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H} (hf : ‖f‖ = 1) (g : H) :
    have _ := hasOrthogonalProjection_span_singleton f
    ((Submodule.span ℝ ({f} : Set H)).starProjection g : H) = ⟪f, g⟫_ℝ • f := by
  intro _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := Submodule.span ℝ ({f} : Set H))
    (Submodule.mem_span_singleton.mpr ⟨⟪f, g⟫_ℝ, rfl⟩) fun w hw ↦ ?_
  rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
  rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hf, one_pow, mul_one,
    real_inner_comm f g]
  ring

/-- **Conditional eigenvector property of $q$-Hermite polynomials** (Bryc 2001, Corollary
`eigen vectors`): for $-1 \le q < 1$ and unit vectors $f, g \in \mathcal{H}$
($\|f\| = \|g\| = 1$),
$$\mathbb{E}\bigl(H_n(X_g \mid q) \mid X_f\bigr) = \langle f, g \rangle^n H_n(X_f \mid q).$$ -/
theorem isQNoncommCondExp_aeval_qHermite {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (n : ℕ) :
    IsQNoncommCondExp q (Submodule.span ℝ {f})
      (Polynomial.aeval (qField q g) ((qHermite q n).map (algebraMap ℝ ℂ)))
      ((⟪f, g⟫_ℝ ^ n : ℂ) •
        Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ))) := by
  let _ := hasOrthogonalProjection_span_singleton f
  have hcond := isQNoncommCondExp_qWick (H := H) hq1 hq2 (K := Submodule.span ℝ {f})
    (List.replicate n g)
  rw [qWick_replicate q hg n, List.map_replicate,
    starProjection_span_singleton_eq hf g, ← List.map_replicate,
    qWick_map_smul q ⟪f, g⟫_ℝ (List.replicate n f), List.length_replicate,
    qWick_replicate q hf n] at hcond
  exact hcond

/-- Uniqueness form of Corollary `eigen vectors`: any operator in $\mathcal{A}_{\mathrm{span}\{f\}}$
satisfying the conditional expectation identity for $H_n(X_g \mid q)$ equals
$\langle f, g \rangle^n H_n(X_f \mid q)$. -/
theorem eq_smul_aeval_qHermite_of_isQNoncommCondExp {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (n : ℕ)
    {S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hS : IsQNoncommCondExp q (Submodule.span ℝ {f})
      (Polynomial.aeval (qField q g) ((qHermite q n).map (algebraMap ℝ ℂ))) S) :
    S = (⟪f, g⟫_ℝ ^ n : ℂ) •
      Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) :=
  hS.unique hq1 hq2 (isQNoncommCondExp_aeval_qHermite hq1 hq2 hf hg n)

end QHermiteEigenvectors

/-! ### Section 2.4: General Noncommutative $q$-Gaussian Regression -/

section GeneralRegression

private lemma qField_sum {q : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (v : ι → H) :
    qField q (∑ i ∈ s, v i) = ∑ i ∈ s, qField q (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qField_add, ih]

private lemma qWick_pair (q : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) :
    qWick q [u, u] =
      qField q u ^ 2 - ((‖u‖ ^ 2 : ℝ) : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H) := by
  simp [qWick_cons, sq]

private lemma isQNoncommCondExp_mul_left {q : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} {A T S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hA : A ∈ qGaussianSubCStarAlg q K) (hTS : IsQNoncommCondExp q K T S) :
    IsQNoncommCondExp q K (A * T) (A * S) := by
  refine ⟨mul_mem hA hTS.1, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  rw [← mul_assoc Y₁ A T, ← mul_assoc Y₁ A S]
  exact hTS.2 (Y₁ * A) (mul_mem hY₁ hA) Y₂ hY₂

private lemma isQNoncommCondExp_mul_right {q : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} {A T S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hA : A ∈ qGaussianSubCStarAlg q K) (hTS : IsQNoncommCondExp q K T S) :
    IsQNoncommCondExp q K (T * A) (S * A) := by
  refine ⟨mul_mem hTS.1 hA, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  simpa only [mul_assoc] using hTS.2 Y₁ hY₁ (A * Y₂) (mul_mem hA hY₂)

/-- Existence of regression coefficients expressing the orthogonal projection of $f_0$ onto
$\mathrm{span}\{f_1, \dots, f_k\}$ as a linear combination $\sum_{j=1}^k a_j f_j$. -/
theorem exists_starProjection_eq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (fs : Fin k → H) (f₀ : H) :
    ∃ a : Fin k → ℝ,
      ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = ∑ j : Fin k, a j • fs j := by
  classical
  have haux : ∀ v ∈ Submodule.span ℝ (Set.range fs),
      ∃ a : Fin k → ℝ, v = ∑ j : Fin k, a j • fs j := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp⟩
    | zero =>
      exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨a₁, ha₁⟩
      rcases hy with ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by simp [ha₁, ha₂, add_smul, Finset.sum_add_distrib]⟩
    | smul c x _ hx =>
      rcases hx with ⟨a, ha⟩
      exact ⟨c • a, by simp [ha, mul_smul, Finset.smul_sum]⟩
  exact haux _ ((Submodule.span ℝ (Set.range fs)).starProjection_apply_mem f₀)

/-- **Noncommutative linear regression** (Bryc 2001, Proposition `q-regression`, Eq. `LR`):
for $-1 \le q < 1$ and $g = P_{\mathrm{span}\{f_1,\dots,f_k\}} f_0 = \sum_{j=1}^k a_j f_j$,
$$\mathbb{E}(X_{f_0} \mid X_{f_1}, \dots, X_{f_k}) = \sum_{j=1}^k a_j X_{f_j}.$$ -/
theorem qNoncommRegression_linear {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (fs : Fin k → H) (f₀ : H) (a : Fin k → ℝ)
    (ha : ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = ∑ j : Fin k, a j • fs j) :
    IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qField q f₀)
      (∑ j : Fin k, (a j : ℂ) • qField q (fs j)) := by
  have hcond := isQNoncommCondExp_qWick (H := H) hq1 hq2
    (K := Submodule.span ℝ (Set.range fs)) [f₀]
  simp only [qWick_singleton, List.map_cons, List.map_nil] at hcond
  rw [ha, qField_sum] at hcond
  simp_rw [qField_smul] at hcond
  exact hcond

/-- **Noncommutative quadratic conditional moment** (Bryc 2001, Proposition `q-regression`,
Eq. `QV`): for $-1 \le q < 1$ and $g = P_{\mathrm{span}\{f_1,\dots,f_k\}} f_0 =
\sum_{j=1}^k a_j f_j$,
$$\mathbb{E}(X_{f_0}^2 \mid X_{f_1}, \dots, X_{f_k}) =
  \Bigl(\sum_{j=1}^k a_j X_{f_j}\Bigr)^2 + (\|f_0\|^2 - \|g\|^2) I.$$ -/
theorem qNoncommRegression_quad {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (fs : Fin k → H) (f₀ : H) (a : Fin k → ℝ)
    (ha : ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = ∑ j : Fin k, a j • fs j) :
    let g : H := ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H)
    IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qField q f₀ ^ 2)
      ((∑ j : Fin k, (a j : ℂ) • qField q (fs j)) ^ 2 +
        ((‖f₀‖ ^ 2 - ‖g‖ ^ 2 : ℝ) : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H)) := by
  intro g
  have hcond := (isQNoncommCondExp_qWick (H := H) hq1 hq2
    (K := Submodule.span ℝ (Set.range fs)) [f₀, f₀]).add
    ((isQNoncommCondExp_one q (Submodule.span ℝ (Set.range fs))).smul ((‖f₀‖ ^ 2 : ℝ) : ℂ))
  simp only [List.map_cons, List.map_nil] at hcond
  rw [qWick_pair q f₀, sub_add_cancel, qWick_pair q g] at hcond
  have hfield_g : qField q g = ∑ j : Fin k, (a j : ℂ) • qField q (fs j) := by
    change qField q ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = _
    rw [ha, qField_sum]
    simp_rw [qField_smul]
  rw [hfield_g, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, add_comm (-‖g‖ ^ 2) (‖f₀‖ ^ 2), ← sub_eq_add_neg] at hcond
  exact hcond

/-- **Constant conditional variance** (Bryc 2001, Section 2.4):
$\mathrm{Var}(X_{f_0} \mid X_{f_1}, \dots, X_{f_k}) = (\|f_0\|^2 - \|g\|^2) I$. -/
theorem qNoncommRegression_condVar {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (fs : Fin k → H) (f₀ : H) (a : Fin k → ℝ)
    (ha : ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = ∑ j : Fin k, a j • fs j) :
    let g : H := ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H)
    IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs))
      ((qField q f₀ - ∑ j : Fin k, (a j : ℂ) • qField q (fs j)) ^ 2)
      (((‖f₀‖ ^ 2 - ‖g‖ ^ 2 : ℝ) : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H)) := by
  intro g
  set Y : QFockSpace q H →L[ℂ] QFockSpace q H := ∑ j : Fin k, (a j : ℂ) • qField q (fs j)
  have hlin : IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qField q f₀) Y :=
    qNoncommRegression_linear hq1 hq2 fs f₀ a ha
  have hY_mem : Y ∈ qGaussianSubCStarAlg q (Submodule.span ℝ (Set.range fs)) := hlin.1
  have hquad := qNoncommRegression_quad hq1 hq2 fs f₀ a ha
  have hXY : IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qField q f₀ * Y) (Y ^ 2) := by
    rw [sq]; exact isQNoncommCondExp_mul_right hY_mem hlin
  have hYX : IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (Y * qField q f₀) (Y ^ 2) := by
    rw [sq]; exact isQNoncommCondExp_mul_left hY_mem hlin
  have hYY : IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (Y ^ 2) (Y ^ 2) :=
    isQNoncommCondExp_self (pow_mem hY_mem 2)
  have hcomb := ((hquad.sub hXY).sub hYX).add hYY
  have hexpand : qField q f₀ ^ 2 - qField q f₀ * Y - Y * qField q f₀ + Y ^ 2 =
      (qField q f₀ - Y) ^ 2 := by noncomm_ring
  have hrhs : Y ^ 2 + ((‖f₀‖ ^ 2 - ‖g‖ ^ 2 : ℝ) : ℂ) •
      (1 : QFockSpace q H →L[ℂ] QFockSpace q H) - Y ^ 2 - Y ^ 2 + Y ^ 2 =
      ((‖f₀‖ ^ 2 - ‖g‖ ^ 2 : ℝ) : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H) := by
    abel
  rw [hexpand, hrhs] at hcomb
  exact hcomb

/-- **Uniqueness of regression coefficients and nonnegativity of conditional variance**
(Bryc 2001, Proposition `q-regression`): when $f_1, \dots, f_k$ are linearly independent, the
coefficients $a_1, \dots, a_k$ and $c = \|f_0\|^2 - \|g\|^2$ satisfy $c \ge 0$ and are uniquely
determined by the covariance matrix $C_{i,j} = \langle f_i, f_j \rangle$ and cross-covariances
$\langle f_i, f_0 \rangle$ via the normal equations $\sum_{j=1}^k a_j \langle f_i, f_j \rangle =
\langle f_i, f_0 \rangle$ and $c = \|f_0\|^2 - \sum_{i,j} a_i a_j \langle f_i, f_j \rangle$. -/
theorem qNoncommRegression_unique_coeffs
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {fs : Fin k → H} (hli : LinearIndependent ℝ fs) (f₀ : H) (a : Fin k → ℝ)
    (ha : ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = ∑ j : Fin k, a j • fs j) :
    let g : H := ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H)
    0 ≤ ‖f₀‖ ^ 2 - ‖g‖ ^ 2 ∧
      ‖f₀‖ ^ 2 - ‖g‖ ^ 2 =
        ‖f₀‖ ^ 2 - ∑ i : Fin k, ∑ j : Fin k, a i * a j * ⟪fs i, fs j⟫_ℝ ∧
      (∀ i : Fin k, ∑ j : Fin k, a j * ⟪fs i, fs j⟫_ℝ = ⟪fs i, f₀⟫_ℝ) ∧
      (∀ a' : Fin k → ℝ,
        (∀ i : Fin k, ∑ j : Fin k, a' j * ⟪fs i, fs j⟫_ℝ = ⟪fs i, f₀⟫_ℝ) → a' = a) := by
  intro g
  have horth : ∀ i : Fin k, ⟪fs i, f₀ - g⟫_ℝ = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact (Submodule.span ℝ (Set.range fs)).starProjection_inner_eq_zero f₀ (fs i)
      (Submodule.subset_span ⟨i, rfl⟩)
  have hnorm_eq : ∀ i : Fin k, ∑ j : Fin k, a j * ⟪fs i, fs j⟫_ℝ = ⟪fs i, f₀⟫_ℝ := fun i ↦ by
    have h1 := horth i
    rw [inner_sub_right, sub_eq_zero] at h1
    have hg_eq : g = ∑ j : Fin k, a j • fs j := ha
    rw [hg_eq, inner_sum] at h1
    simpa [inner_smul_right] using h1.symm
  have hpyth : ‖f₀‖ ^ 2 - ‖g‖ ^ 2 = ‖f₀ - g‖ ^ 2 := by
    have hperp : ⟪g, f₀ - g⟫_ℝ = 0 := by
      have hg_eq : g = ∑ j : Fin k, a j • fs j := ha
      rw [hg_eq, sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [inner_smul_left, starRingEnd_apply, star_trivial, ← hg_eq, horth i, mul_zero]
    have hsplit : f₀ = g + (f₀ - g) := by abel
    have hsq : ‖f₀‖ ^ 2 = ‖g‖ ^ 2 + ‖f₀ - g‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, hperp, mul_zero, add_zero]
    linarith
  have hg_norm : ‖g‖ ^ 2 = ∑ i : Fin k, ∑ j : Fin k, a i * a j * ⟪fs i, fs j⟫_ℝ := by
    have hg_eq : g = ∑ j : Fin k, a j • fs j := ha
    rw [← real_inner_self_eq_norm_sq, hg_eq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]; ring
  refine ⟨by rw [hpyth]; exact sq_nonneg _, by rw [hg_norm], hnorm_eq, fun a' ha' ↦ ?_⟩
  let d : H := ∑ j : Fin k, (a' j - a j) • fs j
  have hd_inner : ∀ i : Fin k, ⟪fs i, d⟫_ℝ = 0 := fun i ↦ by
    simp only [d, inner_sum, inner_smul_right, sub_mul, Finset.sum_sub_distrib,
      ha' i, hnorm_eq i, sub_self]
  have hd_self : ⟪d, d⟫_ℝ = 0 := by
    have h0 : ∑ i : Fin k, (a' i - a i) * ⟪fs i, d⟫_ℝ = 0 := by
      simp_rw [hd_inner, mul_zero, Finset.sum_const_zero]
    simpa only [d, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial] using h0
  have hd_zero : d = 0 := inner_self_eq_zero.mp hd_self
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun j ↦ a' j - a j) hd_zero
  ext j
  exact sub_eq_zero.mp (hcoeff j)

/-- **Operator-level uniqueness of regression coefficients and conditional variance**
(Bryc 2001, Proposition `q-regression`): if $f_1, \dots, f_k \in \mathcal{H}$ are linearly
independent and $a'_1, \dots, a'_k, c' \in \mathbb{R}$ satisfy
$\mathbb{E}(X_{f_0} \mid X_{f_1}, \dots, X_{f_k}) = \sum_{j=1}^k a'_j X_{f_j}$ and
$\mathbb{E}(X_{f_0}^2 \mid X_{f_1}, \dots, X_{f_k}) =
  \bigl(\sum_{j=1}^k a'_j X_{f_j}\bigr)^2 + c' I$,
then $a' = a$ and $c' = \|f_0\|^2 - \|P_{\mathrm{span}\{f_1,\dots,f_k\}} f_0\|^2$. -/
theorem qNoncommRegression_unique_condExp_coeffs {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {fs : Fin k → H} (hli : LinearIndependent ℝ fs)
    (f₀ : H) (a a' : Fin k → ℝ) (c' : ℝ)
    (ha : ((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H) = ∑ j : Fin k, a j • fs j)
    (hlin' : IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qField q f₀)
      (∑ j : Fin k, (a' j : ℂ) • qField q (fs j)))
    (hquad' : IsQNoncommCondExp q (Submodule.span ℝ (Set.range fs)) (qField q f₀ ^ 2)
      ((∑ j : Fin k, (a' j : ℂ) • qField q (fs j)) ^ 2 +
        (c' : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H))) :
    a' = a ∧
      c' = ‖f₀‖ ^ 2 - ‖((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H)‖ ^ 2 := by
  have hlin_eq :
      (∑ j : Fin k, (a' j : ℂ) • qField q (fs j)) =
        ∑ j : Fin k, (a j : ℂ) • qField q (fs j) :=
    hlin'.unique hq1 hq2 (qNoncommRegression_linear hq1 hq2 fs f₀ a ha)
  have hquad_eq :
      (∑ j : Fin k, (a' j : ℂ) • qField q (fs j)) ^ 2 +
        (c' : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H) =
      (∑ j : Fin k, (a j : ℂ) • qField q (fs j)) ^ 2 +
        ((‖f₀‖ ^ 2 - ‖((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H)‖ ^ 2 : ℝ) : ℂ) •
          (1 : QFockSpace q H →L[ℂ] QFockSpace q H) :=
    hquad'.unique hq1 hq2 (qNoncommRegression_quad hq1 hq2 fs f₀ a ha)
  have ha' : a' = a := by
    have hfield_eq :
        qField q (∑ j : Fin k, a' j • fs j) = qField q (∑ j : Fin k, a j • fs j) := by
      simpa only [qField_sum, qField_smul] using hlin_eq
    have hvac_eval : ∀ v : H, qField q v (qVacuum q H) = qPureTensor q [v] := fun v ↦ by
      rw [qField_def, _root_.add_apply, qAnnih_qVacuum hq1 hq2 v,
        qCreate_qVacuum hq1 hq2 v, zero_add]
    have hpure_eq :
        qPureTensor q [∑ j : Fin k, a' j • fs j] =
          qPureTensor q [∑ j : Fin k, a j • fs j] := by
      rw [← hvac_eval, ← hvac_eval, hfield_eq]
    let d : H := ∑ j : Fin k, (a' j - a j) • fs j
    have hd_eq : d = (∑ j : Fin k, a' j • fs j) - ∑ j : Fin k, a j • fs j := by
      simp only [d, sub_smul, Finset.sum_sub_distrib]
    have hcreate_sub : ∀ u v : H, qCreate q (u - v) = qCreate q u - qCreate q v := fun u v ↦ by
      rw [sub_eq_add_neg, qCreate_add, ← neg_one_smul ℝ v, qCreate_smul, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul, ← sub_eq_add_neg]
    have hpure_d : qPureTensor q [d] = 0 := by
      rw [← qCreate_qVacuum hq1 hq2 d, hd_eq, hcreate_sub, _root_.sub_apply,
        qCreate_qVacuum hq1 hq2, qCreate_qVacuum hq1 hq2, hpure_eq, sub_self]
    have hd_zero : d = 0 := by
      have h0 : ⟪qPureTensor q [d], qPureTensor q [d]⟫_ℂ = 0 := by simp [hpure_d]
      rw [inner_qPureTensor hq1 hq2.le] at h0
      simpa using h0
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun j ↦ a' j - a j) hd_zero
    ext j
    exact sub_eq_zero.mp (hcoeff j)
  refine ⟨ha', ?_⟩
  rw [ha'] at hquad_eq
  have hsmul_eq :
      (c' : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H) =
        ((‖f₀‖ ^ 2 - ‖((Submodule.span ℝ (Set.range fs)).starProjection f₀ : H)‖ ^ 2 : ℝ) : ℂ) •
          (1 : QFockSpace q H →L[ℂ] QFockSpace q H) :=
    add_left_cancel hquad_eq
  have hexp_eq := congrArg (qVacuumExpectation q H) hsmul_eq
  simp only [map_smul, qVacuumExpectation_one, smul_eq_mul, mul_one] at hexp_eq
  exact Complex.ofReal_injective hexp_eq

end GeneralRegression

/-! ### Section 2.4: Explicit Two-Regressor Formulas for Standardized Triplets -/

section StandardizedTriplets

/-- First regression coefficient $a = \frac{\langle f, g \rangle - \langle g, h \rangle
\langle f, h \rangle}{1 - \langle f, h \rangle^2}$ in Bryc (2001), Corollary `q-reg3`, Eq. `a`. -/
@[expose] def qRegCoeffA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  (⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ * ⟪f, h⟫_ℝ) / (1 - ⟪f, h⟫_ℝ ^ 2)

/-- Second regression coefficient $b = \frac{\langle g, h \rangle - \langle f, g \rangle
\langle f, h \rangle}{1 - \langle f, h \rangle^2}$ in Bryc (2001), Corollary `q-reg3`, Eq. `b`. -/
@[expose] def qRegCoeffB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  (⟪g, h⟫_ℝ - ⟪f, g⟫_ℝ * ⟪f, h⟫_ℝ) / (1 - ⟪f, h⟫_ℝ ^ 2)

/-- Conditional variance $c = \|g\|^2 - \|a f + b h\|^2$ in Bryc (2001), Corollary `q-reg3`. -/
@[expose] def qRegVarC {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) : ℝ :=
  ‖g‖ ^ 2 - ‖qRegCoeffA f g h • f + qRegCoeffB f g h • h‖ ^ 2

/-- Definitional equation for `qRegCoeffA`. -/
theorem qRegCoeffA_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qRegCoeffA f g h = (⟪f, g⟫_ℝ - ⟪g, h⟫_ℝ * ⟪f, h⟫_ℝ) / (1 - ⟪f, h⟫_ℝ ^ 2) :=
  rfl

/-- Definitional equation for `qRegCoeffB`. -/
theorem qRegCoeffB_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qRegCoeffB f g h = (⟪g, h⟫_ℝ - ⟪f, g⟫_ℝ * ⟪f, h⟫_ℝ) / (1 - ⟪f, h⟫_ℝ ^ 2) :=
  rfl

/-- Definitional equation for `qRegVarC`. -/
theorem qRegVarC_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g h : H) :
    qRegVarC f g h = ‖g‖ ^ 2 - ‖qRegCoeffA f g h • f + qRegCoeffB f g h • h‖ ^ 2 :=
  rfl

/-- Strict positivity $1 - \langle f, h \rangle^2 > 0$ for linearly independent unit vectors
$f, h \in \mathcal{H}$. -/
theorem one_sub_inner_sq_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) :
    0 < 1 - ⟪f, h⟫_ℝ ^ 2 := by
  have hcs : |⟪f, h⟫_ℝ| ≤ 1 := by
    simpa [hf, hh] using abs_real_inner_le_norm f h
  have hle : ⟪f, h⟫_ℝ ^ 2 ≤ 1 := by
    have hsq : |⟪f, h⟫_ℝ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa [sq_abs] using hsq
  refine lt_of_le_of_ne (sub_nonneg.mpr hle) fun heq ↦ ?_
  have hsq1 : ⟪f, h⟫_ℝ ^ 2 = 1 := by linarith
  have hdiff_norm : ‖f - ⟪f, h⟫_ℝ • h‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hf, hh, inner_smul_right]
    nlinarith [sq_abs ⟪f, h⟫_ℝ]
  have hdiff : f - ⟪f, h⟫_ℝ • h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm)
  have hsum : ∑ i : Fin 2, (![(1 : ℝ), -⟪f, h⟫_ℝ] i) • (![f, h] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
      neg_smul]
    conv_lhs =>
      congr
      rw [sub_eq_zero.mp hdiff]
    exact add_neg_cancel _
  have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : ℝ), -⟪f, h⟫_ℝ] hsum 0
  simp at h0

/-- Existence of the orthogonal projection onto a two-vector span `Submodule.span ℝ {f, h}`. -/
lemma hasOrthogonalProjection_span_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f h : H) :
    (Submodule.span ℝ ({f, h} : Set H)).HasOrthogonalProjection := by
  have hset : ({f, h} : Set H) = Set.range ![f, h] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  exact hset ▸ PaperLib.ProbabilityTheory.hasOrthogonalProjection_span_range ![f, h]

/-- **Orthogonal projection onto a two-dimensional span of unit vectors**: for linearly
independent unit vectors $f, h \in \mathcal{H}$, the orthogonal projection of $g$ onto
$\mathrm{span}\{f, h\}$ equals $a f + b h$ with $a = \mathrm{qRegCoeffA}(f, g, h)$ and
$b = \mathrm{qRegCoeffB}(f, g, h)$. -/
theorem starProjection_span_pair_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) (g : H) :
    have _ := hasOrthogonalProjection_span_pair f h
    ((Submodule.span ℝ ({f, h} : Set H)).starProjection g : H) =
      qRegCoeffA f g h • f + qRegCoeffB f g h • h := by
  intro _
  have hden : 1 - ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_inner_sq_pos hf hh hli).ne'
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
  have hmem : qRegCoeffA f g h • f + qRegCoeffB f g h • h ∈ Submodule.span ℝ ({f, h} : Set H) :=
    add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert f _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem f rfl)))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := Submodule.span ℝ ({f, h} : Set H)) hmem fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · rw [hx, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
        hff, real_inner_comm f g, real_inner_comm f h, qRegCoeffA_def, qRegCoeffB_def]
      field_simp [hden]
      ring
    · rw [hx, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
        hhh, qRegCoeffA_def, qRegCoeffB_def]
      field_simp [hden]
      ring
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul r u _ hu => rw [inner_smul_right, hu, mul_zero]

/-- **Nonnegativity of the two-regressor conditional variance** $c \ge 0$
(Bryc 2001, Section 2.4). -/
theorem qRegVarC_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) (g : H) :
    0 ≤ qRegVarC f g h := by
  let _ : (Submodule.span ℝ ({f, h} : Set H)).HasOrthogonalProjection :=
    hasOrthogonalProjection_span_pair f h
  let p : H := qRegCoeffA f g h • f + qRegCoeffB f g h • h
  have hp_eq : ((Submodule.span ℝ ({f, h} : Set H)).starProjection g : H) = p :=
    starProjection_span_pair_eq hf hh hli g
  have horth : ⟪p, g - p⟫_ℝ = 0 := by
    rw [← hp_eq, real_inner_comm]
    exact (Submodule.span ℝ ({f, h} : Set H)).starProjection_inner_eq_zero g
      ((Submodule.span ℝ ({f, h} : Set H)).starProjection g)
      ((Submodule.span ℝ ({f, h} : Set H)).starProjection_apply_mem g)
  have hsplit : g = p + (g - p) := by abel
  have hsq : ‖g‖ ^ 2 = ‖p‖ ^ 2 + ‖g - p‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [qRegVarC_def]
  change 0 ≤ ‖g‖ ^ 2 - ‖p‖ ^ 2
  linarith [sq_nonneg ‖g - p‖]

/-- **Closed-form conditional variance for standardized triplets** when
$\|f\| = \|g\| = \|h\| = 1$ (Bryc 2001, Section 2.4, Eq. `c`):
$$c = \frac{1 + 2\langle f, g\rangle\langle g, h\rangle\langle f, h\rangle
  - \langle g, h\rangle^2 - \langle f, g\rangle^2 - \langle f, h\rangle^2}
  {1 - \langle f, h\rangle^2}.$$ -/
theorem qRegVarC_eq_of_norm_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hli : LinearIndependent ℝ ![f, h]) :
    qRegVarC f g h =
      (1 + 2 * ⟪f, g⟫_ℝ * ⟪g, h⟫_ℝ * ⟪f, h⟫_ℝ -
        ⟪g, h⟫_ℝ ^ 2 - ⟪f, g⟫_ℝ ^ 2 - ⟪f, h⟫_ℝ ^ 2) / (1 - ⟪f, h⟫_ℝ ^ 2) := by
  have hden : 1 - ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_inner_sq_pos hf hh hli).ne'
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
  have hhf : ⟪h, f⟫_ℝ = ⟪f, h⟫_ℝ := real_inner_comm f h
  rw [qRegVarC_def, hg, one_pow, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
    hff, hhh, hhf, qRegCoeffA_def, qRegCoeffB_def]
  field_simp [hden]
  ring

/-- **Determinant formula for the two-regressor conditional variance** (Bryc 2001, Section 2.4,
remark after Corollary `q-reg3`): $c = \det(\mathbf{C}) / (1 - \langle f, h\rangle^2)$, where
$\mathbf{C}_{i,j} = \langle v_i, v_j \rangle$ is the $3 \times 3$ covariance matrix of
$(f, g, h)$ with $\|f\| = \|h\| = 1$. -/
theorem qRegVarC_eq_det_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) :
    qRegVarC f g h =
      (Matrix.of fun i j : Fin 3 ↦ ⟪![f, g, h] i, ![f, g, h] j⟫_ℝ).det /
        (1 - ⟪f, h⟫_ℝ ^ 2) := by
  have hden : 1 - ⟪f, h⟫_ℝ ^ 2 ≠ 0 := (one_sub_inner_sq_pos hf hh hli).ne'
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hgg : ⟪g, g⟫_ℝ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
  have hgf : ⟪g, f⟫_ℝ = ⟪f, g⟫_ℝ := real_inner_comm f g
  have hhf : ⟪h, f⟫_ℝ = ⟪f, h⟫_ℝ := real_inner_comm f h
  have hhg : ⟪h, g⟫_ℝ = ⟪g, h⟫_ℝ := real_inner_comm g h
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hff, hgg, hhh, hgf, hhf, hhg]
  rw [qRegVarC_def, ← real_inner_self_eq_norm_sq (qRegCoeffA f g h • f + qRegCoeffB f g h • h),
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
    hff, hhh, hhf, qRegCoeffA_def, qRegCoeffB_def]
  field_simp [hden]
  ring

/-- **Two-regressor noncommutative linear regression** (Bryc 2001, Corollary `q-reg3`, Eq. `LR3`):
for $-1 \le q < 1$ and linearly independent unit vectors $f, h \in \mathcal{H}$,
$$\mathbb{E}(X_g \mid X_f, X_h) = a X_f + b X_h.$$ -/
theorem qNoncommRegression3_linear {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) (g : H) :
    IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H)) (qField q g)
      ((qRegCoeffA f g h : ℂ) • qField q f + (qRegCoeffB f g h : ℂ) • qField q h) := by
  let _ : (Submodule.span ℝ ({f, h} : Set H)).HasOrthogonalProjection :=
    hasOrthogonalProjection_span_pair f h
  have hcond := isQNoncommCondExp_qWick (H := H) hq1 hq2
    (K := Submodule.span ℝ ({f, h} : Set H)) [g]
  simp only [qWick_singleton, List.map_cons, List.map_nil] at hcond
  rw [starProjection_span_pair_eq hf hh hli g, qField_add, qField_smul, qField_smul] at hcond
  exact hcond

/-- **Two-regressor noncommutative quadratic conditional moment** (Bryc 2001, Corollary `q-reg3`,
Eq. `QV3`): for $-1 \le q < 1$ and linearly independent unit vectors $f, h \in \mathcal{H}$,
$$\mathbb{E}(X_g^2 \mid X_f, X_h) = (a X_f + b X_h)^2 + c I.$$ -/
theorem qNoncommRegression3_quad {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) (g : H) :
    IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H)) (qField q g ^ 2)
      (((qRegCoeffA f g h : ℂ) • qField q f + (qRegCoeffB f g h : ℂ) • qField q h) ^ 2 +
        (qRegVarC f g h : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H)) := by
  let _ : (Submodule.span ℝ ({f, h} : Set H)).HasOrthogonalProjection :=
    hasOrthogonalProjection_span_pair f h
  have hcond := (isQNoncommCondExp_qWick (H := H) hq1 hq2
    (K := Submodule.span ℝ ({f, h} : Set H)) [g, g]).add
    ((isQNoncommCondExp_one q (Submodule.span ℝ ({f, h} : Set H))).smul ((‖g‖ ^ 2 : ℝ) : ℂ))
  simp only [List.map_cons, List.map_nil] at hcond
  rw [qWick_pair q g, sub_add_cancel,
    qWick_pair q ((Submodule.span ℝ ({f, h} : Set H)).starProjection g : H),
    starProjection_span_pair_eq hf hh hli g, qField_add, qField_smul, qField_smul,
    sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, add_comm (-‖qRegCoeffA f g h • f + qRegCoeffB f g h • h‖ ^ 2) (‖g‖ ^ 2),
    ← sub_eq_add_neg, ← qRegVarC_def] at hcond
  exact hcond

/-- **Two-regressor constant conditional variance** (Bryc 2001, Section 2.4, Corollary `q-reg3`):
for $-1 \le q < 1$ and linearly independent unit vectors $f, h \in \mathcal{H}$,
$$\mathrm{Var}(X_g \mid X_f, X_h) = \mathbb{E}\bigl((X_g - (a X_f + b X_h))^2 \mid X_f, X_h\bigr)
  = c I.$$ -/
theorem qNoncommRegression3_condVar {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (hli : LinearIndependent ℝ ![f, h]) (g : H) :
    IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H))
      ((qField q g -
        ((qRegCoeffA f g h : ℂ) • qField q f + (qRegCoeffB f g h : ℂ) • qField q h)) ^ 2)
      ((qRegVarC f g h : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H)) := by
  let _ : (Submodule.span ℝ ({f, h} : Set H)).HasOrthogonalProjection :=
    hasOrthogonalProjection_span_pair f h
  set Y : QFockSpace q H →L[ℂ] QFockSpace q H :=
    (qRegCoeffA f g h : ℂ) • qField q f + (qRegCoeffB f g h : ℂ) • qField q h
  have hlin : IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H)) (qField q g) Y :=
    qNoncommRegression3_linear hq1 hq2 hf hh hli g
  have hY_mem : Y ∈ qGaussianSubCStarAlg q (Submodule.span ℝ ({f, h} : Set H)) := hlin.1
  have hquad := qNoncommRegression3_quad hq1 hq2 hf hh hli g
  have hXY : IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H)) (qField q g * Y) (Y ^ 2) := by
    rw [sq]; exact isQNoncommCondExp_mul_right hY_mem hlin
  have hYX : IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H)) (Y * qField q g) (Y ^ 2) := by
    rw [sq]; exact isQNoncommCondExp_mul_left hY_mem hlin
  have hYY : IsQNoncommCondExp q (Submodule.span ℝ ({f, h} : Set H)) (Y ^ 2) (Y ^ 2) :=
    isQNoncommCondExp_self (pow_mem hY_mem 2)
  have hcomb := ((hquad.sub hXY).sub hYX).add hYY
  have hexpand : qField q g ^ 2 - qField q g * Y - Y * qField q g + Y ^ 2 =
      (qField q g - Y) ^ 2 := by noncomm_ring
  have hrhs : Y ^ 2 + (qRegVarC f g h : ℂ) •
      (1 : QFockSpace q H →L[ℂ] QFockSpace q H) - Y ^ 2 - Y ^ 2 + Y ^ 2 =
      (qRegVarC f g h : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H) := by
    abel
  rw [hexpand, hrhs] at hcomb
  exact hcomb

end StandardizedTriplets

end Papers.arxiv_math_0009023
