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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_math_0009023.ClassicalRegression

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Polynomial

/-!
# Classical Versions of $q$-Brownian Motion and Repaired Proposition `\lbl{WWW}`

Formalization of Section 3.2 (Proposition `\lbl{WWW}` and dependent-increment implications) of
Włodzimierz Bryc, *Classical Versions of $q$-Gaussian Processes: Conditional Moments and Bell's
Inequality*, Comm. Math. Phys. 219 (2001), pp. 259–270 (`arXiv:math/0009023`), under standard
Lean axioms:

1. **Repaired Proposition `\lbl{WWW}`**: linear regression `qBrownian_condExp_linear`, quadratic
   conditional moment `qBrownian_condExp_quad`, and the conditional variance formula
   `qBrownian_condVar` for any classical version of $q$-Brownian motion with covariance
   $\min(u, v)$ and all `-1 < q < 1`.
2. **Dependent increments**: `qBrownian_not_indepIncrements` proving that any classical version of
   $q$-Brownian motion (`-1 < q < 1`) does not have independent increments.

## Main declarations

* `Papers.arxiv_math_0009023.qBrownian_condExp_linear`,
  `Papers.arxiv_math_0009023.qBrownian_condExp_quad`,
  `Papers.arxiv_math_0009023.qBrownian_condVar`: Section 3.2 linear regression and repaired
  Proposition `\lbl{WWW}`.
* `Papers.arxiv_math_0009023.qBrownian_not_indepIncrements`: non-independence of increments for
  classical versions of $q$-Brownian motion (Section 3.2).

## Source correspondence

* `main.tex`: Section 3.2, Proposition `\lbl{WWW}` and
  dependent-increments deduction (lines 755–790).

## Formalization notes

* Section 3.2, Proposition `\lbl{WWW}` (`arXiv:math/0009023v3` `main.tex` lines 769–782):
  the superseded 2001 *Comm. Math. Phys.* printed version contained
  $(t \tilde{X}_t - t_n \tilde{X}_{t_n})$ with $t$ and $t_n$ transposed; the exact conditional
  variance has $(t_n \tilde{X}_t - t \tilde{X}_{t_n})$, proved in `qBrownian_condVar` (matching
  `arXiv:math/0009023v3` directly), while the 2001 printed formula is refuted in
  `QBrownianCounterexample.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace Polynomial

/-! ### Section 3.2: Conditional Regression and Repaired Proposition `\lbl{WWW}` -/

section QBrownianMotion

private lemma strictMono_snoc {α : Type*} [Preorder α] {n : ℕ}
    {u : Fin (n + 1) → α} (hu : StrictMono u) {a : α} (ha : u (Fin.last n) < a) :
    StrictMono (Fin.snoc u a) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hu.monotone (Fin.le_last i)).trans_lt ha
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact hu (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma norm_h_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) (u : T) :
    ‖h u‖ ^ 2 = (u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, hcov u u, min_self]

private lemma norm_h_eq_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ)) (u : T) :
    ‖h u‖ = Real.sqrt (u : ℝ) := by
  rw [← norm_h_sq_eq hcov u, Real.sqrt_sq (norm_nonneg _)]

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n ↦ f i.castSucc) ++ [f (Fin.last n)] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  rw [List.getElem_ofFn]
  by_cases hlt : i < n
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
  · have heq : i = n := by omega
    subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]

private lemma prod_list_ofFn_snoc {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    (List.ofFn f).prod = (List.ofFn (fun i : Fin n ↦ f i.castSucc)).prod * f (Fin.last n) := by
  rw [list_ofFn_snoc, List.prod_append, List.prod_singleton]

private lemma prod_eval_update_last_mul {n : ℕ} (P : Fin (n + 1) → ℝ[X]) (M : ℝ[X])
    (x : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1), (Function.update P (Fin.last n) (P (Fin.last n) * M) i).eval (x i)) =
      (∏ i : Fin (n + 1), (P i).eval (x i)) * M.eval (x (Fin.last n)) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Function.update_self, eval_mul, mul_assoc]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]

private lemma list_ofFn_qField_update_last_mul {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (u : Fin (n + 1) → H) (P : Fin (n + 1) → ℝ[X]) (M : ℝ[X]) :
    (List.ofFn fun i : Fin (n + 1) ↦ aeval (qField q (u i))
      ((Function.update P (Fin.last n) (P (Fin.last n) * M) i).map (algebraMap ℝ ℂ))).prod =
      (List.ofFn fun i : Fin (n + 1) ↦ aeval (qField q (u i))
        ((P i).map (algebraMap ℝ ℂ))).prod *
        aeval (qField q (u (Fin.last n))) (M.map (algebraMap ℝ ℂ)) := by
  rw [prod_list_ofFn_snoc, prod_list_ofFn_snoc, Function.update_self, Polynomial.map_mul,
    map_mul, mul_assoc]
  congr 2; congr 1; ext i; rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]

private lemma eraseIdx_replicate_lt {α : Type*} (k : ℕ) (a : α) {j : ℕ} (hj : j < k) :
    (List.replicate k a).eraseIdx j = List.replicate (k - 1) a := by
  rw [List.eraseIdx_replicate]; simp [hj]

private lemma mul_prod_eraseIdx :
    ∀ (cs : List ℝ) (j : Fin cs.length), cs[j] * (cs.eraseIdx j).prod = cs.prod
  | [], j => Fin.elim0 j
  | _ :: _, ⟨0, _⟩ => by simp
  | c :: cs, ⟨k + 1, hk⟩ => by
    have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
    have ih := mul_prod_eraseIdx cs ⟨k, hk'⟩
    simp only [Fin.getElem_fin, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.prod_cons]
    have hidx : cs[k] = cs[(⟨k, hk'⟩ : Fin cs.length)] := rfl
    rw [mul_left_comm, hidx, ih]

private lemma qWick_map_smul_list_aux (q : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) :
    ∀ (m : ℕ) (cs : List ℝ), cs.length = m →
      qWick q (cs.map (· • f)) = ((cs.prod : ℝ) : ℂ) • qWick q (List.replicate cs.length f) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cs hlen_cs
    cases cs with
    | nil => simp
    | cons c cs =>
      have hlen_lt : cs.length < m := by simp only [List.length_cons] at hlen_cs; omega
      have hrep : List.replicate (cs.length + 1) f = f :: List.replicate cs.length f := rfl
      rw [List.map_cons, qWick_cons, List.length_cons, hrep, qWick_cons, qField_smul,
        ih cs.length hlen_lt cs rfl, smul_mul_smul_comm, ← Complex.ofReal_mul, List.prod_cons,
        smul_sub]
      congr 1; rw [Finset.smul_sum]
      have hlen : (cs.map (· • f)).length = (List.replicate cs.length f).length := by simp
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
      have hj_lt : (j : ℕ) < cs.length := by simpa using j.2
      let j₀ : Fin cs.length := ⟨j, hj_lt⟩
      have her1 : (cs.map (· • f)).eraseIdx j = (cs.eraseIdx j₀).map (· • f) :=
        List.eraseIdx_map (· • f) cs j
      have her2 : (List.replicate cs.length f).eraseIdx (finCongr hlen j) =
          List.replicate (cs.length - 1) f := eraseIdx_replicate_lt cs.length f hj_lt
      have hlen_er : (cs.eraseIdx j₀).length = cs.length - 1 := List.length_eraseIdx_of_lt hj_lt
      rw [show (cs.map (· • f))[j] = cs[j₀] • f by simp [j₀],
        show (List.replicate cs.length f)[finCongr hlen j] = f by simp,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        her1, ih _ (by omega) (cs.eraseIdx j₀) rfl, hlen_er, her2, smul_smul, smul_smul]
      refine congrArg (· • qWick q (List.replicate (cs.length - 1) f)) ?_
      have hidx : ((finCongr hlen j : Fin (List.replicate cs.length f).length) : ℕ) = (j : ℕ) := rfl
      rw [hidx, ← mul_prod_eraseIdx cs j₀]; push_cast; ring

private lemma isQNoncommCondExp_prod_poly_of_starProj_smul {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} [K.HasOrthogonalProjection] {f : H} (hf : ‖f‖ = 1) (hfK : f ∈ K)
    {m : ℕ} {u : Fin m → H} (hu : ∀ i, ∃ c : ℝ, (K.starProjection (u i) : H) = c • f)
    (P : Fin m → ℝ[X]) :
    ∃ R : ℝ[X], IsQNoncommCondExp q K
      (List.ofFn fun i : Fin m ↦ aeval (qField q (u i)) ((P i).map (algebraMap ℝ ℂ))).prod
      (aeval (qField q f) (R.map (algebraMap ℝ ℂ))) := by
  let S : Set H := Set.range u
  let W : Submodule ℝ (QFockSpace q H →L[ℂ] QFockSpace q H) :=
    Submodule.span ℝ {T | ∃ gs : List H, (∀ g ∈ gs, g ∈ S) ∧ T = qWick q gs}
  have h_one_W : (1 : QFockSpace q H →L[ℂ] QFockSpace q H) ∈ W :=
    Submodule.subset_span ⟨[], fun _ hg ↦ (List.not_mem_nil hg).elim, (qWick_nil q).symm⟩
  have h_smul_c : ∀ (r : ℝ) (T : QFockSpace q H →L[ℂ] QFockSpace q H),
      ((r : ℂ) • T) = r • T := fun r T ↦ algebraMap_smul ℂ r T
  have h_field_W : ∀ v ∈ S, ∀ T ∈ W, qField q v * T ∈ W := by
    intro v hv T hT
    induction hT using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨gs, hgs, rfl⟩
      have hmul : qField q v * qWick q gs = qWick q (v :: gs) +
          ∑ j : Fin gs.length, ((q ^ (j : ℕ) * ⟪v, gs[j]⟫_ℝ : ℝ) : ℂ) •
            qWick q (gs.eraseIdx j) := by rw [qWick_cons]; push_cast; abel
      rw [hmul]
      refine add_mem (Submodule.subset_span ⟨v :: gs, fun g hg ↦ ?_, rfl⟩)
        (sum_mem fun j _ ↦ ?_)
      · rcases List.mem_cons.mp hg with rfl | hg'; exacts [hv, hgs g hg']
      · rw [h_smul_c]
        exact Submodule.smul_mem W _ (Submodule.subset_span
          ⟨gs.eraseIdx j, fun g hg ↦ hgs g (List.mem_of_mem_eraseIdx hg), rfl⟩)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul _ _ _ hx => rw [mul_smul_comm]; exact W.smul_mem _ hx
  have h_pow_W : ∀ (v : H), v ∈ S → ∀ (k : ℕ) (T : QFockSpace q H →L[ℂ] QFockSpace q H),
      T ∈ W → qField q v ^ k * T ∈ W := fun v hv k T hT ↦ by
    induction k with
    | zero => simpa using hT
    | succ k ih => rw [pow_succ', mul_assoc]; exact h_field_W v hv _ ih
  have h_poly_W : ∀ (v : H), v ∈ S → ∀ (Q : ℝ[X]) (T : QFockSpace q H →L[ℂ] QFockSpace q H),
      T ∈ W → aeval (qField q v) (Q.map (algebraMap ℝ ℂ)) * T ∈ W := fun v hv Q T hT ↦ by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
    refine sum_mem fun k _ ↦ ?_
    have hcoeff : ((Q.map (algebraMap ℝ ℂ)).coeff k : ℂ) = (Q.coeff k : ℂ) := by simp
    rw [hcoeff, smul_mul_assoc, h_smul_c]; exact W.smul_mem _ (h_pow_W v hv k T hT)
  have h_prod_W : ∀ (k : ℕ) (v : Fin k → H) (Q : Fin k → ℝ[X]), (∀ i, v i ∈ S) →
      (List.ofFn fun i : Fin k ↦ aeval (qField q (v i)) ((Q i).map (algebraMap ℝ ℂ))).prod ∈ W := by
    intro k; induction k with
    | zero => intro _ _ _; simpa using h_one_W
    | succ k ih =>
      intro v Q hv; rw [List.ofFn_succ, List.prod_cons]
      exact h_poly_W (v 0) (hv 0) (Q 0) _
        (ih (fun i ↦ v i.succ) (fun i ↦ Q i.succ) (fun i ↦ hv i.succ))
  suffices hgen : ∀ T ∈ W, ∃ R : ℝ[X],
      IsQNoncommCondExp q K T (aeval (qField q f) (R.map (algebraMap ℝ ℂ))) from
    hgen _ (h_prod_W m u P (fun i ↦ ⟨i, rfl⟩))
  intro T hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨gs, hgs, rfl⟩
    have hproj : ∀ g ∈ gs, (K.starProjection g : H) = ⟪f, g⟫_ℝ • f := fun g hg ↦ by
      rcases hgs g hg with ⟨i, rfl⟩; rcases hu i with ⟨c, hc⟩
      have horth := K.starProjection_inner_eq_zero (u i) f hfK
      rw [hc, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hf, one_pow, mul_one, real_inner_comm f (u i),
        sub_eq_zero] at horth
      rw [hc, horth]
    let cs : List ℝ := gs.map (fun g ↦ ⟪f, g⟫_ℝ)
    have hmap : gs.map K.starProjection = cs.map (· • f) := by
      rw [List.map_map]; exact List.map_congr_left hproj
    have hcond := isQNoncommCondExp_qWick (H := H) hq1 hq2 (K := K) gs
    rw [hmap, qWick_map_smul_list_aux q f cs.length cs rfl, qWick_replicate q hf,
      List.length_map] at hcond
    refine ⟨C cs.prod * qHermite q gs.length, ?_⟩
    have hC : ((C cs.prod * qHermite q gs.length).map (algebraMap ℝ ℂ)) =
        C (cs.prod : ℂ) * (qHermite q gs.length).map (algebraMap ℝ ℂ) := by simp
    rw [hC, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hcond
  | zero => exact ⟨0, by simpa using isQNoncommCondExp_self (zero_mem _)⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨R₁, hR₁⟩; rcases hy with ⟨R₂, hR₂⟩
    exact ⟨R₁ + R₂, by simpa [Polynomial.map_add, map_add] using hR₁.add hR₂⟩
  | smul r x _ hx =>
    rcases hx with ⟨R, hR⟩
    refine ⟨C r * R, ?_⟩
    have hC : ((C r * R).map (algebraMap ℝ ℂ)) = C (r : ℂ) * R.map (algebraMap ℝ ℂ) := by simp
    rw [hC, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← h_smul_c r x]
    exact hR.smul (r : ℂ)

private lemma aeval_comp_smul_X {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (u : H) (Q : ℝ[X]) :
    aeval (qField q (c • u)) (Q.map (algebraMap ℝ ℂ)) =
      aeval (qField q u) ((Q.comp (C c * Polynomial.X)).map (algebraMap ℝ ℂ)) := by
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.aeval_comp, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, qField_smul]
  rfl

private lemma linearIndependent_two_of_inner_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1)
    (hfh : |⟪f, h⟫_ℝ| < 1) : LinearIndependent ℝ ![f, h] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : ‖c 0 • f + c 1 • h‖ ^ 2 = 0 := by
    have hsum : c 0 • f + c 1 • h = 0 := by simpa [Fin.sum_univ_two] using hc
    rw [hsum, norm_zero, sq, mul_zero]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hf, hh,
    mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial] at h0
  have hsq : (c 0 + c 1 * ⟪f, h⟫_ℝ) ^ 2 + (1 - ⟪f, h⟫_ℝ ^ 2) * c 1 ^ 2 = 0 := by linarith
  have h1 : 0 < 1 - ⟪f, h⟫_ℝ ^ 2 := by
    have : ⟪f, h⟫_ℝ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪f, h⟫_ℝ]
    linarith
  have hc1 : c 1 = 0 := by
    by_contra hne
    have hpos : 0 < (1 - ⟪f, h⟫_ℝ ^ 2) * c 1 ^ 2 := mul_pos h1 (sq_pos_iff.mpr hne)
    nlinarith [sq_nonneg (c 0 + c 1 * ⟪f, h⟫_ℝ)]
  have hc0 : c 0 = 0 := by
    rw [hc1] at hsq; have h0' : c 0 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h0'
  intro i; fin_cases i <;> assumption

private lemma qBrownian_regCoeff_eq {t_n s t : ℝ} (htn_pos : 0 < t_n) (hts : t_n < s) (hst : s < t)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g h : H}
    (hfg : ⟪f, g⟫_ℝ = Real.sqrt t_n / Real.sqrt s)
    (hgh : ⟪g, h⟫_ℝ = Real.sqrt s / Real.sqrt t)
    (hfh : ⟪f, h⟫_ℝ = Real.sqrt t_n / Real.sqrt t) :
    qRegCoeffA f g h = (Real.sqrt t_n / Real.sqrt s) * ((t - s) / (t - t_n)) ∧
    qRegCoeffB f g h = (Real.sqrt t / Real.sqrt s) * ((s - t_n) / (t - t_n)) := by
  have hs_pos : 0 < s := htn_pos.trans hts
  have ht_pos : 0 < t := hs_pos.trans hst
  have hrtn_ne := (Real.sqrt_pos.mpr htn_pos).ne'
  have hrs_ne := (Real.sqrt_pos.mpr hs_pos).ne'
  have hrt_ne := (Real.sqrt_pos.mpr ht_pos).ne'
  have hden_t : t - t_n ≠ 0 := (sub_pos.mpr (hts.trans hst)).ne'
  have hρ_id : 1 - (Real.sqrt t_n / Real.sqrt t) ^ 2 = (t - t_n) / t := by
    rw [div_pow, Real.sq_sqrt htn_pos.le, Real.sq_sqrt ht_pos.le]; field_simp [ht_pos.ne']
  constructor
  · rw [qRegCoeffA_def, hfg, hgh, hfh, hρ_id]
    field_simp [hrtn_ne, hrs_ne, hrt_ne, ht_pos.ne', hden_t]
    simp only [Real.sq_sqrt hs_pos.le, Real.sq_sqrt ht_pos.le]; ring
  · rw [qRegCoeffB_def, hfg, hgh, hfh, hρ_id]
    field_simp [hrtn_ne, hrs_ne, hrt_ne, ht_pos.ne', hden_t]
    simp only [Real.sq_sqrt htn_pos.le, Real.sq_sqrt hs_pos.le, Real.sq_sqrt ht_pos.le]; ring

private def qBrownianQuadRHS (q t_n s t x z : ℝ) : ℝ :=
  ((t - s) * (s - t_n) / (t - q * t_n)) *
    (1 + (z - x) * (t_n * z - t * x) * (1 - q) / (t - t_n) ^ 2) +
  (((t - s) / (t - t_n)) * x + ((s - t_n) / (t - t_n)) * z) ^ 2

private lemma qClassicalCondVarPoly_qBrownian {q t_n s t : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    (htn_pos : 0 < t_n) (hts : t_n < s) (hst : s < t)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1)
    (hfg : ⟪f, g⟫_ℝ = Real.sqrt t_n / Real.sqrt s)
    (hgh : ⟪g, h⟫_ℝ = Real.sqrt s / Real.sqrt t)
    (hfh : ⟪f, h⟫_ℝ = Real.sqrt t_n / Real.sqrt t) (x z : ℝ) :
    s * qClassicalCondVarPoly q f g h (x / Real.sqrt t_n, z / Real.sqrt t) =
      ((t - s) * (s - t_n) / (t - q * t_n)) *
        (1 + (z - x) * (t_n * z - t * x) * (1 - q) / (t - t_n) ^ 2) := by
  have hs_pos : 0 < s := htn_pos.trans hts
  have ht_pos : 0 < t := hs_pos.trans hst
  have hrtn_ne := (Real.sqrt_pos.mpr htn_pos).ne'
  have hrs_ne := (Real.sqrt_pos.mpr hs_pos).ne'
  have hrt_ne := (Real.sqrt_pos.mpr ht_pos).ne'
  have hden_t : t - t_n ≠ 0 := (sub_pos.mpr (hts.trans hst)).ne'
  set d : ℝ := t - q * t_n
  have hd_ne : d ≠ 0 := by dsimp [d]; nlinarith
  have hq_id : 1 - q * (Real.sqrt t_n / Real.sqrt t) ^ 2 = d / t := by
    rw [div_pow, Real.sq_sqrt htn_pos.le, Real.sq_sqrt ht_pos.le]; dsimp [d]
    field_simp [ht_pos.ne']
  obtain ⟨ha, hb⟩ := qBrownian_regCoeff_eq htn_pos hts hst hfg hgh hfh
  rw [qClassicalCondVarPoly_eq_foo1 hq1 hq2 hf hh, ha, hb, hfh, hq_id, div_pow,
    Real.sq_sqrt htn_pos.le, Real.sq_sqrt ht_pos.le]
  change s * _ = ((t - s) * (s - t_n) / d) * _
  field_simp [hrtn_ne, hrs_ne, hrt_ne, ht_pos.ne', hden_t, hd_ne]
  simp only [Real.sq_sqrt htn_pos.le, Real.sq_sqrt hs_pos.le, Real.sq_sqrt ht_pos.le]
  dsimp [d]; ring

private lemma isClassicalVersion_ae_abs_le_bound {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X) {u t : T} (hut : u ≤ t) :
    ∀ᵐ ω ∂μ, |X u ω| ≤ 2 * Real.sqrt (t : ℝ) / Real.sqrt (1 - q) := by
  have hbd := hcv.ae_abs_le hq1 hq2 u
  have hsqrt_le : Real.sqrt (u : ℝ) ≤ Real.sqrt (t : ℝ) := Real.sqrt_le_sqrt hut
  have hs_pos : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  filter_upwards [hbd] with ω hω
  rw [norm_h_eq_sqrt hcov u] at hω
  exact hω.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hs_pos)

private lemma integrable_of_measurable_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {M : ℝ} (hbd : ∀ᵐ ω ∂μ, |f ω| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (by filter_upwards [hbd] with ω hω; simpa [Real.norm_eq_abs] using hω)

private lemma list_ofFn_qField_eval_mem_span {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Submodule ℝ H} {m : ℕ} {u : Fin m → H}
    (hu : ∀ i, u i ∈ K) (P : Fin m → ℝ[X]) :
    (List.ofFn fun i : Fin m ↦ aeval (qField q (u i)) ((P i).map (algebraMap ℝ ℂ))).prod ∈
      qGaussianSubCStarAlg q K := by
  induction m with
  | zero => simp [one_mem]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact mul_mem (aeval_map_ofReal_mem_starSubalgebra _
      (qField_mem_qGaussianSubCStarAlg q (hu 0)) (P 0))
      (ih (fun i ↦ hu i.succ) (fun i ↦ P i.succ))

private lemma stronglyMeasurable_linear_comap {Ω : Type*} {T : Set ℝ} (X : T → Ω → ℝ)
    {n : ℕ} (ts : Fin (n + 1) → T) (t : T) (a' b' : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap
        (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) inferInstance]
      (fun ω ↦ a' * X (ts (Fin.last n)) ω + b' * X t ω) := by
  have hcont : Continuous fun v : Fin (n + 2) → ℝ ↦
      a' * v (Fin.last n).castSucc + b' * v (Fin.last (n + 1)) := by fun_prop
  have hcomp : (fun ω ↦ a' * X (ts (Fin.last n)) ω + b' * X t ω) =
      (fun v : Fin (n + 2) → ℝ ↦ a' * v (Fin.last n).castSucc + b' * v (Fin.last (n + 1))) ∘
        (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) := by ext ω; simp
  rw [hcomp]; exact (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private lemma qBrownian_proj_last_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts) {s t : T}
    (hts : ts (Fin.last n) < s) (hst : s < t) :
    let K : Submodule ℝ H := Submodule.span ℝ
      (Set.range (fun i : Fin (n + 2) ↦ h ((Fin.snoc ts t : Fin (n + 2) → T) i)))
    let _ : K.HasOrthogonalProjection := hasOrthogonalProjection_span_range _
    let a' : ℝ := ((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))
    let b' : ℝ := ((s : ℝ) - (ts (Fin.last n) : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))
    (K.starProjection (h s) : H) = a' • h (ts (Fin.last n)) + b' • h t := by
  intro K _ a' b'
  have hden : (t : ℝ) - (ts (Fin.last n) : ℝ) ≠ 0 := by
    have : (ts (Fin.last n) : ℝ) < (t : ℝ) := hts.trans hst; linarith
  have hmem : a' • h (ts (Fin.last n)) + b' • h t ∈ K :=
    add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Fin.last n).castSucc, by simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (n + 1), by simp⟩))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
        hcov s t, hcov (ts (Fin.last n)) t, hcov t t,
        min_eq_left (Subtype.coe_le_coe.mpr hst.le),
        min_eq_left (Subtype.coe_le_coe.mpr (hts.trans hst).le), min_self]
      dsimp only [a', b']; field_simp [hden]; ring
    | cast i =>
      simp only [Fin.snoc_castSucc]
      have hits : (ts i : ℝ) ≤ (ts (Fin.last n) : ℝ) := hts_mono.monotone (Fin.le_last i)
      have hit : (ts i : ℝ) ≤ (t : ℝ) := hits.trans (hts.trans hst).le
      have his : (ts i : ℝ) ≤ (s : ℝ) := hits.trans hts.le
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
        hcov s (ts i), hcov (ts (Fin.last n)) (ts i), hcov t (ts i),
        min_eq_right his, min_eq_right hits, min_eq_right hit]
      dsimp only [a', b']; field_simp [hden]; ring
  | zero => simp
  | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]

private lemma prod_eval_snoc_snoc {T : Set ℝ} {Ω : Type*} (X : T → Ω → ℝ) {n : ℕ}
    (ts : Fin (n + 1) → T) (s t : T) (P : Fin (n + 1) → ℝ[X]) (S Q : ℝ[X]) (ω : Ω) :
    (∏ k : Fin (n + 3),
        ((Fin.snoc (Fin.snoc P S) Q : Fin (n + 3) → ℝ[X]) k).eval
          (X ((Fin.snoc (Fin.snoc ts s) t : Fin (n + 3) → T) k) ω)) =
      (∏ i : Fin (n + 1), (P i).eval (X (ts i) ω)) * S.eval (X s ω) * Q.eval (X t ω) := by
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

private lemma list_ofFn_qField_snoc_snoc {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Set ℝ} (h : T → H) {n : ℕ}
    (ts : Fin (n + 1) → T) (s t : T) (P : Fin (n + 1) → ℝ[X]) (S Q : ℝ[X]) :
    (List.ofFn fun k : Fin (n + 3) ↦
        aeval (qField q (h ((Fin.snoc (Fin.snoc ts s) t : Fin (n + 3) → T) k)))
          (((Fin.snoc (Fin.snoc P S) Q : Fin (n + 3) → ℝ[X]) k).map (algebraMap ℝ ℂ))).prod =
      (List.ofFn fun i : Fin (n + 1) ↦
          aeval (qField q (h (ts i))) ((P i).map (algebraMap ℝ ℂ))).prod *
        aeval (qField q (h s)) (S.map (algebraMap ℝ ℂ)) *
        aeval (qField q (h t)) (Q.map (algebraMap ℝ ℂ)) := by
  rw [prod_list_ofFn_snoc]; simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [prod_list_ofFn_snoc]; simp only [Fin.snoc_last, Fin.snoc_castSucc]

private lemma qBrownian_test_poly_moment {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Set ℝ} {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {s t : T} (hts : ts (Fin.last n) < s) (hst : s < t)
    (P : Fin (n + 1) → ℝ[X]) (S Q : ℝ[X]) :
    ((∫ ω, (∏ i : Fin (n + 1), (P i).eval (X (ts i) ω)) *
        S.eval (X s ω) * Q.eval (X t ω) ∂μ : ℝ) : ℂ) =
      qVacuumExpectation q H
        ((List.ofFn fun i : Fin (n + 1) ↦
            aeval (qField q (h (ts i))) ((P i).map (algebraMap ℝ ℂ))).prod *
          aeval (qField q (h s)) (S.map (algebraMap ℝ ℂ)) *
          aeval (qField q (h t)) (Q.map (algebraMap ℝ ℂ))) := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  have hmono1 : StrictMono (Fin.snoc ts s : Fin (n + 2) → T) := strictMono_snoc hts_mono hts
  have hmono2 : StrictMono (Fin.snoc (Fin.snoc ts s) t : Fin (n + 3) → T) :=
    strictMono_snoc hmono1 (by simpa using hst)
  have hspec := (hcv'.2 (n + 3) (Fin.snoc (Fin.snoc ts s) t) hmono2
    (Fin.snoc (Fin.snoc P S) Q)).2
  simp_rw [prod_eval_snoc_snoc, list_ofFn_qField_snoc_snoc] at hspec
  exact hspec.symm

private lemma qBrownian_W_bd {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {s t : T} (hts : ts (Fin.last n) < s) (hst : s < t) (i : Fin (n + 2)) :
    ∀ᵐ ω ∂μ, |X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω| ≤
      2 * Real.sqrt (t : ℝ) / Real.sqrt (1 - q) := by
  refine isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv ?_
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (hts_mono.monotone (Fin.le_last j)).trans (hts.trans hst).le

private lemma qBrownian_integrable_snoc_past {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Set ℝ} {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {t : T} (htt : ts (Fin.last n) < t) (P : Fin (n + 1) → ℝ[X]) (Q : ℝ[X]) :
    Integrable (fun ω ↦ (∏ i : Fin (n + 1), (P i).eval (X (ts i) ω)) * Q.eval (X t ω)) μ := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  refine (hcv'.2 (n + 2) (Fin.snoc ts t) (strictMono_snoc hts_mono htt) (Fin.snoc P Q)).1.congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_last]; simp [Fin.snoc_castSucc]

private lemma qBrownian_integrable_snoc_last {q : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Set ℝ} {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {t : T} (htt : ts (Fin.last n) < t) (P : Fin (n + 1) → ℝ[X]) (M Q : ℝ[X]) :
    Integrable (fun ω ↦ (∏ i : Fin (n + 1), (P i).eval (X (ts i) ω)) *
      M.eval (X (ts (Fin.last n)) ω) * Q.eval (X t ω)) μ := by
  refine (qBrownian_integrable_snoc_past hcv ts hts_mono htt
    (Function.update P (Fin.last n) (P (Fin.last n) * M)) Q).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [prod_eval_update_last_mul]

/-- Linear conditional expectation for $q$-Brownian motion: for $-1 < q < 1$, any classical
version `X` with covariance $\min(u, v)$, and times $t_0 < \dots < t_n < s < t$,
$E(\tilde{X}_s \mid \tilde{X}_{t_0}, \dots, \tilde{X}_{t_n}, \tilde{X}_t)
= \frac{t - s}{t - t_n} \tilde{X}_{t_n} + \frac{s - t_n}{t - t_n} \tilde{X}_t$. -/
theorem qBrownian_condExp_linear {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H}
    (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {s t : T} (hts : ts (Fin.last n) < s) (hst : s < t) :
    μ[X s | MeasurableSpace.comap
        (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) inferInstance]
      =ᵐ[μ]
      fun ω ↦ (((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))) *
          X (ts (Fin.last n)) ω +
        (((s : ℝ) - (ts (Fin.last n) : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))) * X t ω := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  let a' : ℝ := ((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))
  let b' : ℝ := ((s : ℝ) - (ts (Fin.last n) : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))
  let W : Fin (n + 2) → Ω → ℝ := fun i ω ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω
  have hXs_int := integrable_of_measurable_ae_bound (hcv'.1 s)
    (isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv hst.le)
  have hXtn_int := integrable_of_measurable_ae_bound (hcv'.1 (ts (Fin.last n)))
    (isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv (hts.trans hst).le)
  have hXt_int := integrable_of_measurable_ae_bound (hcv'.1 t)
    (isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv le_rfl)
  refine ae_eq_condExp_of_forall_poly_prod_integral_eq (fun i ↦ hcv'.1 _)
    (qBrownian_W_bd hq1 hq2 hcov hcv ts hts_mono hts hst) hXs_int
    ((hXtn_int.const_mul a').add (hXt_int.const_mul b'))
    (stronglyMeasurable_linear_comap X ts t a' b') fun P ↦ ?_
  let P_past : Fin (n + 1) → ℝ[X] := fun i ↦ P i.castSucc
  let Q_t : ℝ[X] := P (Fin.last (n + 1))
  have hprod_split : ∀ ω, (∏ i : Fin (n + 2), (P i).eval (W i ω)) =
      (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) * Q_t.eval (X t ω) := fun ω ↦ by
    rw [Fin.prod_univ_castSucc]; simp [W, P_past, Q_t]
  have hlhs_mom := qBrownian_test_poly_moment hcv ts hts_mono hts hst P_past Polynomial.X Q_t
  have h1_mom := qBrownian_test_poly_moment hcv ts hts_mono hts hst
    (Function.update P_past (Fin.last n) (P_past (Fin.last n) * Polynomial.X)) 1 Q_t
  have h2_mom := qBrownian_test_poly_moment hcv ts hts_mono hts hst P_past 1 (Polynomial.X * Q_t)
  simp_rw [prod_eval_update_last_mul] at h1_mom
  rw [list_ofFn_qField_update_last_mul] at h1_mom
  simp only [eval_X, eval_one, mul_one, Polynomial.map_X, Polynomial.map_one,
    map_one, aeval_X, eval_mul, Polynomial.map_mul, map_mul] at hlhs_mom h1_mom h2_mom
  rw [← mul_assoc] at h2_mom
  have hlhs_eq : ∫ ω, (∏ i : Fin (n + 2), (P i).eval (W i ω)) * X s ω ∂μ =
      ∫ ω, (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) * X s ω * Q_t.eval (X t ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hprod_split ω]; ring)
  have hint1 := qBrownian_integrable_snoc_last hcv ts hts_mono (hts.trans hst) P_past
    Polynomial.X Q_t
  have hint2 := qBrownian_integrable_snoc_past hcv ts hts_mono (hts.trans hst) P_past
    (Polynomial.X * Q_t)
  simp only [eval_X, eval_mul] at hint1 hint2
  have hfun : (fun ω ↦ (∏ i : Fin (n + 2), (P i).eval (W i ω)) *
        (a' * X (ts (Fin.last n)) ω + b' * X t ω)) =
      fun ω ↦ a' * ((∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
          X (ts (Fin.last n)) ω * Q_t.eval (X t ω)) +
        b' * ((∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
          (X t ω * Q_t.eval (X t ω))) := by ext ω; rw [hprod_split ω]; ring
  rw [hlhs_eq, hfun, integral_add (hint1.const_mul a') (hint2.const_mul b'),
    integral_const_mul, integral_const_mul]
  apply Complex.ofReal_injective
  rw [hlhs_mom]; push_cast
  rw [show (∫ ω, (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
        X (ts (Fin.last n)) ω * Q_t.eval (X t ω) ∂μ : ℝ) = _ from rfl, h1_mom,
      show (∫ ω, (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
        (X t ω * Q_t.eval (X t ω)) ∂μ : ℝ) = _ from rfl, h2_mom]
  let K : Submodule ℝ H := Submodule.span ℝ
    (Set.range (fun i : Fin (n + 2) ↦ h ((Fin.snoc ts t : Fin (n + 2) → T) i)))
  let _ : K.HasOrthogonalProjection := hasOrthogonalProjection_span_range _
  have hproj := qBrownian_proj_last_two hcov ts hts_mono hts hst
  change (K.starProjection (h s) : H) = a' • h (ts (Fin.last n)) + b' • h t at hproj
  have hcond_nc := isQNoncommCondExp_qWick (H := H) hq1.le hq2 (K := K) [h s]
  simp only [qWick_singleton, List.map_cons, List.map_nil] at hcond_nc
  rw [hproj, qField_add, qField_smul, qField_smul] at hcond_nc
  have hU_mem : (List.ofFn fun i : Fin (n + 1) ↦
      aeval (qField q (h (ts i))) ((P_past i).map (algebraMap ℝ ℂ))).prod ∈
      qGaussianSubCStarAlg q K :=
    list_ofFn_qField_eval_mem_span (K := K)
      (fun i ↦ Submodule.subset_span ⟨i.castSucc, by simp⟩) _
  have hV_mem : aeval (qField q (h t)) (Q_t.map (algebraMap ℝ ℂ)) ∈ qGaussianSubCStarAlg q K :=
    aeval_map_ofReal_mem_starSubalgebra _ (qField_mem_qGaussianSubCStarAlg q
      (show h t ∈ K from Submodule.subset_span ⟨Fin.last (n + 1), by simp⟩)) Q_t
  rw [hcond_nc.2 _ hU_mem _ hV_mem, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, map_add, map_smul, map_smul]
  simp [smul_eq_mul]

private lemma qBrownian_condExp_quad_zero_case {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    (ts : Fin 1 → T) (hts_mono : StrictMono ts) {s t : T}
    (hts : ts (Fin.last 0) < s) (hst : s < t) (htn0 : (ts (Fin.last 0) : ℝ) = 0)
    (P : Fin 2 → ℝ[X]) :
    ∫ ω, (∏ i : Fin 2, (P i).eval (X ((Fin.snoc ts t : Fin 2 → T) i) ω)) * X s ω ^ 2 ∂μ =
      ∫ ω, (∏ i : Fin 2, (P i).eval (X ((Fin.snoc ts t : Fin 2 → T) i) ω)) *
        qBrownianQuadRHS q (ts (Fin.last 0) : ℝ) (s : ℝ) (t : ℝ)
          (X (ts (Fin.last 0)) ω) (X t ω) ∂μ := by
  let P_past : Fin 1 → ℝ[X] := fun i ↦ P i.castSucc
  let Q_t : ℝ[X] := P (Fin.last 1)
  have h0 : (ts 0 : ℝ) = 0 := by simpa [Fin.last_zero] using htn0
  have htn_norm0 : h (ts 0) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_h_sq_eq hcov (ts 0), h0]))
  have hXtn0 : ∀ᵐ ω ∂μ, X (ts 0) ω = 0 := by
    filter_upwards [hcv.ae_abs_le hq1 hq2 (ts 0)] with ω hω
    rw [htn_norm0, norm_zero, mul_zero, zero_div] at hω; exact abs_nonpos_iff.mp hω
  have hs_pos : 0 < (s : ℝ) := htn0 ▸ (hts : (ts (Fin.last 0) : ℝ) < (s : ℝ))
  have ht_pos : 0 < (t : ℝ) := hs_pos.trans hst
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hVL_ae : (fun ω ↦ qBrownianQuadRHS q (ts (Fin.last 0) : ℝ) (s : ℝ) (t : ℝ)
        (X (ts (Fin.last 0)) ω) (X t ω)) =ᵐ[μ]
      fun ω ↦ ((s : ℝ) / (t : ℝ)) ^ 2 * X t ω ^ 2 + (s : ℝ) * ((t : ℝ) - (s : ℝ)) / (t : ℝ) := by
    filter_upwards [hXtn0] with ω hω
    simp only [qBrownianQuadRHS, Fin.last_zero, h0, hω]; field_simp [ht_ne]; ring
  have hprod_split : ∀ ω, (∏ i : Fin 2, (P i).eval (X ((Fin.snoc ts t : Fin 2 → T) i) ω)) =
      (P_past 0).eval (X (ts 0) ω) * Q_t.eval (X t ω) := fun ω ↦ by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_one, Fin.snoc_castSucc, Fin.snoc_last]
  have hLHS_ae : (fun ω ↦ (∏ i : Fin 2, (P i).eval (X ((Fin.snoc ts t : Fin 2 → T) i) ω)) *
        X s ω ^ 2) =ᵐ[μ]
      fun ω ↦ (P_past 0).eval 0 * ((Polynomial.X ^ 2).eval (X s ω) * Q_t.eval (X t ω)) := by
    filter_upwards [hXtn0] with ω hω; rw [hprod_split ω, hω, eval_pow, eval_X]; ring
  have hRHS_ae : (fun ω ↦ (∏ i : Fin 2, (P i).eval (X ((Fin.snoc ts t : Fin 2 → T) i) ω)) *
        qBrownianQuadRHS q (ts (Fin.last 0) : ℝ) (s : ℝ) (t : ℝ)
          (X (ts (Fin.last 0)) ω) (X t ω)) =ᵐ[μ]
      fun ω ↦ (P_past 0).eval 0 *
        (((s : ℝ) / (t : ℝ)) ^ 2 * (Q_t.eval (X t ω) * X t ω ^ 2) +
          ((s : ℝ) * ((t : ℝ) - (s : ℝ)) / (t : ℝ)) * Q_t.eval (X t ω)) := by
    filter_upwards [hXtn0, hVL_ae] with ω hω hVL; rw [hprod_split ω, hω, hVL]; ring
  rw [integral_congr_ae hLHS_ae, integral_const_mul, integral_congr_ae hRHS_ae, integral_const_mul]
  congr 1
  have hQ2_int : Integrable (fun ω ↦ Q_t.eval (X t ω) * X t ω ^ 2) μ :=
    (qBrownian_integrable_snoc_past hcv ts hts_mono (hts.trans hst) (fun _ ↦ 1)
      (Q_t * Polynomial.X ^ 2)).congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hQ_int : Integrable (fun ω ↦ Q_t.eval (X t ω)) μ :=
    (qBrownian_integrable_snoc_past hcv ts hts_mono (hts.trans hst) (fun _ ↦ 1) Q_t).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp)
  rw [integral_add (hQ2_int.const_mul _) (hQ_int.const_mul _),
    integral_const_mul, integral_const_mul,
    show (fun ω ↦ Q_t.eval (X t ω) * X t ω ^ 2) = fun ω ↦ X t ω ^ 2 * Q_t.eval (X t ω) by
      ext ω; ring]
  apply Complex.ofReal_injective
  have hm_s := qBrownian_test_poly_moment hcv ts hts_mono hts hst (fun _ ↦ 1) (Polynomial.X ^ 2) Q_t
  have hm_t2 := qBrownian_test_poly_moment hcv ts hts_mono hts hst (fun _ ↦ 1) 1
    (Polynomial.X ^ 2 * Q_t)
  have hm_t0 := qBrownian_test_poly_moment hcv ts hts_mono hts hst (fun _ ↦ 1) 1 Q_t
  simp only [eval_one, Finset.prod_const_one, one_mul, eval_pow, eval_X, eval_mul,
    List.ofFn_succ, List.ofFn_zero, Polynomial.map_one, map_one, mul_one,
    List.prod_cons, List.prod_nil, Polynomial.map_pow, Polynomial.map_X, map_pow, aeval_X,
    Polynomial.map_mul, map_mul] at hm_s hm_t2 hm_t0
  simp only [eval_pow, eval_X]
  rw [hm_s]; push_cast; rw [hm_t2, hm_t0]
  let Kt : Submodule ℝ H := Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ h t))
  let _ : Kt.HasOrthogonalProjection := hasOrthogonalProjection_span_range _
  have hproj_t : (Kt.starProjection (h s) : H) = ((s : ℝ) / (t : ℝ)) • h t := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨_, rfl⟩
      rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        hcov s t, hcov t t, min_eq_left (Subtype.coe_le_coe.mpr hst.le), min_self]
      field_simp [ht_ne]; ring
    | zero => simp
    | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
  have hquad_t := qNoncommRegression_quad hq1.le hq2 (fun _ : Fin 1 ↦ h t) (h s)
    (fun _ ↦ (s : ℝ) / (t : ℝ)) (by simpa [Kt] using hproj_t)
  simp only [Fin.sum_univ_one] at hquad_t
  have hnorm_diff : ‖h s‖ ^ 2 -
      ‖((Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ h t)).starProjection (h s) : H)‖ ^ 2 =
      (s : ℝ) * ((t : ℝ) - (s : ℝ)) / (t : ℝ) := by
    change ‖h s‖ ^ 2 - ‖(Kt.starProjection (h s) : H)‖ ^ 2 = _
    rw [hproj_t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_h_sq_eq hcov s,
      norm_h_sq_eq hcov t]
    field_simp [ht_ne]
  rw [hnorm_diff] at hquad_t
  have hQ_mem : aeval (qField q (h t)) (Q_t.map (algebraMap ℝ ℂ)) ∈ qGaussianSubCStarAlg q Kt :=
    aeval_map_ofReal_mem_starSubalgebra _
      (qField_mem_qGaussianSubCStarAlg q (show h t ∈ Kt from Submodule.subset_span ⟨0, rfl⟩)) Q_t
  have hce := hquad_t.2 1 (one_mem _) _ hQ_mem
  simp only [one_mul] at hce
  rw [hce, smul_pow, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_smul,
    map_smul]
  simp only [smul_eq_mul]; push_cast; rfl

private lemma qBrownian_unit_triplet_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Set ℝ} {h : T → H}
    (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {t_n_t s t : T} (htn_pos : 0 < (t_n_t : ℝ)) (hts : t_n_t < s) (hst : s < t) :
    let f : H := (Real.sqrt (t_n_t : ℝ))⁻¹ • h t_n_t
    let g : H := (Real.sqrt (s : ℝ))⁻¹ • h s
    let h' : H := (Real.sqrt (t : ℝ))⁻¹ • h t
    ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖h'‖ = 1 ∧
    ⟪f, g⟫_ℝ = Real.sqrt (t_n_t : ℝ) / Real.sqrt (s : ℝ) ∧
    ⟪g, h'⟫_ℝ = Real.sqrt (s : ℝ) / Real.sqrt (t : ℝ) ∧
    ⟪f, h'⟫_ℝ = Real.sqrt (t_n_t : ℝ) / Real.sqrt (t : ℝ) ∧
    LinearIndependent ℝ ![f, h'] := by
  have hs_pos : 0 < (s : ℝ) := htn_pos.trans hts
  have ht_pos : 0 < (t : ℝ) := hs_pos.trans hst
  intro f g h'
  have hf : ‖f‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_h_eq_sqrt hcov, inv_mul_cancel₀ (Real.sqrt_pos.mpr htn_pos).ne']
  have hg : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_h_eq_sqrt hcov, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne']
  have hh' : ‖h'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_h_eq_sqrt hcov, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne']
  have hfg : ⟪f, g⟫_ℝ = Real.sqrt (t_n_t : ℝ) / Real.sqrt (s : ℝ) := by
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hcov t_n_t s,
      min_eq_left (Subtype.coe_le_coe.mpr hts.le)]
    field_simp [(Real.sqrt_pos.mpr htn_pos).ne', (Real.sqrt_pos.mpr hs_pos).ne']
    rw [Real.sq_sqrt htn_pos.le]
  have hgh : ⟪g, h'⟫_ℝ = Real.sqrt (s : ℝ) / Real.sqrt (t : ℝ) := by
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hcov s t,
      min_eq_left (Subtype.coe_le_coe.mpr hst.le)]
    field_simp [(Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
    rw [Real.sq_sqrt hs_pos.le]
  have hfh : ⟪f, h'⟫_ℝ = Real.sqrt (t_n_t : ℝ) / Real.sqrt (t : ℝ) := by
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hcov t_n_t t,
      min_eq_left (Subtype.coe_le_coe.mpr (hts.trans hst).le)]
    field_simp [(Real.sqrt_pos.mpr htn_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
    rw [Real.sq_sqrt htn_pos.le]
  have hfh_abs : |⟪f, h'⟫_ℝ| < 1 := by
    rw [hfh, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      div_lt_one (Real.sqrt_pos.mpr ht_pos)]
    exact Real.sqrt_lt_sqrt htn_pos.le (hts.trans hst)
  exact ⟨hf, hg, hh', hfg, hgh, hfh, linearIndependent_two_of_inner_lt hf hh' hfh_abs⟩

private lemma qBrownian_nc_quad_condExp {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts) {s t : T}
    (hts : ts (Fin.last n) < s) (hst : s < t) (htn_pos : 0 < (ts (Fin.last n) : ℝ))
    (P_past : Fin (n + 1) → ℝ[X]) (Q_t : ℝ[X]) :
    let t_n : ℝ := (ts (Fin.last n) : ℝ)
    let f : H := (Real.sqrt t_n)⁻¹ • h (ts (Fin.last n))
    let g : H := (Real.sqrt (s : ℝ))⁻¹ • h s
    let h' : H := (Real.sqrt (t : ℝ))⁻¹ • h t
    let U_op := (List.ofFn fun i : Fin (n + 1) ↦
      aeval (qField q (h (ts i))) ((P_past i).map (algebraMap ℝ ℂ))).prod
    let V_op := aeval (qField q (h t)) (Q_t.map (algebraMap ℝ ℂ))
    let S_quad : QFockSpace q H →L[ℂ] QFockSpace q H :=
      (qClassicalCoeffA q f g h' : ℂ) • qField q f ^ 2 +
        (qClassicalCoeffB q f g h' : ℂ) • (qField q f * qField q h') +
        (qClassicalCoeffC q f g h' : ℂ) • qField q h' ^ 2 +
        (qClassicalCoeffD q f g h' : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H)
    qVacuumExpectation q H (U_op * qField q g ^ 2 * V_op) =
      qVacuumExpectation q H (U_op * S_quad * V_op) := by
  intro t_n f g h' U_op V_op S_quad
  have hs_pos : 0 < (s : ℝ) := htn_pos.trans hts
  have ht_pos : 0 < (t : ℝ) := hs_pos.trans hst
  obtain ⟨hf, hg, hh', hfg, hgh, hfh, hli⟩ :=
    qBrownian_unit_triplet_inner hcov htn_pos hts hst
  obtain ⟨ha_eq, hb_eq⟩ := qBrownian_regCoeff_eq htn_pos hts hst hfg hgh hfh
  let K₂ : Submodule ℝ H := Submodule.span ℝ ({f, h'} : Set H)
  let _ : K₂.HasOrthogonalProjection := hasOrthogonalProjection_span_pair f h'
  have hproj_i : ∀ i : Fin (n + 1),
      (K₂.starProjection (h (ts i)) : H) = ((ts i : ℝ) / Real.sqrt t_n) • f := fun i ↦ by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert f _))) fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · have hle : (ts i : ℝ) ≤ t_n := hts_mono.monotone (Fin.le_last i)
        rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, hf, one_pow, mul_one, real_inner_comm,
          inner_smul_left, starRingEnd_apply, star_trivial, hcov, min_eq_right hle]; ring
      · have hle : (ts i : ℝ) ≤ (t : ℝ) :=
          (hts_mono.monotone (Fin.le_last i)).trans (hts.trans hst).le
        rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hfh,
          real_inner_comm, inner_smul_left, starRingEnd_apply, star_trivial, hcov, min_eq_right hle]
        dsimp only [t_n]
        field_simp [(Real.sqrt_pos.mpr htn_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']; ring
    | zero => simp
    | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
  have hfK₂ : f ∈ K₂ := Submodule.subset_span (Set.mem_insert f _)
  obtain ⟨P_tilde, hP_tilde⟩ := isQNoncommCondExp_prod_poly_of_starProj_smul hq1.le hq2 hf hfK₂
    (u := fun i ↦ h (ts i)) (fun i ↦ ⟨(ts i : ℝ) / Real.sqrt t_n, hproj_i i⟩) P_past
  let P_op := aeval (qField q f) (P_tilde.map (algebraMap ℝ ℂ))
  let Q_sc : ℝ[X] := Q_t.comp (C (Real.sqrt (t : ℝ)) * Polynomial.X)
  have hV_eq : V_op = aeval (qField q h') (Q_sc.map (algebraMap ℝ ℂ)) := by
    have hht : h t = Real.sqrt (t : ℝ) • h' := by
      dsimp only [h']; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne', one_smul]
    dsimp only [V_op, Q_sc]; conv_lhs => rw [hht]
    exact aeval_comp_smul_X (Real.sqrt (t : ℝ)) h' Q_t
  have hP_op_mem : P_op ∈ qGaussianSubCStarAlg q K₂ :=
    aeval_map_ofReal_mem_starSubalgebra _ (qField_mem_qGaussianSubCStarAlg q hfK₂) P_tilde
  have hV_mem_K2 : V_op ∈ qGaussianSubCStarAlg q K₂ := by
    rw [hV_eq]
    exact aeval_map_ofReal_mem_starSubalgebra _ (qField_mem_qGaussianSubCStarAlg q
      (show h' ∈ K₂ from Submodule.subset_span (Set.mem_insert_of_mem f rfl))) Q_sc
  have hquad_K2 := qNoncommRegression3_quad hq1.le hq2 hf hh' hli g
  let R_quad : QFockSpace q H →L[ℂ] QFockSpace q H :=
    ((qRegCoeffA f g h' : ℂ) • qField q f + (qRegCoeffB f g h' : ℂ) • qField q h') ^ 2 +
      (qRegVarC f g h' : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H)
  let K_full : Submodule ℝ H := Submodule.span ℝ
    (Set.range (fun i : Fin (n + 2) ↦ h ((Fin.snoc ts t : Fin (n + 2) → T) i)))
  let _ : K_full.HasOrthogonalProjection := hasOrthogonalProjection_span_range _
  have hR_quad_Kfull : IsQNoncommCondExp q K_full (qField q g ^ 2) R_quad := by
    have hrtn_ne := (Real.sqrt_pos.mpr htn_pos).ne'
    have hrt_ne := (Real.sqrt_pos.mpr ht_pos).ne'
    have hproj_full : (K_full.starProjection g : H) =
        qRegCoeffA f g h' • f + qRegCoeffB f g h' • h' := by
      have hproj1 := qBrownian_proj_last_two hcov ts hts_mono hts hst
      have hlin_comb : (Real.sqrt (s : ℝ))⁻¹ •
            ((((t : ℝ) - (s : ℝ)) / ((t : ℝ) - t_n)) • h (ts (Fin.last n)) +
              (((s : ℝ) - t_n) / ((t : ℝ) - t_n)) • h t) =
          qRegCoeffA f g h' • f + qRegCoeffB f g h' • h' := by
        dsimp only [f, h']
        rw [smul_add, smul_smul, smul_smul, ha_eq, hb_eq, smul_smul, smul_smul]
        dsimp only [t_n]; congr 1 <;> congr 1 <;> [field_simp [hrtn_ne]; field_simp [hrt_ne]]
      change (K_full.starProjection ((Real.sqrt (s : ℝ))⁻¹ • h s) : H) = _
      rw [map_smul, hproj1, hlin_comb]
    have hWick := (isQNoncommCondExp_qWick (H := H) hq1.le hq2 (K := K_full) [g, g]).add
      ((isQNoncommCondExp_one q K_full).smul ((‖g‖ ^ 2 : ℝ) : ℂ))
    simp only [List.map_cons, List.map_nil] at hWick
    have hpair : ∀ u : H, qWick q [u, u] + ((‖u‖ ^ 2 : ℝ) : ℂ) • 1 = qField q u ^ 2 := fun u ↦ by
      simp [qWick_cons, sq]
    have hqf : qField q (qRegCoeffA f g h' • f + qRegCoeffB f g h' • h') =
        (qRegCoeffA f g h' : ℂ) • qField q f + (qRegCoeffB f g h' : ℂ) • qField q h' := by
      rw [qField_add, qField_smul q (qRegCoeffA f g h') f, qField_smul q (qRegCoeffB f g h') h']
    have hpair_proj : qWick q [((K_full.starProjection g : H)), ((K_full.starProjection g : H))] +
        ((‖g‖ ^ 2 : ℝ) : ℂ) • 1 = R_quad := by
      rw [eq_sub_of_add_eq (hpair (K_full.starProjection g : H)), hproj_full, hqf,
        sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, ← Complex.ofReal_neg,
        ← Complex.ofReal_add, add_comm (-‖qRegCoeffA f g h' • f + qRegCoeffB f g h' • h'‖ ^ 2),
        ← sub_eq_add_neg, ← qRegVarC_def]
    rw [hpair g, hpair_proj] at hWick; exact hWick
  have hS_quad_mem : S_quad ∈ qGaussianSubCStarAlg q K₂ := by
    have hf_mem := qField_mem_qGaussianSubCStarAlg q hfK₂
    have hh'_mem := qField_mem_qGaussianSubCStarAlg q
      (show h' ∈ K₂ from Submodule.subset_span (Set.mem_insert_of_mem f rfl))
    exact add_mem (add_mem (add_mem (StarSubalgebra.smul_mem _ (pow_mem hf_mem 2) _)
      (StarSubalgebra.smul_mem _ (mul_mem hf_mem hh'_mem) _))
      (StarSubalgebra.smul_mem _ (pow_mem hh'_mem 2) _)) (StarSubalgebra.smul_mem _ (one_mem _) _)
  have hU_mem_Kfull : U_op ∈ qGaussianSubCStarAlg q K_full :=
    list_ofFn_qField_eval_mem_span (K := K_full)
      (fun i ↦ Submodule.subset_span ⟨i.castSucc, by simp⟩) _
  have hV_mem_Kfull : V_op ∈ qGaussianSubCStarAlg q K_full :=
    aeval_map_ofReal_mem_starSubalgebra _ (qField_mem_qGaussianSubCStarAlg q
      (show h t ∈ K_full from Submodule.subset_span ⟨Fin.last (n + 1), by simp⟩)) Q_t
  calc
    qVacuumExpectation q H (U_op * qField q g ^ 2 * V_op)
      = qVacuumExpectation q H (U_op * R_quad * V_op) :=
          hR_quad_Kfull.2 U_op hU_mem_Kfull V_op hV_mem_Kfull
    _ = qVacuumExpectation q H (1 * U_op * (R_quad * V_op)) := by simp [mul_assoc]
    _ = qVacuumExpectation q H (1 * P_op * (R_quad * V_op)) :=
          hP_tilde.2 1 (one_mem _) (R_quad * V_op) (mul_mem hquad_K2.1 hV_mem_K2)
    _ = qVacuumExpectation q H (P_op * R_quad * V_op) := by simp [mul_assoc]
    _ = qVacuumExpectation q H (P_op * qField q g ^ 2 * V_op) :=
          (hquad_K2.2 P_op hP_op_mem V_op hV_mem_K2).symm
    _ = qVacuumExpectation q H (P_op * S_quad * V_op) := by
          rw [hV_eq]
          exact qVacuumExpectation_quad_eq_classical_coeffs hq1 hq2 hf hg hh' hli P_tilde Q_sc
    _ = qVacuumExpectation q H (1 * P_op * (S_quad * V_op)) := by simp [mul_assoc]
    _ = qVacuumExpectation q H (1 * U_op * (S_quad * V_op)) :=
          (hP_tilde.2 1 (one_mem _) (S_quad * V_op) (mul_mem hS_quad_mem hV_mem_K2)).symm
    _ = qVacuumExpectation q H (U_op * S_quad * V_op) := by simp [mul_assoc]

private lemma qBrownian_nc_quad_moment {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts) {s t : T}
    (hts : ts (Fin.last n) < s) (hst : s < t) (htn_pos : 0 < (ts (Fin.last n) : ℝ))
    (P_past : Fin (n + 1) → ℝ[X]) (Q_t : ℝ[X]) :
    let t_n : ℝ := (ts (Fin.last n) : ℝ)
    let U_op := (List.ofFn fun i : Fin (n + 1) ↦
      aeval (qField q (h (ts i))) ((P_past i).map (algebraMap ℝ ℂ))).prod
    let V_op := aeval (qField q (h t)) (Q_t.map (algebraMap ℝ ℂ))
    ∃ α β γ δ : ℝ,
      (∀ x z : ℝ, qBrownianQuadRHS q t_n (s : ℝ) (t : ℝ) x z =
        α * x ^ 2 + β * x * z + γ * z ^ 2 + δ) ∧
      qVacuumExpectation q H (U_op * qField q (h s) ^ 2 * V_op) =
        (α : ℂ) * qVacuumExpectation q H (U_op * qField q (h (ts (Fin.last n))) ^ 2 * V_op) +
        (β : ℂ) * qVacuumExpectation q H
          (U_op * (qField q (h (ts (Fin.last n))) * qField q (h t)) * V_op) +
        (γ : ℂ) * qVacuumExpectation q H (U_op * qField q (h t) ^ 2 * V_op) +
        (δ : ℂ) * qVacuumExpectation q H (U_op * V_op) := by
  intro t_n U_op V_op
  let a' : ℝ := ((t : ℝ) - (s : ℝ)) / ((t : ℝ) - t_n)
  let b' : ℝ := ((s : ℝ) - t_n) / ((t : ℝ) - t_n)
  have hs_pos : 0 < (s : ℝ) := htn_pos.trans hts
  have ht_pos : 0 < (t : ℝ) := hs_pos.trans hst
  let f : H := (Real.sqrt t_n)⁻¹ • h (ts (Fin.last n))
  let g : H := (Real.sqrt (s : ℝ))⁻¹ • h s
  let h' : H := (Real.sqrt (t : ℝ))⁻¹ • h t
  obtain ⟨hf, _, hh', hfg, hgh, hfh, _⟩ := qBrownian_unit_triplet_inner hcov htn_pos hts hst
  obtain ⟨ha_eq, hb_eq⟩ := qBrownian_regCoeff_eq htn_pos hts hst hfg hgh hfh
  have h_nc_main := qBrownian_nc_quad_condExp hq1 hq2 hcov ts hts_mono hts hst htn_pos P_past Q_t
  have hrtn_ne := (Real.sqrt_pos.mpr htn_pos).ne'
  have hrs_ne := (Real.sqrt_pos.mpr hs_pos).ne'
  have hrt_ne := (Real.sqrt_pos.mpr ht_pos).ne'
  have hhs_sq : qField q (h s) ^ 2 = ((s : ℝ) : ℂ) • qField q g ^ 2 := by
    have hhs : h s = Real.sqrt (s : ℝ) • g := by
      dsimp only [g]; rw [smul_smul, mul_inv_cancel₀ hrs_ne, one_smul]
    conv_lhs => rw [hhs, qField_smul, smul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le]
  let α : ℝ := (s : ℝ) * qClassicalCoeffA q f g h' / t_n
  let β : ℝ := (s : ℝ) * qClassicalCoeffB q f g h' / (Real.sqrt t_n * Real.sqrt (t : ℝ))
  let γ : ℝ := (s : ℝ) * qClassicalCoeffC q f g h' / (t : ℝ)
  let δ : ℝ := (s : ℝ) * qClassicalCoeffD q f g h'
  refine ⟨α, β, γ, δ, fun x z ↦ ?_, ?_⟩
  · have hid := qClassicalCondVarPoly_qBrownian hq1 hq2 htn_pos hts hst hf hh' hfg hgh hfh x z
    have ha' : qRegCoeffA f g h' = (Real.sqrt t_n / Real.sqrt (s : ℝ)) * a' := by rw [ha_eq]
    have hb' : qRegCoeffB f g h' = (Real.sqrt (t : ℝ) / Real.sqrt (s : ℝ)) * b' := by rw [hb_eq]
    have hden : (t : ℝ) - t_n ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hts.trans hst))).ne'
    have hlin_id : a' * x + b' * z =
        Real.sqrt (s : ℝ) * (qRegCoeffA f g h' * (x / Real.sqrt t_n) +
          qRegCoeffB f g h' * (z / Real.sqrt (t : ℝ))) := by
      rw [ha', hb']; dsimp only [t_n, a', b']; field_simp [hrtn_ne, hrs_ne, hrt_ne, hden]
    have hlin_sq : (a' * x + b' * z) ^ 2 =
        (s : ℝ) * (qRegCoeffA f g h' * (x / Real.sqrt t_n) +
          qRegCoeffB f g h' * (z / Real.sqrt (t : ℝ))) ^ 2 := by
      rw [hlin_id, mul_pow, Real.sq_sqrt hs_pos.le]
    rw [qBrownianQuadRHS, show (((t : ℝ) - (s : ℝ)) / ((t : ℝ) - t_n) * x +
      ((s : ℝ) - t_n) / ((t : ℝ) - t_n) * z) = a' * x + b' * z from rfl,
      ← hid, hlin_sq, qClassicalCondVarPoly_def]
    dsimp only [α, β, γ, δ, f, g, h', t_n]
    rw [div_pow, div_pow, Real.sq_sqrt htn_pos.le, Real.sq_sqrt ht_pos.le]
    field_simp [htn_pos.ne', ht_pos.ne', hrtn_ne, hrt_ne]; ring
  · have hf_sc : qField q f = (((Real.sqrt t_n)⁻¹ : ℝ) : ℂ) • qField q (h (ts (Fin.last n))) := by
      dsimp only [f]; rw [qField_smul]
    have hh'_sc : qField q h' = (((Real.sqrt (t : ℝ))⁻¹ : ℝ) : ℂ) • qField q (h t) := by
      dsimp only [h']; rw [qField_smul]
    have hf2_sc : qField q f ^ 2 = ((t_n⁻¹ : ℝ) : ℂ) • qField q (h (ts (Fin.last n))) ^ 2 := by
      rw [hf_sc, smul_pow, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt htn_pos.le]
    have hh'2_sc : qField q h' ^ 2 = (((t : ℝ)⁻¹ : ℝ) : ℂ) • qField q (h t) ^ 2 := by
      rw [hh'_sc, smul_pow, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt ht_pos.le]
    have hfh_sc : qField q f * qField q h' =
        (((Real.sqrt t_n * Real.sqrt (t : ℝ))⁻¹ : ℝ) : ℂ) •
          (qField q (h (ts (Fin.last n))) * qField q (h t)) := by
      rw [hf_sc, hh'_sc, smul_mul_smul_comm, ← Complex.ofReal_mul, ← mul_inv]
    rw [hhs_sq, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, h_nc_main,
      hf2_sc, hh'2_sc, hfh_sc, smul_smul, smul_smul, smul_smul]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, map_add, map_smul,
      smul_eq_mul]
    dsimp only [α, β, γ, δ]; push_cast; ring

private lemma qBrownian_condExp_quad_pos_case {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts) {s t : T}
    (hts : ts (Fin.last n) < s) (hst : s < t) (htn_pos : 0 < (ts (Fin.last n) : ℝ))
    (P : Fin (n + 2) → ℝ[X]) :
    ∫ ω, (∏ i : Fin (n + 2), (P i).eval (X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω)) *
        X s ω ^ 2 ∂μ =
      ∫ ω, (∏ i : Fin (n + 2), (P i).eval (X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω)) *
        qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
          (X (ts (Fin.last n)) ω) (X t ω) ∂μ := by
  let P_past : Fin (n + 1) → ℝ[X] := fun i ↦ P i.castSucc
  let Q_t : ℝ[X] := P (Fin.last (n + 1))
  obtain ⟨α, β, γ, δ, hVL_id, hnc⟩ :=
    qBrownian_nc_quad_moment hq1 hq2 hcov ts hts_mono hts hst htn_pos P_past Q_t
  have hprod_split : ∀ ω,
      (∏ i : Fin (n + 2), (P i).eval (X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω)) =
      (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) * Q_t.eval (X t ω) := fun ω ↦ by
    rw [Fin.prod_univ_castSucc]; simp [P_past, Q_t]
  have hlhs_eq : ∫ ω,
      (∏ i : Fin (n + 2), (P i).eval (X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω)) *
        X s ω ^ 2 ∂μ =
      ∫ ω, (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
        X s ω ^ 2 * Q_t.eval (X t ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hprod_split ω]; ring)
  let fA : Ω → ℝ := fun ω ↦ (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
    X (ts (Fin.last n)) ω ^ 2 * Q_t.eval (X t ω)
  let fB : Ω → ℝ := fun ω ↦ (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
    X (ts (Fin.last n)) ω * (X t ω * Q_t.eval (X t ω))
  let fC : Ω → ℝ := fun ω ↦ (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
    (X t ω ^ 2 * Q_t.eval (X t ω))
  let fD : Ω → ℝ := fun ω ↦ (∏ i : Fin (n + 1), (P_past i).eval (X (ts i) ω)) *
    Q_t.eval (X t ω)
  have hVL_fun : (fun ω ↦
        (∏ i : Fin (n + 2), (P i).eval (X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω)) *
          qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
            (X (ts (Fin.last n)) ω) (X t ω)) =
      fun ω ↦ α * fA ω + β * fB ω + γ * fC ω + δ * fD ω := by
    ext ω; dsimp only [fA, fB, fC, fD]
    rw [hprod_split ω, hVL_id (X (ts (Fin.last n)) ω) (X t ω)]; ring
  have hintA := qBrownian_integrable_snoc_last hcv ts hts_mono (hts.trans hst) P_past
    (Polynomial.X ^ 2) Q_t
  have hintB := qBrownian_integrable_snoc_last hcv ts hts_mono (hts.trans hst) P_past
    Polynomial.X (Polynomial.X * Q_t)
  have hintC := qBrownian_integrable_snoc_past hcv ts hts_mono (hts.trans hst) P_past
    (Polynomial.X ^ 2 * Q_t)
  have hintD := qBrownian_integrable_snoc_past hcv ts hts_mono (hts.trans hst) P_past Q_t
  simp only [eval_pow, eval_X, eval_mul] at hintA hintB hintC hintD
  have hintABC : Integrable (fun ω ↦ α * fA ω + β * fB ω + γ * fC ω) μ :=
    ((hintA.const_mul α).add (hintB.const_mul β)).add (hintC.const_mul γ)
  have hintAB : Integrable (fun ω ↦ α * fA ω + β * fB ω) μ :=
    (hintA.const_mul α).add (hintB.const_mul β)
  rw [hlhs_eq, hVL_fun, integral_add hintABC (hintD.const_mul δ),
    integral_add hintAB (hintC.const_mul γ),
    integral_add (hintA.const_mul α) (hintB.const_mul β),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  apply Complex.ofReal_injective
  have hm_lhs := qBrownian_test_poly_moment hcv ts hts_mono hts hst P_past (Polynomial.X ^ 2) Q_t
  have hm_A := qBrownian_test_poly_moment hcv ts hts_mono hts hst
    (Function.update P_past (Fin.last n) (P_past (Fin.last n) * Polynomial.X ^ 2)) 1 Q_t
  have hm_B := qBrownian_test_poly_moment hcv ts hts_mono hts hst
    (Function.update P_past (Fin.last n) (P_past (Fin.last n) * Polynomial.X)) 1
    (Polynomial.X * Q_t)
  have hm_C := qBrownian_test_poly_moment hcv ts hts_mono hts hst P_past 1 (Polynomial.X ^ 2 * Q_t)
  have hm_D := qBrownian_test_poly_moment hcv ts hts_mono hts hst P_past 1 Q_t
  simp_rw [prod_eval_update_last_mul] at hm_A hm_B
  rw [list_ofFn_qField_update_last_mul] at hm_A hm_B
  simp only [eval_pow, eval_X, eval_one, mul_one, eval_mul,
    Polynomial.map_pow, Polynomial.map_X, map_pow, aeval_X,
    Polynomial.map_one, map_one, Polynomial.map_mul, map_mul] at hm_lhs hm_A hm_B hm_C hm_D
  rw [hm_lhs]; push_cast
  have hm_B' : ((∫ ω, fB ω ∂μ : ℝ) : ℂ) =
      qVacuumExpectation q H ((List.ofFn fun i : Fin (n + 1) ↦
          aeval (qField q (h (ts i))) ((P_past i).map (algebraMap ℝ ℂ))).prod *
        (qField q (h (ts (Fin.last n))) * qField q (h t)) *
        aeval (qField q (h t)) (Q_t.map (algebraMap ℝ ℂ))) := by
    simpa only [fB, mul_assoc] using hm_B
  have hm_C' : ((∫ ω, fC ω ∂μ : ℝ) : ℂ) =
      qVacuumExpectation q H ((List.ofFn fun i : Fin (n + 1) ↦
          aeval (qField q (h (ts i))) ((P_past i).map (algebraMap ℝ ℂ))).prod *
        qField q (h t) ^ 2 * aeval (qField q (h t)) (Q_t.map (algebraMap ℝ ℂ))) := by
    simpa only [fC, mul_assoc] using hm_C
  rw [show (∫ ω, fA ω ∂μ : ℝ) = _ from rfl, hm_A, hm_B', hm_C',
    show (∫ ω, fD ω ∂μ : ℝ) = _ from rfl, hm_D]
  exact hnc

/-- Quadratic conditional second moment for $q$-Brownian motion: for $-1 < q < 1$, any classical
version `X` with covariance $\min(u, v)$, and times $t_0 < \dots < t_n < s < t$,
$E(\tilde{X}_s^2 \mid \tilde{X}_{t_0}, \dots, \tilde{X}_{t_n}, \tilde{X}_t)$ equals the quadratic
conditional variance plus the square of the linear conditional expectation. -/
theorem qBrownian_condExp_quad {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H}
    (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {s t : T} (hts : ts (Fin.last n) < s) (hst : s < t) :
    μ[fun ω ↦ X s ω ^ 2 | MeasurableSpace.comap
        (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) inferInstance]
      =ᵐ[μ]
      fun ω ↦
        (((t : ℝ) - (s : ℝ)) * ((s : ℝ) - (ts (Fin.last n) : ℝ)) /
            ((t : ℝ) - q * (ts (Fin.last n) : ℝ))) *
          (1 + (X t ω - X (ts (Fin.last n)) ω) *
            ((ts (Fin.last n) : ℝ) * X t ω - (t : ℝ) * X (ts (Fin.last n)) ω) * (1 - q) /
            ((t : ℝ) - (ts (Fin.last n) : ℝ)) ^ 2) +
        ((((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))) * X (ts (Fin.last n)) ω +
          (((s : ℝ) - (ts (Fin.last n) : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))) *
            X t ω) ^ 2 := by
  have hT : ∀ x : T, 0 ≤ (x : ℝ) := fun x ↦ by
    have h0 := sq_nonneg ‖h x‖
    rwa [← real_inner_self_eq_norm_sq, hcov x x, min_self] at h0
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  let M : ℝ := 2 * Real.sqrt (t : ℝ) / Real.sqrt (1 - q)
  have hW_bd := qBrownian_W_bd hq1 hq2 hcov hcv ts hts_mono hts hst
  have hXs2_int : Integrable (fun ω ↦ X s ω ^ 2) μ := by
    refine integrable_of_measurable_ae_bound ((hcv'.1 s).pow_const 2) (M := M ^ 2) ?_
    filter_upwards [isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv hst.le] with ω hω
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hg_cont : Continuous fun v : Fin (n + 2) → ℝ ↦
      qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
        (v (Fin.last n).castSucc) (v (Fin.last (n + 1))) := by
    unfold qBrownianQuadRHS; fun_prop
  have hcomp_g : (fun ω ↦ qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
        (X (ts (Fin.last n)) ω) (X t ω)) =
      (fun v : Fin (n + 2) → ℝ ↦ qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
        (v (Fin.last n).castSucc) (v (Fin.last (n + 1)))) ∘
        (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) := by
    ext ω; simp
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap
        (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) inferInstance]
      (fun ω ↦ qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
        (X (ts (Fin.last n)) ω) (X t ω)) := by
    rw [hcomp_g]; exact (hg_cont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable (fun ω ↦ qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
      (X (ts (Fin.last n)) ω) (X t ω)) μ := by
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin (n + 2) ↦
      isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg_cont.continuousOn
    refine integrable_of_measurable_ae_bound
      (hg_meas.measurable.mono (measurable_pi_iff.mpr fun i ↦ hcv'.1 _).comap_le le_rfl) (M := B) ?_
    filter_upwards [ae_all_iff.mpr hW_bd] with ω hω
    have hbd_ω := hB _ fun i _ ↦ abs_le.mp (hω i)
    rw [Real.norm_eq_abs] at hbd_ω; simpa [hcomp_g] using hbd_ω
  change μ[fun ω ↦ X s ω ^ 2 | _] =ᵐ[μ]
    fun ω ↦ qBrownianQuadRHS q (ts (Fin.last n) : ℝ) (s : ℝ) (t : ℝ)
      (X (ts (Fin.last n)) ω) (X t ω)
  refine ae_eq_condExp_of_forall_poly_prod_integral_eq (fun i ↦ hcv'.1 _) hW_bd hXs2_int hg_int
    hg_meas fun P ↦ ?_
  rcases eq_or_lt_of_le (hT (ts (Fin.last n))) with htn0 | htn_pos
  · have hts0 : ts 0 = ts (Fin.last n) := Subtype.ext
      (le_antisymm (hts_mono.monotone (Fin.zero_le (Fin.last n))) (htn0 ▸ hT (ts 0)))
    have hn0 : n = 0 := by
      have h0 : (0 : Fin (n + 1)) = Fin.last n := hts_mono.injective hts0
      simpa [Fin.ext_iff] using h0.symm
    subst hn0
    exact qBrownian_condExp_quad_zero_case hq1 hq2 hcov hcv ts hts_mono hts hst htn0.symm P
  · exact qBrownian_condExp_quad_pos_case hq1 hq2 hcov hcv ts hts_mono hts hst htn_pos P

private abbrev qBrownianFilt {T : Set ℝ} {Ω : Type*} (X : T → Ω → ℝ) {n : ℕ}
    (ts : Fin (n + 1) → T) (t : T) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) inferInstance

private lemma integrable_mul_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hf_bd : ∀ᵐ ω ∂μ, |f ω| ≤ M₁)
    (hg_bd : ∀ᵐ ω ∂μ, |g ω| ≤ M₂) : Integrable (fun ω ↦ f ω * g ω) μ := by
  refine integrable_of_measurable_ae_bound (hf.mul hg) (M := M₁ * M₂) ?_
  filter_upwards [hf_bd, hg_bd] with ω h1 h2
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hM₁

private lemma integrable_pow_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {M : ℝ}
    (hf_bd : ∀ᵐ ω ∂μ, |f ω| ≤ M) (k : ℕ) : Integrable (fun ω ↦ f ω ^ k) μ := by
  refine integrable_of_measurable_ae_bound (hf.pow_const k) (M := M ^ k) ?_
  filter_upwards [hf_bd] with ω hω
  simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hω k

/-- Conditional variance of a classical version of $q$-Brownian motion: for $-1 < q < 1$,
covariance $\min(u, v)$, and $t_0 < \dots < t_n < s < t$,
$\mathrm{Var}(\tilde{X}_s \mid \tilde{X}_{t_0}, \dots, \tilde{X}_{t_n}, \tilde{X}_t)
= \frac{(t - s)(s - t_n)}{t - q t_n}\bigl(1 + (\tilde{X}_t - \tilde{X}_{t_n})
(t_n \tilde{X}_t - t \tilde{X}_{t_n})(1 - q)/(t - t_n)^2\bigr)$. -/
theorem qBrownian_condVar {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H}
    (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {n : ℕ} (ts : Fin (n + 1) → T) (hts_mono : StrictMono ts)
    {s t : T} (hts : ts (Fin.last n) < s) (hst : s < t) :
    μ[fun ω ↦ (X s ω -
        μ[X s | MeasurableSpace.comap
          (fun ω' (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω')
          inferInstance] ω) ^ 2 |
        MeasurableSpace.comap
          (fun ω (i : Fin (n + 2)) ↦ X ((Fin.snoc ts t : Fin (n + 2) → T) i) ω) inferInstance]
      =ᵐ[μ]
      fun ω ↦
        (((t : ℝ) - (s : ℝ)) * ((s : ℝ) - (ts (Fin.last n) : ℝ)) /
            ((t : ℝ) - q * (ts (Fin.last n) : ℝ))) *
          (1 + (X t ω - X (ts (Fin.last n)) ω) *
            ((ts (Fin.last n) : ℝ) * X t ω - (t : ℝ) * X (ts (Fin.last n)) ω) * (1 - q) /
            ((t : ℝ) - (ts (Fin.last n) : ℝ)) ^ 2) := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  let a' : ℝ := ((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))
  let b' : ℝ := ((s : ℝ) - (ts (Fin.last n) : ℝ)) / ((t : ℝ) - (ts (Fin.last n) : ℝ))
  let L : Ω → ℝ := fun ω ↦ a' * X (ts (Fin.last n)) ω + b' * X t ω
  have hm_le : qBrownianFilt X ts t ≤ ‹MeasurableSpace Ω› :=
    (measurable_pi_iff.mpr fun i ↦ hcv'.1 _).comap_le
  have hlin : μ[X s | qBrownianFilt X ts t] =ᵐ[μ] L :=
    qBrownian_condExp_linear hq1 hq2 hcov hcv ts hts_mono hts hst
  have hquad : μ[fun ω ↦ X s ω ^ 2 | qBrownianFilt X ts t] =ᵐ[μ] _ :=
    qBrownian_condExp_quad hq1 hq2 hcov hcv ts hts_mono hts hst
  change μ[fun ω ↦ (X s ω - μ[X s | qBrownianFilt X ts t] ω) ^ 2 | qBrownianFilt X ts t] =ᵐ[μ] _
  refine (condExp_congr_ae (by filter_upwards [hlin] with ω hω; rw [hω])).trans ?_
  let M : ℝ := 2 * Real.sqrt (t : ℝ) / Real.sqrt (1 - q)
  have hXs_bd := isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv hst.le
  have hL_bd : ∀ᵐ ω ∂μ, |L ω| ≤ (|a'| + |b'|) * M := by
    filter_upwards [isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv (hts.trans hst).le,
      isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv (le_refl t)] with ω h1 h2
    calc
      |a' * X (ts (Fin.last n)) ω + b' * X t ω|
        ≤ |a'| * |X (ts (Fin.last n)) ω| + |b'| * |X t ω| := by
          simpa [abs_mul] using abs_add_le (a' * X (ts (Fin.last n)) ω) (b' * X t ω)
      _ ≤ (|a'| + |b'|) * M := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hL_meas := stronglyMeasurable_linear_comap X ts t a' b'
  have hL_meas_amb : Measurable L := hL_meas.measurable.mono hm_le le_rfl
  have hXs_int := integrable_of_measurable_ae_bound (hcv'.1 s) hXs_bd
  have hXs2_int := integrable_pow_of_ae_bound (hcv'.1 s) hXs_bd 2
  have hLXs_int := integrable_mul_of_ae_bound hL_meas_amb (hcv'.1 s) (by positivity) hL_bd hXs_bd
  have hL2_int := integrable_pow_of_ae_bound hL_meas_amb hL_bd 2
  have hcond_2LXs : μ[fun ω ↦ 2 * (L ω * X s ω) | qBrownianFilt X ts t] =ᵐ[μ]
      fun ω ↦ 2 * (L ω * L ω) := by
    have hsm := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ L ω * X s ω) (qBrownianFilt X ts t)
    have hmul : μ[fun ω ↦ L ω * X s ω | qBrownianFilt X ts t] =ᵐ[μ]
        fun ω ↦ L ω * μ[X s | qBrownianFilt X ts t] ω :=
      condExp_mul_of_stronglyMeasurable_left hL_meas hLXs_int hXs_int
    rw [show (2 : ℝ) • (fun ω ↦ L ω * X s ω) = fun ω ↦ 2 * (L ω * X s ω) by
      ext ω; simp [smul_eq_mul]] at hsm
    filter_upwards [hsm, hmul, hlin] with ω h1 h2 h3; rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  have hcond_L2 : μ[fun ω ↦ L ω ^ 2 | qBrownianFilt X ts t] =ᵐ[μ] fun ω ↦ L ω ^ 2 :=
    (condExp_of_stronglyMeasurable hm_le (hL_meas.pow 2) hL2_int).eventuallyEq
  have hadd := condExp_add (hXs2_int.sub (hLXs_int.const_mul 2)) hL2_int (qBrownianFilt X ts t)
  have hsub := condExp_sub hXs2_int (hLXs_int.const_mul 2) (qBrownianFilt X ts t)
  have hsq_eq : (fun ω ↦ (X s ω - L ω) ^ 2) =
      ((fun ω ↦ X s ω ^ 2) - fun ω ↦ 2 * (L ω * X s ω)) + fun ω ↦ L ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsq_eq]
  filter_upwards [hadd, hsub, hquad, hcond_2LXs, hcond_L2] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2; rw [h1, h2, h3, h4, h5]; ring

private lemma qBrownian_expect_eq_zero {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : Set ℝ} {h : T → H}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X) (u : T) :
    ∫ ω, X u ω ∂μ = 0 := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  have hmono : StrictMono (fun _ : Fin 1 ↦ u) := fun i j hij ↦ by omega
  have hspec := (hcv'.2 1 (fun _ ↦ u) hmono (fun _ ↦ Polynomial.X)).2
  let K0 : Submodule ℝ H := Submodule.span ℝ (Set.range (fun i : Fin 0 ↦ Fin.elim0 i))
  let _ : K0.HasOrthogonalProjection := hasOrthogonalProjection_span_range _
  have hproj0 : (K0.starProjection (h u) : H) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem _) fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, _⟩; exact Fin.elim0 i
    | zero => simp
    | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
  have hcond := isQNoncommCondExp_qWick (H := H) hq1.le hq2 (K := K0) [h u]
  simp only [qWick_singleton, hproj0, qField_zero, List.map_cons, List.map_nil] at hcond
  have hvac := hcond.2 1 (one_mem _) 1 (one_mem _)
  simp only [one_mul, mul_one, map_zero] at hvac
  simp only [Fin.prod_univ_one, eval_X, List.ofFn_succ, List.ofFn_zero, Polynomial.map_X,
    aeval_X, List.prod_cons, List.prod_nil, mul_one] at hspec
  exact Complex.ofReal_injective (by rw [← hspec, hvac, Complex.ofReal_zero])

private lemma qBrownian_expect_sq_eq {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X) (u : T) :
    ∫ ω, X u ω ^ 2 ∂μ = (u : ℝ) := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  have hmono : StrictMono (fun _ : Fin 1 ↦ u) := fun i j hij ↦ by omega
  have hspec := (hcv'.2 1 (fun _ ↦ u) hmono (fun _ ↦ Polynomial.X ^ 2)).2
  have hvac := qVacuumExpectation_qField_mul_qField hq1.le hq2 (h u) (h u)
  rw [← sq, hcov u u, min_self] at hvac
  simp only [Fin.prod_univ_one, eval_pow, eval_X, List.ofFn_succ, List.ofFn_zero,
    Polynomial.map_pow, Polynomial.map_X, map_pow, aeval_X, List.prod_cons, List.prod_nil,
    mul_one] at hspec
  exact Complex.ofReal_injective (by rw [← hspec, hvac])

private lemma qBrownian_expect_mul_eq_left {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X) {u v : T} (huv : u < v) :
    ∫ ω, X u ω * X v ω ∂μ = (u : ℝ) := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  have hmono : StrictMono ![u, v] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hspec := (hcv'.2 2 ![u, v] hmono (fun _ ↦ Polynomial.X)).2
  have hvac := qVacuumExpectation_qField_mul_qField hq1.le hq2 (h u) (h v)
  rw [hcov u v, min_eq_left (Subtype.coe_le_coe.mpr huv.le)] at hvac
  simp only [Fin.prod_univ_two, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, eval_X, List.ofFn_succ, List.ofFn_zero, Polynomial.map_X, aeval_X,
    List.prod_cons, List.prod_nil, mul_one] at hspec
  exact Complex.ofReal_injective (by rw [← hspec, hvac])

private lemma qBrownian_expect_sub_sq_eq {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H} (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X) {u v : T} (huv : u < v) :
    ∫ ω, (X v ω - X u ω) ^ 2 ∂μ = (v : ℝ) - (u : ℝ) := by
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  let M : ℝ := 2 * Real.sqrt (v : ℝ) / Real.sqrt (1 - q)
  have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hu_bd := isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv huv.le
  have hv_bd := isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv (le_refl v)
  have hv2_int := integrable_pow_of_ae_bound (hcv'.1 v) hv_bd 2
  have hu2_int := integrable_pow_of_ae_bound (hcv'.1 u) hu_bd 2
  have huv_int := integrable_mul_of_ae_bound (hcv'.1 u) (hcv'.1 v) hM_nn hu_bd hv_bd
  have hfun : ∀ ω, (X v ω - X u ω) ^ 2 = (X v ω ^ 2 - 2 * (X u ω * X v ω)) + X u ω ^ 2 :=
    fun ω ↦ by ring
  have hint1 := integral_sub hv2_int (huv_int.const_mul 2)
  have hint2 := integral_add (hv2_int.sub (huv_int.const_mul 2)) hu2_int
  simp only [Pi.sub_apply, integral_const_mul] at hint1 hint2
  simp_rw [hfun]
  rw [hint2, hint1, qBrownian_expect_sq_eq hq1 hq2 hcov hcv v,
    qBrownian_expect_mul_eq_left hq1 hq2 hcov hcv huv, qBrownian_expect_sq_eq hq1 hq2 hcov hcv u]
  ring

/-- Non-independence of increments for classical versions of $q$-Brownian motion
(Bryc 2001, Section 3.2): for `-1 < q < 1` and times $0 < t_1 < s < t$, the random variable
$\tilde{X}_{t_1}$ is not independent of the pair of increments
$(\tilde{X}_s - \tilde{X}_{t_1}, \tilde{X}_t - \tilde{X}_s)$. -/
theorem qBrownian_not_indepIncrements {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Set ℝ} {h : T → H}
    (hcov : ∀ u v : T, ⟪h u, h v⟫_ℝ = min (u : ℝ) (v : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hcv : IsClassicalVersion (q := q) h μ X)
    {t₁ s t : T} (ht₁_pos : 0 < (t₁ : ℝ)) (ht₁s : t₁ < s) (hst : s < t) :
    ¬ ProbabilityTheory.IndepFun (X t₁) (fun ω ↦ (X s ω - X t₁ ω, X t ω - X s ω)) μ := by
  intro hind
  have hcv' := hcv; rw [isClassicalVersion_def] at hcv'
  let ts : Fin 1 → T := ![t₁]
  have hts_mono : StrictMono ts := fun i j hij ↦ by omega
  have hts : ts (Fin.last 0) < s := by simpa [ts] using ht₁s
  let U : Ω → ℝ := X t₁
  let W : Ω → ℝ := fun ω ↦ X t ω - X t₁ ω
  let a' : ℝ := ((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (t₁ : ℝ))
  let b' : ℝ := ((s : ℝ) - (t₁ : ℝ)) / ((t : ℝ) - (t₁ : ℝ))
  let L : Ω → ℝ := fun ω ↦ a' * X t₁ ω + b' * X t ω
  let Z : Ω → ℝ := fun ω ↦ X s ω - L ω
  let M : ℝ := 2 * Real.sqrt (t : ℝ) / Real.sqrt (1 - q)
  have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have ht₁_bd := isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv (ht₁s.trans hst).le
  have hs_bd := isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv hst.le
  have ht_bd := isClassicalVersion_ae_abs_le_bound hq1 hq2 hcov hcv (le_refl t)
  have hU_meas : Measurable U := hcv'.1 t₁
  have hW_meas : Measurable W := (hcv'.1 t).sub (hcv'.1 t₁)
  have hZ_meas : Measurable Z :=
    (hcv'.1 s).sub (((hcv'.1 t₁).const_mul a').add ((hcv'.1 t).const_mul b'))
  have hW_bd : ∀ᵐ ω ∂μ, |W ω| ≤ 2 * M := by
    filter_upwards [ht_bd, ht₁_bd] with ω h1 h2
    calc
      |X t ω - X t₁ ω| ≤ |X t ω| + |X t₁ ω| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  have hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ (1 + |a'| + |b'|) * M := by
    filter_upwards [hs_bd, ht₁_bd, ht_bd] with ω h1 h2 h3
    calc
      |X s ω - (a' * X t₁ ω + b' * X t ω)|
        ≤ |X s ω| + (|a'| * |X t₁ ω| + |b'| * |X t ω|) := by
          simpa [abs_mul] using (abs_sub _ _).trans
            (add_le_add le_rfl (abs_add_le (a' * X t₁ ω) (b' * X t ω)))
      _ ≤ (1 + |a'| + |b'|) * M := by nlinarith [abs_nonneg a', abs_nonneg b']
  have hZ2_bd : ∀ᵐ ω ∂μ, |Z ω ^ 2| ≤ ((1 + |a'| + |b'|) * M) ^ 2 := by
    filter_upwards [hZ_bd] with ω hω; simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hW3_bd : ∀ᵐ ω ∂μ, |W ω ^ 3| ≤ (2 * M) ^ 3 := by
    filter_upwards [hW_bd] with ω hω; simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hω 3
  have hEU0 : ∫ ω, U ω ∂μ = 0 := qBrownian_expect_eq_zero hq1 hq2 hcv t₁
  have hden : (t : ℝ) - (t₁ : ℝ) ≠ 0 :=
    (sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht₁s.trans hst))).ne'
  -- Step 1: By independence of `X t₁` and `(X s - X t₁, X t - X s)`, `E[U * W * Z^2] = 0`.
  have hI_zero : ∫ ω, U ω * W ω * Z ω ^ 2 ∂μ = 0 := by
    let φ : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) * (p.1 - b' * (p.1 + p.2)) ^ 2
    have hφ_meas : Measurable φ := (by dsimp [φ]; fun_prop : Continuous φ).measurable
    have hWZ2_eq : (fun ω ↦ W ω * Z ω ^ 2) = φ ∘ fun ω ↦ (X s ω - X t₁ ω, X t ω - X s ω) := by
      ext ω; dsimp only [Function.comp_apply, W, Z, L, a', b', φ]; field_simp [hden]; ring
    have hind_WZ2 : IndepFun U (fun ω ↦ W ω * Z ω ^ 2) μ := by
      rw [hWZ2_eq]; exact hind.comp measurable_id hφ_meas
    have hWZ2_int := integrable_mul_of_ae_bound hW_meas (hZ_meas.pow_const 2) (by positivity)
      hW_bd hZ2_bd
    have hassoc : (fun ω ↦ U ω * W ω * Z ω ^ 2) = fun ω ↦ U ω * (W ω * Z ω ^ 2) := by
      ext ω; ring
    rw [hassoc, hind_WZ2.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
      hWZ2_int.aestronglyMeasurable, hEU0, zero_mul]
  -- Step 2: Conditioning on `(X t₁, X t)` via `qBrownian_condVar` shows `E[U * W * Z^2] < 0`.
  have hm_le : MeasurableSpace.comap
      (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance ≤
      ‹MeasurableSpace Ω› := (measurable_pi_iff.mpr fun i ↦ hcv'.1 _).comap_le
  have hUW_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance]
      (fun ω ↦ U ω * W ω) := by
    have hc : Continuous fun v : Fin 2 → ℝ ↦ v 0 * (v 1 - v 0) := by fun_prop
    have hcomp : (fun ω ↦ U ω * W ω) = (fun v : Fin 2 → ℝ ↦ v 0 * (v 1 - v 0)) ∘
        (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) := by
      ext ω; simp [U, W, ts]
    rw [hcomp]; exact (hc.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hUW_bd : ∀ᵐ ω ∂μ, |U ω * W ω| ≤ M * (2 * M) := by
    filter_upwards [ht₁_bd, hW_bd] with ω h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hM_nn
  have hUW_int := integrable_mul_of_ae_bound hU_meas hW_meas hM_nn ht₁_bd hW_bd
  have hZ2_int := integrable_pow_of_ae_bound hZ_meas hZ_bd 2
  have hUWZ2_int := integrable_mul_of_ae_bound (hU_meas.mul hW_meas) (hZ_meas.pow_const 2)
    (by positivity) hUW_bd hZ2_bd
  have hlin := qBrownian_condExp_linear hq1 hq2 hcov hcv ts hts_mono hts hst
  have hvar := qBrownian_condVar hq1 hq2 hcov hcv ts hts_mono hts hst
  let c₁ : ℝ := ((t : ℝ) - (s : ℝ)) * ((s : ℝ) - (t₁ : ℝ)) / ((t : ℝ) - q * (t₁ : ℝ))
  let c₂ : ℝ := c₁ * (1 - q) / ((t : ℝ) - (t₁ : ℝ))
  let c₃ : ℝ := c₁ * (t₁ : ℝ) * (1 - q) / ((t : ℝ) - (t₁ : ℝ)) ^ 2
  have hcond_Z2 : μ[fun ω ↦ Z ω ^ 2 | MeasurableSpace.comap
        (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance] =ᵐ[μ] fun ω ↦
      c₁ * (1 + W ω * ((t₁ : ℝ) * W ω - ((t : ℝ) - (t₁ : ℝ)) * U ω) * (1 - q) /
        ((t : ℝ) - (t₁ : ℝ)) ^ 2) := by
    have hcongr : μ[fun ω ↦ Z ω ^ 2 | MeasurableSpace.comap
          (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance] =ᵐ[μ]
        μ[fun ω ↦ (X s ω - μ[X s | MeasurableSpace.comap
          (fun ω' (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω') inferInstance] ω) ^ 2 |
          MeasurableSpace.comap
            (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance] :=
      condExp_congr_ae (by
        filter_upwards [hlin] with ω hω
        dsimp only [Z, L, a', b']; simp only [ts, Fin.last_zero, Matrix.cons_val_zero] at hω
        rw [hω])
    refine hcongr.trans ?_
    filter_upwards [hvar] with ω hω
    simp only [ts, Fin.last_zero, Matrix.cons_val_zero] at hω; rw [hω]; dsimp only [c₁, U, W]; ring
  have hpull := condExp_mul_of_stronglyMeasurable_left hUW_sm hUWZ2_int hZ2_int
  have hcond_prod : μ[fun ω ↦ (U ω * W ω) * Z ω ^ 2 | MeasurableSpace.comap
        (fun ω (i : Fin 2) ↦ X ((Fin.snoc ts t : Fin 2 → T) i) ω) inferInstance] =ᵐ[μ] fun ω ↦
      c₁ * (U ω * W ω) + c₃ * (U ω * W ω ^ 3) - c₂ * (U ω ^ 2 * W ω ^ 2) := by
    filter_upwards [hpull, hcond_Z2] with ω h1 h2
    change μ[(fun ω' ↦ U ω' * W ω') * fun ω' ↦ Z ω' ^ 2 | _] ω = _
    rw [h1, Pi.mul_apply, h2]; dsimp only [c₂, c₃]; field_simp [hden]; ring
  have hUW3_int := integrable_mul_of_ae_bound hU_meas (hW_meas.pow_const 3) hM_nn ht₁_bd hW3_bd
  have hU2W2_int := integrable_mul_of_ae_bound (hU_meas.pow_const 2) (hW_meas.pow_const 2)
    (sq_nonneg M) (by filter_upwards [ht₁_bd] with ω h; simpa [abs_pow] using
      pow_le_pow_left₀ (abs_nonneg _) h 2)
    (by filter_upwards [hW_bd] with ω h; simpa [abs_pow] using
      pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hind_W : IndepFun U W μ := by
    have hW_eq : W = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        fun ω ↦ (X s ω - X t₁ ω, X t ω - X s ω) := by ext ω; dsimp [W]; ring
    rw [hW_eq]; exact hind.comp measurable_id (measurable_fst.add measurable_snd)
  have hind_W3 : IndepFun U (fun ω ↦ W ω ^ 3) μ := by
    have hW3_eq : (fun ω ↦ W ω ^ 3) = (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 3) ∘
        fun ω ↦ (X s ω - X t₁ ω, X t ω - X s ω) := by ext ω; dsimp [W]; ring
    rw [hW3_eq]; exact hind.comp measurable_id ((measurable_fst.add measurable_snd).pow_const 3)
  have hind_U2W2 : IndepFun (fun ω ↦ U ω ^ 2) (fun ω ↦ W ω ^ 2) μ := by
    have hU2_eq : (fun ω ↦ U ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ U := rfl
    have hW2_eq : (fun ω ↦ W ω ^ 2) = (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) ∘
        fun ω ↦ (X s ω - X t₁ ω, X t ω - X s ω) := by ext ω; dsimp [W]; ring
    rw [hU2_eq, hW2_eq]
    exact hind.comp (measurable_id.pow_const 2) ((measurable_fst.add measurable_snd).pow_const 2)
  have hEUW0 : ∫ ω, U ω * W ω ∂μ = 0 := by
    rw [hind_W.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
      hW_meas.aestronglyMeasurable, hEU0, zero_mul]
  have hEUW30 : ∫ ω, U ω * W ω ^ 3 ∂μ = 0 := by
    rw [hind_W3.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
      (hW_meas.pow_const 3).aestronglyMeasurable, hEU0, zero_mul]
  have hI_neg : ∫ ω, U ω * W ω * Z ω ^ 2 ∂μ = -c₂ * ∫ ω, U ω ^ 2 * W ω ^ 2 ∂μ := by
    have hint1 := integral_sub ((hUW_int.const_mul c₁).add (hUW3_int.const_mul c₃))
      (hU2W2_int.const_mul c₂)
    have hint2 := integral_add (hUW_int.const_mul c₁) (hUW3_int.const_mul c₃)
    simp only [Pi.add_apply, integral_const_mul, hEUW0, hEUW30] at hint1 hint2
    rw [← integral_condExp hm_le, integral_congr_ae hcond_prod, hint1, hint2]
    ring
  -- Step 3: `c₂ > 0` and `E[U^2 * W^2] = t₁ * (t - t₁) > 0`, contradiction.
  have hc₂_pos : 0 < c₂ := by
    have hts_pos : 0 < (s : ℝ) - (t₁ : ℝ) := sub_pos.mpr ht₁s
    have hst_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
    have htt1_pos : 0 < (t : ℝ) - (t₁ : ℝ) := sub_pos.mpr (ht₁s.trans hst)
    have hq_pos : 0 < 1 - q := sub_pos.mpr hq2
    have hdenom_pos : 0 < (t : ℝ) - q * (t₁ : ℝ) := by nlinarith
    exact div_pos (mul_pos (div_pos (mul_pos hst_pos hts_pos) hdenom_pos) hq_pos) htt1_pos
  have hEU2W2_pos : 0 < ∫ ω, U ω ^ 2 * W ω ^ 2 ∂μ := by
    rw [hind_U2W2.integral_fun_mul_eq_mul_integral (hU_meas.pow_const 2).aestronglyMeasurable
      (hW_meas.pow_const 2).aestronglyMeasurable,
      qBrownian_expect_sq_eq hq1 hq2 hcov hcv t₁,
      qBrownian_expect_sub_sq_eq hq1 hq2 hcov hcv (ht₁s.trans hst)]
    exact mul_pos ht₁_pos (sub_pos.mpr (ht₁s.trans hst))
  linarith [mul_pos hc₂_pos hEU2W2_pos]

end QBrownianMotion

end Papers.arxiv_math_0009023
