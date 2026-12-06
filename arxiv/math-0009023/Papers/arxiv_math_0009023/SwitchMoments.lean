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

public import PaperLib.Probability.FreeProbability.QGaussian.FockSpace
public import PaperLib.Probability.FreeProbability.QGaussian.Operators
public import PaperLib.Probability.FreeProbability.QGaussian.QHermite
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import PaperLib.Probability.FreeProbability.QGaussian.ConditionalExpectation
import PaperLib.Probability.FreeProbability.QGaussian.Wick

/-!
# Mixed $q$-Hermite Moments for Pairs of $q$-Gaussian Variables

This module formalizes Lemma `\lbl{switch}` of Włodzimierz Bryc, *Classical Versions of
$q$-Gaussian Processes: Conditional Moments and Bell's Inequality*, Comm. Math. Phys. 219 (2001),
pp. 259–270 (`arXiv:math/0009023`), under standard Lean axioms.

For $-1 \le q < 1$, unit vectors $f, h \in \mathcal{H}$ ($\|f\| = \|h\| = 1$),
$X = X_f$, $Z = X_h$, and the rescaled $q$-Hermite polynomials $H_n(X \mid q)$, $H_m(Z \mid q)$,
we establish all four mixed vacuum expectation formulas:

## Main declarations

* `Papers.arxiv_math_0009023.qVacuumExpectation_qHermite_mul_qHermite`:
  orthogonality / inner-product moment
  $\mathbb{E}(H_n(X) H_m(Z)) = \delta_{m,n} \langle f, h\rangle^n [n]_q!$.
* `Papers.arxiv_math_0009023.qVacuumExpectation_qHermite_mul_X_sq_mul_qHermite`:
  formula for $\mathbb{E}(H_n(X) X^2 H_m(Z))$.
* `Papers.arxiv_math_0009023.qVacuumExpectation_qHermite_mul_Z_sq_mul_qHermite`:
  formula for $\mathbb{E}(H_m(X) Z^2 H_n(Z))$.
* `Papers.arxiv_math_0009023.qVacuumExpectation_qHermite_mul_X_mul_Z_mul_qHermite`:
  formula for $\mathbb{E}(H_n(X) X Z H_m(Z))$.
* `Papers.arxiv_math_0009023.qVacuumExpectation_qHermite_mul_Z_mul_X_mul_qHermite`:
  formula for $\mathbb{E}(H_n(X) Z X H_m(Z))$.

## Source correspondence

* `main.tex` (Lemma `\lbl{switch}`, lines 514–554; proof,
  lines 658–753):
  * `\lbl{L2}`: `qVacuumExpectation_qHermite_mul_qHermite`
  * `\lbl{H(X)X2H(Z)}`: `qVacuumExpectation_qHermite_mul_X_sq_mul_qHermite`
  * `\lbl{H(X)Z2H(Z)}`: `qVacuumExpectation_qHermite_mul_Z_sq_mul_qHermite`
  * `\lbl{H(X)XZH(Z)}`: `qVacuumExpectation_qHermite_mul_X_mul_Z_mul_qHermite`
  * `\lbl{H(X)ZXH(Z)}`: `qVacuumExpectation_qHermite_mul_Z_mul_X_mul_qHermite`
-/

public section
noncomputable section

namespace Papers.arxiv_math_0009023

open PaperLib.ProbabilityTheory ProbabilityTheory
open PaperLib.Equiv.Perm (invCount sum_pow_invCount_eq_qFactorial)
open scoped InnerProductSpace

section Helpers
universe u

private lemma qField_mul_aeval_qHermite (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (n : ℕ) :
    qField q f * Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) =
      Polynomial.aeval (qField q f) ((qHermite q (n + 1)).map (algebraMap ℝ ℂ)) +
        ((QAnalogue.qInt q n : ℝ) : ℂ) •
          Polynomial.aeval (qField q f) ((qHermite q (n - 1)).map (algebraMap ℝ ℂ)) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [map_qHermite (algebraMap ℝ ℂ) q (k + 2), map_qHermite (algebraMap ℝ ℂ) q (k + 1),
      map_qHermite (algebraMap ℝ ℂ) q k]
    have hrec := aeval_ring_qHermite_add_two (algebraMap ℝ ℂ q) (qField q f) k
    have hqint : algebraMap ℂ (QFockSpace q H →L[ℂ] QFockSpace q H)
          (QAnalogue.qInt (algebraMap ℝ ℂ q) (k + 1)) *
        Polynomial.aeval (qField q f) (qHermite (algebraMap ℝ ℂ q) k) =
      ((QAnalogue.qInt q (k + 1) : ℝ) : ℂ) •
        Polynomial.aeval (qField q f) (qHermite (algebraMap ℝ ℂ q) k) := by
      rw [← QAnalogue.map_qInt (algebraMap ℝ ℂ) q (k + 1),
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl
    rw [hqint] at hrec
    rw [hrec, sub_add_cancel]

private lemma aeval_qHermite_mul_qField (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (n : ℕ) :
    Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q f =
      Polynomial.aeval (qField q f) ((qHermite q (n + 1)).map (algebraMap ℝ ℂ)) +
        ((QAnalogue.qInt q n : ℝ) : ℂ) •
          Polynomial.aeval (qField q f) ((qHermite q (n - 1)).map (algebraMap ℝ ℂ)) := by
  have hcomm : Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q f =
      qField q f * Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) := by
    calc
      Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q f
        = Polynomial.aeval (qField q f)
            (((qHermite q n).map (algebraMap ℝ ℂ)) * Polynomial.X) := by
          rw [map_mul, Polynomial.aeval_X]
      _ = Polynomial.aeval (qField q f)
            (Polynomial.X * ((qHermite q n).map (algebraMap ℝ ℂ))) := by
          rw [mul_comm]
      _ = qField q f * Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) := by
          rw [map_mul, Polynomial.aeval_X]
  rw [hcomm, qField_mul_aeval_qHermite]

private lemma aeval_qHermite_mul_qField_sq (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (n : ℕ) :
    Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q f ^ 2 =
      Polynomial.aeval (qField q f) ((qHermite q (n + 2)).map (algebraMap ℝ ℂ)) +
        ((QAnalogue.qInt q (n + 1) + QAnalogue.qInt q n : ℝ) : ℂ) •
          Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) +
        ((QAnalogue.qInt q n * QAnalogue.qInt q (n - 1) : ℝ) : ℂ) •
          Polynomial.aeval (qField q f) ((qHermite q (n - 2)).map (algebraMap ℝ ℂ)) := by
  rw [sq, ← mul_assoc, aeval_qHermite_mul_qField, add_mul, smul_mul_assoc,
    aeval_qHermite_mul_qField, aeval_qHermite_mul_qField]
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      simp only [zero_add, Nat.add_sub_cancel, Nat.sub_self, QAnalogue.qInt_zero,
        Complex.ofReal_zero, zero_smul, add_zero, mul_zero, Complex.ofReal_add]
      rw [add_smul]; abel
    | succ m =>
      have hsub : m + 1 + 1 - 2 = m := by omega
      simp only [Nat.add_sub_cancel, hsub, Complex.ofReal_add, Complex.ofReal_mul]
      rw [smul_add, smul_smul, add_smul]; abel

private lemma eraseIdx_replicate_eq {α : Type*} (n : ℕ) (a : α)
    (j : Fin (List.replicate n a).length) :
    (List.replicate n a).eraseIdx j = List.replicate (n - 1) a := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx_of_lt j.2]
  · intro i hi₁ hi₂
    rw [List.getElem_replicate]
    by_cases hlt : i < j
    · rw [List.getElem_eraseIdx_of_lt hi₁ hlt, List.getElem_replicate]
    · rw [List.getElem_eraseIdx_of_ge hi₁ (not_lt.mp hlt), List.getElem_replicate]

private lemma qField_qPureTensor_replicate {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g f : H) (n : ℕ) :
    qField q g (qPureTensor q (List.replicate n f)) =
      ((QAnalogue.qInt q n * ⟪f, g⟫_ℝ : ℝ) : ℂ) •
          qPureTensor q (List.replicate (n - 1) f) +
        qPureTensor q (g :: List.replicate n f) := by
  rw [qField_def, add_apply, qAnnih_qPureTensor hq1 hq2, qCreate_qPureTensor hq1 hq2]
  congr 1
  have hterm : ∀ j : Fin (List.replicate n f).length,
      ((q : ℂ) ^ (j : ℕ) * (⟪g, (List.replicate n f)[j]⟫_ℝ : ℂ)) •
        qPureTensor q ((List.replicate n f).eraseIdx j) =
      ((q : ℂ) ^ (j : ℕ) * (⟪f, g⟫_ℝ : ℂ)) •
        qPureTensor q (List.replicate (n - 1) f) := fun j ↦ by
    have hget : (List.replicate n f)[j] = f := by simp
    rw [hget, real_inner_comm g f, eraseIdx_replicate_eq]
  simp_rw [hterm, ← Finset.sum_smul, ← Finset.sum_mul]
  have hlen : (List.replicate n f).length = n := List.length_replicate
  have hqint : (∑ j : Fin (List.replicate n f).length, (q : ℂ) ^ (j : ℕ)) =
      ((QAnalogue.qInt q n : ℝ) : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range, hlen, ← QAnalogue.qInt_def]
    exact (QAnalogue.map_qInt (algebraMap ℝ ℂ) q n).symm
  rw [hqint, Complex.ofReal_mul]

private lemma inner_qPureTensor_replicate_self {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f h : H) (n m : ℕ) :
    ⟪qPureTensor q (List.replicate n f), qPureTensor q (List.replicate m h)⟫_ℂ =
      if m = n then ((⟪f, h⟫_ℝ ^ n * QAnalogue.qFactorial q n : ℝ) : ℂ) else 0 := by
  rw [inner_qPureTensor hq1 hq2.le]
  split_ifs with hlen hmn hmn
  · subst hmn
    have hsum :
        (∑ σ : Equiv.Perm (Fin (List.replicate m f).length), (q : ℂ) ^ invCount σ *
          ∏ j : Fin (List.replicate m f).length,
            (⟪(List.replicate m f)[j], (List.replicate m h)[(σ j : ℕ)]'(hlen ▸ (σ j).2)⟫_ℝ : ℂ)) =
        (∑ σ : Equiv.Perm (Fin (List.replicate m f).length), (q : ℂ) ^ invCount σ) *
          (⟪f, h⟫_ℝ : ℂ) ^ (List.replicate m f).length := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have hfac : ∀ j : Fin (List.replicate m f).length,
          (⟪(List.replicate m f)[j],
            (List.replicate m h)[(σ j : ℕ)]'(hlen ▸ (σ j).2)⟫_ℝ : ℂ) = (⟪f, h⟫_ℝ : ℂ) := fun j ↦ by
        simp [Fin.getElem_fin]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hqf : QAnalogue.qFactorial (q : ℂ) m = ((QAnalogue.qFactorial q m : ℝ) : ℂ) :=
      (QAnalogue.map_qFactorial (algebraMap ℝ ℂ) q m).symm
    rw [hsum, sum_pow_invCount_eq_qFactorial (q : ℂ) (List.replicate m f).length,
      List.length_replicate, hqf, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  · exfalso; exact hmn (by simpa [List.length_replicate] using hlen.symm)
  · exfalso; exact hlen (by subst hmn; simp)
  · rfl

private lemma inner_qPureTensor_cons_replicate_right {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f h : H} (hf : ‖f‖ = 1) (n m : ℕ) :
    ⟪qPureTensor q (List.replicate n f), qPureTensor q (f :: List.replicate m h)⟫_ℂ =
      if n = m + 1 then ((⟪f, h⟫_ℝ ^ m * QAnalogue.qFactorial q (m + 1) : ℝ) : ℂ) else 0 := by
  rw [inner_qPureTensor hq1 hq2.le]
  split_ifs with hlen hnm hnm
  · subst hnm
    have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
    have hsum :
        (∑ σ : Equiv.Perm (Fin (List.replicate (m + 1) f).length), (q : ℂ) ^ invCount σ *
          ∏ j : Fin (List.replicate (m + 1) f).length,
            (⟪(List.replicate (m + 1) f)[j],
              (f :: List.replicate m h)[(σ j : ℕ)]'(hlen ▸ (σ j).2)⟫_ℝ : ℂ)) =
        (∑ σ : Equiv.Perm (Fin (List.replicate (m + 1) f).length), (q : ℂ) ^ invCount σ) *
          (⟪f, h⟫_ℝ : ℂ) ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      let z₀ : Fin (List.replicate (m + 1) f).length := ⟨0, by simp⟩
      let j₀ : Fin (List.replicate (m + 1) f).length := σ⁻¹ z₀
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have h0 : (⟪(List.replicate (m + 1) f)[j₀],
          (f :: List.replicate m h)[(σ j₀ : ℕ)]'(hlen ▸ (σ j₀).2)⟫_ℝ : ℂ) = 1 := by
        have hidx : (σ j₀ : ℕ) = 0 := by
          have hs : σ j₀ = z₀ := σ.apply_symm_apply z₀
          rw [hs]
        simp only [Fin.getElem_fin, List.getElem_replicate, hidx, List.getElem_cons_zero, hff,
          Complex.ofReal_one]
      have hrest : ∀ j ∈ Finset.univ.erase j₀,
          (⟪(List.replicate (m + 1) f)[j],
            (f :: List.replicate m h)[(σ j : ℕ)]'(hlen ▸ (σ j).2)⟫_ℝ : ℂ) = (⟪f, h⟫_ℝ : ℂ) := by
        intro j hj
        have hjne : σ j ≠ z₀ := fun h0' ↦
          (Finset.mem_erase.mp hj).1 (σ.injective (h0'.trans (σ.apply_symm_apply z₀).symm))
        have hpos : 0 < (σ j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hjne)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [Fin.getElem_fin, List.getElem_replicate, hk, List.getElem_cons_succ]
      rw [h0, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        List.length_replicate, Nat.add_sub_cancel]
    have hqf : QAnalogue.qFactorial (q : ℂ) (m + 1) =
        ((QAnalogue.qFactorial q (m + 1) : ℝ) : ℂ) :=
      (QAnalogue.map_qFactorial (algebraMap ℝ ℂ) q (m + 1)).symm
    rw [hsum, sum_pow_invCount_eq_qFactorial (q : ℂ) (List.replicate (m + 1) f).length,
      List.length_replicate, hqf, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  · exfalso; exact hnm (by simpa [List.length_replicate] using hlen)
  · exfalso; exact hlen (by subst hnm; simp)
  · rfl

private lemma inner_qPureTensor_cons_replicate_left {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f h : H} (hh : ‖h‖ = 1) (n m : ℕ) :
    ⟪qPureTensor q (h :: List.replicate n f), qPureTensor q (List.replicate m h)⟫_ℂ =
      if m = n + 1 then ((⟪f, h⟫_ℝ ^ n * QAnalogue.qFactorial q (n + 1) : ℝ) : ℂ) else 0 := by
  rw [← inner_conj_symm, inner_qPureTensor_cons_replicate_right hq1 hq2 hh m n, real_inner_comm h f]
  split_ifs <;> simp

private lemma invCount_finCongr {m k : ℕ} (h : m = k) (σ : Equiv.Perm (Fin m)) :
    invCount (Equiv.permCongr (finCongr h) σ) = invCount σ := by
  subst h; rfl

private lemma inner_qPureTensor_cons_replicate_both {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (n m : ℕ) :
    ⟪qPureTensor q (h :: List.replicate n f), qPureTensor q (f :: List.replicate m h)⟫_ℂ =
      if m = n then
        ((⟪f, h⟫_ℝ ^ (n + 1) * QAnalogue.qFactorial q n +
          q * QAnalogue.qInt q n * ⟪f, h⟫_ℝ ^ (n - 1) * QAnalogue.qFactorial q n : ℝ) : ℂ)
      else 0 := by
  rw [inner_qPureTensor hq1 hq2.le]
  split_ifs with hlen hmn hmn
  · subst hmn
    have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
    have hhh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hh, one_pow]
    have hlen_eq : m + 1 = (h :: List.replicate m f).length := by simp
    let e : Fin (m + 1) ≃ Fin (h :: List.replicate m f).length := finCongr hlen_eq
    let φ : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (h :: List.replicate m f).length) :=
      Equiv.permCongr e
    rw [← Equiv.sum_comp φ, ← Equiv.sum_comp (finInsertPermEquiv m), Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    have h0_term :
        (∑ τ : Equiv.Perm (Fin m),
          (q : ℂ) ^ invCount (φ (finInsertPermEquiv m (0, τ))) *
            ∏ j : Fin (h :: List.replicate m f).length,
              (⟪(h :: List.replicate m f)[j],
                (f :: List.replicate m h)[(φ (finInsertPermEquiv m (0, τ)) j : ℕ)]'(
                  hlen ▸ (φ (finInsertPermEquiv m (0, τ)) j).2)⟫_ℝ : ℂ)) =
        ((⟪f, h⟫_ℝ ^ (m + 1) * QAnalogue.qFactorial q m : ℝ) : ℂ) := by
      have hterm : ∀ τ : Equiv.Perm (Fin m),
          (q : ℂ) ^ invCount (φ (finInsertPermEquiv m (0, τ))) *
            ∏ j : Fin (h :: List.replicate m f).length,
              (⟪(h :: List.replicate m f)[j],
                (f :: List.replicate m h)[(φ (finInsertPermEquiv m (0, τ)) j : ℕ)]'(
                  hlen ▸ (φ (finInsertPermEquiv m (0, τ)) j).2)⟫_ℝ : ℂ) =
          (q : ℂ) ^ invCount τ * (⟪f, h⟫_ℝ : ℂ) ^ (m + 1) := fun τ ↦ by
        have hinv : invCount (φ (finInsertPermEquiv m (0, τ))) = invCount τ := by
          simp only [φ, finInsertPermEquiv_apply]
          rw [invCount_finCongr, invCount_finInsertPerm, Fin.val_zero, zero_add]
        rw [hinv]; congr 1
        rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
        have hf0 : (⟪(h :: List.replicate m f)[e 0],
            (f :: List.replicate m h)[(φ (finInsertPermEquiv m (0, τ)) (e 0) : ℕ)]'(
              hlen ▸ (φ (finInsertPermEquiv m (0, τ)) (e 0)).2)⟫_ℝ : ℂ) =
            (⟪f, h⟫_ℝ : ℂ) := by
          have hi0 : (e 0 : ℕ) = 0 := rfl
          have hs0 : (φ (finInsertPermEquiv m (0, τ)) (e 0) : ℕ) = 0 := by
            simp [φ, e]
          simp only [Fin.getElem_fin, hi0, hs0, List.getElem_cons_zero, real_inner_comm h f]
        have hfs : ∀ i : Fin m,
            (⟪(h :: List.replicate m f)[e i.succ],
              (f :: List.replicate m h)[(φ (finInsertPermEquiv m (0, τ)) (e i.succ) : ℕ)]'(
                hlen ▸ (φ (finInsertPermEquiv m (0, τ)) (e i.succ)).2)⟫_ℝ : ℂ) =
              (⟪f, h⟫_ℝ : ℂ) := fun i ↦ by
          have hi : (e i.succ : ℕ) = (i : ℕ) + 1 := rfl
          have hs : (φ (finInsertPermEquiv m (0, τ)) (e i.succ) : ℕ) = (τ i : ℕ) + 1 := by
            simp [φ, e]
          simp only [Fin.getElem_fin, hi, hs, List.getElem_cons_succ, List.getElem_replicate]
        rw [hf0]
        simp_rw [hfs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
      simp_rw [hterm, ← Finset.sum_mul, sum_pow_invCount_eq_qFactorial (q : ℂ) m]
      have hqf : QAnalogue.qFactorial (q : ℂ) m = ((QAnalogue.qFactorial q m : ℝ) : ℂ) :=
        (QAnalogue.map_qFactorial (algebraMap ℝ ℂ) q m).symm
      rw [hqf, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
    have hk_term : ∀ k : Fin m,
        (∑ τ : Equiv.Perm (Fin m),
          (q : ℂ) ^ invCount (φ (finInsertPermEquiv m (k.succ, τ))) *
            ∏ j : Fin (h :: List.replicate m f).length,
              (⟪(h :: List.replicate m f)[j],
                (f :: List.replicate m h)[(φ (finInsertPermEquiv m (k.succ, τ)) j : ℕ)]'(
                  hlen ▸ (φ (finInsertPermEquiv m (k.succ, τ)) j).2)⟫_ℝ : ℂ)) =
        (q : ℂ) ^ ((k : ℕ) + 1) *
          ((⟪f, h⟫_ℝ ^ (m - 1) * QAnalogue.qFactorial q m : ℝ) : ℂ) := fun k ↦ by
      let z₀ : Fin m := ⟨0, k.pos⟩
      have hterm : ∀ τ : Equiv.Perm (Fin m),
          (q : ℂ) ^ invCount (φ (finInsertPermEquiv m (k.succ, τ))) *
            ∏ j : Fin (h :: List.replicate m f).length,
              (⟪(h :: List.replicate m f)[j],
                (f :: List.replicate m h)[(φ (finInsertPermEquiv m (k.succ, τ)) j : ℕ)]'(
                  hlen ▸ (φ (finInsertPermEquiv m (k.succ, τ)) j).2)⟫_ℝ : ℂ) =
          (q : ℂ) ^ ((k : ℕ) + 1) *
            ((q : ℂ) ^ invCount τ * (⟪f, h⟫_ℝ : ℂ) ^ (m - 1)) := fun τ ↦ by
        have hinv : invCount (φ (finInsertPermEquiv m (k.succ, τ))) =
            (k : ℕ) + 1 + invCount τ := by
          simp only [φ, finInsertPermEquiv_apply]
          rw [invCount_finCongr, invCount_finInsertPerm, Fin.val_succ]
        rw [hinv, pow_add, mul_assoc]; congr 1; congr 1
        rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
        have hf0 : (⟪(h :: List.replicate m f)[e 0],
            (f :: List.replicate m h)[(φ (finInsertPermEquiv m (k.succ, τ)) (e 0) : ℕ)]'(
              hlen ▸ (φ (finInsertPermEquiv m (k.succ, τ)) (e 0)).2)⟫_ℝ : ℂ) = 1 := by
          have hi0 : (e 0 : ℕ) = 0 := rfl
          have hs0 : (φ (finInsertPermEquiv m (k.succ, τ)) (e 0) : ℕ) = (k : ℕ) + 1 := by
            simp [φ, e]
          simp only [Fin.getElem_fin, hi0, hs0, List.getElem_cons_zero, List.getElem_cons_succ,
            List.getElem_replicate, hhh, Complex.ofReal_one]
        rw [hf0, one_mul]
        let i₀ : Fin m := τ⁻¹ z₀
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_val :
            (⟪(h :: List.replicate m f)[e i₀.succ],
              (f :: List.replicate m h)[(φ (finInsertPermEquiv m (k.succ, τ))
                (e i₀.succ) : ℕ)]'(
                  hlen ▸ (φ (finInsertPermEquiv m (k.succ, τ)) (e i₀.succ)).2)⟫_ℝ : ℂ) = 1 := by
          have hi : (e i₀.succ : ℕ) = (i₀ : ℕ) + 1 := rfl
          have hs : (φ (finInsertPermEquiv m (k.succ, τ)) (e i₀.succ) : ℕ) = 0 := by
            have hτ : τ i₀ = z₀ := τ.apply_symm_apply z₀
            have h0_eq : k.succ.succAbove z₀ = 0 := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]
              exact Fin.ext rfl
            simp [φ, e, hτ, h0_eq]
          simp only [Fin.getElem_fin, hi, hs, List.getElem_cons_succ, List.getElem_cons_zero,
            List.getElem_replicate, hff, Complex.ofReal_one]
        have hirest : ∀ i ∈ Finset.univ.erase i₀,
            (⟪(h :: List.replicate m f)[e i.succ],
              (f :: List.replicate m h)[(φ (finInsertPermEquiv m (k.succ, τ))
                (e i.succ) : ℕ)]'(
                  hlen ▸ (φ (finInsertPermEquiv m (k.succ, τ)) (e i.succ)).2)⟫_ℝ : ℂ) =
              (⟪f, h⟫_ℝ : ℂ) := by
          intro i hi
          have hine : τ i ≠ z₀ := fun htk ↦
            (Finset.mem_erase.mp hi).1 (τ.injective (htk.trans (τ.apply_symm_apply z₀).symm))
          have h0_eq : k.succ.succAbove z₀ = 0 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]
            exact Fin.ext rfl
          have hsne : k.succ.succAbove (τ i) ≠ 0 := fun h0 ↦
            hine (Fin.succAbove_right_injective (h0.trans h0_eq.symm))
          have hspos : 0 < (k.succ.succAbove (τ i) : ℕ) :=
            Nat.pos_of_ne_zero (Fin.val_ne_of_ne hsne)
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hspos.ne'
          have hi' : (e i.succ : ℕ) = (i : ℕ) + 1 := rfl
          have hs' : (φ (finInsertPermEquiv m (k.succ, τ)) (e i.succ) : ℕ) = r + 1 := by
            simp [φ, e, hr]
          simp only [Fin.getElem_fin, hi', hs', List.getElem_cons_succ, List.getElem_replicate]
        rw [hi₀_val, one_mul, Finset.prod_congr rfl hirest, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_pow_invCount_eq_qFactorial (q : ℂ) m]
      have hqf : QAnalogue.qFactorial (q : ℂ) m = ((QAnalogue.qFactorial q m : ℝ) : ℂ) :=
        (QAnalogue.map_qFactorial (algebraMap ℝ ℂ) q m).symm
      rw [hqf, Complex.ofReal_mul, Complex.ofReal_pow,
        mul_comm ((QAnalogue.qFactorial q m : ℝ) : ℂ)]
    rw [h0_term]
    simp_rw [hk_term, ← Finset.sum_mul, pow_succ', ← Finset.mul_sum]
    have hqint : (∑ k : Fin m, (q : ℂ) ^ (k : ℕ)) = ((QAnalogue.qInt q m : ℝ) : ℂ) := by
      rw [Fin.sum_univ_eq_sum_range, ← QAnalogue.qInt_def]
      exact (QAnalogue.map_qInt (algebraMap ℝ ℂ) q m).symm
    rw [hqint]
    push_cast
    ring
  · exfalso; exact hmn (by simpa using hlen.symm)
  · exfalso; exact hlen (by subst hmn; simp)
  · rfl

end Helpers

section MainTheorems
universe u

/-- **Equation `\lbl{L2}` of Lemma `\lbl{switch}`**:
$\mathbb{E}(H_n(X_f \mid q)\, H_m(X_h \mid q)) = \delta_{m, n} \langle f, h\rangle^n [n]_q!$. -/
theorem qVacuumExpectation_qHermite_mul_qHermite {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (n m : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) =
      if m = n then ((⟪f, h⟫_ℝ ^ n * QAnalogue.qFactorial q n : ℝ) : ℂ) else 0 := by
  rw [qVacuumExpectation_aeval_qHermite_mul hq1 hq2 hf hh n m]
  simp [eq_comm]

/-- **Equation `\lbl{H(X)X2H(Z)}` of Lemma `\lbl{switch}`**:
mixed vacuum moment $\mathbb{E}(H_n(X_f \mid q)\, X_f^2\, H_m(X_h \mid q))$. -/
theorem qVacuumExpectation_qHermite_mul_X_sq_mul_qHermite {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (n m : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
          qField q f ^ 2 *
          Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) =
      if m = n + 2 then ((⟪f, h⟫_ℝ ^ (n + 2) * QAnalogue.qFactorial q (n + 2) : ℝ) : ℂ)
      else if n = m + 2 then ((⟪f, h⟫_ℝ ^ (n - 2) * QAnalogue.qFactorial q n : ℝ) : ℂ)
      else if m = n then
        ((⟪f, h⟫_ℝ ^ n * (QAnalogue.qInt q (n + 1) + QAnalogue.qInt q n) *
          QAnalogue.qFactorial q n : ℝ) : ℂ)
      else 0 := by
  rw [aeval_qHermite_mul_qField_sq, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    map_add, map_add, map_smul, map_smul,
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh (n + 2) m,
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh n m,
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh (n - 2) m]
  by_cases h1 : m = n + 2
  · subst h1
    split_ifs <;> first | omega | simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n = m + 2
    · subst h2
      have hsub : m + 2 - 2 = m := by omega
      rw [hsub]
      split_ifs <;> try omega
      rw [QAnalogue.qFactorial_succ q (m + 1), QAnalogue.qFactorial_succ q m]
      simp only [smul_eq_mul, zero_add]
      push_cast
      ring
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m = n
      · subst h3
        simp only [↓reduceIte, smul_eq_mul, zero_add]
        split_ifs with h4
        · have hm0 : m = 0 := by omega
          subst hm0; simp
        · simp only [mul_zero, add_zero]
          push_cast
          ring
      · simp only [h3, ↓reduceIte]
        split_ifs with h4
        · have hn1 : n = 0 ∨ n = 1 := by omega
          rcases hn1 with rfl | rfl <;> simp
        · simp

/-- **Equation `\lbl{H(X)Z2H(Z)}` of Lemma `\lbl{switch}`**:
mixed vacuum moment $\mathbb{E}(H_m(X_f \mid q)\, X_h^2\, H_n(X_h \mid q))$. -/
theorem qVacuumExpectation_qHermite_mul_Z_sq_mul_qHermite {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (n m : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q m).map (algebraMap ℝ ℂ)) *
          qField q h ^ 2 *
          Polynomial.aeval (qField q h) ((qHermite q n).map (algebraMap ℝ ℂ))) =
      if m = n + 2 then ((⟪f, h⟫_ℝ ^ (n + 2) * QAnalogue.qFactorial q (n + 2) : ℝ) : ℂ)
      else if n = m + 2 then ((⟪f, h⟫_ℝ ^ (n - 2) * QAnalogue.qFactorial q n : ℝ) : ℂ)
      else if m = n then
        ((⟪f, h⟫_ℝ ^ n * (QAnalogue.qInt q (n + 1) + QAnalogue.qInt q n) *
          QAnalogue.qFactorial q n : ℝ) : ℂ)
      else 0 := by
  have hmem1 : Polynomial.aeval (qField q f) ((qHermite q m).map (algebraMap ℝ ℂ)) ∈
      qGaussianCStarAlg q H :=
    aeval_map_ofReal_mem_starSubalgebra (qGaussianCStarAlg q H)
      (qField_mem_qGaussianCStarAlg q f) (qHermite q m)
  have hmem2 : qField q h ^ 2 *
      Polynomial.aeval (qField q h) ((qHermite q n).map (algebraMap ℝ ℂ)) ∈
      qGaussianCStarAlg q H :=
    mul_mem (pow_mem (qField_mem_qGaussianCStarAlg q h) 2)
      (aeval_map_ofReal_mem_starSubalgebra (qGaussianCStarAlg q H)
        (qField_mem_qGaussianCStarAlg q h) (qHermite q n))
  have hcomm : qField q h ^ 2 *
      Polynomial.aeval (qField q h) ((qHermite q n).map (algebraMap ℝ ℂ)) =
      Polynomial.aeval (qField q h) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q h ^ 2 := by
    calc
      qField q h ^ 2 * Polynomial.aeval (qField q h) ((qHermite q n).map (algebraMap ℝ ℂ))
        = Polynomial.aeval (qField q h)
            (Polynomial.X ^ 2 * ((qHermite q n).map (algebraMap ℝ ℂ))) := by
          rw [map_mul, map_pow, Polynomial.aeval_X]
      _ = Polynomial.aeval (qField q h)
            (((qHermite q n).map (algebraMap ℝ ℂ)) * Polynomial.X ^ 2) := by
          rw [mul_comm]
      _ = Polynomial.aeval (qField q h) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q h ^ 2 := by
          rw [map_mul, map_pow, Polynomial.aeval_X]
  rw [mul_assoc, qVacuumExpectation_comm hq1 hq2 hmem1 hmem2, hcomm,
    qVacuumExpectation_qHermite_mul_X_sq_mul_qHermite hq1 hq2 hh hf n m, real_inner_comm h f]

/-- **Equation `\lbl{H(X)XZH(Z)}` of Lemma `\lbl{switch}`**:
mixed vacuum moment $\mathbb{E}(H_n(X_f \mid q)\, X_f X_h\, H_m(X_h \mid q))$. -/
theorem qVacuumExpectation_qHermite_mul_X_mul_Z_mul_qHermite {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (n m : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
          qField q f * qField q h *
          Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) =
      if m = n + 2 then ((⟪f, h⟫_ℝ ^ (n + 1) * QAnalogue.qFactorial q (n + 2) : ℝ) : ℂ)
      else if n = m + 2 then ((⟪f, h⟫_ℝ ^ (n - 1) * QAnalogue.qFactorial q n : ℝ) : ℂ)
      else if m = n then
        if n = 0 then ((⟪f, h⟫_ℝ : ℝ) : ℂ)
        else
          ((⟪f, h⟫_ℝ ^ (n - 1) * (QAnalogue.qInt q (n + 1) * ⟪f, h⟫_ℝ ^ 2 + QAnalogue.qInt q n) *
            QAnalogue.qFactorial q n : ℝ) : ℂ)
      else 0 := by
  have hassoc :
      Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
        qField q f * qField q h *
        Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ)) =
      (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) * qField q f) *
        (qField q h * Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) := by
    simp only [mul_assoc]
  rw [hassoc, aeval_qHermite_mul_qField, qField_mul_aeval_qHermite, add_mul, mul_add, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
    map_add, map_add, map_add, map_smul, map_smul, map_smul,
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh (n + 1) (m + 1),
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh (n + 1) (m - 1),
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh (n - 1) (m + 1),
    qVacuumExpectation_qHermite_mul_qHermite hq1 hq2 hf hh (n - 1) (m - 1)]
  by_cases h1 : m = n + 2
  · subst h1
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    split_ifs <;> try omega
    rw [QAnalogue.qFactorial_succ q (n + 1)]
    simp only [smul_eq_mul, mul_zero, zero_add]
    push_cast
    ring
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n = m + 2
    · subst h2
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      split_ifs <;> try omega
      rw [QAnalogue.qFactorial_succ q (m + 1)]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
      push_cast
      ring
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m = n
      · subst h3
        simp only [↓reduceIte]
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
          split_ifs <;> try omega
          rw [QAnalogue.qFactorial_succ q (k + 1), QAnalogue.qFactorial_succ q k]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
          push_cast
          ring
      · simp only [h3, ↓reduceIte]
        split_ifs with h4 h5 h6 h7 <;> try omega
        · have hzero : n = 0 ∨ m = 0 := by omega
          rcases hzero with rfl | rfl <;> simp
        · simp

/-- **Equation `\lbl{H(X)ZXH(Z)}` of Lemma `\lbl{switch}`**:
mixed vacuum moment $\mathbb{E}(H_n(X_f \mid q)\, X_h X_f\, H_m(X_h \mid q))$. -/
theorem qVacuumExpectation_qHermite_mul_Z_mul_X_mul_qHermite {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f h : H} (hf : ‖f‖ = 1) (hh : ‖h‖ = 1) (n m : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
          qField q h * qField q f *
          Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) =
      if m = n + 2 then ((⟪f, h⟫_ℝ ^ (n + 1) * QAnalogue.qFactorial q (n + 2) : ℝ) : ℂ)
      else if n = m + 2 then ((⟪f, h⟫_ℝ ^ (n - 1) * QAnalogue.qFactorial q n : ℝ) : ℂ)
      else if m = n then
        if n = 0 then ((⟪f, h⟫_ℝ : ℝ) : ℂ)
        else
          ((⟪f, h⟫_ℝ ^ (n - 1) *
            ((QAnalogue.qInt q n + 1) * ⟪f, h⟫_ℝ ^ 2 + q * QAnalogue.qInt q n) *
            QAnalogue.qFactorial q n : ℝ) : ℂ)
      else 0 := by
  have hinner :
      qVacuumExpectation q H
          (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
            qField q h * qField q f *
            Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) =
        ⟪qField q h (qPureTensor q (List.replicate n f)),
          qField q f (qPureTensor q (List.replicate m h))⟫_ℂ := by
    rw [qVacuumExpectation_apply]
    have hsa :
        IsSelfAdjoint (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ))) :=
      isSelfAdjoint_aeval_map_ofReal (isSelfAdjoint_qField f) (qHermite q n)
    have hsymm := hsa.isSymmetric (qVacuum q H)
      (qField q h (qField q f
        ((Polynomial.aeval (qField q h) ((qHermite q m).map (algebraMap ℝ ℂ))) (qVacuum q H))))
    refine hsymm.symm.trans ?_
    rw [← inner_qField_left h, ← qWick_replicate q hf n, ← qWick_replicate q hh m]
    simp [qWick_qVacuum hq1 hq2]
  rw [hinner, qField_qPureTensor_replicate hq1 hq2 h f n,
    qField_qPureTensor_replicate hq1 hq2 f h m, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_qPureTensor_replicate_self hq1 hq2 f h (n - 1) (m - 1),
    inner_qPureTensor_cons_replicate_right hq1 hq2 hf (n - 1) m,
    inner_qPureTensor_cons_replicate_left hq1 hq2 hh n (m - 1),
    inner_qPureTensor_cons_replicate_both hq1 hq2 hf hh n m]
  by_cases h1 : m = n + 2
  · subst h1
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    split_ifs <;> try omega
    rw [Complex.conj_ofReal, real_inner_comm h f, QAnalogue.qFactorial_succ q (n + 1)]
    simp only [mul_zero, zero_add]
    push_cast
    ring
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n = m + 2
    · subst h2
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      split_ifs <;> try omega
      rw [Complex.conj_ofReal, QAnalogue.qFactorial_succ q (m + 1)]
      simp only [mul_zero, zero_add, add_zero]
      push_cast
      ring
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m = n
      · subst h3
        simp only [↓reduceIte]
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
          split_ifs <;> try omega
          rw [Complex.conj_ofReal, real_inner_comm h f, QAnalogue.qFactorial_succ q k]
          simp only [mul_zero, add_zero, zero_add]
          push_cast
          ring
      · simp only [h3, ↓reduceIte]
        split_ifs with h4 h5 h6 <;> try omega
        · have hzero : n = 0 ∨ m = 0 := by omega
          rcases hzero with rfl | rfl <;> simp
        · simp

end MainTheorems

end Papers.arxiv_math_0009023
