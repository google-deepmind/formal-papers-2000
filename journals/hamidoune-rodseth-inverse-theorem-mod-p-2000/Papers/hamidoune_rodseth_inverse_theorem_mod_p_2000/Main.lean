module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Ould Hamidoune, Øystein J. Rødseth,
   "An inverse theorem mod p", https://doi.org/10.4064/aa-92-3-251-262. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.ComponentLemmas

/-!
# Sections 4–5 & Section 1 Applications: Lemma 8, Theorem 3, and Corollaries

This module completes the formalization of Hamidoune and Rødseth (2000),
*An inverse theorem mod $p$*:

* `lemma_8` (**Lemma 8**, `main.tex:426-505`): if `|A|, |B| ≥ 3` and
  `7 ≤ |A + B| = |A| + |B| ≤ min (p - 4) 8`, then `B` is an almost-progression.
* `theorem_3` (**Theorem 3**, `main.tex:67-71`, proof in Section 5 `main.tex:506-525`):
  if `p` is prime, `|A|, |B| ≥ 3`, and `7 ≤ |A + B| = |A| + |B| ≤ p - 4`, then `A` and `B` are
  almost-progressions with the same difference `d`.
* `theorem_3_explicit_structure` (`main.tex:74`): either one of `A, B` is a `d`-progression and
  the other is an almost `d`-progression, or both have the form `{a, a + 2d, ..., a + |A|d}` and
  `{b, b + 2d, ..., b + |B|d}`.
* `freiman_r_zero_relaxed` and `freiman_r_one_relaxed` (`main.tex:86`): relaxations of Freiman's
  cardinality bound `|A| ≤ p / 35` to `|A| ≤ (p - 1) / 2` (`r = 0`) and `|A| ≤ (p - 5) / 2`
  (`r = 1`, for `|A| ≥ 4`).
-/

namespace Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000

public section

open Finset
open scoped Pointwise

/-! ### Section 4: Lemma 8 (Small Sumset Cases `|A + B| ≤ 8`) -/

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma addArithProg_one_subset_iff {p : ℕ} (hp : p.Prime) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hsum : m + n - 1 ≤ p) (x y : ZMod p) :
    Finset.addArithProg x 1 m ⊆ Finset.addArithProg y 1 n ↔
      ∃ i : ℕ, i ≤ n - m ∧ x = y + (i : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hsub
    have hx_mem : x ∈ Finset.addArithProg y 1 n :=
      hsub (Finset.mem_addArithProg.mpr ⟨0, hm, by simp⟩)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_addArithProg.mp hx_mem
    have hlast_mem : (y + i • (1 : ZMod p)) + (m - 1) • (1 : ZMod p) ∈
        Finset.addArithProg y 1 n :=
      hsub (Finset.mem_addArithProg.mpr ⟨m - 1, by omega, rfl⟩)
    obtain ⟨r, hr, hreq⟩ := Finset.mem_addArithProg.mp hlast_mem
    have h_eq : y + (i + (m - 1)) • (1 : ZMod p) = y + r • (1 : ZMod p) := by
      rw [add_nsmul, ← add_assoc]
      exact hreq.symm
    have hir := (add_nsmul_eq_iff_of_lt hp y one_ne_zero (by omega) (by omega)).mp h_eq
    refine ⟨i, by omega, ?_⟩
    simp [nsmul_eq_mul]
  · rintro ⟨i, hi, rfl⟩ z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_addArithProg.mp hz
    refine Finset.mem_addArithProg.mpr ⟨i + j, by omega, ?_⟩
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    ring

private lemma small_union_arithProg_constraints {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {m₁ m₂ n : ℕ} (hm1 : 1 ≤ m₁) (hm2 : 1 ≤ m₂) (h1n : m₁ ≤ n) (h2n : m₂ ≤ n) (hn : n ≤ 5)
    {a b : ZMod p}
    (hUap : (Finset.addArithProg a 1 m₁ ∪ Finset.addArithProg b 1 m₂).IsArithProgWith 1)
    (hUcard : #(Finset.addArithProg a 1 m₁ ∪ Finset.addArithProg b 1 m₂) = n) :
    ∃ i j : ℕ, i ≤ n - m₁ ∧ j ≤ n - m₂ ∧
      b - a = ((j : ℤ) - (i : ℤ) : ZMod p) ∧
      ∀ r : ℕ, r < n → (i ≤ r ∧ r < i + m₁) ∨ (j ≤ r ∧ r < j + m₂) := by
  have : Fact p.Prime := ⟨hp⟩
  set C := Finset.addArithProg a 1 m₁ ∪ Finset.addArithProg b 1 m₂
  obtain ⟨y, hy⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hUap
  rw [hUcard] at hy
  change C = Finset.addArithProg y 1 n at hy
  have h1sub : Finset.addArithProg a 1 m₁ ⊆ Finset.addArithProg y 1 n :=
    hy ▸ Finset.subset_union_left
  have h2sub : Finset.addArithProg b 1 m₂ ⊆ Finset.addArithProg y 1 n :=
    hy ▸ Finset.subset_union_right
  obtain ⟨i, hi, ha_eq⟩ := (addArithProg_one_subset_iff hp hm1 h1n (by omega) a y).mp h1sub
  obtain ⟨j, hj, hb_eq⟩ := (addArithProg_one_subset_iff hp hm2 h2n (by omega) b y).mp h2sub
  refine ⟨i, j, hi, hj, ?_, ?_⟩
  · rw [ha_eq, hb_eq]
    push_cast
    ring
  · intro r hr
    have hrmem : y + r • (1 : ZMod p) ∈ C := by
      rw [hy]
      exact Finset.mem_addArithProg.mpr ⟨r, hr, rfl⟩
    rcases Finset.mem_union.mp hrmem with hr1 | hr2
    · obtain ⟨t, ht, hteq⟩ := Finset.mem_addArithProg.mp hr1
      have h_eq : y + r • (1 : ZMod p) = y + (i + t) • (1 : ZMod p) := by
        rw [← hteq, ha_eq]
        simp only [nsmul_eq_mul, mul_one]
        push_cast
        ring
      have hrit := (add_nsmul_eq_iff_of_lt hp y one_ne_zero (by omega) (by omega)).mp h_eq
      exact Or.inl ⟨by omega, by omega⟩
    · obtain ⟨t, ht, hteq⟩ := Finset.mem_addArithProg.mp hr2
      have h_eq : y + r • (1 : ZMod p) = y + (j + t) • (1 : ZMod p) := by
        rw [← hteq, hb_eq]
        simp only [nsmul_eq_mul, mul_one]
        push_cast
        ring
      have hrjt := (add_nsmul_eq_iff_of_lt hp y one_ne_zero (by omega) (by omega)).mp h_eq
      exact Or.inr ⟨by omega, by omega⟩

private lemma not_mem_addArithProg_of_disjoint {p : ℕ} {B₁ B₂ : Finset (ZMod p)}
    (hdisj : Disjoint B₁ B₂) {x : ZMod p} (hx1 : x ∈ B₁) (hx2 : x ∈ B₂) : False :=
  (Finset.disjoint_left.mp hdisj) hx1 hx2

private lemma isAlmost_three_of_half {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {B : Finset (ZMod p)} {v : ZMod p}
    (hB : B = Finset.addArithProg 0 1 2 ∪ Finset.addArithProg v 1 1)
    (hv : 2 * v = 1 ∨ 2 * v = -1 ∨ 2 * v = 3) : IsAlmostArithProg B := by
  have : Fact p.Prime := ⟨hp⟩
  have h20 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp11
  obtain ⟨d, hd2⟩ : ∃ d : ZMod p, 2 * d = 1 := ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h20⟩
  have hBmem : B = {0, 1, v} := by
    rw [hB]
    ext x
    simp only [Finset.mem_union, Finset.mem_addArithProg, nsmul_eq_mul, mul_one, zero_add,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
      · have : i = 0 := by omega
        subst this
        simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨1, by omega, by simp⟩
      · exact Or.inr ⟨0, by omega, by simp⟩
  have hv_neq : v = d ∨ v = -d ∨ v = 3 * d := by
    rcases hv with h | h | h
    · exact Or.inl (by
        calc v = (2 * d) * v := by rw [hd2, one_mul]
        _ = d * (2 * v) := by ring
        _ = d := by rw [h, mul_one])
    · exact Or.inr (Or.inl (by
        calc v = (2 * d) * v := by rw [hd2, one_mul]
        _ = d * (2 * v) := by ring
        _ = -d := by rw [h]; ring))
    · exact Or.inr (Or.inr (by
        calc v = (2 * d) * v := by rw [hd2, one_mul]
        _ = d * (2 * v) := by ring
        _ = 3 * d := by rw [h]; ring))
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, mul_zero] at hd2
    exact one_ne_zero hd2.symm
  rcases hv_neq with hv_eq | rfl | rfl
  · rw [hv_eq] at hBmem
    refine ⟨d, isAlmostArithProgWith_of_isArithProgWith ?_⟩
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    refine ⟨0, 3, ?_⟩
    rw [hBmem]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_addArithProg, nsmul_eq_mul,
      zero_add]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨2, by omega, by push_cast; rw [hd2]⟩
      · exact ⟨1, by omega, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp
      · simp
      · right; left; push_cast; rw [hd2]
  · refine ⟨d, Or.inr ⟨Finset.addArithProg (-d) d 4, ?_, d, ?_, ?_⟩⟩
    · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨-d, 4, rfl⟩
    · exact Finset.mem_addArithProg.mpr ⟨2, by omega, by ring⟩
    · rw [hBmem]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_addArithProg, nsmul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl)
        · refine ⟨fun h ↦ hd_ne h.symm, 1, by omega, by simp⟩
        · refine ⟨?_, 3, by omega, ?_⟩
          · intro h
            exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination 2 * h + hd2)
          · push_cast; linear_combination hd2
        · refine ⟨fun h ↦ ?_, 0, by omega, by simp⟩
          exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -(hd2 + h))
      · rintro ⟨hxne, i, hi, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · right; right; simp
        · left; simp
        · exact False.elim (hxne (by push_cast; ring))
        · right; left; push_cast; linear_combination hd2
  · refine ⟨d, Or.inr ⟨Finset.addArithProg 0 d 4, ?_, d, ?_, ?_⟩⟩
    · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨0, 4, rfl⟩
    · exact Finset.mem_addArithProg.mpr ⟨1, by omega, by simp⟩
    · rw [hBmem]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_addArithProg, nsmul_eq_mul, zero_add]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨fun h ↦ hd_ne h.symm, 0, by omega, by simp⟩
        · refine ⟨?_, 2, by omega, by push_cast; rw [hd2]⟩
          intro h
          exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination 2 * h + hd2)
        · refine ⟨?_, 3, by omega, by push_cast; ring⟩
          intro h
          exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination h - hd2)
      · rintro ⟨hxne, i, hi, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · left; simp
        · exact False.elim (hxne (by simp))
        · right; left; push_cast; rw [hd2]
        · right; right; push_cast; ring

private lemma isAlmost_four31_of_half {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {B : Finset (ZMod p)} {v : ZMod p}
    (hB : B = Finset.addArithProg 0 1 3 ∪ Finset.addArithProg v 1 1)
    (hv : 2 * v = 1 ∨ 2 * v = 3) : IsAlmostArithProg B := by
  have : Fact p.Prime := ⟨hp⟩
  have h20 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp11
  obtain ⟨d, hd2⟩ : ∃ d : ZMod p, 2 * d = 1 := ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h20⟩
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, mul_zero] at hd2
    exact one_ne_zero hd2.symm
  have h30 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3d_ne_1 : 3 * d ≠ 1 := by
    intro h
    have : d = 0 := by linear_combination h - hd2
    exact hd_ne this
  have h3d_ne_2 : 3 * d ≠ 2 := by
    intro h
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -(2 * h - 3 * hd2))
  have hd_ne_1 : d ≠ 1 := by
    intro h
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination hd2 - 2 * h)
  have hd_ne_2 : d ≠ 2 := by
    intro h
    exact h30 (by linear_combination hd2 - 2 * h)
  have hBmem : B = {0, 1, 2, v} := by
    rw [hB]
    ext x
    simp only [Finset.mem_union, Finset.mem_addArithProg, nsmul_eq_mul, mul_one, zero_add,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
      · have : i = 0 := by omega
        subst this
        simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨1, by omega, by simp⟩
      · exact Or.inl ⟨2, by omega, by simp⟩
      · exact Or.inr ⟨0, by omega, by simp⟩
  rcases hv with h | h
  · have hvd : v = d := by
      calc v = (2 * d) * v := by rw [hd2, one_mul]
      _ = d * (2 * v) := by ring
      _ = d := by rw [h, mul_one]
    rw [hvd] at hBmem
    refine ⟨d, Or.inr ⟨Finset.addArithProg 0 d 5, ?_, 3 * d, ?_, ?_⟩⟩
    · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨0, 5, rfl⟩
    · exact Finset.mem_addArithProg.mpr ⟨3, by omega, by simp⟩
    · rw [hBmem]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_addArithProg, nsmul_eq_mul, zero_add]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨fun h ↦ mul_ne_zero h30 hd_ne h.symm, 0, by omega, by simp⟩
        · exact ⟨h3d_ne_1.symm, 2, by omega, by push_cast; exact hd2⟩
        · exact ⟨h3d_ne_2.symm, 4, by omega, by push_cast; linear_combination 2 * hd2⟩
        · exact ⟨fun h ↦ one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -(h + hd2)),
            1, by omega, by simp⟩
      · rintro ⟨hxne, i, hi, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · left; simp
        · right; right; right; simp
        · right; left; push_cast; exact hd2
        · exact False.elim (hxne (by push_cast; ring))
        · right; right; left; push_cast; linear_combination 2 * hd2
  · have hv3d : v = 3 * d := by
      calc v = (2 * d) * v := by rw [hd2, one_mul]
      _ = d * (2 * v) := by ring
      _ = 3 * d := by rw [h]; ring
    subst hv3d
    refine ⟨d, Or.inr ⟨Finset.addArithProg 0 d 5, ?_, d, ?_, ?_⟩⟩
    · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨0, 5, rfl⟩
    · exact Finset.mem_addArithProg.mpr ⟨1, by omega, by simp⟩
    · rw [hBmem]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_addArithProg, nsmul_eq_mul, zero_add]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨fun h ↦ hd_ne h.symm, 0, by omega, by simp⟩
        · exact ⟨hd_ne_1.symm, 2, by omega, by push_cast; exact hd2⟩
        · exact ⟨hd_ne_2.symm, 4, by omega, by push_cast; linear_combination 2 * hd2⟩
        · exact ⟨fun h ↦ one_ne_zero (show (1 : ZMod p) = 0 by linear_combination h - hd2),
            3, by omega, by push_cast; ring⟩
      · rintro ⟨hxne, i, hi, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · left; simp
        · exact False.elim (hxne (by simp))
        · right; left; push_cast; exact hd2
        · right; right; right; push_cast; ring
        · right; right; left; push_cast; linear_combination 2 * hd2

private lemma isAlmost_four22_of_half {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {B : Finset (ZMod p)} {v : ZMod p}
    (hB : B = Finset.addArithProg 0 1 2 ∪ Finset.addArithProg v 1 2)
    (hv : 2 * v = 1 ∨ 2 * v = -1) : IsAlmostArithProg B := by
  have : Fact p.Prime := ⟨hp⟩
  have h20 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp11
  obtain ⟨d, hd2⟩ : ∃ d : ZMod p, 2 * d = 1 := ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h20⟩
  have hBmem : B = {0, 1, v, v + 1} := by
    rw [hB]
    ext x
    simp only [Finset.mem_union, Finset.mem_addArithProg, nsmul_eq_mul, mul_one, zero_add,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨1, by omega, by simp⟩
      · exact Or.inr ⟨0, by omega, by simp⟩
      · exact Or.inr ⟨1, by omega, by simp⟩
  rcases hv with h | h
  · have hvd : v = d := by
      calc v = (2 * d) * v := by rw [hd2, one_mul]
      _ = d * (2 * v) := by ring
      _ = d := by rw [h, mul_one]
    rw [hvd] at hBmem
    refine ⟨d, isAlmostArithProgWith_of_isArithProgWith ?_⟩
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    refine ⟨0, 4, ?_⟩
    rw [hBmem]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_addArithProg, nsmul_eq_mul,
      zero_add]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨2, by omega, by push_cast; exact hd2⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨3, by omega, by push_cast; linear_combination hd2⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · left; simp
      · right; right; left; simp
      · right; left; push_cast; exact hd2
      · right; right; right; push_cast; linear_combination hd2
  · have hvd : v = -d := by
      calc v = (2 * d) * v := by rw [hd2, one_mul]
      _ = d * (2 * v) := by ring
      _ = -d := by rw [h]; ring
    subst hvd
    refine ⟨d, isAlmostArithProgWith_of_isArithProgWith ?_⟩
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    refine ⟨-d, 4, ?_⟩
    rw [hBmem]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_addArithProg, nsmul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨3, by omega, by push_cast; linear_combination hd2⟩
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨2, by omega, by push_cast; linear_combination hd2⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · right; right; left; simp
      · left; simp
      · right; right; right; push_cast; linear_combination hd2
      · right; left; push_cast; linear_combination hd2

private lemma lemma_8_twov_constraints {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {k₁ k₂ l₁ l₂ n₁ n₂ : ℕ}
    (h11 : 1 ≤ k₁ + l₁ - 1) (h12 : 1 ≤ k₂ + l₂ - 1)
    (h21 : 1 ≤ k₂ + l₁ - 1) (h22 : 1 ≤ k₁ + l₂ - 1)
    (hn1_5 : n₁ ≤ 5) (hn2_5 : n₂ ≤ 5)
    (h1n1 : k₁ + l₁ - 1 ≤ n₁) (h2n1 : k₂ + l₂ - 1 ≤ n₁)
    (h1n2 : k₂ + l₁ - 1 ≤ n₂) (h2n2 : k₁ + l₂ - 1 ≤ n₂) {u v : ZMod p}
    (hC1_ap : (Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)).IsArithProgWith 1)
    (hC1_card : #(Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)) = n₁)
    (hC2_ap : (Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)).IsArithProgWith 1)
    (hC2_card : #(Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)) = n₂) :
    ∃ i₁ j₁ i₂ j₂ : ℕ,
      i₁ ≤ n₁ - (k₁ + l₁ - 1) ∧ j₁ ≤ n₁ - (k₂ + l₂ - 1) ∧
      i₂ ≤ n₂ - (k₂ + l₁ - 1) ∧ j₂ ≤ n₂ - (k₁ + l₂ - 1) ∧
      2 * v = ((j₁ : ℤ) - (i₁ : ℤ) : ZMod p) + ((j₂ : ℤ) - (i₂ : ℤ) : ZMod p) ∧
      (∀ r < n₁, (i₁ ≤ r ∧ r < i₁ + (k₁ + l₁ - 1)) ∨ (j₁ ≤ r ∧ r < j₁ + (k₂ + l₂ - 1))) ∧
      (∀ r < n₂, (i₂ ≤ r ∧ r < i₂ + (k₂ + l₁ - 1)) ∨ (j₂ ≤ r ∧ r < j₂ + (k₁ + l₂ - 1))) := by
  obtain ⟨i₁, j₁, hi1, hj1, huv, hr1⟩ := small_union_arithProg_constraints hp hp11
    h11 h12 h1n1 h2n1 hn1_5 hC1_ap hC1_card
  obtain ⟨i₂, j₂, hi2, hj2, hvu, hr2⟩ := small_union_arithProg_constraints hp hp11
    h21 h22 h1n2 h2n2 hn2_5 hC2_ap hC2_card
  refine ⟨i₁, j₁, i₂, j₂, hi1, hj1, hi2, hj2, ?_, hr1, hr2⟩
  have h_add : u + v - 0 = ((j₁ : ℤ) - (i₁ : ℤ) : ZMod p) := huv
  have h_sub : v - u = ((j₂ : ℤ) - (i₂ : ℤ) : ZMod p) := hvu
  linear_combination h_add + h_sub

private lemma addArithProg_disjoint_ne {p : ℕ} {B₁ B₂ : Finset (ZMod p)} {l₁ l₂ : ℕ} {v : ZMod p}
    (hBdisj : Disjoint B₁ B₂) (hB1eq : B₁ = Finset.addArithProg 0 1 l₁)
    (hB2eq : B₂ = Finset.addArithProg v 1 l₂) (hl1 : 2 ≤ l₁) (hl2 : 1 ≤ l₂) :
    v ≠ 0 ∧ v ≠ 1 := by
  refine ⟨fun hv0 ↦ ?_, fun hv1 ↦ ?_⟩
  · have h01 : (0 : ZMod p) ∈ B₁ := hB1eq ▸ Finset.mem_addArithProg.mpr ⟨0, by omega, by simp⟩
    have h02 : (0 : ZMod p) ∈ B₂ :=
      hB2eq ▸ Finset.mem_addArithProg.mpr ⟨0, by omega, by simp [hv0]⟩
    exact not_mem_addArithProg_of_disjoint hBdisj h01 h02
  · have h11 : (1 : ZMod p) ∈ B₁ := hB1eq ▸ Finset.mem_addArithProg.mpr ⟨1, by omega, by simp⟩
    have h12 : (1 : ZMod p) ∈ B₂ :=
      hB2eq ▸ Finset.mem_addArithProg.mpr ⟨0, by omega, by simp [hv1]⟩
    exact not_mem_addArithProg_of_disjoint hBdisj h11 h12

private lemma lemma_8_case_43 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {B' B₁ B₂ : Finset (ZMod p)} (hBU : B' = B₁ ∪ B₂) (hBdisj : Disjoint B₁ B₂)
    (hB'not_almost : ¬ IsAlmostArithProg B')
    {k₁ k₂ l₁ l₂ n₁ n₂ : ℕ} {u v : ZMod p}
    (hB1eq : B₁ = Finset.addArithProg 0 1 l₁) (hB2eq : B₂ = Finset.addArithProg v 1 l₂)
    (hk12 : (k₁ = 3 ∧ k₂ = 1) ∨ (k₁ = 2 ∧ k₂ = 2)) (hl1 : l₁ = 2) (hl2 : l₂ = 1)
    (hn_sum : n₁ + n₂ = 7) (hn1_5 : n₁ ≤ 5) (hn2_5 : n₂ ≤ 5)
    (h1n1 : k₁ + l₁ - 1 ≤ n₁) (h2n1 : k₂ + l₂ - 1 ≤ n₁)
    (h1n2 : k₂ + l₁ - 1 ≤ n₂) (h2n2 : k₁ + l₂ - 1 ≤ n₂)
    (hC1_ap : (Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)).IsArithProgWith 1)
    (hC1_card : #(Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)) = n₁)
    (hC2_ap : (Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)).IsArithProgWith 1)
    (hC2_card : #(Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)) = n₂) : False := by
  have : Fact p.Prime := ⟨hp⟩
  subst hl1 hl2
  obtain ⟨i₁, j₁, i₂, j₂, hi1, hj1, hi2, hj2, h_twov, hr1, hr2⟩ :=
    lemma_8_twov_constraints hp hp11 (by omega) (by omega) (by omega) (by omega)
      hn1_5 hn2_5 h1n1 h2n1 h1n2 h2n2 hC1_ap hC1_card hC2_ap hC2_card
  have hv_of_2v : ∀ c : ZMod p, 2 * v = 2 * c → v = c :=
    fun c hc ↦ mul_left_cancel₀ (two_ne_zero_zmod hp hp11) hc
  obtain ⟨hv_not_0, hv_not_1⟩ :=
    addArithProg_disjoint_ne hBdisj hB1eq hB2eq (by omega) (by omega)
  rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn1' : n₁ = 4 := by omega
    have hn2' : n₂ = 3 := by omega
    subst hn1' hn2'
    have hi1' : i₁ = 0 := by omega
    have hj2' : j₂ = 0 := by omega
    subst hi1' hj2'
    have hcases : (j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3) ∧ (i₂ = 0 ∨ i₂ = 1) := by omega
    rcases hcases with ⟨hj1c, hi2c⟩
    rcases hj1c with rfl | rfl | rfl | rfl <;> rcases hi2c with rfl | rfl <;>
    · simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov
      first
      | exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
      | exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
      | exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inl (by linear_combination h_twov)))
      | exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inr (Or.inl (by linear_combination h_twov))))
      | exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inr (Or.inr (by linear_combination h_twov))))
  · rcases (by omega : (n₁ = 4 ∧ n₂ = 3) ∨ (n₁ = 3 ∧ n₂ = 4)) with
      ⟨hn1', hn2'⟩ | ⟨hn1', hn2'⟩ <;> subst hn1' hn2'
    · have h0 := hr1 0 (by omega); have h3 := hr1 3 (by omega)
      have hi2' : i₂ = 0 := by omega
      have hcas : ((i₁ = 0 ∧ j₁ = 2) ∨ (i₁ = 1 ∧ j₁ = 0)) ∧ (j₂ = 0 ∨ j₂ = 1) := by omega
      rcases hcas with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl | rfl⟩ <;>
        (subst hi2'; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov)
      · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
      · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inr (Or.inr (by linear_combination h_twov))))
      · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inr (Or.inl (by linear_combination h_twov))))
      · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
    · have hi1' : i₁ = 0 := by omega
      have h0 := hr2 0 (by omega); have h3 := hr2 3 (by omega)
      have hcas : (j₁ = 0 ∨ j₁ = 1) ∧ ((i₂ = 0 ∧ j₂ = 2) ∨ (i₂ = 1 ∧ j₂ = 0)) := by omega
      rcases hcas with ⟨rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (subst hi1'; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov)
      · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
      · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inr (Or.inl (by linear_combination h_twov))))
      · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
          (Or.inr (Or.inr (by linear_combination h_twov))))
      · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))

private lemma lemma_8_case_53 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {B' B₁ B₂ : Finset (ZMod p)} (hBU : B' = B₁ ∪ B₂) (hBdisj : Disjoint B₁ B₂)
    (hB'not_almost : ¬ IsAlmostArithProg B')
    {k₁ k₂ l₁ l₂ n₁ n₂ : ℕ} {u v : ZMod p}
    (hB1eq : B₁ = Finset.addArithProg 0 1 l₁) (hB2eq : B₂ = Finset.addArithProg v 1 l₂)
    (hk1 : k₁ = 3) (hk2 : k₂ = 2) (hl1 : l₁ = 2) (hl2 : l₂ = 1)
    (hn_sum : n₁ + n₂ = 8) (hn1_5 : n₁ ≤ 5) (hn2_5 : n₂ ≤ 5)
    (h1n1 : k₁ + l₁ - 1 ≤ n₁) (h2n1 : k₂ + l₂ - 1 ≤ n₁)
    (h1n2 : k₂ + l₁ - 1 ≤ n₂) (h2n2 : k₁ + l₂ - 1 ≤ n₂)
    (hC1_ap : (Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)).IsArithProgWith 1)
    (hC1_card : #(Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)) = n₁)
    (hC2_ap : (Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)).IsArithProgWith 1)
    (hC2_card : #(Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)) = n₂) : False := by
  have : Fact p.Prime := ⟨hp⟩
  subst hk1 hk2 hl1 hl2
  obtain ⟨i₁, j₁, i₂, j₂, hi1, hj1, hi2, hj2, h_twov, hr1, hr2⟩ :=
    lemma_8_twov_constraints hp hp11 (by omega) (by omega) (by omega) (by omega)
      hn1_5 hn2_5 h1n1 h2n1 h1n2 h2n2 hC1_ap hC1_card hC2_ap hC2_card
  have hv_of_2v : ∀ c : ZMod p, 2 * v = 2 * c → v = c :=
    fun c hc ↦ mul_left_cancel₀ (two_ne_zero_zmod hp hp11) hc
  obtain ⟨hv_not_0, hv_not_1⟩ :=
    addArithProg_disjoint_ne hBdisj hB1eq hB2eq (by omega) (by omega)
  rcases (by omega : (n₁ = 5 ∧ n₂ = 3) ∨ (n₁ = 4 ∧ n₂ = 4)) with
    ⟨hn1', hn2'⟩ | ⟨hn1', hn2'⟩ <;> subst hn1' hn2'
  · have h0 := hr1 0 (by omega); have h4 := hr1 4 (by omega)
    have hi2' : i₂ = 0 := by omega
    have hj2' : j₂ = 0 := by omega
    subst hi2' hj2'
    have hcas : (i₁ = 0 ∧ j₁ = 3) ∨ (i₁ = 1 ∧ j₁ = 0) := by omega
    rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov
    · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (Or.inr (by linear_combination h_twov))))
    · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (Or.inl (by linear_combination h_twov))))
  · have hi1' : i₁ = 0 := by omega
    subst hi1'
    have h0 := hr2 0 (by omega); have h3 := hr2 3 (by omega)
    have hcas : (j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) ∧ ((i₂ = 0 ∧ j₂ = 1) ∨ (i₂ = 1 ∧ j₂ = 0)) := by omega
    rcases hcas with ⟨hj1c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases hj1c with rfl | rfl | rfl <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov
    · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))
    · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (Or.inr (by linear_combination h_twov))))
    · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (Or.inl (by linear_combination h_twov))))
    · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_three_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))

private lemma lemma_8_case_44 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {B' B₁ B₂ : Finset (ZMod p)} (hBU : B' = B₁ ∪ B₂) (hBdisj : Disjoint B₁ B₂)
    (hB'not_almost : ¬ IsAlmostArithProg B')
    {k₁ k₂ l₁ l₂ n₁ n₂ : ℕ} {u v : ZMod p}
    (hB1eq : B₁ = Finset.addArithProg 0 1 l₁) (hB2eq : B₂ = Finset.addArithProg v 1 l₂)
    (hk12 : (k₁ = 3 ∧ k₂ = 1) ∨ (k₁ = 2 ∧ k₂ = 2))
    (hl12 : (l₁ = 3 ∧ l₂ = 1) ∨ (l₁ = 2 ∧ l₂ = 2))
    (hn_sum : n₁ + n₂ = 8) (hn1_5 : n₁ ≤ 5) (hn2_5 : n₂ ≤ 5)
    (h1n1 : k₁ + l₁ - 1 ≤ n₁) (h2n1 : k₂ + l₂ - 1 ≤ n₁)
    (h1n2 : k₂ + l₁ - 1 ≤ n₂) (h2n2 : k₁ + l₂ - 1 ≤ n₂)
    (hC1_ap : (Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)).IsArithProgWith 1)
    (hC1_card : #(Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
      Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1)) = n₁)
    (hC2_ap : (Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)).IsArithProgWith 1)
    (hC2_card : #(Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
      Finset.addArithProg v 1 (k₁ + l₂ - 1)) = n₂) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h11 : 1 ≤ k₁ + l₁ - 1 := by
    rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h12 : 1 ≤ k₂ + l₂ - 1 := by
    rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h21 : 1 ≤ k₂ + l₁ - 1 := by
    rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h22 : 1 ≤ k₁ + l₂ - 1 := by
    rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨i₁, j₁, i₂, j₂, hi1, hj1, hi2, hj2, h_twov, hr1, hr2⟩ :=
    lemma_8_twov_constraints hp hp11 h11 h12 h21 h22
      hn1_5 hn2_5 h1n1 h2n1 h1n2 h2n2 hC1_ap hC1_card hC2_ap hC2_card
  have hv_of_2v : ∀ c : ZMod p, 2 * v = 2 * c → v = c :=
    fun c hc ↦ mul_left_cancel₀ (two_ne_zero_zmod hp hp11) hc
  obtain ⟨hv_not_0, hv_not_1⟩ := addArithProg_disjoint_ne hBdisj hB1eq hB2eq
    (by rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  have hv_not_2 : l₁ = 3 → v ≠ 2 := by
    intro hl13 hv2
    have h2B1 : (2 : ZMod p) ∈ B₁ := hB1eq ▸ Finset.mem_addArithProg.mpr ⟨2, by omega, by simp⟩
    have h2B2 : (2 : ZMod p) ∈ B₂ :=
      hB2eq ▸ Finset.mem_addArithProg.mpr ⟨0, by omega, by simp [hv2]⟩
    exact not_mem_addArithProg_of_disjoint hBdisj h2B1 h2B2
  have hv_not_neg1 : l₂ = 2 → v ≠ -1 := by
    intro hl22 hvneg1
    have h0B1 : (0 : ZMod p) ∈ B₁ := hB1eq ▸ Finset.mem_addArithProg.mpr ⟨0, by omega, by simp⟩
    have h0B2 : (0 : ZMod p) ∈ B₂ :=
      hB2eq ▸ Finset.mem_addArithProg.mpr ⟨1, by omega, by simp [hvneg1]⟩
    exact not_mem_addArithProg_of_disjoint hBdisj h0B1 h0B2
  rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn1' : n₁ = 5 := by omega
    have hn2' : n₂ = 3 := by omega
    subst hn1' hn2'
    have hi1' : i₁ = 0 := by omega
    have hi2' : i₂ = 0 := by omega
    have hj2' : j₂ = 0 := by omega
    subst hi1' hi2' hj2'
    have hj1c : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 ∨ j₁ = 4 := by omega
    rcases hj1c with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov
    · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four31_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))
    · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four31_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (by linear_combination h_twov)))
    · exact hv_not_2 rfl (hv_of_2v 2 (by linear_combination h_twov))
  · have hn1' : n₁ = 4 := by omega
    have hn2' : n₂ = 4 := by omega
    subst hn1' hn2'
    have hi1' : i₁ = 0 := by omega
    have hj2' : j₂ = 0 := by omega
    subst hi1' hj2'
    have hcas : (j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) ∧ (i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2) := by omega
    rcases hcas with ⟨hj1c, hi2c⟩
    rcases hj1c with rfl | rfl | rfl <;> rcases hi2c with rfl | rfl | rfl <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov
    · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four22_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (by linear_combination h_twov)))
    · exact hv_not_neg1 rfl (hv_of_2v (-1) (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four22_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))
    · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four22_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (by linear_combination h_twov)))
    · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four22_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))
    · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
  · have hn1' : n₁ = 4 := by omega
    have hn2' : n₂ = 4 := by omega
    subst hn1' hn2'
    have hi1' : i₁ = 0 := by omega
    have hi2' : i₂ = 0 := by omega
    subst hi1' hi2'
    have hcas : (j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) ∧ (j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2) := by omega
    rcases hcas with ⟨hj1c, hj2c⟩
    rcases hj1c with rfl | rfl | rfl <;> rcases hj2c with rfl | rfl | rfl <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_twov
    · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four31_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))
    · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four31_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inl (by linear_combination h_twov)))
    · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four31_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (by linear_combination h_twov)))
    · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
    · exact hB'not_almost (isAlmost_four31_of_half hp hp11 (by rw [hBU, hB1eq, hB2eq])
        (Or.inr (by linear_combination h_twov)))
    · exact hv_not_2 rfl (hv_of_2v 2 (by linear_combination h_twov))
  · rcases (by omega : (n₁ = 5 ∧ n₂ = 3) ∨ (n₁ = 4 ∧ n₂ = 4) ∨ (n₁ = 3 ∧ n₂ = 5)) with
      ⟨hn1', hn2'⟩ | ⟨hn1', hn2'⟩ | ⟨hn1', hn2'⟩ <;> subst hn1' hn2'
    · have h0 := hr1 0 (by omega); have h4 := hr1 4 (by omega)
      have hi2' : i₂ = 0 := by omega
      have hj2' : j₂ = 0 := by omega
      subst hi2' hj2'
      have hcas : (i₁ = 0 ∧ j₁ = 2) ∨ (i₁ = 2 ∧ j₁ = 0) := by omega
      rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Nat.cast_zero, Nat.cast_ofNat] at h_twov
      · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
      · exact hv_not_neg1 rfl (hv_of_2v (-1) (by linear_combination h_twov))
    · have h0 := hr1 0 (by omega); have h3 := hr1 3 (by omega)
      have h0' := hr2 0 (by omega); have h3' := hr2 3 (by omega)
      have hcas : ((i₁ = 0 ∧ j₁ = 1) ∨ (i₁ = 1 ∧ j₁ = 0)) ∧
          ((i₂ = 0 ∧ j₂ = 1) ∨ (i₂ = 1 ∧ j₂ = 0)) := by omega
      rcases hcas with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        simp only [Nat.cast_zero, Nat.cast_one] at h_twov
      · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
      · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
      · exact hv_not_0 (hv_of_2v 0 (by linear_combination h_twov))
      · exact hv_not_neg1 rfl (hv_of_2v (-1) (by linear_combination h_twov))
    · have hi1' : i₁ = 0 := by omega
      have hj1' : j₁ = 0 := by omega
      subst hi1' hj1'
      have h0 := hr2 0 (by omega); have h4 := hr2 4 (by omega)
      have hcas : (i₂ = 0 ∧ j₂ = 2) ∨ (i₂ = 2 ∧ j₂ = 0) := by omega
      rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Nat.cast_zero, Nat.cast_ofNat] at h_twov
      · exact hv_not_1 (hv_of_2v 1 (by linear_combination h_twov))
      · exact hv_not_neg1 rfl (hv_of_2v (-1) (by linear_combination h_twov))

private lemma lemma_8_ordered {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B) (hsum_p : #A + #B ≤ p - 4)
    (hsum_8 : #A + #B ≤ 8) (hle : #B ≤ #A) :
    IsAlmostArithProg B := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp11 : 11 ≤ p := by omega
  by_contra hBnot_almost
  have hAnot_almost : ¬ IsAlmostArithProg A := by
    intro hAa
    obtain ⟨d, _, hBd⟩ := lemma_5 hp hA3 hB3 h7 hAB hsum_p hAa
    exact hBnot_almost ⟨d, hBd⟩
  have hA4 : 4 ≤ #A := by omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d₀, hd₀_dbl⟩ := theorem_5 hp hAne (by omega) hAB hsum_p
  have hd₀ : d₀ ≠ 0 := ne_zero_of_isDoubleArithProgWith_of_three_le_card hA3 hd₀_dbl
  let e := ZMod.mulLeftAddEquiv hp hd₀
  have he1 : e.symm d₀ = 1 := by
    simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd₀]
  set A₀ := A.image e.symm
  set B₀ := B.image e.symm
  have hA₀c : #A₀ = #A := Finset.card_image_of_injective A e.symm.injective
  have hB₀c : #B₀ = #B := Finset.card_image_of_injective B e.symm.injective
  have hA₀B₀_eq : A₀ + B₀ = (A + B).image e.symm := (Finset.image_add e.symm).symm
  have hA₀B₀c : #(A₀ + B₀) = #(A + B) := by
    rw [hA₀B₀_eq, Finset.card_image_of_injective _ e.symm.injective]
  have hA₀dbl : IsDoubleArithProgWith A₀ 1 := by
    rw [← he1]
    exact (isDoubleArithProgWith_image_addEquiv_iff e.symm).mpr hd₀_dbl
  have hB₀not_almost : ¬ IsAlmostArithProg B₀ := by
    rintro ⟨d, hd⟩
    rw [← show e.symm (e d) = d by simp] at hd
    exact hBnot_almost ⟨e d, (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hd⟩
  have hA₀not_almost : ¬ IsAlmostArithProg A₀ := by
    rintro ⟨d, hd⟩
    rw [← show e.symm (e d) = d by simp] at hd
    exact hAnot_almost ⟨e d, (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hd⟩
  have hA₀ne : A₀.Nonempty := Finset.card_pos.mp (by omega)
  have hB₀ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
  have hB₀dbl : IsDoubleArithProgWith B₀ 1 := by
    rcases lemma_4 hp (by omega) hB₀ne (by rw [hA₀B₀c, hAB]; omega) (by omega) hA₀dbl with
      hBdbl | ⟨d, _, hBd⟩ | ⟨hA₀3, _⟩
    · exact hBdbl
    · exact False.elim (hB₀not_almost ⟨d, hBd⟩)
    · omega
  have hA₀_not_ap1 : ¬ A₀.IsArithProgWith 1 := fun h ↦ hA₀not_almost ⟨1, Or.inl h⟩
  have hB₀_not_ap1 : ¬ B₀.IsArithProgWith 1 := fun h ↦ hB₀not_almost ⟨1, Or.inl h⟩
  obtain ⟨X₁, X₂, hXne, hXcomp, hX1m, hX2m, _, hXdisj⟩ :=
    exists_two_dComponents_of_isDoubleArithProgWith hp hA₀ne one_ne_zero hA₀dbl hA₀_not_ap1
  obtain ⟨Y₁, Y₂, hYne, hYcomp, hY1m, hY2m, _, hYdisj⟩ :=
    exists_two_dComponents_of_isDoubleArithProgWith hp hB₀ne one_ne_zero hB₀dbl hB₀_not_ap1
  have h_normalized : ∀ X₁' X₂' Y₁' Y₂' : Finset (ZMod p),
      X₁' ≠ X₂' → dComponents A₀ 1 = {X₁', X₂'} →
      X₁' ∈ dComponents A₀ 1 → X₂' ∈ dComponents A₀ 1 → #X₂' ≤ #X₁' →
      Y₁' ≠ Y₂' → dComponents B₀ 1 = {Y₁', Y₂'} →
      Y₁' ∈ dComponents B₀ 1 → Y₂' ∈ dComponents B₀ 1 → #Y₂' ≤ #Y₁' → False := by
    intro X₁' X₂' Y₁' Y₂' hXne' hXcomp' hX1m' hX2m' hXmax hYne' hYcomp' hY1m' hY2m' hYmax
    have hX1ap : X₁'.IsArithProgWith 1 := (mem_dComponents.mp hX1m').2.2.1
    have hX2ap : X₂'.IsArithProgWith 1 := (mem_dComponents.mp hX2m').2.2.1
    have hY1ap : Y₁'.IsArithProgWith 1 := (mem_dComponents.mp hY1m').2.2.1
    have hY2ap : Y₂'.IsArithProgWith 1 := (mem_dComponents.mp hY2m').2.2.1
    obtain ⟨a₀, ha₀⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hX1ap
    obtain ⟨b₀, hb₀⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hY1ap
    obtain ⟨u₀, hu₀⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hX2ap
    obtain ⟨v₀, hv₀⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hY2ap
    set k₁ := #X₁'
    set k₂ := #X₂'
    set l₁ := #Y₁'
    set l₂ := #Y₂'
    set A' := (-a₀) +ᵥ A₀
    set B' := (-b₀) +ᵥ B₀
    set A₁ := (-a₀) +ᵥ X₁'
    set A₂ := (-a₀) +ᵥ X₂'
    set B₁ := (-b₀) +ᵥ Y₁'
    set B₂ := (-b₀) +ᵥ Y₂'
    set u := (-a₀) + u₀
    set v := (-b₀) + v₀
    have hA'c : #A' = #A := by simp [A', hA₀c]
    have hB'c : #B' = #B := by simp [B', hB₀c]
    have hA'B'_eq : A' + B' = (-a₀ - b₀) +ᵥ (A₀ + B₀) := by
      ext z
      rw [Finset.mem_add, Finset.mem_vadd_finset]
      constructor
      · rintro ⟨x', hx', y', hy', rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_vadd_finset.mp hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hy'
        refine ⟨x + y, Finset.add_mem_add hx hy, ?_⟩
        simp only [vadd_eq_add]; abel
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
        refine ⟨(-a₀) +ᵥ x, Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩,
          (-b₀) +ᵥ y, Finset.mem_vadd_finset.mpr ⟨y, hy, rfl⟩, ?_⟩
        simp only [vadd_eq_add]; abel
    have hA'B'c : #(A' + B') = #A' + #B' := by
      rw [hA'B'_eq, Finset.card_vadd_finset, hA₀B₀c, hAB, hA'c, hB'c]
    have hB'not_almost : ¬ IsAlmostArithProg B' := by
      rwa [isAlmostArithProg_vadd_iff]
    have hA12 : A₁ ≠ A₂ := fun h ↦ hXne' (by
      have := congrArg (a₀ +ᵥ ·) h
      simpa [A₁, A₂, vadd_vadd] using this)
    have hB12 : B₁ ≠ B₂ := fun h ↦ hYne' (by
      have := congrArg (b₀ +ᵥ ·) h
      simpa [B₁, B₂, vadd_vadd] using this)
    have hAcomp' : dComponents A' 1 = {A₁, A₂} := by
      ext Y
      simp only [mem_dComponents, Finset.mem_insert, Finset.mem_singleton]
      rw [show Y = (-a₀) +ᵥ (a₀ +ᵥ Y) by simp [vadd_vadd]]
      rw [show A₁ = (-a₀) +ᵥ X₁' from rfl, show A₂ = (-a₀) +ᵥ X₂' from rfl]
      have hvinj : ∀ S T : Finset (ZMod p), (-a₀) +ᵥ S = (-a₀) +ᵥ T ↔ S = T := fun S T ↦
        ⟨fun h ↦ by have := congrArg (a₀ +ᵥ ·) h; simpa [vadd_vadd] using this, fun h ↦ h ▸ rfl⟩
      rw [hvinj, hvinj]
      have hcomp_vadd : IsComponentWith ((-a₀) +ᵥ (a₀ +ᵥ Y)) ((-a₀) +ᵥ A₀) 1 ↔
          IsComponentWith (a₀ +ᵥ Y) A₀ 1 := isComponentWith_vadd_iff (-a₀)
      rw [hcomp_vadd, ← mem_dComponents, hXcomp', Finset.mem_insert, Finset.mem_singleton]
    have hBcomp' : dComponents B' 1 = {B₁, B₂} := by
      ext Y
      simp only [mem_dComponents, Finset.mem_insert, Finset.mem_singleton]
      rw [show Y = (-b₀) +ᵥ (b₀ +ᵥ Y) by simp [vadd_vadd]]
      rw [show B₁ = (-b₀) +ᵥ Y₁' from rfl, show B₂ = (-b₀) +ᵥ Y₂' from rfl]
      have hvinj : ∀ S T : Finset (ZMod p), (-b₀) +ᵥ S = (-b₀) +ᵥ T ↔ S = T := fun S T ↦
        ⟨fun h ↦ by have := congrArg (b₀ +ᵥ ·) h; simpa [vadd_vadd] using this, fun h ↦ h ▸ rfl⟩
      rw [hvinj, hvinj]
      have hcomp_vadd : IsComponentWith ((-b₀) +ᵥ (b₀ +ᵥ Y)) ((-b₀) +ᵥ B₀) 1 ↔
          IsComponentWith (b₀ +ᵥ Y) B₀ 1 := isComponentWith_vadd_iff (-b₀)
      rw [hcomp_vadd, ← mem_dComponents, hYcomp', Finset.mem_insert, Finset.mem_singleton]
    have hA1m : A₁ ∈ dComponents A' 1 := hAcomp' ▸ Finset.mem_insert_self A₁ _
    have hA2m : A₂ ∈ dComponents A' 1 :=
      hAcomp' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A₂)
    have hB1m : B₁ ∈ dComponents B' 1 := hBcomp' ▸ Finset.mem_insert_self B₁ _
    have hB2m : B₂ ∈ dComponents B' 1 :=
      hBcomp' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂)
    have hAdisj' : Disjoint A₁ A₂ := pairwiseDisjoint_dComponents hp A' one_ne_zero hA1m hA2m hA12
    have hBdisj' : Disjoint B₁ B₂ := pairwiseDisjoint_dComponents hp B' one_ne_zero hB1m hB2m hB12
    have hA'split : #A' = k₁ + k₂ := by
      have h := card_eq_sum_dComponents hp A' one_ne_zero
      rw [hAcomp', Finset.sum_pair hA12] at h
      simpa [A₁, A₂, k₁, k₂] using h
    have hB'split : #B' = l₁ + l₂ := by
      have h := card_eq_sum_dComponents hp B' one_ne_zero
      rw [hBcomp', Finset.sum_pair hB12] at h
      simpa [B₁, B₂, l₁, l₂] using h
    have hBU' : B' = B₁ ∪ B₂ := by
      have hb := biUnion_dComponents hp B' 1
      rw [hBcomp'] at hb
      simpa using hb.symm
    have hk1_pos : 1 ≤ k₁ := Finset.one_le_card.mpr (mem_dComponents.mp hX1m').1
    have hk2_pos : 1 ≤ k₂ := Finset.one_le_card.mpr (mem_dComponents.mp hX2m').1
    have hl1_pos : 1 ≤ l₁ := Finset.one_le_card.mpr (mem_dComponents.mp hY1m').1
    have hl2_pos : 1 ≤ l₂ := Finset.one_le_card.mpr (mem_dComponents.mp hY2m').1
    have hA1eq : A₁ = Finset.addArithProg 0 1 k₁ := by
      dsimp [A₁]; rw [ha₀, Finset.vadd_addArithProg, neg_add_cancel]
    have hA2eq : A₂ = Finset.addArithProg u 1 k₂ := by
      dsimp [A₂]; rw [hu₀, Finset.vadd_addArithProg]
    have hB1eq : B₁ = Finset.addArithProg 0 1 l₁ := by
      dsimp [B₁]; rw [hb₀, Finset.vadd_addArithProg, neg_add_cancel]
    have hB2eq : B₂ = Finset.addArithProg v 1 l₂ := by
      dsimp [B₂]; rw [hv₀, Finset.vadd_addArithProg]
    obtain ⟨hC_ne, hABcomp⟩ := lemma_7 hp (by omega) (by omega) (by omega) hA'B'c (by omega)
      hAcomp' hA12 hBcomp' hB12 hB'not_almost
    set C₁ := (A₁ + B₁) ∪ (A₂ + B₂)
    set C₂ := (A₂ + B₁) ∪ (A₁ + B₂)
    have hC1m : C₁ ∈ dComponents (A' + B') 1 := hABcomp ▸ Finset.mem_insert_self C₁ _
    have hC2m : C₂ ∈ dComponents (A' + B') 1 :=
      hABcomp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
    have hC1ap : C₁.IsArithProgWith 1 := (mem_dComponents.mp hC1m).2.2.1
    have hC2ap : C₂.IsArithProgWith 1 := (mem_dComponents.mp hC2m).2.2.1
    have hC_sum : #C₁ + #C₂ = #A' + #B' := by
      have h := card_eq_sum_dComponents hp (A' + B') one_ne_zero
      rw [hABcomp, Finset.sum_pair hC_ne] at h
      omega
    have h11 : A₁ + B₁ = Finset.addArithProg 0 1 (k₁ + l₁ - 1) := by
      rw [hA1eq, hB1eq, Finset.addArithProg_add hk1_pos hl1_pos, zero_add]
    have h22 : A₂ + B₂ = Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1) := by
      rw [hA2eq, hB2eq, Finset.addArithProg_add hk2_pos hl2_pos]
    have h21 : A₂ + B₁ = Finset.addArithProg u 1 (k₂ + l₁ - 1) := by
      rw [hA2eq, hB1eq, Finset.addArithProg_add hk2_pos hl1_pos, add_zero]
    have h12 : A₁ + B₂ = Finset.addArithProg v 1 (k₁ + l₂ - 1) := by
      rw [hA1eq, hB2eq, Finset.addArithProg_add hk1_pos hl2_pos, zero_add]
    have hc11 : #(A₁ + B₁) = k₁ + l₁ - 1 := by
      rw [h11]; exact ZMod.card_addArithProg_of_le hp 0 one_ne_zero (by omega)
    have hc22 : #(A₂ + B₂) = k₂ + l₂ - 1 := by
      rw [h22]; exact ZMod.card_addArithProg_of_le hp (u + v) one_ne_zero (by omega)
    have hc21 : #(A₂ + B₁) = k₂ + l₁ - 1 := by
      rw [h21]; exact ZMod.card_addArithProg_of_le hp u one_ne_zero (by omega)
    have hc12 : #(A₁ + B₂) = k₁ + l₂ - 1 := by
      rw [h12]; exact ZMod.card_addArithProg_of_le hp v one_ne_zero (by omega)
    have hC1_ge1 : k₁ + l₁ - 1 ≤ #C₁ := hc11 ▸ Finset.card_le_card Finset.subset_union_left
    have hC1_ge2 : k₂ + l₂ - 1 ≤ #C₁ := hc22 ▸ Finset.card_le_card Finset.subset_union_right
    have hC2_ge1 : k₂ + l₁ - 1 ≤ #C₂ := hc21 ▸ Finset.card_le_card Finset.subset_union_left
    have hC2_ge2 : k₁ + l₂ - 1 ≤ #C₂ := hc12 ▸ Finset.card_le_card Finset.subset_union_right
    have hC1_le : #C₁ ≤ 5 := by omega
    have hC2_le : #C₂ ≤ 5 := by omega
    have hC1_eq_prog : C₁ = Finset.addArithProg 0 1 (k₁ + l₁ - 1) ∪
        Finset.addArithProg (u + v) 1 (k₂ + l₂ - 1) := by rw [← h11, ← h22]
    have hC2_eq_prog : C₂ = Finset.addArithProg u 1 (k₂ + l₁ - 1) ∪
        Finset.addArithProg v 1 (k₁ + l₂ - 1) := by rw [← h21, ← h12]
    rcases (by omega : (#A' = 4 ∧ #B' = 3) ∨ (#A' = 5 ∧ #B' = 3) ∨ (#A' = 4 ∧ #B' = 4)) with
      ⟨hA4', hB3'⟩ | ⟨hA5', hB3'⟩ | ⟨hA4', hB4'⟩
    · exact lemma_8_case_43 hp hp11 hBU' hBdisj' hB'not_almost hB1eq hB2eq (by omega) (by omega)
        (by omega) (by omega) hC1_le hC2_le hC1_ge1 hC1_ge2 hC2_ge1 hC2_ge2
        (hC1_eq_prog ▸ hC1ap) (by rw [← hC1_eq_prog])
        (hC2_eq_prog ▸ hC2ap) (by rw [← hC2_eq_prog])
    · have hA2_ge2 : #A' ≤ 2 * #A₂ + 2 := (lemma_6 hp (by omega) (by omega) hA'B'c (by omega)
        (by rwa [isDoubleArithProgWith_vadd_iff]) (by rwa [isDoubleArithProgWith_vadd_iff])
        (fun h ↦ hB'not_almost ⟨1, h⟩) hA2m hB1m hB2m hB12).2
      have hk2_eq : k₂ = #A₂ := (Finset.card_vadd_finset (-a₀) X₂').symm
      exact lemma_8_case_53 hp hp11 hBU' hBdisj' hB'not_almost hB1eq hB2eq (by omega) (by omega)
        (by omega) (by omega) (by omega) hC1_le hC2_le hC1_ge1 hC1_ge2 hC2_ge1 hC2_ge2
        (hC1_eq_prog ▸ hC1ap) (by rw [← hC1_eq_prog])
        (hC2_eq_prog ▸ hC2ap) (by rw [← hC2_eq_prog])
    · exact lemma_8_case_44 hp hp11 hBU' hBdisj' hB'not_almost hB1eq hB2eq (by omega) (by omega)
        (by omega) hC1_le hC2_le hC1_ge1 hC1_ge2 hC2_ge1 hC2_ge2
        (hC1_eq_prog ▸ hC1ap) (by rw [← hC1_eq_prog])
        (hC2_eq_prog ▸ hC2ap) (by rw [← hC2_eq_prog])
  rcases le_total #X₂ #X₁ with hXmax | hXmin <;> rcases le_total #Y₂ #Y₁ with hYmax | hYmin
  · exact h_normalized X₁ X₂ Y₁ Y₂ hXne hXcomp hX1m hX2m hXmax hYne hYcomp hY1m hY2m hYmax
  · exact h_normalized X₁ X₂ Y₂ Y₁ hXne hXcomp hX1m hX2m hXmax hYne.symm
      (by rw [hYcomp, Finset.pair_comm]) hY2m hY1m hYmin
  · exact h_normalized X₂ X₁ Y₁ Y₂ hXne.symm (by rw [hXcomp, Finset.pair_comm]) hX2m hX1m hXmin
      hYne hYcomp hY1m hY2m hYmax
  · exact h_normalized X₂ X₁ Y₂ Y₁ hXne.symm (by rw [hXcomp, Finset.pair_comm]) hX2m hX1m hXmin
      hYne.symm (by rw [hYcomp, Finset.pair_comm]) hY2m hY1m hYmin

/-- **Lemma 8** (`main.tex:426-430`): let `|A|, |B| ≥ 3`, and suppose that
`7 ≤ |A + B| = |A| + |B| ≤ min (p - 4) 8`. Then `B` is an almost-progression. -/
theorem lemma_8 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B)
    (hsum : #A + #B ≤ min (p - 4) 8) :
    IsAlmostArithProg B := by
  have hsum_p : #A + #B ≤ p - 4 := hsum.trans (min_le_left _ _)
  have hsum_8 : #A + #B ≤ 8 := hsum.trans (min_le_right _ _)
  rcases le_total #B #A with hle | hge
  · exact lemma_8_ordered hp hA3 hB3 h7 hAB hsum_p hsum_8 hle
  · have hAalmost : IsAlmostArithProg A :=
      lemma_8_ordered hp hB3 hA3 (by rw [add_comm, hAB, add_comm]; omega)
        (by rw [add_comm, hAB, add_comm]) (by omega) (by omega) hge
    obtain ⟨d, _, hBd⟩ := lemma_5 hp hA3 hB3 h7 hAB hsum_p hAalmost
    exact ⟨d, hBd⟩

/-! ### Section 5: Theorem 3 (Main Inverse Theorem) -/

private lemma theorem_3_aux {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ A B : Finset (ZMod p), #A + #B = n →
      3 ≤ #A → 3 ≤ #B → 7 ≤ #(A + B) → #(A + B) = #A + #B → #A + #B ≤ p - 4 →
      ∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h_ord : ∀ A B : Finset (ZMod p), #A + #B = n →
        3 ≤ #A → 3 ≤ #B → 7 ≤ #(A + B) → #(A + B) = #A + #B → #A + #B ≤ p - 4 → #B ≤ #A →
        ∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d := by
      intro A B hn hA3 hB3 h7 hAB hsum hBA
      classical
      have : Fact p.Prime := ⟨hp⟩
      by_contra hnot
      have hAnot_almost : ¬ IsAlmostArithProg A := by
        intro hAa
        exact hnot (lemma_5 hp hA3 hB3 h7 hAB hsum hAa)
      have hBnot_almost : ¬ IsAlmostArithProg B := by
        intro hBa
        obtain ⟨d, hBd, hAd⟩ :=
          lemma_5 hp hB3 hA3 (by rwa [add_comm]) (by rw [add_comm, hAB, add_comm]) (by omega) hBa
        exact hnot ⟨d, hAd, hBd⟩
      have hgt8 : 9 ≤ #A + #B := by
        by_contra hle8
        exact hBnot_almost (lemma_8 hp hA3 hB3 h7 hAB (by omega))
      have hA5 : 5 ≤ #A := by omega
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨d₀, hd₀_dbl⟩ := theorem_5 hp hAne (by omega) hAB hsum
      have hd₀ : d₀ ≠ 0 := ne_zero_of_isDoubleArithProgWith_of_three_le_card hA3 hd₀_dbl
      let e := ZMod.mulLeftAddEquiv hp hd₀
      have he1 : e.symm d₀ = 1 := by
        simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd₀]
      set A₁ := A.image e.symm
      set B₁ := B.image e.symm
      have hA1c : #A₁ = #A := Finset.card_image_of_injective A e.symm.injective
      have hB1c : #B₁ = #B := Finset.card_image_of_injective B e.symm.injective
      have hA1B1_eq : A₁ + B₁ = (A + B).image e.symm := (Finset.image_add e.symm).symm
      have hA1B1c : #(A₁ + B₁) = #(A + B) := by
        rw [hA1B1_eq, Finset.card_image_of_injective _ e.symm.injective]
      have hA1dbl : IsDoubleArithProgWith A₁ 1 := by
        rw [← he1]
        exact (isDoubleArithProgWith_image_addEquiv_iff e.symm).mpr hd₀_dbl
      have hA1not_almost : ¬ IsAlmostArithProg A₁ := by
        rintro ⟨d, hd⟩
        rw [← show e.symm (e d) = d by simp] at hd
        exact hAnot_almost ⟨e d, (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hd⟩
      have hB1not_almost : ¬ IsAlmostArithProg B₁ := by
        rintro ⟨d, hd⟩
        rw [← show e.symm (e d) = d by simp] at hd
        exact hBnot_almost ⟨e d, (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hd⟩
      have hA1ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
      have hB1ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
      have hB1dbl : IsDoubleArithProgWith B₁ 1 := by
        rcases lemma_4 hp (by omega) hB1ne (by rw [hA1B1c, hAB]; omega) (by omega) hA1dbl with
          hBdbl | ⟨d, _, hBd⟩ | ⟨hA1_3, _⟩
        · exact hBdbl
        · exact False.elim (hB1not_almost ⟨d, hBd⟩)
        · omega
      have hA1_not_ap1 : ¬ A₁.IsArithProgWith 1 := fun h ↦ hA1not_almost ⟨1, Or.inl h⟩
      obtain ⟨X₁, X₂, hX12, hXcomp, hX1m, hX2m, hXU, hXdisj⟩ :=
        exists_two_dComponents_of_isDoubleArithProgWith hp hA1ne one_ne_zero hA1dbl hA1_not_ap1
      have hB1_not_ap1 : ¬ B₁.IsArithProgWith 1 := fun h ↦ hB1not_almost ⟨1, Or.inl h⟩
      obtain ⟨Y₁, Y₂, hY12, hYcomp, hY1m, hY2m, _, _⟩ :=
        exists_two_dComponents_of_isDoubleArithProgWith hp hB1ne one_ne_zero hB1dbl hB1_not_ap1
      have hX_split : #A₁ = #X₁ + #X₂ := by rw [hXU, Finset.card_union_of_disjoint hXdisj]
      have hX1_bound : #A₁ ≤ 2 * #X₁ + 2 := (lemma_6 hp (by omega) (by omega)
        (by rw [hA1B1c, hAB, hA1c, hB1c]) (by omega) hA1dbl hB1dbl
        (fun h ↦ hB1not_almost ⟨1, h⟩) hX1m hY1m hY2m hY12).2
      have hX2_bound : #A₁ ≤ 2 * #X₂ + 2 := (lemma_6 hp (by omega) (by omega)
        (by rw [hA1B1c, hAB, hA1c, hB1c]) (by omega) hA1dbl hB1dbl
        (fun h ↦ hB1not_almost ⟨1, h⟩) hX2m hY1m hY2m hY12).2
      have hX1_2 : 2 ≤ #X₁ := by omega
      have hX2_2 : 2 ≤ #X₂ := by omega
      have hX1ap : X₁.IsArithProgWith 1 := (mem_dComponents.mp hX1m).2.2.1
      have hX2ap : X₂.IsArithProgWith 1 := (mem_dComponents.mp hX2m).2.2.1
      obtain ⟨X₁', _, hX1'c, hX1'sub, hX1'eq⟩ := arithProg_one_eq_pair_add hp hX1ap hX1_2
      obtain ⟨X₂', _, hX2'c, hX2'sub, hX2'eq⟩ := arithProg_one_eq_pair_add hp hX2ap hX2_2
      set A' := X₁' ∪ X₂'
      have hA'_disj : Disjoint X₁' X₂' := hXdisj.mono hX1'sub hX2'sub
      have hA'_card : #A' = #A₁ - 2 := by
        dsimp [A']
        rw [Finset.card_union_of_disjoint hA'_disj]
        omega
      have hA1_eq : A₁ = ({0, 1} : Finset (ZMod p)) + A' := by
        rw [hXU, hX1'eq, hX2'eq]
        exact Finset.add_union.symm
      have hA'_3 : 3 ≤ #A' := by omega
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      set k := #(dComponents (A' + B₁) 1)
      have hk_ne1 : k ≠ 1 := by
        intro hk1
        have hAP : (A' + B₁).IsArithProgWith 1 :=
          (card_dComponents_eq_one_iff hp (hA'_ne.add hB1ne) one_ne_zero).mp hk1
        have h01_ap : ({0, 1} : Finset (ZMod p)).IsArithProgWith 1 := by
          simpa using Finset.isArithProgWith_pair (0 : ZMod p) 1
        have hA1B1_ap : (A₁ + B₁).IsArithProgWith 1 := by
          rw [hA1_eq, add_assoc]
          exact h01_ap.add hAP
        exact hA1not_almost ⟨1, lemma_3 hp hA1ne hB1ne (by rw [hA1B1c, hAB, hA1c, hB1c])
          (by omega) hA1B1_ap⟩
      have hk_pos : 1 ≤ k := by
        obtain ⟨z, hz⟩ := hA'_ne.add hB1ne
        obtain ⟨C, hCm, _⟩ := exists_mem_dComponents_of_mem hp (d := 1) hz
        exact Finset.one_le_card.mpr ⟨C, hCm⟩
      have hk_ge2 : 2 ≤ k := by omega
      have h_sub_AB : A' + B₁ ⊆ A₁ + B₁ := by
        have h01 : ({0, 1} : Finset (ZMod p)) + (A' + B₁) = A₁ + B₁ := by
          rw [← add_assoc, ← hA1_eq]
        rw [← h01]
        intro z hz
        simpa only [zero_add] using
          Finset.add_mem_add (Finset.mem_insert_self (0 : ZMod p) {1}) hz
      have hA'B1_le : #(A' + B₁) ≤ #A₁ + #B₁ := by
        have := Finset.card_le_card h_sub_AB
        omega
      have h_obs5 : #(A₁ + B₁) = #(A' + B₁) + k := by
        have h01 : A₁ + B₁ = ({0, 1} : Finset (ZMod p)) + (A' + B₁) := by
          rw [hA1_eq, add_assoc]
        rw [h01, observation_V hp (by omega)]
      have hcd := theorem_1_cauchy_davenport hp hA'_ne hB1ne
      have hmin : min p (#A' + #B₁ - 1) = #A' + #B₁ - 1 := min_eq_right (by omega)
      rw [hmin] at hcd
      have h_strict : #A' + #B₁ ≤ #(A' + B₁) := by
        by_contra hlt
        have heq : #(A' + B₁) = #A' + #B₁ - 1 := by omega
        obtain ⟨d, _, _, hB1ap⟩ := theorem_2_vosper hp (by omega) (by omega) (by omega) heq
        exact hB1not_almost ⟨d, isAlmostArithProgWith_of_isArithProgWith hB1ap⟩
      have hA'B1_eq : #(A' + B₁) = #A' + #B₁ := by omega
      obtain ⟨d, _, hB1d⟩ := ih (#A' + #B₁) (by omega) A' B₁ rfl hA'_3 (by omega)
        (by omega) hA'B1_eq (by omega)
      exact hB1not_almost ⟨d, hB1d⟩
    intro A B hn hA3 hB3 h7 hAB hsum
    rcases le_total #B #A with hle | hge
    · exact h_ord A B hn hA3 hB3 h7 hAB hsum hle
    · obtain ⟨d, hBd, hAd⟩ := h_ord B A (by omega) hB3 hA3 (by rwa [add_comm])
        (by rw [add_comm, hAB, add_comm]) (by omega) hge
      exact ⟨d, hAd, hBd⟩

/-- **Theorem 3** (`main.tex:67-71`): suppose `p` is prime and `A, B ⊆ ZMod p` satisfy
`|A|, |B| ≥ 3` and `7 ≤ |A + B| = |A| + |B| ≤ p - 4`. Then `A` and `B` are almost-progressions
with the same difference. -/
theorem theorem_3 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4) :
    ∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d :=
  theorem_3_aux hp (#A + #B) A B rfl hA3 hB3 h7 hAB hsum

/-! ### Section 1 Applications: Explicit Structure & Freiman Relaxations -/

private lemma addArithProg_reverse {p : ℕ} (a d : ZMod p) (m : ℕ) :
    Finset.addArithProg a d (m + 1) = Finset.addArithProg (a + m • d) (-d) (m + 1) := by
  ext x
  simp only [Finset.mem_addArithProg]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨m - i, by omega, ?_⟩
    have hsum : i • d + (m - i) • d = m • d := by
      rw [← add_nsmul, show i + (m - i) = m by omega]
    calc
      a + m • d + (m - i) • (-d) = a + (m • d - (m - i) • d) := by
        rw [add_assoc, smul_neg, sub_eq_add_neg]
      _ = a + i • d := by rw [← hsum, add_sub_cancel_right]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨m - i, by omega, ?_⟩
    have hsum : (m - i) • d + i • d = m • d := by
      rw [← add_nsmul, show m - i + i = m by omega]
    calc
      a + (m - i) • d = a + (m • d - i • d) := by rw [← hsum, add_sub_cancel_right]
      _ = a + m • d + i • (-d) := by rw [add_assoc, smul_neg, sub_eq_add_neg]

private lemma erase_zero_isArithProgWith {p : ℕ} (hp : p.Prime) {a d : ZMod p} (hd : d ≠ 0)
    {m : ℕ} (hm : m + 1 ≤ p) :
    ((Finset.addArithProg a d (m + 1)).erase (a + 0 • d)).IsArithProgWith d := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : (Finset.addArithProg a d (m + 1)).erase (a + 0 • d) =
      Finset.addArithProg (a + d) d m := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_addArithProg, zero_smul, add_zero]
    constructor
    · rintro ⟨hxne, t, ht, rfl⟩
      have ht0 : 0 < t := by
        by_contra htz; have : t = 0 := (by omega); subst this; exact hxne (by simp)
      refine ⟨t - 1, by omega, ?_⟩
      rw [add_assoc]
      calc a + (d + (t - 1) • d) = a + (1 • d + (t - 1) • d) := by rw [one_nsmul]
        _ = a + t • d := by rw [← add_nsmul, show 1 + (t - 1) = t by omega]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, t + 1, by omega, ?_⟩
      · intro h
        have h1 : a + (t + 1) • d = a + (0 : ℕ) • d := by
          calc a + (t + 1) • d = a + d + t • d := by rw [add_nsmul, one_nsmul]; abel
            _ = a + (0 : ℕ) • d := by simpa using h
        have := (add_nsmul_eq_iff_of_lt hp a hd (by omega) (by omega)).mp h1
        omega
      · rw [add_nsmul, one_nsmul]; abel
  rw [heq, Finset.isArithProgWith_iff_exists_addArithProg]
  exact ⟨a + d, m, rfl⟩

/-- **Explicit structure corollary of Theorem 3** (`main.tex:74`): suppose `|A|, |B| ≥ 3` and
`7 ≤ |A + B| = |A| + |B| ≤ p - 4`. Then either one of `A` and `B` is a `d`-progression while the
other is an almost `d`-progression, or there exist `a, b, d ∈ ZMod p` (`d ≠ 0`) such that
`A = {a, a + 2d, ..., a + |A|d}` and `B = {b, b + 2d, ..., b + |B|d}`. -/
theorem theorem_3_explicit_structure {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4) :
    (∃ d : ZMod p, (A.IsArithProgWith d ∧ IsAlmostArithProgWith B d) ∨
        (IsAlmostArithProgWith A d ∧ B.IsArithProgWith d)) ∨
      (∃ a b d : ZMod p, d ≠ 0 ∧
        A = (Finset.addArithProg a d (#A + 1)).erase (a + d) ∧
        B = (Finset.addArithProg b d (#B + 1)).erase (b + d)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hAd, hBd⟩ := theorem_3 hp hA3 hB3 h7 hAB hsum
  by_cases hAap : A.IsArithProgWith d
  · exact Or.inl ⟨d, Or.inl ⟨hAap, hBd⟩⟩
  · by_cases hBap : B.IsArithProgWith d
    · exact Or.inl ⟨d, Or.inr ⟨hAd, hBap⟩⟩
    · right
      have hd : d ≠ 0 := ne_zero_of_isAlmostArithProgWith_of_two_le_card (by omega) hAd
      obtain ⟨a, i, hi, hAeq⟩ := (isAlmostArithProgWith_iff_exists_erase hp (by omega) hd).mp hAd
      obtain ⟨b, j, hj, hBeq⟩ := (isAlmostArithProgWith_iff_exists_erase hp (by omega) hd).mp hBd
      set m := #A; set n := #B
      change A = (Finset.addArithProg a d (m + 1)).erase (a + i • d) at hAeq
      change B = (Finset.addArithProg b d (n + 1)).erase (b + j • d) at hBeq
      have hi_ge : 1 ≤ i := by
        by_contra h0; have hi0 : i = 0 := (by omega); subst hi0
        exact hAap (hAeq ▸ erase_zero_isArithProgWith hp hd (by omega))
      have hi_lt : i < m := by
        by_contra hge; have him : i = m := (by omega); subst him
        apply hAap; rw [hAeq, Finset.addArithProg_succ, Finset.erase_insert]
        · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨a, m, rfl⟩
        · intro hmem; obtain ⟨t, ht, hteq⟩ := Finset.mem_addArithProg.mp hmem
          have := (add_nsmul_eq_iff_of_lt hp a hd (by omega) (by omega)).mp hteq; omega
      have hj_ge : 1 ≤ j := by
        by_contra h0; have hj0 : j = 0 := (by omega); subst hj0
        exact hBap (hBeq ▸ erase_zero_isArithProgWith hp hd (by omega))
      have hj_lt : j < n := by
        by_contra hge; have hjn : j = n := (by omega); subst hjn
        apply hBap; rw [hBeq, Finset.addArithProg_succ, Finset.erase_insert]
        · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨b, n, rfl⟩
        · intro hmem; obtain ⟨t, ht, hteq⟩ := Finset.mem_addArithProg.mp hmem
          have := (add_nsmul_eq_iff_of_lt hp b hd (by omega) (by omega)).mp hteq; omega
      have hmemA : ∀ t : ℕ, t < m + 1 → t ≠ i → a + t • d ∈ A := by
        intro t ht hne; rw [hAeq, Finset.mem_erase, Finset.mem_addArithProg]
        refine ⟨?_, t, ht, rfl⟩
        intro heq; exact hne ((add_nsmul_eq_iff_of_lt hp a hd (by omega) (by omega)).mp heq)
      have hmemB : ∀ t : ℕ, t < n + 1 → t ≠ j → b + t • d ∈ B := by
        intro t ht hne; rw [hBeq, Finset.mem_erase, Finset.mem_addArithProg]
        refine ⟨?_, t, ht, rfl⟩
        intro heq; exact hne ((add_nsmul_eq_iff_of_lt hp b hd (by omega) (by omega)).mp heq)
      set P := Finset.addArithProg (a + b) d (m + n + 1)
      have hAB_sub : A + B ⊆ P := by
        have hsub : A + B ⊆ Finset.addArithProg a d (m + 1) + Finset.addArithProg b d (n + 1) :=
          Finset.add_subset_add (hAeq ▸ Finset.erase_subset _ _)
            (hBeq ▸ Finset.erase_subset _ _)
        refine hsub.trans ?_
        rw [Finset.addArithProg_add (by omega) (by omega), show m + 1 + (n + 1) - 1 = m + n + 1 by
          omega]
      have hP_card : #P = m + n + 1 := ZMod.card_addArithProg_of_le hp (a + b) hd (by omega)
      have hsdiff : #(P \ (A + B)) = 1 := by
        rw [Finset.card_sdiff_of_subset hAB_sub, hP_card, hAB]; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hzP : z ∈ P := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
      have hznAB : z ∉ A + B := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
      obtain ⟨r, hr, rfl⟩ := Finset.mem_addArithProg.mp hzP
      have hr_cond1 : r = i ∨ r = m + j := by
        by_contra hnot
        have h1 : ¬ (r ≤ m ∧ r ≠ i) := by
          intro ⟨hrm, hrni⟩
          apply hznAB
          refine Finset.mem_add.mpr ⟨a + r • d, hmemA r (by omega) hrni, b + 0 • d,
            hmemB 0 (by omega) (by omega), ?_⟩
          simp only [zero_smul, add_zero]
          abel
        have h2 : ¬ (m ≤ r ∧ r ≠ m + j) := by
          intro ⟨hmr, hrnmj⟩
          apply hznAB
          refine Finset.mem_add.mpr ⟨a + m • d, hmemA m (by omega) (by omega),
            b + (r - m) • d, hmemB (r - m) (by omega) (by omega), ?_⟩
          have heq : m • d + (r - m) • d = r • d := by
            rw [← add_nsmul, show m + (r - m) = r by omega]
          calc
            a + m • d + (b + (r - m) • d) = a + b + (m • d + (r - m) • d) := by abel
            _ = a + b + r • d := by rw [heq]
        omega
      have hr_cond2 : r = j ∨ r = n + i := by
        by_contra hnot
        have h1 : ¬ (r ≤ n ∧ r ≠ j) := by
          intro ⟨hrn, hrnj⟩
          apply hznAB
          refine Finset.mem_add.mpr ⟨a + 0 • d, hmemA 0 (by omega) (by omega),
            b + r • d, hmemB r (by omega) hrnj, ?_⟩
          simp only [zero_smul, add_zero]
          abel
        have h2 : ¬ (n ≤ r ∧ r ≠ n + i) := by
          intro ⟨hnr, hrnni⟩
          apply hznAB
          refine Finset.mem_add.mpr ⟨a + (r - n) • d, hmemA (r - n) (by omega) (by omega),
            b + n • d, hmemB n (by omega) (by omega), ?_⟩
          have heq : (r - n) • d + n • d = r • d := by
            rw [← add_nsmul, show r - n + n = r by omega]
          calc
            a + (r - n) • d + (b + n • d) = a + b + ((r - n) • d + n • d) := by abel
            _ = a + b + r • d := by rw [heq]
        omega
      rcases hr_cond1 with hri | hrmj <;> rcases hr_cond2 with hrj | hrni
      · have hi1 : i = 1 := by
          by_contra hi2
          apply hznAB
          refine Finset.mem_add.mpr ⟨a + 1 • d, hmemA 1 (by omega) (by omega),
            b + (i - 1) • d, hmemB (i - 1) (by omega) (by omega), ?_⟩
          have heq : 1 • d + (i - 1) • d = i • d := by
            rw [← add_nsmul, show 1 + (i - 1) = i by omega]
          calc
            a + 1 • d + (b + (i - 1) • d) = a + b + (1 • d + (i - 1) • d) := by abel
            _ = a + b + i • d := by rw [heq]
            _ = a + b + r • d := by rw [hri]
        have hj1 : j = 1 := by omega
        subst hi1 hj1
        exact ⟨a, b, d, hd, by simpa using hAeq, by simpa using hBeq⟩
      · omega
      · omega
      · have him1 : i = m - 1 := by
          by_contra him2
          apply hznAB
          refine Finset.mem_add.mpr ⟨a + (m - 1) • d, hmemA (m - 1) (by omega) (by omega),
            b + (j + 1) • d, hmemB (j + 1) (by omega) (by omega), ?_⟩
          have heq : (m - 1) • d + (j + 1) • d = (m + j) • d := by
            rw [← add_nsmul, show m - 1 + (j + 1) = m + j by omega]
          calc
            a + (m - 1) • d + (b + (j + 1) • d) = a + b + ((m - 1) • d + (j + 1) • d) := by abel
            _ = a + b + (m + j) • d := by rw [heq]
            _ = a + b + r • d := by rw [hrmj]
        have hjn1 : j = n - 1 := by omega
        subst him1 hjn1
        refine ⟨a + m • d, b + n • d, -d, neg_ne_zero.mpr hd, ?_, ?_⟩
        · rw [hAeq, addArithProg_reverse a d m]
          congr 1
          have hsum : (m - 1) • d + 1 • d = m • d := by
            rw [← add_nsmul, show m - 1 + 1 = m by omega]
          calc
            a + (m - 1) • d = a + (m • d - 1 • d) := by rw [← hsum, add_sub_cancel_right]
            _ = a + m • d + (-d) := by rw [add_assoc, one_nsmul, sub_eq_add_neg]
        · rw [hBeq, addArithProg_reverse b d n]
          congr 1
          have hsum : (n - 1) • d + 1 • d = n • d := by
            rw [← add_nsmul, show n - 1 + 1 = n by omega]
          calc
            b + (n - 1) • d = b + (n • d - 1 • d) := by rw [← hsum, add_sub_cancel_right]
            _ = b + n • d + (-d) := by rw [add_assoc, one_nsmul, sub_eq_add_neg]

/-- **Freiman's `r = 0` inverse theorem with relaxed bound `|A| ≤ (p - 1) / 2`**
(`main.tex:86`): if `|A| ≥ 2`, `|A| ≤ (p - 1) / 2`, and `|A + A| = 2|A| - 1`, then `A` is a
`d`-progression for some `d ≠ 0`. -/
theorem freiman_r_zero_relaxed {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hA2 : 2 ≤ #A) (hAle : #A ≤ (p - 1) / 2)
    (hAA : #(A + A) = 2 * #A - 1) :
    ∃ d : ZMod p, d ≠ 0 ∧ A.IsArithProgWith d := by
  have h2le : 2 * #A ≤ p - 1 := by omega
  obtain ⟨d, hd, hAd, _⟩ := theorem_2_vosper hp hA2 hA2 (by omega) (by omega)
  exact ⟨d, hd, hAd⟩

/-- **Freiman's `r = 1` inverse theorem with relaxed bound `|A| ≤ (p - 5) / 2`**
(`main.tex:86`): if `|A| ≥ 4`, `|A| ≤ (p - 5) / 2`, and `|A + A| = 2|A|`, then `A` is an almost
`d`-progression (in particular, contained in a `d`-progression of size `|A| + 1`) for some
`d ≠ 0`.

Note: the paper cites `|A| ≥ 4` implicitly via Theorem 3's hypothesis `7 ≤ |A + A| = 2|A|`; for
`|A| = 3`, `{0, 1, 4} ⊆ ZMod 13` satisfies `|A| ≤ (13 - 5)/2` and `|A + A| = 6 = 2|A|` while
failing to be an almost-progression (Freiman's Theorem 4 requires `|A| ≥ 8` for `r = 1`). -/
theorem freiman_r_one_relaxed {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hA4 : 4 ≤ #A) (hAle : #A ≤ (p - 5) / 2)
    (hAA : #(A + A) = 2 * #A) :
    ∃ d : ZMod p, d ≠ 0 ∧ IsAlmostArithProgWith A d := by
  have h2le : 2 * #A ≤ p - 5 := by omega
  obtain ⟨d, hAd, _⟩ :=
    theorem_3 hp (A := A) (B := A) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨d, ne_zero_of_isAlmostArithProgWith_of_two_le_card (by omega) hAd, hAd⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Unconditional non-vacuity witness for `theorem_3` and the second branch of
`theorem_3_explicit_structure`: in `ZMod 11`, `A = {0, 2, 3, 4}` and `B = {0, 2, 3}` satisfy all
hypotheses of Theorem 3 (`|A| = 4`, `|B| = 3`, `|A + B| = 7 = 11 - 4`), and are non-progression
almost `1`-progressions. -/
example :
    ∃ (p : ℕ) (_ : p.Prime) (A B : Finset (ZMod p)),
      3 ≤ #A ∧ 3 ≤ #B ∧ 7 ≤ #(A + B) ∧ #(A + B) = #A + #B ∧ #A + #B ≤ p - 4 ∧
      (∀ d : ZMod p, ¬ A.IsArithProgWith d) ∧
      (∀ d : ZMod p, ¬ B.IsArithProgWith d) ∧
      (∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d) := by
  refine ⟨11, by decide, {0, 2, 3, 4}, {0, 2, 3},
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ⟨1, ?_, ?_⟩⟩
  · intro d hd
    have hd0 : d ≠ 0 := ne_zero_of_isArithProgWith_of_two_le_card (by decide) hd
    obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff (by decide : Nat.Prime 11) hd0).mp hd
    rw [show #({0, 2, 3, 4} : Finset (ZMod 11)) = 4 by decide] at ha
    have hne : ∀ a d : ZMod 11, d ≠ 0 →
        ({0, 2, 3, 4} : Finset (ZMod 11)) ≠ Finset.addArithProg a d 4 := by decide
    exact hne a d hd0 ha
  · intro d hd
    have hd0 : d ≠ 0 := ne_zero_of_isArithProgWith_of_two_le_card (by decide) hd
    obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff (by decide : Nat.Prime 11) hd0).mp hd
    rw [show #({0, 2, 3} : Finset (ZMod 11)) = 3 by decide] at ha
    have hne : ∀ a d : ZMod 11, d ≠ 0 →
        ({0, 2, 3} : Finset (ZMod 11)) ≠ Finset.addArithProg a d 3 := by decide
    exact hne a d hd0 ha
  · refine Or.inr ⟨{0, 1, 2, 3, 4}, ?_, 1, by decide, by decide⟩
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    exact ⟨0, 5, by decide⟩
  · refine Or.inr ⟨{0, 1, 2, 3}, ?_, 1, by decide, by decide⟩
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    exact ⟨0, 4, by decide⟩

/-- Non-vacuity witness for `theorem_5` (`main.tex:159-163`): in `ZMod 13`, `A = {0, 1, 5, 6}`
and `B = {0, 1}` satisfy `|A + B| = 6 = |A| + |B| ≤ 13 - 4`, while `A` is a double
`1`-progression that is not an almost-progression. -/
example :
    ∃ (p : ℕ) (_ : p.Prime) (A B : Finset (ZMod p)),
      A.Nonempty ∧ 2 ≤ #B ∧ #(A + B) = #A + #B ∧ #A + #B ≤ p - 4 ∧
      ¬ IsAlmostArithProg A := by
  refine ⟨13, by decide, {0, 1, 5, 6}, {0, 1}, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨d, hd⟩
  have hd0 : d ≠ 0 := ne_zero_of_isAlmostArithProgWith_of_two_le_card (by decide) hd
  obtain ⟨a, i, hi, ha⟩ :=
    (isAlmostArithProgWith_iff_exists_erase (by decide : Nat.Prime 13) (by decide) hd0).mp hd
  rw [show #({0, 1, 5, 6} : Finset (ZMod 13)) = 4 by decide] at hi ha
  have hne : ∀ a d : ZMod 13, d ≠ 0 → ∀ i < 5,
      ({0, 1, 5, 6} : Finset (ZMod 13)) ≠ (Finset.addArithProg a d 5).erase (a + i • d) := by
    decide
  exact hne a d hd0 i hi ha

/-- Non-vacuity witness for `freiman_r_zero_relaxed` and `freiman_r_one_relaxed` (`main.tex:86`):
`{0, 2, 4} ⊆ ZMod 7` (`r = 0`) and `{0, 2, 3, 4} ⊆ ZMod 13` (`r = 1`). -/
example :
    (∃ (p : ℕ) (_ : p.Prime) (A : Finset (ZMod p)),
      2 ≤ #A ∧ #A ≤ (p - 1) / 2 ∧ #(A + A) = 2 * #A - 1) ∧
    (∃ (p : ℕ) (_ : p.Prime) (A : Finset (ZMod p)),
      4 ≤ #A ∧ #A ≤ (p - 5) / 2 ∧ #(A + A) = 2 * #A) :=
  ⟨⟨7, by decide, {0, 2, 4}, by decide, by decide, by decide⟩,
   ⟨13, by decide, {0, 2, 3, 4}, by decide, by decide, by decide⟩⟩

/-- Counterexample showing sharpness of `4 ≤ #A` in `freiman_r_one_relaxed` (`main.tex:86`):
in `ZMod 13`, `A = {0, 1, 4}` satisfies `|A| = 3 ≤ (13 - 5) / 2` and `|A + A| = 6 = 2|A|`,
yet `A` is not an almost-progression (hence not contained in a progression of size `4`). -/
theorem freiman_r_one_counterexample_card_three :
    ∃ (p : ℕ) (_ : p.Prime) (A : Finset (ZMod p)),
      3 ≤ #A ∧ #A ≤ (p - 5) / 2 ∧ #(A + A) = 2 * #A ∧ ¬ IsAlmostArithProg A := by
  refine ⟨13, by decide, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
  rintro ⟨d, hd⟩
  have hd0 : d ≠ 0 := ne_zero_of_isAlmostArithProgWith_of_two_le_card (by decide) hd
  obtain ⟨a, i, hi, ha⟩ :=
    (isAlmostArithProgWith_iff_exists_erase (by decide : Nat.Prime 13) (by decide) hd0).mp hd
  rw [show #({0, 1, 4} : Finset (ZMod 13)) = 3 by decide] at hi ha
  have hne : ∀ a d : ZMod 13, d ≠ 0 → ∀ i < 4,
      ({0, 1, 4} : Finset (ZMod 13)) ≠ (Finset.addArithProg a d 4).erase (a + i • d) := by
    decide
  exact hne a d hd0 i hi ha

end

end Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000
