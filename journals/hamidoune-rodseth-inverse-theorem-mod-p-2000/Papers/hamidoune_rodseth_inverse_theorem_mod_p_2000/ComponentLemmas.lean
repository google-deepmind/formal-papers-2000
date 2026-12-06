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
public import PaperLib.Combinatorics.Additive.Vosper
public import Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sections 1–4: Preliminaries, Theorem 5, and Component Lemmas 4–7

This module recalls Cauchy–Davenport (`theorem_1_cauchy_davenport`, `main.tex:36`) and Vosper's
theorem (`theorem_2_vosper`, `main.tex:44-48`), and formalizes Lemmas 1–3 (`main.tex:113-141`),
Theorem 5 (`main.tex:156-228`), and Lemmas 4–7 (`main.tex:231-424`) of Hamidoune and Rødseth
(2000).
-/

namespace Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000

public section

open Finset
open scoped Pointwise

/-! ### Section 1–2: Cauchy–Davenport, Vosper, and Lemmas 1–3 -/

/-- **Theorem 1 (Cauchy–Davenport)** (`main.tex:36`): for `p` prime and nonempty
`A, B ⊆ ZMod p`, `|A + B| ≥ min(p, |A| + |B| - 1)`. -/
theorem theorem_1_cauchy_davenport {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (#A + #B - 1) ≤ #(A + B) :=
  ZMod.cauchy_davenport hp hA hB

/-- **Theorem 2 (Vosper)** (`main.tex:44-48`): for `p` prime and `A, B ⊆ ZMod p` with
`|A|, |B| ≥ 2` and `|A + B| = |A| + |B| - 1 ≤ p - 2`, `A` and `B` are arithmetic progressions
with the same difference. -/
theorem theorem_2_vosper {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hAB_top : #(A + B) ≤ p - 2) (hAB_eq : #(A + B) = #A + #B - 1) :
    ∃ d : ZMod p, d ≠ 0 ∧ A.IsArithProgWith d ∧ B.IsArithProgWith d :=
  ZMod.vosper hp hA hB hAB_top hAB_eq.le

private lemma zero_one_two_eq_addArithProg {p : ℕ} :
    ({0, 1, 2} : Finset (ZMod p)) = Finset.addArithProg 0 1 3 := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_addArithProg, nsmul_eq_mul,
    mul_one, zero_add]
  refine ⟨?_, fun ⟨i, hi, heq⟩ ↦ by
    subst heq; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨1, by omega, by simp⟩
  · exact ⟨2, by omega, by simp⟩

private lemma card_image_add_vadd {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) (A B : Finset G) (c : H) :
    #(A.image e + (c +ᵥ B.image e)) = #(A + B) := by
  have h1 : A.image e + (c +ᵥ B.image e) = c +ᵥ (A + B).image e := by
    ext x
    simp only [Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨_, h1', _, h2', rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp h2'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨e (a + b), ⟨a + b, Finset.add_mem_add ha hb, rfl⟩,
        by simp only [map_add, vadd_eq_add]; abel⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      refine Finset.mem_add.mpr ⟨e a, Finset.mem_image_of_mem e ha, c + e b,
        Finset.mem_vadd_finset.mpr ⟨e b, Finset.mem_image_of_mem e hb, rfl⟩, ?_⟩
      simp only [map_add]; abel
  rw [h1, Finset.card_vadd_finset, Finset.card_image_of_injective _ e.injective]

/-- **Lemma 1** (`main.tex:113-117`): let `|B| ≥ 3`, `|A + B| ≤ |A| + |B| ≤ p - 1`, and suppose
`B` is a `d`-progression. Then `A` is an almost `d`-progression. -/
theorem lemma_1 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hAne : A.Nonempty) (hB3 : 3 ≤ #B)
    (hAB : #(A + B) ≤ #A + #B) (hsum : #A + #B ≤ p - 1)
    {d : ZMod p} (hBap : B.IsArithProgWith d) :
    IsAlmostArithProgWith A d := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : d ≠ 0 := ne_zero_of_isArithProgWith_of_two_le_card (by omega) hBap
  let e := ZMod.mulLeftAddEquiv hp hd
  have he1 : e.symm d = 1 := by simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd]
  set A₁ := A.image e.symm; set B₁ := B.image e.symm
  have hA1ne : A₁.Nonempty := hAne.image e.symm
  have hA1_card : #A₁ = #A := Finset.card_image_of_injective A e.symm.injective
  have hB1_card : #B₁ = #B := Finset.card_image_of_injective B e.symm.injective
  have hB1_ap : B₁.IsArithProgWith 1 := by
    rw [← he1]; exact (isArithProgWith_image_addEquiv_iff e.symm).mpr hBap
  obtain ⟨b, hb⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hB1_ap
  set B₂ := (-b) +ᵥ B₁
  have hB2_eq : B₂ = Finset.addArithProg 0 1 #B := by
    dsimp [B₂]; rw [hb, Finset.vadd_addArithProg, neg_add_cancel, hB1_card]
  set B' := Finset.addArithProg (0 : ZMod p) 1 (#B - 2)
  have hB'_card : #B' = #B - 2 := ZMod.card_addArithProg_of_le hp 0 one_ne_zero (by omega)
  have hB'_ne : B'.Nonempty := Finset.addArithProg_nonempty.mpr (by omega)
  have hB2_decomp : B₂ = ({0, 1, 2} : Finset (ZMod p)) + B' := by
    rw [hB2_eq, zero_one_two_eq_addArithProg,
      Finset.addArithProg_add (by omega) (by omega), zero_add, show 3 + (#B - 2) - 1 = #B by omega]
  have hAB1_card : #(A₁ + B₂) = #(A + B) := card_image_add_vadd e.symm A B (-b)
  have hcd := ZMod.cauchy_davenport hp ((Finset.insert_nonempty 0 {1, 2}).add hA1ne) hB'_ne
  have hsum_eq : ({0, 1, 2} : Finset (ZMod p)) + A₁ + B' = A₁ + B₂ := by
    rw [hB2_decomp, add_comm ({0, 1, 2} : Finset (ZMod p)) A₁, add_assoc]
  rw [hsum_eq, hAB1_card, hB'_card] at hcd
  have h012_le : #(({0, 1, 2} : Finset (ZMod p)) + A₁) ≤ #A₁ + 3 := by
    have := hp.two_le
    rcases min_le_iff.mp (hcd.trans (by omega : #(A + B) ≤ p - 1)) with h | h <;> omega
  have hA1_almost : IsAlmostArithProgWith A₁ 1 := (observation_IV hp (by omega)).mp h012_le
  rw [← he1] at hA1_almost; exact (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hA1_almost

/-- **Lemma 2** (`main.tex:127-131`): let `|B| ≥ 2`, `|A + B| ≤ |A| + |B| ≤ p - 1`, and suppose
`B` is a `d`-progression. Then `A` is a double `d`-progression. -/
theorem lemma_2 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hAne : A.Nonempty) (hB2 : 2 ≤ #B)
    (hAB : #(A + B) ≤ #A + #B) (hsum : #A + #B ≤ p - 1)
    {d : ZMod p} (hBap : B.IsArithProgWith d) :
    IsDoubleArithProgWith A d := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hB3 : 3 ≤ #B
  · exact isDoubleArithProgWith_of_isAlmostArithProgWith hp (lemma_1 hp hAne hB3 hAB hsum hBap)
  · have hd : d ≠ 0 := ne_zero_of_isArithProgWith_of_two_le_card hB2 hBap
    let e := ZMod.mulLeftAddEquiv hp hd
    have he1 : e.symm d = 1 := by simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd]
    set A₁ := A.image e.symm; set B₁ := B.image e.symm
    have hA1_card : #A₁ = #A := Finset.card_image_of_injective A e.symm.injective
    have hB1_card : #B₁ = 2 := by rw [Finset.card_image_of_injective B e.symm.injective]; omega
    have hB1_ap : B₁.IsArithProgWith 1 := by
      rw [← he1]; exact (isArithProgWith_image_addEquiv_iff e.symm).mpr hBap
    obtain ⟨b, hb⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hB1_ap
    set B₂ := (-b) +ᵥ B₁
    have hB2_eq : B₂ = ({0, 1} : Finset (ZMod p)) := by
      dsimp [B₂]
      rw [hb, hB1_card, Finset.vadd_addArithProg, neg_add_cancel, Finset.addArithProg_two, zero_add]
    have hAB1_card : #(A₁ + B₂) = #(A + B) := card_image_add_vadd e.symm A B (-b)
    rw [hB2_eq, add_comm A₁ ({0, 1} : Finset (ZMod p))] at hAB1_card
    have hA1_dbl : IsDoubleArithProgWith A₁ 1 := (observation_II hp A₁).mp (by omega)
    rw [← he1] at hA1_dbl; exact (isDoubleArithProgWith_image_addEquiv_iff e.symm).mp hA1_dbl

/-- **Lemma 3** (`main.tex:137-141`): suppose `A + B` is a `d`-progression such that
`|A + B| ≤ |A| + |B| ≤ p - 3`. Then `A` is an almost `d`-progression. -/
theorem lemma_3 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB_le : #(A + B) ≤ #A + #B) (hsum : #A + #B ≤ p - 3)
    {d : ZMod p} (hABap : (A + B).IsArithProgWith d) :
    IsAlmostArithProgWith A d := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hd : d = 0
  · subst hd
    have hcard1 : #(A + B) ≤ 1 := card_le_one_of_isArithProgWith_zero hABap
    obtain ⟨b, hb⟩ := hBne
    have hA_le_AB : #A ≤ #(A + B) := by
      have hsub : b +ᵥ A ⊆ A + B := fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hx
        simpa [vadd_eq_add, add_comm] using Finset.add_mem_add ha hb
      calc #A = #(b +ᵥ A) := (Finset.card_vadd_finset b A).symm
        _ ≤ #(A + B) := Finset.card_le_card hsub
    have hA1 : #A = 1 := by have := Finset.one_le_card.mpr hAne; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
    rw [ha]; exact isAlmostArithProgWith_singleton a 0
  · let e := ZMod.mulLeftAddEquiv hp hd
    have he1 : e.symm d = 1 := by simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd]
    set A₁ := A.image e.symm; set B₁ := B.image e.symm
    have hA1_card : #A₁ = #A := Finset.card_image_of_injective A e.symm.injective
    have hB1_card : #B₁ = #B := Finset.card_image_of_injective B e.symm.injective
    have hB1_ne : B₁.Nonempty := hBne.image e.symm
    have hAB1_eq : A₁ + B₁ = (A + B).image e.symm := (Finset.image_add e.symm).symm
    have hAB1_card : #(A₁ + B₁) = #(A + B) := by
      rw [hAB1_eq, Finset.card_image_of_injective _ e.symm.injective]
    have hAB1_ap : (A₁ + B₁).IsArithProgWith 1 := by
      rw [hAB1_eq, ← he1]; exact (isArithProgWith_image_addEquiv_iff e.symm).mpr hABap
    have hp5 : 5 ≤ p := by
      have := Finset.one_le_card.mpr hAne; have := Finset.one_le_card.mpr hBne; omega
    have hobs3 : #(({0, 1, 2} : Finset (ZMod p)) + (A₁ + B₁)) ≤ #(A₁ + B₁) + 2 :=
      (observation_III hp (by omega)).mpr hAB1_ap
    have hB1_pos : 1 ≤ #B₁ := Finset.one_le_card.mpr hB1_ne
    have hA1_ne : A₁.Nonempty := hAne.image e.symm
    have hcd := ZMod.cauchy_davenport hp ((Finset.insert_nonempty 0 {1, 2}).add hA1_ne) hB1_ne
    rw [← add_assoc] at hobs3
    have h012_le : #(({0, 1, 2} : Finset (ZMod p)) + A₁) ≤ #A₁ + 3 := by
      rcases min_le_iff.mp (hcd.trans (by omega : #(({0, 1, 2} : Finset (ZMod p)) + A₁ + B₁) ≤
        p - 1)) with h | h <;> omega
    have hA1_almost : IsAlmostArithProgWith A₁ 1 := (observation_IV hp (by omega)).mp h012_le
    rw [← he1] at hA1_almost; exact (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hA1_almost

/-! ### Section 3: Theorem 5 (Double-Progression Inverse Theorem) -/

private lemma isDoubleArithProg_of_card_le_two {p : ℕ} {A : Finset (ZMod p)} (hA : #A ≤ 2) :
    IsDoubleArithProg A := by
  rcases Nat.lt_trichotomy #A 1 with h0 | h1 | hgt
  · have he : A = ∅ := Finset.card_eq_zero.mp (by omega); subst he
    exact ⟨1, isDoubleArithProgWith_of_isArithProgWith (Finset.isArithProgWith_empty 1)⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨1, isDoubleArithProgWith_of_isArithProgWith (Finset.isArithProgWith_singleton a 1)⟩
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp (by omega : #A = 2)
    exact ⟨y - x, isDoubleArithProgWith_of_isArithProgWith (Finset.isArithProgWith_pair x y)⟩

private lemma theorem_5_aux {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ A B : Finset (ZMod p), #B = n → 2 ≤ #B → A.Nonempty →
      #(A + B) = #A + #B → #A + #B ≤ p - 4 → IsDoubleArithProg A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hBn hB2 hAne hAB_eq hsum
    by_contra hnot
    have hA3 : 3 ≤ #A := by
      by_contra hlt; exact hnot (isDoubleArithProg_of_card_le_two (by omega))
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < #B)
    set B₀ := (-b₀) +ᵥ B
    have h0B0 : (0 : ZMod p) ∈ B₀ := Finset.mem_vadd_finset.mpr ⟨b₀, hb₀, by simp⟩
    have hB0_card : #B₀ = #B := Finset.card_vadd_finset (-b₀) B
    have hAB0_eq : A + B₀ = (-b₀) +ᵥ (A + B) := by
      ext z; simp only [B₀, Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨a, ha, y, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨a, ha, -b₀ + b, ⟨b, hb, rfl⟩, by abel⟩
    have hAB0_card : #(A + B₀) = #A + #B₀ := by
      rw [hAB0_eq, Finset.card_vadd_finset, hAB_eq, hB0_card]
    have hB0_2 : 2 ≤ #B₀ := by omega
    have hB0_ne : B₀.Nonempty := ⟨0, h0B0⟩
    have hsub_2B0 : A + B₀ ⊆ A + (B₀ + B₀) := fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      exact Finset.add_mem_add ha (by simpa only [add_zero] using Finset.add_mem_add hb h0B0)
    have hcd_2B0 := ZMod.cauchy_davenport hp (hAne.add hB0_ne) hB0_ne
    have hassoc : A + (B₀ + B₀) = A + B₀ + B₀ := (add_assoc A B₀ B₀).symm
    have h2B0_gt : #(A + B₀) < #(A + (B₀ + B₀)) := by
      rw [hassoc]; have : min p (#(A + B₀) + #B₀ - 1) ≥ #(A + B₀) + 1 := by omega
      omega
    set X := (A + (B₀ + B₀)) \ (A + B₀)
    have hX_ne : X.Nonempty := by
      by_contra hXe
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hXe
      have := Finset.card_le_card hXe; omega
    have hB_not_ap : ∀ d : ZMod p, ¬ B₀.IsArithProgWith d := fun d hBap ↦
      hnot ⟨d, lemma_2 hp hAne hB0_2 hAB0_card.le (by omega) hBap⟩
    have hBx_eq : ∀ x ∈ X, B₀.filter (fun b ↦ x - b ∈ A + B₀) = B₀.erase 0 := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx2B, hxnB⟩
      set BxStar := B₀.filter (fun b ↦ x - b ∈ A + B₀)
      set Bx := B₀ \ BxStar
      have h0Bx : (0 : ZMod p) ∈ Bx := by
        rw [Finset.mem_sdiff, Finset.mem_filter]; exact ⟨h0B0, fun h ↦ hxnB (by simpa using h.2)⟩
      have hBxStar_ne : BxStar.Nonempty := by
        rw [hassoc, Finset.mem_add] at hx2B
        obtain ⟨c, hc, b, hb, rfl⟩ := hx2B
        exact ⟨b, Finset.mem_filter.mpr ⟨hb, by simpa [add_sub_cancel_right] using hc⟩⟩
      have hBx_sub : Bx ⊆ B₀ := Finset.sdiff_subset
      have hBxStar_sub : BxStar ⊆ B₀ := Finset.filter_subset _ _
      have hcard_split : #Bx + #BxStar = #B₀ := by
        dsimp [Bx]; rw [Finset.card_sdiff_of_subset hBxStar_sub]
        have := Finset.card_le_card hBxStar_sub; omega
      have hBx_lt : #Bx < #B₀ := by have := Finset.card_pos.mpr hBxStar_ne; omega
      have hright_sub : BxStar.image (fun b ↦ x - b) ⊆ A + B₀ := fun z hz ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hb).2
      have hdisj : Disjoint (A + Bx) (BxStar.image (fun b ↦ x - b)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨a, ha, b₁, hb1, rfl⟩ := Finset.mem_add.mp hz1
        obtain ⟨b₂, hb2, heq⟩ := Finset.mem_image.mp hz2
        have hmem_b1 : x - b₁ ∈ A + B₀ := by
          have : x - b₁ = a + b₂ := by
            have := eq_add_of_sub_eq heq; calc x - b₁ = (a + b₁ + b₂) - b₁ := by rw [← heq]; ring
              _ = a + b₂ := by ring
          rw [this]; exact Finset.add_mem_add ha (hBxStar_sub hb2)
        exact (Finset.mem_sdiff.mp hb1).2 (Finset.mem_filter.mpr ⟨hBx_sub hb1, hmem_b1⟩)
      have hright_card : #(BxStar.image (fun b ↦ x - b)) = #BxStar :=
        Finset.card_image_of_injective BxStar fun u v huv ↦ sub_right_inj.mp huv
      have hABx_le : #(A + Bx) ≤ #A + #Bx := by
        have hcard := Finset.card_le_card
          (Finset.union_subset (Finset.add_subset_add_left hBx_sub) hright_sub)
        rw [Finset.card_union_of_disjoint hdisj, hright_card] at hcard; omega
      have hBx_ne : Bx.Nonempty := ⟨0, h0Bx⟩
      have hcd_Bx := ZMod.cauchy_davenport hp hAne hBx_ne
      rw [min_eq_right (by omega : #A + #Bx - 1 ≤ p)] at hcd_Bx
      have hBx_lt2 : #Bx < 2 := by
        by_contra hBx2
        rcases eq_or_lt_of_le hABx_le with heq | hlt
        · exact hnot (ih #Bx (by omega) A Bx rfl (by omega) hAne heq (by omega))
        · obtain ⟨d, _, hAap, _⟩ := theorem_2_vosper hp (by omega) (by omega)
            (by omega) (by omega : #(A + Bx) = #A + #Bx - 1)
          exact hnot ⟨d, isDoubleArithProgWith_of_isArithProgWith hAap⟩
      have hBx_eq_zero : Bx = {0} := by
        have h1 : #Bx = 1 := by have := Finset.one_le_card.mpr hBx_ne; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hy0 : y = 0 := (Finset.mem_singleton.mp (hy ▸ h0Bx)).symm
        simpa [hy0] using hy
      ext b; rw [Finset.mem_erase]; constructor
      · intro hb; refine ⟨?_, hBxStar_sub hb⟩; rintro rfl
        exact (Finset.mem_sdiff.mp h0Bx).2 hb
      · rintro ⟨hbne, hbB0⟩; by_contra hnot_star
        have hbBx : b ∈ Bx := Finset.mem_sdiff.mpr ⟨hbB0, hnot_star⟩
        rw [hBx_eq_zero, Finset.mem_singleton] at hbBx; exact hbne hbBx
    set B' := B₀.erase 0
    have hB'_card : #B' = #B₀ - 1 := Finset.card_erase_of_mem h0B0
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
    have hXB'_sub : X - B' ⊆ A + B₀ := fun z hz ↦ by
      obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_sub.mp hz
      rw [← hBx_eq x hx] at hb; exact (Finset.mem_filter.mp hb).2
    have hdisj_AXB : Disjoint A (X - B') := by
      rw [Finset.disjoint_left]; intro a ha hmem
      obtain ⟨x, hx, b, hb, heq⟩ := Finset.mem_sub.mp hmem
      exact (Finset.mem_sdiff.mp hx).2
        ((eq_add_of_sub_eq heq) ▸ Finset.add_mem_add ha (Finset.erase_subset 0 B₀ hb))
    have hXB'_card_le : #A + #(X - B') ≤ #(A + B₀) := by
      have hc := Finset.card_le_card (Finset.union_subset
        (fun a ha ↦ by simpa only [add_zero] using Finset.add_mem_add ha h0B0) hXB'_sub)
      rwa [Finset.card_union_of_disjoint hdisj_AXB] at hc
    have hcd_XB' := ZMod.cauchy_davenport hp hX_ne hB'_ne.neg
    rw [Finset.card_neg, ← sub_eq_add_neg X B'] at hcd_XB'
    have hX_le2 : #X ≤ 2 := by
      rcases min_le_iff.mp (hcd_XB'.trans (by omega : #(X - B') ≤ #B₀)) with h | h <;> omega
    have h2B0_card : #(A + (B₀ + B₀)) = #(A + B₀) + #X := by
      have hcard := Finset.card_sdiff_of_subset hsub_2B0
      have hle := Finset.card_le_card hsub_2B0
      change #X = #(A + (B₀ + B₀)) - #(A + B₀) at hcard; omega
    have h2B0_top : #(A + B₀ + B₀) ≤ p - 2 := by rw [← hassoc, h2B0_card]; omega
    have h2B0_ge : #(A + B₀) + #B₀ ≤ #(A + B₀ + B₀) := by
      rw [min_eq_right (by omega : #(A + B₀) + #B₀ - 1 ≤ p)] at hcd_2B0
      by_contra hlt
      obtain ⟨d, _, _, hB0_ap⟩ := theorem_2_vosper hp (by omega) hB0_2 h2B0_top
        (by omega : #(A + B₀ + B₀) = #(A + B₀) + #B₀ - 1)
      exact hB_not_ap d hB0_ap
    have hB0_eq2 : #B₀ = 2 := by rw [← hassoc, h2B0_card] at h2B0_ge; omega
    obtain ⟨x, y, _, hB0_pair⟩ := Finset.card_eq_two.mp hB0_eq2
    exact hB_not_ap (y - x) (hB0_pair ▸ Finset.isArithProgWith_pair x y)

/-- **Theorem 5** (`main.tex:159-163`): suppose `A, B ⊆ ZMod p` (`p` prime) are nonempty with
`|B| ≥ 2` and `|A + B| = |A| + |B| ≤ p - 4`. Then `A` is a double-progression. -/
theorem theorem_5 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hAne : A.Nonempty) (hB2 : 2 ≤ #B)
    (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4) :
    IsDoubleArithProg A :=
  theorem_5_aux hp #B A B rfl hB2 hAne hAB hsum

/-! ### Section 4: Helper lemmas for `1`-progressions and `1`-components -/

/-- Any `1`-progression `Y` of length `2 ≤ #Y ≤ p` factors as `{0, 1} + Y'` with `#Y' = #Y - 1`. -/
lemma arithProg_one_eq_pair_add {p : ℕ} (hp : p.Prime)
    {Y : Finset (ZMod p)} (hYap : Y.IsArithProgWith 1) (hY2 : 2 ≤ #Y) :
    ∃ Y' : Finset (ZMod p), Y'.IsArithProgWith 1 ∧ #Y' = #Y - 1 ∧
      Y' ⊆ Y ∧ Y = ({0, 1} : Finset (ZMod p)) + Y' := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hYap
  set k := #Y; change Y = Finset.addArithProg a 1 k at ha
  refine ⟨Finset.addArithProg a 1 (k - 1),
    (Finset.isArithProgWith_iff_exists_addArithProg).mpr ⟨a, k - 1, rfl⟩,
    ZMod.card_addArithProg_of_le hp a one_ne_zero
      (by have := Finset.card_le_univ Y; rw [ZMod.card] at this; omega),
    fun x hx ↦ ?_, ?_⟩
  · rw [ha]; obtain ⟨i, hi, rfl⟩ := Finset.mem_addArithProg.mp hx
    exact Finset.mem_addArithProg.mpr ⟨i, by omega, rfl⟩
  · have h01 : ({0, 1} : Finset (ZMod p)) = Finset.addArithProg 0 1 2 := by
      simpa using (Finset.addArithProg_two (0 : ZMod p) 1).symm
    rw [ha, h01, Finset.addArithProg_add (by omega) (by omega), zero_add,
      show 2 + (k - 1) - 1 = k by omega]

private lemma card_eq_three_elim {α : Type*} [DecidableEq α] {S : Finset α} (hS : #S = 3) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hx]; omega : #(S.erase x) = 2)
  have hxy : x ≠ y := fun h ↦
    (Finset.mem_erase.mp (hyz_eq ▸ Finset.mem_insert_self y {z})).1 h.symm
  have hxz : x ≠ z := fun h ↦
    (Finset.mem_erase.mp (hyz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))).1 h.symm
  exact ⟨x, y, z, hxy, hxz, hyz, by rw [← Finset.insert_erase hx, hyz_eq]⟩

private lemma triple_ne_and_sum {α : Type*} [DecidableEq α] {S : Finset α} {x y z : α}
    (hS : S = {x, y, z}) (hc : #S = 3) (f : α → ℕ) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∑ a ∈ S, f a = f x + f y + f z := by
  have h12 : x ≠ y := by
    rintro rfl
    have heq : ({x, x, z} : Finset α) = {x, z} := by ext a; simp
    have h2 : #{x, z} ≤ 2 := Finset.card_le_two
    rw [hS, heq] at hc; omega
  have h13 : x ≠ z := by
    rintro rfl
    have heq : ({x, y, x} : Finset α) = {x, y} := by ext a; simp [or_comm]
    have h2 : #{x, y} ≤ 2 := Finset.card_le_two
    rw [hS, heq] at hc; omega
  have h23 : y ≠ z := by
    rintro rfl
    have heq : ({x, y, y} : Finset α) = {x, y} := by ext a; simp
    have h2 : #{x, y} ≤ 2 := Finset.card_le_two
    rw [hS, heq] at hc; omega
  refine ⟨h12, h13, h23, ?_⟩
  rw [hS, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]; omega

private lemma dComponent_eq_of_mem {p : ℕ} (hp : p.Prime) [NeZero p]
    {S C Y : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hY : Y ∈ dComponents S d) (hC : C ∈ dComponents S d) (hCS : ∃ z ∈ C, z ∈ Y) :
    Y = C := by
  by_contra hne
  obtain ⟨z, hzC, hzY⟩ := hCS
  exact (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp S hd hY hC hne)) hzY hzC

private lemma dComponents_subset_pair {p : ℕ} (hp : p.Prime) [NeZero p]
    {S C₁ C₂ Y₁ Y₂ : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0) (hSU : S = C₁ ∪ C₂)
    (hY1 : Y₁ ∈ dComponents S d) (h1Y1 : C₁ ⊆ Y₁)
    (hY2 : Y₂ ∈ dComponents S d) (h2Y2 : C₂ ⊆ Y₂) :
    dComponents S d ⊆ {Y₁, Y₂} := by
  intro Y hY
  obtain ⟨z, hz⟩ := (mem_dComponents.mp hY).1
  have hzS := (mem_dComponents.mp hY).2.1 hz
  rw [hSU, Finset.mem_union] at hzS
  rcases hzS with hz1 | hz2
  · rw [dComponent_eq_of_mem hp hd hY hY1 ⟨z, h1Y1 hz1, hz⟩]; simp
  · rw [dComponent_eq_of_mem hp hd hY hY2 ⟨z, h2Y2 hz2, hz⟩]; simp

private lemma dComponents_subset_triple {p : ℕ} (hp : p.Prime) [NeZero p]
    {S C₁ C₂ C₃ Y₁ Y₂ Y₃ : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hSU : S = C₁ ∪ C₂ ∪ C₃)
    (hY1 : Y₁ ∈ dComponents S d) (h1Y1 : C₁ ⊆ Y₁)
    (hY2 : Y₂ ∈ dComponents S d) (h2Y2 : C₂ ⊆ Y₂)
    (hY3 : Y₃ ∈ dComponents S d) (h3Y3 : C₃ ⊆ Y₃) :
    dComponents S d ⊆ {Y₁, Y₂, Y₃} := by
  intro Y hY
  obtain ⟨z, hz⟩ := (mem_dComponents.mp hY).1
  have hzS := (mem_dComponents.mp hY).2.1 hz
  rw [hSU] at hzS
  rcases Finset.mem_union.mp hzS with hz12 | hz3
  · rcases Finset.mem_union.mp hz12 with hz1 | hz2
    · rw [dComponent_eq_of_mem hp hd hY hY1 ⟨z, h1Y1 hz1, hz⟩]; simp
    · rw [dComponent_eq_of_mem hp hd hY hY2 ⟨z, h2Y2 hz2, hz⟩]; simp
  · rw [dComponent_eq_of_mem hp hd hY hY3 ⟨z, h3Y3 hz3, hz⟩]; simp

private lemma components_of_union_three {p : ℕ} (hp : p.Prime) [NeZero p]
    {S C₁ C₂ C₃ : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (h1ne : C₁.Nonempty) (h2ne : C₂.Nonempty) (h3ne : C₃.Nonempty)
    (h1ap : C₁.IsArithProgWith d) (h2ap : C₂.IsArithProgWith d) (h3ap : C₃.IsArithProgWith d)
    (hSU : S = C₁ ∪ C₂ ∪ C₃) (h3comp : 3 ≤ #(dComponents S d)) :
    dComponents S d = {C₁, C₂, C₃} ∧ #(dComponents S d) = 3 ∧
      C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ := by
  obtain ⟨Y₁, ⟨hY1m, hC1Y1⟩, _⟩ := existsUnique_dComponent_of_subset hp hd h1ne
    (hSU ▸ Finset.subset_union_left.trans Finset.subset_union_left) h1ap
  obtain ⟨Y₂, ⟨hY2m, hC2Y2⟩, _⟩ := existsUnique_dComponent_of_subset hp hd h2ne
    (hSU ▸ Finset.subset_union_right.trans Finset.subset_union_left) h2ap
  obtain ⟨Y₃, ⟨hY3m, hC3Y3⟩, _⟩ := existsUnique_dComponent_of_subset hp hd h3ne
    (hSU ▸ Finset.subset_union_right) h3ap
  have hsub := dComponents_subset_triple hp hd hSU hY1m hC1Y1 hY2m hC2Y2 hY3m hC3Y3
  have hcard_le : #(dComponents S d) ≤ 3 := (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le Y₂ {Y₃}; simp only [Finset.card_singleton] at this; omega))
  have hcard3 : #(dComponents S d) = 3 := by omega
  have hsup : {Y₁, Y₂, Y₃} ⊆ dComponents S d := Finset.insert_subset hY1m
    (Finset.insert_subset hY2m (Finset.singleton_subset_iff.mpr hY3m))
  have heq_set : dComponents S d = {Y₁, Y₂, Y₃} :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hsup)
  obtain ⟨h12, h13, h23, _⟩ := triple_ne_and_sum heq_set hcard3 (fun _ ↦ 0)
  have hY1_eq : Y₁ = C₁ := Finset.Subset.antisymm (fun x hx ↦ by
    have hxS := (mem_dComponents.mp hY1m).2.1 hx; rw [hSU] at hxS
    rcases Finset.mem_union.mp hxS with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact hx1
      · exact False.elim ((Finset.disjoint_left.mp
          (pairwiseDisjoint_dComponents hp S hd hY1m hY2m h12)) hx (hC2Y2 hx2))
    · exact False.elim ((Finset.disjoint_left.mp
        (pairwiseDisjoint_dComponents hp S hd hY1m hY3m h13)) hx (hC3Y3 hx3))) hC1Y1
  have hY2_eq : Y₂ = C₂ := Finset.Subset.antisymm (fun x hx ↦ by
    have hxS := (mem_dComponents.mp hY2m).2.1 hx; rw [hSU] at hxS
    rcases Finset.mem_union.mp hxS with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact False.elim ((Finset.disjoint_left.mp
          (pairwiseDisjoint_dComponents hp S hd hY1m hY2m h12)) (hC1Y1 hx1) hx)
      · exact hx2
    · exact False.elim ((Finset.disjoint_left.mp
        (pairwiseDisjoint_dComponents hp S hd hY2m hY3m h23)) hx (hC3Y3 hx3))) hC2Y2
  have hY3_eq : Y₃ = C₃ := Finset.Subset.antisymm (fun x hx ↦ by
    have hxS := (mem_dComponents.mp hY3m).2.1 hx; rw [hSU] at hxS
    rcases Finset.mem_union.mp hxS with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact False.elim ((Finset.disjoint_left.mp
          (pairwiseDisjoint_dComponents hp S hd hY1m hY3m h13)) (hC1Y1 hx1) hx)
      · exact False.elim ((Finset.disjoint_left.mp
          (pairwiseDisjoint_dComponents hp S hd hY2m hY3m h23)) (hC2Y2 hx2) hx)
    · exact hx3) hC3Y3
  rw [← hY1_eq, ← hY2_eq, ← hY3_eq]; exact ⟨heq_set, hcard3, h12, h13, h23⟩

/-! ### Lemma 4 -/

private lemma lemma_4_ordered {p : ℕ} (hp : p.Prime) [NeZero p]
    {A B P Q : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hBne : B.Nonempty)
    (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    (hAap : ∀ d : ZMod p, ¬ A.IsArithProgWith d)
    (_hB3comp : 3 ≤ #(dComponents B 1)) (h01B_ge : #B + 3 ≤ #(({0, 1} : Finset (ZMod p)) + B))
    (hPm : P ∈ dComponents A 1) (hQm : Q ∈ dComponents A 1)
    (hAPQ : A = P ∪ Q) (hPQdisj : Disjoint P Q) (hle_PQ : #P ≤ #Q) :
    IsDoubleArithProgWith B 1 ∨
      (∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d) ∨
      (#A = 3 ∧ ∃ B₁ B₂ B₃ : Finset (ZMod p),
        B₁ ∈ dComponents B 1 ∧ B₂ ∈ dComponents B 1 ∧ B₃ ∈ dComponents B 1 ∧
        dComponents B 1 = {B₁, B₂, B₃} ∧ #(dComponents B 1) = 3 ∧
        ∃ a ∈ A, dComponents (A + B) 1 =
          {a +ᵥ (({0, 1} : Finset (ZMod p)) + B₁),
           a +ᵥ (({0, 1} : Finset (ZMod p)) + B₂),
           a +ᵥ (({0, 1} : Finset (ZMod p)) + B₃)} ∧
          #(dComponents (A + B) 1) = 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have h01B_ne : (({0, 1} : Finset (ZMod p)) + B).Nonempty :=
    (Finset.insert_nonempty 0 {1}).add hBne
  have hP_ne := (mem_dComponents.mp hPm).1; have hQ_ne := (mem_dComponents.mp hQm).1
  have hP_ap := (mem_dComponents.mp hPm).2.2.1; have hQ_ap := (mem_dComponents.mp hQm).2.2.1
  have hA_split : #A = #P + #Q := by rw [hAPQ, Finset.card_union_of_disjoint hPQdisj]
  by_cases hP_2 : 2 ≤ #P
  · obtain ⟨P', _, _, hP'sub, hP'eq⟩ := arithProg_one_eq_pair_add hp hP_ap hP_2
    obtain ⟨Q', _, _, hQ'sub, hQ'eq⟩ := arithProg_one_eq_pair_add hp hQ_ap (by omega)
    set A' := P' ∪ Q'
    have hA'_card : #A' = #A - 2 := by
      dsimp [A']; rw [Finset.card_union_of_disjoint (hPQdisj.mono hP'sub hQ'sub)]; omega
    have hA_eq_pair : A = ({0, 1} : Finset (ZMod p)) + A' := by
      rw [hAPQ, hP'eq, hQ'eq]; exact Finset.add_union.symm
    have hA'_2 : 2 ≤ #A' := by omega
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
    have hcd := ZMod.cauchy_davenport hp hA'_ne h01B_ne
    have hsum_eq : A + B = A' + (({0, 1} : Finset (ZMod p)) + B) := by
      rw [hA_eq_pair, add_comm ({0, 1} : Finset (ZMod p)) A', add_assoc]
    have hmin_eq : #A' + #(({0, 1} : Finset (ZMod p)) + B) - 1 ≤ p - 4 := by
      rw [← hsum_eq, hAB] at hcd
      rcases min_le_iff.mp (hcd.trans hsum) with h | h <;> omega
    rw [min_eq_right (by omega), ← hsum_eq, hAB] at hcd
    obtain ⟨d, _, hA'ap, h01B_ap⟩ :=
      theorem_2_vosper hp (B := ({0, 1} : Finset (ZMod p)) + B) hA'_2 (by omega)
        (by rw [← hsum_eq, hAB]; omega) (by rw [← hsum_eq, hAB]; omega)
    have hAB_ap : (A + B).IsArithProgWith d := hsum_eq ▸ hA'ap.add h01B_ap
    exact Or.inr (Or.inl ⟨d, lemma_3 hp hAne hBne hAB.le (by omega) hAB_ap,
      lemma_3 hp hBne hAne (by rw [add_comm, hAB, add_comm]) (by omega)
        (by rw [add_comm]; exact hAB_ap)⟩)
  · have hP_eq1 : #P = 1 := by have := Finset.one_le_card.mpr hP_ne; omega
    obtain ⟨Q', _, _, hQ'sub, hQ'eq⟩ := arithProg_one_eq_pair_add hp hQ_ap (by omega)
    have hQB_sub : Q + B ⊆ A + B := Finset.add_subset_add_right (hAPQ ▸ Finset.subset_union_right)
    have hQB_eq : Q + B = Q' + (({0, 1} : Finset (ZMod p)) + B) := by
      rw [hQ'eq, add_comm ({0, 1} : Finset (ZMod p)) Q', add_assoc]
    have hcd := ZMod.cauchy_davenport hp (Finset.card_pos.mp (by omega : 0 < #Q')) h01B_ne
    rw [← hQB_eq] at hcd
    have hQB_le : #(Q + B) ≤ #(A + B) := Finset.card_le_card hQB_sub
    have hmin_eq : #Q' + #(({0, 1} : Finset (ZMod p)) + B) - 1 ≤ p - 4 := by
      rcases min_le_iff.mp (hcd.trans (by omega : #(Q + B) ≤ p - 4)) with h | h <;> omega
    have hQB_ge : #A + #B ≤ #(Q + B) := by omega
    have hQB_eq_AB : Q + B = A + B := Finset.eq_of_subset_of_card_le hQB_sub (by omega)
    have hB_comp3 : #(dComponents B 1) = 3 := by
      have h01B_eq : #(({0, 1} : Finset (ZMod p)) + B) = #B + 3 := by omega
      rw [observation_V hp (by omega)] at h01B_eq; omega
    by_cases hA4 : 4 ≤ #A
    · have hQ'_2 : 2 ≤ #Q' := by omega
      obtain ⟨d, _, hQ'ap, h01B_ap⟩ :=
        theorem_2_vosper hp (B := ({0, 1} : Finset (ZMod p)) + B) hQ'_2 (by omega)
          (by rw [← hQB_eq, hQB_eq_AB, hAB]; omega)
          (by rw [← hQB_eq, hQB_eq_AB, hAB]; omega)
      have hAB_ap : (A + B).IsArithProgWith d := by
        rw [← hQB_eq_AB, hQB_eq]; exact hQ'ap.add h01B_ap
      exact Or.inr (Or.inl ⟨d, lemma_3 hp hAne hBne hAB.le (by omega) hAB_ap,
        lemma_3 hp hBne hAne (by rw [add_comm, hAB, add_comm]) (by omega)
          (by rw [add_comm]; exact hAB_ap)⟩)
    · have hA_eq3 : #A = 3 := by omega
      obtain ⟨a, haQ'⟩ := Finset.card_eq_one.mp (by omega : #Q' = 1)
      have haA : a ∈ A := hAPQ ▸ Finset.mem_union_right P
        (hQ'sub (haQ' ▸ Finset.mem_singleton_self a))
      have hAB_vadd : A + B = a +ᵥ (({0, 1} : Finset (ZMod p)) + B) := by
        rw [← hQB_eq_AB, hQB_eq, haQ', Finset.singleton_add]
      obtain ⟨B₁, B₂, B₃, _, _, _, hB_set⟩ := card_eq_three_elim hB_comp3
      have hB1m : B₁ ∈ dComponents B 1 := hB_set ▸ Finset.mem_insert_self B₁ _
      have hB2m : B₂ ∈ dComponents B 1 :=
        hB_set ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self B₂ _)
      have hB3m : B₃ ∈ dComponents B 1 :=
        hB_set ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hB_union : B = B₁ ∪ B₂ ∪ B₃ := by
        have hb := biUnion_dComponents hp B 1; rw [hB_set] at hb
        simpa [Finset.union_assoc] using hb.symm
      set C₁ := a +ᵥ (({0, 1} : Finset (ZMod p)) + B₁)
      set C₂ := a +ᵥ (({0, 1} : Finset (ZMod p)) + B₂)
      set C₃ := a +ᵥ (({0, 1} : Finset (ZMod p)) + B₃)
      have hAB_union : A + B = C₁ ∪ C₂ ∪ C₃ := by
        rw [hAB_vadd, hB_union]; simp only [C₁, C₂, C₃, Finset.add_union, Finset.vadd_finset_union]
      have h01_ap : ({0, 1} : Finset (ZMod p)).IsArithProgWith 1 := by
        simpa using Finset.isArithProgWith_pair (0 : ZMod p) 1
      have h01_ne : ({0, 1} : Finset (ZMod p)).Nonempty := Finset.insert_nonempty 0 {1}
      have hAB_3comp : 3 ≤ #(dComponents (A + B) 1) := by
        by_contra hlt
        have h01AB_le : #(({0, 1} : Finset (ZMod p)) + (A + B)) ≤ #(A + B) + 2 := by
          rw [observation_V hp (by omega)]; omega
        have hcd2 := ZMod.cauchy_davenport hp hAne h01B_ne
        rw [add_left_comm] at h01AB_le
        rw [min_eq_right (by omega)] at hcd2
        obtain ⟨d, _, hAd, _⟩ := theorem_2_vosper hp (by omega) (by omega) (by omega)
          (by omega : #(A + (({0, 1} : Finset (ZMod p)) + B)) =
            #A + #(({0, 1} : Finset (ZMod p)) + B) - 1)
        exact hAap d hAd
      obtain ⟨hcomp_eq, hcomp_card, _⟩ := components_of_union_three hp one_ne_zero
        (Finset.vadd_finset_nonempty.mpr (h01_ne.add (mem_dComponents.mp hB1m).1))
        (Finset.vadd_finset_nonempty.mpr (h01_ne.add (mem_dComponents.mp hB2m).1))
        (Finset.vadd_finset_nonempty.mpr (h01_ne.add (mem_dComponents.mp hB3m).1))
        ((h01_ap.add (mem_dComponents.mp hB1m).2.2.1).vadd a)
        ((h01_ap.add (mem_dComponents.mp hB2m).2.2.1).vadd a)
        ((h01_ap.add (mem_dComponents.mp hB3m).2.2.1).vadd a)
        hAB_union hAB_3comp
      exact Or.inr (Or.inr ⟨hA_eq3, B₁, B₂, B₃, hB1m, hB2m, hB3m, hB_set, hB_comp3,
        a, haA, hcomp_eq, hcomp_card⟩)

/-- **Lemma 4** (`main.tex:234-243`): suppose `|A| ≥ 3`, `B` is nonempty,
`|A + B| = |A| + |B| ≤ p - 4`, and `A` is a double `1`-progression. Then either:
(i) `B` is a double `1`-progression,
(ii) `A` and `B` are almost-progressions with the same difference, or
(iii) `|A| = 3`, `B` has three `1`-components `B₁, B₂, B₃`, and there exists `a ∈ A` such that
`A + B` has the three `1`-components `a + {0, 1} + Bᵢ`, `i = 1, 2, 3`. -/
theorem lemma_4 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hBne : B.Nonempty)
    (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    (hAdbl : IsDoubleArithProgWith A 1) :
    IsDoubleArithProgWith B 1 ∨
      (∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d) ∨
      (#A = 3 ∧ ∃ B₁ B₂ B₃ : Finset (ZMod p),
        have : NeZero p := ⟨hp.ne_zero⟩
        B₁ ∈ dComponents B 1 ∧ B₂ ∈ dComponents B 1 ∧ B₃ ∈ dComponents B 1 ∧
        dComponents B 1 = {B₁, B₂, B₃} ∧ #(dComponents B 1) = 3 ∧
        ∃ a ∈ A, dComponents (A + B) 1 =
          {a +ᵥ (({0, 1} : Finset (ZMod p)) + B₁),
           a +ᵥ (({0, 1} : Finset (ZMod p)) + B₂),
           a +ᵥ (({0, 1} : Finset (ZMod p)) + B₃)} ∧
          #(dComponents (A + B) 1) = 3) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hAap : ∃ d : ZMod p, A.IsArithProgWith d
  · obtain ⟨d, hd_ap⟩ := hAap
    exact Or.inr (Or.inl ⟨d, isAlmostArithProgWith_of_isArithProgWith hd_ap,
      lemma_1 hp hBne hA3 (by rw [add_comm, hAB, add_comm]) (by omega) hd_ap⟩)
  · push Not at hAap
    by_cases hBdbl : IsDoubleArithProgWith B 1
    · exact Or.inl hBdbl
    · have hB3comp : 3 ≤ #(dComponents B 1) := by
        by_contra hlt; exact hBdbl ((card_dComponents_le_two_iff hp hBne h10).mp (by omega))
      have h01B_ge : #B + 3 ≤ #(({0, 1} : Finset (ZMod p)) + B) := by
        rw [observation_V hp (by omega)]; omega
      obtain ⟨Y₁, Y₂, _, _, hY1m, hY2m, hAU, hYdisj⟩ :=
        exists_two_dComponents_of_isDoubleArithProgWith hp hAne h10 hAdbl (hAap 1)
      rcases le_total #Y₁ #Y₂ with hle | hge
      · exact lemma_4_ordered hp hA3 hBne hAB hsum hAap hB3comp h01B_ge hY1m hY2m hAU hYdisj hle
      · exact lemma_4_ordered hp hA3 hBne hAB hsum hAap hB3comp h01B_ge hY2m hY1m
          (by rw [hAU, Finset.union_comm]) hYdisj.symm hge

/-! ### Lemma 5 -/

/-- **Lemma 5** (`main.tex:300-304`): let `|A|, |B| ≥ 3`, `7 ≤ |A + B| = |A| + |B| ≤ p - 4`, and
suppose `A` is an almost-progression. Then `A` and `B` are almost-progressions with the same
difference. -/
theorem lemma_5 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    (hAalmost : IsAlmostArithProg A) :
    ∃ d : ZMod p, IsAlmostArithProgWith A d ∧ IsAlmostArithProgWith B d := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d₀, hd₀_almost⟩ := hAalmost
  have hd₀ : d₀ ≠ 0 := ne_zero_of_isAlmostArithProgWith_of_two_le_card (by omega) hd₀_almost
  let e := ZMod.mulLeftAddEquiv hp hd₀
  have he1 : e.symm d₀ = 1 := by simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd₀]
  set A' := A.image e.symm; set B' := B.image e.symm
  have hA'c : #A' = #A := Finset.card_image_of_injective A e.symm.injective
  have hB'c : #B' = #B := Finset.card_image_of_injective B e.symm.injective
  have hA'B'_eq : A' + B' = (A + B).image e.symm := (Finset.image_add e.symm).symm
  have hA'B'c : #(A' + B') = #(A + B) := by
    rw [hA'B'_eq, Finset.card_image_of_injective _ e.symm.injective]
  have hA'almost1 : IsAlmostArithProgWith A' 1 := by
    rw [← he1]; exact (isAlmostArithProgWith_image_addEquiv_iff e.symm).mpr hd₀_almost
  suffices h : ∃ d : ZMod p, IsAlmostArithProgWith A' d ∧ IsAlmostArithProgWith B' d by
    obtain ⟨d, hAd, hBd⟩ := h
    refine ⟨e d, ?_, ?_⟩
    · rw [← show e.symm (e d) = d by simp] at hAd
      exact (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hAd
    · rw [← show e.symm (e d) = d by simp] at hBd
      exact (isAlmostArithProgWith_image_addEquiv_iff e.symm).mp hBd
  by_contra hnot
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hA'not_ap : ∀ d : ZMod p, ¬ A'.IsArithProgWith d := fun d hAp ↦ hnot
    ⟨d, isAlmostArithProgWith_of_isArithProgWith hAp,
      lemma_1 hp hB'ne (by omega) (by rw [add_comm, hA'B'c, hAB]; omega) (by omega) hAp⟩
  have hB'not_ap : ∀ d : ZMod p, ¬ B'.IsArithProgWith d := fun d hBp ↦ hnot
    ⟨d, lemma_1 hp hA'ne (by omega) (by rw [hA'B'c, hAB]; omega) (by omega) hBp,
      isAlmostArithProgWith_of_isArithProgWith hBp⟩
  have hA'dbl : IsDoubleArithProgWith A' 1 :=
    isDoubleArithProgWith_of_isAlmostArithProgWith hp hA'almost1
  rcases lemma_4 hp (by omega) hB'ne (by rw [hA'B'c, hAB]; omega) (by omega) hA'dbl with
    hB'dbl | hsame | hcase3
  · have hB'not_almost : ¬ IsAlmostArithProgWith B' 1 := fun h ↦ hnot ⟨1, hA'almost1, h⟩
    obtain ⟨B₁, B₂, hBne, _, hB1m, hB2m, hBU, hBdisj⟩ :=
      exists_two_dComponents_of_isDoubleArithProgWith hp hB'ne one_ne_zero hB'dbl (hB'not_ap 1)
    have h_case1_ord : ∀ P Q : Finset (ZMod p), P ∈ dComponents B' 1 →
        Q ∈ dComponents B' 1 → B' = P ∪ Q → Disjoint P Q → #P ≤ #Q → False := by
      intro P Q hPm hQm hBPQ hPQdisj hle_PQ
      have hB_split : #B' = #P + #Q := by rw [hBPQ, Finset.card_union_of_disjoint hPQdisj]
      have hPne := (mem_dComponents.mp hPm).1; have hQne := (mem_dComponents.mp hQm).1
      have hPap := (mem_dComponents.mp hPm).2.2.1; have hQap := (mem_dComponents.mp hQm).2.2.1
      obtain ⟨hAQ_ap, hAQ_c⟩ := isArithProgWith_add_of_isAlmostArithProgWith hp hA'ne
        hA'almost1 hQap (by omega) (by omega)
      replace hAQ_c := hAQ_c.2 (hA'not_ap 1)
      obtain ⟨A₁, A₂, _, _, hA1m, hA2m, hAU, hAdisj⟩ :=
        exists_two_dComponents_of_isDoubleArithProgWith hp hA'ne one_ne_zero hA'dbl (hA'not_ap 1)
      have hA_split : #A' = #A₁ + #A₂ := by rw [hAU, Finset.card_union_of_disjoint hAdisj]
      have hA1ne := (mem_dComponents.mp hA1m).1; have hA2ne := (mem_dComponents.mp hA2m).1
      have hA1ap := (mem_dComponents.mp hA1m).2.2.1; have hA2ap := (mem_dComponents.mp hA2m).2.2.1
      have hsum_union : A' + B' = (A₁ + P) ∪ (A₂ + P) ∪ (A' + Q) := by
        rw [hBPQ, Finset.add_union, hAU, Finset.union_add]
      have h2comp_le : 2 ≤ #(dComponents (A' + B') 1) := by
        by_contra hlt
        obtain ⟨z, hz⟩ := hA'ne.add hB'ne
        obtain ⟨Y, hY, _⟩ := exists_mem_dComponents_of_mem hp (d := 1) hz
        have hpos : 1 ≤ #(dComponents (A' + B') 1) := Finset.one_le_card.mpr ⟨Y, hY⟩
        have hAP := (card_dComponents_eq_one_iff hp (hA'ne.add hB'ne) one_ne_zero).mp (by omega)
        exact hB'not_almost (lemma_3 hp hB'ne hA'ne (by rw [add_comm, hA'B'c, hAB]; omega)
          (by omega) (by rw [add_comm]; exact hAP))
      have hcomp_le3 : #(dComponents (A' + B') 1) ≤ 3 := by
        obtain ⟨Y₁, ⟨hY1, h1Y1⟩, _⟩ := existsUnique_dComponent_of_subset hp one_ne_zero
          (hA1ne.add hPne) (hsum_union ▸ Finset.subset_union_left.trans Finset.subset_union_left)
          (hA1ap.add hPap)
        obtain ⟨Y₂, ⟨hY2, h2Y2⟩, _⟩ := existsUnique_dComponent_of_subset hp one_ne_zero
          (hA2ne.add hPne) (hsum_union ▸ Finset.subset_union_right.trans Finset.subset_union_left)
          (hA2ap.add hPap)
        obtain ⟨Y₃, ⟨hY3, h3Y3⟩, _⟩ := existsUnique_dComponent_of_subset hp one_ne_zero
          (hA'ne.add hQne) (hsum_union ▸ Finset.subset_union_right) hAQ_ap
        refine (Finset.card_le_card
          (dComponents_subset_triple hp one_ne_zero hsum_union hY1 h1Y1 hY2 h2Y2 hY3 h3Y3)).trans ?_
        have := Finset.card_insert_le Y₁ {Y₂, Y₃}; have := Finset.card_insert_le Y₂ {Y₃}
        simp only [Finset.card_singleton] at *; omega
      by_cases hcomp3 : #(dComponents (A' + B') 1) = 3
      · have hP_eq1 : #P = 1 := by
          by_contra hP_2
          obtain ⟨hAP_ap, _⟩ := isArithProgWith_add_of_isAlmostArithProgWith hp hA'ne
            hA'almost1 hPap (by have := Finset.one_le_card.mpr hPne; omega) (by omega)
          have hsum2 : A' + B' = (A' + P) ∪ (A' + Q) := by rw [hBPQ, Finset.add_union]
          obtain ⟨Y₁, ⟨hY1, h1Y1⟩, _⟩ := existsUnique_dComponent_of_subset hp one_ne_zero
            (hA'ne.add hPne) (hsum2 ▸ Finset.subset_union_left) hAP_ap
          obtain ⟨Y₂, ⟨hY2, h2Y2⟩, _⟩ := existsUnique_dComponent_of_subset hp one_ne_zero
            (hA'ne.add hQne) (hsum2 ▸ Finset.subset_union_right) hAQ_ap
          have := (Finset.card_le_card (dComponents_subset_pair hp
            one_ne_zero hsum2 hY1 h1Y1 hY2 h2Y2)).trans Finset.card_le_two
          omega
        obtain ⟨h3_eq, _, hc12, hc13, hc23⟩ := components_of_union_three hp one_ne_zero
          (hA1ne.add hPne) (hA2ne.add hPne) (hA'ne.add hQne)
          (hA1ap.add hPap) (hA2ap.add hPap) hAQ_ap hsum_union (by omega)
        have hsum_cards : #(A' + B') = #(A₁ + P) + #(A₂ + P) + #(A' + Q) := by
          have h := card_eq_sum_dComponents hp (A' + B') one_ne_zero
          rw [h3_eq, Finset.sum_insert (by simp [hc12, hc13]),
            Finset.sum_insert (by simp [hc23]), Finset.sum_singleton] at h; omega
        obtain ⟨b₁, hb1_eq⟩ := Finset.card_eq_one.mp hP_eq1
        have h_add_singleton : ∀ S : Finset (ZMod p),
            #(S + ({b₁} : Finset (ZMod p))) = #S := fun S ↦ by
          have h : S + ({b₁} : Finset (ZMod p)) = b₁ +ᵥ S := by
            ext x; simp [Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add, add_comm]
          rw [h, Finset.card_vadd_finset]
        have hc1 : #(A₁ + P) = #A₁ := by rw [hb1_eq]; exact h_add_singleton A₁
        have hc2 : #(A₂ + P) = #A₂ := by rw [hb1_eq]; exact h_add_singleton A₂
        omega
      · have hcomp2 : #(dComponents (A' + B') 1) = 2 := by omega
        have h01_ap : ({0, 1} : Finset (ZMod p)).IsArithProgWith 1 := by
          simpa using Finset.isArithProgWith_pair (0 : ZMod p) 1
        have h01_card : #({0, 1} : Finset (ZMod p)) = 2 := Finset.card_pair zero_ne_one
        obtain ⟨h01A_ap, h01A_c⟩ := isArithProgWith_add_of_isAlmostArithProgWith hp hA'ne
          hA'almost1 h01_ap h01_card.symm.le (by omega)
        replace h01A_c := h01A_c.2 (hA'not_ap 1)
        have h01AB_eq : #(({0, 1} : Finset (ZMod p)) + (A' + B')) = #(A' + B') + 2 := by
          rw [observation_V hp (by omega), hcomp2]
        have h_comm_assoc : B' + (A' + ({0, 1} : Finset (ZMod p))) =
            ({0, 1} : Finset (ZMod p)) + (A' + B') := by ac_rfl
        rw [← h_comm_assoc] at h01AB_eq
        exact hB'not_almost (lemma_1 hp hB'ne (by omega) (by omega) (by omega) h01A_ap)
    rcases le_total #B₁ #B₂ with hle | hge
    · exact h_case1_ord B₁ B₂ hB1m hB2m hBU hBdisj hle
    · exact h_case1_ord B₂ B₁ hB2m hB1m (by rw [hBU, Finset.union_comm]) hBdisj.symm hge
  · exact hnot hsame
  · rcases hcase3 with ⟨hA'3, B₁, B₂, B₃, hB1m, hB2m, hB3m, hBset, hBcomp3, a, _, hABset, _⟩
    have hB'4 : 4 ≤ #B' := by omega
    obtain ⟨_, _, _, hsum_comps⟩ := triple_ne_and_sum hBset hBcomp3 Finset.card
    have hB_sum : #B' = #B₁ + #B₂ + #B₃ := by
      have h := card_eq_sum_dComponents hp B' one_ne_zero; omega
    have h_contra_max : ∀ Bmax : Finset (ZMod p), Bmax ∈ dComponents B' 1 →
        #B₁ ≤ #Bmax → #B₂ ≤ #Bmax → #B₃ ≤ #Bmax → False := by
      intro Bmax hBmaxm hle1 hle2 hle3
      have hBmax_le := Finset.card_le_card (mem_dComponents.mp hBmaxm).2.1
      obtain ⟨hABmax_ap, hABmax_c⟩ := isArithProgWith_add_of_isAlmostArithProgWith hp hA'ne
        hA'almost1 (mem_dComponents.mp hBmaxm).2.2.1 (by omega) (by omega)
      replace hABmax_c := hABmax_c.2 (hA'not_ap 1); rw [hA'3] at hABmax_c
      obtain ⟨C, ⟨hCm, hsubC⟩, _⟩ := existsUnique_dComponent_of_subset hp one_ne_zero
        (hA'ne.add (mem_dComponents.mp hBmaxm).1)
        (Finset.add_subset_add_left (mem_dComponents.mp hBmaxm).2.1) hABmax_ap
      rw [hABset] at hCm
      have hC_bound : ∀ Bi : Finset (ZMod p), Bi ∈ dComponents B' 1 →
          #Bi ≤ #Bmax → C = a +ᵥ (({0, 1} : Finset (ZMod p)) + Bi) → False := by
        intro Bi hBim hBile hCeq
        have h1 := Finset.card_le_card hsubC
        have hBi_le : #Bi ≤ p - 1 :=
          (Finset.card_le_card (mem_dComponents.mp hBim).2.1).trans (by omega)
        have hBi_comp1 : #(dComponents Bi 1) = 1 :=
          (card_dComponents_eq_one_iff hp (mem_dComponents.mp hBim).1 one_ne_zero).mpr
            (mem_dComponents.mp hBim).2.2.1
        have hC_card : #C = #Bi + 1 := by
          rw [hCeq, Finset.card_vadd_finset, observation_V hp hBi_le, hBi_comp1]
        omega
      rcases Finset.mem_insert.mp hCm with rfl | hCm'
      · exact hC_bound B₁ hB1m hle1 rfl
      · rcases Finset.mem_insert.mp hCm' with rfl | hCm''
        · exact hC_bound B₂ hB2m hle2 rfl
        · exact hC_bound B₃ hB3m hle3 (Finset.mem_singleton.mp hCm'')
    rcases le_total #B₁ #B₂ with h12le | h21le
    · rcases le_total #B₂ #B₃ with h23le | h32le
      · exact h_contra_max B₃ hB3m (h12le.trans h23le) h23le le_rfl
      · exact h_contra_max B₂ hB2m h12le le_rfl h32le
    · rcases le_total #B₁ #B₃ with h13le | h31le
      · exact h_contra_max B₃ hB3m h13le (h21le.trans h13le) le_rfl
      · exact h_contra_max B₁ hB1m le_rfl h21le h31le

/-! ### Lemma 6 -/

private lemma eq_erase_of_sdiff_eq_singleton {α : Type*} [DecidableEq α] {P B : Finset α} {x : α}
    (hBP : B ⊆ P) (hsdiff : P \ B = {x}) : x ∈ P ∧ B = P.erase x := by
  have hx := Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_singleton_self x)
  refine ⟨hx.1, ?_⟩
  ext y; rw [Finset.mem_erase]
  refine ⟨fun hy ↦ ⟨fun h ↦ hx.2 (h ▸ hy), hBP hy⟩, fun ⟨hyne, hyP⟩ ↦ ?_⟩
  by_contra hynB
  exact hyne (Finset.mem_singleton.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hyP, hynB⟩))

private lemma lemma_6_single_component {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    (hAdbl : IsDoubleArithProgWith A 1) (hBdbl : IsDoubleArithProgWith B 1)
    (hBnot_almost : ¬ IsAlmostArithProgWith B 1)
    {X B₁ B₂ : Finset (ZMod p)}
    (hXm : have : NeZero p := ⟨hp.ne_zero⟩; X ∈ dComponents A 1)
    (hB1m : have : NeZero p := ⟨hp.ne_zero⟩; B₁ ∈ dComponents B 1)
    (hB2m : have : NeZero p := ⟨hp.ne_zero⟩; B₂ ∈ dComponents B 1)
    (hB12 : B₁ ≠ B₂) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (∀ C ∈ dComponents (A + B) 1, ¬ (X + B₁ ⊆ C ∧ X + B₂ ⊆ C)) ∧
      2 * #X ≤ #A + 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA_not_ap : ¬ A.IsArithProgWith 1 := fun hAap ↦
    hBnot_almost (lemma_1 hp hBne hA3 (by rw [add_comm, hAB, add_comm]) (by omega) hAap)
  obtain ⟨A₁, A₂, hA12, hAcomp, hA1m, hA2m, hAU, hAdisj⟩ :=
    exists_two_dComponents_of_isDoubleArithProgWith hp hAne h10 hAdbl hA_not_ap
  have hA_split : #A = #A₁ + #A₂ := by rw [hAU, Finset.card_union_of_disjoint hAdisj]
  have hBcomp_le2 := (card_dComponents_le_two_iff hp hBne h10).mpr hBdbl
  have hBcomp : dComponents B 1 = {B₁, B₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hB1m (Finset.singleton_subset_iff.mpr hB2m))
    (by rw [Finset.card_pair hB12]; omega)).symm
  have hBdisj : Disjoint B₁ B₂ := pairwiseDisjoint_dComponents hp B h10 hB1m hB2m hB12
  have hBU : B = B₁ ∪ B₂ := by
    have hb := biUnion_dComponents hp B 1; rw [hBcomp] at hb; simpa using hb.symm
  have hB_split : #B = #B₁ + #B₂ := by rw [hBU, Finset.card_union_of_disjoint hBdisj]
  have hB1ne := (mem_dComponents.mp hB1m).1; have hB2ne := (mem_dComponents.mp hB2m).1
  have hB1ap := (mem_dComponents.mp hB1m).2.2.1; have hB2ap := (mem_dComponents.mp hB2m).2.2.1
  have hXne := (mem_dComponents.mp hXm).1; have hXap := (mem_dComponents.mp hXm).2.2.1
  have hX_split : ∃ Y : Finset (ZMod p), Y ∈ dComponents A 1 ∧ Y ≠ X ∧
      A = X ∪ Y ∧ Disjoint X Y ∧ #A = #X + #Y := by
    rcases Finset.mem_insert.mp (hAcomp ▸ hXm : X ∈ ({A₁, A₂} : Finset _)) with rfl | hXmem'
    · exact ⟨A₂, hA2m, hA12.symm, hAU, hAdisj, hA_split⟩
    · rw [Finset.mem_singleton.mp hXmem']
      exact ⟨A₁, hA1m, hA12, by rw [hAU, Finset.union_comm], hAdisj.symm, by omega⟩
  obtain ⟨Y, hYm, _, hAXY, _, hAXY_card⟩ := hX_split
  have hY_ne : Y.Nonempty := (mem_dComponents.mp hYm).1
  have hY_ap : Y.IsArithProgWith 1 := (mem_dComponents.mp hYm).2.2.1
  have hnot_same_comp : ∀ C ∈ dComponents (A + B) 1, ¬ (X + B₁ ⊆ C ∧ X + B₂ ⊆ C) := by
    intro C hCm ⟨hXB1C, hXB2C⟩
    have hXB_sub : X + B ⊆ C := by rw [hBU, Finset.add_union]; exact Finset.union_subset hXB1C hXB2C
    have hCA := (mem_dComponents.mp hCm).2.1; have hCap := (mem_dComponents.mp hCm).2.2.1
    have hC_le : #C ≤ p - 4 := (Finset.card_le_card hCA).trans (by omega)
    have hX_le : #X ≤ p - 4 := (Finset.card_le_card (mem_dComponents.mp hXm).2.1).trans (by omega)
    obtain ⟨x₀, hx₀⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hXap
    obtain ⟨c₀, hc₀⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hCap
    set k := #X; set m := #C
    change X = Finset.addArithProg x₀ 1 k at hx₀; change C = Finset.addArithProg c₀ 1 m at hc₀
    set B' := (-c₀ + x₀) +ᵥ B; set X' := (-x₀) +ᵥ X; set C' := (-c₀) +ᵥ C
    have hB'card : #B' = #B := Finset.card_vadd_finset _ B
    have hX'eq : X' = Finset.addArithProg 0 1 k := by
      dsimp [X']; rw [hx₀, Finset.vadd_addArithProg, neg_add_cancel]
    have hC'eq : C' = Finset.addArithProg 0 1 m := by
      dsimp [C']; rw [hc₀, Finset.vadd_addArithProg, neg_add_cancel]
    have hXB'C' : X' + B' ⊆ C' := fun z hz ↦ by
      obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨x₁, hx1, rfl⟩ := Finset.mem_vadd_finset.mp hx
      obtain ⟨b₁, hb1, rfl⟩ := Finset.mem_vadd_finset.mp hb
      refine Finset.mem_vadd_finset.mpr ⟨x₁ + b₁, hXB_sub (Finset.add_mem_add hx1 hb1), ?_⟩
      simp only [vadd_eq_add]; abel
    have hB'not_almost : ¬ IsAlmostArithProgWith B' 1 := by
      rw [isAlmostArithProgWith_vadd_iff]; exact hBnot_almost
    have hC_ge : #X + #B + 1 ≤ #C := by
      by_contra hlt
      have hm_le : m ≤ k + #B := by omega
      have h0X' : (0 : ZMod p) ∈ X' :=
        hX'eq ▸ Finset.mem_addArithProg.mpr ⟨0, Finset.card_pos.mpr hXne, by simp⟩
      have hj_lt_m : ∀ b ∈ B', ∀ j : ℕ, j < k → b.val + j < m := by
        intro b hb j; induction j with
        | zero =>
          intro _
          have hbC' : b ∈ C' := by simpa only [zero_add] using hXB'C' (Finset.add_mem_add h0X' hb)
          obtain ⟨r, hr, hreq⟩ := Finset.mem_addArithProg.mp (hC'eq ▸ hbC')
          have hval : b.val = r := by
            have := congrArg ZMod.val hreq
            simpa [nsmul_eq_mul, ZMod.val_natCast_of_lt (by omega : r < p)] using this.symm
          omega
        | succ j ih =>
          intro hj1; have hprev := ih (by omega)
          have hj_X' : ((j + 1 : ℕ) : ZMod p) ∈ X' :=
            hX'eq ▸ Finset.mem_addArithProg.mpr ⟨j + 1, hj1, by simp [nsmul_eq_mul]⟩
          have hsum_C' : ((b.val + j + 1 : ℕ) : ZMod p) ∈ C' := by
            rw [show ((b.val + j + 1 : ℕ) : ZMod p) = ((j + 1 : ℕ) : ZMod p) + b by
              push_cast; rw [ZMod.natCast_zmod_val b]; ring]
            exact hXB'C' (Finset.add_mem_add hj_X' hb)
          obtain ⟨r, hr, hreq⟩ := Finset.mem_addArithProg.mp (hC'eq ▸ hsum_C')
          have hval := congrArg ZMod.val hreq
          simp only [zero_add, nsmul_eq_mul, mul_one, ZMod.val_natCast_of_lt (by omega : r < p),
            ZMod.val_natCast_of_lt (by omega : b.val + j + 1 < p)] at hval
          omega
      have hS_ne : (B'.image ZMod.val).Nonempty := (Finset.vadd_finset_nonempty.mpr hBne).image _
      set b₀ := (B'.image ZMod.val).min' hS_ne
      obtain ⟨bmin, hbmin, hbmin_val⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS_ne)
      have hk_pos : 0 < k := Finset.card_pos.mpr hXne
      have hb₀_le : b₀ + (k - 1) < m := by
        have := hj_lt_m bmin hbmin (k - 1) (by omega); omega
      set len := m - k - b₀ + 1
      set P := Finset.addArithProg (b₀ : ZMod p) 1 len
      have hP_ap : P.IsArithProgWith 1 :=
        (Finset.isArithProgWith_iff_exists_addArithProg).mpr ⟨b₀, len, rfl⟩
      have hP_card : #P = len := ZMod.card_addArithProg_of_le hp b₀ h10 (by omega)
      have hB'P : B' ⊆ P := fun b hb ↦ by
        have hb_ge := Finset.min'_le _ _ (Finset.mem_image_of_mem ZMod.val hb)
        have hb_lt := hj_lt_m b hb (k - 1) (by omega)
        refine Finset.mem_addArithProg.mpr ⟨b.val - b₀, by omega, ?_⟩
        rw [nsmul_eq_mul, mul_one]; norm_cast
        rw [show b₀ + (b.val - b₀) = b.val by omega, ZMod.natCast_zmod_val]
      have hB_le_P : #B ≤ len := by have := Finset.card_le_card hB'P; omega
      apply hB'not_almost
      rcases eq_or_lt_of_le hB_le_P with hlen_eq | hlen_gt
      · exact isAlmostArithProgWith_of_isArithProgWith
          ((Finset.eq_of_subset_of_card_le hB'P (by omega)) ▸ hP_ap)
      · have hsdiff_card : #(P \ B') = 1 := by
          rw [Finset.card_sdiff_of_subset hB'P, hP_card, hB'card]; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        obtain ⟨hxP, hB'eq⟩ := eq_erase_of_sdiff_eq_singleton hB'P hx_eq
        exact Or.inr ⟨P, hP_ap, x, hxP, hB'eq⟩
    have hC_ne_AB : C ≠ A + B := by
      rintro rfl
      exact hBnot_almost (lemma_3 hp hBne hAne (by rw [add_comm, hAB, add_comm]) (by omega)
        (by rw [add_comm]; exact hCap))
    obtain ⟨z, hzAB, hznC⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hCA, hC_ne_AB⟩)
    obtain ⟨C', hC'm, hzC'⟩ := exists_mem_dComponents_of_mem hp (d := 1) hzAB
    have hCC' : C ≠ C' := fun h ↦ hznC (h ▸ hzC')
    have hAB_union : A + B = (X + B₁) ∪ (X + B₂) ∪ (Y + B₁) ∪ (Y + B₂) := by
      rw [hAXY, hBU, Finset.union_add, Finset.add_union, Finset.add_union]
      ext x; simp only [Finset.mem_union]; tauto
    have hz_in_Y : z ∈ Y + B₁ ∨ z ∈ Y + B₂ := by
      rw [hAB_union] at hzAB
      rcases Finset.mem_union.mp hzAB with hz1 | hz2
      · rcases Finset.mem_union.mp hz1 with hz11 | hz12
        · exact False.elim (hznC ((Finset.union_subset hXB1C hXB2C) hz11))
        · exact Or.inl hz12
      · exact Or.inr hz2
    have h_contra_Bi : ∀ Bi : Finset (ZMod p), Bi.Nonempty → Bi.IsArithProgWith 1 →
        Bi ⊆ B → z ∈ Y + Bi → False := by
      intro Bi hBine hBiap hBiB hzYBi
      obtain ⟨D, ⟨hDm, hYBiD⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hY_ne.add hBine)
        (Finset.add_subset_add (hAXY ▸ Finset.subset_union_right) hBiB) (hY_ap.add hBiap)
      have hDC' := dComponent_eq_of_mem hp h10 hC'm hDm ⟨z, hYBiD hzYBi, hzC'⟩
      rw [← hDC'] at hYBiD
      have hCC'_le : #C + #C' ≤ #(A + B) := by
        have h := Finset.card_le_card (Finset.union_subset hCA (mem_dComponents.mp hC'm).2.1)
        have hdisj : Disjoint C C' := pairwiseDisjoint_dComponents hp _ h10 hCm hC'm hCC'
        rwa [Finset.card_union_of_disjoint hdisj] at h
      have hcd := ZMod.cauchy_davenport hp hY_ne hBine
      have hBi_le := Finset.card_le_card hBiB
      have hY_le := Finset.card_le_card (hAXY ▸ Finset.subset_union_right)
      rw [min_eq_right (by omega : #Y + #Bi - 1 ≤ p)] at hcd
      have hBi_pos := Finset.one_le_card.mpr hBine
      have hYBi_le_C' := Finset.card_le_card hYBiD
      omega
    rcases hz_in_Y with hz1 | hz2
    · exact h_contra_Bi B₁ hB1ne hB1ap (hBU ▸ Finset.subset_union_left) hz1
    · exact h_contra_Bi B₂ hB2ne hB2ap (hBU ▸ Finset.subset_union_right) hz2
  refine ⟨hnot_same_comp, ?_⟩
  obtain ⟨C₁, ⟨hC1m, hXB1C1⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hXne.add hB1ne)
    (Finset.add_subset_add (mem_dComponents.mp hXm).2.1 (mem_dComponents.mp hB1m).2.1)
    (hXap.add hB1ap)
  obtain ⟨C₂, ⟨hC2m, hXB2C2⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hXne.add hB2ne)
    (Finset.add_subset_add (mem_dComponents.mp hXm).2.1 (mem_dComponents.mp hB2m).2.1)
    (hXap.add hB2ap)
  have hC12 : C₁ ≠ C₂ := by rintro rfl; exact hnot_same_comp C₁ hC1m ⟨hXB1C1, hXB2C2⟩
  have hCC_le : #C₁ + #C₂ ≤ #(A + B) := by
    have h := Finset.card_le_card
      (Finset.union_subset (mem_dComponents.mp hC1m).2.1 (mem_dComponents.mp hC2m).2.1)
    have hdisj : Disjoint C₁ C₂ := pairwiseDisjoint_dComponents hp _ h10 hC1m hC2m hC12
    rwa [Finset.card_union_of_disjoint hdisj] at h
  have hcd1 := ZMod.cauchy_davenport hp hXne hB1ne
  have hcd2 := ZMod.cauchy_davenport hp hXne hB2ne
  have hXle := Finset.card_le_card (mem_dComponents.mp hXm).2.1
  have hB1le := Finset.card_le_card (mem_dComponents.mp hB1m).2.1
  have hB2le := Finset.card_le_card (mem_dComponents.mp hB2m).2.1
  have hXpos := Finset.one_le_card.mpr hXne
  have hB1pos := Finset.one_le_card.mpr hB1ne
  have hB2pos := Finset.one_le_card.mpr hB2ne
  rw [min_eq_right (by omega : #X + #B₁ - 1 ≤ p)] at hcd1
  rw [min_eq_right (by omega : #X + #B₂ - 1 ≤ p)] at hcd2
  have hc2 := Finset.card_le_card hXB1C1; have hc3 := Finset.card_le_card hXB2C2
  omega

/-- **Lemma 6** (`main.tex:350-357`): suppose `|A|, |B| ≥ 3`, `|A + B| = |A| + |B| ≤ p - 4`,
`A` and `B` are double `1`-progressions, `B` is not an almost `1`-progression, `A₁` is a
`1`-component of `A`, and `B₁, B₂` are the two `1`-components of `B`. Then `A₁ + B₁` and
`A₁ + B₂` lie in distinct `1`-components of `A + B`, and `|A₁| ≥ |A| / 2 - 1`
(`|A| ≤ 2|A₁| + 2`). -/
theorem lemma_6 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    (hAdbl : IsDoubleArithProgWith A 1) (hBdbl : IsDoubleArithProgWith B 1)
    (hBnot_almost : ¬ IsAlmostArithProgWith B 1)
    {A₁ B₁ B₂ : Finset (ZMod p)}
    (hA1m : have : NeZero p := ⟨hp.ne_zero⟩; A₁ ∈ dComponents A 1)
    (hB1m : have : NeZero p := ⟨hp.ne_zero⟩; B₁ ∈ dComponents B 1)
    (hB2m : have : NeZero p := ⟨hp.ne_zero⟩; B₂ ∈ dComponents B 1)
    (hB12 : B₁ ≠ B₂) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (∀ C ∈ dComponents (A + B) 1, ¬ (A₁ + B₁ ⊆ C ∧ A₁ + B₂ ⊆ C)) ∧
      #A ≤ 2 * #A₁ + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA_not_ap : ¬ A.IsArithProgWith 1 := fun hAap ↦
    hBnot_almost (lemma_1 hp hBne hA3 (by rw [add_comm, hAB, add_comm]) (by omega) hAap)
  obtain ⟨Y₁, Y₂, _, hAcomp, _, hY2m, hAU, hAdisj⟩ :=
    exists_two_dComponents_of_isDoubleArithProgWith hp hAne one_ne_zero hAdbl hA_not_ap
  have hA_split : #A = #Y₁ + #Y₂ := by rw [hAU, Finset.card_union_of_disjoint hAdisj]
  refine ⟨(lemma_6_single_component hp hA3 hB3 hAB hsum hAdbl hBdbl hBnot_almost
    hA1m hB1m hB2m hB12).1, ?_⟩
  rcases Finset.mem_insert.mp (hAcomp ▸ hA1m : A₁ ∈ ({Y₁, Y₂} : Finset _)) with rfl | hA1mem'
  · have := (lemma_6_single_component hp hA3 hB3 hAB hsum hAdbl hBdbl hBnot_almost
      hY2m hB1m hB2m hB12).2; omega
  · rw [Finset.mem_singleton.mp hA1mem']
    have hY1m : Y₁ ∈ dComponents A 1 := hAcomp ▸ Finset.mem_insert_self Y₁ _
    have := (lemma_6_single_component hp hA3 hB3 hAB hsum hAdbl hBdbl hBnot_almost
      hY1m hB1m hB2m hB12).2; omega

/-! ### Lemma 7 -/

private lemma lemma_7_bound_aux {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    {A₁ A₂ B₁ B₂ : Finset (ZMod p)}
    (hAcomp : have : NeZero p := ⟨hp.ne_zero⟩; dComponents A 1 = {A₁, A₂}) (hA12 : A₁ ≠ A₂)
    (hBcomp : have : NeZero p := ⟨hp.ne_zero⟩; dComponents B 1 = {B₁, B₂}) (hB12 : B₁ ≠ B₂)
    (hBnot_almost : ¬ IsAlmostArithProg B) (hAmax : #A₂ ≤ #A₁) (hBmax : #B₂ ≤ #B₁)
    (h3comp : have : NeZero p := ⟨hp.ne_zero⟩; 3 ≤ #(dComponents (A + B) 1)) :
    #A₁ + #B₂ ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA1m : A₁ ∈ dComponents A 1 := hAcomp ▸ Finset.mem_insert_self A₁ _
  have hA2m : A₂ ∈ dComponents A 1 :=
    hAcomp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hB1m : B₁ ∈ dComponents B 1 := hBcomp ▸ Finset.mem_insert_self B₁ _
  have hB2m : B₂ ∈ dComponents B 1 :=
    hBcomp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hAdbl := (card_dComponents_le_two_iff hp hAne h10).mp (by rw [hAcomp, Finset.card_pair hA12])
  have hBdbl := (card_dComponents_le_two_iff hp hBne h10).mp (by rw [hBcomp, Finset.card_pair hB12])
  have hBnot_almost1 : ¬ IsAlmostArithProgWith B 1 := fun h ↦ hBnot_almost ⟨1, h⟩
  have hA_split : #A = #A₁ + #A₂ := by
    have h := card_eq_sum_dComponents hp A h10; rwa [hAcomp, Finset.sum_pair hA12] at h
  have hB_split : #B = #B₁ + #B₂ := by
    have h := card_eq_sum_dComponents hp B h10; rwa [hBcomp, Finset.sum_pair hB12] at h
  have hAU : A = A₁ ∪ A₂ := by
    have hb := biUnion_dComponents hp A 1; rw [hAcomp] at hb; simpa using hb.symm
  have hBU : B = B₁ ∪ B₂ := by
    have hb := biUnion_dComponents hp B 1; rw [hBcomp] at hb; simpa using hb.symm
  have hA1ne := (mem_dComponents.mp hA1m).1; have hA2ne := (mem_dComponents.mp hA2m).1
  have hB1ne := (mem_dComponents.mp hB1m).1; have hB2ne := (mem_dComponents.mp hB2m).1
  have hA1ap := (mem_dComponents.mp hA1m).2.2.1; have hA2ap := (mem_dComponents.mp hA2m).2.2.1
  have hB1ap := (mem_dComponents.mp hB1m).2.2.1; have hB2ap := (mem_dComponents.mp hB2m).2.2.1
  have hnot_same := (lemma_6 hp hA3 hB3 hAB hsum hAdbl hBdbl hBnot_almost1 hA1m hB1m hB2m hB12).1
  obtain ⟨C₁, ⟨hC1m, h11C1⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA1ne.add hB1ne)
    (Finset.add_subset_add (mem_dComponents.mp hA1m).2.1 (mem_dComponents.mp hB1m).2.1)
    (hA1ap.add hB1ap)
  obtain ⟨C₂, ⟨hC2m, h12C2⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA1ne.add hB2ne)
    (Finset.add_subset_add (mem_dComponents.mp hA1m).2.1 (mem_dComponents.mp hB2m).2.1)
    (hA1ap.add hB2ap)
  have hC12 : C₁ ≠ C₂ := by rintro rfl; exact hnot_same C₁ hC1m ⟨h11C1, h12C2⟩
  have hrest : ((dComponents (A + B) 1).erase C₁ |>.erase C₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hC12.symm, hC2m⟩),
      Finset.card_erase_of_mem hC1m]; omega
  obtain ⟨C₃, hC3mem⟩ := hrest
  have hC32 := (Finset.mem_erase.mp hC3mem).1
  have hC31 := (Finset.mem_erase.mp (Finset.mem_erase.mp hC3mem).2).1
  have hC3m := (Finset.mem_erase.mp (Finset.mem_erase.mp hC3mem).2).2
  obtain ⟨z, hzC3⟩ := (mem_dComponents.mp hC3m).1
  have hzAB := (mem_dComponents.mp hC3m).2.1 hzC3
  have hz_not_C1 : z ∉ C₁ := fun h ↦
    (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp _ h10 hC3m hC1m hC31)) hzC3 h
  have hz_not_C2 : z ∉ C₂ := fun h ↦
    (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp _ h10 hC3m hC2m hC32)) hzC3 h
  have hAB_union : A + B = (A₁ + B₁) ∪ (A₁ + B₂) ∪ (A₂ + B₁) ∪ (A₂ + B₂) := by
    rw [hAU, hBU, Finset.union_add, Finset.add_union, Finset.add_union]
    ext x; simp only [Finset.mem_union]; tauto
  have hz_in_A2 : z ∈ A₂ + B₁ ∨ z ∈ A₂ + B₂ := by
    rw [hAB_union] at hzAB
    rcases Finset.mem_union.mp hzAB with hz1 | h22
    · rcases Finset.mem_union.mp hz1 with hz11 | h21
      · rcases Finset.mem_union.mp hz11 with h11 | h12
        · exact False.elim (hz_not_C1 (h11C1 h11))
        · exact False.elim (hz_not_C2 (h12C2 h12))
      · exact Or.inl h21
    · exact Or.inr h22
  have h_sum_three : ∀ C_sub : Finset (ZMod p), C_sub ⊆ C₃ →
      #(A₁ + B₁) + #(A₁ + B₂) + #C_sub ≤ #(A + B) := by
    intro C_sub hsub
    have hdisj12 : Disjoint C₁ C₂ := pairwiseDisjoint_dComponents hp _ h10 hC1m hC2m hC12
    have hdisj13 : Disjoint C₁ C₃ := pairwiseDisjoint_dComponents hp _ h10 hC1m hC3m hC31.symm
    have hdisj23 : Disjoint C₂ C₃ := pairwiseDisjoint_dComponents hp _ h10 hC2m hC3m hC32.symm
    have hcard_U : #C₁ + #C₂ + #C₃ ≤ #(A + B) := by
      have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset
        (mem_dComponents.mp hC1m).2.1 (mem_dComponents.mp hC2m).2.1) (mem_dComponents.mp hC3m).2.1)
      rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12] at hc
    have h1 := Finset.card_le_card h11C1; have h2 := Finset.card_le_card h12C2
    have h3 := Finset.card_le_card hsub; omega
  have hcd11 := ZMod.cauchy_davenport hp hA1ne hB1ne
  have hcd12 := ZMod.cauchy_davenport hp hA1ne hB2ne
  rw [min_eq_right (by omega : #A₁ + #B₁ - 1 ≤ p)] at hcd11
  rw [min_eq_right (by omega : #A₁ + #B₂ - 1 ≤ p)] at hcd12
  rcases hz_in_A2 with hz1 | hz2
  · obtain ⟨D, ⟨hDm, h21D⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA2ne.add hB1ne)
      (Finset.add_subset_add (mem_dComponents.mp hA2m).2.1 (mem_dComponents.mp hB1m).2.1)
      (hA2ap.add hB1ap)
    have h3le := h_sum_three (A₂ + B₁)
      ((dComponent_eq_of_mem hp h10 hC3m hDm ⟨z, h21D hz1, hzC3⟩) ▸ h21D)
    have hcd21 := ZMod.cauchy_davenport hp hA2ne hB1ne
    rw [min_eq_right (by omega : #A₂ + #B₁ - 1 ≤ p)] at hcd21; omega
  · obtain ⟨D, ⟨hDm, h22D⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA2ne.add hB2ne)
      (Finset.add_subset_add (mem_dComponents.mp hA2m).2.1 (mem_dComponents.mp hB2m).2.1)
      (hA2ap.add hB2ap)
    have h3le := h_sum_three (A₂ + B₂)
      ((dComponent_eq_of_mem hp h10 hC3m hDm ⟨z, h22D hz2, hzC3⟩) ▸ h22D)
    have hcd22 := ZMod.cauchy_davenport hp hA2ne hB2ne
    rw [min_eq_right (by omega : #A₂ + #B₂ - 1 ≤ p)] at hcd22; omega

private lemma lemma_7_ordered {p : ℕ} (hp : p.Prime) [NeZero p]
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    {A₁ A₂ B₁ B₂ : Finset (ZMod p)}
    (hAcomp : dComponents A 1 = {A₁, A₂}) (hA12 : A₁ ≠ A₂)
    (hBcomp : dComponents B 1 = {B₁, B₂}) (hB12 : B₁ ≠ B₂)
    (hBnot_almost : ¬ IsAlmostArithProg B) (hAmax : #A₂ ≤ #A₁) (hBmax : #B₂ ≤ #B₁) :
    ((A₁ + B₁) ∪ (A₂ + B₂)) ≠ ((A₂ + B₁) ∪ (A₁ + B₂)) ∧
      dComponents (A + B) 1 = {(A₁ + B₁) ∪ (A₂ + B₂), (A₂ + B₁) ∪ (A₁ + B₂)} := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA1m : A₁ ∈ dComponents A 1 := hAcomp ▸ Finset.mem_insert_self A₁ _
  have hA2m : A₂ ∈ dComponents A 1 :=
    hAcomp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hB1m : B₁ ∈ dComponents B 1 := hBcomp ▸ Finset.mem_insert_self B₁ _
  have hB2m : B₂ ∈ dComponents B 1 :=
    hBcomp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hAdbl := (card_dComponents_le_two_iff hp hAne h10).mp (by rw [hAcomp, Finset.card_pair hA12])
  have hBdbl := (card_dComponents_le_two_iff hp hBne h10).mp (by rw [hBcomp, Finset.card_pair hB12])
  have hAnot_almost : ¬ IsAlmostArithProg A := fun hAa ↦
    let ⟨d, _, hBd⟩ := lemma_5 hp hA3 hB3 h7 hAB hsum hAa; hBnot_almost ⟨d, hBd⟩
  have hAnot_almost1 : ¬ IsAlmostArithProgWith A 1 := fun h ↦ hAnot_almost ⟨1, h⟩
  have hBnot_almost1 : ¬ IsAlmostArithProgWith B 1 := fun h ↦ hBnot_almost ⟨1, h⟩
  have hA1ne := (mem_dComponents.mp hA1m).1; have hA2ne := (mem_dComponents.mp hA2m).1
  have hB1ne := (mem_dComponents.mp hB1m).1; have hB2ne := (mem_dComponents.mp hB2m).1
  have hA1ap := (mem_dComponents.mp hA1m).2.2.1; have hA2ap := (mem_dComponents.mp hA2m).2.2.1
  have hB1ap := (mem_dComponents.mp hB1m).2.2.1; have hB2ap := (mem_dComponents.mp hB2m).2.2.1
  have hnot_same_A := (lemma_6 hp hA3 hB3 hAB hsum hAdbl hBdbl hBnot_almost1 hA1m hB1m hB2m hB12).1
  have hnot_same_B1 := (lemma_6 hp hB3 hA3 (by rw [add_comm, hAB, add_comm]) (by omega)
    hBdbl hAdbl hAnot_almost1 hB1m hA1m hA2m hA12).1
  have hnot_same_B2 := (lemma_6 hp hB3 hA3 (by rw [add_comm, hAB, add_comm]) (by omega)
    hBdbl hAdbl hAnot_almost1 hB2m hA1m hA2m hA12).1
  obtain ⟨C₁, ⟨hC1m, h11C1⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA1ne.add hB1ne)
    (Finset.add_subset_add (mem_dComponents.mp hA1m).2.1 (mem_dComponents.mp hB1m).2.1)
    (hA1ap.add hB1ap)
  obtain ⟨C₂, ⟨hC2m, h12C2⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA1ne.add hB2ne)
    (Finset.add_subset_add (mem_dComponents.mp hA1m).2.1 (mem_dComponents.mp hB2m).2.1)
    (hA1ap.add hB2ap)
  have hC12 : C₁ ≠ C₂ := by rintro rfl; exact hnot_same_A C₁ hC1m ⟨h11C1, h12C2⟩
  have hcomp_le2 : #(dComponents (A + B) 1) ≤ 2 := by
    by_contra hgt
    have hb1 := lemma_7_bound_aux hp hA3 hB3 hAB hsum hAcomp hA12 hBcomp hB12
      hBnot_almost hAmax hBmax (by omega)
    have hb2 := lemma_7_bound_aux hp hB3 hA3 (by rw [add_comm, hAB, add_comm]) (by omega)
      hBcomp hB12 hAcomp hA12 hAnot_almost hBmax hAmax (by rw [add_comm]; omega)
    have hA_split : #A = #A₁ + #A₂ := by
      have h := card_eq_sum_dComponents hp A h10; rwa [hAcomp, Finset.sum_pair hA12] at h
    have hB_split : #B = #B₁ + #B₂ := by
      have h := card_eq_sum_dComponents hp B h10; rwa [hBcomp, Finset.sum_pair hB12] at h
    omega
  have hABcomp : dComponents (A + B) 1 = {C₁, C₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hC1m (Finset.singleton_subset_iff.mpr hC2m))
    (by rw [Finset.card_pair hC12]; omega)).symm
  obtain ⟨D₂₁, ⟨hD21m, h21D⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA2ne.add hB1ne)
    (Finset.add_subset_add (mem_dComponents.mp hA2m).2.1 (mem_dComponents.mp hB1m).2.1)
    (hA2ap.add hB1ap)
  have h21_ne_C1 : D₂₁ ≠ C₁ := by
    rintro rfl
    exact hnot_same_B1 D₂₁ (by rwa [add_comm])
      ⟨by rw [add_comm B₁ A₁]; exact h11C1, by rw [add_comm B₁ A₂]; exact h21D⟩
  have h21_eq_C2 : D₂₁ = C₂ := by
    rcases Finset.mem_insert.mp (hABcomp ▸ hD21m : D₂₁ ∈ ({C₁, C₂} : Finset _)) with h | h
    · exact False.elim (h21_ne_C1 h)
    · exact Finset.mem_singleton.mp h
  have h21C2 : A₂ + B₁ ⊆ C₂ := h21_eq_C2 ▸ h21D
  obtain ⟨D₂₂, ⟨hD22m, h22D⟩, _⟩ := existsUnique_dComponent_of_subset hp h10 (hA2ne.add hB2ne)
    (Finset.add_subset_add (mem_dComponents.mp hA2m).2.1 (mem_dComponents.mp hB2m).2.1)
    (hA2ap.add hB2ap)
  have h22_ne_C2 : D₂₂ ≠ C₂ := by
    rintro rfl
    exact hnot_same_B2 D₂₂ (by rwa [add_comm])
      ⟨by rw [add_comm B₂ A₁]; exact h12C2, by rw [add_comm B₂ A₂]; exact h22D⟩
  have h22_eq_C1 : D₂₂ = C₁ := by
    rcases Finset.mem_insert.mp (hABcomp ▸ hD22m : D₂₂ ∈ ({C₁, C₂} : Finset _)) with h | h
    · exact h
    · exact False.elim (h22_ne_C2 (Finset.mem_singleton.mp h))
  have h22C1 : A₂ + B₂ ⊆ C₁ := h22_eq_C1 ▸ h22D
  have hAU : A = A₁ ∪ A₂ := by
    have hb := biUnion_dComponents hp A 1; rw [hAcomp] at hb; simpa using hb.symm
  have hBU : B = B₁ ∪ B₂ := by
    have hb := biUnion_dComponents hp B 1; rw [hBcomp] at hb; simpa using hb.symm
  have hAB_union : A + B = ((A₁ + B₁) ∪ (A₂ + B₂)) ∪ ((A₂ + B₁) ∪ (A₁ + B₂)) := by
    rw [hAU, hBU, Finset.union_add, Finset.add_union, Finset.add_union]
    ext x; simp only [Finset.mem_union]; tauto
  have hdisj := pairwiseDisjoint_dComponents hp _ h10 hC1m hC2m hC12
  have hC1_eq : C₁ = (A₁ + B₁) ∪ (A₂ + B₂) := by
    refine Finset.Subset.antisymm (fun x hxC1 ↦ ?_) (Finset.union_subset h11C1 h22C1)
    have hxAB := (mem_dComponents.mp hC1m).2.1 hxC1; rw [hAB_union, Finset.mem_union] at hxAB
    rcases hxAB with hx1 | hx2
    · exact hx1
    · exact False.elim
        ((Finset.disjoint_left.mp hdisj) hxC1 ((Finset.union_subset h21C2 h12C2) hx2))
  have hC2_eq : C₂ = (A₂ + B₁) ∪ (A₁ + B₂) := by
    refine Finset.Subset.antisymm (fun x hxC2 ↦ ?_) (Finset.union_subset h21C2 h12C2)
    have hxAB := (mem_dComponents.mp hC2m).2.1 hxC2; rw [hAB_union, Finset.mem_union] at hxAB
    rcases hxAB with hx1 | hx2
    · exact False.elim
        ((Finset.disjoint_left.mp hdisj) ((Finset.union_subset h11C1 h22C1) hx1) hxC2)
    · exact hx2
  rw [← hC1_eq, ← hC2_eq]; exact ⟨hC12, hABcomp⟩

/-- **Lemma 7** (`main.tex:391-395`): suppose `|A|, |B| ≥ 3`, `7 ≤ |A + B| = |A| + |B| ≤ p - 4`,
`A₁, A₂` are the two distinct `1`-components of `A`, `B₁, B₂` are the two distinct `1`-components
of `B`, and `B` is not an almost-progression. Then the `1`-components of `A + B` are
`(A₁ + B₁) ∪ (A₂ + B₂)` and `(A₂ + B₁) ∪ (A₁ + B₂)`, and these two sets are distinct. -/
theorem lemma_7 {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (h7 : 7 ≤ #(A + B)) (hAB : #(A + B) = #A + #B) (hsum : #A + #B ≤ p - 4)
    {A₁ A₂ B₁ B₂ : Finset (ZMod p)}
    (hAcomp : have : NeZero p := ⟨hp.ne_zero⟩; dComponents A 1 = {A₁, A₂})
    (hA12 : A₁ ≠ A₂)
    (hBcomp : have : NeZero p := ⟨hp.ne_zero⟩; dComponents B 1 = {B₁, B₂})
    (hB12 : B₁ ≠ B₂)
    (hBnot_almost : ¬ IsAlmostArithProg B) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ((A₁ + B₁) ∪ (A₂ + B₂)) ≠ ((A₂ + B₁) ∪ (A₁ + B₂)) ∧
      dComponents (A + B) 1 = {(A₁ + B₁) ∪ (A₂ + B₂), (A₂ + B₁) ∪ (A₁ + B₂)} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases le_total #A₂ #A₁ with hAmax | hAmin <;> rcases le_total #B₂ #B₁ with hBmax | hBmin
  · exact lemma_7_ordered hp hA3 hB3 h7 hAB hsum hAcomp hA12 hBcomp hB12 hBnot_almost hAmax hBmax
  · obtain ⟨hne, heq⟩ := lemma_7_ordered hp hA3 hB3 h7 hAB hsum hAcomp hA12
      (by rw [hBcomp, Finset.pair_comm]) hB12.symm hBnot_almost hAmax hBmin
    refine ⟨fun h' ↦ hne ?_, ?_⟩
    · rw [Finset.union_comm (A₁ + B₂) (A₂ + B₁), Finset.union_comm (A₂ + B₂) (A₁ + B₁)]
      exact h'.symm
    · rw [heq, Finset.union_comm (A₁ + B₂) (A₂ + B₁), Finset.union_comm (A₂ + B₂) (A₁ + B₁),
        Finset.pair_comm]
  · obtain ⟨hne, heq⟩ := lemma_7_ordered hp hA3 hB3 h7 hAB hsum (by rw [hAcomp, Finset.pair_comm])
      hA12.symm hBcomp hB12 hBnot_almost hAmin hBmax
    exact ⟨hne.symm, by rw [heq, Finset.pair_comm]⟩
  · obtain ⟨hne, heq⟩ := lemma_7_ordered hp hA3 hB3 h7 hAB hsum (by rw [hAcomp, Finset.pair_comm])
      hA12.symm (by rw [hBcomp, Finset.pair_comm]) hB12.symm hBnot_almost hAmin hBmin
    refine ⟨fun h' ↦ hne ?_, ?_⟩
    · rwa [Finset.union_comm (A₁ + B₁) (A₂ + B₂), Finset.union_comm (A₂ + B₁) (A₁ + B₂)] at h'
    · rw [heq, Finset.union_comm (A₁ + B₁) (A₂ + B₂), Finset.union_comm (A₂ + B₁) (A₁ + B₂)]

end

end Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000
