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

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Definitions, `d`-Components, and Observations (I)–(V)

This module defines the core combinatorial predicates used in Hamidoune and Rødseth (2000),
*An inverse theorem mod $p$* (`main.tex` Sections 1–2) and develops the theory of `d`-components
and Observations (I)–(V):

* `IsAlmostArithProgWith A d` / `IsAlmostArithProg A`: a finset `A` is a `d`-progression or a
  `d`-progression with one term removed (`main.tex:31`).
* `IsDoubleArithProgWith A d` / `IsDoubleArithProg A`: a finset `A` is the union of two
  `d`-progressions (`main.tex:31`).
* `IsComponentWith Y A d` and `dComponents A d`: maximal `d`-progressions contained in `A`
  (`main.tex:98-103`), with unique partition (`biUnion_dComponents`, `pairwiseDisjoint_dComponents`,
  `card_eq_sum_dComponents`, `existsUnique_dComponent_of_subset`).
* Observations `(I)`–`(V)` (`observation_I`–`observation_V`) and sumsets of almost-progressions
  (`isArithProgWith_add_of_isAlmostArithProgWith`).
-/

namespace Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000

public section

open Finset
open scoped Pointwise

/-! ### 1. Almost-progressions and double-progressions -/

section AlmostAndDouble

variable {M : Type*} [AddCommMonoid M] [DecidableEq M]

/-- A finite set `A` is an *almost-progression with difference `d`* (`main.tex:31`) if it is a
`d`-progression or a `d`-progression with one term removed. -/
@[expose, nolint defsWithUnderscore]
def IsAlmostArithProgWith (A : Finset M) (d : M) : Prop :=
  A.IsArithProgWith d ∨ ∃ P : Finset M, P.IsArithProgWith d ∧ ∃ x ∈ P, A = P.erase x

/-- Definitional unfolding of `IsAlmostArithProgWith`. -/
theorem isAlmostArithProgWith_def (A : Finset M) (d : M) :
    IsAlmostArithProgWith A d =
      (A.IsArithProgWith d ∨ ∃ P : Finset M, P.IsArithProgWith d ∧ ∃ x ∈ P, A = P.erase x) :=
  rfl

/-- Characterization of `IsAlmostArithProgWith`. -/
theorem isAlmostArithProgWith_iff {A : Finset M} {d : M} :
    IsAlmostArithProgWith A d ↔
      A.IsArithProgWith d ∨ ∃ P : Finset M, P.IsArithProgWith d ∧ ∃ x ∈ P, A = P.erase x :=
  Iff.rfl

/-- A finite set `A` is an *almost-progression* if it is an almost `d`-progression for some `d`. -/
@[expose, nolint defsWithUnderscore]
def IsAlmostArithProg (A : Finset M) : Prop :=
  ∃ d : M, IsAlmostArithProgWith A d

/-- Definitional unfolding of `IsAlmostArithProg`. -/
theorem isAlmostArithProg_def (A : Finset M) :
    IsAlmostArithProg A = ∃ d : M, IsAlmostArithProgWith A d := rfl

/-- Characterization of `IsAlmostArithProg`. -/
theorem isAlmostArithProg_iff {A : Finset M} :
    IsAlmostArithProg A ↔ ∃ d : M, IsAlmostArithProgWith A d := Iff.rfl

/-- Every `d`-progression is an almost `d`-progression (`main.tex:31`). -/
theorem isAlmostArithProgWith_of_isArithProgWith {A : Finset M} {d : M}
    (hA : A.IsArithProgWith d) : IsAlmostArithProgWith A d :=
  Or.inl hA

/-- A finite set `A` is a *double-progression with difference `d`* (`main.tex:31`) if it is the
union of two `d`-progressions. -/
@[expose, nolint defsWithUnderscore]
def IsDoubleArithProgWith (A : Finset M) (d : M) : Prop :=
  ∃ P₁ P₂ : Finset M, P₁.IsArithProgWith d ∧ P₂.IsArithProgWith d ∧ A = P₁ ∪ P₂

/-- Definitional unfolding of `IsDoubleArithProgWith`. -/
theorem isDoubleArithProgWith_def (A : Finset M) (d : M) :
    IsDoubleArithProgWith A d =
      ∃ P₁ P₂ : Finset M, P₁.IsArithProgWith d ∧ P₂.IsArithProgWith d ∧ A = P₁ ∪ P₂ :=
  rfl

/-- Characterization of `IsDoubleArithProgWith`. -/
theorem isDoubleArithProgWith_iff {A : Finset M} {d : M} :
    IsDoubleArithProgWith A d ↔
      ∃ P₁ P₂ : Finset M, P₁.IsArithProgWith d ∧ P₂.IsArithProgWith d ∧ A = P₁ ∪ P₂ :=
  Iff.rfl

/-- A finite set `A` is a *double-progression* if it is a double `d`-progression for some `d`. -/
@[expose, nolint defsWithUnderscore]
def IsDoubleArithProg (A : Finset M) : Prop :=
  ∃ d : M, IsDoubleArithProgWith A d

/-- Definitional unfolding of `IsDoubleArithProg`. -/
theorem isDoubleArithProg_def (A : Finset M) :
    IsDoubleArithProg A = ∃ d : M, IsDoubleArithProgWith A d := rfl

/-- Characterization of `IsDoubleArithProg`. -/
theorem isDoubleArithProg_iff {A : Finset M} :
    IsDoubleArithProg A ↔ ∃ d : M, IsDoubleArithProgWith A d := Iff.rfl

/-- Every `d`-progression is a double `d`-progression. -/
theorem isDoubleArithProgWith_of_isArithProgWith {A : Finset M} {d : M}
    (hA : A.IsArithProgWith d) : IsDoubleArithProgWith A d :=
  ⟨A, A, hA, hA, (Finset.union_self A).symm⟩

/-- An empty set is a `d`-progression, hence an almost `d`-progression. -/
theorem isAlmostArithProgWith_empty (d : M) : IsAlmostArithProgWith (∅ : Finset M) d :=
  Or.inl (Finset.isArithProgWith_empty d)

/-- Every singleton is an almost `d`-progression for every `d`. -/
theorem isAlmostArithProgWith_singleton (x d : M) : IsAlmostArithProgWith ({x} : Finset M) d :=
  Or.inl (Finset.isArithProgWith_singleton x d)

/-- For a nonempty set `A`, being a double `d`-progression is equivalent to being the union of
two nonempty `d`-progressions. -/
theorem isDoubleArithProgWith_iff_nonempty {A : Finset M} (hA : A.Nonempty) {d : M} :
    IsDoubleArithProgWith A d ↔
      ∃ P₁ P₂ : Finset M, P₁.Nonempty ∧ P₂.Nonempty ∧
        P₁.IsArithProgWith d ∧ P₂.IsArithProgWith d ∧ A = P₁ ∪ P₂ := by
  constructor
  · rintro ⟨P₁, P₂, h1, h2, rfl⟩
    by_cases hp1 : P₁.Nonempty
    · by_cases hp2 : P₂.Nonempty
      · exact ⟨P₁, P₂, hp1, hp2, h1, h2, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hp2
        subst hp2
        exact ⟨P₁, P₁, hp1, hp1, h1, h1, by simp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hp1
      subst hp1
      simp only [Finset.empty_union] at hA ⊢
      exact ⟨P₂, P₂, hA, hA, h2, h2, by simp⟩
  · rintro ⟨P₁, P₂, _, _, h1, h2, hU⟩
    exact ⟨P₁, P₂, h1, h2, hU⟩

end AlmostAndDouble

section GroupInvariance

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Translation preserves `IsAlmostArithProgWith`. -/
theorem isAlmostArithProgWith_vadd {c : G} {A : Finset G} {d : G}
    (hA : IsAlmostArithProgWith A d) : IsAlmostArithProgWith (c +ᵥ A) d := by
  rcases hA with h | ⟨P, hP, x, hx, rfl⟩
  · exact Or.inl (h.vadd c)
  · refine Or.inr ⟨c +ᵥ P, hP.vadd c, c + x, Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩, ?_⟩
    ext y
    simp only [Finset.mem_vadd_finset, Finset.mem_erase, vadd_eq_add]
    constructor
    · rintro ⟨z, ⟨hzx, hzP⟩, rfl⟩
      exact ⟨fun h ↦ hzx (add_left_cancel h), z, hzP, rfl⟩
    · rintro ⟨hy, z, hzP, rfl⟩
      exact ⟨z, ⟨fun h ↦ hy (congrArg (c + ·) h), hzP⟩, rfl⟩

/-- Translation invariance of `IsAlmostArithProgWith`. -/
@[simp]
theorem isAlmostArithProgWith_vadd_iff {c : G} {A : Finset G} {d : G} :
    IsAlmostArithProgWith (c +ᵥ A) d ↔ IsAlmostArithProgWith A d :=
  ⟨fun h ↦ by simpa [vadd_vadd] using isAlmostArithProgWith_vadd (c := -c) h,
    isAlmostArithProgWith_vadd⟩

/-- Translation invariance of `IsAlmostArithProg`. -/
@[simp]
theorem isAlmostArithProg_vadd_iff {c : G} {A : Finset G} :
    IsAlmostArithProg (c +ᵥ A) ↔ IsAlmostArithProg A :=
  exists_congr fun _ ↦ isAlmostArithProgWith_vadd_iff

/-- Translation preserves `IsDoubleArithProgWith`. -/
theorem isDoubleArithProgWith_vadd {c : G} {A : Finset G} {d : G}
    (hA : IsDoubleArithProgWith A d) : IsDoubleArithProgWith (c +ᵥ A) d := by
  rcases hA with ⟨P₁, P₂, h1, h2, rfl⟩
  exact ⟨c +ᵥ P₁, c +ᵥ P₂, h1.vadd c, h2.vadd c, Finset.vadd_finset_union⟩

/-- Translation invariance of `IsDoubleArithProgWith`. -/
@[simp]
theorem isDoubleArithProgWith_vadd_iff {c : G} {A : Finset G} {d : G} :
    IsDoubleArithProgWith (c +ᵥ A) d ↔ IsDoubleArithProgWith A d :=
  ⟨fun h ↦ by simpa [vadd_vadd] using isDoubleArithProgWith_vadd (c := -c) h,
    isDoubleArithProgWith_vadd⟩

/-- Translation invariance of `IsDoubleArithProg`. -/
@[simp]
theorem isDoubleArithProg_vadd_iff {c : G} {A : Finset G} :
    IsDoubleArithProg (c +ᵥ A) ↔ IsDoubleArithProg A :=
  exists_congr fun _ ↦ isDoubleArithProgWith_vadd_iff

/-- Difference reversal `d ↦ -d` preserves `IsDoubleArithProgWith`. -/
theorem isDoubleArithProgWith_neg_right {A : Finset G} {d : G} :
    IsDoubleArithProgWith A (-d) ↔ IsDoubleArithProgWith A d := by
  simp only [IsDoubleArithProgWith, Finset.isArithProgWith_neg_right]

/-- Difference reversal `d ↦ -d` preserves `IsAlmostArithProgWith`. -/
theorem isAlmostArithProgWith_neg_right {A : Finset G} {d : G} :
    IsAlmostArithProgWith A (-d) ↔ IsAlmostArithProgWith A d := by
  simp only [IsAlmostArithProgWith, Finset.isArithProgWith_neg_right]

omit [DecidableEq G] in
/-- An additive equivalence `e : G ≃+ H` maps `d`-progressions to `(e d)`-progressions. -/
theorem isArithProgWith_image_addEquiv_iff {H : Type*} [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) {A : Finset G} {d : G} :
    (A.image e).IsArithProgWith (e d) ↔ A.IsArithProgWith d := by
  rw [Finset.isArithProgWith_iff, Finset.isArithProgWith_iff, Finset.coe_image]
  exact e.isArithProgWith_image_iff

/-- An additive equivalence `e : G ≃+ H` preserves `IsAlmostArithProgWith`. -/
theorem isAlmostArithProgWith_image_addEquiv_iff {H : Type*} [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) {A : Finset G} {d : G} :
    IsAlmostArithProgWith (A.image e) (e d) ↔ IsAlmostArithProgWith A d := by
  constructor
  · rintro (h | ⟨P, hP, x, hx, hA⟩)
    · exact Or.inl ((isArithProgWith_image_addEquiv_iff e).mp h)
    · refine Or.inr ⟨P.image e.symm, ?_, e.symm x, Finset.mem_image_of_mem _ hx, ?_⟩
      · have he : (P.image e.symm).image e = P := by ext y; simp
        rw [← isArithProgWith_image_addEquiv_iff e, he]
        exact hP
      · ext z
        have hz : e z ∈ A.image e ↔ z ∈ A := by simp
        rw [← hz, hA]
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, hzP⟩
          refine ⟨fun h ↦ hne (by rw [h]; simp), e z, hzP, by simp⟩
        · rintro ⟨hne, a, haP, ha⟩
          refine ⟨fun h ↦ hne ?_, ?_⟩
          · rw [← ha, ← h]; simp [ha]
          · have : e z = a := by rw [← ha]; simp
            rwa [this]
  · rintro (h | ⟨P, hP, x, hx, rfl⟩)
    · exact Or.inl ((isArithProgWith_image_addEquiv_iff e).mpr h)
    · refine Or.inr ⟨P.image e, (isArithProgWith_image_addEquiv_iff e).mpr hP,
        e x, Finset.mem_image_of_mem _ hx, ?_⟩
      ext z
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨hane, haP⟩, rfl⟩
        exact ⟨fun h ↦ hane (e.injective h), a, haP, rfl⟩
      · rintro ⟨hzne, a, haP, rfl⟩
        exact ⟨a, ⟨fun h ↦ hzne (congrArg e h), haP⟩, rfl⟩

/-- An additive equivalence `e : G ≃+ H` preserves `IsDoubleArithProgWith`. -/
theorem isDoubleArithProgWith_image_addEquiv_iff {H : Type*} [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) {A : Finset G} {d : G} :
    IsDoubleArithProgWith (A.image e) (e d) ↔ IsDoubleArithProgWith A d := by
  constructor
  · rintro ⟨P₁, P₂, h1, h2, hA⟩
    refine ⟨P₁.image e.symm, P₂.image e.symm, ?_, ?_, ?_⟩
    · have h : (P₁.image e.symm).image e = P₁ := by ext y; simp
      rwa [← isArithProgWith_image_addEquiv_iff e, h]
    · have h : (P₂.image e.symm).image e = P₂ := by ext y; simp
      rwa [← isArithProgWith_image_addEquiv_iff e, h]
    · ext z
      have hz : e z ∈ A.image e ↔ z ∈ A := by simp
      rw [← hz, hA]
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hz1 | hz2)
        · exact Or.inl ⟨e z, hz1, by simp⟩
        · exact Or.inr ⟨e z, hz2, by simp⟩
      · rintro (⟨a, ha1, rfl⟩ | ⟨a, ha2, rfl⟩)
        · exact Or.inl (by simpa using ha1)
        · exact Or.inr (by simpa using ha2)
  · rintro ⟨P₁, P₂, h1, h2, rfl⟩
    exact ⟨P₁.image e, P₂.image e,
      (isArithProgWith_image_addEquiv_iff e).mpr h1,
      (isArithProgWith_image_addEquiv_iff e).mpr h2, Finset.image_union _ _⟩

end GroupInvariance

/-! ### 2. `ZMod p` structure for progressions, almost-progressions, and components -/

section ZModStructure

/-- In `ZMod p` (`p` prime, `d ≠ 0`), `i ↦ a + i • d` is injective on `{0, ..., p - 1}`. -/
theorem add_nsmul_eq_iff_of_lt {p : ℕ} (hp : p.Prime) (a : ZMod p) {d : ZMod p} (hd : d ≠ 0)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    a + i • d = a + j • d ↔ i = j := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro heq
    have h1 : (i : ZMod p) * d = (j : ZMod p) * d := by
      simpa [nsmul_eq_mul] using add_left_cancel heq
    have h2 : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hd h1
    have h3 := congrArg ZMod.val h2
    simpa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using h3
  · rintro rfl
    rfl

/-- In `ZMod p`, a `0`-progression has cardinality at most `1`. -/
theorem card_le_one_of_isArithProgWith_zero {p : ℕ} {A : Finset (ZMod p)}
    (hA : A.IsArithProgWith 0) : #A ≤ 1 := by
  rw [Finset.isArithProgWith_iff_exists_addArithProg] at hA
  rcases hA with ⟨a, k, rfl⟩
  have hsub : Finset.addArithProg a 0 k ⊆ {a} := by
    intro x hx
    rw [Finset.mem_addArithProg] at hx
    rcases hx with ⟨i, _, rfl⟩
    simp
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)

/-- In `ZMod p`, if `#A ≥ 2` and `A` is a `d`-progression, then `d ≠ 0`. -/
theorem ne_zero_of_isArithProgWith_of_two_le_card {p : ℕ} {A : Finset (ZMod p)} {d : ZMod p}
    (hA2 : 2 ≤ #A) (hA : A.IsArithProgWith d) : d ≠ 0 := by
  rintro rfl
  have := card_le_one_of_isArithProgWith_zero hA
  omega

/-- In `ZMod p`, if `#A ≥ 2` and `A` is an almost `d`-progression, then `d ≠ 0`. -/
theorem ne_zero_of_isAlmostArithProgWith_of_two_le_card {p : ℕ} {A : Finset (ZMod p)} {d : ZMod p}
    (hA2 : 2 ≤ #A) (hA : IsAlmostArithProgWith A d) : d ≠ 0 := by
  rintro rfl
  rcases hA with h | ⟨P, hP, x, _, rfl⟩
  · have := card_le_one_of_isArithProgWith_zero h
    omega
  · have := card_le_one_of_isArithProgWith_zero hP
    have := Finset.card_erase_le (s := P) (a := x)
    omega

/-- In `ZMod p`, if `#A ≥ 3` and `A` is a double `d`-progression, then `d ≠ 0`. -/
theorem ne_zero_of_isDoubleArithProgWith_of_three_le_card {p : ℕ} {A : Finset (ZMod p)} {d : ZMod p}
    (hA3 : 3 ≤ #A) (hA : IsDoubleArithProgWith A d) : d ≠ 0 := by
  rintro rfl
  rcases hA with ⟨P₁, P₂, h1, h2, rfl⟩
  have h1c := card_le_one_of_isArithProgWith_zero h1
  have h2c := card_le_one_of_isArithProgWith_zero h2
  have hu := Finset.card_union_le P₁ P₂
  omega

/-- Every almost-progression in `ZMod p` (`p` prime) is a double-progression with the same
difference (`main.tex:31`). -/
theorem isDoubleArithProgWith_of_isAlmostArithProgWith {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} {d : ZMod p} (hA : IsAlmostArithProgWith A d) :
    IsDoubleArithProgWith A d := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hA with h | ⟨P, hP, x, hx, hAeq⟩
  · exact isDoubleArithProgWith_of_isArithProgWith h
  · subst hAeq
    by_cases hd : d = 0
    · subst hd
      have hP1 : #P ≤ 1 := card_le_one_of_isArithProgWith_zero hP
      have hPne : P.Nonempty := ⟨x, hx⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm hP1 (Finset.one_le_card.mpr hPne))
      have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx)
      rw [hy, hxy, Finset.erase_singleton]
      exact ⟨∅, ∅, Finset.isArithProgWith_empty 0, Finset.isArithProgWith_empty 0, by simp⟩
    · set k := #P
      have hk_le : k ≤ p := by simpa [k] using Finset.card_le_univ P
      obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp hd).mp hP
      change P = Finset.addArithProg a d k at ha
      have hx' : x ∈ Finset.addArithProg a d k := ha ▸ hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_addArithProg.mp hx'
      refine ⟨Finset.addArithProg a d i,
        Finset.addArithProg (a + (i + 1) • d) d (k - i - 1), ?_, ?_, ?_⟩
      · rw [Finset.isArithProgWith_iff_exists_addArithProg]
        exact ⟨a, i, rfl⟩
      · rw [Finset.isArithProgWith_iff_exists_addArithProg]
        exact ⟨a + (i + 1) • d, k - i - 1, rfl⟩
      · rw [ha]
        ext y
        simp only [Finset.mem_erase, Finset.mem_addArithProg, Finset.mem_union]
        constructor
        · rintro ⟨hyne, j, hj, rfl⟩
          have hne_ji : j ≠ i := fun h ↦ hyne (h ▸ rfl)
          rcases Nat.lt_trichotomy j i with hlt | heq | hgt
          · exact Or.inl ⟨j, hlt, rfl⟩
          · exact absurd heq hne_ji
          · refine Or.inr ⟨j - (i + 1), by omega, ?_⟩
            rw [add_assoc, ← add_nsmul, show i + 1 + (j - (i + 1)) = j by omega]
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
          · refine ⟨?_, j, by omega, rfl⟩
            intro heq
            have hji := (add_nsmul_eq_iff_of_lt hp a hd (by omega) (by omega)).mp heq
            omega
          · refine ⟨?_, i + 1 + j, by omega, ?_⟩
            · intro heq
              have heq' : a + (i + 1 + j) • d = a + i • d := by
                rw [add_nsmul, ← add_assoc]
                exact heq
              have hji := (add_nsmul_eq_iff_of_lt hp a hd (by omega) (by omega)).mp heq'
              omega
            · rw [add_nsmul, add_assoc]

/-- Characterization of almost `d`-progressions in `ZMod p` (`#A < p`, `d ≠ 0`) as erasing one
element from `addArithProg a d (#A + 1)`. -/
theorem isAlmostArithProgWith_iff_exists_erase {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hA_lt : #A < p) {d : ZMod p} (hd : d ≠ 0) :
    IsAlmostArithProgWith A d ↔
      ∃ a : ZMod p, ∃ i : ℕ, i < #A + 1 ∧
        A = (Finset.addArithProg a d (#A + 1)).erase (a + i • d) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro (h | ⟨P, hP, x, hx, hAeq⟩)
    · obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp hd).mp h
      refine ⟨a, #A, Nat.lt_succ_self #A, ?_⟩
      rw [Finset.addArithProg_succ, Finset.erase_insert]
      · exact ha
      · intro hmem
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_addArithProg.mp hmem
        have := (add_nsmul_eq_iff_of_lt hp a hd (by omega) hA_lt).mp hjeq
        omega
    · have hP_card : #P = #A + 1 := by
        have := Finset.card_erase_add_one hx
        rw [← hAeq] at this
        omega
      obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp hd).mp hP
      rw [hP_card] at ha
      have hx' : x ∈ Finset.addArithProg a d (#A + 1) := ha ▸ hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_addArithProg.mp hx'
      refine ⟨a, i, hi, ?_⟩
      calc
        A = P.erase (a + i • d) := hAeq
        _ = (Finset.addArithProg a d (#A + 1)).erase (a + i • d) := by rw [ha]
  · rintro ⟨a, i, hi, hAeq⟩
    refine Or.inr ⟨Finset.addArithProg a d (#A + 1), ?_, a + i • d, ?_, hAeq⟩
    · rw [Finset.isArithProgWith_iff_exists_addArithProg]
      exact ⟨a, #A + 1, rfl⟩
    · exact Finset.mem_addArithProg.mpr ⟨i, hi, rfl⟩

/-- A `d`-component of `A` (`main.tex:98-102`) is a nonempty maximal `d`-progression contained in
`A`. -/
@[expose, nolint defsWithUnderscore]
def IsComponentWith {M : Type*} [AddCommMonoid M]
    (Y A : Finset M) (d : M) : Prop :=
  Y.Nonempty ∧ Y ⊆ A ∧ Y.IsArithProgWith d ∧
    ∀ C : Finset M, C.IsArithProgWith d → Y ⊆ C → C ⊆ A → Y = C

/-- Definitional unfolding of `IsComponentWith`. -/
theorem isComponentWith_def {M : Type*} [AddCommMonoid M] (Y A : Finset M) (d : M) :
    IsComponentWith Y A d =
      (Y.Nonempty ∧ Y ⊆ A ∧ Y.IsArithProgWith d ∧
        ∀ C : Finset M, C.IsArithProgWith d → Y ⊆ C → C ⊆ A → Y = C) :=
  rfl

/-- Characterization of `IsComponentWith`. -/
theorem isComponentWith_iff {M : Type*} [AddCommMonoid M] {Y A : Finset M} {d : M} :
    IsComponentWith Y A d ↔
      Y.Nonempty ∧ Y ⊆ A ∧ Y.IsArithProgWith d ∧
        ∀ C : Finset M, C.IsArithProgWith d → Y ⊆ C → C ⊆ A → Y = C :=
  Iff.rfl

/-- The finset of all `d`-components of `A : Finset (ZMod p)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dComponents {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (d : ZMod p) :
    Finset (Finset (ZMod p)) :=
  by classical exact Finset.univ.filter (fun Y ↦ IsComponentWith Y A d)

/-- Membership characterization for `dComponents`. -/
@[simp]
theorem mem_dComponents {p : ℕ} [NeZero p] {A Y : Finset (ZMod p)} {d : ZMod p} :
    Y ∈ dComponents A d ↔ IsComponentWith Y A d := by
  classical
  simp [dComponents]

/-- Translation preserves `IsComponentWith`. -/
theorem isComponentWith_vadd_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (c : G) {Y A : Finset G} {d : G} :
    IsComponentWith (c +ᵥ Y) (c +ᵥ A) d ↔ IsComponentWith Y A d := by
  have hvsub : ∀ (x : G) (S T : Finset G), x +ᵥ S ⊆ x +ᵥ T ↔ S ⊆ T := by
    intro x S T
    constructor
    · intro h y hy
      have := h (Finset.mem_vadd_finset.mpr ⟨y, hy, rfl⟩)
      obtain ⟨z, hz, heq⟩ := Finset.mem_vadd_finset.mp this
      exact (add_left_cancel heq) ▸ hz
    · exact Finset.vadd_finset_subset_vadd_finset
  have hvinj : ∀ (x : G) (S T : Finset G), x +ᵥ S = x +ᵥ T → S = T := by
    intro x S T h
    have h1 := congrArg ((-x) +ᵥ ·) h
    simpa [vadd_vadd] using h1
  refine ⟨?_, ?_⟩
  · rintro ⟨hYne, hYA, hYap, hmax⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [Finset.vadd_finset_nonempty] at hYne
    · exact (hvsub c Y A).mp hYA
    · exact Finset.isArithProgWith_vadd_iff.mp hYap
    · intro C hCap hYC hCA
      exact hvinj c Y C
        (hmax (c +ᵥ C) (hCap.vadd c) ((hvsub c Y C).mpr hYC) ((hvsub c C A).mpr hCA))
  · rintro ⟨hYne, hYA, hYap, hmax⟩
    refine ⟨Finset.vadd_finset_nonempty.mpr hYne, (hvsub c Y A).mpr hYA, hYap.vadd c, ?_⟩
    intro C hCap hYC hCA
    have hYC' : Y ⊆ (-c) +ᵥ C := by
      simpa [vadd_vadd] using (hvsub (-c) (c +ᵥ Y) C).mpr hYC
    have hCA' : (-c) +ᵥ C ⊆ A := by
      simpa [vadd_vadd] using (hvsub (-c) C (c +ᵥ A)).mpr hCA
    have h := hmax ((-c) +ᵥ C) (hCap.vadd (-c)) hYC' hCA'
    calc
      c +ᵥ Y = c +ᵥ ((-c) +ᵥ C) := by rw [h]
      _ = C := by simp [vadd_vadd]

/-- An additive equivalence preserves `IsComponentWith`. -/
theorem isComponentWith_image_addEquiv_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (e : G ≃+ H) {Y A : Finset G} {d : G} :
    IsComponentWith (Y.image e) (A.image e) (e d) ↔ IsComponentWith Y A d := by
  classical
  constructor
  · rintro ⟨hYne, hYA, hYap, hmax⟩
    refine ⟨Finset.image_nonempty.mp hYne, ?_,
      (isArithProgWith_image_addEquiv_iff e).mp hYap, ?_⟩
    · intro y hy
      have := hYA (Finset.mem_image_of_mem e hy)
      simpa [Finset.mem_image] using this
    · intro C hCap hYC hCA
      have h := hmax (C.image e) ((isArithProgWith_image_addEquiv_iff e).mpr hCap)
        (Finset.image_subset_image hYC) (Finset.image_subset_image hCA)
      ext x
      have hx : e x ∈ Y.image e ↔ e x ∈ C.image e := by rw [h]
      simpa using hx
  · rintro ⟨hYne, hYA, hYap, hmax⟩
    refine ⟨hYne.image e, Finset.image_subset_image hYA,
      (isArithProgWith_image_addEquiv_iff e).mpr hYap, ?_⟩
    intro C hCap hYC hCA
    have hCsub : C.image e.symm ⊆ A := by
      intro x hx
      obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp hx
      have := hCA hyC
      obtain ⟨a, haA, ha⟩ := Finset.mem_image.mp this
      simpa [← ha] using haA
    have hYC' : Y ⊆ C.image e.symm := by
      intro y hy
      exact Finset.mem_image.mpr ⟨e y, hYC (Finset.mem_image_of_mem e hy), by simp⟩
    have hCap' : (C.image e.symm).IsArithProgWith d := by
      have he : (C.image e.symm).image e = C := by ext z; simp
      rw [← isArithProgWith_image_addEquiv_iff e, he]
      exact hCap
    have h := hmax (C.image e.symm) hCap' hYC' hCsub
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hYC (Finset.mem_image_of_mem e hy)
    · intro hz
      have : e.symm z ∈ Y := h ▸ Finset.mem_image_of_mem e.symm hz
      exact Finset.mem_image.mpr ⟨e.symm z, this, by simp⟩

end ZModStructure

/-! ### 3. Unions of intersecting or adjacent progressions in `ZMod p` -/

section UnionProgressions

private lemma add_pair_eq_union_vadd {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (A : Finset M) (d : M) : A + ({0, d} : Finset M) = A ∪ (d +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases hb with rfl | rfl
    · exact Or.inl (by simpa using ha)
    · exact Or.inr ⟨a, ha, add_comm _ a⟩
  · rintro (hx | ⟨a, ha, rfl⟩)
    · exact ⟨x, hx, 0, Or.inl rfl, add_zero x⟩
    · exact ⟨a, ha, d, Or.inr rfl, add_comm a d⟩

private lemma mem_Ico_image_zmod_iff {p n k : ℕ} (_hk : n + k ≤ p) {x : ZMod p} :
    x ∈ (Finset.Ico n (n + k)).image (Nat.cast : ℕ → ZMod p) ↔
      x ∈ Finset.addArithProg (n : ZMod p) 1 k := by
  simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_addArithProg, nsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨m, ⟨hnm, hmk⟩, rfl⟩
    refine ⟨m - n, by omega, ?_⟩
    norm_cast; rw [show n + (m - n) = m by omega]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨n + i, ⟨by omega, by omega⟩, by norm_cast⟩

private lemma Ico_union_of_nonempty_inter {a b c d : ℕ}
    (hne : (Finset.Ico a b ∩ Finset.Ico c d).Nonempty) :
    Finset.Ico a b ∪ Finset.Ico c d = Finset.Ico (min a c) (max b d) := by
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_inter, Finset.mem_Ico, Finset.mem_Ico] at hz
  ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega

/-- If two `1`-progressions in `ZMod p` (`p` prime) intersect, their union is a
`1`-progression. -/
private lemma isArithProgWith_one_union_of_not_disjoint {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Finset (ZMod p)} (h1 : P₁.IsArithProgWith 1) (h2 : P₂.IsArithProgWith 1)
    (hne : (P₁ ∩ P₂).Nonempty) : (P₁ ∪ P₂).IsArithProgWith 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  by_cases huniv : P₁ ∪ P₂ = Finset.univ
  · rw [huniv, Finset.isArithProgWith_iff_exists_addArithProg]
    exact ⟨0, p, (ZMod.addArithProg_eq_univ_of_le 0 h10 le_rfl).symm⟩
  · have hex : ∃ z : ZMod p, z ∉ P₁ ∪ P₂ := by
      by_contra h; push Not at h; exact huniv (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨z, hz⟩ := hex
    set c : ZMod p := ((p - 1 : ℕ) : ZMod p) - z
    set Q₁ := c +ᵥ P₁; set Q₂ := c +ᵥ P₂
    suffices hQ : (Q₁ ∪ Q₂).IsArithProgWith 1 by
      rw [← Finset.vadd_finset_union] at hQ; exact Finset.isArithProgWith_vadd_iff.mp hQ
    have hQ1_ap : Q₁.IsArithProgWith 1 := h1.vadd c
    have hQ2_ap : Q₂.IsArithProgWith 1 := h2.vadd c
    have hp1_not : ((p - 1 : ℕ) : ZMod p) ∉ Q₁ ∪ Q₂ := by
      rw [← Finset.vadd_finset_union, Finset.mem_vadd_finset]
      rintro ⟨y, hy, hyc⟩
      apply hz
      have hyz : y = z := add_left_cancel (by
        dsimp [c]; rw [vadd_eq_add] at hyc; rw [hyc]; abel : c + y = c + z)
      exact hyz ▸ hy
    have hQne : (Q₁ ∩ Q₂).Nonempty := by
      obtain ⟨w, hw⟩ := hne; rw [Finset.mem_inter] at hw
      exact ⟨c + w, Finset.mem_inter.mpr
        ⟨Finset.mem_vadd_finset.mpr ⟨w, hw.1, rfl⟩, Finset.mem_vadd_finset.mpr ⟨w, hw.2, rfl⟩⟩⟩
    obtain ⟨a₁, ha₁⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hQ1_ap
    obtain ⟨a₂, ha₂⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hQ2_ap
    set k₁ := #Q₁; set k₂ := #Q₂
    change Q₁ = Finset.addArithProg a₁ 1 k₁ at ha₁
    change Q₂ = Finset.addArithProg a₂ 1 k₂ at ha₂
    set n₁ := a₁.val; set n₂ := a₂.val
    have hn1_lt : n₁ < p := ZMod.val_lt a₁
    have hn2_lt : n₂ < p := ZMod.val_lt a₂
    have ha1_cast : (n₁ : ZMod p) = a₁ := ZMod.natCast_zmod_val a₁
    have ha2_cast : (n₂ : ZMod p) = a₂ := ZMod.natCast_zmod_val a₂
    have hQ1_le : n₁ + k₁ ≤ p - 1 := by
      by_contra hgt; apply hp1_not; apply Finset.mem_union_left
      rw [ha₁, Finset.mem_addArithProg]
      refine ⟨p - 1 - n₁, by omega, ?_⟩
      rw [nsmul_eq_mul, mul_one, ← ha1_cast]; norm_cast; congr 1; omega
    have hQ2_le : n₂ + k₂ ≤ p - 1 := by
      by_contra hgt; apply hp1_not; apply Finset.mem_union_right
      rw [ha₂, Finset.mem_addArithProg]
      refine ⟨p - 1 - n₂, by omega, ?_⟩
      rw [nsmul_eq_mul, mul_one, ← ha2_cast]; norm_cast; congr 1; omega
    have hQ1_eq : Q₁ = (Finset.Ico n₁ (n₁ + k₁)).image (Nat.cast : ℕ → ZMod p) := by
      ext x; rw [mem_Ico_image_zmod_iff (by omega), ha1_cast, ← ha₁]
    have hQ2_eq : Q₂ = (Finset.Ico n₂ (n₂ + k₂)).image (Nat.cast : ℕ → ZMod p) := by
      ext x; rw [mem_Ico_image_zmod_iff (by omega), ha2_cast, ← ha₂]
    have hIco_ne : (Finset.Ico n₁ (n₁ + k₁) ∩ Finset.Ico n₂ (n₂ + k₂)).Nonempty := by
      obtain ⟨w, hw⟩ := hQne
      rw [Finset.mem_inter, hQ1_eq, hQ2_eq, Finset.mem_image, Finset.mem_image] at hw
      obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, hji⟩⟩ := hw
      have hi_lt : i < p := by rw [Finset.mem_Ico] at hi; omega
      have hj_lt : j < p := by rw [Finset.mem_Ico] at hj; omega
      have hij : j = i := by
        simpa [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hi_lt] using
          congrArg ZMod.val hji
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, hij ▸ hj⟩⟩
    have hU : Q₁ ∪ Q₂ =
        (Finset.Ico (min n₁ n₂) (max (n₁ + k₁) (n₂ + k₂))).image (Nat.cast : ℕ → ZMod p) := by
      rw [hQ1_eq, hQ2_eq, ← Finset.image_union, Ico_union_of_nonempty_inter hIco_ne]
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    refine ⟨((min n₁ n₂ : ℕ) : ZMod p), max (n₁ + k₁) (n₂ + k₂) - min n₁ n₂, ?_⟩
    rw [hU]; ext x
    have hle_max : min n₁ n₂ + (max (n₁ + k₁) (n₂ + k₂) - min n₁ n₂) =
        max (n₁ + k₁) (n₂ + k₂) := by omega
    have hx_iff := mem_Ico_image_zmod_iff
      (p := p) (n := min n₁ n₂) (k := max (n₁ + k₁) (n₂ + k₂) - min n₁ n₂) (by omega) (x := x)
    rwa [hle_max] at hx_iff

/-- If two `d`-progressions in `ZMod p` (`p` prime, `d ≠ 0`) intersect, their union is a
`d`-progression. -/
theorem isArithProgWith_union_of_not_disjoint {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (h1 : P₁.IsArithProgWith d) (h2 : P₂.IsArithProgWith d)
    (hne : (P₁ ∩ P₂).Nonempty) : (P₁ ∪ P₂).IsArithProgWith d := by
  let e := ZMod.mulLeftAddEquiv hp hd
  have he1 : e.symm d = 1 := by
    have : Fact p.Prime := ⟨hp⟩; simp [e, ZMod.mulLeftAddEquiv_symm_apply, inv_mul_cancel₀ hd]
  have h1' : (P₁.image e.symm).IsArithProgWith 1 :=
    (isArithProgWith_image_addEquiv_iff e.symm).mpr h1 |> fun h ↦ by rwa [he1] at h
  have h2' : (P₂.image e.symm).IsArithProgWith 1 :=
    (isArithProgWith_image_addEquiv_iff e.symm).mpr h2 |> fun h ↦ by rwa [he1] at h
  have hne' : ((P₁.image e.symm) ∩ (P₂.image e.symm)).Nonempty := by
    obtain ⟨w, hw⟩ := hne; rw [Finset.mem_inter] at hw
    exact ⟨e.symm w, Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ hw.1, Finset.mem_image_of_mem _ hw.2⟩⟩
  have hu := isArithProgWith_one_union_of_not_disjoint hp h1' h2' hne'
  rw [← Finset.image_union, ← he1] at hu
  exact (isArithProgWith_image_addEquiv_iff e.symm).mp hu

/-- If `P₁` and `P₂` are nonempty `d`-progressions in `ZMod p` (`p` prime, `d ≠ 0`) and
`d +ᵥ P₁` intersects `P₂`, then `P₁ ∪ P₂` is a `d`-progression. -/
theorem isArithProgWith_union_of_vadd_not_disjoint {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (h1 : P₁.IsArithProgWith d) (h2 : P₂.IsArithProgWith d)
    (h1ne : P₁.Nonempty) (hne : ((d +ᵥ P₁) ∩ P₂).Nonempty) :
    (P₁ ∪ P₂).IsArithProgWith d := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hfull : #P₁ = p
  · have huniv : P₁ = Finset.univ := Finset.eq_univ_of_card P₁ (by simpa using hfull)
    have hU : P₁ ∪ P₂ = Finset.univ := by rw [huniv]; ext x; simp
    rwa [hU, ← huniv]
  · have hlt : #P₁ < p := lt_of_le_of_ne (by simpa using Finset.card_le_univ P₁) hfull
    obtain ⟨y, hy⟩ := hne; rw [Finset.mem_inter] at hy; rcases hy with ⟨hy1, hy2⟩
    by_cases hyP1 : y ∈ P₁
    · exact isArithProgWith_union_of_not_disjoint hp hd h1 h2 ⟨y, Finset.mem_inter.mpr ⟨hyP1, hy2⟩⟩
    · have hsdiff_card : #((d +ᵥ P₁) \ P₁) = 1 :=
        (ZMod.isArithProgWith_iff_card_vadd_sdiff_eq_one hp h1ne hlt hd).mp h1
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hyz : y = z := Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_sdiff.mpr ⟨hy1, hyP1⟩)
      have hpairs : ({0, d} : Finset (ZMod p)).IsArithProgWith d := by
        simpa using Finset.isArithProgWith_pair (0 : ZMod p) d
      have hP1pair : (P₁ + ({0, d} : Finset (ZMod p))).IsArithProgWith d := h1.add hpairs
      have hadd_eq : P₁ + ({0, d} : Finset (ZMod p)) = insert y P₁ := by
        rw [add_pair_eq_union_vadd, ← Finset.union_sdiff_self_eq_union, hz_eq, ← hyz]
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; exact or_comm
      have hU_eq : P₁ ∪ P₂ = (P₁ + ({0, d} : Finset (ZMod p))) ∪ P₂ := by
        rw [hadd_eq]; ext x; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr,
          fun h ↦ h.elim (fun h1 ↦ h1.elim (fun hxy ↦ Or.inr (hxy ▸ hy2)) Or.inl) Or.inr⟩
      rw [hU_eq]
      exact isArithProgWith_union_of_not_disjoint hp hd hP1pair h2
        ⟨y, Finset.mem_inter.mpr ⟨hadd_eq ▸ Finset.mem_insert_self y P₁, hy2⟩⟩

end UnionProgressions

/-! ### 4. Unique partition into `d`-components -/

section Components

/-- Every element `a ∈ A` belongs to a `d`-component of `A` (`main.tex:103`). -/
theorem exists_mem_dComponents_of_mem {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} {a d : ZMod p} (ha : a ∈ A) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ Y ∈ dComponents A d, a ∈ Y := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (Finset (ZMod p)) :=
    Finset.univ.filter (fun C ↦ a ∈ C ∧ C ⊆ A ∧ C.IsArithProgWith d)
  have hS_ne : S.Nonempty := ⟨{a}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self a, Finset.singleton_subset_iff.mpr ha,
     Finset.isArithProgWith_singleton a d⟩⟩
  obtain ⟨Y, hYS, hYmax⟩ := Finset.exists_max_image S Finset.card hS_ne
  rw [Finset.mem_filter] at hYS
  rcases hYS with ⟨_, haY, hYA, hYap⟩
  refine ⟨Y, mem_dComponents.mpr ⟨⟨a, haY⟩, hYA, hYap, ?_⟩, haY⟩
  intro C hCap hYC hCA
  exact Finset.eq_of_subset_of_card_le hYC
    (hYmax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYC haY, hCA, hCap⟩))

/-- Distinct `d`-components of `A` (`d ≠ 0`) are pairwise disjoint (`main.tex:103`). -/
theorem pairwiseDisjoint_dComponents {p : ℕ} (hp : p.Prime) [NeZero p]
    (A : Finset (ZMod p)) {d : ZMod p} (hd : d ≠ 0) :
    (dComponents A d : Set (Finset (ZMod p))).PairwiseDisjoint id := by
  intro Y₁ h1 Y₂ h2 hne
  rw [Finset.mem_coe, mem_dComponents] at h1 h2
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx1 hx2; apply hne
  have hu : (Y₁ ∪ Y₂).IsArithProgWith d :=
    isArithProgWith_union_of_not_disjoint hp hd h1.2.2.1 h2.2.2.1
      ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  exact (h1.2.2.2 _ hu Finset.subset_union_left (Finset.union_subset h1.2.1 h2.2.1)).trans
    (h2.2.2.2 _ hu Finset.subset_union_right (Finset.union_subset h1.2.1 h2.2.1)).symm

/-- If `Y₁ ≠ Y₂` are `d`-components of `A` (`d ≠ 0`), then `d +ᵥ Y₁` is disjoint from `Y₂`. -/
theorem disjoint_vadd_of_ne_dComponents {p : ℕ} (hp : p.Prime) [NeZero p]
    {A Y₁ Y₂ : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (h1 : Y₁ ∈ dComponents A d) (h2 : Y₂ ∈ dComponents A d) (hne : Y₁ ≠ Y₂) :
    Disjoint (d +ᵥ Y₁) Y₂ := by
  rw [mem_dComponents] at h1 h2; rw [Finset.disjoint_left]
  intro x hx1 hx2; apply hne
  have hu : (Y₁ ∪ Y₂).IsArithProgWith d :=
    isArithProgWith_union_of_vadd_not_disjoint hp hd h1.2.2.1 h2.2.2.1 h1.1
      ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  exact (h1.2.2.2 _ hu Finset.subset_union_left (Finset.union_subset h1.2.1 h2.2.1)).trans
    (h2.2.2.2 _ hu Finset.subset_union_right (Finset.union_subset h1.2.1 h2.2.1)).symm

/-- `A` is the disjoint union of its `d`-components. -/
theorem biUnion_dComponents {p : ℕ} (hp : p.Prime) [NeZero p] (A : Finset (ZMod p)) (d : ZMod p) :
    (dComponents A d).biUnion id = A := by
  ext x; simp only [Finset.mem_biUnion, id_eq, mem_dComponents]
  refine ⟨fun ⟨_, hY, hx⟩ ↦ hY.2.1 hx, fun hx ↦ ?_⟩
  obtain ⟨Y, hY, hxY⟩ := exists_mem_dComponents_of_mem hp (d := d) hx
  exact ⟨Y, mem_dComponents.mp hY, hxY⟩

/-- Cardinality of `A` equals the sum of cardinalities of its `d`-components. -/
theorem card_eq_sum_dComponents {p : ℕ} (hp : p.Prime) [NeZero p] (A : Finset (ZMod p))
    {d : ZMod p} (hd : d ≠ 0) : #A = ∑ Y ∈ dComponents A d, #Y := by
  conv_lhs => rw [← biUnion_dComponents hp A d]
  exact Finset.card_biUnion (pairwiseDisjoint_dComponents hp A hd)

/-- Every nonempty `d`-progression `C ⊆ A` (`d ≠ 0`) is contained in a unique `d`-component
of `A`. -/
theorem existsUnique_dComponent_of_subset {p : ℕ} (hp : p.Prime) [NeZero p]
    {A C : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hCne : C.Nonempty) (hCA : C ⊆ A) (hCap : C.IsArithProgWith d) :
    ∃! Y : Finset (ZMod p), Y ∈ dComponents A d ∧ C ⊆ Y := by
  obtain ⟨c, hc⟩ := hCne
  obtain ⟨Y, hY, hcY⟩ := exists_mem_dComponents_of_mem hp (d := d) (hCA hc)
  have hCY : C ⊆ Y := by
    rw [mem_dComponents] at hY
    have hu : (Y ∪ C).IsArithProgWith d :=
      isArithProgWith_union_of_not_disjoint hp hd hY.2.2.1 hCap ⟨c, Finset.mem_inter.mpr ⟨hcY, hc⟩⟩
    exact Finset.subset_union_right.trans
      (hY.2.2.2 _ hu Finset.subset_union_left (Finset.union_subset hY.2.1 hCA)).symm.subset
  refine ⟨Y, ⟨hY, hCY⟩, ?_⟩
  rintro Y' ⟨hY', hCY'⟩; by_contra hne
  exact (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp A hd hY' hY hne))
    (hCY' hc) (hCY hc)

/-- A nonempty set `A ⊆ ZMod p` (`d ≠ 0`) has a unique `d`-component if and only if `A` is a
`d`-progression. -/
theorem card_dComponents_eq_one_iff {p : ℕ} (hp : p.Prime) [NeZero p]
    {A : Finset (ZMod p)} (hAne : A.Nonempty) {d : ZMod p} (hd : d ≠ 0) :
    #(dComponents A d) = 1 ↔ A.IsArithProgWith d := by
  constructor
  · intro hcard
    obtain ⟨Y, hY⟩ := Finset.card_eq_one.mp hcard
    have hYA : A = Y := by have hb := biUnion_dComponents hp A d; rw [hY] at hb; simpa using hb.symm
    rw [hYA]; exact (mem_dComponents.mp (hY ▸ Finset.mem_singleton_self Y)).2.2.1
  · intro hAap
    have hAcomp : A ∈ dComponents A d :=
      mem_dComponents.mpr ⟨hAne, Subset.rfl, hAap, fun _ _ hAC hCA ↦ Finset.Subset.antisymm hAC hCA⟩
    have heq : dComponents A d = {A} := by
      ext Y; rw [Finset.mem_singleton]
      refine ⟨fun hY ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hAcomp⟩
      obtain ⟨y, hy⟩ := (mem_dComponents.mp hY).1
      exact (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp A hd hY hAcomp hne))
        hy ((mem_dComponents.mp hY).2.1 hy)
    rw [heq, Finset.card_singleton]

/-- A nonempty set `A ⊆ ZMod p` (`d ≠ 0`) has at most two `d`-components if and only if `A` is a
double `d`-progression. -/
theorem card_dComponents_le_two_iff {p : ℕ} (hp : p.Prime) [NeZero p]
    {A : Finset (ZMod p)} (hAne : A.Nonempty) {d : ZMod p} (hd : d ≠ 0) :
    #(dComponents A d) ≤ 2 ↔ IsDoubleArithProgWith A d := by
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨Y₁, hY1, _⟩ := exists_mem_dComponents_of_mem hp (d := d) ha
    have hpos : 1 ≤ #(dComponents A d) := Finset.one_le_card.mpr ⟨Y₁, hY1⟩
    rcases (by omega : #(dComponents A d) = 1 ∨ #(dComponents A d) = 2) with h1 | h2
    · exact isDoubleArithProgWith_of_isArithProgWith
        ((card_dComponents_eq_one_iff hp ⟨a, ha⟩ hd).mp h1)
    · obtain ⟨Y₂, hY2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hY1]; omega)
      have hne : Y₂ ≠ Y₁ := (Finset.mem_erase.mp hY2).1
      have hY2m : Y₂ ∈ dComponents A d := (Finset.mem_erase.mp hY2).2
      have hsub : {Y₁, Y₂} ⊆ dComponents A d := fun Y hY ↦
        (Finset.mem_insert.mp hY).elim (fun h ↦ h ▸ hY1) fun h ↦ (Finset.mem_singleton.mp h) ▸ hY2m
      have heq : dComponents A d = {Y₁, Y₂} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne.symm]; omega)).symm
      refine ⟨Y₁, Y₂, (mem_dComponents.mp hY1).2.2.1, (mem_dComponents.mp hY2m).2.2.1, ?_⟩
      have hb := biUnion_dComponents hp A d; rw [heq] at hb; simpa using hb.symm
  · intro hdbl
    rw [isDoubleArithProgWith_iff_nonempty hAne] at hdbl
    rcases hdbl with ⟨P₁, P₂, hp1ne, hp2ne, h1, h2, hU⟩
    obtain ⟨Y₁, ⟨hY1, hP1Y1⟩, _⟩ :=
      existsUnique_dComponent_of_subset hp hd hp1ne (hU ▸ Finset.subset_union_left) h1
    obtain ⟨Y₂, ⟨hY2, hP2Y2⟩, _⟩ :=
      existsUnique_dComponent_of_subset hp hd hp2ne (hU ▸ Finset.subset_union_right) h2
    have hsub : dComponents A d ⊆ {Y₁, Y₂} := by
      intro Y hY
      obtain ⟨y, hy⟩ := (mem_dComponents.mp hY).1
      have hyA : y ∈ A := (mem_dComponents.mp hY).2.1 hy
      rw [hU, Finset.mem_union] at hyA
      rcases hyA with hy1 | hy2
      · have hYY1 : Y = Y₁ := by_contra fun hne ↦
          (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp A hd hY hY1 hne)) hy (hP1Y1 hy1)
        exact hYY1 ▸ Finset.mem_insert_self Y₁ {Y₂}
      · have hYY2 : Y = Y₂ := by_contra fun hne ↦
          (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp A hd hY hY2 hne)) hy (hP2Y2 hy2)
        rw [hYY2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Y₂)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- If `A` is a nonempty double `d`-progression (`d ≠ 0`) that is not a `d`-progression, then
`A` has exactly two distinct disjoint `d`-components `Y₁, Y₂` with `A = Y₁ ∪ Y₂`. -/
theorem exists_two_dComponents_of_isDoubleArithProgWith {p : ℕ} (hp : p.Prime) [NeZero p]
    {A : Finset (ZMod p)} (hAne : A.Nonempty) {d : ZMod p} (hd : d ≠ 0)
    (hdbl : IsDoubleArithProgWith A d) (hnap : ¬ A.IsArithProgWith d) :
    ∃ Y₁ Y₂ : Finset (ZMod p), Y₁ ≠ Y₂ ∧ dComponents A d = {Y₁, Y₂} ∧
      Y₁ ∈ dComponents A d ∧ Y₂ ∈ dComponents A d ∧ A = Y₁ ∪ Y₂ ∧ Disjoint Y₁ Y₂ := by
  have hle : #(dComponents A d) ≤ 2 := (card_dComponents_le_two_iff hp hAne hd).mpr hdbl
  have hne1 : #(dComponents A d) ≠ 1 := fun h1 ↦
    hnap ((card_dComponents_eq_one_iff hp hAne hd).mp h1)
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨Y₁, hY1, _⟩ := exists_mem_dComponents_of_mem hp (d := d) ha
  have hpos : 1 ≤ #(dComponents A d) := Finset.one_le_card.mpr ⟨Y₁, hY1⟩
  have h2 : #(dComponents A d) = 2 := by omega
  obtain ⟨Y₂, hY2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hY1]; omega)
  have hne : Y₁ ≠ Y₂ := (Finset.mem_erase.mp hY2).1.symm
  have hY2m : Y₂ ∈ dComponents A d := (Finset.mem_erase.mp hY2).2
  have hsub : {Y₁, Y₂} ⊆ dComponents A d := fun Y hY ↦
    (Finset.mem_insert.mp hY).elim (fun h ↦ h ▸ hY1) fun h ↦ (Finset.mem_singleton.mp h) ▸ hY2m
  have heq : dComponents A d = {Y₁, Y₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)).symm
  have hb := biUnion_dComponents hp A d; rw [heq] at hb
  exact ⟨Y₁, Y₂, hne, heq, hY1, hY2m, by simpa using hb.symm,
    pairwiseDisjoint_dComponents hp A hd hY1 hY2m hne⟩

end Components

/-! ### 5. Observations (I)–(V) -/

section Observations

/-- Boundary size equals number of `d`-components for proper subsets `A ⊆ ZMod p` (`#A < p`,
`d ≠ 0`). -/
theorem card_vadd_sdiff_eq_card_dComponents {p : ℕ} (hp : p.Prime) [NeZero p]
    {A : Finset (ZMod p)} (hAlt : #A < p) {d : ZMod p} (hd : d ≠ 0) :
    #((d +ᵥ A) \ A) = #(dComponents A d) := by
  by_cases hAne : A.Nonempty
  · have hcomp_to_sdiff : ∀ Y ∈ dComponents A d, ∀ r ∈ (d +ᵥ Y) \ Y, r ∈ (d +ᵥ A) \ A := by
      intro Y hY r hr; have hm := mem_dComponents.mp hY; rw [Finset.mem_sdiff] at hr ⊢
      refine ⟨Finset.vadd_finset_subset_vadd_finset hm.2.1 hr.1, fun hrA ↦ ?_⟩
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_vadd_finset.mp hr.1
      have hYplus : (Y ∪ {d + y}).IsArithProgWith d :=
        isArithProgWith_union_of_vadd_not_disjoint hp hd hm.2.2.1
          (Finset.isArithProgWith_singleton (d + y) d) hm.1
          ⟨d + y, Finset.mem_inter.mpr ⟨Finset.mem_vadd_finset.mpr ⟨y, hyY, rfl⟩,
            Finset.mem_singleton_self _⟩⟩
      have heq := hm.2.2.2 (Y ∪ {d + y}) hYplus Finset.subset_union_left
        (Finset.union_subset hm.2.1 (Finset.singleton_subset_iff.mpr hrA))
      exact hr.2 (heq ▸ Finset.mem_union_right Y (Finset.mem_singleton_self _))
    have hsdiff_eq : (d +ᵥ A) \ A = (dComponents A d).biUnion (fun Y ↦ (d +ᵥ Y) \ Y) := by
      ext r; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
      refine ⟨?_, fun ⟨Y, hY, hr⟩ ↦
        Finset.mem_sdiff.mp (hcomp_to_sdiff Y hY r (Finset.mem_sdiff.mpr hr))⟩
      rintro ⟨hrv, hrn⟩
      obtain ⟨y, hyA, rfl⟩ := Finset.mem_vadd_finset.mp hrv
      obtain ⟨Y, hY, hyY⟩ := exists_mem_dComponents_of_mem hp (d := d) hyA
      exact ⟨Y, hY, Finset.mem_vadd_finset.mpr ⟨y, hyY, rfl⟩,
        fun hmem ↦ hrn ((mem_dComponents.mp hY).2.1 hmem)⟩
    have hdisj_sdiff :
        (dComponents A d : Set (Finset (ZMod p))).PairwiseDisjoint (fun Y ↦ (d +ᵥ Y) \ Y) := by
      intro Y₁ h1 Y₂ h2 hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr1 hr2; rw [Finset.mem_sdiff] at hr1 hr2
      obtain ⟨y₁, hy1, rfl⟩ := Finset.mem_vadd_finset.mp hr1.1
      obtain ⟨y₂, hy2, heq⟩ := Finset.mem_vadd_finset.mp hr2.1
      exact (Finset.disjoint_left.mp (pairwiseDisjoint_dComponents hp A hd h1 h2 hne))
        hy1 ((add_left_cancel heq.symm) ▸ hy2)
    rw [hsdiff_eq, Finset.card_biUnion hdisj_sdiff]
    have hsum : ∑ Y ∈ dComponents A d, #((d +ᵥ Y) \ Y) = ∑ _Y ∈ dComponents A d, 1 := by
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hm := mem_dComponents.mp hY
      exact (ZMod.isArithProgWith_iff_card_vadd_sdiff_eq_one hp hm.1
        ((Finset.card_le_card hm.2.1).trans_lt hAlt) hd).mp hm.2.2.1
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    have hcomp_empty : dComponents (∅ : Finset (ZMod p)) d = ∅ := by
      ext Y; simp only [mem_dComponents, Finset.notMem_empty, iff_false]
      rintro ⟨⟨y, hy⟩, hYsub, _⟩; exact Finset.notMem_empty y (hYsub hy)
    rw [hcomp_empty, Finset.card_empty]; simp

/-- **Observation (V)** (`main.tex:109`), general difference `d ≠ 0`: if `#A ≤ p - 1`, then
`|A + {0, d}| = |A| + k`, where `k` is the number of `d`-components of `A`. -/
theorem observation_V_with {p : ℕ} (hp : p.Prime) [NeZero p]
    {A : Finset (ZMod p)} (hAle : #A ≤ p - 1) {d : ZMod p} (hd : d ≠ 0) :
    #(A + ({0, d} : Finset (ZMod p))) = #A + #(dComponents A d) := by
  have hAlt : #A < p := by have := hp.two_le; omega
  rw [add_pair_eq_union_vadd, ← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint Finset.disjoint_sdiff,
    card_vadd_sdiff_eq_card_dComponents hp hAlt hd]

/-- **Observation (V)** (`main.tex:109`): if `|A| ≤ p - 1`, then `|{0, 1} + A| = |A| + k`,
where `k` is the number of `1`-components of `A`. -/
theorem observation_V {p : ℕ} (hp : p.Prime) [NeZero p]
    {A : Finset (ZMod p)} (hAle : #A ≤ p - 1) :
    #(({0, 1} : Finset (ZMod p)) + A) = #A + #(dComponents A 1) := by
  have : Fact p.Prime := ⟨hp⟩; rw [add_comm]; exact observation_V_with hp hAle one_ne_zero

/-- **Observation (I)** (`main.tex:105`), general `d ≠ 0`: `|A + {0, d}| ≤ |A| + 1` if and only
if `A` is a `d`-progression. -/
theorem observation_I_with {p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod p)) {d : ZMod p} (hd : d ≠ 0) :
    #(A + ({0, d} : Finset (ZMod p))) ≤ #A + 1 ↔ A.IsArithProgWith d := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hAne : A.Nonempty
  · by_cases hAlt : #A < p
    · rw [observation_V_with hp (by omega) hd]
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨Y, hY, _⟩ := exists_mem_dComponents_of_mem hp (d := d) ha
      have hpos : 1 ≤ #(dComponents A d) := Finset.one_le_card.mpr ⟨Y, hY⟩
      rw [← card_dComponents_eq_one_iff hp ⟨a, ha⟩ hd]; omega
    · have huniv : A = Finset.univ := Finset.eq_univ_of_card A
        (by simpa using le_antisymm (by simpa using Finset.card_le_univ A) (not_lt.mp hAlt))
      subst huniv
      refine ⟨fun _ ↦ (Finset.isArithProgWith_iff_exists_addArithProg).mpr
        ⟨0, p, (ZMod.addArithProg_eq_univ_of_le 0 hd le_rfl).symm⟩, fun _ ↦ ?_⟩
      have hle : #(Finset.univ + ({0, d} : Finset (ZMod p))) ≤ #(Finset.univ : Finset (ZMod p)) :=
        Finset.card_le_card (Finset.subset_univ _)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    simp only [Finset.empty_add, Finset.card_empty, zero_add, Nat.zero_le, true_iff]
    exact Finset.isArithProgWith_empty d

/-- **Observation (I)** (`main.tex:105`): `|{0, 1} + A| ≤ |A| + 1` if and only if `A` is a
`1`-progression. -/
theorem observation_I {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) :
    #(({0, 1} : Finset (ZMod p)) + A) ≤ #A + 1 ↔ A.IsArithProgWith 1 := by
  have : Fact p.Prime := ⟨hp⟩; rw [add_comm]; exact observation_I_with hp A one_ne_zero

/-- **Observation (II)** (`main.tex:106`), general `d ≠ 0`: `|A + {0, d}| ≤ |A| + 2` if and only
if `A` is a double `d`-progression. -/
theorem observation_II_with {p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod p)) {d : ZMod p} (hd : d ≠ 0) :
    #(A + ({0, d} : Finset (ZMod p))) ≤ #A + 2 ↔ IsDoubleArithProgWith A d := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hAne : A.Nonempty
  · by_cases hAlt : #A < p
    · rw [observation_V_with hp (by omega) hd, ← card_dComponents_le_two_iff hp hAne hd]; omega
    · have huniv : A = Finset.univ := Finset.eq_univ_of_card A
        (by simpa using le_antisymm (by simpa using Finset.card_le_univ A) (not_lt.mp hAlt))
      subst huniv
      refine ⟨fun _ ↦ isDoubleArithProgWith_of_isArithProgWith
        ((Finset.isArithProgWith_iff_exists_addArithProg).mpr
          ⟨0, p, (ZMod.addArithProg_eq_univ_of_le 0 hd le_rfl).symm⟩), fun _ ↦ ?_⟩
      have hle : #(Finset.univ + ({0, d} : Finset (ZMod p))) ≤ #(Finset.univ : Finset (ZMod p)) :=
        Finset.card_le_card (Finset.subset_univ _)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    simp only [Finset.empty_add, Finset.card_empty, zero_add, Nat.zero_le, true_iff]
    exact isDoubleArithProgWith_of_isArithProgWith (Finset.isArithProgWith_empty d)

/-- **Observation (II)** (`main.tex:106`): `|{0, 1} + A| ≤ |A| + 2` if and only if `A` is a
double `1`-progression. -/
theorem observation_II {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) :
    #(({0, 1} : Finset (ZMod p)) + A) ≤ #A + 2 ↔ IsDoubleArithProgWith A 1 := by
  have : Fact p.Prime := ⟨hp⟩; rw [add_comm]; exact observation_II_with hp A one_ne_zero

private lemma pair_add_pair_eq_triple {p : ℕ} :
    ({0, 1} : Finset (ZMod p)) + ({0, 1} : Finset (ZMod p)) = {0, 1, 2} := by
  ext x; simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, (rfl | rfl), b, (rfl | rfl), rfl⟩
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (by ring))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by ring⟩
    · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, by ring⟩
    · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, by ring⟩

/-- **Observation (III)** (`main.tex:107`): if `|A| ≤ p - 3`, then `|{0, 1, 2} + A| ≤ |A| + 2`
if and only if `A` is a `1`-progression. -/
theorem observation_III {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hAle : #A ≤ p - 3) :
    #(({0, 1, 2} : Finset (ZMod p)) + A) ≤ #A + 2 ↔ A.IsArithProgWith 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hAne : A.Nonempty
  · have hp3 : 3 ≤ p := by have := Finset.one_le_card.mpr hAne; omega
    have hpair_ne : ({0, 1} : Finset (ZMod p)).Nonempty := Finset.insert_nonempty 0 {1}
    have hpair_card : #({0, 1} : Finset (ZMod p)) = 2 := Finset.card_pair zero_ne_one
    constructor
    · intro hle
      rw [← pair_add_pair_eq_triple, add_assoc] at hle
      have h1_sub : ({0, 1} : Finset (ZMod p)) + A ⊆
          ({0, 1} : Finset (ZMod p)) + (({0, 1} : Finset (ZMod p)) + A) := fun x hx ↦ by
        simpa only [zero_add] using Finset.add_mem_add (Finset.mem_insert_self (0 : ZMod p) {1}) hx
      have h1_le : #(({0, 1} : Finset (ZMod p)) + A) ≤ #A + 2 :=
        (Finset.card_le_card h1_sub).trans hle
      have hcd2 := ZMod.cauchy_davenport hp hpair_ne (hpair_ne.add hAne)
      rw [hpair_card] at hcd2
      have hmin : min p (2 + #(({0, 1} : Finset (ZMod p)) + A) - 1) =
          #(({0, 1} : Finset (ZMod p)) + A) + 1 := by omega
      rw [hmin] at hcd2
      exact (observation_I hp A).mp (by omega)
    · intro hAap
      obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hAap
      set k := #A; change A = Finset.addArithProg a 1 k at ha
      have hk_pos : 0 < k := Finset.card_pos.mpr hAne
      have h012 : ({0, 1, 2} : Finset (ZMod p)) = Finset.addArithProg 0 1 3 := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_addArithProg,
          nsmul_eq_mul, mul_one, zero_add]
        refine ⟨?_, fun ⟨i, hi, heq⟩ ↦ by
          subst heq; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp⟩
        rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨1, by omega, by simp⟩
        · exact ⟨2, by omega, by simp⟩
      rw [ha, h012, Finset.addArithProg_add (by omega) hk_pos, zero_add]
      have hcard := ZMod.card_addArithProg_of_le hp a one_ne_zero (k := 3 + k - 1) (by omega)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    simp only [Finset.add_empty, Finset.card_empty, zero_add, Nat.zero_le, true_iff]
    exact Finset.isArithProgWith_empty 1

/-- **Observation (IV)** (`main.tex:108`): if `|A| ≤ p - 4`, then `|{0, 1, 2} + A| ≤ |A| + 3`
if and only if `A` is an almost `1`-progression. -/
theorem observation_IV {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hAle : #A ≤ p - 4) :
    #(({0, 1, 2} : Finset (ZMod p)) + A) ≤ #A + 3 ↔ IsAlmostArithProgWith A 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hAne : A.Nonempty
  · have hp4 : 4 ≤ p := by have := Finset.one_le_card.mpr hAne; omega
    have hpair_ne : ({0, 1} : Finset (ZMod p)).Nonempty := Finset.insert_nonempty 0 {1}
    have hpair_card : #({0, 1} : Finset (ZMod p)) = 2 := Finset.card_pair zero_ne_one
    constructor
    · intro hle
      by_cases h1 : #(({0, 1} : Finset (ZMod p)) + A) ≤ #A + 1
      · exact isAlmostArithProgWith_of_isArithProgWith ((observation_I hp A).mp h1)
      · have hcd1 := ZMod.cauchy_davenport hp hpair_ne hAne; rw [hpair_card] at hcd1
        have h1_ge : #A + 1 ≤ #(({0, 1} : Finset (ZMod p)) + A) := by omega
        have h1_sub : ({0, 1} : Finset (ZMod p)) + A ⊆
            ({0, 1} : Finset (ZMod p)) + (({0, 1} : Finset (ZMod p)) + A) := fun x hx ↦ by
          simpa only [zero_add] using
            Finset.add_mem_add (Finset.mem_insert_self (0 : ZMod p) {1}) hx
        rw [← pair_add_pair_eq_triple, add_assoc] at hle
        have h1_le : #(({0, 1} : Finset (ZMod p)) + A) ≤ #A + 3 :=
          (Finset.card_le_card h1_sub).trans hle
        have hcd2 := ZMod.cauchy_davenport hp hpair_ne (hpair_ne.add hAne)
        rw [hpair_card] at hcd2
        have h1_eq : #(({0, 1} : Finset (ZMod p)) + A) = #A + 2 := by omega
        have hQ_le : #(({0, 1} : Finset (ZMod p)) + (({0, 1} : Finset (ZMod p)) + A)) ≤
            #(({0, 1} : Finset (ZMod p)) + A) + 1 := by omega
        have hQ_ap := (observation_I hp _).mp hQ_le
        obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp one_ne_zero).mp hQ_ap
        rw [h1_eq] at ha
        have hnot_last : a + (#A + 1) • (1 : ZMod p) ∉ A := by
          intro hmem
          have hinQ : a + (#A + 2) • (1 : ZMod p) ∈ ({0, 1} : Finset (ZMod p)) + A := by
            refine Finset.mem_add.mpr ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1),
              a + (#A + 1) • (1 : ZMod p), hmem, ?_⟩
            simp only [nsmul_eq_mul, mul_one]; push_cast; ring
          rw [ha, Finset.mem_addArithProg] at hinQ
          obtain ⟨j, hj, hjeq⟩ := hinQ
          have := (add_nsmul_eq_iff_of_lt hp a one_ne_zero (by omega) (by omega)).mp hjeq; omega
        set P := Finset.addArithProg a (1 : ZMod p) (#A + 1)
        have hAP : A ⊆ P := by
          intro x hx
          have hxQ : x ∈ ({0, 1} : Finset (ZMod p)) + A := by
            simpa only [zero_add] using
              Finset.add_mem_add (Finset.mem_insert_self (0 : ZMod p) {1}) hx
          rw [ha, Finset.mem_addArithProg] at hxQ
          obtain ⟨i, hi, rfl⟩ := hxQ
          have hne_i : i ≠ #A + 1 := fun heq ↦ hnot_last (heq ▸ hx)
          exact Finset.mem_addArithProg.mpr ⟨i, by omega, rfl⟩
        have hPcard : #P = #A + 1 := ZMod.card_addArithProg_of_le hp a one_ne_zero (by omega)
        have hsdiff_card : #(P \ A) = 1 := by rw [Finset.card_sdiff_of_subset hAP, hPcard]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
        have hxP : x ∈ P := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
        have hA_eq : A = P.erase x := by
          ext y; rw [Finset.mem_erase]; constructor
          · intro hy
            refine ⟨?_, hAP hy⟩
            rintro rfl
            exact (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self y)).2 hy
          · rintro ⟨hyne, hyP⟩; by_contra hyA
            have : y ∈ P \ A := Finset.mem_sdiff.mpr ⟨hyP, hyA⟩
            rw [hx, Finset.mem_singleton] at this; exact hyne this
        exact Or.inr ⟨P, (Finset.isArithProgWith_iff_exists_addArithProg).mpr ⟨a, #A + 1, rfl⟩,
          x, hxP, hA_eq⟩
    · rintro (h | ⟨P, hP, x, hx, rfl⟩)
      · exact le_trans ((observation_III hp (by omega)).mpr h) (by omega)
      · have hPcard : #P ≤ p - 3 := by have := Finset.card_erase_add_one hx; omega
        have hsub : ({0, 1, 2} : Finset (ZMod p)) + P.erase x ⊆
            ({0, 1, 2} : Finset (ZMod p)) + P :=
          Finset.add_subset_add_left (Finset.erase_subset x P)
        have h1 := (Finset.card_le_card hsub).trans ((observation_III hp hPcard).mpr hP)
        have := Finset.card_erase_add_one hx; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    simp only [Finset.add_empty, Finset.card_empty, zero_add, Nat.zero_le, true_iff]
    exact isAlmostArithProgWith_empty 1

end Observations

/-! ### 6. Sumsets of almost-progressions with progressions -/

section AlmostProgressionSumsets

/-- If `A` is a nonempty almost `1`-progression and `B` is a `1`-progression with `|B| ≥ 2` and
`|A| + |B| ≤ p`, then `A + B` is a `1`-progression, with cardinality `|A| + |B| - 1` if `A` is a
`1`-progression and `|A| + |B|` otherwise. -/
theorem isArithProgWith_add_of_isAlmostArithProgWith {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hAne : A.Nonempty) (hA : IsAlmostArithProgWith A 1)
    (hB : B.IsArithProgWith 1) (hB2 : 2 ≤ #B) (hsum : #A + #B ≤ p) :
    (A + B).IsArithProgWith 1 ∧
      (A.IsArithProgWith 1 → #(A + B) = #A + #B - 1) ∧
      (¬ A.IsArithProgWith 1 → #(A + B) = #A + #B) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  by_cases hAap : A.IsArithProgWith 1
  · refine ⟨hAap.add hB, fun _ ↦ ?_, fun h ↦ absurd hAap h⟩
    obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hAap
    obtain ⟨b, hb⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hB
    set nA := #A; set nB := #B
    change A = Finset.addArithProg a 1 nA at ha; change B = Finset.addArithProg b 1 nB at hb
    rw [ha, hb, Finset.addArithProg_add (Finset.card_pos.mpr hAne) (by omega)]
    exact ZMod.card_addArithProg_of_le hp (a + b) h10 (by omega)
  · have hAlt : #A < p := by omega
    obtain ⟨a, i, hi, hAeq⟩ := (isAlmostArithProgWith_iff_exists_erase hp hAlt h10).mp hA
    set nA := #A; set nB := #B
    change A = (Finset.addArithProg a 1 (nA + 1)).erase (a + i • 1) at hAeq
    have hi_ge : 1 ≤ i := by
      by_contra h0; have hi0 : i = 0 := (by omega); subst hi0; apply hAap
      have heq : (Finset.addArithProg a (1 : ZMod p) (nA + 1)).erase (a + 0 • (1 : ZMod p)) =
          Finset.addArithProg (a + 1) (1 : ZMod p) nA := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_addArithProg, zero_smul, add_zero, nsmul_eq_mul,
          mul_one]
        constructor
        · rintro ⟨hxne, j, hj, rfl⟩
          have hj0 : 0 < j := by
            by_contra hjz; have : j = 0 := (by omega); subst this; exact hxne (by simp)
          refine ⟨j - 1, by omega, ?_⟩
          rw [add_assoc]; congr 1; norm_cast; congr 1; omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨?_, j + 1, by omega, ?_⟩
          · intro heq
            have h1'' : a + (j + 1) • (1 : ZMod p) = a + (0 : ℕ) • (1 : ZMod p) := by
              simp only [nsmul_eq_mul, mul_one, zero_smul, add_zero] at heq ⊢
              push_cast; rw [add_comm (j : ZMod p) 1, ← add_assoc]; exact heq
            have := (add_nsmul_eq_iff_of_lt hp a h10 (by omega) (by omega)).mp h1''; omega
          · rw [add_assoc]; congr 1; norm_cast; congr 1; omega
      rw [hAeq, heq, Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨a + 1, nA, rfl⟩
    have hi_lt : i < nA := by
      by_contra hge; have hi_eq : i = nA := (by omega); subst hi_eq; apply hAap
      rw [hAeq, Finset.addArithProg_succ, Finset.erase_insert]
      · rw [Finset.isArithProgWith_iff_exists_addArithProg]; exact ⟨a, nA, rfl⟩
      · intro hmem; obtain ⟨j, hj, hjeq⟩ := Finset.mem_addArithProg.mp hmem
        have := (add_nsmul_eq_iff_of_lt hp a h10 (by omega) (by omega)).mp hjeq; omega
    obtain ⟨b, hb⟩ := (ZMod.isArithProgWith_finset_iff hp h10).mp hB
    change B = Finset.addArithProg b 1 nB at hb
    have hAB_eq : A + B = Finset.addArithProg (a + b) (1 : ZMod p) (nA + nB) := by
      apply Finset.Subset.antisymm
      · have hsub : A + B ⊆ Finset.addArithProg a (1 : ZMod p) (nA + 1) + B :=
          Finset.add_subset_add_right (hAeq ▸ Finset.erase_subset _ _)
        refine hsub.trans ?_
        rw [hb, Finset.addArithProg_add (by omega) (by omega),
          show nA + 1 + nB - 1 = nA + nB by omega]
      · intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_addArithProg.mp hx
        have hmem_B : ∀ m < nB, b + m • (1 : ZMod p) ∈ B := fun m hm ↦
          hb ▸ Finset.mem_addArithProg.mpr ⟨m, hm, rfl⟩
        have hmem_A : ∀ m < nA + 1, m ≠ i → a + m • (1 : ZMod p) ∈ A := by
          intro m hm hmne; rw [hAeq, Finset.mem_erase, Finset.mem_addArithProg]
          refine ⟨fun heq ↦ hmne ((add_nsmul_eq_iff_of_lt hp a h10 (by omega) (by omega)).mp heq),
            m, hm, rfl⟩
        by_cases hj1 : j < i
        · refine Finset.mem_add.mpr ⟨a + j • 1, hmem_A j (by omega) (by omega), b + 0 • 1,
            hmem_B 0 (by omega), ?_⟩
          simp [nsmul_eq_mul]; abel
        · by_cases hj2 : j = i
          · refine Finset.mem_add.mpr ⟨a + (i - 1) • 1, hmem_A (i - 1) (by omega) (by omega),
              b + 1 • 1, hmem_B 1 (by omega), ?_⟩
            rw [hj2]; simp only [nsmul_eq_mul, mul_one, Nat.cast_one]
            have hisub : ((i - 1 : ℕ) : ZMod p) = (i : ZMod p) - 1 :=
              eq_sub_of_add_eq (by norm_cast; congr 1; omega)
            rw [hisub]; ring
          · by_cases hj3 : j ≤ nA
            · refine Finset.mem_add.mpr ⟨a + j • 1, hmem_A j (by omega) (by omega), b + 0 • 1,
                hmem_B 0 (by omega), ?_⟩
              simp [nsmul_eq_mul]; abel
            · refine Finset.mem_add.mpr ⟨a + nA • 1, hmem_A nA (by omega) (by omega),
                b + (j - nA) • 1, hmem_B (j - nA) (by omega), ?_⟩
              simp only [nsmul_eq_mul, mul_one]
              have hjn : (nA : ZMod p) + ((j - nA : ℕ) : ZMod p) = (j : ZMod p) := by
                norm_cast; congr 1; omega
              calc a + (nA : ZMod p) + (b + ((j - nA : ℕ) : ZMod p))
                  = a + b + ((nA : ZMod p) + ((j - nA : ℕ) : ZMod p)) := by abel
                _ = a + b + (j : ZMod p) := by rw [hjn]
    rw [hAB_eq]
    refine ⟨(Finset.isArithProgWith_iff_exists_addArithProg).mpr ⟨a + b, nA + nB, rfl⟩,
      fun h ↦ absurd h hAap, fun _ ↦ ZMod.card_addArithProg_of_le hp (a + b) h10 hsum⟩

end AlmostProgressionSumsets

end

end Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000
