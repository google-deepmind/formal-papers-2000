# An inverse theorem mod p

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yahya Ould Hamidoune and Øystein J. Rødseth, *"An inverse theorem mod $p$"* (*Acta Arithmetica* XCII.3 (2000), 251–262), proved `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The formalization reuses `Mathlib`'s Cauchy–Davenport theorem (`ZMod.cauchy_davenport`) and `PaperLib`'s Vosper theorem (`ZMod.vosper`, `Finset.addArithProg`, `Finset.IsArithProgWith`, `ZMod.mulLeftAddEquiv`).

## Source & Attribution

- **Title**: *An inverse theorem mod p*
- **Author(s)**: Yahya Ould Hamidoune, Øystein J. Rødseth
- **Copyright**: Copyright © Yahya Ould Hamidoune, Øystein J. Rødseth (retained under CC BY 4.0).
- **Source**: *Acta Arithmetica* XCII.3 (2000), 251–262 (<https://doi.org/10.4064/aa-92-3-251-262>, `hamidoune-rodseth-inverse-theorem-mod-p-2000`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live in `namespace Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000`:

| Module | Contents |
| :--- | :--- |
| `Papers/hamidoune_rodseth_inverse_theorem_mod_p_2000/Defs.lean` | Definitions of `IsAlmostArithProgWith`, `IsAlmostArithProg`, `IsDoubleArithProgWith`, `IsDoubleArithProg`, `IsComponentWith`, `dComponents`, affine invariance, `ZMod p` structure lemmas, partition into `d`-components (`biUnion_dComponents`, `pairwiseDisjoint_dComponents`), Observations (I)–(V), and sumsets of almost-progressions with progressions |
| `Papers/hamidoune_rodseth_inverse_theorem_mod_p_2000/ComponentLemmas.lean` | Theorem 1 (`theorem_1_cauchy_davenport`), Theorem 2 (`theorem_2_vosper`), Lemmas 1–3 (`lemma_1`, `lemma_2`, `lemma_3`), Theorem 5 (`theorem_5`), and Lemmas 4–7 (`lemma_4`, `lemma_5`, `lemma_6`, `lemma_7`) analyzing `1`-components of double `1`-progressions |
| `Papers/hamidoune_rodseth_inverse_theorem_mod_p_2000/Main.lean` | Lemma 8 (`lemma_8`) settling small sumsets `7 ≤ |A + B| ≤ 8`, Theorem 3 (`theorem_3`), explicit missing-element structure (`theorem_3_explicit_structure`), relaxed Freiman bounds (`freiman_r_zero_relaxed`, `freiman_r_one_relaxed`), non-vacuity witnesses, and the `|A| = 3` sharpness counterexample (`freiman_r_one_counterexample_card_three`) |

## Main Results & Source Correspondence

| Source Result (`main.tex`) | Lean Declaration |
| :--- | :--- |
| Almost-progression (`main.tex:31`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.IsAlmostArithProgWith`, `IsAlmostArithProg` |
| Double-progression (`main.tex:31`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.IsDoubleArithProgWith`, `IsDoubleArithProg` |
| Theorem 1 (Cauchy–Davenport, `main.tex:35-36`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.theorem_1_cauchy_davenport` (via `ZMod.cauchy_davenport`) |
| Theorem 2 (Vosper, `main.tex:43-48`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.theorem_2_vosper` (via `ZMod.vosper`) |
| Theorem 3 (`main.tex:66-71`, proof `main.tex:506-525`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.theorem_3` |
| Explicit structure corollary of Theorem 3 (`main.tex:74`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.theorem_3_explicit_structure` |
| Relaxed Freiman `r = 0` bound (`main.tex:86`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.freiman_r_zero_relaxed` |
| Relaxed Freiman `r = 1` bound (`main.tex:86`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.freiman_r_one_relaxed` |
| `d`-components and unique partition (`main.tex:98-103`) | `IsComponentWith`, `dComponents`, `biUnion_dComponents`, `pairwiseDisjoint_dComponents` |
| Observations (I)–(V) (`main.tex:105-109`) | `observation_I`, `observation_II`, `observation_III`, `observation_IV`, `observation_V` |
| Lemma 1 (`main.tex:112-117`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_1` |
| Lemma 2 (`main.tex:126-131`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_2` |
| Lemma 3 (`main.tex:136-141`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_3` |
| Theorem 5 (`main.tex:158-163`, proof `main.tex:166-228`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.theorem_5` |
| Lemma 4 (`main.tex:233-243`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_4` |
| Lemma 5 (`main.tex:299-304`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_5` |
| Lemma 6 (`main.tex:349-357`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_6` |
| Lemma 7 (`main.tex:390-395`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_7` |
| Lemma 8 (`main.tex:425-430`) | `Papers.hamidoune_rodseth_inverse_theorem_mod_p_2000.lemma_8` |

## Formalization Notes

- **Explicit structure alignment (`main.tex:74`)**: When neither `A` nor `B` is an arithmetic progression, erasing the `i`-th term of `a + {0, d, ..., |A|d}` and the `j`-th term of `b + {0, d, ..., |B|d}` forces `(i, j) = (1, 1)` or `(i, j) = (|A| - 1, |B| - 1)`. Reversing the progressions via `(a, b, d) ↦ (a + |A|d, b + |B|d, -d)` aligns the latter case into `(1, 1)` as stated in `theorem_3_explicit_structure`.
- **Freiman's `r = 1` relaxation (`main.tex:86`, `freiman_r_one_relaxed`)**: The prose in `main.tex:86` deduces the `r = 1` bound `|A| ≤ (p - 5) / 2` directly from Theorem 3 applied to `A + A`, which implicitly requires `7 ≤ |A + A| = 2|A|`, i.e., `|A| ≥ 4` (whereas Theorem 4 (`main.tex:78-83`) itself requires `r ≤ (2/5)|A| - 2`, i.e., `|A| ≥ 8`). For `|A| = 3`, `A = {0, 1, 4} ⊆ ZMod 13` satisfies `|A| ≤ (13 - 5)/2` and `|A + A| = 6 = 2|A|` while failing to be an almost-progression (formally proved in `freiman_r_one_counterexample_card_three`). Accordingly, `freiman_r_one_relaxed` includes the explicit hypothesis `4 ≤ #A`.
- **Background citation of Theorem 4 (`main.tex:78-83`)**: Freiman's theorem (`Theorem 4`) is cited as historical motivation in Section 1 and is not used in any proof in the paper; the relaxed `r = 0` and `r = 1` results (`main.tex:86`) are proved directly from `theorem_2_vosper` and `theorem_3`.
- **Axioms**: Every theorem in this package compiles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
