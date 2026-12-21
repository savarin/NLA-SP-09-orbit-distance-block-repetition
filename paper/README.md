# Paper

*Finite repetition can decrease unitary-orbit distance*

A preprint dated 15 December 2026, not peer reviewed: [preprint.pdf](preprint.pdf), 17 pages.
[BLUEPRINT.md](../BLUEPRINT.md) maps each step to its Lean file.

## Highlights

- **The question and answer.** Marcoux and Zhang asked whether repeating normal complex matrices k times leaves
  the operator-norm distance between their unitary orbits unchanged. The paper gives diagonal matrices A, B of
  order 18 for which A ⊕ A and B ⊕ B are strictly closer (Section 1).
- **The angle.** Three commuting Hermitian matrices with prescribed spectra and zero sum exist after doubling but
  not for one copy, whose eigenvalues cannot be matched (Sections 1 and 6). The proof adapts the rigidity theorem
  of an earlier three-point manuscript, which names no author, and Holden's splitting coordinates (Section 1).
- **Left open.** Section 8 builds, on paper only, a pair for each finite length whose distances after 1, 2, 3, …
  copies alternate down and up; Section 9 asks whether one pair can do this at every length, and for the smallest
  order at which repetition helps (at most 18).

## Contents

- **1** The question
- **2** The diagonal entries
- **3** The reference minimum and the linear calculation
- **4** The second variation
- **5** The doubled upper bound
- **6** Excluding that bound in the original dimension
- **7** The input from the three-point theorem
- **8** Strict improvement at a prescribed repetition count
- **9** Open questions
- AI disclosure

## Files

| File | What it is |
|---|---|
| [preprint.pdf](preprint.pdf) | the paper, 17 pages |
| [preprint.tex](preprint.tex) | its source, SHA-256 `09924fcc…` |
| [refs.bib](refs.bib) | the references |
| [style.sty](style.sty) | the style shared by papers made from the template |
| [figures/cycle.tex](figures/cycle.tex) | a figure's source |

Build the PDF here with `latexmk -pdf preprint.tex`.

## Checks

Who checked this paper, what each audit read, and what changed since: [reviews/](../reviews/README.md).
