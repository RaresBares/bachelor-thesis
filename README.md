# The Description Complexity of an Antenna

**Optimal Encoding and Sampling of Electromagnetic Far and Near Fields**

Bachelor Thesis, Rares Sahleanu, ETH Zurich, Fall Semester 2026.
Supervisor: Prof. Dr. C. Studer. Co-Supervisor: Alexander Stutz-Tirri.

The final version of the thesis is [`Bachelor_Thesis_Rares_Sahleanu.pdf`](Bachelor_Thesis_Rares_Sahleanu.pdf).

## Structure

```
thesis.tex          Main file: title page, order of the chapters
iisreport.cls       Document class of the Integrated Systems Laboratory (IIS)
macros.tex          Notation and theorem environments
acronyms.tex        Acronyms
references.bib      Bibliography
frontmatter/        Abstract, acknowledgments, use of generative AI, declaration of originality
chapters/           Related work, roadmap, background and conclusion
proofs/             One file per result; the result chapters are generated from these files
proofs/appendix/    Proofs of known results (Appendix "Proofs")
proofs/notation/    Notation at the beginning of each result chapter
proofs/overview/    Overview at the end of each result chapter
appendix/           Appendices
figures/            Figures (TikZ/pgfplots); figures/cover/ contains the title page illustration
tikztool/           TikZ styles
lean/               Lean 4 + Mathlib proofs of the results marked with L∃∀N (see lean/README.md)
```

## Building

Requires a TeX Live installation with `latexmk`.

```sh
make            # builds build/thesis.pdf
make watch      # rebuilds on every save
make clean      # removes the build output
```

The result chapters are generated from `proofs/*.tex` by `.latexmkrc` on every build
(`build/proofs_index.tex`), grouped by the `Part` field in the header of each file.
Therefore the thesis must be built with `latexmk`.

## Lean

```sh
cd lean
lake exe cache get
lake build
```
