# SGA 2, Exposé XI — Application to the Picard group

English translation of the corrected SMF branch (`orig = false`) of
[arXiv:math/0511279](https://arxiv.org/abs/math/0511279); the French is not
in this repository. Draft; not yet compared with the French sentence by
sentence.

| File | Contents |
| --- | --- |
| [`SGA2-XI.tex`](SGA2-XI.tex) | Standalone wrapper (loads [`../sga2-en.sty`](../sga2-en.sty)) and “About this draft” notice |
| [`en-body.tex`](en-body.tex) | §1 Comparison of $\mathrm{Pic}(\hat X)$ and of $\mathrm{Pic}(Y)$; §2 Comparison of $\mathrm{Pic}(X)$ and of $\mathrm{Pic}(\hat X)$; §3 Comparison of $\mathbf{P}(X)$ and of $\mathbf{P}(U)$ (XI.1.1–XI.3.18) |
| [`SGA2-XI.pdf`](SGA2-XI.pdf) | Compiled PDF |

Build: `make -C translation/SGA2/ExposeXI`.

## Source points retained as printed

Apparent slips in the French that the translation keeps belong here, with their location.

- XI.3.17 e) (`en-body.tex`, Lemma XI.3.17; French p. 107 of arXiv:math/0511279): "for every
  closed `y` of `X`, `y ∈ Y`, the ring `O_{X,y}` is parafactorial" — the French reads the same.
  The proof applies XI.3.12 3) at the points of `X − U`, `U` an open neighbourhood of `Y`, which
  are closed points of `X` *not* in `Y`; the hypothesis must be read `y ∉ Y` (as in Stacks Tag
  0F2F, condition (2): the maximal ideals of `A_f`). The Lean statement
  (`SGA.SGA2.ExposeXI.bijective_schemePullbackClass_puncturedClosedFibre`) uses `y ∉ Y`.
  (sga2-xi, 2026-12-02)
- XI.3.14 (`en-body.tex`): "factorial in codimension `≥ 3`" must be read "`≤ 3`", as the parenthesis
  that follows it and the first line of the proof say. Not compared with the French. The Lean
  statement (`SGA.SGA2.ExposeXI.SamuelStatement`) uses `≤ 3`. (sga2-xi2, 2026-12-02)
