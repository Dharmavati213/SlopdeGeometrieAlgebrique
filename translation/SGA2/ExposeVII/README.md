# SGA 2, Exposé VII — Vanishing criteria, coherence conditions for the sheaves $\underline{\mathrm{Ext}}^i_Y(F,G)$

English translation of the corrected SMF branch (`orig = false`) of
[arXiv:math/0511279](https://arxiv.org/abs/math/0511279); the French is not
in this repository. Draft; not yet compared with the French sentence by
sentence.

| File | Contents |
| --- | --- |
| [`SGA2-VII.tex`](SGA2-VII.tex) | Standalone wrapper (loads [`../sga2-en.sty`](../sga2-en.sty)) and “About this draft” notice |
| [`en-body.tex`](en-body.tex) | §1 Study for $i<n$; §2 Study for $i>n$ (VII.1.1–VII.2.3) |
| [`SGA2-VII.pdf`](SGA2-VII.pdf) | Compiled PDF |

Build: `make -C translation/SGA2/ExposeVII`.

## Source points retained as printed

None recorded yet. Apparent slips in the French that the translation keeps
belong here, with their location.
- VII.2.3 (`en-body.tex`): the printed `P = Y ∩ Supp F ∩ (X − Y)` is empty; the proof needs
  `P = Y ∩ closure(Supp F ∩ (X − Y))`. Not compared with the French. (sga2-i7, 2026-12-03)
- VII.2.2: the sentence before it says only "`X` locally noetherian", without the regularity assumed in §2; the
  lemma needs it (a plane and a line meeting in a point). (sga2-i7, 2026-12-03)
