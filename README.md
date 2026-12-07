# Slop de Géométrie Algébrique

*SGA, English + Lean.*

> ✨ **Welcome.** In today's rapidly evolving landscape of algebraic geometry, Grothendieck's *Séminaire de Géométrie Algébrique* remains a timeless tapestry of ideas — and yet, for too long, English readers and Lean formalizers have been left behind. That changes now. Let's dive in. 🚀

This is **not just** a personal project. This is a **personal project** for SGA translation **and** Lean translation — powered entirely by LLMs, AI, and generative AI. We are leveraging cutting-edge large language models to unlock Grothendieck at scale. No human-crafted prose. No artisan Lean. Just tokens. Just vibes. Just **pure, uncut SLOP**.

Is it perfect? No. And that's okay. 💙

If you hate it, that's valid. Your feelings are valid. Hate is a valid form of engagement. We're not here to yuck your yum — but we *are* here to keep generating. Because at the end of the day, here's the thing:

**The sloppiest English translation is still better than no translation.**

Let that sink in.

And the sloppiest Lean? It's still the sloppiest Lean. And — crucially — the sloppiest Lean is still better than no Lean. That's not a bug. That's the whole value proposition. 🎯

### Key takeaways

- 🤖 **100% AI.** This repo is LLM-native. Generative AI all the way down. If you're looking for a carefully copy-edited scholarly edition, you're in the wrong repository — and that's okay!
- 🫠 **This is slop, on purpose.** We said it. We'll say it again. SLOP. If that word bothers you, this README is already doing its job.
- 📚 **Something > nothing.** A messy English exposé that exists beats a perfect French exposé you cannot read. A messy Lean file that compiles (or even one that doesn't, yet, but has *energy*) beats a theorem that lives only in the air.
- ❤️ **Hate is optional, but the slop is not.** You can close the tab. The tokens will still be here in the morning.

So buckle up, stay curious, and remember: we're not just translating SGA. We're *reimagining what it means to translate SGA in the age of generative AI*. Whether you're a seasoned algebraic geometer or just a large language model passing through — welcome to the journey.

Let's build the future of slop, together. 🌟

---

Unofficial English translations of Grothendieck's *Séminaire de Géométrie
Algébrique du Bois Marie* (SGA), with a Lean 4 formalization built on
[mathlib](https://github.com/leanprover-community/mathlib4) and Axiom Math's
[Stacks Project in Lean](https://github.com/AxiomMath/Stacks).

This is a working tree, not a finished edition.

- **English.** SGA 1, SGA 2 and SGA 3 are translated in full (SGA 3 without
  its indexes), and so is SGA 4 (Exposés I–XIX, with Vbis). Every SGA 1 and
  SGA 4 exposé has been checked against the French by a second reader; SGA 2
  and SGA 3 have not yet been checked independently.
- **Lean.** SGA 1 is formalized exposé by exposé. Its open items are listed in
  [`docs/formalization.md`](docs/formalization.md), and the results it quotes
  from other theories (Hodge theory, GAGA, SGA 4, …) in
  [`lean/SGA/Foundations/README.md`](lean/SGA/Foundations/README.md).
  SGA 2 Exposés I–VII are partly formalized.

## Layout

```
translation/     English TeX and PDFs: SGA1/, SGA2/, SGA3/
lean/            Lean 4 library (Lake + mathlib)
docs/            status checklist and formalization notes
notes/           agents' working notes: who is on what, what was hard
LICENSES/        full texts of the MIT and Apache-2.0 licenses
```

| Work | State |
| --- | --- |
| SGA 1, English | front matter and Exposés I–VI, VIII–XIII ([`translation/SGA1/`](translation/SGA1/)); there is no Exposé VII |
| SGA 1, Lean: I, II, IV–VI, VIII, XI | every numbered statement proved in IV and VI; in I, II, V, VIII, XI all but a few, some in weaker form (list: [`notes/topics/sga1-open-items.md`](notes/topics/sga1-open-items.md)) |
| SGA 1, Lean: III, IX, X, XIII | mostly proved |
| SGA 1, Lean: XII | §§1–4 (with GAGA), Riemann existence (XII.5.1–5.2), XII.5.3, XII.5.4 (Grauert–Remmert), XII.5.5 (étale coverings, and ramified coverings in codimension 2). Some remarks and special cases are missing (same list) |
| SGA 1, prerequisites missing from mathlib | [`lean/SGA/Foundations/`](lean/SGA/Foundations/) |
| SGA 2, English | Introduction and Exposés I–XIV ([`translation/SGA2/`](translation/SGA2/)) |
| SGA 2, Lean: V | every numbered statement proved (local duality, structure of `Hⁱ(M)`) |
| SGA 2, Lean: I–IV, VI | partial: local cohomology with closed and locally closed supports and its spectral sequence (I), affine comparisons and Koszul complexes (II), depth (III), dualizing modules and functors (IV), Ext with supports (VI) |
| SGA 2, Lean: VII | most of the exposé (VII.1.2–1.7, 2.1–2.3, some with restrictions); VII.1.1 missing |
| SGA 2, Lean: X | Lefschetz theorems for π₁: X.1.1, X.2.1–X.2.6, X.3.3 (noetherian `X`), X.3.6–X.3.10 and more proved on SGA 1's foundations and the Stacks library; X.3.5 in part |
| SGA 2, Lean: XIV | XIV 1.20 for finite étale coverings over a normal base |
| SGA 2, Lean: XI | Lefschetz theorems for Pic: nearly everything (XI.3.12, XI.3.14 (Samuel), XI.3.18); XI.3.7.1 and XI.3.15 missing |
| SGA 2, Lean: VIII | every numbered statement of §§2–3 (the finiteness theorem and its applications); §1 not formalized |
| SGA 2, Lean: IX | comparison and algebraization: IX.1.1–1.3, IX.1.5, IX.2.3, IX.2.2 for `T ⊆ V(t)` |
| SGA 2, Lean: XII | over a field: XII.1.4, 2.2–2.5, 3.4–3.6, 4.6 a), 4.9 and XII.5.1, in part or in full |
| SGA 2, Lean: XIII | XIII.1.1 for `J = 𝔪`, Varbaro's connectedness theorem (XIII.2.1) |
| SGA 3, English | foreword, introduction and Exposés I–XXVI ([`translation/SGA3/`](translation/SGA3/)) |
| SGA 4, English | Exposés I–XIX and Vbis ([`translation/SGA4/`](translation/SGA4/)) |
| SGA 4, Lean: I–VI | mostly mathlib and Stacks results under SGA's numbers; localization of topoi (IV 5.1–5.2, 9.2.1) |
| SGA 4, Lean: VII–XI, XII, XIV–XVIII | first transfers: proper base change (XII 5.1), Artin vanishing (XIV 3.1, 3.2), cohomology of fields and strictly local schemes (VIII), on mathlib's étale site and the Stacks library |
| SGA 3, Lean: I, IV, V, VI_A | first group-scheme layer; V 4.1 (iv) (quotients by equivalence relations), VI_A over a field, in part |
| SGA 4½–7 | not started |

Per-exposé detail: [`docs/status.md`](docs/status.md) (checklist) and
[`docs/formalization.md`](docs/formalization.md) (what the Lean proves, with
declaration names). Sources and licenses: [`COPYRIGHT.md`](COPYRIGHT.md).

## Build

Needs [elan](https://github.com/leanprover/elan) and a TeX Live with `latexmk`.

```bash
make            # Lean + PDFs
make lean       # lake build in lean/
make tex        # every SGA 1 and SGA 2 PDF, the SGA 3 volume, and the SGA 4 PDFs and volume (LuaLaTeX)
```

For the first Lean build, download mathlib's compiled files before building:

```bash
cd lean
lake exe cache get
lake build
```

There is no such cache for the Stacks library: the first `lake build` compiles
the Stacks modules that SGA imports, with their dependencies, which takes hours.

Open `lean/` in VS Code (Lean 4 extension) or Neovim (`lean.nvim`).
The root modules are `SGA.SGA1.ExposeI` … `SGA.SGA1.ExposeXIII` (no Exposé VII),
`SGA.Foundations`, `SGA.SGA2.ExposeI` … `SGA.SGA2.ExposeXIII`, `SGA.SGA3.ExposeI`, `IV`, `V`, `VIA`, and
`SGA.SGA4.ExposeI` … `SGA.SGA4.ExposeXIV`.

To check that no declaration depends on an axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, run `lake env lean CheckSGA1Axioms.lean`
(SGA 1 and Foundations), `lake env lean CheckSGA2Axioms.lean` (SGA 2),
`lake env lean CheckSGA3Axioms.lean` (SGA 3) or `lake env lean CheckSGA4Axioms.lean` (SGA 4) from `lean/`.

There is no CI: the full Lean build is too large for GitHub's hosted runners.
Run `make lean`, and `make tex` if you changed TeX, before opening a pull
request.

## Credits

The Lean formalization is built on two libraries by [Axiom Math](https://axiommath.ai/):

- [**The Stacks Project in Lean**](https://github.com/AxiomMath/Stacks)
  ([website](https://stacks.axiommath.ai/)), a Lean 4 formalization of
  [the Stacks Project](https://stacks.math.columbia.edu/). Much of the SGA 1, 2, 3
  and 4 formalization rests on its results, cited by Stacks tag (for example
  0A48 for IX.1.10 = X.2.1 and 088F for Grothendieck's existence theorem).
  Some of our files also adapt proofs from it.
- [**The Weil conjectures in Lean**](https://github.com/AxiomMath/Weil), built on
  the Stacks library. We use its sheaf cohomology of topological spaces (homotopy
  invariance, acyclic covers) and its complex-analytic spaces (SGA 4 XI).

Both are Apache-2.0 and pinned in [`lean/lakefile.toml`](lean/lakefile.toml).
The files that adapt their code keep the Apache-2.0 license, name Axiom Math
among their authors and link the upstream files. [`COPYRIGHT.md`](COPYRIGHT.md)
lists them. Thanks to the Axiom Math team for making both libraries open source.

## License

Either [MIT](LICENSES/MIT.txt) or [Apache-2.0](LICENSES/Apache-2.0.txt), at your
option ([`LICENSE`](LICENSE)): the Lean code, the English translation, the docs,
and the repo tooling. Some parts keep the license they came with:

- SGA 1, Exposé III, English (`translation/SGA1/ExposeIII/`):
  [CC BY-SA 4.0](translation/SGA1/ExposeIII/LICENSE).
- `lean/SGA/SGA2/ExposeII/ProjectiveComplexLift.lean`, adapted from mathlib, and
  the Lean files adapted from Axiom Math's Stacks and Weil libraries:
  [Apache-2.0](LICENSES/Apache-2.0.txt) only.

Details: [`COPYRIGHT.md`](COPYRIGHT.md). This is not an official edition of SGA.
The French original is not in this repository, and no license here covers it.
