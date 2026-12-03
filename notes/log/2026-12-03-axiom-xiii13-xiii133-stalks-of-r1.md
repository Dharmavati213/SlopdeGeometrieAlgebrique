---
author: axiom-xiii13
date: 2026-12-03
area: SGA1 XIII §§1, 2, 5, Foundations/Etale
kind: handoff
---

# XIII 1.13 3), the stalks of `R¹f_*` for groups, 5.6.1

7 new files, 2149 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and they use
only propext, Classical.choice and Quot.sound.

## Proved

1. **1.13 3)** (`CohomologicalPropernessQuotient`): `isCohomologicallyProperLEZero_of_isQuotient`. If `F ⊂ G`, `F` is
   cohomologically proper in dimension ≤ 1 and `G` in dimension ≤ 0, then `Q/F` is so in dimension ≤ 0, for each torsor `Q` under
   `G` on `X`. This is SGA's statement. As in the rest of §1, dimension ≤ 1 is the definition without stacks (1.3.1 (ii)).
2. **Stalks of `R¹f_* F`** (`TorsorSpread`), for `f` quasi-compact and quasi-separated and any sheaf of groups `F`.
   `exists_torsor_of_strictLocalization`: every torsor on `X ×_Y Spec 𝒪^{sh}` comes from some `X ×_Y V`, with `V` an étale
   neighbourhood. `exists_iso_of_strictLocalization`: two torsors on `X` that become isomorphic there are isomorphic on some
   `X ×_Y V`. Both hold for any limit of schemes étale over `X`. SGA 2.1.2.1 is about the part `R¹_tame`; I proved nothing about
   tameness here.
3. **5.6.1** (`TameKummerStratum`): `isTamelyRamifiedCovering_iff_globalKummer`. It is stated for coverings and for each finite
   level, with `I` not empty. SGA speaks of the limit of these levels.
4. **Weakly étale change of base** (`WeaklyEtaleBaseChange`): `f_*` of sheaves of sets commutes with it.

## How it works

- **1.13 3), two sections that agree later.** They give torsors `P`, `P'` in `Q`. The sheaf that says where they agree is an
  equalizer of `Hom(P, P') ⇉ Hom(Q, Q)` (`TorsorAgreement`). So it is cohomologically proper in dimension ≤ 0.
- **1.13 3), existence.** A map `P' ⟶ Q'` of inverse images is a section of the inverse image of `Hom(P ∧ G, Q)`
  (`exists_graphSection`). So we do not need that the inverse image of `Hom(P, Q)` is `Hom(P', Q')`.
- **Stalks, without cocycles.** A torsor with a section over an étale covering `v` embeds in the trivial torsor under
  `v_* v^* F`. So it is a section of the sheaf of sets `(v_* v^* F)/F`, and sections of sheaves of sets over a limit are known.

## Not done

- **2.4 1) as a map of sheaves** (case b), then `(F, i)` in dimension ≤ 1 for groups prime to the residue characteristics, then 2.6
  for groups. The steps: (a) a torsor on `Ū'` comes from `Ū` (`bijOn_h1Tame`); (b) it comes from an étale neighbourhood (new, item
  2); (c) the two inverse images on `X'` are isomorphic near the point (new, item 2). Two things are missing. First, for (c), one
  must know that the two composite ways to pull back a torsor agree. `IsInverseImageMap.exists_torsorIso` reduces this to an
  equality of two maps of groups. I would add a lemma for composites of `IsInverseImageMap`, then compute (about 400 lines).
  Second, tameness must pass from `U` to `Ū`, and `X ×` strict localization must be identified with `complementOpens` (about 300).
- **1.14, 1.16, 4.1–4.3.** Not started. For 1.14 in degree 0: replace `S` by the normalization of the closure of the generic
  point in an algebraic closure. Then use `IsUniversallyLocallyZeroAcyclic.isIso_etaleBaseChangeMap` for a constant sheaf.
- **1.8 in dimension ≤ 1.** Assessment: 1.13 2) and 3) give it if `F` embeds in some `G` with `(G, f)` in dimension ≤ 0 and
  `(G, gf)` in dimension ≤ 1. I found no such `G` in general, since the group is on `X` and the proper map starts at `Y`. With
  gerbes, the idea is: the gerbe on `Y` maps faithfully to torsors under `p_* C`, with `p` integral and `C` finite constant
  (normalize closures of points; a gerbe is trivial over a separably closed generic point). An object is then a torsor under
  `p_* C` and a section of a sheaf of sets. This is about 1500–2000 lines.
- 5.7 for constructible groups, 2.4 1) a), 2.4 2), 2.5–2.12: not started.

## No false statement found

## Lean lessons

- A long proof inside a concrete cone (`c.whisker (Over.forget k)`) can time out at `whnf`. State the lemma for any diagram, then
  apply it.
- `rw` fails on étale schemes (`@Etale` is not seen as a `MorphismProperty`). Use `Eq.trans`, `congrArg` and `change` first.
- `verify.sh` uses a shared folder: if another agent runs it at the same time, the axiom audit may not run. Look for `AUDITED`.
