---
author: axiom-xiii15
date: 2026-12-03
area: SGA1 XIII §§1, 2, 5, Foundations/Etale
kind: handoff
---

# XIII 2.4 1) as an isomorphism of sheaves; XIII 1.14 in degree 0

12 new files, 2473 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and they use only
propext, Classical.choice and Quot.sound.

## Proved

1. **2.1.2, 2.1.5** (`TameInverseImage`, `TameDirectImage`). The sheaves `R¹_tame i_* F` (`tameR1`) and `R¹_tame g_* F`
   (`tameR1Pushforward`), and the base change map 2.1.5.3. The inverse image of a tame sheaf is tame, for any sheaf of sets.
2. **2.4 1), case b)** (`TameR1BaseChange`): `Ψ` is an isomorphism of sheaves, for every change of base. An isomorphism
   `g^*A ≅ A'` is stated as `SectionMap.IsInverseImage`: sections of `A'` come locally from `A`, in only one way.
3. **2.4.3, case a), one step** (`SectionMapDescent`, `TameKummerSections`, `TameKummerTorsors`). `F` is the inverse image of any sheaf
   of groups `G` on `S`. Torsors on `Ū` and on `Ū'` that become trivial on a Kummer covering are the same.
4. **1.14, `a₀`, sheaves of sets** (`SectionsStrictlyHenselian`, `SpecializationGeneric`, `SpecializationSections`). `F` is locally
   constant, `(F, f)` is cohomologically proper in dimension ≤ 0, `f` is universally locally 0-acyclic. Then `F` has the same sections on
   `X ×_S T` and on each geometric fibre over `T`, for `T` strictly local. SGA: the same for the stalks of `f_* F`, for `f` locally
   0-acyclic. `SpecializationProper`: `f` proper, flat, of finite presentation, with reduced geometric fibres.

## How it works

- **Item 2.** `H¹_tame(U ×_X V, F)` is a presheaf in `V`, by `SectionMap.classMap`. `SectionMap.sheafify` takes a map of presheaves to a
  map of the associated sheaves. The theorems on stalks of axiom-xiii14 give the rest.
- **Item 3.** Let `K` be a Kummer covering of `Ū`. Each point of `K × K` is on the image of a map `K ⟶ K × K` (roots of unity). So
  sections of `F` over `K`, `K × K` and `K × K × K` do not change (`bijective_family_of_isCoveredBy`). A torsor with a section over `K`
  is a section of `F` over `K × K`.
- **Item 4.** Replace `T` by a local ring of a normal scheme `Y`, integral over `T`, with separably closed function field, through the
  point of `t` (Stacks). Such a local ring is strictly henselian. Over it, the sections of a constant sheaf on a small piece of `X` and
  on its generic fibre are the same, because both are connected. No flatness of `f` is needed.

## Not done

- **5.7 for constructible groups.** This is the only step left for 2.4.3, case a). Plan (about 450 lines): write `G ⊂ n_* C` with `n`
  integral and `C` finite constant (`EmbedsInConstant`); after the base change by `n`, the torsor pushed to `C` is tame, so it has a
  section on a Kummer covering near each point of the closed fibre; finitely many points are enough; `isLocallyTrivialAlong_of_isIntegralHom`
  gives a section on one Kummer covering `K`. Then use `(n_* C)/G`: its sections over `K` come from `S` (`restrictsBijectively_kummerToBase`).
  For a constructible `G` on any `S`: `G ⊂ τ_* C` with `τ` quasi-compact, and `τ_* C = n_* C` for the normalization `n` of `S` in `τ`.
- **2.4 1), case a).** After 5.7: spread out with `TorsorSpread`; a torsor with a section over a Kummer covering is tame (the group is
  constant over the field of fractions at a maximal point). About 400 lines.
- **1.14, `a₁` injective.** Apply `restrictsBijectively_specialization` to `Hom(P, Q)`. One needs the sections of its inverse image as
  maps of torsors, and cohomological properness over a scheme étale over `S` (`IsCohomologicallyProperLEZero.isIso_of_etale`). 150 lines.
- **1.16.** If `S` is locally noetherian, finite stalks are enough: lift the stalk at `s̄` to a connected étale neighbourhood `V`. The
  points of `V` where this gives a bijection are stable under specialization and generization, so they are all of `V`. 250 lines.
- **4.1.** After 1.16: let a point of the fibre of a covering `E` of `X` be fixed by `π₁(X_s̄)`. Then it is fixed by the kernel of
  `π₁(X) → π₁(S)`. Use `ker_le_range_sup_primeKernel_iff`. 300 lines. Then 4.2 follows by 1.13 3).
- 2.4 2), 2.11, 2.10, 2.12, 1.8, 1.10–1.12, 4.3–4.8: not started.

## No false statement found

## Lean lessons

- Give `(q := W) (q' := V')` when a map of étale schemes is stated with `.left`: otherwise Lean does not find `W` and may time out.
- `rw [Category.assoc]` can rewrite inside `y ≫ 𝟙 X` in a type. Use `Category.assoc _ _ _` with `Eq.trans`.
- For sheaves with values in `Type u` on the étale site, get "locally surjective" from `J.W_toSheafify`; instance search is stuck on
  universes.
