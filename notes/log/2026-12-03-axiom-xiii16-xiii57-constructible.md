---
author: axiom-xiii16
date: 2026-12-03
area: SGA1 XIII §§2, 5, Foundations/Etale
kind: handoff
---

# XIII 5.7 for constructible groups; XIII 2.4 1), case a), in part

11 new files, 2560 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and they use only
propext, Classical.choice and Quot.sound.

Notation: `Ū` is the strict localization of `X` at a point of the divisor, minus the divisor. `S̄` is the strict localization of `S`. A
Kummer covering of `Ū` adds `k`-th roots of the equations of the divisor, with `k` invertible.

## Proved

1. **5.7** (`TameTorsorsConstructible`): `isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf`. Let `G` be a constructible sheaf
   of groups on `S̄`, and `F` its inverse image on `Ū`. A torsor under `F` is tame if and only if it has a section over some Kummer
   covering. SGA uses the limit `Ũ` of these coverings instead. `S` is arbitrary. The geometric point has values in an algebraically
   closed field.
2. **SGA 4 IX 2.14 (ii) for groups** (`ConstructibleGroupEmbedding`): `embedsInConstant_of_isConstructibleSheaf`. On a quasi-compact and
   quasi-separated scheme, a constructible sheaf of groups embeds in `n_* C`, with `n` integral and `C` a finite constant group. SGA 4
   has `n` finite and a finite product.
3. **2.1.4, change of group** (`TameTorsorMap`): if `P` is a tame torsor and `P → Q` a map to a torsor under a finite constant group,
   then `Q` is tame.
4. **2.4.3, case a), on strict localizations** (`TameTorsorsFromBase`): `H¹_tame(Ū, F) → H¹_tame(Ū', F')` is bijective. `G` is a sheaf on
   `S` whose inverse image on `S̄` is constructible.
5. **2.4.3, case a), near a point** (`TameTorsorsNearFromBase`): a tame torsor on `U'` comes, near the point, from a torsor on `U`
   which is tame on `Ū`. Two tame torsors on `U` with the same inverse image on `U'` are isomorphic near the point.

## How it works

- **5.7, from tame to a section.** Write `G ⊂ n_* C`. This is SGA's proof. The torsor gives a torsor `Q` under `C` on `Ū ×_S̄ Z`, which is
  tame. So it has a section over a Kummer covering near each point over the closed point. Finitely many points are enough. As `Z → S̄` is
  integral and `S̄` is strictly local, these sections give one section over all of `Ū ×_S̄ Z`. Then use sections of `n_* C / G`.
- **5.7, from a section to tame.** Let `K` be a Kummer covering on which the torsor has a section. Over the field of fractions at a
  maximal point, the group is constant. So the torsor is there a quotient of copies of `K`, and `K` is tame.
- **The embedding.** Finitely many affine `T_k` cover `S`, such that `G` is constant with finite value `E_k` on `T_k`. Left translations
  embed `G` on `T_k` in the constant group of permutations of `E_k`. So `G` embeds in `τ_* C`, for `τ : ∐ T_k → S`. The direct image of
  `C` on the normalization of `S` in `∐ T_k` is constant. The proof of this uses mathlib: normalization commutes with étale base change.

## Not done

- **2.4 1), case a), the rest.** (a) The torsor near a point is tame on a neighbourhood, not only on `Ū`. Plan (150 lines): take the
  covering `kummerOver` of `U` on the open set where `k` is invertible. It is finite étale, and tame on `Ū`
  (`isTamelyRamifiedSheaf_kummerEtale`), so it is tame on a neighbourhood (`exists_isTameOn_nbhd`). The section of the torsor over it comes
  from a neighbourhood (`exists_toLimitSections_eq`). Then use `isTamelyRamifiedSheaf_of_nonempty`. (b) The assembly over `X`: repeat
  `isSurjectiveTameBaseChangeR1` and `isInjectiveTameBaseChangeR1` with `exists_torsor_near_fromBase` and `exists_iso_near_fromBase`
  (400 lines, mostly the same text). Where these use that a torsor is locally constant, use `IsTamelyRamifiedSheaf.of_flat`.
  (c) `G` only locally on `X` and `S`: tameness relative to `S` and to an étale `S₁ → S` must be compared (60 lines).
- The limit `Ũ` in 5.6.1 and 5.7. 2.4 2), 2.11, 2.10, 2.12, 1.8, 1.10-1.12, 1.14 for groups, 1.16, 4.1-4.8: not started. The plans for
  1.14, 1.16 and 4.1 in the log of axiom-xiii15 still hold.

## A misprint

XIII 5.7 says that `g̃` goes from `Ũ` to `S̃`. No `S̃` is defined. It must be `S̄`: the proof uses `Ũ → S̄`. I found no false statement.

## Lean lessons

- A proof that times out at `whnf` with the error on its first line: look for an argument whose type Lean must guess. Here `hP'.of_iso e`
  was stuck; a `have` with the full type was fast.
- To avoid a map of fibre products over `S`, work over the strict localization `S̄`: maps from a strictly local scheme to `S̄` are known
  by their geometric point (`existsUnique_lift_strictLocalization`).
- For a property that depends on a geometric point `ξ`, state lemmas for `ξ` and a hypothesis `ξ₁ ≫ g = ξ`, then use `subst`.
