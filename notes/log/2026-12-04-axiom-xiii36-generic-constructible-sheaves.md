---
author: axiom-xiii36
date: 2026-12-04
area: SGA1 XIII §3
kind: handoff
---

# XIII 3.1 1): direct images of constructible sheaves over an open part of the base

Seven new files: one in `lean/SGA/Foundations/Etale/`, six in `lean/SGA/SGA1/ExposeXIII/`. All are built and pass `verify.sh`. No existing Lean file was edited.
The module list is in the scratchpad: `axiom-xiii36/modules.txt`.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 3.1 1) a) | as SGA states it: `f'_* F'` is constructible too | `genericCohomologicalPropernessStatement` | `GenericConstantSheafConstructible` |
| 3.1 1) b) | when `S` is noetherian and Nagata | `exists_isCohomologicallyProperLEZero_of_isConstructibleSheaf` | `GenericConstructibleProper` |
| SGA 4 IX 2.9 (ii) | on a noetherian scheme, a subsheaf of a constructible sheaf is constructible | `isConstructibleSheaf_of_mono` | `ConstructibleSubsheaf` |
| SGA 4 IX 2.6 | pushouts and finite products of constructible sheaves, noetherian base | `isConstructibleSheaf_pushout`, `isConstructibleSheaf_pi` | `ConstructiblePushout` |
| SGA 4 XIV 1.1, a part | proper direct image of a locally constant sheaf with finite values, noetherian base | `isConstructibleSheaf_pushforward_of_isProper` | `ConstructibleSubsheaf` |
| — | `f_* E` is constructible for `f` of finite type to a noetherian Nagata scheme | `isConstructibleSheaf_pushforward_of_constantValue` | `ConstantSheafNagata` |

Useful for others:

- `IsConstructibleSheaf.etalePullback`: inverse images of constructible sheaves are constructible.
- `IsConstructibleSheaf.exists_opens`: on an integral scheme over `Y`, a constructible sheaf is locally constant over a nonempty open part.
- `exists_opens_of_isClosed_agreement`: a sheaf is locally constant over an open part of an irreducible scheme if the sets where two sections agree are closed and the
  generic stalk is finite.
- `exists_eq_map_of_connectedSpace`: on a connected scheme, a map of constant sheaves comes from a map of sets.
- `Scheme.constSheafValue` (Foundations): the constant sheaf with explicit sections, so that maps of constant sheaves can be computed.
- `mono_unit_of_surjective`, `eq_of_forall_unit_eq`: `F ⟶ p_* p^* F` is injective when `p` is surjective (or for a family that reaches all points).
- `GenericallyHolds`: a property holds over every scheme over a nonempty open part of `S`; it moves along open immersions and dominant maps.
- `IsProperOver W s f A`: base change maps are isomorphisms over `W`; with forks, finite products and `pushforward` (XIII 1.13 1), 1.6 2)).

## How the statements differ from SGA

- **3.1 1) a)**: no difference.
- **3.1 1) b)**: `S` is noetherian and Nagata, and `X`, `Y` are of finite type. SGA allows any irreducible `S`. Two steps are missing:
  1. SGA brings `F` down to a noetherian model. Stacks 09YU does this, but for sheaves with values in `Type (u + 1)`, and there is no bridge yet between its
     notion of constructible sheaf and ours (`Scheme.IsConstructibleSheaf`, values in `Type u`).
  2. Here `F` is embedded with morphisms of finite type, not finite ones. Their direct images are constructible when the base is Nagata. Stacks 09Z6/09Z7 give finite
     morphisms, again in `Type (u + 1)`.

## How it works

1. **"`f_* F` is constructible" needs no compactification.** Let `N` be the normalization of `Y` in the reduction of `X`. The direct image of a finite constant sheaf
   on `X` is the direct image of the same constant sheaf on `N`. If `Y` is noetherian and Nagata, `N` is finite over `Y` (Stacks 03GR), so the result is
   constructible. SGA's base of finite type over `ℤ` is Nagata. Over the open part where base change holds, `f'_* F'` is an inverse image of this sheaf.
2. **Subsheaves.** If `F ⊆ G` and `G` is locally constant, the set where two sections of `F` agree is closed. Then sections that represent each germ once at the generic
   point do so everywhere nearby.
3. **3.1 1) b)** as in SGA: `F ⊆ G = ∏ τ_*E`, the pushout `G ⊔_F G ⊆ H = ∏ σ_*E'`, `F` is the equalizer of `G ⇉ H`. Base change holds for `G` and `H` over an
   open part by 3.1 1) a) and 1.6 2), so for `F` by 1.13 1).

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 3.1 1) b) for any `S` | prove `IsConstructibleSheaf F ↔ IsConstructibleEtaleSetSheaf (ULift F)` with `isConstructibleEtaleSetSheaf_iff_stratification`; the hard part is Stacks' `IsFiniteLocallyConstant` on `J.over U` versus `etalePullback` | 300 |
| 3.1 1) b) without "Nagata" | same bridge, then Stacks 09Z7 (finite, finitely presented morphisms) | 150 |
| 3.1 2), 3.1.1–3.1.3, and all other rows of the task | not started | — |

## Lean lessons

- With much of the Stacks library imported, `IsNoetherian X → IsLocallyNoetherian X` can time out by instance search (a `LinearOrder (Submodule …)` search). Use
  `isLocallyNoetherian_of_isNoetherian` (in `ConstructibleSubsheaf`).
- `HasLimit (Discrete.functor G)` for sheaves in `Type u` gets stuck on universes. The high-priority instance `hasLimit_discrete_etaleSheaf` (in `GenericConstructibleSheaf`),
  built from a lemma with explicit universes, fixes it.
- `toSheafify` for `Type u` presheaves gets stuck on universes when Stacks is imported, but not in a small file. `Scheme.constSheafValue` therefore lives in a
  Foundations file with few imports.
- A lemma whose arguments are all implicit (here `IsProperOver.of_isLimit_fork`) can take minutes to unify with a fork. Give the arguments by name.
- Use `clear_value` on a big `let` before the final `refine`.
