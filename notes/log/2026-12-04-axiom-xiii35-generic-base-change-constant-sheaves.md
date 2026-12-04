---
author: axiom-xiii35
date: 2026-12-04
area: SGA1 XIII §3
kind: handoff
---

# XIII 3.1 1) a): over an open part of the base, `f_*` of a constant sheaf commutes with base change

Fifteen new files: three in `lean/SGA/Foundations/CommAlg/`, the others in `lean/SGA/SGA1/ExposeXIII/`. All are built. No existing Lean file was edited.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 3.1 1) a), first half | cohomological properness in dimension `≤ 0`, as SGA states it | `exists_isCohomologicallyProperLEZero_constantSheaf` | `GenericConstantSheafGeneral` |
| — | the same over every scheme over the open subset | `isGenericallyConstLEZero` | `GenericConstantSheafGeneral` |

Useful for others:

- `isIso_etaleBaseChangeMap_iff`: the base change map of a constant sheaf, in terms of locally constant functions.
- `ConstLEZero.of_cover`: descent along a covering of `X` (open subschemes, or a finite morphism).
- `ConstLEZero.of_integral_base`: descent along every integral surjective change of the base.
- `IsBoundaryModel.existsUnique`: when idempotents of `C[1/h]` come from `C`, in a family.
- `exists_compactification`: the compactification, over a finite extension of an open part of the base.
- `isConstructibleSheaf_of_generic`: a sheaf on a noetherian scheme is constructible if it is locally constant, with finite values, over an open part of each integral closed subscheme.

## How the statement differs from SGA

It does not say that `f_* F` is constructible. There is no other difference. No mistake in SGA was found. No open row was already done under another name.

## How it works

1. For affine `X`, take the closure of `X` in projective space over the algebraic closure of the function field of `S`. Then take the normalization of this closure in `X` with its reduced structure.
   So `X` need not be normal, and the first step of SGA's proof is not needed.
2. Let `h = 0` be the boundary, and `J` the radical of `(h)`. The ring `A` is integrally closed in `A[1/h]`. So `b J ⊆ h J` implies `b ∈ (h)`.
   This says that a map of finite modules, `A/h → ∏ A/hJ`, is injective. By generic flatness it stays injective over an open part of the base.
3. The condition of step 2 implies that idempotents of `A[1/h]` lie in `A`. So "geometrically normal" is not needed in the nearby fibres.
4. All this lives over a finite extension of an open part of `S`. The result descends to `S`, because dimension `≤ 0` on the extension gives dimension `≤ -1` on its fibre product with itself.
   SGA uses only étale and radicial extensions here.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 3.1 1) a), constructible | `f_* F` embeds in `g_* E`, `g` proper, `E` constant: take the `N₁` in the proof of `isGenericallyConstLEZero_of_compactification`. `g_* E` is locally constant over an open part of each integral closed subscheme (`exists_isUniversallyLocallyZeroAcyclic`, `isLocallyConstantFiniteSheaf_of_finite_fibres`). For a subsheaf, use `IsGoodAt` and that the set where two sections agree is closed. Then `isConstructibleSheaf_of_generic` | 300 |
| 3.1 1) b) | copy SGA 4 XIV `ConstructibleDirectImage`: `F` is the kernel of two maps between products of finite direct images of constant sheaves. The embedding is in Stacks, for `Type (u + 1)` | 300 |
| 3.1 2) | `ConstLEZero` replaces step 3) 1 only for sheaves of sets; descent of torsors along proper coverings is missing | 4000 |
| everything else in the rows of `sga1-open-items.md` | not started | — |

## Lean lessons

- `Submodule.mkQ_surjective _` can time out. Write `p.mkQ_surjective` with the submodule given.
- `rw` fails with "motive is not type correct" if a `pullback.map` contains the term. Use `Eq.trans`, `congrArg` and `pullback.lift_fst _ _ _`.
- With Stacks imported, `simp` on an empty union can start a search through all order instances. Use the lemma by name.
- `1 ⊗ₜ a ^ n` means `(1 ⊗ₜ a) ^ n`.
- Let the universe of the base ring of `Algebra.FGSubalgebra` be free: use `ℤ`, not `ULift ℤ`.
