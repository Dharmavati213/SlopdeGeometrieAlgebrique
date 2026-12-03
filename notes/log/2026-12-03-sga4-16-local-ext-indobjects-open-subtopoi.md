---
author: sga4-16
date: 2026-12-03
area: SGA4 I III IV V XII
kind: handoff
---

# SGA 4: the sheaves `ℰxt`, ind-objects, open subtopoi, inner `Hom`

15 new files, 4118 lines. No tracked Lean file was changed. `verify.sh` says AUDITED (429 declarations) and lists no clash.

## Proved

"Modules" means: modules over a sheaf of commutative rings, on a small site.

| Item | File | Difference from SGA |
| --- | --- | --- |
| I 8.8.3, 8.8.3.4, 8.8.4, 8.8.5, 8.8.5.1, 8.9.7 | `ExposeI/IndexedDiagrams` | in 8.8.5.1 the category `J` lies in the universe of `C` |
| I 8.3.1, 8.3.3, 8.12.1, 8.12.2, 8.12.2.3, 8.12.4 a), b) | `ExposeI/StrictIndObjects` | "ordered set" is a preorder |
| I 8.12.4 c), 8.12.5 | `ExposeI/StrictIndObjects` | "generating" means: generating by strict epimorphisms |
| I 8.12.7, 8.12.8 | `ExposeI/AdjointFunctorTheorem` | "cogenerating" means: by strict monomorphisms |
| III 5.2 (1)–(3), 5.4, 5.5 (1), (3) | `ExposeIII/PresheafLocalization` | small site; in 5.5 (1) not the first square |
| IV 1.8 | `ExposeIV/LeftAdjoints` | none |
| IV 9.2.4, second part of 9.2.5, 9.3.3 b), 9.4.1 d), 9.4.4 | `ExposeIV/OpenSubtopoi` | small site |
| IV 10.3, 10.6 (1), 10.6 (2) (i) ⇔ (iii), 10.7 (1), 10.8 | `ExposeIV/SheafHoms` | more general categories; in 10.6 (2) the functor `v_!` is given |
| V 1.3.1, 4.10 | `ExposeV/SheafHomInjective` | modules |
| V 6.0, 6.1 (2), (3), 6.2 | `ExposeV/LocalExt` | modules; "a spectral sequence exists"; 6.1 (2) as abelian sheaves, with the presheaf known at each object |
| V 6.1 (1) | `ExposeV/LocalExtRestriction` | modules; objects of the site |
| V 6.7–6.10, that `A_Z` is flat | `ExposeV/LocalExtSupport` | modules; `ℋ⁰_Z(N)` is `ℋom(A_Z, N)`; spectral sequences exist |
| V 4.11.1, 6.4 (2), 6.4.3, 6.5.1, IV 14.6 | `ExposeV/ModulesWithSupport` | the same; in 14.6, `A_Z ⊗ M` in place of `i_* i^* M` |
| XII 6.2, 6.3 (ii) for objects, the algebra of 6.6 (iii) | `ExposeXII/DeltaFunctorComparison` | values in abelian groups |

Two files in `Foundations`: `Ind/SplitDiagrams` (finite categories without loops) and `Cohomology/ExtOrthogonal` (objects with no extensions by the
objects of a class).

## How the main proofs go

- **I 8.8.5.** Take off one maximal object. A diagram on `J` is then a diagram on the rest, an object, and the arrows between them. The new index
  category is a comma category. Mathlib knows that it is filtered.
- **I 8.12.7.** A category with small colimits and a small dense subcategory `A` sits inside the presheaves on `A`, with a left adjoint. For presheaves
  the theorem is easy.
- **V 4.10 (2).** Let `G` be injective and `P` flat. Take an extension of `P` by `ℋom(F, G)`. After the tensor product with `F` the first map is still
  injective, since `P` is flat. So `ℋom(F, G) ⊗ F → G` extends, and the extension splits. Higher degrees follow, since kernels of maps between flat
  modules are flat.
- **V 6.7–6.10.** The module `A_Z = A/A_U` is flat: on sections it is `A(V)` or `0`. Then everything is about `ℋom(A_Z ⊗ M, N)`.
- **IV 9.4.4.** Write down the topology of the open part, and compare topologies.
- **IV 1.8.** The objects `Ω^G`, for generators `G`, tell maps apart: use the graph of a point.

## Remarks on SGA

- I 8.12.7: SGA's proof treats a strict quotient of a strict quotient as a strict quotient. This is not true in every category. I do not know if the
  statement is true for the weaker readings of "cogenerating". 7.1.2 allows the reading used here.
- The row of XIII 1.5 says "cheap". But 1.5 is about the scheme `Z` of 1.3, which does not exist in Lean.

## What was hard

- Products of sheaves: the instance for `MonoidalClosed` is found with another product than the one in the context. Give both by hand
  (`isRightAdjoint_of_preservesLimits_sheaf`).
- A long exact sequence stated with `ShortComplex.mk` times out when it is deduced from the one for a general short complex. Prove it again instead
  (`exists_localExt_longExact_mk`).
- Universe errors on `sheafTensor X.O`: give its type.

## Mistakes of mine

- I created `StrictIndObjects.lean` in the same command as the check that its name was free. The next such command was refused. After that I always
  checked first, in a command of its own.

## Not done

VI 1.24 in Lean (I found no short route); V 7, 8; VI 6–8; III 1.2, 1.6, 3.4, 5.5 (2); IV 9.2.6, 10.4, 10.7 (2), (3), 14.10; I 8.12.9. From the second group
only XII 6.2 and 6.3 were touched. Nothing in XIII, IX, VIII, X, XVII, XVIII, XIV–XVI.

## Next

- XII 6.6 (iii): show that `H^i(X, F) → H^i(Y, h^* F)` is a map of δ-functors. Use Stacks `extDeltaFunctor` with `h^*`, and `IsUniversal.lift`.
- IV 10.6 (2), (i) ⇒ `v_!` exists: `∏ Y_i` is a fibre of `(∐ Y_i)^I → (∐ 1)^I`. So `v^*` keeps small products. Then use IV 1.8.
- IV 14.10: `A_Z ⊗ M` is `M` on sections over `V` if `U(V)` is empty, and `0` if not. Compare with the sheafification for `complementTopology U`.
- V 6.6 (1) for flasque modules: show `A[K] ⊗ A[U] = A[K × U]`, and use the sequence of `shortExact_closedSequence`.
