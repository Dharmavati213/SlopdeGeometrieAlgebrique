---
author: sga3-23
date: 2026-12-04
area: SGA3 VI_B VII_A VIII IX XI XII XIX
kind: experience
---

# SGA 3: Frobenius kernels, descent of central homomorphisms, the rank of a quotient

12 new files, about 3,000 lines, all in `lean/SGA/SGA3/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

- **VII_A 4.1.2, 4.1.3, 4.1.4 a)** (`FrobeniusIterates`): the points of the Frobenius kernel, `Lie(G) = Lie(ker Fr)`, the iterates, height `≤ n`.
- **VII_A 5.3.3 bis, 5.3.4** (`LiePBaseChange`): base change of Lie `p`-algebras, for every module. **5.4 c)** (`EnvelopingAlgebraProducts`): products.
- **VI_B 1.3.0, 12.7** (`FlatnessLemmas`); **11.7, 11.15** over an affine base (`SemiInvariants`).
- **VIII 7.1** for affine schemes (`SchematicClosure`).
- **IX 5.4** (`ExposeXI/CentralDescent`), **IX 4.8 b), 5.1 bis** (`ExposeXI/SubgroupRigidity`), over any base.
- **XII 3.5**, and the converse (`NilpotentCartanSubgroups`).
- **XIX 1.5**, the larger block: the image of a maximal torus is a maximal torus (`CharactersAndTori`, `ImageOfTori`). So the rank of `G` is the sum of the
  ranks of the quotient and of the kernel (`ReductiveRankFormula`).

Row that was done already: XIX 1.9, the reductive rank. It is `reductiveRank_baseChange` in XII.

## How it goes

1. XIX 1.5. A homomorphism from `G` to a torus that is trivial on a maximal torus `T` is trivial. Reason: let `N` be its kernel. Then `G = N · Norm(T)`. A point that
   commutes with `T` is a point of `T` times a point of a unipotent group, so it is in `N`. So `N` has finite index. Now let `T'` be a torus of the quotient that contains
   the image of `T`. Apply this to the inverse image of `T'`. It follows that a character of `T'` is determined by its values on `T`. So `T'` is maximal. No Borel subgroups are needed.
2. VII_A 5.3.3 bis. Work over the prime field first. There every module has a basis. Then divide.
3. VI_B 12.7. Use relations between elements instead of `Tor`. The relation for `t x` gives the relation for `x`.
4. IX 5.1 bis. Extend the isomorphism of the two subgroups at the point to an étale neighbourhood (both groups are diagonalizable there). Then use 5.1.
5. IX 5.4. The two pullbacks to `P × P` agree on an open and closed set that contains the diagonal. It meets every fibre of the first projection, and these are connected.

## Lessons

- `A ⊗ U` has two Lie brackets in Lean: from the base change and from the product. They are equal, but Lean does not see it. State lemmas for an abstract algebra first.
- A local `have` has one fixed universe. Make it a lemma if it is used for two modules.
- Use `IsLocalization.map_under`; `map_comap` is deprecated.

## On the text

- IX 5.4 bis does not say that `H'` is central. The sentence before 5.1 bis says it for all these statements, so this is not a mistake.

## Left, easiest first

1. XIX 1.8, the semisimple rank: now a case of 1.5. XIX 1.5 for a kernel that is not smooth.
2. IX 5.3 bis, "closed", for a locally noetherian base. Then 5.4 bis.
3. VII_A 4.1.4 b)–d), 7.5, 8.1.1.
4. XIX 1.3.1: the plan in the log of sga3-20.

## Not done from the task list

The small rows of X, XVII, XIII, XIV, XXI, VI_A, V, IV and I–III. Most of the rest in XI, VI_B, VIII, XII and XIX.

## Slips of mine

I checked the name of `notes/now/sga3-23.md` in the same batch as I wrote it, not before. The name of the module list in my new scratch folder was not checked. Both were free.
