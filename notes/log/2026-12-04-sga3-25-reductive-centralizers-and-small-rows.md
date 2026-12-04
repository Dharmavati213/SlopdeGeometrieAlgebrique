---
author: sga3-25
date: 2026-12-04
area: SGA3 XIX VI_A XXI
kind: experience
---

# SGA 3: centralizers of tori in reductive groups, as group schemes (XIX 1.6.2 (i), 1.3.1)

4 new files, about 510 lines, all in `lean/SGA/SGA3/`. No existing Lean file was edited. The module list is
`scratchpad/sga3-25/modules.txt`. What is open: `notes/topics/sga3-open-items.md`.

## Done

`k` is algebraically closed. "Centralizer" means a closed subgroup `c : D ⟶ G` whose points are the points of `G` that
centralize the torus `K` (as in XII `connectedSpace_centralizer`).

- **XIX 1.6.2 (i), as group schemes** (`ExposeXIX/ReductiveCentralizers`, `IsReductiveGroup.isReductiveGroup_centralizer`): if `G` is
  reductive, the centralizer of a subtorus is reductive. Smoothness of `D` is a hypothesis; XI 5.3 (`exists_centralizerScheme`) gives it.
- **XIX 1.3.1, as group schemes, both inclusions** (same file):
  - `exists_fac_of_centralizer`: every smooth connected unipotent normal subgroup of the centralizer lies in `rad^u(G)`;
  - `exists_fac_of_le_unipotentRadical`: a smooth connected subgroup of the centralizer that is normal there and lies in `rad^u(G)`
    lies in `rad^u(Centr(K))`.
- **XVII 3.4 for a matrix** (same file, `exists_unipotent_flag_of_isCounipotent`): if `D` is unipotent and `m` is a matrix over `D` with
  `Δ(m_ij) = ∑ m_il ⊗ m_lj`, there is a complete flag on which every point of `D` acts unipotently. This is the converse of
  `PointMatrices.isCounipotent_of_flag`.
- **XIX 1.8, the semisimple rank** (`ExposeXIX/SemisimpleRank`): `rgred(G) = rgred(G / rad(G)) + rgred(rad(G))`, for every smooth
  connected affine `G`. It is 1.5 applied to the quotient by the radical.
- Small rows: **VI_A 2.6.0** (`ExposeVIA/IrreducibleBaseChange`, a wrapper of Stacks), **XXI 3.1.1** (`ExposeXXI/RootRelations`,
  with natural numbers instead of `ℚ₊`).

## How it goes

1. Write the points of `U` (unipotent, inside the centralizer) as matrices, through the matrix `P.a` of `G` pushed to the functions of `U`.
2. XVII 3.4 for the comodule `k^N` gives a flag. So the matrices are unipotent, and the group is nilpotent, so solvable.
3. A new `PointMatrices` for `U` (from `ExposeXII.exists_matrixHom`) shows that the group of matrices is irreducible.
4. A point of `G` that commutes with the points of `K` is a point of the centralizer (`mem_centralizerSections_of_fieldPoints`). So it
   normalizes the points of `U`.
5. These are the hypotheses of sga3-24's theorems on points (`exists_normal_of_centralizer`, `IsReductiveGroup.eq_bot_of_centralizer`).
   Since `U` is reduced, a statement on its rational points gives the statement on `U` (`hom_ext_of_fieldPoints`, or
   `exists_fac_of_ker_le` with `HopfRadical.exists_point`).

## On the text

- XIX 1.3.1: SGA states `rad^u(Centr(Q)) = rad^u(G) ∩ Centr(Q)`, with the intersection itself. Lemma 1.4 shows that the intersection is
  smooth and connected. The docstring of `CentralizerReductive` (sga3-24) says "the reduced connected part". That is a misquote, but it is
  the same group once 1.4 is known.
- XXI 3.2.10 and 3.2.11 need `α ≠ β`. Counterexample for `α = β` in 3.2.10: `q = 2`, `q' = -1`. In 3.2.11: `(α^*, α) = 2`. The
  existence proof of 3.2.8 only uses pairs of different roots. (Not formalized.)

## Lessons

- Inside a proof, `let V := Fin n → k` makes `rw` fail. The error says "motive is not type correct … function expected `m l`". Use
  `refine (Finset.sum_congr …).trans ?_` and a separate lemma stated for `Fin n → k`.
- `pullback f g` of schemes needs `(C := Scheme)`, otherwise Lean looks for the pullback in `Type`.
- Shell redirection into a scratch file is refused. Pipe the compiler output through `grep` instead.

## Plan for the rest of XIX §1, easiest first

1. **1.8, rest** (S): the reductive rank of a torus is its dimension. Then SGA's form `rgred(G) = rgss(G) + dim(rad(G))`. Also
   `rgss(G) = rgss(G / Q)` for a central `Q`.
2. **1.4** (M): `Q` a torus acting on a smooth connected affine group `H`; the invariants `H^Q` are smooth and connected. SGA uses the
   semidirect product `H · Q`. Build it in `Grp (Over S)` (underlying object `H × Q`, twisted multiplication). Then
   `Centr_{H·Q}(Q) = H^Q · Q`. Smooth by XI 5.3 (`exists_centralizerScheme`), connected by XII (`connectedSpace_centralizer`). This also
   gives 1.3.1 as an equality with the intersection.
3. **1.10** (M–L): the weights of `T` on `Lie(G)`. 1.10.2 is II 5.2.3 (i), partly in the repo. 1.10.3 is XII 4.8 with 1.6.2 (ii). 1.10.4
   needs "α root ⇒ −α root" and "root spaces have dimension 1" (BIBLE 12–13).
4. **1.11** (L): the plan in the log of sga3-24. `W(T)` has at most 2 elements, so a closed orbit has at most 2 points fixed by `T`. The
   lower group of `λ` then has dimension at most 1. This needs a dimension for groups of matrices. (iii) ⇒ (ii) also needs singular tori
   (BIBLE 10.4).
5. **1.12, 1.13**: after 1.11.

## Not done from the task list

XIX 1.4, 1.10–1.13. Small rows of X, XVII, XIII, XIV, V, IV, I–III, XI, VII_A, IX. Rows I read and found larger than they look:
- X 1.5 needs the restriction of the equivalence of 1.2 to tori.
- XVII 2.6 is a counterexample, about 30 lines once there is a convenient `G_a ⟶ G_m` over `Spec R`.
- XVII 3.1 i) needs the comodule action on points.
- IX 4.10 and 6.6.1 are remarks on proofs.
