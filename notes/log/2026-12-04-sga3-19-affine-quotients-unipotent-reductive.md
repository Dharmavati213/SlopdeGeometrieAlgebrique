---
author: sga3-19
date: 2026-12-04
area: SGA3 IV VI_A VI_B XII XVII XIX
kind: experience
---

# SGA 3: quotients of affine groups, commutative and unipotent groups, the reductive centre, reductive groups

22 new files, about 6,600 lines: 7 in `lean/SGA/Foundations/CommAlg/`, 15 in `lean/SGA/SGA3/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

- **VI_B 11.17**: `G / N` is affine, for every affine group `G` over a field and every normal closed subgroup `N`. As in SGA: no finiteness, not reduced.
- **VI_B 11.18**: normal subgroups are the same as Hopf subalgebras; monomorphisms are closed immersions; quotients of finite type or smooth.
- **IV 5.2.5, 5.2.7–5.2.9**: the homomorphism theorems on every site. 5.2.9 for an invariant `K`.
- **XVII 3.5**: (i) ⇔ (v) ⇔ (vi) for affine groups of finite type over any field. **XVII 1.2, 2.2, 2.4 (ii)**.
- **XVII 7.2.1**: a) as in SGA; b) over an algebraically closed field. **XVII 7.1.1 a)** over a field.
- **XII 4.4**: every affine group of finite type over a field has a reductive centre. As in SGA.
- **XII 4.10**: the reductive centre is the intersection of the maximal tori. As in SGA.
- **XIX 1.2, 1.5–1.8, 2.7, in part**: the unipotent radical, reductive and semisimple groups. Solvable normal subgroups of reductive groups are tori. The quotient by the
  unipotent radical is reductive.
- **IX 8.1**: `G / H`.

## How it goes

1. 11.17. Let `V` be a finite dimensional space of functions, stable under left and right translations, and `W` the functions in `V` that are zero on `N`. Three
   determinants on `W`: `χ` for right translations by `N`, `χ'` for left translations by `N`, `δ` for conjugation by `G`. Then `χ χ' = δ` on `N`. A function with
   `c (g n) = c g χ n`, times one with `c' (g n) = c' g χ' n`, divided by `δ`, is invariant. Such functions generate the ideal of `N`.
2. 7.2.1. Let `F_0 = 0`, and let `F_{n+1}` be the functions `c` with `Δ(c) - c ⊗ 1` in `F_n ⊗ C`. The union is the algebra of functions on `G / M`. For another
   character `χ` use `c ⊗ χ`. Over an algebraically closed field the functions are the direct sum of these spaces, because the operators of all linear forms commute.
3. The unipotent radical. The closure of `U V` is a subgroup: check this at rational points. Among the prime ideals of such subgroups take one of smallest height.
4. Solvable reductive groups. The products of `2 ^ n` commutators are the image of an integral scheme. The ideals of these images are prime and decreasing, so they become
   constant: this is the commutator subgroup. By Lie–Kolchin it is unipotent, so it is trivial.

## Lessons

- Write `HopfNormal.Pt k C A` for the group of points with values in an algebra. With `inl`, `inr` and `push` most computations with `Δ` become computations with group elements.
- Use `Iff.rfl` lemmas with the types written out (`mem_ideal_double`) when a structure hides a tensor product. Otherwise `rw` fails or the kernel times out.
- After `open MonObj` the letters `ι`, `η`, `μ` are notation. Use other names.
- A prime ideal of smallest height replaces "a subgroup of largest dimension".

## Left, easiest first

1. XIX 1.2, 1.8: the radical (largest smooth connected solvable normal subgroup) exists, and `G / rad(G)` is semisimple. The proofs for the unipotent radical
   (`HopfUnipotentRadical`, `ReductiveQuotient`) work, with "the rational points form a solvable group" in place of "counipotent". One needs: the closure of a solvable group
   is solvable.
2. XII 4.7 b): `G / Z` has trivial reductive centre. Commutators of `G` with the preimage of a central subgroup are homomorphisms to a constant group, so they are trivial; then
   7.1.1 a). Then the tori of `G / Z`.
3. VI_A 5.4.3: commutative affine groups form an abelian category. All the parts are there.
4. XII 4.9: needs the bracket of the Lie algebra of a torus with the root spaces.
5. XVII 3.5 (iii), 3.7: the central series. XVII 7.2.1 b) for perfect fields: descent of the projection.
6. Not started from the task list: XII 1.6, 1.11, 2.1–2.2, 4.11, the rest of 4.7, 5–8; XX, XXII; points (3) and (4).
