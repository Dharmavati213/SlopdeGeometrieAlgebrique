---
author: sga3-2
date: 2026-12-03
area: SGA3 II, Foundations/GroupScheme
kind: experience
---

# SGA 3 phase 2 (d): tangent functors and Lie algebras (Exposé II)

20 new files. No existing file was edited.

## Done

- **Setting.** `SquareZero O`: a category with a ring functor `O` and, for every `O(T)`-module `M`, an
  object `I(T, M)` described by its points. All of §§3–4 is proved there, for any group functor.
  Schemes over `S` are an instance (`SquareZeroScheme`), for every `M`.
- **§§2–3.** Schemes satisfy (E) (2.2, 3.5.1). Tangent vectors, their module structure, base change
  and functoriality (3.4–3.7 bis). `Lie(G/S, M)`, and 3.9, 3.9.1–3.9.4.
- **4.1.** Semidirect product, `Ad`, derived morphism, 4.1.1, 4.1.1.1, 4.1.2 (for `M = O`).
- **4.4–4.10.** Good modules and groups, all of 4.6.2, the derivative of a representation, the bracket,
  the commutator formula 4.7.3, antisymmetry, Jacobi, 4.8.2, very good groups, mathlib's
  `LieAlgebra`.
- **4.6.1, 4.11.2.** Every group functor represented by a scheme is good and very good.
- **4.11 for `G = Spec A` over `Spec R`.** `Lie(G)(T)` is the derivations at the unit. The bracket is
  the commutator of the convolution product. `x ↦ -d_x` is an isomorphism to the right invariant
  derivations. `Lie(G)(T) = Hom_R(I/I², Γ(T, 𝒪))`.
- **Over a field**, `Lie(G)(k)` is `TangentAt G k` of `MulNCotangent`, as a group.
- **Examples.** `GL_n` (matrices, `XY - YX`), `D_S(M)` (5.1), units of a good algebra (4.5, 4.7, 4.8),
  kernels, products, base change of `Lie(G)` with its bracket. Parts of 5.2.3 and 5.3.1.

## How it goes

- The bracket needs no `Aut(F)`. For a linear action on a good module, `x f = f + t x(f)` defines the
  derivative on sections, and `[x, y]` is the derivative of `Ad`. Everything follows from
  `p^*x q^*y (p^*x)⁻¹ = τ^*[x, y] q^*y` in `G(I(I(T)))`, with `τ` given by `t t'`.
- No differentials are needed for schemes. (E), 4.6.1 and `[x, x] = 0` all say that a square of
  thickenings is a pushout of schemes. Over affine opens this is Stacks 0ET0.
  `AffineLocal.exists_desc` glues it, with mathlib's directed affine cover, so there are no overlaps
  to check. For `[x, x] = 0` the pushout is the quotient of `I(I(T))` by `t ↔ t'`.

## Two remarks on the text

- **4.3.3 and 6.3 a), note 65.** The editors say that `z ↦ t z` need not respect the multiplication by
  functions, and that it is the identity in their example. By the formula of 4.3.4 it is zero there
  (`t` acts as `t^p = 0`). In general it always respects it (`IsDualSplit.mres_scale_smul`), as the
  original text said.
- **5.2.3 (ii)** holds without the assumption that `Lie(G)` is commutative.

## Lessons

- `(structureRing S).obj (op T)` and `Γ(T.left, ⊤)` are equal, but `rw` and `map_mul` do not see it. Put
  values in a named map with the first type, or use `exact (…).trans …`.
- Prove things for ring maps `A →ₐ O(T)` first (`affinePoints`), and pass to `yonedaGrpObj` at the end.
- A notation `𝒪` for `structureRing S` must be `structureRing _`, and needs brackets: `(𝒪).obj`.
- `open MonObj` makes `one_mul`, `mul_one` ambiguous. Use `_root_.`.

## Left

- `T_{X/S} = V(Ω)` (2.2.2, 3.3), 4.11.3–4.11.8 in general, 4.11 for group schemes that are not affine.
- 3.11–3.14, 4.1.3–4.1.4, 4.2, 4.3. 4.5 and 4.8 for `Aut(F)`: needs the algebra functor `End(F)` and
  that it is good; then `LieUnits` applies.
- 5.2.1 except the kernel, 5.2.2, 5.2.3 (iii)–(v), 5.3.1 for normalizers, §6.
- Infinitesimal extensions (III §§0–1): not started.
