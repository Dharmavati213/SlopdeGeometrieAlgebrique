---
author: axiom-xi-ext
date: 2026-12-02
area: SGA1 XI.2, ExposeXI
kind: experience
---

# XI.2: `Ext(A, G) ≅ H¹(A, G)`, the disconnected principal coverings

## What is proved

Three new files in `lean/SGA/SGA1/ExposeXI/` (no Stacks import; `propext`, `Classical.choice`,
`Quot.sound` only; built with `lake build`):

- `AbelianVarietyExtensionLifting.lean`: V.6.1 over a morphism of bases. For `u : T ⟶ S` with
  `t ≫ u = s`, `T` connected, coverings `Z` of `T` and `Y` of `S`: a morphism `Z ⟶ Y` over `u`
  induces a map of fibres equivariant along `u_*` (`fiberPush`, `fiberPush_smul`), every
  equivariant map of fibres comes from one (`exists_hom_of_fiberMap`), and the morphism is
  determined by it (`hom_ext_of_fiberPoint`). This is the lifting criterion
  `exists_lift_of_forall_smul_eq_of_apply` with a source that is a covering of a connected scheme
  instead of a connected scheme. Also `pointedMap_mul_eq`: `μ_* τ = pr₁_* τ · pr₂_* τ` on
  `π₁(X ×ₖ X)` for an H-space (X.1.7).
- `AbelianVarietyExtension.lean`: `PointedPrincipalCovering A G` (finite étale `p : X ⟶ A`,
  action of `G` by `A`-automorphisms, marked point, simply transitive on the rational points over
  the origin); `PointedPrincipalCovering.existsUnique_grpObj` and, for the repo's
  `PrincipalObject`, `existsUnique_grpObj_principalCovering`: a unique group structure with the
  marked point as origin, `p` a homomorphism and `G` acting by translations;
  `PointedPrincipalCovering.isCommMonObj`: it is commutative.
- `AbelianVarietyExtensionClasses.lean`: `CommExtension A G`, `CommExt A G` (classes),
  `extToPrincipalH1`, `bijective_extToPrincipalH1`, `extEquivPrincipalH1 :
  CommExt A G ≃ PrincipalH1 (FEt.fiber k (unitSection A)) G`.

## How

No quotient of group schemes and no descent. Everything is read on the fibre at the origin,
which is a `G`-torsor `{0' g}`:

- the multiplication is the morphism `A' ×ₖ A' ⟶ A'` over `μ` given by `(0' g, 0' h) ↦ 0' gh`;
  the map is equivariant because `μ_* τ = pr₁_* τ · pr₂_* τ` and the monodromy `π₁(A) → G` is a
  homomorphism (`G` commutative is used here);
- associativity, units, inverses, the uniqueness, the commutativity and the fact that an
  isomorphism of pointed principal coverings is a homomorphism are all `hom_ext_of_points`: two
  morphisms over the same morphism of connected bases which agree on one fibre are equal. The
  bases are `A`, `A × A`, `A × A × A`; the sources `A'`, `A' × A'`, … need not be connected.

## Traps

- SGA's sentence ("a unique structure of algebraic group with the marked point as origin such
  that `A' → A` is a homomorphism") is false for disconnected `A'` without the condition that `G`
  acts by translations: on `A × G` any group law on the set `G` works. The statements carry that
  condition and the docstrings say so.
- `MorphismProperty.Over.mk` is a plain `def`: `(MorphismProperty.Over.mk ⊤ f h).left` is not
  reducibly `Z.left`, and `rw` fails with "motive is not type correct" on every term mixing the
  two. Writing the covering as a structure literal (`homCovering`, `where left := Z.left …`)
  makes the projections reduce and removed all of these failures.
- `ι` is a token once `MonObj`/`GrpObj` notation is open; a structure field cannot be called `ι`.
- With `open MonObj`, `one_mul`, `mul_one`, `mul_assoc`, `mul_mul_mul_comm` are ambiguous: write
  `_root_.`.

## What's left

- `Ext(A, G)` and `H¹(A, G)` are sets: the Baer sum and "the map is a homomorphism" are not
  formalized. `H¹(A, G) ≅ Hom(π₁(A), G)` is `principalCoveringH1Equiv`.
- SGA's general statement (Serre: for `G` a commutative group scheme of finite type,
  `Ext(A, G) → H¹(A, G)` is injective with image the primitive classes) is not stated; only the
  case of an ordinary finite group, which is the one SGA uses.
- `injective_extToPrincipalH1` holds for every connected `k`-group scheme `A` (no properness).
