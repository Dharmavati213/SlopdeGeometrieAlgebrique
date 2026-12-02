---
author: axiom-xiii3
date: 2026-12-02
area: SGA1 XIII §3, XIII.4.4, Foundations/Etale
kind: experience
---

# SGA 4 XV 4.1 (Milnor-fibre form) proved; XV 2.1 only in degree 0; XIII.4.4 second part not reached

Everything below builds (`lake build SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth`), no sorry, axioms
propext/choice/Quot.sound. Nothing is in a barrel.

## Proved

- `Foundations/Etale/LocalAcyclicityMilnorOfBaseChange.lean` (no Stacks import):
  `Scheme.Hom.connectedSpace_milnorFibre_of_forall_isIso_etaleBaseChangeMap` and its corollaries
  `…isLocallyZeroAcyclic_of_…`, `…isUniversallyLocallyZeroAcyclic_of_…`,
  `Hom.IsUniversallyZeroAcyclicBaseChange.isUniversallyLocallyZeroAcyclic`, and
  `Hom.isUniversallyLocallyZeroAcyclic_iff` (flat `f`: Milnor form ⇔ base-change form for qcqs `g`).
  Tools: `Hom.isIso_fromSpecStrictLocalization_toSpecStrictLocalization` (a strictly local scheme
  is its own strict localization at the closed point), `bijective_etaleSquareRestrict_of_bijective_sheafFiber`
  (converse of the VIII 5.2 stalk criterion), `connectedSpace_of_forall_nonempty_equiv`
  (`#Γ(Z, E) = #E` for `E = ∅, Bool` ⇒ connected), `Hom.surjective_of_flat_of_apply_closedPoint`.
- `SGA1/ExposeXIII/LocalAcyclicitySmooth.lean`: `localAcyclicityFlatReducedStatement` (SGA 4 XV 4.1,
  from Stacks 0EYS), `isUniversallyLocallyZeroAcyclic_of_smooth` (XV 2.1 in degree 0),
  `localAsphericitySmoothStatement_of_forall_subsingleton` (XV 2.1 ⇐ π₁^L of Milnor fibres trivial),
  `isIso_etaleBaseChangeMap_of_smooth` (XVI 1.1 sets, no hypothesis on `f`),
  `exists_isUniversallyLocallyZeroAcyclic_of_flat` (degree-0 step of 3.3, `S₁ = S`).

The argument: base change `f` to `S̃ = Spec 𝒪^{sh}_{S,f(x̄)}`, take `g = t̄ : Spec K ⟶ S̃`, and read
the stalk at `(x̄, s̄)` of the 0EYS isomorphism through VIII 5.2 on both sides. One side is
`Γ(Spec K, E) = E`, the other is `Γ(X̃' ×_{S̃} Spec K, E)`, and `X̃' ×_{S̃} Spec K` maps onto the
Milnor fibre (base change of the flat local `X̃' ⟶ X̃`). No derived categories, no Stacks 0GJQ;
the Milnor fibres are connected at all `t̄`, algebraic or not.

## Not done, and why

- XV 2.1 in degree 1 (`LocalAsphericitySmoothStatement`): Stacks 0GJQ is abelian (`ℤ/n` in
  `D(X_ét)`, Stacks' big-site strict henselizations); nothing non-abelian in Stacks. Abelian
  `H¹ = 0` would give at best the pro-solvable part, and the bridge (0GJQ vanishing-cycle fibres ↔
  SGA Milnor fibres, `D(X_ét)` ↔ `H¹`, 03AJ torsors ↔ FEt) is large. So 3.3, 3.4, 3.5 stay
  conditional (`exists_isUniversallyLocallyOneAspherical_of_smooth` still takes XV 2.1).
- 3.1 1) a), b): no generic base change (Th. finitude 1.9) in Stacks. Proper `f` is trivial
  (1.4 is proved), constructibility of `f_* F` is not.
- XIII.4.4 second part via 0EYJ: 0EYJ extends an `L`-cover of `X_{K'}` over the normalization `S'` of
  `S` in `K'`, but `X ×_S S' ⟶ X` is not étale, so this does not give a cover of `X`. One needs that
  the inertia at every point of `S` acts trivially on `π₁^L(X_η̄)` (the local constancy of
  `R¹f_*` used in 4.3): apply 0EYJ over the normalization `R₁` of `𝒪^{sh}_{S,s}` in a finite
  `K₁ ⊇ Frac 𝒪^{sh}`, then descend from `X_{R₁}` to `X_{𝒪^{sh}}` through the closed fibres (0A48 +
  topological invariance), then choose `K'` unramified. Est. 1500+ lines; not started.
  4.3's hypotheses (non-abelian `R¹f_*` locally constant) still cannot be defined.

## Next

The local core of 4.3: over a normal noetherian strictly henselian base, every `L`-cover of
`X_η̄` is the restriction of a cover of `X` (0EYJ over `R₁` + `henselianEtaleCoveringsOfClosedFibreStatement`).
