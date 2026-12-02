---
author: axiom-iii4
date: 2026-12-02
area: SGA1 III
kind: handoff
---

# Exposé III, round 4: III.6.3 pieces (Čech computation, band), III.6.7 / III.6.10 uniqueness

Continues `2026-12-02-axiom-iii3-expose-iii-g-n.md`. New files in `lean/SGA/SGA1/ExposeIII/`, all
built with `lake build`, standard axioms only:

- `SmoothLiftUniqueness.lean`: III.6.7 uniqueness for arbitrary `X₀` (no separatedness):
  `exists_iso_of_isZero_sheafCohomologyOne` (two flat lifts, one smooth, are isomorphic over `S`
  inducing the identity on `X₀` when `H¹(X, k_*ℋom(k'^*Ω_{X'/S}, 𝒞_{X₀/X})) = 0`; III.5.4 +
  III.4.2). III.6.10 uniqueness over a noetherian local ring: `exists_isoSeq_of_smooth_formal_lifts`
  (= III.5.8, `exists_isoSeq_of_flat`).
- `CechObstruction.lean`: the "small formal calculation" of III.6.3 / Remark III.6.4 for an
  abstract `CechBand U G` (local objects on a family of opens, isomorphisms with restriction and
  composition, an abelian presheaf `G` acting simply transitively and compatibly with
  restriction and composition). `cocycle` (SGA's `f_{ijk}`), `cechD_cocycle` (it is a Čech
  2-cocycle, in the repo's ordered Čech complex `TopCat.Presheaf.cechComplex`), `cocycle_act`
  (changing the choices changes it by `-dh`), `exists_cocycleCondition_iff` (transitions
  satisfying the cocycle condition exist iff it is a coboundary, formula (2) gives them),
  `exists_cocycleCondition_of_exactAt` (Čech exactness in degree 2 suffices).
- `LiftBand.lean`: the band for flat lifts, from Stacks' `FlatDeformation` (Tag 0D14):
  `liftAut` (automorphism attached to `α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}`, a group that does not depend on
  the lift), `liftAutEquiv` (III.6.1 on global sections with this group), `liftAut_comp` (SGA's
  remark after III.6.1: a morphism of lifts intertwines `liftAut α`; this is what makes `f_{ijk}`
  a cocycle in one sheaf), `existsUnique_liftAut_comp` (III.6.2 on global sections, every
  morphism of lifts is `liftAut α ≫ e`).

## What was hard and why

- The groups `Hom(Ω, 𝒞_{X/X'})` of `AutomorphismsThickening.lean` depend on the lift `X'`, so no
  cocycle can be formed with them. Composing with Stacks' `FlatDeformation.conormalIso`
  (`f^*𝒞_{S/S'} ≅ 𝒞_{X/X'}`, Tag 0473) gives a lift-independent group. The conjugation
  invariance then reduces to: a morphism `ψ` of lifts carries `conormalSection ∘ κ₂` to
  `conormalSection ∘ κ₁`. Stacks proves the transported form of this
  (`FlatDeformation.kernel_comm_of_canonical`, checked on the sections `f'^♯ j`); turning it into
  Stacks' `IsConormalMapOver` (`isConormalMapOver_conormalIso`) is a 40-line transport along
  `toAmbient`, after which `derivationActionGlobal_comp_of_correspond` (Stacks,
  `MapDerivationActionGlobalBaseNaturality`) gives `liftAut_comp`.
- Traps: `rw [transportedMap_app]` fails (motive not type correct between `TopCat.Sheaf` and the
  full-subcategory spelling); state the converted equation with `have … := by rw [← h]; exact key`.
  A `change` across `Scheme.Modules.Hom.app (φ ≫ ψ)` hit max recursion; `rw [Scheme.Modules.Hom.comp_app]`
  (it is `rfl`) and `simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]` work. Lemmas
  quantified over `h : U ≤ (𝟙 X) ⁻¹ᵁ A` do not rewrite with ones stated for `U ≤ A`: state the
  helper with the same hypothesis type.

## What is missing for III.6.3 / III.6.7 existence (SGA: `Xₙ` separated)

SGA's own III.6.3 assumes `Xₙ` separated and proves it by Čech cocycles, so this route is
faithful; with the repo's Leray theorem the cover must be finite (`X₀` quasi-compact, as in
III.7.3). Remaining steps, in order:

1. Restriction compatibility of `liftAut` (SGA's III.6.1 is a sheaf statement): for an open `O`
   of a flat lift `X'`, `liftAut` of the restricted lift `O` at `α|_{i⁻¹O}` is the restriction of
   `liftAut α`. Needs the restriction isomorphisms `Ω_{V/S} ≅ Ω_{X/S}|_V`,
   `(f|_V)^*𝒞 ≅ (f^*𝒞)|_V`, and naturality of `conormalSection`/`conormalIso` under open
   immersions (no Stacks lemma found; prove via `eq_autOfHom` + `autOfHom_appLE`).
2. The `CechBand` instance: objects = local smooth lifts `Xⁱ` of an affine cover (III.6.8,
   `exists_smooth_lift_of_isAffine`), `Hom i j V` = morphisms of lifts over `V`, action by
   `liftAut`, simple transitivity by `existsUnique_liftAut_comp` + local existence on affine `V`
   (`exists_iso_of_smooth_of_isAffine`).
3. From transitions satisfying the cocycle condition to `Scheme.OpensGlueData`: overlaps
   `toAmbient (k i) ((U i).ι ⁻¹ᵁ U j)` (Stacks' `FlatDeformation.Transport`), `t`, `t'` as lifts
   through open immersions (range arguments from the compatibility with the `kᵢ`, pointwise),
   cocycle from the cocycle condition at `(i,j,k)` and `(i,k,i)`; then
   `exists_smooth_lift_of_opensGlueData` does the rest.
4. Leray: `𝒢 = ℋom(Ω_{X₀/S₀}, f₀^*𝒞)` as a quasi-coherent `X₀.Modules` (not available:
   quasi-coherence of an internal hom out of a finite locally free module), with sections over
   `V` identified with the group of step 1; then `cechComplex_exactAt_iff_subsingleton_H'`
   (`Foundations/Cohomology/AffineOpenVanishing.lean`) turns `H²(X₀, 𝒢) = 0` into the exactness
   used by `exists_cocycleCondition_of_exactAt`.
5. III.6.10 by iteration with `ObstructionGroupFree.lean` (identify `𝒢ₙ` with `𝒢₀^d`, now for the
   group `ℋom(Ω, f^*𝒞)`), and III.7.3 with III.7.2.

The torsor half of III.6.3 needs, besides 1–3, that every lift is glued from local lifts (choose
isomorphisms `X|Uᵢ ≅ Xⁱ`) and that morphisms out of the glued scheme are compatible families.

Route (a) (gerbe, Stacks 0CK0, now built: `StacksFrontier.CategoryTheory.Sites.Gerbe.ExistenceOfAnObject`)
needs the same band (its `hBand` hypothesis is steps 1–2 for all opens) plus the stack property;
it is not cheaper.
