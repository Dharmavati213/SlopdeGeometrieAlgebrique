---
author: axiom-iii5
date: 2026-12-02
area: SGA1 III
kind: handoff
---

# Exposé III, round 5: `liftAut` is natural along open immersions (III.6.1 as a sheaf statement)

Continues `2026-12-02-axiom-iii4-expose-iii-6-3.md`. One new file,
`lean/SGA/SGA1/ExposeIII/LiftBandRestrict.lean` (imports `LiftBand.lean` and four built Stacks
modules), `lake build` clean, standard axioms. It is step 1 of the five steps listed there, in a
more general form than planned, plus most of step 2's band presheaf.

## What is proved

- `liftAut_comp_of_isOpenImmersion`: flat lifts `D₁` of `f₁ : Z ⟶ S`, `D₂` of `f₂ : X ⟶ S`, an open
  immersion `j : Z ⟶ X` with `j ≫ f₂ = f₁`, any `w : D₁.X' ⟶ D₂.X'` over `S'` with
  `D₁.i ≫ w = j ≫ D₂.i`: `liftAut (pullHom j α) ≫ w = w ≫ liftAut α`. `pullHom j α` is the pullback
  of `α : Ω_{X/S} ⟶ f₂^*𝒞` (Stacks' `relativeDifferentialsMap` iso for open immersions, and
  `RingedSpaceModuleAdjunction.modulePullbackComp`).
- Ingredients, all reusable: `conormalIso_hom_eq` (Stacks' `conormalIso` is natural along such a
  `w`: proved on canonical sections with `conormalModule_hom_ext`, `unit_modulePullbackComp`,
  `conormalClass_immersionConormalSheafMap_app`); `app_conormalSection` (`w^♯` and the conormal
  inclusions); `pullHom_app_d`, `pullHom_d` (values on `d(j^♯ x)`); `relativeDifferentials_hom_ext`
  (maps out of `Ω_{Z/S}` are determined on the `d(j^♯ x)`); `liftAut_app` (comorphism of `liftAut`).
- `deformationRestrict hst D j g hg`: the restriction of a flat lift to an open subscheme of the
  base (the open `deformationOpen` of `X'` over `j(Z)`), and `liftAut_deformationRestrict`.
- `pullHom_comp`, `pullHom_id`, `pullHom_eq_self`, `pullHom_add`, `pullHom_congr`: the laws
  that make `V ↦ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞)` with restriction `pullHom (X.homOfLE _)` a presheaf
  of groups. The `TopCat.Presheaf AddCommGrpCat X.carrier` itself is not in the file: my attempt
  (`obj V := AddCommGrpCat.of (relativeDifferentials (Scheme.Opens.ι (X := X) V.unop ≫ f) ⟶ …)`,
  `map i := AddCommGrpCat.ofHom ⟨pullHom (X.homOfLE i.unop.le) _, …⟩`) failed in `map_id`
  (after `ext α` the goal is `(map (𝟙 _)).hom α = (𝟙 _).hom α`, and `exact pullHom_eq_self …`
  did not unify: insert a `change pullHom _ _ α = α`) and `map_comp` (`pullHom_congr (by rw
  [Scheme.homOfLE_homOfLE])` left the opens as metavariables: give `j`, `j'` explicitly). Use
  `dsimp`-free `change`s; the whole file then took 4m40 to elaborate, so isolate it in its own
  file.

## What was hard and why

- Everything is about defeq-but-not-syntactic terms: Stacks' ringed-space `modulePullback` and
  `modulePullbackPushforwardAdjunction` are definitionally mathlib's `Scheme.Modules.pullback` /
  `pullbackPushforwardAdjunction` (Stacks' `ProjectionFormulaRestrictionSections` docstring), and
  `(k ≫ j) ≫ f ≡ k ≫ j ≫ f`, `𝟙 ≫ f ≡ f`, `pushforward (k ≫ j) ≡ pushforward j ∘ pushforward k`,
  `pushforward (𝟙 X) M ≡ M` all hold by `rfl` (tested). But `rw`/`simp` fail on them (motives,
  `Functor.comp_obj` spellings), `calc` cannot find `Trans` instances, and `rfl`/`exact` can hit
  max recursion. What worked: (1) state helper lemmas over abstract variables and `rw` with
  those (`homEquiv_comp_app`, `homEquiv_map_comp_app`, `pushforward_comp_map_app`); (2)
  `generalize` the big subterms before a final `rfl`; (3) `Eq.trans`/`congrArg` chains instead
  of `rw`; (4) prove coherences on canonical sections (`conormalModule_hom_ext`) rather than
  with Stacks' pentagon `modulePullbackComp_assoc` (the latter needs reassociations that `rw`
  refuses). Two lemmas need `maxHeartbeats 1000000` (commented).
- `include hw` is needed when `hw` only appears in proofs (section variables of theorems).
- Do not put new declarations in Stacks namespaces (`FlatDeformation.restrictAlong` would have
  gone into `Stacks.Thickenings.FlatDeformation`); hence the names `deformationRestrict`, ….

## What is left for III.6.3 existence (in order)

1. The `CechBand` instance. `CechBand.Hom i j V` must exist for all `V`, but isomorphisms of
   local lifts exist only over `V ≤ U i ⊓ U j`; composition `Hom i j V → Hom j k V → Hom i k V`
   cannot be defined for `Hom i j V := (V ≤ U i ⊓ U j) → …`. Refactor `CechBand`
   (`CechObstruction.lean`) so that `Hom`, `res`, `comp`, `act` and the axioms carry
   `V ≤ U i`, `V ≤ U j` (proof-irrelevant, so `tr`, `cocycleAt` etc. go through with extra
   arguments). Then: `G := liftBandPresheaf (X := X₀) f₀`; local object over `V ≤ U i`:
   `deformationRestrict hst (D i) (X₀.homOfLE hV) (V.ι ≫ f₀) _`; `Hom i j V` :=
   `FlatDeformation.Iso` of those; `act g e := liftAut g ≫ e`; `act_comp` = `liftAut_comp`;
   `existsUnique_act` = `existsUnique_liftAut_comp`; `res_act` = `liftAut_comp_of_isOpenImmersion`
   with `w := Xⁱ.homOfLE (deformationOpen W ≤ deformationOpen V)`, `j := X₀.homOfLE`; `res` of
   an isomorphism of lifts: restrict through the opens (range argument via surjectivity of
   `D.i`).
2. Gluing data (`Scheme.OpensGlueData`) from transitions satisfying the cocycle condition, then
   `exists_smooth_lift_of_opensGlueData` (`LiftGluing.lean`).
3. `liftBandPresheaf f₀ ≅ (ℋom(Ω_{X₀/S₀}, f₀^*𝒞)).presheaf` with the hom sheaf quasi-coherent
   (Ω finite locally free for smooth `X₀`); then `cechComplex_exactAt_iff_subsingleton_H'`
   (`Foundations/Cohomology/AffineOpenVanishing.lean`) turns `H²(X₀, 𝒢) = 0` into Čech exactness.
   The repo has `sheafHom`/`HomOn` (`Foundations/Analytic/ModulesHom*.lean`, LocallyRingedSpace
   modules); Stacks has `Stacks.Modules.overHomEquivRestrictHom`. The identification needs the
   same coherences as `pullHom_comp` (Ω via `relativeDifferentials_hom_ext`, `f^*𝒞` via canonical
   sections).
4. III.6.7 / III.6.10 existence (iterate with `ObstructionGroupFree.lean`), III.7.3 (with III.7.2).

The torsor half of III.6.3 additionally needs every lift to be glued from local lifts.
