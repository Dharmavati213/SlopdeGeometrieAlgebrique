/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.RestrictionFullyFaithful
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.RestrictionSectionwiseCriteria
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Chain
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.RestrictionToClosedSubscheme
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.RestrictionColimitEquivalenceOfCompletion
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.RestrictionColimitEquivalence
import StacksFrontier.AlgebraicGeometry.FormalGeometry.InfinitesimalSectionsCompleteOpenRestriction
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerRestriction
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsAtFactor
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback

/-!
# SGA 2, Exposé X, §2: the Lefschetz conditions `Lef(X, Y)` and `Leff(X, Y)`

Let `X` be a locally noetherian scheme, `Y ⊆ X` a closed subset and `X̂` the formal completion of
`X` along `Y`. SGA 2 X.2 says that `(X, Y)` satisfies the *Lefschetz condition* `Lef(X, Y)` if
for every open `U ⊇ Y` and every locally free coherent `𝒪_U`-module `E`, the map
`Γ(U, E) → Γ(X̂, Ê)` is bijective, and the *effective Lefschetz condition* `Leff(X, Y)` if
moreover every locally free coherent `𝒪_X̂`-module is isomorphic to `Ê` for some open `U ⊇ Y` and
some locally free coherent `E` on `U`. This file defines both conditions (`Lef`, `Leff`) and
proves the formal consequences X.2.3–X.2.6 that SGA draws from them, except the statements on
finite flat coverings and the surjectivity in the pro-finite limit of X.2.6
(`ProfiniteLimitStatement`, proved in `SGA.SGA2.ExposeX.ProfiniteLimit`).

## Vocabulary

The closed subset `Y` is given with a closed subscheme structure (`Y : X.IdealSheafData`); `X̂`
depends only on the subset. Following the Stacks Project in Lean, the formal completion is
represented by the tower `Y_n` of infinitesimal neighbourhoods of `Y`
(`Stacks.Algebraization.nthInfinitesimalNeighbourhood`): `Γ(X̂, Ê) = lim Γ(Y_n, E|_{Y_n})`, a
coherent `𝒪_X̂`-module is a coherent adic system (`Stacks.Coherent.CoherentAdicSystems`), and it is
locally free exactly when its terms are finite locally free over the `Y_n`
(`Stacks.Algebraization.IsFiniteLocallyFreeAdic`). An étale covering of `X̂` is the same as one of
`Y` (X.1.1), so the functor `E_U` of X.2.3 is stated with target the étale coverings of `Y`. The
opens `U ⊇ Y` are `Stacks.FundamentalGroup.Neighborhood X Y`, with the closed immersion
`Y ⟶ U` given by `Neighborhood.toSchemeHom`.

## Main results

* `Lef.fullyFaithful_completion` and `Lef.fullyFaithful_pullback`: X.2.3 (i) for `L_U` and
  `E_U` (also the first assertion of X.2.5), by [Stacks, Tag 0EKP] and [Stacks, Tag 0EL8];
  `Lef.fullyFaithful_pullback_subschemeι` is the case `U = X`;
* `connectedSpace_of_full_of_connectedSpace_pullback`: if base change of étale coverings along
  `i : T ⟶ S` is full, an étale covering of `S` whose inverse image over `T` is connected is
  connected (the converse of SGA 1 V.6.9 used for X.2.4);
* `Lef.connectedSpace_iff`, `Lef.connectedSpace_iff_of_top`, `Lef.connectedSpace_of_pullback`:
  X.2.4 (connectedness of `Y`, `U`, `X`, and of étale coverings);
* `Lef.surjective_map`, `Lef.surjective_map_subschemeι`: X.2.6, first assertion
  (`π₁(Y) → π₁(U)` surjective); `ProfiniteLimitStatement` is the second assertion
  (`π₁(Y) ≅ lim_U π₁(U)` under `Leff`), of which the injectivity is proved here
  (`Leff.eq_one_of_forall_map_eq_one`) and the whole in `SGA.SGA2.ExposeX.ProfiniteLimit`
  (`profiniteLimitStatement`);
* `Lef.finiteLocallyFreeComplete`: `Lef` gives condition (3) of [Stacks, Tag 0EK2] (the
  colimit form over all `U`), hence `Lef.completionFullyFaithfulComplete`,
  `Lef.finiteEtaleColimitFullyFaithful` (X.2.5 in colimit form, [Stacks, Tag 0ELA]) and
  `Leff.completionEquivalenceFiniteLocallyFree`: `Leff` is the hypothesis of
  [Stacks, Tag 0EK1];
* `Leff.exists_pullback_iso`: X.2.3 (ii) for `E_U` and the second assertion of X.2.5.

Not formalized: the statements of X.2.3 and X.2.4 on finite flat coverings (`P_U`), and X.2.3 (ii)
for `L_U` beyond the definition of `Leff`.

SGA's `X` is locally noetherian; every result here assumes `X` noetherian, as the Stacks results
they rest on do.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV SGA.SGA1.ExposeX
open Stacks.FundamentalGroup (Neighborhood SectionsCompleteFiniteLocallyFree)
open Stacks.Algebraization (nbhdTower nbhdOver infTower pullbackObjFactorIso)
open Stacks.FundamentalGroup
  (fullyFaithful_finiteEtaleBaseChange_of_completionFullyFaithfulOnFiniteLocallyFree)
open Stacks.Algebraization.InfinitesimalTower (pullbackSectionsMap_pullbackGlobalSections)
open Stacks.Algebraization.NeighbourhoodCompletion
  (completionFullyFaithfulComplete_of_finiteLocallyFreeComplete)

/-! ### The definitions -/

/-- SGA 2 X.2, the Lefschetz condition `Lef(X, Y)`: for every open `U ⊇ Y` of `X` and every
locally free coherent `𝒪_U`-module `E`, the map `Γ(U, E) → Γ(X̂, Ê) = lim Γ(Y_n, E|_{Y_n})` is
bijective, `Y_n` the infinitesimal neighbourhoods of `Y` in `U` (which are those of `Y` in `X`).

Compared with SGA: the closed subset `Y` carries a closed subscheme structure (the condition does
not depend on it, as `X̂` does not), and "locally free coherent" is "finite locally free". -/
def Lef (X : Scheme.{u}) (Y : X.IdealSheafData) : Prop :=
  ∀ U : Neighborhood X Y, SectionsCompleteFiniteLocallyFree (Neighborhood.toSchemeHom X Y U)

/-- SGA 2 X.2, the effective Lefschetz condition `Leff(X, Y)`: `Lef(X, Y)` holds, and every
locally free coherent module `ℰ` on the formal completion `X̂` is isomorphic to `Ê` for some open
`U ⊇ Y` and some locally free coherent `𝒪_U`-module `E`.

Compared with SGA: a coherent `𝒪_X̂`-module is a coherent adic system on the tower of
infinitesimal neighbourhoods of `Y` (`Stacks.Coherent.CoherentAdicSystems`), and it is locally
free when its terms are finite locally free (`Stacks.Algebraization.IsFiniteLocallyFreeAdic`);
the second condition is `Stacks.Algebraization.IsNeighbourhoodCompletionFiniteLocallyFree`. -/
def Leff (X : Scheme.{u}) [IsLocallyNoetherian X] (Y : X.IdealSheafData) : Prop :=
  Lef X Y ∧ ∀ F : Stacks.Coherent.CoherentAdicSystems Y,
    Stacks.Algebraization.IsFiniteLocallyFreeAdic Y F →
      Stacks.Algebraization.IsNeighbourhoodCompletionFiniteLocallyFree Y F

variable {X : Scheme.{u}} {Y : X.IdealSheafData}

theorem Leff.lef [IsLocallyNoetherian X] (h : Leff X Y) : Lef X Y := h.1

/-! ### X.2.3 (i): full faithfulness on each neighbourhood -/

section FullyFaithful

variable [IsNoetherian X]

/-- X.2.3 (i) for `L_U`: if `Lef(X, Y)`, then for every open `U ⊇ Y` the completion functor
`E ↦ Ê` is fully faithful on locally free coherent `𝒪_U`-modules ([Stacks, Tag 0EKP]). -/
theorem Lef.fullyFaithful_completion (h : Lef X Y) (U : Neighborhood X Y) :
    Stacks.Algebraization.CompletionFullyFaithfulOnFiniteLocallyFree
      (Neighborhood.open X Y U).toScheme (Neighborhood.toSchemeHom X Y U).ker :=
  (Stacks.Algebraization.sectionsComplete_chain _).2.2.1 (h U)

/-- X.2.3 (i) for `E_U`, and the first assertion of X.2.5: if `Lef(X, Y)`, then for every open
`U ⊇ Y` the inverse image functor `U' ↦ U' ×_U Y` from the étale coverings of `U` to those of
`Y` is fully faithful ([Stacks, Tag 0EL8]).

Compared with SGA: X.2.3 has the étale coverings of `X̂` as target; they are those of `Y` by
X.1.1, and X.2.5 is stated with target `Y`. -/
theorem Lef.fullyFaithful_pullback (h : Lef X Y) (U : Neighborhood X Y) :
    Nonempty (FEt.pullback (Neighborhood.toSchemeHom X Y U)).FullyFaithful :=
  fullyFaithful_finiteEtaleBaseChange_of_completionFullyFaithfulOnFiniteLocallyFree _
    (h.fullyFaithful_completion U)

theorem Lef.full_pullback (h : Lef X Y) (U : Neighborhood X Y) :
    (FEt.pullback (Neighborhood.toSchemeHom X Y U)).Full :=
  (h.fullyFaithful_pullback U).some.full

theorem Lef.faithful_pullback (h : Lef X Y) (U : Neighborhood X Y) :
    (FEt.pullback (Neighborhood.toSchemeHom X Y U)).Faithful :=
  (h.fullyFaithful_pullback U).some.faithful

end FullyFaithful

/-! ### The case `U = X` -/

section Top

/-- `X` itself, as an open neighbourhood of `Y`. -/
noncomputable def topNeighborhood (X : Scheme.{u}) (Y : X.IdealSheafData) : Neighborhood X Y :=
  OrderDual.toDual ⟨⊤, ⟨Stacks.Algebraization.liftToOpen _ ⊤ fun _ _ => trivial,
    Stacks.Algebraization.liftToOpen_ι _ _ _⟩⟩

variable [IsNoetherian X]

/-- X.2.3 (i) and X.2.5 for `U = X`: if `Lef(X, Y)`, the inverse image functor
`X' ↦ X' ×_X Y` from the étale coverings of `X` to those of `Y` is fully faithful. -/
theorem Lef.fullyFaithful_pullback_subschemeι (h : Lef X Y) :
    Nonempty (FEt.pullback Y.subschemeι).FullyFaithful := by
  obtain ⟨F⟩ := h.fullyFaithful_pullback (topNeighborhood X Y)
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso X.topIso.hom)
  let e : FEt.pullback Y.subschemeι ≅ FEt.pullback (⊤ : X.Opens).ι ⋙
      FEt.pullback (Neighborhood.toSchemeHom X Y (topNeighborhood X Y)) :=
    MorphismProperty.Over.pullbackCongr (Neighborhood.toSchemeHom_fac X Y _).symm ≪≫
      MorphismProperty.Over.pullbackComp _ _
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful (FEt.pullback (⊤ : X.Opens).ι)).comp F).ofIso
    e.symm⟩

theorem Lef.full_pullback_subschemeι (h : Lef X Y) : (FEt.pullback Y.subschemeι).Full :=
  h.fullyFaithful_pullback_subschemeι.some.full

theorem Lef.faithful_pullback_subschemeι (h : Lef X Y) : (FEt.pullback Y.subschemeι).Faithful :=
  h.fullyFaithful_pullback_subschemeι.some.faithful

end Top

/-! ### X.2.4: connectedness -/

section Connected

variable {S T : Scheme.{u}} (i : T ⟶ S)

/-- The trivial étale covering `S ⟶ S`. -/
private noncomputable def trivialCovering (S : Scheme.{u}) : FEt S :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) ⟨inferInstance, inferInstance⟩

/-- An open and closed subset `s` of an étale covering `A` of `S` whose inverse image in
`A ×_S T` is empty is itself empty, if base change along `i : T ⟶ S` is full: the open and closed
subscheme `s` of `A` is an étale covering whose inverse image is the empty covering, so it maps
to the empty covering. -/
private lemma eq_empty_of_preimage_eq_empty [(FEt.pullback i).Full] (A : FEt S)
    {s : Set A.left} (hs : IsClopen s) (h : (pullback.fst A.hom i).base ⁻¹' s = ∅) : s = ∅ := by
  let U : A.left.Opens := ⟨s, hs.isOpen⟩
  let B : FEt S := FEt.restrict A U hs.isClosed
  let E : FEt S := FEt.restrict A ⊥ (by simp)
  have hB : IsEmpty ((FEt.pullback i).obj B).left := by
    refine ⟨fun p ↦ ?_⟩
    have hfst : ((FEt.pullback i).map (FEt.restrictι A U hs.isClosed)).left ≫
        pullback.fst A.hom i = pullback.fst B.hom i ≫ U.ι := pullback.lift_fst _ _ _
    have hmem : ((((FEt.pullback i).map (FEt.restrictι A U hs.isClosed)).left ≫
        pullback.fst A.hom i).base p) ∈ s := by
      rw [hfst]
      exact ((pullback.fst B.hom i).base p).2
    have : (((FEt.pullback i).map (FEt.restrictι A U hs.isClosed)).left.base p) ∈
        (pullback.fst A.hom i).base ⁻¹' s := by
      exact hmem
    rw [h] at this
    exact this
  obtain ⟨φ, -⟩ := (FEt.pullback i).map_surjective
    ((FEt.isInitialOfIsEmpty ((FEt.pullback i).obj B)).to ((FEt.pullback i).obj E))
  have hE : IsEmpty E.left := ⟨fun x ↦ x.2⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hE.false (φ.left.base ⟨x, hx⟩)

/-- If base change along `i : T ⟶ S` is full on étale coverings, an étale covering of `S` whose
inverse image over `T` is connected is connected. -/
theorem connectedSpace_of_full_of_connectedSpace_pullback [(FEt.pullback i).Full] (A : FEt S)
    [ConnectedSpace ((FEt.pullback i).obj A).left] : ConnectedSpace A.left := by
  have hP : ConnectedSpace ↥(pullback A.hom i) := ‹_›
  refine connectedSpace_iff_clopen.mpr ⟨?_, fun s hs ↦ ?_⟩
  · obtain ⟨p⟩ := hP.toNonempty
    exact ⟨(pullback.fst A.hom i).base p⟩
  · have hs' : IsClopen ((pullback.fst A.hom i).base ⁻¹' s) :=
      hs.preimage (pullback.fst A.hom i).base.hom.continuous
    rcases isClopen_iff.mp hs' with h | h
    · exact Or.inl (eq_empty_of_preimage_eq_empty i A hs h)
    · right
      have hc : (pullback.fst A.hom i).base ⁻¹' sᶜ = ∅ := by
        rw [Set.preimage_compl, h, Set.compl_univ]
      exact compl_eq_bot.mp (eq_empty_of_preimage_eq_empty i A hs.compl hc)

/-- The inverse image `S ×_S T` of the trivial covering is `T`. -/
private lemma connectedSpace_pullback_trivialCovering [ConnectedSpace T] :
    ConnectedSpace ((FEt.pullback i).obj (trivialCovering S)).left := by
  have : IsIso (trivialCovering S).hom := inferInstanceAs (IsIso (𝟙 S))
  have : ConnectedSpace T := ‹_›
  exact (pullback.snd (trivialCovering S).hom i).homeomorph.symm.surjective.connectedSpace
    (pullback.snd (trivialCovering S).hom i).homeomorph.symm.continuous

/-- If base change along `i : T ⟶ S` is full on étale coverings and `T` is connected, so is
`S`. -/
theorem connectedSpace_of_full_pullback [(FEt.pullback i).Full] [ConnectedSpace T] :
    ConnectedSpace S := by
  have := connectedSpace_pullback_trivialCovering i
  exact connectedSpace_of_full_of_connectedSpace_pullback i (trivialCovering S)

variable [IsNoetherian X]

/-- X.2.4, "in particular", for an open neighbourhood: if `Lef(X, Y)`, then `Y` is connected if
and only if the open neighbourhood `U` of `Y` is. -/
theorem Lef.connectedSpace_iff (h : Lef X Y) (U : Neighborhood X Y) :
    ConnectedSpace Y.subscheme ↔ ConnectedSpace (Neighborhood.open X Y U).toScheme := by
  have := h.full_pullback U
  have := h.faithful_pullback U
  exact ⟨fun _ ↦ connectedSpace_of_full_pullback (Neighborhood.toSchemeHom X Y U),
    fun _ ↦ connectedSpace_of_full_of_faithful_pullback (Neighborhood.toSchemeHom X Y U)⟩

/-- X.2.4 for étale coverings: if `Lef(X, Y)`, an étale covering `R` of an open neighbourhood `U`
of `Y` is connected if `R ×_U Y` is.

Compared with SGA: SGA states the equivalence for finite flat coverings `R` and the formal
completion `R ×_U X̂`, whose underlying space is that of `R ×_U Y`; here `R` is étale. The
converse is `connectedSpace_pullback_of_full` of SGA 1 X (for `U` and `Y` connected). -/
theorem Lef.connectedSpace_of_pullback (h : Lef X Y) (U : Neighborhood X Y)
    (R : FEt (Neighborhood.open X Y U).toScheme)
    [ConnectedSpace ((FEt.pullback (Neighborhood.toSchemeHom X Y U)).obj R).left] :
    ConnectedSpace R.left :=
  have := h.full_pullback U
  connectedSpace_of_full_of_connectedSpace_pullback (Neighborhood.toSchemeHom X Y U) R

/-- X.2.6, first assertion: if `Lef(X, Y)` and `Y` is connected, every open neighbourhood `U` of
`Y` is connected and, for every geometric point `y` of `Y`, `π₁(Y, y) → π₁(U, y)` is
surjective. -/
theorem Lef.surjective_map (h : Lef X Y) [ConnectedSpace Y.subscheme] (U : Neighborhood X Y)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y.subscheme) :
    ConnectedSpace (Neighborhood.open X Y U).toScheme ∧
      Function.Surjective
        (etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U) y) := by
  have hU := (h.connectedSpace_iff U).1 ‹_›
  have := h.full_pullback U
  exact ⟨hU, surjective_map_of_full _ Ω y⟩


/-- X.2.4, "in particular": if `Lef(X, Y)`, then `Y` is connected if and only if `X` is. -/
theorem Lef.connectedSpace_iff_of_top (h : Lef X Y) :
    ConnectedSpace Y.subscheme ↔ ConnectedSpace X := by
  have := h.full_pullback_subschemeι
  have := h.faithful_pullback_subschemeι
  exact ⟨fun _ ↦ connectedSpace_of_full_pullback Y.subschemeι,
    fun _ ↦ connectedSpace_of_full_of_faithful_pullback Y.subschemeι⟩

/-- X.2.6, first assertion, for `U = X`: if `Lef(X, Y)` and `Y` is connected, `X` is connected
and `π₁(Y, y) → π₁(X, y)` is surjective for every geometric point `y` of `Y`. -/
theorem Lef.surjective_map_subschemeι (h : Lef X Y) [ConnectedSpace Y.subscheme]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y.subscheme) :
    ConnectedSpace X ∧ Function.Surjective (etaleFundamentalGroup.map Ω Y.subschemeι y) := by
  have hX := h.connectedSpace_iff_of_top.1 ‹_›
  have := h.full_pullback_subschemeι
  exact ⟨hX, surjective_map_of_full _ Ω y⟩

/-- X.2.6, second assertion (proved as `SGA.SGA2.ExposeX.profiniteLimitStatement`): if
`Leff(X, Y)` and `Y` is connected, then for every geometric point `y` of `Y` the homomorphism
`π₁(Y, y) → lim_U π₁(U, y)`, `U` running over the open neighbourhoods of `Y`, is an
isomorphism. The limit is spelled out: the map is
injective (an element of `π₁(Y, y)` with trivial image in every `π₁(U, y)` is trivial), and
every family `(σ_U)` compatible with the maps `π₁(U', y) → π₁(U, y)` for `U' ⊆ U` comes from
`π₁(Y, y)`. The compatibility is a heterogeneous equality because the two base points
`(y ≫ (Y → U')) ≫ (U' → U)` and `y ≫ (Y → U)` agree only propositionally. The first conjunct is
`Leff.eq_one_of_forall_map_eq_one`.

Compared with SGA: `X` is noetherian, and `y` is a geometric point with values in a separably
closed field `Ω` (V.7). -/
def ProfiniteLimitStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (Y : X.IdealSheafData), Leff X Y →
    ConnectedSpace Y.subscheme →
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y.subscheme),
      (∀ σ : etaleFundamentalGroup Ω y,
        (∀ U : Neighborhood X Y,
          etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U) y σ = 1) → σ = 1) ∧
      ∀ σ : ∀ U : Neighborhood X Y,
          etaleFundamentalGroup Ω (y ≫ Neighborhood.toSchemeHom X Y U),
        (∀ (U U' : Neighborhood X Y) (i : U ⟶ U'),
          HEq (etaleFundamentalGroup.map Ω (X.homOfLE i.le)
            (y ≫ Neighborhood.toSchemeHom X Y U') (σ U')) (σ U)) →
        ∃ τ : etaleFundamentalGroup Ω y, ∀ U : Neighborhood X Y,
          etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U) y τ = σ U

end Connected

/-! ### From `Lef` to the colimit over all neighbourhoods -/

section Colimit

/-- Over an open contained in the image of an open immersion `f : A ⟶ B`, pulling sections of a
module back along `f` is bijective. -/
private lemma bijective_pullbackSectionsAt_of_isOpenImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (M : B.Modules) {U : B.Opens} (hU : f ⁻¹ᵁ U = ⊤)
    (himg : f ''ᵁ (f ⁻¹ᵁ U) = U) :
    Function.Bijective (pullbackSectionsAt f M hU) := by
  have h1 : IsIso (((Scheme.Modules.restrictAdjunction f).unit.app M).app U) := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    have he : (homOfLE (f.image_preimage_le U) : (f ''ᵁ (f ⁻¹ᵁ U)) ⟶ U) = eqToHom himg :=
      Subsingleton.elim _ _
    rw [he]
    exact Stacks.Algebraization.isIso_presheaf_map_eqToHom M himg
  have h2 : IsIso (((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M)).app U) := by
    change IsIso (((Scheme.Modules.toPresheaf B).map
      ((Scheme.Modules.pushforward f).map
        ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M))).app (.op U))
    infer_instance
  have hunit := congrArg (fun χ => Scheme.Modules.Hom.app χ U)
    ((Scheme.Modules.restrictAdjunction f).unit_leftAdjointUniq_hom_app
      (Scheme.Modules.pullbackPushforwardAdjunction f) M)
  have h3 : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U) := by
    rw [← hunit, Scheme.Modules.Hom.comp_app]
    exact IsIso.comp_isIso
  have h4 : IsIso (((Scheme.Modules.pullback f).obj M).presheaf.map (eqToHom hU.symm).op) :=
    Stacks.Algebraization.isIso_presheaf_map_eqToHom _ hU.symm
  have h5 : IsIso (pullbackSectionsAt f M hU) := IsIso.comp_isIso' h3 h4
  exact (ConcreteCategory.isIso_iff_bijective _).1 h5

/-- The open `V ⊇ Y` as a neighbourhood of `Y`. -/
private noncomputable def neighborhoodOfRange (V : X.Opens)
    (hV : Set.range Y.subschemeι.base ⊆ V) : Neighborhood X Y :=
  OrderDual.toDual ⟨V, ⟨Stacks.Algebraization.liftToOpen _ V hV,
    Stacks.Algebraization.liftToOpen_ι _ V hV⟩⟩

/-- `Lef(X, Y)` on an open `V ⊇ Y`, read on the infinitesimal neighbourhoods of `Y` in `X`
lifted to `V` ([Stacks, Tag 0EK2]'s tower `nbhdTower`). -/
private lemma Lef.isGlobalSectionsComplete (h : Lef X Y) (V : X.Opens)
    (hV : Set.range Y.subschemeι.base ⊆ V) (E : V.toScheme.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) :
    (nbhdTower Y.subschemeι V hV).IsGlobalSectionsComplete E := by
  let N := neighborhoodOfRange (Y := Y) V hV
  let j : Y.subscheme ⟶ V.toScheme := Neighborhood.toSchemeHom X Y N
  have hj : j ≫ V.ι = Y.subschemeι := Neighborhood.toSchemeHom_fac X Y N
  have : IsClosedImmersion j :=
    Stacks.FundamentalGroup.isClosedImmersion_neighborhoodToSchemeHom X Y N
  have : E.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E
  exact Stacks.Algebraization.InfinitesimalTower.IsGlobalSectionsComplete.of_iso
    (T := nbhdTower Y.subschemeι V hV) (T' := infTower j) E
    (fun n => (Stacks.Algebraization.nthInfinitesimalNeighbourhoodOverIsoNbhdOver
      Y.subschemeι V hV j hj n).symm)
    (fun _ m _ => Stacks.Flatness.over_hom_ext_of_mono_hom
      (inferInstance : Mono (Stacks.Algebraization.nthInfinitesimalNeighbourhoodι j m)) _ _)
    ((Stacks.Algebraization.isInfinitesimalSectionsComplete_iff_infTower j E).1 (h N E hE))

/-- Global completeness along a tower gives uniqueness of the global section inducing a given
family. (Stated for an abstract tower, so that the kernel never unfolds a concrete one.) -/
private lemma eq_of_isGlobalSectionsComplete {Z : Scheme.{u}}
    (T : Stacks.Algebraization.InfinitesimalTower Z) (E : Z.Modules)
    (hc : T.IsGlobalSectionsComplete E) (x y : Γ(E, ⊤))
    (hxy : ∀ n, pullbackGlobalSections (T.obj n).hom E x =
      pullbackGlobalSections (T.obj n).hom E y) : x = y := by
  obtain ⟨t₀, -, huniq⟩ := hc (fun n => pullbackGlobalSections (T.obj n).hom E x)
    (fun n m hnm => pullbackSectionsMap_pullbackGlobalSections _ (T.trans n m hnm) _)
  exact (huniq _ fun _ => rfl).trans (huniq _ fun n => (hxy n).symm).symm

/-- For a tower `S` over `Z` whose terms factor through an open immersion `g : Z' ⟶ Z` (by
`ψ n`), uniqueness for `g^* E` along the `ψ n` gives injectivity of the comparison for `E` along
`S` on the sections over the image `W` of `g`. (Stated for an abstract tower.) -/
private lemma injective_sectionsAt_of_factor {Z Z' : Scheme.{u}}
    (S : Stacks.Algebraization.InfinitesimalTower Z) (g : Z' ⟶ Z) [IsOpenImmersion g]
    (ψ : ∀ n, (S.obj n).left ⟶ Z') (hψ : ∀ n, ψ n ≫ g = (S.obj n).hom) (E : Z.Modules)
    (W : Z.Opens) (hW : S.support ⊆ W) (hg : g ⁻¹ᵁ W = ⊤) (himg : g ''ᵁ (g ⁻¹ᵁ W) = W)
    (hc : ∀ x y : Γ((Scheme.Modules.pullback g).obj E, ⊤),
      (∀ n, pullbackGlobalSections (ψ n) _ x = pullbackGlobalSections (ψ n) _ y) → x = y)
    (t u : Γ(E, W)) (htu : ∀ n, S.sectionsAt E hW n t = S.sectionsAt E hW n u) : t = u := by
  have key : ∀ (n : ℕ) (x : Γ(E, W)), (pullbackObjFactorIso E _ (hψ n)).hom.app ⊤
      (pullbackGlobalSections _ ((Scheme.Modules.pullback g).obj E)
        (pullbackSectionsAt g E hg x)) = S.sectionsAt E hW n x :=
    fun n x => pullbackSectionsAt_factor E _ (hψ n) hg _ x
  refine (bijective_pullbackSectionsAt_of_isOpenImmersion g E hg himg).1 (hc _ _ fun n => ?_)
  exact (Stacks.Algebraization.bijective_app_of_isIso _ ⊤).1
    ((key n t).trans ((htu n).trans (key n u).symm))

/-- The core of `Lef.injective_sectionsAt`, for an open `V' ⊆ V` of `X` whose preimage in `V`
is `W`. -/
private lemma Lef.injective_sectionsAt_aux (h : Lef X Y) {V V' : X.Opens}
    (hV : Set.range Y.subschemeι.base ⊆ V) (hV' : Set.range Y.subschemeι.base ⊆ V')
    (hle : V' ≤ V) (E : V.toScheme.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (W : V.toScheme.Opens) (hW : (nbhdTower Y.subschemeι V hV).support ⊆ W)
    (hg : X.homOfLE hle ⁻¹ᵁ W = ⊤) (himg : X.homOfLE hle ''ᵁ (X.homOfLE hle ⁻¹ᵁ W) = W)
    (t u : Γ(E, W))
    (htu : ∀ n, (nbhdTower Y.subschemeι V hV).sectionsAt E hW n t =
      (nbhdTower Y.subschemeι V hV).sectionsAt E hW n u) : t = u := by
  have hgι : X.homOfLE hle ≫ V.ι = V'.ι := Scheme.homOfLE_ι X hle
  have hfac : ∀ n, ((nbhdTower Y.subschemeι V' hV').obj n).hom ≫ X.homOfLE hle =
      ((nbhdTower Y.subschemeι V hV).obj n).hom :=
    fun n => (cancel_mono V.ι).1 (by
      rw [Category.assoc, hgι]
      exact (Stacks.Algebraization.nbhdOver_hom_ι Y.subschemeι V' hV' n).trans
        (Stacks.Algebraization.nbhdOver_hom_ι Y.subschemeι V hV n).symm)
  exact injective_sectionsAt_of_factor (nbhdTower Y.subschemeι V hV) (X.homOfLE hle)
    (fun n => ((nbhdTower Y.subschemeι V' hV').obj n).hom) hfac E W hW hg himg
    (eq_of_isGlobalSectionsComplete _ _ (h.isGlobalSectionsComplete V' hV' _
      (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme _ E hE))) t u htu

/-- `Lef(X, Y)` gives injectivity of `Γ(W, E) → lim Γ(Y_n, E|_{Y_n})` for every open `W ⊇ Y` of
an open `V ⊇ Y` and every finite locally free `E` on `V`: apply `Lef` to the open `V.ι(W)` of
`X` and to the restriction of `E`. -/
private lemma Lef.injective_sectionsAt (h : Lef X Y) (V : X.Opens)
    (hV : Set.range Y.subschemeι.base ⊆ V) (E : V.toScheme.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (W : V.toScheme.Opens) (hW : (nbhdTower Y.subschemeι V hV).support ⊆ W) (t u : Γ(E, W))
    (htu : ∀ n, (nbhdTower Y.subschemeι V hV).sectionsAt E hW n t =
      (nbhdTower Y.subschemeι V hV).sectionsAt E hW n u) : t = u := by
  have hle : V.ι ''ᵁ W ≤ V := Scheme.Opens.ι_image_le V W
  have hWV : V.ι ⁻¹ᵁ (V.ι ''ᵁ W) = W := V.ι.preimage_image_eq W
  have hg : X.homOfLE hle ⁻¹ᵁ W = ⊤ := by
    have h1 : X.homOfLE hle ⁻¹ᵁ (V.ι ⁻¹ᵁ (V.ι ''ᵁ W)) = ⊤ := by
      rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι, Scheme.Opens.ι_preimage_self]
    rwa [hWV] at h1
  have himg : X.homOfLE hle ''ᵁ (X.homOfLE hle ⁻¹ᵁ W) = W := by
    rw [hg, Scheme.Hom.image_top_eq_opensRange, Scheme.opensRange_homOfLE, hWV]
  exact h.injective_sectionsAt_aux hV
    (Stacks.Algebraization.range_subset_image_of_support_subset _ V hV W hW) hle E hE W hW hg
    himg t u htu

/-- `Lef(X, Y)` implies condition (3) of [Stacks, Tag 0EK2]: for every open `V ⊇ Y` and every
finite locally free `E` on `V`, `colim_{W ⊇ Y} Γ(W, E) → lim Γ(Y_n, E|_{Y_n})` is bijective. -/
theorem Lef.finiteLocallyFreeComplete (h : Lef X Y) :
    Stacks.Algebraization.NeighbourhoodCompletion.FiniteLocallyFreeComplete Y.subschemeι := by
  intro V hV E hE
  constructor
  · intro s hs
    obtain ⟨t, ht, -⟩ := h.isGlobalSectionsComplete V hV E hE s hs
    exact ⟨⊤, fun _ _ => trivial, t, ht⟩
  · intro W W' hW hW' t u htu
    have hWW' : (nbhdTower Y.subschemeι V hV).support ⊆ W ⊓ W' := fun x hx => ⟨hW hx, hW' hx⟩
    refine ⟨W ⊓ W', hWW', inf_le_left, inf_le_right, ?_⟩
    refine h.injective_sectionsAt V hV E hE (W ⊓ W') hWW' _ _ fun n => ?_
    rw [Stacks.Algebraization.InfinitesimalTower.sectionsAt_restrict,
      Stacks.Algebraization.InfinitesimalTower.sectionsAt_restrict]
    exact htu n

variable [IsNoetherian X]

/-- `Lef(X, Y)` implies condition (4) of [Stacks, Tag 0EK2]: completion
`colim_{U ⊇ Y} Coh(𝒪_U) → Coh(X̂)` is fully faithful on locally free objects. -/
theorem Lef.completionFullyFaithfulComplete (h : Lef X Y) :
    Stacks.Algebraization.NeighbourhoodCompletion.CompletionFullyFaithfulComplete
      Y.subschemeι :=
  completionFullyFaithfulComplete_of_finiteLocallyFreeComplete _ h.finiteLocallyFreeComplete

/-- `Leff(X, Y)` is the hypothesis of [Stacks, Tag 0EK1]: completion
`colim_{U ⊇ Y} Coh(𝒪_U) → Coh(X̂)` is an equivalence on locally free objects. -/
theorem Leff.completionEquivalenceFiniteLocallyFree (h : Leff X Y) :
    Stacks.FundamentalGroup.CompletionEquivalenceFiniteLocallyFree X Y :=
  ⟨h.lef.completionFullyFaithfulComplete, h.2⟩

/-- X.2.5 in colimit form: if `Lef(X, Y)`, then the restriction functor
`colim_{U ⊇ Y} Et(U) → Et(Y)` is fully faithful ([Stacks, Tag 0ELA]). -/
theorem Lef.finiteEtaleColimitFullyFaithful (h : Lef X Y) :
    Stacks.FundamentalGroup.FiniteEtaleColimitFullyFaithful X Y :=
  Stacks.FundamentalGroup.finiteEtaleColimitFullyFaithful_of_completionFullyFaithfulComplete X Y
    h.completionFullyFaithfulComplete

/-- X.2.5, second assertion, and X.2.3 (ii) for `E_U`: if `Leff(X, Y)`, then for every étale
covering `R` of `Y` there are an open neighbourhood `U` of `Y` and an étale covering `R'` of `U`
with `R' ×_U Y ≅ R` ([Stacks, Tag 0EK1]).

Compared with SGA: X.2.3 (ii) is stated for the étale coverings of `X̂`, which are those of `Y`
(X.1.1). -/
theorem Leff.exists_pullback_iso (h : Leff X Y) (R : FEt Y.subscheme) :
    ∃ (U : Neighborhood X Y) (R' : FEt (Neighborhood.open X Y U).toScheme),
      Nonempty ((FEt.pullback (Neighborhood.toSchemeHom X Y U)).obj R' ≅ R) :=
  (Stacks.FundamentalGroup.restriction_isEquivalence_of_completionEquivalence X Y
    h.completionEquivalenceFiniteLocallyFree).2 R


/-- X.2.6, second assertion, injectivity half: if `Leff(X, Y)`, an element of `π₁(Y, y)` whose
image in `π₁(U, y)` is trivial for every open neighbourhood `U` of `Y` is trivial: it acts
trivially on the fibre of every étale covering of `Y`, since each comes from some `U`
(`Leff.exists_pullback_iso`). The other half of `ProfiniteLimitStatement` (every compatible
family comes from `π₁(Y, y)`) is `SGA.SGA2.ExposeX.Leff.exists_map_eq`. -/
theorem Leff.eq_one_of_forall_map_eq_one (h : Leff X Y) (Ω : Type u) [Field Ω]
    (y : Spec (.of Ω) ⟶ Y.subscheme) (σ : etaleFundamentalGroup Ω y)
    (hσ : ∀ U : Neighborhood X Y,
      etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U) y σ = 1) : σ = 1 := by
  have key : ∀ R : FEt Y.subscheme, σ.hom.app R = 𝟙 _ := by
    intro R
    obtain ⟨U, R', ⟨e⟩⟩ := h.exists_pullback_iso R
    have h1 := congrArg (fun τ : etaleFundamentalGroup Ω (y ≫ Neighborhood.toSchemeHom X Y U) ↦
      τ.hom.app R') (hσ U)
    simp only [etaleFundamentalGroup.map, autMap_hom_app] at h1
    have h0 : (1 : etaleFundamentalGroup Ω (y ≫ Neighborhood.toSchemeHom X Y U)).hom.app R' =
      𝟙 _ := rfl
    rw [h0] at h1
    have h2 : σ.hom.app ((FEt.pullback (Neighborhood.toSchemeHom X Y U)).obj R') = 𝟙 _ := by
      have h1' := congrArg (fun φ ↦ (FEt.pullbackFiberIso Ω _ y).hom.app R' ≫ φ ≫
        (FEt.pullbackFiberIso Ω _ y).inv.app R') h1
      simpa using h1'
    have hn := σ.hom.naturality e.hom
    rw [h2, Category.id_comp] at hn
    exact (cancel_epi ((FEt.fiber Ω y).map e.hom)).1 (hn.trans (Category.comp_id _).symm)
  exact Iso.ext (NatTrans.ext (funext key))

end Colimit

end SGA.SGA2.ExposeX
