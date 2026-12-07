/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.Purity
import StacksFrontier.AlgebraicGeometry.PushforwardRegularity.OutsideImageDepth
import StacksFrontier.AlgebraicGeometry.Divisors.HartogsExtension.Basic
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.StructureSheafDepth
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.DenseOpenLocallyNoetherian

/-!
# SGA 2, Exposé X, 3.3, 3.5–3.7 on arbitrary opens

SGA 2 X.3.5–3.7 work with an open `U` of a locally noetherian scheme `X`, `Z = X ∖ U`, such that
`𝒪_X → i_* 𝒪_U` is an isomorphism, i.e. restriction `Γ(V, 𝒪_X) → Γ(V ∩ U, 𝒪_X)` is bijective
for every open `V` of `X`. `Purity.lean` uses this only through global sections, which suffices
for affine `X`. This file treats every open `V`:

* `isIso_unit_iff_bijective`: the condition on sections is the invertibility of the unit
  `𝒪_X → i_* i^* 𝒪_X` of `Scheme.Modules.pullbackPushforwardAdjunction`;
* `forall_bijective_iff_forall_two_le_depth`: X.3.5 (ii) ⇔ (iii) (SGA 2 III.3.5), in the Stacks
  Project's vocabulary: [Stacks, Tag 0EY0] (3) for "⇒", [Stacks, Tag 0E9I] for "⇐";
* `fullyFaithful_pullback_of_bijective`, `fullyFaithful_pullback_homOfLE_of_bijective`: under
  X.3.5 (ii), restriction of étale coverings `Et(V) → Et(V ∩ U)` is fully faithful for every
  open `V` (affine opens by `fullyFaithful_pullback_of_isIso_appTop`, then the gluing of
  [Stacks, Tag 0BQF]: `U` is dense);
* `pureDescentStatement`: X.3.6, as stated in SGA (descent of purity along faithfully flat
  quasi-compact morphisms), with the effectivity half from
  `Stacks.FundamentalGroup.essSurj_finiteEtaleBaseChange_of_flat_of_surjective`;
* `surjective_map_of_bijective`, `connectedSpace_iff_of_bijective`: X.3.7 in general;
* `IsPurePair.mono` (purity of `(X, Z)` passes to closed `Z' ⊆ Z`) and
  `isPurePair_of_forall_isPure`: X.3.3 "⇐" for noetherian `X`, assuming moreover
  `depth 𝒪_{X,z} ≥ 2` on `Z`.

X.3.3 "⇒", and "⇐" without the depth assumption (a pure local ring need not have depth `≥ 2`),
are in `SGA.SGA2.ExposeX.PurePairLocal`, through the passage to the limit
`Et(Spec 𝒪_{X,z}) = colim_{V ∋ z} Et(V)` (EGA IV 8, 17.7.8; [Stacks, Tag 0BTV]).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV

/-! ### Changing the presentation of an open -/

section Transport

variable {X : Scheme.{u}}

/-- Restriction maps between pairs of equal opens. -/
private lemma bijective_presheaf_map_of_eq {V W V' W' : X.Opens} {i : W ⟶ V} {i' : W' ⟶ V'}
    (hb : Function.Bijective (X.presheaf.map i.op)) (hV : V = V') (hW : W = W') :
    Function.Bijective (X.presheaf.map i'.op) := by
  subst hV hW
  rwa [Subsingleton.elim i' i]

variable {S A B : Scheme.{u}} (f : A ⟶ S) (g : B ⟶ S) (e : A ≅ B) (h : e.hom ≫ g = f)

/-- Base change along `f = e.hom ≫ g` is base change along `g` followed by base change along
the isomorphism `e`. -/
noncomputable def pullbackIsoOfFac :
    FEt.pullback f ≅ FEt.pullback g ⋙ FEt.pullback e.hom :=
  MorphismProperty.Over.pullbackCongr h.symm ≪≫ MorphismProperty.Over.pullbackComp _ _

include h

/-- Base change of étale coverings along `f` is an equivalence iff it is along `g`, when
`f = e.hom ≫ g` for an isomorphism `e`. -/
theorem isEquivalence_pullback_iff_of_fac :
    (FEt.pullback f).IsEquivalence ↔ (FEt.pullback g).IsEquivalence := by
  constructor
  · intro _
    have : (FEt.pullback g ⋙ FEt.pullback e.hom).IsEquivalence :=
      Functor.isEquivalence_of_iso (pullbackIsoOfFac f g e h)
    exact Functor.isEquivalence_of_comp_right _ (FEt.pullback e.hom)
  · intro _
    exact Functor.isEquivalence_of_iso (pullbackIsoOfFac f g e h).symm

/-- Base change of étale coverings along `f` is fully faithful iff it is along `g`, when
`f = e.hom ≫ g` for an isomorphism `e`. -/
theorem nonempty_fullyFaithful_pullback_iff_of_fac :
    Nonempty (FEt.pullback f).FullyFaithful ↔ Nonempty (FEt.pullback g).FullyFaithful := by
  constructor
  · rintro ⟨F⟩
    exact ⟨Functor.FullyFaithful.ofCompFaithful (G := FEt.pullback e.hom)
      (F.ofIso (pullbackIsoOfFac f g e h))⟩
  · rintro ⟨F⟩
    exact ⟨(F.comp (Functor.FullyFaithful.ofFullyFaithful (FEt.pullback e.hom))).ofIso
      (pullbackIsoOfFac f g e h).symm⟩

/-- Base change of étale coverings along `f` is essentially surjective iff it is along `g`, when
`f = e.hom ≫ g` for an isomorphism `e`. -/
theorem essSurj_pullback_iff_of_fac :
    (FEt.pullback f).EssSurj ↔ (FEt.pullback g).EssSurj := by
  constructor
  · intro _
    have : (FEt.pullback g ⋙ FEt.pullback e.hom).EssSurj :=
      Functor.essSurj_of_iso (pullbackIsoOfFac f g e h)
    exact Functor.essSurj_of_comp_fully_faithful _ (FEt.pullback e.hom)
  · intro _
    exact Functor.essSurj_of_iso (pullbackIsoOfFac f g e h).symm

omit h

/-- `V ⊓ W` as an open of `X` and its inverse image in the open subscheme `V`. -/
private lemma range_homOfLE_inf (V W : X.Opens) (W' : V.toScheme.Opens)
    (hW : (W' : Set V.toScheme) = V.ι.base ⁻¹' W) :
    Set.range (X.homOfLE (inf_le_left : V ⊓ W ≤ V)) = Set.range W'.ι := by
  have h1 : Set.range (X.homOfLE (inf_le_left : V ⊓ W ≤ V)) =
      ((X.homOfLE (inf_le_left : V ⊓ W ≤ V)).opensRange : Set V.toScheme) := rfl
  rw [h1, Scheme.opensRange_homOfLE, Scheme.Opens.range_ι, hW]
  ext y
  have hy : V.ι y ∈ V := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι V]
    exact ⟨y, rfl⟩
  simp [hy]

/-- The open subscheme `V ⊓ W` of `X` is the open subscheme `V.ι ⁻¹ᵁ W` of `V`, over `V`. -/
private noncomputable def infIso (V W : X.Opens) (W' : V.toScheme.Opens)
    (hW : (W' : Set V.toScheme) = V.ι.base ⁻¹' W) : (V ⊓ W).toScheme ≅ W'.toScheme :=
  IsOpenImmersion.isoOfRangeEq _ _ (range_homOfLE_inf V W W' hW)

private lemma infIso_hom_ι (V W : X.Opens) (W' : V.toScheme.Opens)
    (hW : (W' : Set V.toScheme) = V.ι.base ⁻¹' W) :
    (infIso V W W' hW).hom ≫ W'.ι = X.homOfLE (inf_le_left : V ⊓ W ≤ V) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end Transport

/-! ### `𝒪_X ≅ i_* 𝒪_U` and depth (X.3.5 (ii) ⇔ (iii)) -/

section Depth

variable {X : Scheme.{u}} (U : X.Opens)

/-- Restriction from `V` to `V ∩ U` on sections of `𝒪_X`, for every open `V` of `X`, is
bijective if and only if the unit `𝒪_X → i_* i^* 𝒪_X` is an isomorphism, `i : U → X`. -/
theorem isIso_unit_iff_bijective :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app
        (Stacks.Ample.unitModule X)) ↔
      ∀ V : X.Opens,
        Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  have himg : ∀ V : X.Opens, U.ι ''ᵁ U.ι ⁻¹ᵁ V = V ⊓ U := fun V ↦ by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  constructor
  · intro hunit V
    have hb := Stacks.AlgebraicGeometry.PushforwardRegularity.bijective_resF_inf_of_isIso_unit U
      (Stacks.Ample.unitModule X) hunit V
    exact bijective_presheaf_map_of_eq (X := X) (i := homOfLE (inf_le_right : U ⊓ V ≤ V)) hb rfl
      (inf_comm U V)
  · intro h
    let H := Stacks.Ample.unitModule X
    have hL : IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app H) := by
      have : ∀ W : (Opens X)ᵒᵖ, IsIso (((Scheme.Modules.toPresheaf X).map
          ((Scheme.Modules.restrictAdjunction U.ι).unit.app H)).app W) := by
        intro W
        rw [ConcreteCategory.isIso_iff_bijective, Scheme.Modules.toPresheaf_map,
          Scheme.Modules.mapPresheaf_app, Scheme.Modules.restrictAdjunction_unit_app_app]
        exact bijective_presheaf_map_of_eq (h W.unop) rfl (himg W.unop).symm
      have : IsIso ((Scheme.Modules.toPresheaf X).map
          ((Scheme.Modules.restrictAdjunction U.ι).unit.app H)) :=
        NatIso.isIso_of_isIso_app _
      exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf X)
    have hcomp : (Scheme.Modules.restrictAdjunction U.ι).unit.app H ≫
        (Scheme.Modules.pushforward U.ι).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app H) =
        (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app H :=
      Adjunction.unit_leftAdjointUniq_hom_app _ _ H
    rw [← hcomp]
    infer_instance

/-- X.3.5, (ii) ⇒ (iii) (SGA 2 III.3.5, "⇒"): on a locally noetherian scheme, if `𝒪_X → i_* 𝒪_U`
is an isomorphism, `depth 𝒪_{X,x} ≥ 2` at every `x ∉ U` ([Stacks, Tag 0EY0] (3)). -/
theorem two_le_depth_stalk_of_bijective [IsLocallyNoetherian X]
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (x : X) (hx : x ∉ U) :
    2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) := by
  have hd :=
    Stacks.AlgebraicGeometry.PushforwardRegularity.two_le_depth_stalk_of_isIso_unit_of_notMem
      U (Stacks.Ample.unitModule X) ((isIso_unit_iff_bijective U).2 h) x hx
  rwa [Stacks.AmpleSectionConnected.depth_stalk_unit_eq] at hd

/-- X.3.5, (iii) ⇒ (ii) (SGA 2 III.3.5, "⇐"): on a locally noetherian scheme, if
`depth 𝒪_{X,x} ≥ 2` at every `x ∉ U`, then `𝒪_X → i_* 𝒪_U` is an isomorphism
([Stacks, Tag 0E9I]). -/
theorem bijective_of_two_le_depth_stalk [IsLocallyNoetherian X]
    (h : ∀ x : X, x ∉ U → 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x)) (V : X.Opens) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  refine (isIso_unit_iff_bijective U).1 ?_ V
  refine isIso_unit_restrict_pushforward_of_depth_ge_two X (Stacks.Ample.unitModule X) U
    fun x hx ↦ ?_
  have hd := Stacks.AmpleSectionConnected.depth_stalk_unit_eq X x
  change 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
    (TopCat.Presheaf.stalk (C := Ab.{u}) (Stacks.Ample.unitModule X).val.presheaf x)
  rw [hd]
  exact h x hx

/-- **SGA 2 X.3.5, (ii) ⇔ (iii)** (SGA 2 III.3.5): on a locally noetherian scheme `X`,
`𝒪_X → i_* 𝒪_U` is an isomorphism (restriction `Γ(V, 𝒪_X) → Γ(V ∩ U, 𝒪_X)` bijective for every
open `V`) if and only if `depth 𝒪_{X,z} ≥ 2` for every `z ∉ U`. Condition (i) of X.3.5 (full
faithfulness on locally free modules) is not formalized; its étale-covering analogue is
`fullyFaithful_pullback_homOfLE_of_bijective`. -/
theorem forall_bijective_iff_forall_two_le_depth [IsLocallyNoetherian X] :
    (∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) ↔
      ∀ x : X, x ∉ U → 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) :=
  ⟨two_le_depth_stalk_of_bijective U, bijective_of_two_le_depth_stalk U⟩

end Depth

/-! ### Full faithfulness on every open -/

section FullyFaithful

variable {X : Scheme.{u}} (U : X.Opens)

/-- If `𝒪_X → i_* 𝒪_U` is an isomorphism, `U` is dense: an open `V` missing `U` has
`Γ(V, 𝒪_X) = Γ(∅, 𝒪_X) = 0`, so it is empty. -/
theorem dense_of_bijective
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) :
    Dense (U : Set X) := by
  rw [dense_iff_inter_open]
  intro V hV ⟨x, hx⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let V' : X.Opens := ⟨V, hV⟩
  have hsub : ∀ s t : Γ(X, V' ⊓ U), s = t := fun s t ↦
    TopCat.Presheaf.section_ext X.sheaf _ s t fun y hy ↦ by
      have : y ∈ V ∩ (U : Set X) := hy
      rw [hempty] at this
      exact this.elim
  have h01 : (0 : Γ(X, V')) = 1 := (h V').1 (hsub _ _)
  have := congrArg (X.presheaf.germ V' x hx) h01
  simp at this

/-- The condition `𝒪_X ≅ i_* 𝒪_U` restricts to open subschemes. -/
theorem bijective_restrict_of_bijective
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (V : X.Opens) (W : V.toScheme.Opens) :
    Function.Bijective
      (V.toScheme.presheaf.map (homOfLE (inf_le_left : W ⊓ V.ι ⁻¹ᵁ U ≤ W)).op) := by
  rw [Scheme.Opens.toScheme_presheaf_map]
  refine bijective_presheaf_map_of_eq (h (V.ι ''ᵁ W)) rfl ?_
  apply le_antisymm
  · rintro _ ⟨⟨y, hy, rfl⟩, hyU⟩
    exact ⟨y, ⟨hy, hyU⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hyU⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hyU⟩

/-- Under X.3.5 (ii), restriction of étale coverings from `X` to `U` is fully faithful. On an
affine open `V`, `Γ(V) ≅ Γ(V ∩ U)` gives it (`fullyFaithful_pullback_of_isIso_appTop`); since
`U` is dense, these glue ([Stacks, Tag 0BQF], the gluing step
`AlgebraicGeometry.nonempty_fullyFaithful_finiteEtaleBaseChange_of_openCover`). -/
theorem fullyFaithful_pullback_of_bijective
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) :
    Nonempty (FEt.pullback U.ι).FullyFaithful := by
  refine nonempty_fullyFaithful_finiteEtaleBaseChange_of_openCover U (dense_of_bijective U h)
    (X.openCoverOfIsOpenCover (fun V : X.affineOpens ↦ (V : X.Opens))
      X.isBasis_affineOpens.isOpenCover) fun V ↦ ?_
  let V' : X.affineOpens := V
  have : IsAffine (V' : X.Opens).toScheme := V'.2
  let W : (V' : X.Opens).toScheme.Opens := (V' : X.Opens).ι ⁻¹ᵁ U
  have hb := bijective_restrict_of_bijective U h V' ⊤
  have : IsIso W.ι.appTop := by
    have hb' : Function.Bijective W.ι.appTop := by
      rw [Scheme.Opens.ι_appTop]
      exact bijective_presheaf_map_of_eq hb rfl (by rw [Scheme.Opens.ι_image_top, top_inf_eq])
    exact (ConcreteCategory.isIso_iff_bijective _).2 hb'
  exact fullyFaithful_pullback_of_isIso_appTop W.ι

/-- X.3.5 (ii) ⇒ full faithfulness of `Et(V) → Et(V ∩ U)` for every open `V` of `X` (the step of
X.3.6 "this hypothesis implies that the functor `Et(V) → Et(U ∩ V)` is fully faithful"). -/
theorem fullyFaithful_pullback_homOfLE_of_bijective
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (V : X.Opens) :
    Nonempty (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).FullyFaithful := by
  have hW : ((V.ι ⁻¹ᵁ U : V.toScheme.Opens) : Set V.toScheme) = V.ι.base ⁻¹' U := rfl
  rw [nonempty_fullyFaithful_pullback_iff_of_fac _ _ _ (infIso_hom_ι V U _ hW)]
  exact fullyFaithful_pullback_of_bijective (V.ι ⁻¹ᵁ U) (bijective_restrict_of_bijective U h V)

end FullyFaithful

/-! ### X.3.6 and X.3.7 -/

/-- **SGA 2 X.3.6** (descent of purity): let `X` be locally noetherian, `Z ⊆ X` closed with
complement `U` such that `𝒪_X → i_* 𝒪_U` is an isomorphism, and `f : X₁ ⟶ X` faithfully flat and
quasi-compact. If `(X₁, f⁻¹(Z))` is pure, so is `(X, Z)`. Full faithfulness is
`fullyFaithful_pullback_homOfLE_of_bijective`; effectivity descends along `f` restricted over each
open `V` (`Stacks.FundamentalGroup.essSurj_finiteEtaleBaseChange_of_flat_of_surjective`, which
uses `depth 𝒪_{X,x} ≥ 2` off `U`, `two_le_depth_stalk_of_bijective`). -/
theorem pureDescentStatement : PureDescentStatement.{u} := by
  intro X X₁ _ _ f _ _ _ Z h hpure V
  obtain ⟨F⟩ := fullyFaithful_pullback_homOfLE_of_bijective Z.compl h V
  have := F.full
  have := F.faithful
  have : (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).EssSurj := by
    have hW : ((V.ι ⁻¹ᵁ Z.compl : V.toScheme.Opens) : Set V.toScheme) = V.ι.base ⁻¹' Z.compl :=
      rfl
    rw [essSurj_pullback_iff_of_fac _ _ _ (infIso_hom_ι V Z.compl _ hW)]
    have : Surjective (f ∣_ V) := IsZariskiLocalAtTarget.restrict ‹_› V
    refine essSurj_pullback_of_flat_of_surjective (f ∣_ V) (V.ι ⁻¹ᵁ Z.compl)
      (fun x hx ↦ two_le_depth_stalk_of_bijective _ (bijective_restrict_of_bijective _ h V) x hx) ?_
    have hP := hpure (f ⁻¹ᵁ V)
    let Z₁ : Closeds X₁ := ⟨f.base ⁻¹' Z, Z.isClosed.preimage f.base.hom.continuous⟩
    have hW₁ : (((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ Z.compl) : (f ⁻¹ᵁ V).toScheme.Opens) :
        Set (f ⁻¹ᵁ V).toScheme) = (f ⁻¹ᵁ V).ι.base ⁻¹' Z₁.compl := by
      ext y
      have e : V.ι ((f ∣_ V) y) = f ((f ⁻¹ᵁ V).ι y) := by
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      change V.ι ((f ∣_ V) y) ∈ Z.compl ↔ (f ⁻¹ᵁ V).ι y ∈ Z₁.compl
      rw [e]
      rfl
    have := (isEquivalence_pullback_iff_of_fac _ _ _ (infIso_hom_ι (f ⁻¹ᵁ V) Z₁.compl _ hW₁)).1 hP
    infer_instance
  exact { }

variable {X : Scheme.{u}} (U : X.Opens)

/-- X.3.7, connectedness: if `𝒪_X → i_* 𝒪_U` is an isomorphism, `X` is connected if and only if
`U` is. -/
theorem connectedSpace_iff_of_bijective
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) :
    ConnectedSpace X ↔ ConnectedSpace U :=
  connectedSpace_iff_of_bijective_appTop U (bijective_presheaf_map_of_eq (h ⊤) rfl (top_inf_eq U))

/-- **SGA 2 X.3.7**: if `𝒪_X → i_* 𝒪_U` is an isomorphism and `U` is connected, then `X` is
connected and `π₁(U, u) → π₁(X, u)` is surjective for every geometric point `u` of `U`
(full faithfulness of `Et(X) → Et(U)`, `fullyFaithful_pullback_of_bijective`, and SGA 1 V.6.9). -/
theorem surjective_map_of_bijective
    (h : ∀ V : X.Opens,
      Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    [ConnectedSpace U] (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ U) :
    ConnectedSpace X ∧ Function.Surjective (etaleFundamentalGroup.map Ω U.ι y) := by
  obtain ⟨F⟩ := fullyFaithful_pullback_of_bijective U h
  have := F.full
  have hX : ConnectedSpace X := connectedSpace_of_full_pullback U.ι
  exact ⟨hX, SGA.SGA1.ExposeX.surjective_map_of_full _ Ω y⟩

/-! ### X.3.3 -/

/-- If the pair `(X, Z)` is pure, so is `(X, Z')` for every closed `Z' ⊆ Z`: for an open `V`,
`Et(V) → Et(V ∩ U)` and `Et(V ∩ U') → Et(V ∩ U)` are equivalences (`U ⊆ U'` the complements,
the second by purity at the open `V ∩ U'`), hence so is `Et(V) → Et(V ∩ U')`. This is the formal
step of X.3.3 "⇒" (applied to `Z' = {z}‾`). -/
theorem IsPurePair.mono {Z Z' : Closeds X} (hZ : Z' ≤ Z) (h : IsPurePair X Z) :
    IsPurePair X Z' := by
  intro V
  have hUU : Z.compl ≤ Z'.compl := fun x hx hx' ↦ hx (hZ hx')
  let a := X.homOfLE (inf_le_left : V ⊓ Z'.compl ⊓ Z.compl ≤ V ⊓ Z'.compl)
  let b := X.homOfLE (inf_le_left : V ⊓ Z'.compl ≤ V)
  let c := X.homOfLE (le_inf (le_inf inf_le_left (inf_le_right.trans hUU)) inf_le_right :
    V ⊓ Z.compl ≤ V ⊓ Z'.compl ⊓ Z.compl)
  have : IsIso c := ⟨X.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
    by simp [c, Scheme.homOfLE_homOfLE], by simp [c, Scheme.homOfLE_homOfLE]⟩
  have := h (V ⊓ Z'.compl)
  have := h V
  have hab : (FEt.pullback (a ≫ b)).IsEquivalence := by
    have e : a ≫ b = inv c ≫ X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) := by
      rw [IsIso.eq_inv_comp, Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE]
    rw [e]
    exact FEt.isEquivalence_pullback_comp _ _
  have : (FEt.pullback b ⋙ FEt.pullback a).IsEquivalence :=
    Functor.isEquivalence_of_iso (MorphismProperty.Over.pullbackComp a b)
  exact Functor.isEquivalence_of_comp_right (FEt.pullback b) (FEt.pullback a)

/-- **SGA 2 X.3.3, "⇐"**, for noetherian `X` and with `depth 𝒪_{X,z} ≥ 2` assumed on `Z`: if
`𝒪_{X,z}` is pure for every `z ∈ Z`, the pair `(X, Z)` is pure. Effectivity on each open `V` is
[Stacks, Tag 0EY7]; full faithfulness comes from the depth assumption
(`fullyFaithful_pullback_homOfLE_of_bijective`, `bijective_of_two_le_depth_stalk`).

Compared with SGA: the depth assumption is not implied by purity (a pure local ring can have
depth one); `isPurePair_of_isNoetherian_of_forall_isPure` (`SGA.SGA2.ExposeX.PurePairLocal`)
proves X.3.3 "⇐" without it, passing full faithfulness from the local rings to neighbourhoods by
a limit argument. `X` noetherian (SGA: locally noetherian) is the hypothesis of
[Stacks, Tag 0EY7]. -/
theorem isPurePair_of_forall_isPure [IsNoetherian X] (Z : Closeds X)
    (hpure : ∀ z ∈ Z, IsPure (X.presheaf.stalk z))
    (hdepth : ∀ z ∈ Z, 2 ≤ Module.depth (X.presheaf.stalk z) (maximalIdeal (X.presheaf.stalk z))
      (X.presheaf.stalk z)) :
    IsPurePair X Z := by
  have h := bijective_of_two_le_depth_stalk Z.compl fun x hx ↦ hdepth x (not_not.mp hx)
  intro V
  obtain ⟨F⟩ := fullyFaithful_pullback_homOfLE_of_bijective Z.compl h V
  have := F.full
  have := F.faithful
  have : (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).EssSurj := by
    have hW : ((V.ι ⁻¹ᵁ Z.compl : V.toScheme.Opens) : Set V.toScheme) = V.ι.base ⁻¹' Z.compl :=
      rfl
    rw [essSurj_pullback_iff_of_fac _ _ _ (infIso_hom_ι V Z.compl _ hW)]
    refine essSurj_finiteEtaleBaseChange_of_hasPurity (V.ι ⁻¹ᵁ Z.compl).ι fun x hx ↦ ?_
    have hxZ : V.ι x ∈ Z := by
      by_contra hxZ
      exact hx ⟨⟨x, hxZ⟩, rfl⟩
    exact hasPurity_of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
      (hpure _ hxZ).hasPurity
  exact { }

end SGA.SGA2.ExposeX
