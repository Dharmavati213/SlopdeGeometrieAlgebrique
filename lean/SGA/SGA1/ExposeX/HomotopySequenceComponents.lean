/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.Fundamental
import SGA.SGA1.ExposeIX.FundamentalGroupMap
import SGA.SGA1.ExposeX.BaseChangeAlgClosed
import SGA.SGA1.ExposeX.ConstantFamily
import SGA.SGA1.ExposeX.SteinEtale

/-!
# SGA 1, X.1.6: the homotopy sequence of a proper separable morphism, with `π₀`

Let `f : X ⟶ Y` be proper and separable, `Y` locally noetherian. Nothing is assumed on `f_* 𝒪_X`,
and `X`, `Y` need not be connected. Let `p : Spec L ⟶ Y` be a geometric point (`L` algebraically
closed), `X̄ = X ×_Y Spec L` the geometric fibre, `a` a geometric point of `X̄` and `x`, `b` its
images in `X` and `Y`. X.1.6 is the exact sequence

`π₁(X̄, a) → π₁(X, x) → π₁(Y, b) → π₀(X̄) → π₀(X) → π₀(Y) → e`.

SGA deduces it from X.1.4 for `X ⟶ Y'`, where `X ⟶ Y' ⟶ Y` is the Stein factorization, and from
V.7 for the étale covering `Y' ⟶ Y`. So do we:

* `range_map_fst_eq_ker_map` : exactness at `π₁(X, x)`;
* `boundary` : the map `π₁(Y, b) → π₀(X̄)`. The group `π₁(Y, b)` acts on the geometric points of
  `Y'` over `b`; these correspond to the connected components of `X̄`
  (`bijective_componentPoint`, `bijective_componentMap`);
* `boundary_eq_boundary_iff`, `boundary_eq_iff` : exactness at `π₁(Y, b)`;
* `mem_range_boundary_iff` : exactness at `π₀(X̄)`;
* `mem_range_componentsMap_iff` : exactness at `π₀(X)`;
* `surjective_connectedComponentsMap` : surjectivity of `π₀(X) → π₀(Y)`, the only place where `f`
  has to be surjective.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open ExposeV (FEt finiteEtaleHom etaleFundamentalGroup)
open ExposeIX (piMap piMap_comp piMap_comp_apply piMap_rfl centre centre_comp fiberMk
  fiberPoint_fiberMk)

section Restrict

/-- An exact sequence stays exact if the last two groups are replaced by isomorphic ones. -/
lemma exact_of_range_eq_ker {A B C B' C' : Type*} [Group A] [Group B] [Group C] [Group B']
    [Group C'] (i : A →* B) (q : B →* C) (β : B →* B') (γ : C →* C') (q' : B' →* C')
    (hcomm : q'.comp β = γ.comp q) (hβ : Function.Bijective β) (hγ : Function.Bijective γ)
    (hex : i.range = q.ker) (hq : Function.Surjective q) :
    (β.comp i).range = q'.ker ∧ Function.Surjective q' := by
  obtain ⟨-, h₁, h₂⟩ := exact_of_bijective i.range.subtype q β γ q' hcomm hβ hγ
    (Subtype.val_injective) (by rw [Subgroup.range_subtype, hex]) hq
  refine ⟨?_, h₂⟩
  rw [← h₁, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype]

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- X.1.4 at any geometric point `p` with values in an algebraically closed field, for any cartesian
square, `Y` connected. -/
theorem range_piMap_eq_ker_and_surjective_of_connectedSpace [IsProper f] [IsSeparable f]
    [IsLocallyNoetherian Y] [ConnectedSpace Y] (hf : ∀ U : Y.Opens, IsIso (f.app U)) {L : Type u}
    [Field L] [IsAlgClosed L] {p : Spec (.of L) ⟶ Y} {F : Scheme.{u}} {i : F ⟶ X}
    {r : F ⟶ Spec (.of L)} (hsq : IsPullback i r f p) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {a : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {b : Spec (.of Ω) ⟶ Y} (hx : a ≫ i = x)
    (hb : x ≫ f = b) :
    (piMap i hx).range = (piMap f hb).ker ∧ Function.Surjective (piMap f hb) := by
  let y := p (IsLocalRing.closedPoint L)
  let φ := Y.descResidueField (Scheme.stalkClosedPointTo p)
  have hp : Spec.map φ ≫ Y.fromSpecResidueField y = p :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y p
  let _ : Algebra (Y.residueField y) L := φ.hom.toAlgebra
  let K := AlgebraicClosure (Y.residueField y)
  let ψ := IsAlgClosed.lift (R := Y.residueField y) (S := K) (M := L)
  let _ : Algebra K L := ψ.toRingHom.toAlgebra
  let t : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have ht : t ≫ geometricPoint Y y = p := by
    rw [geometricPoint, ← Category.assoc, ← Spec.map_comp, ← hp]
    congr 2
    ext x
    exact ψ.commutes x
  let i₀ := pullback.fst f (geometricPoint Y y)
  let s₀ := pullback.snd f (geometricPoint Y y)
  let c : F ⟶ pullback f (geometricPoint Y y) :=
    pullback.lift i (r ≫ t) (by rw [hsq.w, Category.assoc, ht])
  have hci : c ≫ i₀ = i := pullback.lift_fst _ _ _
  have hcs : c ≫ s₀ = r ≫ t := pullback.lift_snd _ _ _
  have hsq' : IsPullback c r s₀ t :=
    IsPullback.of_right (by rw [hci, ht]; exact hsq) hcs (IsPullback.of_hasPullback f _)
  have : GeometricallyConnected f := CohomologyAux.geometricallyConnected_of_isIso_app f hf
  have : ConnectedSpace ↥(pullback f (geometricPoint Y y)) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) (geometricPoint Y y) _ _
      (IsPullback.of_hasPullback f (geometricPoint Y y))
  have hequiv : (ExposeV.FEt.pullback c).IsEquivalence := by
    have := baseChangeAlgClosedStatement K L s₀
    have he : hsq'.isoPullback.hom ≫ pullback.fst s₀ t = c := hsq'.isoPullback_hom_fst
    have : (ExposeV.FEt.pullback (hsq'.isoPullback.hom ≫ pullback.fst s₀ t)).IsEquivalence :=
      ExposeV.FEt.isEquivalence_pullback_comp _ _
    exact Functor.isEquivalence_of_iso (MorphismProperty.Over.pullbackCongr he)
  have hca : (a ≫ c) ≫ i₀ = x := by rw [Category.assoc, hci, hx]
  subst hb
  have hcomp := piMap_comp c i₀ (t := a) rfl hca hci
  subst hca
  obtain ⟨hex, hsurj⟩ := homotopyExactSequence steinFactorizationEtaleStatement f hf y Ω (a ≫ c)
  rw [piMap_rfl]
  refine ⟨?_, hsurj⟩
  rw [← hex, ← hcomp, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
    (ExposeIX.bijective_piMap_of_isEquivalence c rfl).surjective, ← MonoidHom.range_eq_map,
    piMap_rfl]

/-- X.1.4 at any geometric point `p` with values in an algebraically closed field, for any cartesian
square. `Y` need not be connected. -/
theorem range_piMap_eq_ker_and_surjective [IsProper f] [IsSeparable f]
    [IsLocallyNoetherian Y] (hf : ∀ U : Y.Opens, IsIso (f.app U)) {L : Type u}
    [Field L] [IsAlgClosed L] {p : Spec (.of L) ⟶ Y} {F : Scheme.{u}} {i : F ⟶ X}
    {r : F ⟶ Spec (.of L)} (hsq : IsPullback i r f p) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {a : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {b : Spec (.of Ω) ⟶ Y} (hx : a ≫ i = x)
    (hb : x ≫ f = b) :
    (piMap i hx).range = (piMap f hb).ker ∧ Function.Surjective (piMap f hb) := by
  have : LocallyConnectedSpace Y := locallyConnectedSpace_of_isLocallyNoetherian Y
  let U : Y.Opens := ⟨connectedComponent (centre p), isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set Y) := isClosed_connectedComponent
  have : ConnectedSpace U := _root_.isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let V : X.Opens := f ⁻¹ᵁ U
  have hV : IsClosed (V : Set X) := hU.preimage f.continuous
  have hres := isPullback_morphismRestrict f U
  have : Flat (f ∣_ U) := MorphismProperty.of_isPullback hres.flip inferInstance
  have : GeometricallyReduced (f ∣_ U) := MorphismProperty.of_isPullback hres.flip inferInstance
  have : IsSeparable (f ∣_ U) := ⟨⟩
  have hf' (W : U.toScheme.Opens) : IsIso ((f ∣_ U).app W) := by
    have h := hf (U.ι ''ᵁ W)
    rw [morphismRestrict_app]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Functor.map_isIso _ _)
  have hpU : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [ExposeIX.apply_eq_centre]
    exact mem_connectedComponent
  let p' : Spec (.of L) ⟶ U := IsOpenImmersion.lift U.ι p hpU
  have hp' : p' ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  let i' : F ⟶ V := hres.lift (r ≫ p') i (by rw [Category.assoc, hp', hsq.w])
  have hi' : i' ≫ V.ι = i := hres.lift_snd _ _ _
  have hi'' : i' ≫ f ∣_ U = r ≫ p' := hres.lift_fst _ _ _
  have hsq' : IsPullback i' r (f ∣_ U) p' :=
    IsPullback.of_right (by rw [hi', hp']; exact hsq) hi'' hres.flip
  have hcomm (x' : Spec (.of Ω) ⟶ V) (b' : Spec (.of Ω) ⟶ U) (hx' : x' ≫ V.ι = x)
      (hb' : b' ≫ U.ι = b) (h : x' ≫ f ∣_ U = b') :
      (piMap f hb).comp (piMap V.ι hx') = (piMap U.ι hb').comp (piMap (f ∣_ U) h) := by
    rw [piMap_comp V.ι f hx' hb (k := V.ι ≫ f) rfl,
      piMap_comp (f ∣_ U) U.ι h hb' (k := V.ι ≫ f) (morphismRestrict_ι f U)]
  have hx' : (a ≫ i') ≫ V.ι = x := by rw [Category.assoc, hi', hx]
  have hb' : ((a ≫ i') ≫ f ∣_ U) ≫ U.ι = b := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hx', hb]
  obtain ⟨hex, hsurj⟩ := range_piMap_eq_ker_and_surjective_of_connectedSpace (f ∣_ U) hf' hsq'
    (Ω := Ω) (a := a) rfl rfl
  obtain ⟨hex', hsurj'⟩ := exact_of_range_eq_ker _ _ _ _ _ (hcomm _ _ hx' hb' rfl)
    (ExposeIX.bijective_piMap_ι V hV hx') (ExposeIX.bijective_piMap_ι U hU hb') hex hsurj
  exact ⟨by rw [← hex', piMap_comp i' V.ι rfl hx' hi'], hsurj'⟩

end Restrict

section Stein

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsSeparable f] [IsLocallyNoetherian Y]

instance isFinite_fromNormalization : IsFinite f.fromNormalization :=
  CohomologyAux.isFinite_fromNormalization f

instance etale_fromNormalization' : Etale f.fromNormalization :=
  etale_fromNormalization f

instance isProper_toNormalization : IsProper f.toNormalization := by
  have : IsProper (f.toNormalization ≫ f.fromNormalization) := by
    rw [f.toNormalization_fromNormalization]
    infer_instance
  exact IsProper.of_comp f.toNormalization f.fromNormalization

instance isLocallyNoetherian_normalization : IsLocallyNoetherian f.normalization :=
  LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization

/-- A morphism `g` to an étale `q : Y' ⟶ Y` with `q ∘ g` separable is separable: it is the composite
of its graph, which is étale, and a base change of `q ∘ g`. -/
instance isSeparable_toNormalization : IsSeparable f.toNormalization := by
  let Γ : X ⟶ pullback f f.fromNormalization :=
    pullback.lift (𝟙 X) f.toNormalization (by
      rw [Category.id_comp, f.toNormalization_fromNormalization])
  have hΓ : Γ ≫ pullback.fst f f.fromNormalization = 𝟙 X := pullback.lift_fst _ _ _
  have : Etale Γ := ExposeI.etale_of_section _ hΓ
  have : IsSeparable (Γ ≫ pullback.snd f f.fromNormalization) := isSeparable_comp _ Γ
  have h : Γ ≫ pullback.snd f f.fromNormalization = f.toNormalization := pullback.lift_snd _ _ _
  rwa [h] at this

instance geometricallyConnected_toNormalization : GeometricallyConnected f.toNormalization :=
  CohomologyAux.geometricallyConnected_of_isIso_app f.toNormalization
    (CohomologyAux.isIso_toNormalization_app f)

/-- X.1.6: the étale covering `Y'` of `Y` of the Stein factorization `X ⟶ Y' ⟶ Y`. -/
noncomputable abbrev steinCovering : FEt Y :=
  MorphismProperty.Over.mk ⊤ f.fromNormalization ⟨inferInstance, inferInstance⟩

variable {L : Type u} [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ Y)

/-- The geometric fibre of `Y'`, a finite étale scheme over `L`. -/
noncomputable abbrev steinFibre : Scheme.{u} := pullback f.fromNormalization p

/-- The map from the geometric fibre of `X` to the geometric fibre of `Y'`. -/
noncomputable def toSteinFibre : pullback f p ⟶ steinFibre f p :=
  pullback.lift (pullback.fst f p ≫ f.toNormalization) (pullback.snd f p) (by
    rw [Category.assoc, f.toNormalization_fromNormalization, pullback.condition])

omit [IsSeparable f] [IsLocallyNoetherian Y] [IsAlgClosed L] in
@[reassoc (attr := simp)]
lemma toSteinFibre_fst : toSteinFibre f p ≫ pullback.fst f.fromNormalization p =
    pullback.fst f p ≫ f.toNormalization :=
  pullback.lift_fst _ _ _

omit [IsSeparable f] [IsLocallyNoetherian Y] [IsAlgClosed L] in
@[reassoc (attr := simp)]
lemma toSteinFibre_snd : toSteinFibre f p ≫ pullback.snd f.fromNormalization p =
    pullback.snd f p :=
  pullback.lift_snd _ _ _

omit [IsSeparable f] [IsLocallyNoetherian Y] [IsAlgClosed L] in
lemma isPullback_toSteinFibre : IsPullback (pullback.fst f p) (toSteinFibre f p)
    f.toNormalization (pullback.fst f.fromNormalization p) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd f.fromNormalization p)
    (v₂₂ := f.fromNormalization) ?_ (toSteinFibre_fst f p).symm
    (IsPullback.of_hasPullback _ _)
  rw [toSteinFibre_snd, f.toNormalization_fromNormalization]
  exact IsPullback.of_hasPullback f p

instance discreteTopology_steinFibre : DiscreteTopology ↥(steinFibre f p) := by
  have := IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd f.fromNormalization p)
  exact IsLocallyArtinian.discreteTopology

/-- The section of `Y'_L` over `Spec L` through a point. -/
noncomputable def steinSection (e : steinFibre f p) : Spec (.of L) ⟶ steinFibre f p :=
  pointOfClosedPoint (pullback.snd f.fromNormalization p) e (isClosed_discrete _)

@[reassoc (attr := simp)]
lemma steinSection_snd (e : steinFibre f p) :
    steinSection f p e ≫ pullback.snd f.fromNormalization p = 𝟙 _ :=
  pointOfClosedPoint_comp _ _ _

lemma range_steinSection (e : steinFibre f p) : Set.range (steinSection f p e) = {e} := by
  ext e'
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨IsLocalRing.closedPoint L, ?_⟩⟩
  · rw [Set.mem_singleton_iff, ← hz]
    exact pointOfClosedPoint_apply _ _ _ _
  · rw [Set.mem_singleton_iff.mp h]
    exact pointOfClosedPoint_apply _ _ _ _

instance (e : steinFibre f p) : IsOpenImmersion (steinSection f p e) :=
  ExposeI.isOpenImmersion_of_section _ (steinSection_snd f p e)

instance (e : steinFibre f p) : IsClosedImmersion (steinSection f p e) :=
  ExposeI.isClosedImmersion_of_section _ (steinSection_snd f p e)

/-- A component of the geometric fibre `X̄`: the part that lies over the point `e` of `Y'_L`. -/
noncomputable abbrev fibreOver (e : steinFibre f p) : Scheme.{u} :=
  pullback f.toNormalization (steinSection f p e ≫ pullback.fst f.fromNormalization p)

/-- The inclusion of a component of the geometric fibre. -/
noncomputable def fibreOverι (e : steinFibre f p) : fibreOver f p e ⟶ pullback f p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    have h : pullback.fst f.toNormalization
        (steinSection f p e ≫ pullback.fst f.fromNormalization p) ≫ f.toNormalization ≫
          f.fromNormalization = pullback.snd f.toNormalization
        (steinSection f p e ≫ pullback.fst f.fromNormalization p) ≫ p := by
      rw [pullback.condition_assoc, Category.assoc, pullback.condition, steinSection_snd_assoc]
    rwa [f.toNormalization_fromNormalization] at h)

@[reassoc (attr := simp)]
lemma fibreOverι_fst (e : steinFibre f p) : fibreOverι f p e ≫ pullback.fst f p =
    pullback.fst _ _ :=
  pullback.lift_fst _ _ _

lemma isPullback_fibreOverι (e : steinFibre f p) : IsPullback (fibreOverι f p e)
    (pullback.snd _ _) (toSteinFibre f p) (steinSection f p e) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f p) (h₂₂ := pullback.fst _ _) ?_ ?_
    (isPullback_toSteinFibre f p)
  · rw [fibreOverι_fst]
    exact IsPullback.of_hasPullback _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, toSteinFibre_fst, fibreOverι_fst_assoc, pullback.condition,
        Category.assoc]
    · rw [Category.assoc, toSteinFibre_snd, Category.assoc, steinSection_snd, Category.comp_id]
      exact pullback.lift_snd _ _ _

instance (e : steinFibre f p) : IsOpenImmersion (fibreOverι f p e) :=
  MorphismProperty.of_isPullback (isPullback_fibreOverι f p e).flip
    (inferInstance : IsOpenImmersion (steinSection f p e))

instance (e : steinFibre f p) : IsClosedImmersion (fibreOverι f p e) :=
  MorphismProperty.of_isPullback (isPullback_fibreOverι f p e).flip
    (inferInstance : IsClosedImmersion (steinSection f p e))

instance (e : steinFibre f p) : ConnectedSpace (fibreOver f p e) :=
  GeometricallyConnected.geometrically_connectedSpace (f := f.toNormalization) _ _ _
    (IsPullback.of_hasPullback _ _)

lemma range_fibreOverι (e : steinFibre f p) :
    Set.range (fibreOverι f p e) = toSteinFibre f p ⁻¹' {e} := by
  have h := isPullback_fibreOverι f p e
  rw [← range_steinSection f p e, ← Scheme.Pullback.range_fst, ← h.isoPullback_hom_fst,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    h.isoPullback.hom.surjective.range_eq, Set.image_univ]

/-- The map `π₀(X̄) → Y'_L`. -/
noncomputable def componentMap : ConnectedComponents ↥(pullback f p) → steinFibre f p :=
  (toSteinFibre f p).continuous.connectedComponentsLift

omit [IsAlgClosed L] in
@[simp]
lemma componentMap_mk (x : ↥(pullback f p)) :
    componentMap f p (ConnectedComponents.mk x) = toSteinFibre f p x :=
  rfl

/-- The connected components of `X̄` are the fibres of `X̄ ⟶ Y'_L`. -/
lemma connectedComponents_mk_eq_iff {x₁ x₂ : ↥(pullback f p)} :
    (ConnectedComponents.mk x₁ = ConnectedComponents.mk x₂) ↔
      toSteinFibre f p x₁ = toSteinFibre f p x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact congrArg (componentMap f p) h
  · rw [ConnectedComponents.coe_eq_coe']
    have hc : _root_.IsPreconnected (toSteinFibre f p ⁻¹' {toSteinFibre f p x₂}) := by
      rw [← range_fibreOverι]
      exact isPreconnected_range (fibreOverι f p _).continuous
    exact hc.subset_connectedComponent (Set.mem_singleton _) h

/-- X.1.6: `π₀(X̄)` is in bijection with the points of `Y'_L`. -/
theorem bijective_componentMap : Function.Bijective (componentMap f p) := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    exact (connectedComponents_mk_eq_iff f p).mpr h
  · obtain ⟨z⟩ : Nonempty (fibreOver f p e) := inferInstance
    refine ⟨ConnectedComponents.mk (fibreOverι f p e z), ?_⟩
    have : fibreOverι f p e z ∈ toSteinFibre f p ⁻¹' {e} := by
      rw [← range_fibreOverι]
      exact Set.mem_range_self z
    exact this

end Stein

section Main

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsSeparable f] [IsLocallyNoetherian Y]
  {L : Type u} [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ Y) {Ω : Type u} [Field Ω]
  (a : Spec (.of Ω) ⟶ pullback f p)

/-- The morphism `Spec Ω ⟶ Y'` underlying a geometric point of `Y'` over `b`. -/
noncomputable def steinPt {b : Spec (.of Ω) ⟶ Y} (z : (FEt.fiber Ω b).obj (steinCovering f)) :
    Spec (.of Ω) ⟶ f.normalization :=
  ExposeV.FEt.fiberPoint Ω z

lemma steinPt_comp {b : Spec (.of Ω) ⟶ Y} (z : (FEt.fiber Ω b).obj (steinCovering f)) :
    steinPt f z ≫ f.fromNormalization = b :=
  ExposeV.FEt.fiberPoint_comp Ω z

lemma steinPt_injective {b : Spec (.of Ω) ⟶ Y} :
    Function.Injective (steinPt f (b := b)) := fun _ _ h ↦
  ExposeV.FEt.fiber_ext_point Ω h

lemma exists_steinPt_eq {b : Spec (.of Ω) ⟶ Y} (z : Spec (.of Ω) ⟶ f.normalization)
    (hz : z ≫ f.fromNormalization = b) :
    ∃ z' : (FEt.fiber Ω b).obj (steinCovering f), steinPt f z' = z :=
  ⟨fiberMk (steinCovering f) z hz, fiberPoint_fiberMk (steinCovering f) z hz⟩

/-- X.1.6: the geometric point of `Y'` that is the image of `a`. -/
noncomputable def steinPoint :
    (FEt.fiber Ω ((a ≫ pullback.fst f p) ≫ f)).obj (steinCovering f) :=
  fiberMk (steinCovering f) ((a ≫ pullback.fst f p) ≫ f.toNormalization)
    ((Category.assoc _ _ _).trans (congrArg _ f.toNormalization_fromNormalization))

omit [IsAlgClosed L] in
lemma steinPt_steinPoint : steinPt f (steinPoint f p a) =
    (a ≫ pullback.fst f p) ≫ f.toNormalization :=
  fiberPoint_fiberMk (steinCovering f) _ _

/-- A geometric point of `Y'` over `b`, as a point of `Y'_L` with values in `Ω`. -/
noncomputable def fibreLift
    (z : (FEt.fiber Ω ((a ≫ pullback.fst f p) ≫ f)).obj (steinCovering f)) :
    Spec (.of Ω) ⟶ steinFibre f p :=
  pullback.lift (steinPt f z) (a ≫ pullback.snd f p) (by
    rw [steinPt_comp, Category.assoc, Category.assoc, pullback.condition])

omit [IsAlgClosed L] in
lemma fibreLift_fst (z : (FEt.fiber Ω ((a ≫ pullback.fst f p) ≫ f)).obj (steinCovering f)) :
    fibreLift f p a z ≫ pullback.fst f.fromNormalization p = steinPt f z :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed L] in
lemma fibreLift_snd (z : (FEt.fiber Ω ((a ≫ pullback.fst f p) ≫ f)).obj (steinCovering f)) :
    fibreLift f p a z ≫ pullback.snd f.fromNormalization p = a ≫ pullback.snd f p :=
  pullback.lift_snd _ _ _

/-- X.1.6: the point of `Y'_L` under a geometric point of `Y'` over `b`. -/
noncomputable def componentPoint
    (z : (FEt.fiber Ω ((a ≫ pullback.fst f p) ≫ f)).obj (steinCovering f)) : steinFibre f p :=
  centre (fibreLift f p a z)

omit [IsAlgClosed L] in
lemma fibreLift_steinPoint : fibreLift f p a (steinPoint f p a) = a ≫ toSteinFibre f p := by
  apply pullback.hom_ext
  · rw [fibreLift_fst, steinPt_steinPoint, Category.assoc, Category.assoc, toSteinFibre_fst]
  · rw [fibreLift_snd, Category.assoc, toSteinFibre_snd]

omit [IsAlgClosed L] in
lemma componentPoint_steinPoint :
    componentPoint f p a (steinPoint f p a) = toSteinFibre f p (centre a) := by
  rw [componentPoint, fibreLift_steinPoint, centre_comp]

/-- X.1.6: the geometric points of `Y'` over `b` are the points of `Y'_L`, that is, the connected
components of `X̄`. -/
theorem bijective_componentPoint : Function.Bijective (componentPoint f p a) := by
  constructor
  · intro z₁ z₂ h
    have key (z : (FEt.fiber Ω ((a ≫ pullback.fst f p) ≫ f)).obj (steinCovering f)) :
        fibreLift f p a z =
          (a ≫ pullback.snd f p) ≫ steinSection f p (componentPoint f p a z) := by
      have hr : Set.range (fibreLift f p a z) ⊆
          Set.range (steinSection f p (componentPoint f p a z)) := by
        rw [range_steinSection]
        rintro _ ⟨x, rfl⟩
        exact ExposeIX.apply_eq_centre _ _
      have hfac := IsOpenImmersion.lift_fac (steinSection f p (componentPoint f p a z))
        (fibreLift f p a z) hr
      rw [← fibreLift_snd f p a z, ← hfac, Category.assoc _ _ (pullback.snd _ _), steinSection_snd,
        Category.comp_id]
    apply steinPt_injective f
    rw [← fibreLift_fst, ← fibreLift_fst, key z₁, key z₂, h]
  · intro e
    have hw : ((a ≫ pullback.snd f p) ≫ steinSection f p e ≫ pullback.fst _ _) ≫
        f.fromNormalization = (a ≫ pullback.fst f p) ≫ f := by
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
        steinSection_snd_assoc, Category.assoc, pullback.condition]
    obtain ⟨z, hz⟩ := exists_steinPt_eq f _ hw
    refine ⟨z, ?_⟩
    have h : fibreLift f p a z = (a ≫ pullback.snd f p) ≫ steinSection f p e := by
      apply pullback.hom_ext
      · rw [fibreLift_fst, hz, Category.assoc, Category.assoc, Category.assoc]
      · rw [fibreLift_snd, Category.assoc, Category.assoc, steinSection_snd, Category.comp_id]
    rw [componentPoint, h, centre_comp]
    exact pointOfClosedPoint_apply _ _ _ _

/-- **X.1.6**: the map `π₁(Y, b) → π₀(X̄)`. It sends `σ` to the component of `X̄` that corresponds
to the geometric point `σ b'` of `Y'`, where `b'` is the image of `a` in `Y'`. -/
noncomputable def boundary (σ : etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f)) :
    ConnectedComponents ↥(pullback f p) :=
  (Equiv.ofBijective _ (bijective_componentMap f p)).symm
    (componentPoint f p a (σ • steinPoint f p a))

lemma componentMap_boundary (σ : etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f)) :
    componentMap f p (boundary f p a σ) = componentPoint f p a (σ • steinPoint f p a) :=
  (Equiv.ofBijective _ (bijective_componentMap f p)).apply_symm_apply _

lemma boundary_one : boundary f p a 1 = ConnectedComponents.mk (centre a) := by
  apply (bijective_componentMap f p).1
  rw [componentMap_boundary, one_smul, componentMap_mk, componentPoint_steinPoint]

omit [IsAlgClosed L] in
/-- X.1.6: `π₁(Y', b') → π₁(Y, b)` is injective, with image the stabilizer of `b'`. -/
lemma injective_piMap_fromNormalization_and_range :
    Function.Injective (piMap f.fromNormalization (t := (a ≫ pullback.fst f p) ≫ f.toNormalization)
        (s := (a ≫ pullback.fst f p) ≫ f)
        (by rw [Category.assoc, f.toNormalization_fromNormalization])) ∧
      (piMap f.fromNormalization (t := (a ≫ pullback.fst f p) ≫ f.toNormalization)
        (s := (a ≫ pullback.fst f p) ≫ f)
        (by rw [Category.assoc, f.toNormalization_fromNormalization])).range =
        MulAction.stabilizer (etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f))
          (steinPoint f p a) :=
  ExposeIX.injective_piMap_and_range_eq_stabilizer f.fromNormalization
    ⟨inferInstance, inferInstance⟩
    _ (steinPoint f p a) (steinPt_steinPoint f p a)

variable [IsSepClosed Ω]

/-- X.1.4 for `X ⟶ Y'`. -/
lemma range_piMap_fst_eq_ker_toNormalization :
    (etaleFundamentalGroup.map Ω (pullback.fst f p) a).range =
        (piMap f.toNormalization (t := a ≫ pullback.fst f p) rfl).ker ∧
      Function.Surjective (piMap f.toNormalization (t := a ≫ pullback.fst f p) rfl) := by
  let e := toSteinFibre f p (centre a)
  have hr : Set.range a ⊆ Set.range (fibreOverι f p e) := by
    rw [range_fibreOverι]
    rintro _ ⟨x, rfl⟩
    rw [ExposeIX.apply_eq_centre]
    exact Set.mem_singleton _
  let a' : Spec (.of Ω) ⟶ fibreOver f p e := IsOpenImmersion.lift (fibreOverι f p e) a hr
  have ha' : a' ≫ fibreOverι f p e = a := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨hex, hsurj⟩ := range_piMap_eq_ker_and_surjective f.toNormalization
    (CohomologyAux.isIso_toNormalization_app f)
    (IsPullback.of_hasPullback f.toNormalization
      (steinSection f p e ≫ pullback.fst f.fromNormalization p))
    (a := a') (x := a ≫ pullback.fst f p)
    (by rw [← fibreOverι_fst, ← Category.assoc, ha']) rfl
  refine ⟨?_, hsurj⟩
  rw [← hex, ← piMap_comp (fibreOverι f p e) (pullback.fst f p) ha' rfl (fibreOverι_fst f p e),
    MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
      (ExposeIX.bijective_piMap_of_isOpenImmersion (fibreOverι f p e) ha').surjective,
    ← MonoidHom.range_eq_map, piMap_rfl]

omit [IsSeparable f] [IsLocallyNoetherian Y] [IsAlgClosed L] [IsSepClosed Ω] in
lemma piMap_fromNormalization_piMap_toNormalization
    (σ : etaleFundamentalGroup Ω (a ≫ pullback.fst f p)) :
    piMap f.fromNormalization (t := (a ≫ pullback.fst f p) ≫ f.toNormalization)
        (s := (a ≫ pullback.fst f p) ≫ f)
        (by rw [Category.assoc, f.toNormalization_fromNormalization])
        (piMap f.toNormalization rfl σ) =
      etaleFundamentalGroup.map Ω f (a ≫ pullback.fst f p) σ := by
  rw [piMap_comp_apply f.toNormalization f.fromNormalization rfl _
    f.toNormalization_fromNormalization, piMap_rfl]

/-- **X.1.6**, exactness at `π₁(X)`: for `f : X ⟶ Y` proper and separable, `Y` locally noetherian,
the image of `π₁(X̄, a) → π₁(X, x)` is the kernel of `π₁(X, x) → π₁(Y, b)`. Here `X̄` is the fibre
of `f` at any geometric point `p` of `Y` with values in an algebraically closed field. SGA takes
`p = Spec κ(y)ᵃˡᵍ` (`geometricPoint Y y`). `X` and `Y` need not be connected. -/
theorem range_map_fst_eq_ker_map :
    (etaleFundamentalGroup.map Ω (pullback.fst f p) a).range =
      (etaleFundamentalGroup.map Ω f (a ≫ pullback.fst f p)).ker := by
  rw [(range_piMap_fst_eq_ker_toNormalization f p a).1]
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← piMap_fromNormalization_piMap_toNormalization,
    map_eq_one_iff _ (injective_piMap_fromNormalization_and_range f p a).1]

/-- X.1.6: the image of `π₁(X, x) → π₁(Y, b)` is the stabilizer of the point `b'` of `Y'`. -/
theorem range_map_eq_stabilizer_steinPoint :
    (etaleFundamentalGroup.map Ω f (a ≫ pullback.fst f p)).range =
      MulAction.stabilizer (etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f))
        (steinPoint f p a) := by
  rw [← (injective_piMap_fromNormalization_and_range f p a).2]
  ext τ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨_, piMap_fromNormalization_piMap_toNormalization f p a σ⟩
  · rintro ⟨τ', rfl⟩
    obtain ⟨σ, rfl⟩ := (range_piMap_fst_eq_ker_toNormalization f p a).2 τ'
    exact ⟨σ, (piMap_fromNormalization_piMap_toNormalization f p a σ).symm⟩

/-- **X.1.6**, exactness at `π₁(Y)`, in the strong form: two elements of `π₁(Y, b)` have the same
image in `π₀(X̄)` if and only if they differ by an element of the image of `π₁(X, x)`. -/
theorem boundary_eq_boundary_iff
    {σ τ : etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f)} :
    boundary f p a σ = boundary f p a τ ↔
      τ⁻¹ * σ ∈ (etaleFundamentalGroup.map Ω f (a ≫ pullback.fst f p)).range := by
  rw [range_map_eq_stabilizer_steinPoint, MulAction.mem_stabilizer_iff, mul_smul,
    inv_smul_eq_iff, ← (bijective_componentPoint f p a).1.eq_iff, ← componentMap_boundary,
    ← componentMap_boundary, (bijective_componentMap f p).1.eq_iff]

/-- **X.1.6**, exactness at `π₁(Y)`: an element of `π₁(Y, b)` goes to the component of `a` in
`π₀(X̄)` if and only if it comes from `π₁(X, x)`. -/
theorem boundary_eq_iff {σ : etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f)} :
    boundary f p a σ = ConnectedComponents.mk (centre a) ↔
      σ ∈ (etaleFundamentalGroup.map Ω f (a ≫ pullback.fst f p)).range := by
  rw [← boundary_one, boundary_eq_boundary_iff, inv_one, one_mul]

omit [IsSeparable f] in
/-- The connected components of `X` are the inverse images of those of `Y'`. -/
lemma mk_toNormalization_eq_iff (x₁ x₂ : X) :
    (ConnectedComponents.mk (f.toNormalization x₁) : ConnectedComponents f.normalization) =
        ConnectedComponents.mk (f.toNormalization x₂) ↔
      (ConnectedComponents.mk x₁ : ConnectedComponents X) = ConnectedComponents.mk x₂ := by
  have hq : Topology.IsCoinducing f.toNormalization :=
    (f.toNormalization.isClosedMap.isQuotientMap f.toNormalization.continuous
      f.toNormalization.surjective).isCoinducing
  have hfib (y : f.normalization) : _root_.IsConnected (f.toNormalization ⁻¹' {y}) :=
    f.toNormalization.isConnected_preimage_singleton y
  rw [ConnectedComponents.coe_eq_coe', ConnectedComponents.coe_eq_coe',
    ← hq.preimage_connectedComponent hfib x₂]
  rfl

/-- **X.1.6**, exactness at `π₀(X̄)`: a component of `X̄` comes from `π₁(Y, b)` if and only if it
lies in the same connected component of `X` as `a`. -/
theorem mem_range_boundary_iff (c : ConnectedComponents ↥(pullback f p)) :
    c ∈ Set.range (boundary f p a) ↔ (pullback.fst f p).continuous.connectedComponentsMap c =
      ConnectedComponents.mk (centre (a ≫ pullback.fst f p)) := by
  have : LocallyConnectedSpace ((𝟭 Scheme.{u}).obj (steinCovering f).left) :=
    locallyConnectedSpace_of_isLocallyNoetherian f.normalization
  have : LocallyConnectedSpace (steinCovering f).left :=
    locallyConnectedSpace_of_isLocallyNoetherian f.normalization
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨z, hz⟩ := (bijective_componentPoint f p a).2 (toSteinFibre f p x)
  have hz' : centre (steinPt f z) = f.toNormalization (pullback.fst f p x) := by
    rw [← fibreLift_fst f p a z, centre_comp]
    change pullback.fst f.fromNormalization p (componentPoint f p a z) = _
    rw [hz, ← Scheme.Hom.comp_apply, toSteinFibre_fst, Scheme.Hom.comp_apply]
  have h₁ : ConnectedComponents.mk x ∈ Set.range (boundary f p a) ↔
      ∃ σ : etaleFundamentalGroup Ω ((a ≫ pullback.fst f p) ≫ f), σ • steinPoint f p a = z := by
    refine exists_congr fun σ ↦ ?_
    rw [← (bijective_componentMap f p).1.eq_iff, componentMap_boundary, componentMap_mk, ← hz,
      (bijective_componentPoint f p a).1.eq_iff]
  have h₂ := ExposeIX.exists_smul_eq_iff (steinCovering f) (steinPoint f p a) z
  have h₃ : (ConnectedComponents.mk (centre (steinPt f (steinPoint f p a))) :
      ConnectedComponents f.normalization) = ConnectedComponents.mk (centre (steinPt f z)) ↔
      (ConnectedComponents.mk (f.toNormalization (centre (a ≫ pullback.fst f p))) :
        ConnectedComponents f.normalization) =
          ConnectedComponents.mk (f.toNormalization (pullback.fst f p x)) := by
    rw [steinPt_steinPoint, hz', centre_comp]
  exact (h₁.trans (h₂.trans h₃)).trans ((mk_toNormalization_eq_iff f _ _).trans eq_comm)

omit [IsSeparable f] [IsSepClosed Ω] [IsAlgClosed L] in
/-- **X.1.6**, exactness at `π₀(X)`: a component of `X` comes from a component of `X̄` if and only
if it lies over the component of `Y` that contains the point of `p`. -/
theorem mem_range_componentsMap_iff [Flat f] (c : ConnectedComponents X) :
    c ∈ Set.range (pullback.fst f p).continuous.connectedComponentsMap ↔
      f.continuous.connectedComponentsMap c = ConnectedComponents.mk (centre p) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_isLocallyNoetherian X
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (f (pullback.fst f p x)) = _
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      ExposeIX.apply_eq_centre]
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    intro h
    have h' : (ConnectedComponents.mk (f x) : ConnectedComponents Y) =
      ConnectedComponents.mk (centre p) := h
    -- the image of the component of `x` is open and closed
    have hcl : IsClopen (f '' connectedComponent x) :=
      ⟨f.isClosedMap _ isClosed_connectedComponent, f.isOpenMap _ isOpen_connectedComponent⟩
    have hsub : connectedComponent (f x) ⊆ f '' connectedComponent x :=
      hcl.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩
    have hp : centre p ∈ connectedComponent (f x) := by
      rw [← ConnectedComponents.coe_eq_coe']
      exact h'.symm
    obtain ⟨x', hx', hfx'⟩ := hsub hp
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x'
      (IsLocalRing.closedPoint L) hfx'
    refine ⟨ConnectedComponents.mk w, ?_⟩
    change ConnectedComponents.mk (pullback.fst f p w) = _
    rw [hw, ConnectedComponents.coe_eq_coe']
    exact hx'

omit [IsProper f] [IsSeparable f] [IsLocallyNoetherian Y] in
/-- **X.1.6**, end of the sequence: if `f` is surjective, so is `π₀(X) → π₀(Y)`. -/
theorem surjective_connectedComponentsMap [Surjective f] :
    Function.Surjective f.continuous.connectedComponentsMap := by
  intro c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨ConnectedComponents.mk x, rfl⟩

end Main

end SGA.SGA1.ExposeX
