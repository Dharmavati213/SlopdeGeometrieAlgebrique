/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.SteinFactorizationLocalIso

/-!
# SGA 1, IX.6.5: necessity

Theorem IX.6.5: let `f : X ⟶ S` be proper, surjective, of finite presentation, with geometrically
connected fibres, `p : X' ⟶ X` proper of finite presentation, `s ∈ S` and `F'₁` a connected
component of the fibre `X'_s`. There exist an open neighbourhood `X'₁` of `F'₁`, an étale
`S`-scheme `S'₁` and an `X`-isomorphism `X'₁ ≅ S'₁ ×_S X` if and only if `X'` is étale over `X` at
the points of `F'₁` and `F'₁` is a geometrically trivial covering of `X_s`.

This file proves the necessity ("trivial" in SGA), `localProperDescent_necessity`: the direction
`⇒` of `LocalProperDescentStatement`. It only uses that `f` has geometrically connected fibres:
`S'₁` may be replaced by an affine open neighbourhood `T°` of the image of `F'₁` whose fibre at `s`
is one point; the fibre of `T° ×_S X` at `s` is `T°_s ×_{κ(s)} X_s`, with `T°_s` the spectrum of a
finite separable extension of `κ(s)`; it is connected, open in `X'_s`, and contains `F'₁`.

The sufficiency is reduced to IX.6.6 in `SGA.SGA1.ExposeIX.SteinFactorizationLocalIso`, and
proved there over a complete local base; `localProperDescent_iff_of_completeLocal` is the
resulting equivalence in that case.

Consequences:

* `localProperDescentStatement_of_sufficiency`: IX.6.5 follows from its sufficiency;
* `steinFactorizationLocalIso_necessity`, `steinFactorizationLocalIsoStatement_of_sufficiency`:
  the necessity in IX.6.6, and IX.6.6 from its sufficiency (with
  `geometricallyConnected_of_isIso_app`: `f_* 𝒪_X = 𝒪_S` implies geometrically connected fibres).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section Field

/-- A scheme with at most one point is affine. -/
lemma isAffine_of_subsingleton (Z : Scheme.{u}) [Subsingleton Z] : IsAffine Z := by
  by_cases hZ : IsEmpty Z
  · infer_instance
  · obtain ⟨z⟩ := not_isEmpty_iff.mp hZ
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    have hVtop : V = ⊤ := eq_top_iff.mpr fun w _ ↦ Subsingleton.elim z w ▸ hzV
    subst hVtop
    have : IsAffine (⊤ : Z.Opens).toScheme := hV
    exact .of_isIso (Scheme.topIso Z).inv

/-- For an affine scheme étale over a field `K`, the ring of global sections is a finite
`K`-algebra. -/
lemma finite_appTop_of_etale_of_isAffine {K : Type u} [Field K] {Z : Scheme.{u}} [IsAffine Z]
    (z : Z ⟶ Spec (.of K)) [Etale z] : (z.appTop).hom.Finite := by
  have : IsLocallyArtinian (Spec (CommRingCat.of K)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have h : (z.appTop).hom.QuasiFinite :=
    HasRingHomProperty.appTop (P := @LocallyQuasiFinite) z inferInstance
  algebraize [(z.appTop).hom]
  exact Module.Finite.of_quasiFinite

set_option backward.isDefEq.respectTransparency false in
/-- An affine scheme étale over a field is finite over it. -/
lemma isFinite_of_etale_of_isAffine {K : Type u} [Field K] {Z : Scheme.{u}} [IsAffine Z]
    (z : Z ⟶ Spec (.of K)) [Etale z] : IsFinite z :=
  (HasAffineProperty.iff_of_isAffine (P := @AlgebraicGeometry.IsFinite)).mpr
    ⟨inferInstance, finite_appTop_of_etale_of_isAffine z⟩

end Field

section Topology

/-- A preconnected subset of a set whose subspace topology is discrete is a subsingleton. -/
lemma subsingleton_of_isPreconnected_of_discreteTopology {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hA : _root_.IsPreconnected A) (hAB : A ⊆ B) [DiscreteTopology B] :
    A.Subsingleton := by
  rw [← Set.inter_eq_left.mpr hAB, Set.inter_comm, ← Subtype.image_preimage_coe] at hA ⊢
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image.mp hA).subsingleton.image _

end Topology

section Pullback

variable {X T S K : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- For `t : T ⟶ S`, `f : X ⟶ S` and `g : K ⟶ S`, the base change of `T ×_S X` along `g` is
`(T ×_S K) ×_K (X ×_S K)`, compatibly with the projections to `T ×_S X` and to `X ×_S K`. -/
lemma exists_iso_pullback_pullback (t : T ⟶ S) (f : X ⟶ S) (g : K ⟶ S) :
    ∃ ψ : pullback (pullback.snd t g) (pullback.snd f g) ≅ pullback (pullback.snd t f ≫ f) g,
      ψ.hom ≫ pullback.fst (pullback.snd t f ≫ f) g ≫ pullback.snd t f =
        pullback.snd (pullback.snd t g) (pullback.snd f g) ≫ pullback.fst f g ∧
      ψ.hom ≫ pullback.snd (pullback.snd t f ≫ f) g =
        pullback.snd (pullback.snd t g) (pullback.snd f g) ≫ pullback.snd f g := by
  let a := pullback.fst (pullback.snd t g) (pullback.snd f g)
  let b := pullback.snd (pullback.snd t g) (pullback.snd f g)
  have hab : a ≫ pullback.snd t g = b ≫ pullback.snd f g := pullback.condition
  have hm : (a ≫ pullback.fst t g) ≫ t = (b ≫ pullback.fst f g) ≫ f := by
    rw [Category.assoc, pullback.condition, reassoc_of% hab, Category.assoc, pullback.condition]
  let m : pullback (pullback.snd t g) (pullback.snd f g) ⟶ pullback t f :=
    pullback.lift (a ≫ pullback.fst t g) (b ≫ pullback.fst f g) hm
  have hm₁ : m ≫ pullback.fst t f = a ≫ pullback.fst t g := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd t f = b ≫ pullback.fst f g := pullback.lift_snd _ _ _
  -- `P = X_K ×_S T`
  have hA : IsPullback b (a ≫ pullback.fst t g) (pullback.snd f g ≫ g) t :=
    (IsPullback.of_hasPullback (pullback.snd t g) (pullback.snd f g)).flip.paste_vert
      (IsPullback.of_hasPullback t g).flip
  have hA' : IsPullback b (m ≫ pullback.fst t f) (pullback.fst f g ≫ f) t := by
    rw [hm₁, pullback.condition]
    exact hA
  -- `P = X_K ×_X (T ×_S X)`
  have hB : IsPullback b m (pullback.fst f g) (pullback.snd t f) :=
    IsPullback.of_bot hA' hm₂.symm (IsPullback.of_hasPullback t f).flip
  have hC : IsPullback (b ≫ pullback.snd f g) m g (pullback.snd t f ≫ f) :=
    hB.paste_horiz (IsPullback.of_hasPullback f g).flip
  refine ⟨hC.flip.isoPullback, ?_, hC.flip.isoPullback_hom_snd⟩
  rw [← Category.assoc, hC.flip.isoPullback_hom_fst, hm₂]

variable (s : S)

set_option backward.isDefEq.respectTransparency false in
/-- For `t : T ⟶ S` and `f : X ⟶ S`, the fibre of `T ×_S X` at `s` is `T_s ×_{κ(s)} X_s`, as a
scheme over the fibre `X_s`. -/
lemma exists_iso_fiber_pullback_snd (t : T ⟶ S) (f : X ⟶ S) :
    ∃ ψ : pullback (t.fiberToSpecResidueField s) (f.fiberToSpecResidueField s) ≅
        (pullback.snd t f ≫ f).fiber s,
      ψ.hom ≫ fiberMap (pullback.snd t f) f s =
        pullback.snd (t.fiberToSpecResidueField s) (f.fiberToSpecResidueField s) := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_iso_pullback_pullback t f (S.fromSpecResidueField s)
  refine ⟨ψ, pullback.hom_ext ?_ ?_⟩
  · have h₁ : fiberMap (pullback.snd t f) f s ≫ pullback.fst f (S.fromSpecResidueField s) =
        pullback.fst (pullback.snd t f ≫ f) (S.fromSpecResidueField s) ≫ pullback.snd t f :=
      pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (ψ.hom ≫ ·) h₁).trans hψ₁)
  · have h₁ : fiberMap (pullback.snd t f) f s ≫ pullback.snd f (S.fromSpecResidueField s) =
        pullback.snd (pullback.snd t f ≫ f) (S.fromSpecResidueField s) :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).trans ((congrArg (ψ.hom ≫ ·) h₁).trans hψ₂)

set_option backward.isDefEq.respectTransparency false in
/-- The base change `T° ×_S X ⟶ T ×_S X` of an open immersion `ι : T° ⟶ T` is an open immersion
with range the inverse image of `T°`. -/
lemma range_pullback_map_of_isOpenImmersion {T' : Scheme.{u}} (t : T ⟶ S) (f : X ⟶ S)
    (ι : T' ⟶ T) [IsOpenImmersion ι] :
    Set.range (pullback.map (ι ≫ t) f t f ι (𝟙 X) (𝟙 S) (by simp) (by simp)) =
      pullback.fst t f ⁻¹' Set.range ι := by
  let m := pullback.map (ι ≫ t) f t f ι (𝟙 X) (𝟙 S) (by simp) (by simp)
  have hm₁ : m ≫ pullback.fst t f = pullback.fst (ι ≫ t) f ≫ ι := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd t f = pullback.snd (ι ≫ t) f := by simp [m]
  have hbig : IsPullback (m ≫ pullback.snd t f) (pullback.fst (ι ≫ t) f) f (ι ≫ t) := by
    rw [hm₂]
    exact (IsPullback.of_hasPullback (ι ≫ t) f).flip
  have hpb : IsPullback m (pullback.fst (ι ≫ t) f) (pullback.fst t f) ι :=
    IsPullback.of_right hbig hm₁ (IsPullback.of_hasPullback t f).flip
  have hsurj : Function.Surjective hpb.isoPullback.hom :=
    (Scheme.homeoOfIso hpb.isoPullback).surjective
  change Set.range m = _
  rw [← Scheme.Pullback.range_fst, ← hpb.isoPullback_hom_fst, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ]

end Pullback

section Necessity

variable {X X' S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- **IX.6.5, necessity** (the direction `⇒` of `LocalProperDescentStatement`). Let `f : X ⟶ S`
have geometrically connected fibres, `p : X' ⟶ X`, `s ∈ S` and `F'₁` the connected component of a
point `x'` in the fibre `X'_s`. If an open neighbourhood `X'₁` of `F'₁` in `X'` is `X`-isomorphic
to `S'₁ ×_S X` for an étale `S`-scheme `S'₁`, then `X'` is étale over `X` at the points of `F'₁`,
and `F'₁` is a geometrically trivial covering of `X_s`: it is the underlying set of an open
subscheme `W` of `X'_s` which is finite étale and geometrically trivial over `X_s`. The other
hypotheses of IX.6.5 (`f` and `p` proper of finite presentation, `f` surjective) are not used. -/
theorem localProperDescent_necessity (f : X ⟶ S) (p : X' ⟶ X) [GeometricallyConnected f] (s : S)
    (x' : X') (hx' : (p ≫ f) x' = s) (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S)
    (e : (U : Scheme.{u}) ≅ pullback t f)
    (hU : connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U) [Etale t]
    (he : e.hom ≫ pullback.snd t f = U.ι ≫ p) :
    (∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
        ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
      ∃ (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s)),
        (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ∧
        IsGeometricallyTrivial (f.fiberToSpecResidueField s)
          (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW) := by
  have hUp : Etale (U.ι ≫ p) := by rw [← he]; infer_instance
  refine ⟨fun y hy ↦ ⟨U, hU hy, hUp⟩, ?_⟩
  have hxs : x' ∈ (p ≫ f) ⁻¹' {s} := hx'
  have hxC : x' ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' := mem_connectedComponentIn hxs
  -- the morphism `r : X'₁ ⟶ S'₁`
  let r : (U : Scheme.{u}) ⟶ T := e.hom ≫ pullback.fst t f
  have hr : r ≫ t = U.ι ≫ p ≫ f := by
    rw [Category.assoc, pullback.condition, reassoc_of% he]
  let τ₀ : T := r ⟨x', hU hxC⟩
  have hτ₀ : t τ₀ = s := by
    rw [← hx', ← Scheme.Hom.comp_apply, hr]
    rfl
  -- an affine open `T°` of `S'₁` meeting the fibre at `s` in the point `τ₀` only
  have : DiscreteTopology (t ⁻¹' {s}) := by
    have : DiscreteTopology (t.fiber s) := inferInstance
    exact (t.fiberHomeo s).symm.isEmbedding.discreteTopology
  obtain ⟨O, hO, hOτ⟩ : ∃ O : Set T, IsOpen O ∧ O ∩ t ⁻¹' {s} = {τ₀} := by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp
      (isOpen_discrete ({⟨τ₀, hτ₀⟩} : Set (t ⁻¹' {s})))
    refine ⟨O, hO, Set.ext fun τ ↦ ⟨fun ⟨hτO, hτs⟩ ↦ ?_, fun hτ ↦ ?_⟩⟩
    · have : (⟨τ, hτs⟩ : t ⁻¹' {s}) ∈ Subtype.val ⁻¹' O := hτO
      rw [hOe] at this
      exact congrArg Subtype.val this
    · rw [Set.mem_singleton_iff] at hτ
      subst hτ
      have : (⟨τ₀, hτ₀⟩ : t ⁻¹' {s}) ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
      exact ⟨this, hτ₀⟩
  obtain ⟨T₀, hT₀, hτT₀, hT₀O⟩ : ∃ T₀ : T.Opens, IsAffineOpen T₀ ∧ τ₀ ∈ T₀ ∧
      T₀ ≤ (⟨O, hO⟩ : T.Opens) := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    T.isBasis_affineOpens (show τ₀ ∈ (⟨O, hO⟩ : T.Opens) from
      (hOτ ▸ Set.mem_singleton τ₀ : τ₀ ∈ O ∩ t ⁻¹' {s}).1)
  have hT₀s : ∀ τ : T, τ ∈ T₀ → t τ = s → τ = τ₀ := fun τ hτ hτs ↦ by
    have : τ ∈ O ∩ t ⁻¹' {s} := ⟨hT₀O hτ, hτs⟩
    rwa [hOτ] at this
  have : IsAffine T₀.toScheme := hT₀
  -- the open immersion `T° ×_S X ⟶ X'`
  let j := pullback.map (T₀.ι ≫ t) f t f T₀.ι (𝟙 X) (𝟙 S) (by simp) (by simp)
  have hj₂ : j ≫ pullback.snd t f = pullback.snd (T₀.ι ≫ t) f := by simp [j]
  let ι₀ : pullback (T₀.ι ≫ t) f ⟶ X' := j ≫ e.inv ≫ U.ι
  have hq : pullback.snd (T₀.ι ≫ t) f = ι₀ ≫ p := by
    rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc, hj₂]
  have hrange : ∀ u : (U : Scheme.{u}), r u ∈ T₀ → U.ι u ∈ Set.range ι₀ := by
    intro u hu
    have : e.hom u ∈ Set.range j := by
      rw [range_pullback_map_of_isOpenImmersion, Scheme.Opens.range_ι]
      exact hu
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_⟩
    have hinv : e.inv (e.hom u) = u := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [show ι₀ z = U.ι (e.inv (j z)) from rfl, hz, hinv]
  -- the open subscheme `W` of the fibre `X'_s`
  let W : ((p ≫ f).fiber s).Opens := (p ≫ f).fiberι s ⁻¹ᵁ ι₀.opensRange
  obtain ⟨φ, hφ⟩ := exists_iso_fiber_of_isOpenImmersion f p ι₀ (pullback.snd (T₀.ι ≫ t) f) hq s
    W rfl
  obtain ⟨ψ, hψ⟩ := exists_iso_fiber_pullback_snd s (T₀.ι ≫ t) f
  have hχ : (ψ ≪≫ φ).hom ≫ W.ι ≫ fiberMap p f s =
      pullback.snd ((T₀.ι ≫ t).fiberToSpecResidueField s) (f.fiberToSpecResidueField s) := by
    rw [Iso.trans_hom, Category.assoc, hφ, hψ]
  have hsub : Subsingleton ((T₀.ι ≫ t).fiber s) := by
    refine ⟨fun a b ↦ ((T₀.ι ≫ t).fiberι s).isEmbedding.injective (T₀.ι.isEmbedding.injective ?_)⟩
    have h₁ : ∀ c : (T₀.ι ≫ t).fiber s, T₀.ι ((T₀.ι ≫ t).fiberι s c) = τ₀ := fun c ↦ by
      refine hT₀s _ ((T₀.ι ≫ t).fiberι s c).2 ?_
      have := (T₀.ι ≫ t).range_fiberι s ▸ Set.mem_range_self c
      exact this
    rw [h₁ a, h₁ b]
  have : IsAffine ((T₀.ι ≫ t).fiber s) := isAffine_of_subsingleton _
  have : IsFinite ((T₀.ι ≫ t).fiberToSpecResidueField s) :=
    isFinite_of_etale_of_isAffine ((T₀.ι ≫ t).fiberToSpecResidueField s)
  have hL : FEt ((T₀.ι ≫ t).fiberToSpecResidueField s) := ⟨inferInstance, inferInstance⟩
  have hsnd : FEt (pullback.snd ((T₀.ι ≫ t).fiberToSpecResidueField s)
      (f.fiberToSpecResidueField s)) := MorphismProperty.pullback_snd _ _ hL
  have hW : FEt (W.ι ≫ fiberMap p f s) := by
    rw [← hχ] at hsnd
    exact (MorphismProperty.cancel_left_of_respectsIso FEt _ _).mp hsnd
  refine ⟨W, hW, ?_, MorphismProperty.Over.mk ⊤ _ hL,
    ⟨MorphismProperty.Over.isoMk (ψ ≪≫ φ) hχ⟩⟩
  -- the underlying set of `W` is the connected component
  have himage : (p ≫ f).fiberι s '' W = Set.range ι₀ ∩ (p ≫ f) ⁻¹' {s} := by
    change (p ≫ f).fiberι s '' ((p ≫ f).fiberι s ⁻¹' Set.range ι₀) = _
    rw [Set.image_preimage_eq_inter_range, (p ≫ f).range_fiberι s]
  rw [himage]
  refine Set.Subset.antisymm ?_ fun y hy ↦ ⟨?_, connectedComponentIn_subset _ _ hy⟩
  · -- `T°_s ×_{κ(s)} X_s` is connected
    have hpre : PreconnectedSpace (pullback ((T₀.ι ≫ t).fiberToSpecResidueField s)
        (f.fiberToSpecResidueField s) : Scheme.{u}) := by
      refine ⟨?_⟩
      by_cases hne : Nonempty (pullback ((T₀.ι ≫ t).fiberToSpecResidueField s)
        (f.fiberToSpecResidueField s) : Scheme.{u})
      · obtain ⟨z⟩ := hne
        let a := pullback.fst ((T₀.ι ≫ t).fiberToSpecResidueField s)
          (f.fiberToSpecResidueField s)
        have : ConnectedSpace (a.fiber (a z)) := inferInstance
        have hra : Set.range (a.fiberι (a z)) = Set.univ := by
          rw [a.range_fiberι]
          exact Set.eq_univ_of_forall fun w ↦ Subsingleton.elim _ _
        rw [← hra]
        exact isPreconnected_range (a.fiberι (a z)).continuous
      · rw [Set.eq_empty_of_forall_notMem (s := Set.univ) fun w _ ↦ hne ⟨w⟩]
        exact isPreconnected_empty
    have hWconn : _root_.IsPreconnected ((p ≫ f).fiberι s '' W) := by
      have hrW : Set.range ((ψ ≪≫ φ).hom ≫ W.ι) = (W : Set ((p ≫ f).fiber s)) := by
        have hsurj : Function.Surjective (ψ ≪≫ φ).hom :=
          (Scheme.homeoOfIso (ψ ≪≫ φ)).surjective
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hsurj,
          Set.image_univ, Scheme.Opens.range_ι]
      rw [← hrW]
      exact (isPreconnected_range ((ψ ≪≫ φ).hom ≫ W.ι).continuous).image _
        ((p ≫ f).fiberι s).continuous.continuousOn
    rw [← himage]
    refine hWconn.subset_connectedComponentIn ?_ ?_
    · rw [himage]
      exact ⟨hrange ⟨x', hU hxC⟩ hτT₀, hxs⟩
    · rw [himage]
      exact Set.inter_subset_right
  · -- the component lies over `τ₀`
    let C : Set (U : Scheme.{u}) := U.ι ⁻¹' connectedComponentIn ((p ≫ f) ⁻¹' {s}) x'
    have hCim : U.ι '' C = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' := by
      rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_eq_left]
      exact hU
    have hCpre : _root_.IsPreconnected C := by
      rw [← U.ι.isEmbedding.isInducing.isPreconnected_image, hCim]
      exact isPreconnected_connectedComponentIn
    have hrC : r '' C ⊆ t ⁻¹' {s} := by
      rintro _ ⟨u, hu, rfl⟩
      change t (r u) = s
      rw [← Scheme.Hom.comp_apply, hr]
      have h := connectedComponentIn_subset ((p ≫ f) ⁻¹' {s}) x' hu
      exact h
    have hsing := subsingleton_of_isPreconnected_of_discreteTopology
      (hCpre.image _ r.continuous.continuousOn) hrC
    have hry : r ⟨y, hU hy⟩ = τ₀ :=
      hsing ⟨⟨y, hU hy⟩, hy, rfl⟩ ⟨⟨x', hU hxC⟩, hxC, rfl⟩
    exact hrange ⟨y, hU hy⟩ (hry ▸ hτT₀)

/-- IX.6.5, necessity, in the form of `LocalProperDescentStatement`: the implication `⇒` of the
statement holds. -/
theorem localProperDescent_mp (f : X ⟶ S) (p : X' ⟶ X) [GeometricallyConnected f] (s : S)
    (x' : X') (hx' : (p ≫ f) x' = s)
    (h : ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p) :
    (∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
        ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
      ∃ (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s)),
        (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ∧
        IsGeometricallyTrivial (f.fiberToSpecResidueField s)
          (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW) := by
  obtain ⟨U, T, t, e, hU, ht, he⟩ := h
  exact localProperDescent_necessity f p s x' hx' U T t e hU he

/-- **IX.6.5 over a complete local base.** Let `R` be a complete noetherian local ring, `s` the
closed point of `S = Spec R`, `f : X ⟶ S` proper with `f_* 𝒪_X = 𝒪_S` and geometrically connected
fibres, `p : X' ⟶ X` proper, and `F'₁` the connected component of a point `x'` of the closed fibre
`X'_s`. There are an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and an
`X`-isomorphism `X'₁ ≅ S'₁ ×_S X` if and only if `X'` is étale over `X` at the points of `F'₁` and
`F'₁` is a geometrically trivial covering of `X_s`.

This is the equivalence of `LocalProperDescentStatement` (IX.6.5) when `S` is the spectrum of a
complete noetherian local ring, `s` is its closed point and `f_* 𝒪_X = 𝒪_S` (by Zariski's
connectedness theorem this implies that the fibres of `f` are geometrically connected, which is
assumed here; `f` is then surjective). -/
theorem localProperDescent_iff_of_completeLocal (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {X X' : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [GeometricallyConnected f] (p : X' ⟶ X) [IsProper p]
    (hf : ∀ U : (Spec (.of R)).Opens, IsIso (f.app U)) (x' : X')
    (hx' : (p ≫ f) x' = IsLocalRing.closedPoint R) :
    (∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ Spec (.of R))
        (e : (U : Scheme.{u}) ≅ pullback t f),
        connectedComponentIn ((p ≫ f) ⁻¹' {IsLocalRing.closedPoint R}) x' ⊆ U ∧ Etale t ∧
          e.hom ≫ pullback.snd t f = U.ι ≫ p) ↔
      ((∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {IsLocalRing.closedPoint R}) x',
          ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
        ∃ (W : ((p ≫ f).fiber (IsLocalRing.closedPoint R)).Opens)
          (hW : FEt (W.ι ≫ fiberMap p f (IsLocalRing.closedPoint R))),
          (p ≫ f).fiberι (IsLocalRing.closedPoint R) '' W =
              connectedComponentIn ((p ≫ f) ⁻¹' {IsLocalRing.closedPoint R}) x' ∧
          IsGeometricallyTrivial (f.fiberToSpecResidueField (IsLocalRing.closedPoint R))
            (MorphismProperty.Over.mk ⊤
              (W.ι ≫ fiberMap p f (IsLocalRing.closedPoint R)) hW)) :=
  ⟨localProperDescent_mp f p _ x' hx', fun ⟨hp, W, hW, hWim, hgt⟩ ↦
    exists_iso_pullback_of_completeLocal R f p hf x' hx' hp W hW hWim hgt⟩

end Necessity

section SteinFactorization

variable {X X' S : Scheme.{u}}

/-- Zariski's connectedness theorem ([Stacks, Tag 03H0]) for `f_* 𝒪_X = 𝒪_S`: a proper morphism
`f : X ⟶ S` to a locally noetherian scheme with `f_* 𝒪_X = 𝒪_S` has geometrically connected
fibres (it is its own Stein factorization). -/
theorem geometricallyConnected_of_isIso_app [IsLocallyNoetherian S] (f : X ⟶ S) [IsProper f]
    (hf : ∀ U : S.Opens, IsIso (f.app U)) : GeometricallyConnected f := by
  have key : ∀ (h : X ⟶ S) [QuasiCompact h] [QuasiSeparated h] (H : h = f ≫ 𝟙 S),
      IsIso (h.normalizationDesc f (𝟙 S) H) := by
    intro h _ _ H
    subst H
    exact Scheme.Hom.isIso_normalizationDesc_of_bijective f (𝟙 S) (fun V : S.affineOpens ↦ V.1)
      (fun V ↦ V.2) (iSup_affineOpens_eq_top S) fun V ↦
        (ConcreteCategory.isIso_iff_bijective _).mp (hf _)
  have hd := key f (Category.comp_id f).symm
  have hπ : f.normalizationDesc f (𝟙 S) (Category.comp_id f).symm ≫ 𝟙 S = f.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hiso : IsIso f.fromNormalization := by
    rw [← hπ]
    infer_instance
  have hgc := Stacks.SteinFactorization.geometricallyConnected_toNormalization f
  have hsq : IsPullback (𝟙 X) f f.toNormalization (inv f.fromNormalization) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.id_comp, IsIso.eq_comp_inv, Scheme.Hom.toNormalization_fromNormalization]⟩
  exact MorphismProperty.of_isPullback hsq hgc

/-- **IX.6.6, necessity.** Let `f : X ⟶ S` and `p : X' ⟶ X` be proper, `S` locally noetherian,
`f` with geometrically connected fibres, `X' ⟶ S' ⟶ S` the Stein factorization of `X' ⟶ S` and
`s'` a point of `S'` over `s ∈ S`. If `X' ⟶ S' ×_S X` is an isomorphism over an open neighbourhood
`U'` of `s'` étale over `S`, then `X'` is étale over `X` at the points of the fibre `F'₁` of
`X' ⟶ S'` at `s'`, and `F'₁` is a geometrically trivial covering of `X_s`. -/
theorem steinFactorizationLocalIso_necessity [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X)
    [IsProper f] [IsProper p] [GeometricallyConnected f] (s' : (p ≫ f).normalization) (s : S)
    (hs : (p ≫ f).fromNormalization s' = s) (U' : (p ≫ f).normalization.Opens) (hsU' : s' ∈ U')
    [Etale (U'.ι ≫ (p ≫ f).fromNormalization)] [IsIso (steinComparisonOver f p U')] :
    (∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
      ∃ (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s)),
        (p ≫ f).fiberι s '' W = (p ≫ f).toNormalization ⁻¹' {s'} ∧
        IsGeometricallyTrivial (f.fiberToSpecResidueField s)
          (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW) := by
  have : Surjective (p ≫ f).toNormalization :=
    Stacks.SteinFactorization.surjective_toNormalization (p ≫ f)
  obtain ⟨x', rfl⟩ := (p ≫ f).toNormalization.surjective s'
  have hx' : (p ≫ f) x' = s := by
    rw [← hs, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  subst hx'
  have hcomp := connectedComponentIn_preimage_eq_preimage_toNormalization (p ≫ f) x'
  obtain ⟨h₁, W, hW, hWim, hgt⟩ := localProperDescent_necessity f p ((p ≫ f) x') x' rfl
    ((p ≫ f).toNormalization ⁻¹ᵁ U') U' (U'.ι ≫ (p ≫ f).fromNormalization)
    (asIso (steinComparisonOver f p U')) (by
      rw [hcomp]
      intro y hy
      have hy' : (p ≫ f).toNormalization y = (p ≫ f).toNormalization x' := hy
      change (p ≫ f).toNormalization y ∈ U'
      rw [hy']
      exact hsU') (steinComparisonOver_snd f p U')
  rw [hcomp] at h₁ hWim
  exact ⟨fun y hy ↦ h₁ y hy, W, hW, hWim, hgt⟩

/-- IX.6.6 follows from its sufficiency: `SteinFactorizationLocalIsoStatement` holds as soon as
"`X'` étale over `X` at the points of `F'₁` and `F'₁` geometrically trivial over `X_s`" implies
"`X' ⟶ S' ×_S X` is an isomorphism over an open neighbourhood of `s'` étale over `S`" (the
necessity is `steinFactorizationLocalIso_necessity`). -/
theorem steinFactorizationLocalIsoStatement_of_sufficiency
    (h : ∀ (X X' S : Scheme.{u}) [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X) [IsProper f]
      [IsProper p], (∀ U : S.Opens, IsIso (f.app U)) → ∀ s' : (p ≫ f).normalization,
      (∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) →
      ∀ (W : ((p ≫ f).fiber ((p ≫ f).fromNormalization s')).Opens)
        (hW : FEt (W.ι ≫ fiberMap p f ((p ≫ f).fromNormalization s'))),
        (p ≫ f).fiberι ((p ≫ f).fromNormalization s') '' W =
            (p ≫ f).toNormalization ⁻¹' {s'} →
        IsGeometricallyTrivial (f.fiberToSpecResidueField ((p ≫ f).fromNormalization s'))
          (MorphismProperty.Over.mk ⊤
            (W.ι ≫ fiberMap p f ((p ≫ f).fromNormalization s')) hW) →
        ∃ U' : (p ≫ f).normalization.Opens, s' ∈ U' ∧
          Etale (U'.ι ≫ (p ≫ f).fromNormalization) ∧ IsIso (steinComparisonOver f p U')) :
    SteinFactorizationLocalIsoStatement.{u} := by
  intro X X' S _ f p _ _ hf s'
  refine ⟨fun ⟨U', hsU', hU', hiso⟩ ↦ ?_, fun ⟨hp, W, hW, hWim, hgt⟩ ↦
    h X X' S f p hf s' hp W hW hWim hgt⟩
  have := geometricallyConnected_of_isIso_app f hf
  exact steinFactorizationLocalIso_necessity f p s' _ rfl U' hsU'

/-- IX.6.5 follows from its sufficiency: `LocalProperDescentStatement` holds as soon as, under its
hypotheses, "`X'` étale over `X` at the points of `F'₁` and `F'₁` geometrically trivial over
`X_s`" implies the existence of `X'₁`, `S'₁` and `X'₁ ≅ S'₁ ×_S X` (the necessity is
`localProperDescent_mp`). -/
theorem localProperDescentStatement_of_sufficiency
    (h : ∀ (X X' S : Scheme.{u}) (f : X ⟶ S) (p : X' ⟶ X) [IsProper f] [Surjective f]
      [LocallyOfFinitePresentation f] [GeometricallyConnected f] [IsProper p]
      [LocallyOfFinitePresentation p] (s : S) (x' : X'), (p ≫ f) x' = s →
      (∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
        ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) →
      ∀ (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s)),
        (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' →
        IsGeometricallyTrivial (f.fiberToSpecResidueField s)
          (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW) →
        ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
          connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
            e.hom ≫ pullback.snd t f = U.ι ≫ p) :
    LocalProperDescentStatement.{u} := by
  intro X X' S f p _ _ _ _ _ _ s x' hx'
  exact ⟨localProperDescent_mp f p s x' hx', fun ⟨hp, W, hW, hWim, hgt⟩ ↦
    h X X' S f p s x' hx' hp W hW hWim hgt⟩

end SteinFactorization

end SGA.SGA1.ExposeIX
