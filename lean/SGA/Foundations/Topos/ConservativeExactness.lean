/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import SGA.Foundations.Topos.GiraudEquivalence

/-!
# Giraud's conditions, tested on two functors

Let `T` be a category with finite limits and small colimits, and let `p : T ⥤ A` and `q : T ⥤ B` be
two functors that keep finite limits and small colimits. Suppose that an arrow of `T` is an
isomorphism as soon as its images by `p` and `q` are. If `A` and `B` satisfy Giraud's exactness
conditions, so does `T` (`Giraud.Exactness.of_conservative`).

This is used for the gluing of topoi, SGA 4 IV 9.5.4 b).
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory Limits

namespace CategoryTheory.Giraud

variable {T : Type u} [Category.{v} T] {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
  [Category.{v₂} B] (p : T ⥤ A) (q : T ⥤ B)

/-- Two functors detect isomorphisms together. -/
def DetectIso : Prop := ∀ ⦃X Y : T⦄ (f : X ⟶ Y), IsIso (p.map f) → IsIso (q.map f) → IsIso f

variable {p q} (h : DetectIso p q)

include h

/-- Two functors that keep colimits and detect isomorphisms together detect colimits. -/
theorem DetectIso.nonempty_isColimit {J : Type*} [Category* J] {D : J ⥤ T} [HasColimit D]
    [PreservesColimit D p] [PreservesColimit D q] {c : Cocone D} (hp : IsColimit (p.mapCocone c))
    (hq : IsColimit (q.mapCocone c)) : Nonempty (IsColimit c) := by
  have h₁ : IsIso (p.map ((colimit.isColimit D).desc c)) := by
    have e : p.map ((colimit.isColimit D).desc c) = ((isColimitOfPreserves p
        (colimit.isColimit D)).coconePointUniqueUpToIso hp).hom :=
      (isColimitOfPreserves p (colimit.isColimit D)).hom_ext fun j => by
        rw [IsColimit.comp_coconePointUniqueUpToIso_hom, Functor.mapCocone_ι_app, ← p.map_comp,
          IsColimit.fac]
        rfl
    rw [e]
    infer_instance
  have h₂ : IsIso (q.map ((colimit.isColimit D).desc c)) := by
    have e : q.map ((colimit.isColimit D).desc c) = ((isColimitOfPreserves q
        (colimit.isColimit D)).coconePointUniqueUpToIso hq).hom :=
      (isColimitOfPreserves q (colimit.isColimit D)).hom_ext fun j => by
        rw [IsColimit.comp_coconePointUniqueUpToIso_hom, Functor.mapCocone_ι_app, ← q.map_comp,
          IsColimit.fac]
        rfl
    rw [e]
    infer_instance
  have := h _ h₁ h₂
  exact ⟨IsColimit.ofPointIso (colimit.isColimit D)⟩

theorem DetectIso.isPullback [HasPullbacks T] [PreservesLimitsOfShape WalkingCospan p]
    [PreservesLimitsOfShape WalkingCospan q] {P X Y Z : T} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (hp : IsPullback (p.map a) (p.map b) (p.map f) (p.map g))
    (hq : IsPullback (q.map a) (q.map b) (q.map f) (q.map g)) : IsPullback a b f g := by
  have h₁ : IsIso (p.map (pullback.lift a b w)) := by
    have sq := (IsPullback.of_hasPullback f g).map p
    have e : p.map (pullback.lift a b w) = (hp.isoIsPullback _ _ sq).hom := sq.hom_ext
      (by rw [hp.isoIsPullback_hom_fst, ← p.map_comp, pullback.lift_fst])
      (by rw [hp.isoIsPullback_hom_snd, ← p.map_comp, pullback.lift_snd])
    rw [e]
    infer_instance
  have h₂ : IsIso (q.map (pullback.lift a b w)) := by
    have sq := (IsPullback.of_hasPullback f g).map q
    have e : q.map (pullback.lift a b w) = (hq.isoIsPullback _ _ sq).hom := sq.hom_ext
      (by rw [hq.isoIsPullback_hom_fst, ← q.map_comp, pullback.lift_fst])
      (by rw [hq.isoIsPullback_hom_snd, ← q.map_comp, pullback.lift_snd])
    rw [e]
    infer_instance
  have := h _ h₁ h₂
  refine IsPullback.of_iso (IsPullback.of_hasPullback f g) (asIso (pullback.lift a b w)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
      pullback.lift_fst]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
      pullback.lift_snd]

theorem DetectIso.isPushout [HasPushouts T] [PreservesColimitsOfShape WalkingSpan p]
    [PreservesColimitsOfShape WalkingSpan q] {P X Y Z : T} {f : P ⟶ X} {g : P ⟶ Y} {a : X ⟶ Z}
    {b : Y ⟶ Z} (w : f ≫ a = g ≫ b) (hp : IsPushout (p.map f) (p.map g) (p.map a) (p.map b))
    (hq : IsPushout (q.map f) (q.map g) (q.map a) (q.map b)) : IsPushout f g a b := by
  have h₁ : IsIso (p.map (pushout.desc a b w)) := by
    have sq := (IsPushout.of_hasPushout f g).map p
    have e : p.map (pushout.desc a b w) = (sq.isoIsPushout _ _ hp).hom := sq.hom_ext
      (by rw [sq.inl_isoIsPushout_hom, ← p.map_comp, pushout.inl_desc])
      (by rw [sq.inr_isoIsPushout_hom, ← p.map_comp, pushout.inr_desc])
    rw [e]
    infer_instance
  have h₂ : IsIso (q.map (pushout.desc a b w)) := by
    have sq := (IsPushout.of_hasPushout f g).map q
    have e : q.map (pushout.desc a b w) = (sq.isoIsPushout _ _ hq).hom := sq.hom_ext
      (by rw [sq.inl_isoIsPushout_hom, ← q.map_comp, pushout.inl_desc])
      (by rw [sq.inr_isoIsPushout_hom, ← q.map_comp, pushout.inr_desc])
    rw [e]
    infer_instance
  have := h _ h₁ h₂
  refine IsPushout.of_iso (IsPushout.of_hasPushout f g) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (pushout.desc a b w)) (by simp) (by simp) ?_ ?_
  · rw [asIso_hom, pushout.inl_desc, Iso.refl_hom, Category.id_comp]
  · rw [asIso_hom, pushout.inr_desc, Iso.refl_hom, Category.id_comp]

theorem DetectIso.mono [HasPullbacks T] [PreservesLimitsOfShape WalkingCospan p]
    [PreservesLimitsOfShape WalkingCospan q] {X Y : T} (f : X ⟶ Y) (hp : Mono (p.map f))
    (hq : Mono (q.map f)) : Mono f := by
  refine (IsKernelPair.mono_of_isIso_fst (f := f) (a := 𝟙 X) (b := 𝟙 X) ?_)
  exact h.isPullback rfl (by simpa using IsKernelPair.id_of_mono (p.map f))
    (by simpa using IsKernelPair.id_of_mono (q.map f))

variable [HasFiniteLimits T] [HasColimitsOfSize.{w, w} T] [PreservesFiniteLimits p]
  [PreservesFiniteLimits q] [PreservesColimitsOfSize.{w, w} p] [PreservesColimitsOfSize.{w, w} q]

omit h [HasFiniteLimits T] [HasColimitsOfSize.{w, w} T] [PreservesFiniteLimits p] in
theorem isColimit_map_cofan {ι : Type w} {X : ι → T} {c : Cofan X} (hc : IsColimit c) :
    Nonempty (IsColimit (Cofan.mk (p.obj c.pt) fun i => p.map (c.inj i))) :=
  ⟨(isColimitMapCoconeCofanMkEquiv p X c.inj).1 (isColimitOfPreserves p
    (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _) fun _ => Category.comp_id _)))⟩

omit h [HasFiniteLimits T] [HasColimitsOfSize.{w, w} T] [PreservesFiniteLimits p] in
theorem isUniversalColimit_map (hA : Exactness.{w} A) {ι : Type w} (X : ι → T) (c : Cofan X)
    (hc : IsColimit c) : IsUniversalColimit (p.mapCocone c) := by
  obtain ⟨hc'⟩ := isColimit_map_cofan (p := p) hc
  have hu := hA.universal _ _ hc'
  let α : Discrete.functor X ⋙ p ⟶ Discrete.functor fun i => p.obj (X i) :=
    Discrete.natTrans fun _ => 𝟙 _
  have : IsIso α := NatIso.isIso_of_isIso_app _
  refine (hu.precompose_isIso α).of_iso (Cocone.ext (Iso.refl _) fun i => ?_)
  change (𝟙 _ ≫ p.map (c.ι.app i)) ≫ 𝟙 _ = p.map (c.ι.app i)
  rw [Category.id_comp, Category.comp_id]

omit h in
/-- A regular epimorphism is the cokernel pair of its kernel pair. -/
theorem isPushout_of_isKernelPair {C : Type*} [Category* C] {R X Y : C} {f : X ⟶ Y} {p₁ p₂ : R ⟶ X}
    (sq : IsKernelPair f p₁ p₂) [IsRegularEpi f] : IsPushout p₁ p₂ f f := by
  have hc := sq.toCoequalizer'
  have hab {Z : C} {a b : X ⟶ Z} (hw : p₁ ≫ a = p₂ ≫ b) : a = b := by
    have := congrArg (fun t => sq.lift (𝟙 X) (𝟙 X) rfl ≫ t) hw
    simpa using this
  refine ⟨⟨sq.w⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => hc.desc (Cofork.ofπ s.inl
    (by rw [s.condition, hab s.condition]))) (fun s => ?_) (fun s => ?_) fun s m h₁ _ => ?_⟩⟩
  · exact Cofork.IsColimit.π_desc hc
  · exact (Cofork.IsColimit.π_desc hc).trans (hab s.condition)
  · refine Cofork.IsColimit.hom_ext hc (h₁.trans ?_)
    exact (Cofork.IsColimit.π_desc (t := Cofork.ofπ s.inl
      (by rw [s.condition, hab s.condition])) hc).symm

omit h [HasColimitsOfSize.{w, w} T] [PreservesColimitsOfSize.{w, w} p] in
theorem isPushout_map_of_epi (hA : Exactness.{w} A) {X Y : T} (f : X ⟶ Y) (hp : Epi (p.map f)) :
    IsPushout (p.map (pullback.fst f f)) (p.map (pullback.snd f f)) (p.map f) (p.map f) := by
  have := hA.hasFiniteLimits
  have := hA.effectiveEpi (p.map f)
  exact isPushout_of_isKernelPair ((IsPullback.of_hasPullback f f).map p)

/-- An arrow of `T` whose images are epimorphisms is an effective epimorphism. -/
theorem DetectIso.effectiveEpi (hA : Exactness.{w} A) (hB : Exactness.{w} B) {X Y : T} (f : X ⟶ Y)
    (hp : Epi (p.map f)) (hq : Epi (q.map f)) : EffectiveEpi f := by
  have : HasFiniteColimits T := hasFiniteColimits_of_hasColimitsOfSize.{w, w} T
  have : PreservesFiniteColimits p := PreservesColimitsOfSize.preservesFiniteColimits.{w, w} p
  have : PreservesFiniteColimits q := PreservesColimitsOfSize.preservesFiniteColimits.{w, w} q
  have hpo := h.isPushout (p := p) (q := q) pullback.condition (isPushout_map_of_epi hA f hp)
    (isPushout_map_of_epi hB f hq)
  -- `f` is the coequalizer of its kernel pair
  have hc : IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f))) :=
    Cofork.IsColimit.mk _ (fun s => hpo.desc s.π s.π s.condition) (fun s => hpo.inl_desc _ _ _)
      fun s m hm => hpo.hom_ext (hm.trans (hpo.inl_desc _ _ _).symm)
        (hm.trans (hpo.inr_desc _ _ _).symm)
  have : IsRegularEpi f := ⟨⟨⟨_, _, _, pullback.condition, hc⟩⟩⟩
  infer_instance

omit h [HasFiniteLimits T] [HasColimitsOfSize.{w, w} T] in
theorem nonempty_isInitial_map (hA : Exactness.{w} A) {ι : Type w} {X : ι → T} {c : Cofan X}
    (hc : IsColimit c) {i j : ι} (hij : i ≠ j) (s : PullbackCone (c.inj i) (c.inj j))
    (hs : IsLimit s) : Nonempty (IsInitial (p.obj s.pt)) := by
  obtain ⟨hc'⟩ := isColimit_map_cofan (p := p) hc
  have hd := hA.disjoint fun i => p.obj (X i)
  exact hd.nonempty_isInitial_of_ne hc' hij _ (isLimitPullbackConeMapOfIsLimit p s.condition
    (IsLimit.ofIsoLimit hs (PullbackCone.eta s)))

omit h [HasFiniteLimits T] [HasColimitsOfSize.{w, w} T] in
theorem nonempty_isColimit_map (hA : Exactness.{w} A) {ι : Type w} {X : ι → T} {c : Cofan X}
    (hc : IsColimit c) {F' : Discrete ι ⥤ T} (c' : Cocone F') (α : F' ⟶ Discrete.functor X)
    (f : c'.pt ⟶ c.pt) (hα : α ≫ c.ι = c'.ι ≫ (Functor.const _).map f)
    (hpb : ∀ j, IsPullback (c'.ι.app j) (α.app j) f (c.ι.app j)) :
    Nonempty (IsColimit (p.mapCocone c')) := by
  refine isUniversalColimit_map hA X c hc (p.mapCocone c') (Functor.whiskerRight α p) (p.map f)
    ?_ (NatTrans.Equifibered.of_discrete _) fun j => (hpb j).map p
  ext j
  have := congrArg (fun t => p.map (t.app j)) hα
  simpa using this

omit h [HasColimitsOfSize.{w, w} T] in
theorem isKernelPair_map (hA : Exactness.{w} A) {R X : T} {p₁ p₂ : R ⟶ X}
    (hR : IsEquivalenceRelation p₁ p₂) [HasCoequalizer p₁ p₂] : IsKernelPair (p.map
      (coequalizer.π p₁ p₂)) (p.map p₁) (p.map p₂) ∧ Epi (p.map (coequalizer.π p₁ p₂)) := by
  have : PreservesFiniteColimits p := PreservesColimitsOfSize.preservesFiniteColimits.{w, w} p
  obtain ⟨⟨r⟩⟩ := hA.effective _ _ (isEquivalenceRelation_of_preservesFiniteLimits p p₁ p₂)
  have hc₁ := isColimitOfHasCoequalizerOfPreservesColimit p p₁ p₂
  have hc₂ := r.isCoequalizer
  let i : p.obj (coequalizer p₁ p₂) ≅ r.B := hc₁.coconePointUniqueUpToIso hc₂
  have hi : p.map (coequalizer.π p₁ p₂) ≫ i.hom = r.π :=
    hc₁.comp_coconePointUniqueUpToIso_hom hc₂ .one
  refine ⟨?_, ⟨fun a b hab => Cofork.IsColimit.hom_ext hc₁ hab⟩⟩
  have hk := r.isKernelPair
  rw [← hi] at hk
  exact IsPullback.of_iso hk (Iso.refl _) (Iso.refl _) (Iso.refl _) i.symm (by simp) (by simp)
    (by simp) (by simp)

/-- Giraud's exactness conditions pass to `T` from the targets of two functors that keep finite
limits and small colimits and detect isomorphisms together. -/
theorem Exactness.of_conservative (hA : Exactness.{w} A) (hB : Exactness.{w} B) :
    Exactness.{w} T := by
  have : HasFiniteColimits T := hasFiniteColimits_of_hasColimitsOfSize.{w, w} T
  have : PreservesFiniteColimits p := PreservesColimitsOfSize.preservesFiniteColimits.{w, w} p
  have : PreservesFiniteColimits q := PreservesColimitsOfSize.preservesFiniteColimits.{w, w} q
  refine ⟨inferInstance, fun J => inferInstance, ?_, ?_, ?_⟩
  · intro ι X
    refine ⟨fun {c} hc {i j} hij s hs => ?_, fun {c} hc i => ?_⟩
    · obtain ⟨h₁⟩ := nonempty_isInitial_map (p := p) hA hc hij s hs
      obtain ⟨h₂⟩ := nonempty_isInitial_map (p := q) hB hc hij s hs
      have : HasInitial T := inferInstance
      have e₁ : IsIso (p.map (initial.to s.pt)) :=
        isIso_of_isInitial (initialIsInitial.isInitialObj p _) h₁ _
      have e₂ : IsIso (q.map (initial.to s.pt)) :=
        isIso_of_isInitial (initialIsInitial.isInitialObj q _) h₂ _
      have := h _ e₁ e₂
      exact ⟨initialIsInitial.ofIso (asIso (initial.to s.pt))⟩
    · obtain ⟨h₁⟩ := isColimit_map_cofan (p := p) hc
      obtain ⟨h₂⟩ := isColimit_map_cofan (p := q) hc
      exact h.mono _ ((hA.disjoint fun i => p.obj (X i)).mono_inj h₁ i)
        ((hB.disjoint fun i => q.obj (X i)).mono_inj h₂ i)
  · intro ι X c hc F' c' α f hα hα' hpb
    obtain ⟨h₁⟩ := nonempty_isColimit_map (p := p) hA hc c' α f hα hpb
    obtain ⟨h₂⟩ := nonempty_isColimit_map (p := q) hB hc c' α f hα hpb
    exact h.nonempty_isColimit h₁ h₂
  · intro R X p₁ p₂ hR
    obtain ⟨hk₁, he₁⟩ := isKernelPair_map (p := p) hA hR
    obtain ⟨hk₂, he₂⟩ := isKernelPair_map (p := q) hB hR
    obtain ⟨⟨e⟩⟩ := hR
    -- the quotient in `T`
    have hk : IsKernelPair (coequalizer.π p₁ p₂) p₁ p₂ :=
      h.isPullback (coequalizer.condition p₁ p₂) hk₁ hk₂
    refine ⟨⟨{ e with
      B := _
      π := coequalizer.π p₁ p₂
      isKernelPair := hk
      isPushout := isPushout_of_isKernelPair hk
      universally_effectiveEpi_π := fun X' Y' i₁ i₂ f' hf' => ?_ }⟩⟩
    exact h.effectiveEpi hA hB f' (hA.epi_of_isPullback (hf'.map p).flip)
      (hB.epi_of_isPullback (hf'.map q).flip)

end CategoryTheory.Giraud
