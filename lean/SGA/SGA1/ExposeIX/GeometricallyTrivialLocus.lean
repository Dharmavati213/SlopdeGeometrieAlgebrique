/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ProperDescentGeometricFibres

/-!
# SGA 1, IX.6.12: the locus of geometrically trivial fibres

Remark IX.6.12: under the conditions of IX.6.7, with `S` noetherian, the set of the `s ∈ S` such
that `X'_s` is a geometrically trivial covering of `X_s` is constructible, and even open if `X'`
is proper over `X`. Hence, if `X'` is proper over `X` (or `S` is a Jacobson scheme), the
conditions of IX.6.7 need only be verified at the closed points of `S`, and in IX.6.11 it suffices
to take the `π₁(X̄_s)` for the closed points `s` of `S`.

This file proves the remark for `X'` proper over `X`, i.e. for an étale covering `Y` of `X` (a
proper étale morphism is finite): `f : X ⟶ S` is proper with geometrically connected fibres and
`S` is locally noetherian.

* `isOpen_setOf_isGeometricallyTrivial`: the set of the `s` such that `Y` is geometrically trivial
  on `X_s` is open (`S` locally noetherian).
* `mem_essImage_iff_forall_isClosed_isGeometricallyTrivial`: IX.6.7–IX.6.8 with the condition at
  the closed points only (`S` noetherian).
* `ker_autMap_eq_geometricFibres_isClosed`: IX.6.11 with the closed points only (`S` noetherian).

SGA deduces the openness from IX.6.6. Here it comes from the proof of IX.6.7 in
`SGA.SGA1.ExposeIX.ProperDescentLocal`: geometric triviality at `s` gives an action of
`X ×_S X ⇉ X` on `Y` over a neighbourhood `V` of `s`, and an action over `V` gives the geometric
triviality at every point of `V` (`mem_essImage_of_isActAt`, IX.4.12 over the residue fields).

Not formalized: the constructibility for `X'` étale and not proper over `X` (IX.6.7 is formalized
for étale coverings only), and the case of a Jacobson base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty PreGaloisCategory

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section ActAt

variable {X S : Scheme.{u}} (f : X ⟶ S) (Y : MorphismProperty.Over FEt ⊤ X)

set_option backward.isDefEq.respectTransparency false in
/-- An action over an open `V ⊆ S` (`IsLocalAct`) is an action over `V ⟶ S` (`IsActAt`). -/
theorem exists_isActAt_ι_of_isLocalAct {V : S.Opens}
    {b : (pullback.fst (Y.hom ≫ f) f ⁻¹ᵁ ((Y.hom ≫ f) ⁻¹ᵁ V)).toScheme ⟶ Y.left}
    (hb : IsLocalAct f Y V b) : ∃ e, IsActAt f Y V.ι e := by
  have hk : Set.range (pullback.fst (actBase f Y) V.ι) ⊆
      Set.range (pullback.fst (Y.hom ≫ f) f ⁻¹ᵁ ((Y.hom ≫ f) ⁻¹ᵁ V)).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (pullback.fst (actBase f Y) V.ι ≫ actBase f Y) x ∈ V
    rw [pullback.condition]
    exact (pullback.snd (actBase f Y) V.ι x).2
  have hk' : Set.range (pullback.fst (Y.hom ≫ f) V.ι) ⊆
      Set.range ((Y.hom ≫ f) ⁻¹ᵁ V).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (pullback.fst (Y.hom ≫ f) V.ι ≫ Y.hom ≫ f) x ∈ V
    rw [pullback.condition]
    exact (pullback.snd (Y.hom ≫ f) V.ι x).2
  let k := IsOpenImmersion.lift (Scheme.Opens.ι _) (pullback.fst (actBase f Y) V.ι) hk
  let k' := IsOpenImmersion.lift (Scheme.Opens.ι _) (pullback.fst (Y.hom ≫ f) V.ι) hk'
  have hkι : k ≫ Scheme.Opens.ι _ = pullback.fst (actBase f Y) V.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hk'ι : k' ≫ Scheme.Opens.ι _ = pullback.fst (Y.hom ≫ f) V.ι :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨k ≫ b, ?_, ?_⟩
  · rw [Category.assoc, hb.1, reassoc_of% hkι]
  · have hσ : actDiagAt f Y V.ι ≫ k = k' ≫ actDiagRes f Y V := by
      rw [← cancel_mono (Scheme.Opens.ι _), Category.assoc, hkι, Category.assoc,
        Scheme.Hom.resLE_comp_ι, reassoc_of% hk'ι]
      exact pullback.lift_fst _ _ _
    rw [reassoc_of% hσ, hb.2, hk'ι]

variable [GeometricallyConnected f]

set_option backward.isDefEq.respectTransparency false in
/-- IX.6.7 after a base change: if the étale covering `Y` of `X` carries an action over
`t : T ⟶ S` satisfying the unit law, then its inverse image on `X ×_S T` comes from an étale
covering of `T` (IX.4.12 for `X ×_S T ⟶ T`; `f` proper, `T` locally noetherian). -/
theorem mem_essImage_of_isActAt [IsProper f] {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ S)
    {e : pullback (actBase f Y) t ⟶ Y.left} (he : IsActAt f Y t e) :
    (pb (pullback.snd f t)).essImage ((pb (pullback.fst f t)).obj Y) := by
  let fT := pullback.snd f t
  let YT := (pb (pullback.fst f t)).obj Y
  let pr := fetProj (pullback.fst f t) Y
  have hpr : pr ≫ Y.hom = YT.hom ≫ pullback.fst f t := fetProj_hom _ _
  have hcond : pullback.fst f t ≫ f = fT ≫ t := pullback.condition
  let a := pullback.fst (YT.hom ≫ fT) fT
  let c := pullback.snd (YT.hom ≫ fT) fT
  have hac : a ≫ YT.hom ≫ fT = c ≫ fT := pullback.condition
  have h₁ : (a ≫ pr) ≫ Y.hom ≫ f = (c ≫ pullback.fst f t) ≫ f := by
    rw [Category.assoc, reassoc_of% hpr, Category.assoc, hcond, reassoc_of% hac]
  have h₂ : pullback.lift (a ≫ pr) (c ≫ pullback.fst f t) h₁ ≫ actBase f Y =
      (a ≫ YT.hom ≫ fT) ≫ t := by
    rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% hpr, hcond, Category.assoc,
      Category.assoc]
  let u : pullback (YT.hom ≫ fT) fT ⟶ pullback (actBase f Y) t :=
    pullback.lift (pullback.lift (a ≫ pr) (c ≫ pullback.fst f t) h₁) (a ≫ YT.hom ≫ fT) h₂
  have hu₁ : u ≫ pullback.fst (actBase f Y) t =
      pullback.lift (a ≫ pr) (c ≫ pullback.fst f t) h₁ := pullback.lift_fst _ _ _
  have h₃ : (u ≫ e) ≫ Y.hom = c ≫ pullback.fst f t := by
    rw [Category.assoc, he.1, reassoc_of% hu₁, pullback.lift_snd]
  let act : pullback (YT.hom ≫ fT) fT ⟶ YT.left := fetLift (pullback.fst f t) Y (u ≫ e) c h₃
  have hact : act ≫ YT.hom = c := fetLift_hom _ _ _ _ _
  have hactpr : act ≫ pr = u ≫ e := fetLift_fetProj _ _ _ _ _
  -- the unit law
  have hw : pr ≫ Y.hom ≫ f = (YT.hom ≫ fT) ≫ t := by
    rw [reassoc_of% hpr, hcond, Category.assoc]
  let w : YT.left ⟶ pullback (Y.hom ≫ f) t := pullback.lift pr (YT.hom ≫ fT) hw
  have hda : actDiag fT YT ≫ a = 𝟙 _ := pullback.lift_fst _ _ _
  have hdc : actDiag fT YT ≫ c = YT.hom := pullback.lift_snd _ _ _
  have hdA₁ : actDiagAt f Y t ≫ pullback.fst (actBase f Y) t =
      pullback.fst (Y.hom ≫ f) t ≫ actDiag f Y := pullback.lift_fst _ _ _
  have hdA₂ : actDiagAt f Y t ≫ pullback.snd (actBase f Y) t = pullback.snd (Y.hom ≫ f) t := by
    simp [actDiagAt, pullback.map]
  have hw₁ : w ≫ pullback.fst (Y.hom ≫ f) t = pr := pullback.lift_fst _ _ _
  have hw₂ : w ≫ pullback.snd (Y.hom ≫ f) t = YT.hom ≫ fT := pullback.lift_snd _ _ _
  have hdu : actDiag fT YT ≫ u = w ≫ actDiagAt f Y t := by
    apply pullback.hom_ext
    · rw [Category.assoc, hu₁, Category.assoc, hdA₁, reassoc_of% hw₁]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% hda, Category.assoc,
          pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, reassoc_of% hdc, Category.assoc,
          pullback.lift_snd, hpr]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hda, Category.assoc, hdA₂, hw₂]
  have hunit : actDiag fT YT ≫ act = 𝟙 _ := by
    apply fetPullback_hom_ext
    · rw [Category.assoc, hactpr, reassoc_of% hdu, he.2, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, hact, hdc, Category.id_comp]
  exact mem_essImage_of_act fT YT act hact hunit

end ActAt

section Locus

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
  [GeometricallyConnected f] (Y : MorphismProperty.Over FEt ⊤ X)

/-- IX.6.12, a step of the proof: if the étale covering `Y` of `X` is geometrically trivial on the
fibre `X_s`, it is geometrically trivial on the fibres at all points of a neighbourhood of `s`. -/
theorem exists_opens_forall_isGeometricallyTrivial (s : S)
    (hY : IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y)) :
    ∃ V : S.Opens, s ∈ V ∧ ∀ s₁ ∈ V,
      IsGeometricallyTrivial (f.fiberToSpecResidueField s₁) ((pb (f.fiberι s₁)).obj Y) := by
  obtain ⟨e, he⟩ := exists_isActAt_fromSpecCompletedStalk f Y s hY
  obtain ⟨e', he'⟩ := exists_isActAt_fromSpecStalk f Y s he
  obtain ⟨V, b, hsV, hb⟩ := exists_isLocalAct_of_isActAt_stalk f Y s he'
  obtain ⟨eV, heV⟩ := exists_isActAt_ι_of_isLocalAct f Y hb
  refine ⟨V, hsV, fun s₁ hs₁ ↦ ?_⟩
  have hr : Set.range (S.fromSpecResidueField s₁) ⊆ Set.range V.ι := by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.mpr hs₁
  exact mem_essImage_of_isActAt f Y (S.fromSpecResidueField s₁)
    (heV.comp f Y V.ι (IsOpenImmersion.lift V.ι (S.fromSpecResidueField s₁) hr) _
      (IsOpenImmersion.lift_fac _ _ _))

/-- **IX.6.12** (remark), for `X'` proper over `X`: let `f : X ⟶ S` be proper with geometrically
connected fibres, `S` locally noetherian, and `Y` an étale covering of `X`. The set of the points
`s ∈ S` such that `Y` induces a geometrically trivial covering of the fibre `X_s` is open. (SGA
also asserts that this set is constructible when `X'` is only étale over `X`; that case is not
formalized.) -/
theorem isOpen_setOf_isGeometricallyTrivial :
    IsOpen {s : S | IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      ((pb (f.fiberι s)).obj Y)} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨V, hsV, hV⟩ := exists_opens_forall_isGeometricallyTrivial f Y s hs
  exact ⟨V, hV, V.isOpen, hsV⟩

variable [CompactSpace S]

/-- **IX.6.12** (remark), for `X'` proper over `X`: in IX.6.7–IX.6.8 over a noetherian base `S`, it
suffices to verify the condition at the closed points of `S`. Let `f : X ⟶ S` be proper with
geometrically connected fibres. An étale covering of `X` comes from an étale covering of `S` iff
it induces a geometrically trivial covering of the fibre `X_s` for every closed point `s`. (SGA
states this also for `S` a Jacobson scheme and `X'` étale over `X`, which is not formalized.) -/
theorem mem_essImage_iff_forall_isClosed_isGeometricallyTrivial :
    (pb f).essImage Y ↔ ∀ s : S, IsClosed ({s} : Set S) →
      IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y) := by
  refine ⟨fun h s _ ↦ isGeometricallyTrivial_of_mem_essImage f s h, fun h ↦
    mem_essImage_of_forall_isGeometricallyTrivial f Y fun s ↦ ?_⟩
  by_contra hs
  obtain ⟨x, hx, hxc⟩ := (isOpen_setOf_isGeometricallyTrivial f Y).isClosed_compl
    |>.exists_closed_singleton ⟨s, hs⟩
  exact hx (h x hxc)

/-- **IX.6.12** (remark), last assertion: in IX.6.11 over a noetherian base `S`, it suffices to
take the `π₁(X̄_s)` for the closed points `s` of `S`. For `f : X ⟶ S` proper and surjective with
geometrically connected fibres, the kernel of `π₁(X) → π₁(S)` is the closed normal subgroup
generated by the images of the `π₁(X̄_s) → π₁(X)`, `s` a closed point of `S` (for any classes of
paths `d s`). As in `ker_autMap_eq_geometricFibres_of_isLocallyNoetherian`, the hypotheses of
IX.6.11 that `f` is of finite presentation and `X` connected are not needed. -/
theorem ker_autMap_eq_geometricFibres_isClosed [Surjective f]
    (F' : MorphismProperty.Over FEt ⊤ X ⥤ FintypeCat.{u}) [FiberFunctor F']
    [FiberFunctor (pb f ⋙ F')]
    (G : ∀ s : {s : S // IsClosed ({s} : Set S)},
      MorphismProperty.Over FEt ⊤ (geometricFiber f s.1) ⥤ FintypeCat.{u})
    [∀ s, FiberFunctor (G s)]
    (d : ∀ s : {s : S // IsClosed ({s} : Set S)}, pb (geometricFiberι f s.1) ⋙ G s ≅ F') :
    (autMap (pb f) F').ker =
      (Subgroup.normalClosure (⋃ s, Set.range (pathMap F'
        (fun s : {s : S // IsClosed ({s} : Set S)} ↦ pb (geometricFiberι f s.1)) G d s))
          ).topologicalClosure := by
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor F'
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor (pb f ⋙ F')
  have (s : {s : S // IsClosed ({s} : Set S)}) :=
    SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor (G s)
  refine (ker_eq_iff_forall_isCompletelyDecomposed (pb f) F'
    (fun s : {s : S // IsClosed ({s} : Set S)} ↦ pb (geometricFiberι f s.1)) G d
    (surjective_autMap_of_isProper f F')).mpr fun Y ↦ ?_
  simp only [← isGeometricallyTrivial_iff_isCompletelyDecomposed_geometricFiber f, Subtype.forall]
  exact mem_essImage_iff_forall_isClosed_isGeometricallyTrivial f Y

end Locus

end SGA.SGA1.ExposeIX
