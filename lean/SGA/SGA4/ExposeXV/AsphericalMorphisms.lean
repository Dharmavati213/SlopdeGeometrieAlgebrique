/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.MilnorFibresAllPoints

/-!
# SGA 4 XV 1.7 and 1.16 for sheaves of groups: `1`-aspherical morphisms

A morphism `g : X → Y` is `1`-aspherical for a set `L` of primes, if sections and torsors of sheaves of ind-`L`-groups do not change when we go from `Y` to `X`, and this is
true for every étale `Y' → Y` in place of `Y` (`IsOneAsphericalMorphism`).

* `exists_torsor_of_locally_nonempty`: a torsor on `X` which has sections locally on `Y` comes from `Y`.
* `isOneAsphericalMorphism_of_isOneAspherical_fibres`: XV 1.16. A flat, quasi-compact and quasi-separated morphism, locally `0`-acyclic, is `1`-aspherical if its geometric
  fibres are.
* `isOneAspherical_of_isPullback_of_geometricallyConnected`, `isOneAspherical_of_fibres`: how the property of schemes goes up and down.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap RestrictsBijectively etalePullbackGroup isSheaf_etalePullbackGroup etaleRestrictTorsor locConstGroup isSheaf_locConstGroup
  locConstConstantGroup)
open AlgebraicGeometry.Scheme.Hom (strictLocalizationIsoOfEq)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup
open SGA.SGA4.ExposeXVI

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXV

/-- Let `h : X' ⟶ X` be `0`-acyclic, `F` a sheaf of groups on `X` and `F'` its inverse image. A torsor under `F'` which has sections locally on `X` is the inverse image of a
torsor under `F`. -/
theorem exists_torsor_of_locally_nonempty {X X' : Scheme.{u}} {h : X' ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage)
    (hΦ : Φ.IsGroupMap) (hz : IsZeroAcyclic h) (P' : Torsor X'.smallEtaleTopology F')
    (hne : ∀ x : X, ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (P'.obj.obj (op ((Scheme.Etale.pullback h).obj W)))) :
    ∃ (P : Torsor X.smallEtaleTopology F) (Θ : SectionMap h P.obj P'.obj), Φ.IsEquivariant Θ := by
  have hb := bijective_family_of_isZeroAcyclic hF hF' HΦ hz
  let ι : F ≅ (Scheme.Etale.pullback h).op ⋙ F' := NatIso.ofComponents (fun W =>
      (MulEquiv.ofBijective (hΦ.hom W.unop) (hb W.unop)).toGrpIso) fun {W W'} a => by
    ext g
    exact (Φ.family_naturality a.unop g).symm
  have hP : P'.IsLocallyTrivialAlong X.smallEtaleTopology (Scheme.Etale.pullback h) := fun T =>
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t => by
      obtain ⟨W, w, hw, ⟨p⟩⟩ := hne (T.hom t)
      obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := W.hom) t w hw.symm
      exact ⟨Scheme.Etale.fibreProd T W, Scheme.Etale.fibreFst T W, q, ⟨P'.obj.map ((Scheme.Etale.pullback h).map (Scheme.Etale.fibreSnd T W)).op p⟩, hq⟩
  let P := P'.pushforward (Scheme.Etale.pullback h) ι hP
  let Θ : SectionMap h P.obj P'.obj := SectionMap.ofFamily (A := P.obj) (A' := P'.obj) (fun W x => x) fun W W' a x => rfl
  refine ⟨P, Θ, fun W V k hk g x => ?_⟩
  refine (P'.map_smul' (Scheme.Etale.toPullback k hk).op (hΦ.hom W g) _).trans ?_
  exact congrArg (· • Θ.app k hk x) (Φ.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) g)

/-- If torsors come from the base over every affine open subset of `X`, then a torsor on `X'` has sections locally on `X`. -/
theorem exists_section_of_affine {X X' : Scheme.{u}} {h : X' ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (P' : Torsor X'.smallEtaleTopology F')
    (H : ∀ U : X.Opens, IsAffineOpen U → ∃ (P : Torsor (U : Scheme.{u}).smallEtaleTopology (restrictGroup F U.ι))
      (Θ : SectionMap (pullback.snd h U.ι) P.obj (etaleRestrictTorsor (pullback.fst h U.ι) P').obj),
        SectionMap.IsEquivariant (G := restrictGroup F U.ι) (G' := restrictGroup F' (pullback.fst h U.ι))
          (Φ.restrict U.ι (pullback.fst h U.ι) (pullback.snd h U.ι) pullback.condition.symm) Θ) (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (P'.obj.obj (op ((Scheme.Etale.pullback h).obj W))) := by
  obtain ⟨U, hU, hxU⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  obtain ⟨P, Θ, -⟩ := H U hU
  obtain ⟨R, hR, hne⟩ := P.locallyNonempty (Scheme.Etale.top U)
  obtain ⟨W, c, w, hc, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR ⟨x, hxU⟩
  obtain ⟨y⟩ := hne c hc
  have hcw : W.hom w = (⟨x, hxU⟩ : U) := by
    have h₂ : c.left ≫ (Scheme.Etale.top (U : Scheme.{u})).hom = W.hom := MorphismProperty.Over.w c
    rw [← h₂]
    exact (Scheme.Hom.comp_apply _ _ _).trans hw
  refine ⟨(Scheme.Etale.map U.ι).obj W, w, ?_, ?_⟩
  · change (W.hom ≫ U.ι) w = x
    rw [Scheme.Hom.comp_apply, hcw]
    rfl
  let e' := pullback.fst h U.ι
  let hU' := pullback.snd h U.ι
  let p := Θ.family W y
  let M := (Scheme.Etale.pullback h).obj ((Scheme.Etale.map U.ι).obj W)
  let N := (Scheme.Etale.map e').obj ((Scheme.Etale.pullback hU').obj W)
  let j : pullback (W.hom ≫ U.ι) h ⟶ pullback h U.ι := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ W.hom) (by
    rw [← pullback.condition, Category.assoc])
  let l : pullback (W.hom ≫ U.ι) h ⟶ pullback W.hom hU' := pullback.lift (pullback.fst _ _) j (pullback.lift_snd _ _ _).symm
  have hl : l ≫ pullback.snd W.hom hU' ≫ e' = pullback.snd (W.hom ≫ U.ι) h := by
    rw [pullback.lift_snd_assoc, pullback.lift_fst]
  let q : M ⟶ N := MorphismProperty.Over.homMk l hl
  exact ⟨P'.obj.map q.op p⟩

/-- XV.1.7 (from 1.6 (ii)) for sheaves of groups: a morphism `g : X ⟶ Y` is `1`-aspherical for `L` if, for every étale `Y' ⟶ Y` and every sheaf `F` of ind-`L`-groups on
`Y'`, the sections and the `H¹` of `F` on `Y'` and on `X' = X ×_Y Y'` are the same. -/
def IsOneAsphericalMorphism (L : Set ℕ) {X Y : Scheme.{u}} (g : X ⟶ Y) : Prop :=
  ∀ ⦃Y' X' : Scheme.{u}⦄ (e : Y' ⟶ Y) [Etale e] (e' : X' ⟶ X) (g' : X' ⟶ Y'), IsPullback e' g' g e →
    ∀ (F : Y'.Etaleᵒᵖ ⥤ GrpCat.{u}) (hF : Presieve.IsSheaf Y'.smallEtaleTopology (F ⋙ forget GrpCat)), IsIndLGroupSheaf L F →
      RestrictsBijectively g' (groupSheaf hF) ∧ Function.Bijective (Scheme.H1.etalePullback g' hF)

/-- If `g ≫ e` is locally acyclic and `e` is weakly étale, then `g` is locally acyclic. -/
theorem isLocallyAcyclicFor_of_comp_weaklyEtale {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms] {X Y S : Scheme.{u}} (g : X ⟶ Y) (e : Y ⟶ S)
    [WeaklyEtale e] (hge : (g ≫ e).IsLocallyAcyclicFor P) : g.IsLocallyAcyclicFor P := by
  intro Ω _ _ x K _ _ t ht
  have he := e.isIso_strictLocalizationMap_of_weaklyEtale (x ≫ g)
  let i := strictLocalizationIsoOfEq (Category.assoc x g e)
  have h₁ : (g ≫ e).strictLocalizationMap x = g.strictLocalizationMap x ≫ e.strictLocalizationMap (x ≫ g) ≫ i.hom := e.strictLocalizationMap_comp g x
  let a := e.strictLocalizationMap (x ≫ g) ≫ i.hom
  have ha : IsIso a := inferInstance
  have h₂ : (t ≫ a).IsAlgebraicPoint := isAlgebraicPoint_comp_isIntegralHom ht a
  have h₃ := hge Ω x K (t ≫ a) h₂
  have h₄ : IsPullback (pullback.fst ((g ≫ e).strictLocalizationMap x) (t ≫ a)) (pullback.snd ((g ≫ e).strictLocalizationMap x) (t ≫ a))
      (g.strictLocalizationMap x) t := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback ((g ≫ e).strictLocalizationMap x) (t ≫ a)) (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso a).symm ?_ ?_ ?_ ?_
    · simp
    · simp
    · rw [h₁]
      simp [a]
    · simp
  exact P.prop_of_iso h₄.isoPullback h₃

/-- **XV.1.16 for sheaves of groups**: let `g : X ⟶ Y` be flat, quasi-compact and quasi-separated, and locally `0`-acyclic. If the geometric fibres of `g` are `1`-aspherical
for `L`, then `g` is `1`-aspherical for `L`. (SGA does not suppose that `g` is flat. SGA only looks at algebraic geometric points; our geometric points have values in any
separably closed field.) -/
theorem isOneAsphericalMorphism_of_isOneAspherical_fibres {L : Set ℕ} {X Y : Scheme.{u}} {g : X ⟶ Y} [Flat g] [QuasiCompact g] [QuasiSeparated g]
    (hg : g.IsLocallyZeroAcyclic) (hZ : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y), IsOneAspherical L (pullback g s)) :
    IsOneAsphericalMorphism L g := by
  intro Y' X' e _ e' g' hsq F hF hL
  have hfl : Flat g' := MorphismProperty.of_isPullback hsq ‹_›
  have hqc : QuasiCompact g' := MorphismProperty.of_isPullback hsq ‹_›
  have hqs : QuasiSeparated g' := MorphismProperty.of_isPullback hsq ‹_›
  have he' : Etale e' := MorphismProperty.of_isPullback hsq.flip ‹_›
  have hg' : g'.IsLocallyZeroAcyclic := by
    refine isLocallyAcyclicFor_of_comp_weaklyEtale g' e ?_
    rw [← hsq.w]
    exact isLocallyAcyclicFor_weaklyEtale_comp e' g hg
  have hZ' : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y'), IsOneAspherical L (pullback g' s) := fun Ω _ _ s ↦ by
    have h₁ : IsPullback (pullback.snd g' s) (pullback.fst g' s ≫ e') (s ≫ e) g := (IsPullback.of_hasPullback g' s).flip.paste_vert hsq.flip
    exact ObjectProperty.prop_of_iso (IsOneAspherical L) h₁.flip.isoPullback.symm (hZ Ω (s ≫ e))
  have hz : IsZeroAcyclic g' := isZeroAcyclic_of_connected_fibres fun K _ _ s ↦ (hZ' K s).connectedSpace
  have hgc : GeometricallyConnected g' := Scheme.Hom.geometricallyConnected_of_forall_isAlgClosed g' fun K _ _ s _ ↦ (hZ' K s).connectedSpace
  have hrb (A : Sheaf Y'.smallEtaleTopology (Type u)) : RestrictsBijectively g' A := RestrictsBijectively.of_geometricallyConnected g' A
  refine ⟨hrb _, ExposeXII.injective_H1_etalePullback g' hF hrb, fun c ↦ ?_⟩
  obtain ⟨P', rfl⟩ := H1.mk_surjective c
  have hF' := isSheaf_etalePullbackGroup g' hF
  have HΦ := SectionMap.isInverseImage_unitGroup (m := g') hF
  have hΦ := SectionMap.isGroupMap_unitGroup (m := g') hF
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_of_locally_nonempty hF hF' HΦ hΦ hz P' (exists_section_of_affine (Φ := SectionMap.unitGroup g' hF) P' fun U hU ↦ by
    -- the case of an affine open subset
    have hUa : IsAffine (U : Scheme.{u}) := hU
    let b := pullback.snd g' U.ι
    have hb : IsPullback (pullback.fst g' U.ι) b g' U.ι := .of_hasPullback _ _
    have hfl' : Flat b := inferInstance
    have hqc' : QuasiCompact b := inferInstance
    have hqs' : QuasiSeparated b := inferInstance
    have hb₀ : b.IsLocallyZeroAcyclic := by
      refine isLocallyAcyclicFor_of_comp_weaklyEtale b U.ι ?_
      rw [← hb.w]
      exact isLocallyAcyclicFor_weaklyEtale_comp (pullback.fst g' U.ι) g' hg'
    have hbZ : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U), IsOneAspherical L (pullback b s) := fun Ω _ _ s ↦ by
      have h₁ : IsPullback (pullback.snd b s) (pullback.fst b s ≫ pullback.fst g' U.ι) (s ≫ U.ι) g' := (IsPullback.of_hasPullback b s).flip.paste_vert hb.flip
      exact ObjectProperty.prop_of_iso (IsOneAspherical L) h₁.flip.isoPullback.symm (hZ' Ω (s ≫ U.ι))
    exact exists_torsor_of_isOneAspherical_fibres (F := restrictGroup F U.ι) (F' := restrictGroup (etalePullbackGroup g' hF) (pullback.fst g' U.ι))
      (isSheaf_restrictGroup hF U.ι) (isSheaf_restrictGroup hF' (pullback.fst g' U.ι)) (HΦ.restrict U.ι (pullback.fst g' U.ι) b hb.w.symm)
      (hΦ.restrict U.ι (pullback.fst g' U.ι) b hb.w.symm) hb₀ hbZ (fun V hV ↦ hL ((Scheme.Etale.map U.ι).obj V) hV)
      (etaleRestrictTorsor (pullback.fst g' U.ι) P'))
  refine ⟨P.class, ?_⟩
  change (Scheme.etalePullbackTorsor g' hF P).class = _
  exact (Torsor.class_eq_class_iff _ _).2 (SectionMap.nonempty_torsorIso HΦ hΦ (SectionMap.isEquivariant_unitTorsor hF P) hΘ)

/-- Let `M' ⟶ M` be flat, quasi-compact and geometrically connected. If `M'` is `1`-aspherical for `L`, then so is `M`. -/
theorem isOneAspherical_of_isPullback_of_geometricallyConnected {L : Set ℕ} {M M' : Scheme.{u}} (h : M' ⟶ M) [Flat h] [QuasiCompact h] [GeometricallyConnected h]
    [Surjective h] (hM' : IsOneAspherical L M') : IsOneAspherical L M := by
  have hc' := hM'.connectedSpace
  have hc : ConnectedSpace M := h.surjective.connectedSpace h.continuous
  refine isOneAspherical_of_forall_torsor fun C _ hC P ↦ ?_
  obtain ⟨P', Θ, -, hP'⟩ := SectionMap.exists_torsor_toSheaf (m := h) (isSheaf_locConstGroup M C) (isSheaf_locConstGroup M' C) (isInverseImage_lcMap (C := C) h)
    (isGroupMap_lcMap (C := C) h) P
  obtain ⟨x⟩ := nonempty_section_of_isOneAspherical (isSheaf_locConstGroup M' C) (locConstConstantGroup M' C) hC hM' P'
  have hx : P'.toSheaf.obj.obj (op (Scheme.Etale.top M')) := x
  rw [hP'] at hx
  obtain ⟨y, -⟩ := (RestrictsBijectively.of_geometricallyConnected h P.toSheaf).2 hx
  exact ⟨y⟩

/-- Let `g : X ⟶ Y` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with `Y` quasi-compact and quasi-separated. If `Y` and the geometric fibres of `g` are
`1`-aspherical for `L`, then so is `X`. -/
theorem isOneAspherical_of_fibres {L : Set ℕ} {X Y : Scheme.{u}} {g : X ⟶ Y} [Flat g] [QuasiCompact g] [QuasiSeparated g] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (hg : g.IsLocallyZeroAcyclic) (hZ : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y), IsOneAspherical L (pullback g s))
    (hY : IsOneAspherical L Y) : IsOneAspherical L X := by
  have hYc := hY.connectedSpace
  have hz : IsZeroAcyclic g := isZeroAcyclic_of_connected_fibres fun K _ _ s ↦ (hZ K s).connectedSpace
  have hc : ConnectedSpace X := by
    have hW : ConnectedSpace ↥(Scheme.Etale.top Y).left := hYc
    have h₁ : ConnectedSpace ↥(pullback (𝟙 Y) g : Scheme.{u}) := connectedSpace_pullback_of_isZeroAcyclic hz (Scheme.Etale.top Y)
    exact ObjectProperty.prop_of_iso (fun Z : Scheme.{u} ↦ ConnectedSpace Z) (asIso (pullback.snd (𝟙 Y) g)) h₁
  refine isOneAspherical_of_forall_torsor fun C _ hC P' ↦ ?_
  obtain ⟨P, Θ, -⟩ := exists_torsor_of_isOneAspherical_fibres (isSheaf_locConstGroup Y C) (isSheaf_locConstGroup X C) (isInverseImage_lcMap (C := C) g)
    (isGroupMap_lcMap (C := C) g) hg hZ (isIndLGroupSheaf_of_constantGroup (isSheaf_locConstGroup Y C) (locConstConstantGroup Y C) hC.isIndLGroup) P'
  obtain ⟨x⟩ := nonempty_section_of_isOneAspherical (isSheaf_locConstGroup Y C) (locConstConstantGroup Y C) hC hY P
  exact ⟨Θ.app (W := Scheme.Etale.top Y) (V := Scheme.Etale.top X) g ((Category.comp_id g).trans (Category.id_comp g).symm) x⟩

end SGA.SGA4.ExposeXV
