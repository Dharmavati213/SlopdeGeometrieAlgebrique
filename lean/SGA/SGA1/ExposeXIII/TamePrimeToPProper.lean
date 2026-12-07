/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TamePrimeToPLEZero

/-!
# SGA 1, Exposé XIII, 2.4 1): sheaves of groups prime to the residue characteristics, in dimension `≤ 1`

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, `i : U ⟶ X`, and `F` a sheaf of groups
on `U`, locally constant with finite values, tamely ramified, and prime to the residue characteristics (XIII 2.3 b)).

* `isCohomologicallyProperLEOneGroup_of_isPrimeToResidueChars`: `(F, i)` is cohomologically proper relative to `S` in dimension `≤ 1`.

This is the last assertion of XIII 2.4 1), in case b). The proof is that of SGA: near a point of the divisor, torsors on `U'` come from
torsors on `U` (`exists_torsor_near_of_isTamelyRamifiedSheaf`); near a point of `U'`, torsors are trivial.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section SectionMap

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))

/-- The map of sections from `G` to its inverse image on a scheme `T₁` étale over `X'`. -/
noncomputable def unitGroupOn (h : X' ⟶ X) {T₁ : Scheme.{u}} (e₁ : T₁ ⟶ X') [Etale e₁] :
    SectionMap (e₁ ≫ h) (G ⋙ forget GrpCat) (restrictGroup (Scheme.etalePullbackGroup h hG) e₁ ⋙ forget GrpCat) :=
  (SectionMap.unitGroup h hG).restrictTarget e₁ (e₁ ≫ h) rfl

lemma isInverseImage_unitGroupOn {T₁ : Scheme.{u}} (e₁ : T₁ ⟶ X') [Etale e₁] : (unitGroupOn hG h e₁).IsInverseImage :=
  (SectionMap.isInverseImage_unitGroup (m := h) hG).restrictTarget e₁ (e₁ ≫ h) rfl

lemma isGroupMap_unitGroupOn {T₁ : Scheme.{u}} (e₁ : T₁ ⟶ X') [Etale e₁] : (unitGroupOn hG h e₁).IsGroupMap :=
  (SectionMap.isGroupMap_unitGroup (m := h) hG).restrictTarget e₁ (e₁ ≫ h) rfl

variable {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a] {m : T' ⟶ T}
  (w : m ≫ e = a ≫ e₁ ≫ h)

lemma unitGroupOn_restrict_gapp (W : T.Etale) (g : (restrictGroup G e).obj (op W)) :
    SectionMap.gapp (G := restrictGroup G e) (G' := (Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      ((unitGroupOn hG h e₁).restrict e a m w) (V := (Scheme.Etale.pullback m).obj W) (pullback.fst W.hom m) pullback.condition g =
        inverseImageGroupMap hG w W g :=
  SectionMap.ofFamily_app _ (Scheme.isInverseImageMap_unit h (PresheafOfGroups.toSheaf G hG)).naturality _ _
    (inverseImageProj w W) (pullback.lift_fst _ _ _) g

/-- An equivariant map of sections gives the data that make a torsor an inverse image. -/
noncomputable def torsorInverseImageMapOfSectionMap {P : Torsor T.smallEtaleTopology (restrictGroup G e)}
    {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    (Θ : SectionMap m P.obj (etaleRestrictTorsor a P').obj)
    (hΘ : SectionMap.IsEquivariant (G := restrictGroup G e)
      (G' := (Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      ((unitGroupOn hG h e₁).restrict e a m w) (P := P) (P' := etaleRestrictTorsor a P') Θ) : TorsorInverseImageMap hG w P P' where
  app W x := Θ.family W x
  naturality φ x := Θ.family_naturality φ x
  map_smul W g x := by
    refine (hΘ _ _ g x).trans ?_
    rw [unitGroupOn_restrict_gapp hG w W g]
    rfl

/-- A torsor with a section is the inverse image of the trivial torsor. -/
noncomputable def torsorInverseImageMapTrivial {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    (σ : P'.obj.obj (op (Scheme.Etale.mk a))) :
    TorsorInverseImageMap hG w (Torsor.trivial _ _ (isSheaf_restrictGroup hG e)) P' :=
  let r (W : T.Etale) : (Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W) ⟶ Scheme.Etale.mk a :=
    MorphismProperty.Over.homMk ((Scheme.Etale.pullback m).obj W).hom rfl
  have hr {V V' : T.Etale} (φ : V' ⟶ V) : (Scheme.Etale.map a).map ((Scheme.Etale.pullback m).map φ) ≫ r V = r V' :=
    MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w ((Scheme.Etale.pullback m).map φ))
  { app := fun V x ↦ inverseImageGroupMap hG w V (show (restrictGroup G e).obj (op V) from x) • P'.obj.map (r V).op σ
    naturality := fun {V V'} φ x ↦ by
      rw [P'.map_smul', map_inverseImageGroupMap]
      congr 1
      rw [← Functor.map_comp_apply, ← op_comp, hr]
    map_smul := fun V g' x ↦ by
      rw [Torsor.trivial_smul, smul_smul, ← map_mul] }

end SectionMap

section TwoStep

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
  {T T₂ T₁ T'₁ T' : Scheme.{u}} {u : T ⟶ X} [Etale u] {v : T₂ ⟶ T} [Etale v] {e₁ : T₁ ⟶ X'} [Etale e₁] {u' : T'₁ ⟶ T₁} [Etale u']
  {v' : T' ⟶ T'₁} [Etale v'] {hT : T'₁ ⟶ T} (hu : hT ≫ u = u' ≫ e₁ ≫ h) {m : T' ⟶ T₂} (hm : m ≫ v = v' ≫ hT)

/-- An equivariant map of sections, when the schemes are étale over `X` and `X'` in two steps. -/
lemma isEquivariant_restrictTwice (w : m ≫ v ≫ u = (v' ≫ u') ≫ e₁ ≫ h)
    {P : Torsor T₂.smallEtaleTopology (restrictGroup (restrictGroup G u) v)}
    {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    {Θ : SectionMap m P.obj (etaleRestrictTorsor v' (etaleRestrictTorsor u' P')).obj}
    (hΘ : SectionMap.IsEquivariant (G := restrictGroup (restrictGroup G u) v)
      (G' := (Scheme.Etale.map v').op ⋙ (Scheme.Etale.map u').op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      (((unitGroupOn hG h e₁).restrict u u' hT hu).restrict v v' m hm) (P := P)
      (P' := etaleRestrictTorsor v' (etaleRestrictTorsor u' P')) Θ) :
    SectionMap.IsEquivariant (G := restrictGroup G (v ≫ u))
      (G' := (Scheme.Etale.map (v' ≫ u')).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      ((unitGroupOn hG h e₁).restrict (v ≫ u) (v' ≫ u') m w) (P := P.ofGroupHom (restrictGroupComp G u v).hom)
      (P' := etaleRestrictTorsor (v' ≫ u') P') (Θ.postcomp (Scheme.restrictTwice u' v' (v' ≫ u') rfl P'.obj)) := fun W N k hk g x ↦ by
  let i : (Scheme.Etale.map u).obj ((Scheme.Etale.map v).obj W) ⟶ (Scheme.Etale.map (v ≫ u)).obj W :=
    MorphismProperty.Over.homMk (𝟙 W.left) (by
      refine (Category.id_comp _).trans ?_
      exact (Category.assoc _ _ _).symm)
  let j := Scheme.Etale.mapCompHom u' v' (v' ≫ u') rfl N
  have h₁ := hΘ k hk (G.map i.op g) x
  refine (congrArg (P'.obj.map j.op) h₁).trans ((P'.map_smul' j.op _ _).trans (congrArg (· • _) ?_))
  let Υ := SectionMap.unitGroup h hG
  -- both sides are the image of `g` along `k`
  have hk₀ : k ≫ ((Scheme.Etale.map (v ≫ u)).obj W).hom =
      ((Scheme.Etale.map e₁).obj ((Scheme.Etale.map (v' ≫ u')).obj N)).hom ≫ h := by
    change k ≫ W.hom ≫ v ≫ u = ((N.hom ≫ v' ≫ u') ≫ e₁) ≫ h
    rw [reassoc_of% hk, w]
    simp only [Category.assoc]
  have hk₁ : k ≫ ((Scheme.Etale.map u).obj ((Scheme.Etale.map v).obj W)).hom =
      ((Scheme.Etale.map e₁).obj ((Scheme.Etale.map u').obj ((Scheme.Etale.map v').obj N))).hom ≫ h := by
    change k ≫ (W.hom ≫ v) ≫ u = (((N.hom ≫ v') ≫ u') ≫ e₁) ≫ h
    rw [Category.assoc, reassoc_of% hk, w]
    simp only [Category.assoc]
  have hk₂ : k ≫ ((Scheme.Etale.map (v ≫ u)).obj W).hom =
      ((Scheme.Etale.map e₁).obj ((Scheme.Etale.map u').obj ((Scheme.Etale.map v').obj N))).hom ≫ h := by
    rw [hk₀]
    change ((N.hom ≫ v' ≫ u') ≫ e₁) ≫ h = (((N.hom ≫ v') ≫ u') ≫ e₁) ≫ h
    simp only [Category.assoc]
  have e₁' := Υ.app_map (W := (Scheme.Etale.map (v ≫ u)).obj W) (W' := (Scheme.Etale.map u).obj ((Scheme.Etale.map v).obj W))
    (V := (Scheme.Etale.map e₁).obj ((Scheme.Etale.map u').obj ((Scheme.Etale.map v').obj N))) k hk₁ i k hk₂ (Category.comp_id k) g
  have e₂ := Υ.map_app (W := (Scheme.Etale.map (v ≫ u)).obj W)
    (V := (Scheme.Etale.map e₁).obj ((Scheme.Etale.map u').obj ((Scheme.Etale.map v').obj N)))
    (V' := (Scheme.Etale.map e₁).obj ((Scheme.Etale.map (v' ≫ u')).obj N)) k hk₂ ((Scheme.Etale.map e₁).map j) k hk₀
    (Category.id_comp k) g
  exact (congrArg ((Scheme.etalePullbackGroup h hG).map ((Scheme.Etale.map e₁).map j).op) e₁').trans e₂

/-- An inverse image of torsors, when the schemes are étale over `X` and `X'` in two steps. -/
lemma nonempty_torsorInverseImageMap_of_two_steps (w : m ≫ v ≫ u = (v' ≫ u') ≫ e₁ ≫ h)
    {P : Torsor T₂.smallEtaleTopology (restrictGroup (restrictGroup G u) v)}
    {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    (Θ : SectionMap m P.obj (etaleRestrictTorsor v' (etaleRestrictTorsor u' P')).obj)
    (hΘ : SectionMap.IsEquivariant (G := restrictGroup (restrictGroup G u) v)
      (G' := (Scheme.Etale.map v').op ⋙ (Scheme.Etale.map u').op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      (((unitGroupOn hG h e₁).restrict u u' hT hu).restrict v v' m hm) (P := P)
      (P' := etaleRestrictTorsor v' (etaleRestrictTorsor u' P')) Θ) :
    Nonempty (TorsorInverseImageMap hG w (P.ofGroupHom (restrictGroupComp G u v).hom) P') := by
  exact ⟨torsorInverseImageMapOfSectionMap hG w _ (isEquivariant_restrictTwice hG hu hm w hΘ)⟩

end TwoStep

section Chart

variable {X : Scheme.{u}} {Y : Set X} {U : X.Opens}

/-- The range of an open immersion which is the inverse image of `U`, on a chart where the divisor has equations `fᵢ`. -/
lemma range_eq_iInf_basicOpen (hU : (U : Set X) = Yᶜ) {W A : Scheme.{u}} (e : W ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
    (hYe : e ⁻¹' Y = ⋃ j, W.zeroLocus {f j}) (i : A ⟶ W) (hi : ∀ z, z ∈ Set.range i ↔ e z ∈ U) :
    Set.range i = (⨅ j, W.basicOpen (f j) : W.Opens) := by
  ext z
  have h₂ : e z ∈ U ↔ z ∉ e ⁻¹' Y := by
    rw [← SetLike.mem_coe, hU]
    rfl
  rw [hi, h₂, hYe, Set.mem_iUnion, not_exists, Opens.coe_iInf, Set.mem_iInter]
  refine forall_congr' fun j ↦ ?_
  rw [Scheme.zeroLocus_singleton]
  exact not_not

lemma IsTameNear.of_iso {X S U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ : Spec (.of Ω) ⟶ X} {ι : Type}
    {f : ι → Γ(X, ⊤)} {p : X ⟶ S} {i : U ⟶ X} [IsOpenImmersion i] {hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)}
    {A B : Sheaf U.smallEtaleTopology (Type u)} (e : A ≅ B) (h : IsTameNear ξ p hi A) : IsTameNear ξ p hi B :=
  IsTamelyRamifiedSheaf.of_iso ((etalePullback _).mapIso e) h

end Chart

section Nbhd

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- An étale neighbourhood of a geometric point contains its image. -/
lemma imagePoint_mem_range_nbhd (k : ξ.AffineEtaleNbhd) : ξ.imagePoint ∈ Set.range k.nbhd.hom := by
  have h₁ : k.point.left ≫ k.nbhd.hom = ξ := Over.w k.point
  refine ⟨k.point.left (IsLocalRing.closedPoint Ω), ?_⟩
  refine (Scheme.Hom.comp_apply k.point.left k.nbhd.hom _).symm.trans ?_
  rw [h₁]
  rfl

end Nbhd

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTamelyRamifiedSheaf p Y U (groupSheaf hF))
  (hprime : IsPrimeToResidueChars p Y U (groupSheaf hF))

/-- The inverse image of a sheaf of groups, as a sheaf of sets. -/
lemma nonempty_groupSheaf_iso {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat)) (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ forget GrpCat))
    {Φ : SectionMap m (G ⋙ forget GrpCat) (G' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) :
    Nonempty ((etalePullback m).obj (groupSheaf hG) ≅ groupSheaf hG') := by
  have H₁ : Scheme.IsInverseImageMap m (groupSheaf hG).obj (groupSheaf hG').obj Φ.family := H.isInverseImageMap
  exact ⟨asIso H₁.toHom⟩

include hU hY hfin htame hprime in
/-- XIII 2.4 1), surjectivity of `a₁`, case b), for a group prime to the residue characteristics. -/
theorem isSurjectiveBaseChangeR1_of_isPrimeToResidueChars : IsSurjectiveBaseChangeR1 p U.ι hF := by
  intro S' X' U' t p' g h i' hX hU' X₁ U₁ e₁ _ e'₁ _ f₁ hsq P' y'
  have hi' : IsOpenImmersion i' := MorphismProperty.of_isPullback hU' inferInstance
  have hf₁ : IsOpenImmersion f₁ := MorphismProperty.of_isPullback hsq inferInstance
  have hrange (z : X₁) : z ∈ Set.range f₁ ↔ g (e₁ z) ∈ U := by
    constructor
    · rintro ⟨y, rfl⟩
      have h₁ : g (e₁ (f₁ y)) = U.ι (h (e'₁ y)) := by
        have h₂ : e₁ (f₁ y) = i' (e'₁ y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
        rw [h₂, ← Scheme.Hom.comp_apply, ← hU'.w, Scheme.Hom.comp_apply]
      rw [h₁]
      exact (h (e'₁ y)).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hU' ⟨g (e₁ z), hz⟩ (e₁ z) rfl
      obtain ⟨y₁, -, hy₁⟩ := Scheme.exists_preimage_of_isPullback hsq y z hy
      exact ⟨y₁, hy₁⟩
  by_cases hy : g (e₁ y') ∈ Y
  swap
  · -- off the divisor
    have hyU : g (e₁ y') ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact hy
    obtain ⟨z, hz⟩ := (hrange y').mpr hyU
    obtain ⟨V, c, v, ⟨σ⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P'.nonemptySieve_mem (Scheme.Etale.top U₁)) z
    let Vs : Scheme.{u} := V.left
    let vh : Vs ⟶ U₁ := V.hom
    have hV : Etale vh := V.prop
    have hVe : Scheme.Etale.mk vh ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp [vh])
    have hVz : vh v = z := by
      have h₁ : c.left = vh := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
      exact congr($h₁.symm v).trans hv
    have hb : (vh ≫ e'₁ ≫ h) ≫ U.ι = (vh ≫ f₁) ≫ e₁ ≫ g := by
      simp only [Category.assoc, hU'.w, reassoc_of% hsq.w]
    have hk₁ : IsPullback (𝟙 (U : Scheme.{u})) (𝟙 _) U.ι U.ι := IsKernelPair.id_of_mono U.ι
    have hk₂ : IsPullback vh (𝟙 Vs) f₁ (vh ≫ f₁) := by
      have h₁ : IsPullback vh (𝟙 Vs) (𝟙 U₁) vh := IsPullback.of_vert_isIso ⟨by simp⟩
      have h₂ := h₁.paste_horiz (IsKernelPair.id_of_mono f₁)
      have h₃ : vh ≫ 𝟙 U₁ = vh := Category.comp_id vh
      rwa [h₃] at h₂
    refine ⟨U, U, U.ι, inferInstance, 𝟙 _, inferInstance, 𝟙 _, hk₁, Torsor.trivial _ _ (isSheaf_restrictGroup hF (𝟙 _)), Vs, Vs,
      vh ≫ f₁, inferInstance, vh ≫ e'₁ ≫ h, hb, vh, hV, 𝟙 _, hk₂, vh ≫ e'₁ ≫ h,
      (Category.comp_id _).trans (Category.id_comp _).symm, Category.comp_id _, ⟨v, ?_⟩,
      ⟨torsorInverseImageMapTrivial hF _ (P'.obj.map hVe.hom.op σ)⟩⟩
    exact (Scheme.Hom.comp_apply vh f₁ v).trans ((congrArg f₁ hVz).trans hz)
  · -- near the divisor: a chart
    obtain ⟨α, Wα, wα, hwα, hcov, hloc⟩ := id hY
    obtain ⟨α₀, w₀, hw₀⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (g (e₁ y')) :)
    obtain ⟨ι, _, f, hf, hYW⟩ := hloc α₀
    let W := Wα α₀
    let eW : W ⟶ X := wα α₀
    have heW : Etale eW := hwα α₀
    let W₁ := pullback eW (e₁ ≫ g)
    let gW : W₁ ⟶ W := pullback.fst eW (e₁ ≫ g)
    let aW : W₁ ⟶ X₁ := pullback.snd eW (e₁ ≫ g)
    have hgW : gW ≫ eW = aW ≫ e₁ ≫ g := pullback.condition
    obtain ⟨w₁, -, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := eW) (g := e₁ ≫ g) w₀ y'
      (hw₀.trans (Scheme.Hom.comp_apply _ _ _).symm)
    -- the divisor on `W₁`
    have hf' : IsStrictNormalCrossings (aW ≫ e₁ ≫ p') (pullbackFunctions gW f) := by
      let W₂ := pullback eW g
      let n : W₁ ⟶ W₂ := pullback.lift gW (aW ≫ e₁) (by rw [hgW, Category.assoc])
      have hn₁ : n ≫ pullback.fst eW g = gW := pullback.lift_fst _ _ _
      have hn₂ : n ≫ pullback.snd eW g = aW ≫ e₁ := pullback.lift_snd _ _ _
      have hn : IsPullback n aW (pullback.snd eW g) e₁ := by
        refine IsPullback.of_right (h₁₂ := pullback.fst eW g) (h₂₂ := g) (v₁₃ := eW) ?_ hn₂ (IsPullback.of_hasPullback eW g).flip.flip
        rw [hn₁]
        exact IsPullback.of_hasPullback eW (e₁ ≫ g)
      have hnet : Etale n := MorphismProperty.of_isPullback hn.flip inferInstance
      have hsq₂ : IsPullback (pullback.fst eW g) (pullback.snd eW g ≫ p') (eW ≫ p) t :=
        (IsPullback.of_hasPullback eW g).paste_vert hX
      have h₁ := (hf.of_isPullback hsq₂).comp_etale n
      rw [reassoc_of% hn₂] at h₁
      have h₂ : (fun j ↦ n.appTop ((pullback.fst eW g).appTop (f j))) = pullbackFunctions gW f := by
        funext j
        change (((pullback.fst eW g).appTop ≫ n.appTop) (f j)) = gW.appTop (f j)
        rw [← Scheme.Hom.comp_appTop, hn₁]
      rwa [h₂] at h₁
    have hYW₁ : (gW ≫ eW) ⁻¹' Y = ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j} := by
      ext z
      have h₁ : z ∈ (gW ≫ eW) ⁻¹' Y ↔ gW z ∈ eW ⁻¹' Y := by
        rw [Set.mem_preimage, Scheme.Hom.comp_apply]
        rfl
      rw [h₁, hYW, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
    -- the point
    let ξ' := geometricPointAt W₁ w₁
    have hξ' : ξ'.imagePoint = w₁ := imagePoint_geometricPointAt w₁
    have hξ : (ξ' ≫ gW).imagePoint ∈ ⋃ j, W.zeroLocus {f j} := by
      rw [← hYW, Scheme.Hom.imagePoint_comp, hξ']
      have h₁ : eW (gW w₁) = g (e₁ y') := by
        rw [← Scheme.Hom.comp_apply, hgW, Scheme.Hom.comp_apply, hw₁, Scheme.Hom.comp_apply]
      change eW (gW w₁) ∈ Y
      rw [h₁]
      exact hy
    -- the open subsets
    let u := pullback.fst U.ι eW
    let i := pullback.snd U.ι eW
    let u' := pullback.fst f₁ aW
    let i'W := pullback.snd f₁ aW
    have hi : Set.range i = (⨅ j, W.basicOpen (f j) : W.Opens) := range_eq_iInf_basicOpen hU eW hYW i fun z ↦ by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      rfl
    have hi'W : Set.range i'W = (⨅ j, W₁.basicOpen (pullbackFunctions gW f j) : W₁.Opens) :=
      range_eq_iInf_basicOpen hU (gW ≫ eW) hYW₁ i'W fun z ↦ by
        rw [Scheme.Pullback.range_snd, Set.mem_preimage, hrange, hgW, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    let hW : pullback f₁ aW ⟶ pullback U.ι eW := pullback.lift (u' ≫ e'₁ ≫ h) (i'W ≫ gW) (by
      have h₁ : u' ≫ f₁ = i'W ≫ aW := pullback.condition
      simp only [Category.assoc, hU'.w, hgW, reassoc_of% hsq.w, reassoc_of% h₁])
    have hWu : hW ≫ u = u' ≫ e'₁ ≫ h := pullback.lift_fst _ _ _
    have hWi : hW ≫ i = i'W ≫ gW := pullback.lift_snd _ _ _
    have hui : u ≫ U.ι = i ≫ eW := pullback.condition
    have hu'i : u' ≫ f₁ = i'W ≫ aW := pullback.condition
    -- the groups
    have hF₁ := isSheaf_restrictGroup hF u
    have hF' := isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e'₁) u'
    let Φ := (unitGroupOn hF h e'₁).restrict u u' hW hWu
    have H : Φ.IsInverseImage := (isInverseImage_unitGroupOn hF e'₁).restrict u u' hW hWu
    have hΦ : SectionMap.IsGroupMap (G := restrictGroup F u)
        (G' := restrictGroup (restrictGroup (Scheme.etalePullbackGroup h hF) e'₁) u') Φ :=
      (isGroupMap_unitGroupOn hF e'₁).restrict u u' hW hWu
    let i₁ : (etalePullback u).obj (groupSheaf hF) ≅ groupSheaf hF₁ := (Scheme.etalePullbackIsoRestrict u).app (groupSheaf hF)
    have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) := (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin u).of_iso i₁
    obtain ⟨i₂⟩ := nonempty_groupSheaf_iso hF₁ hF' H
    have ht₁ : IsTameNear (ξ' ≫ gW) (eW ≫ p) hi (groupSheaf hF₁) :=
      (isTameNear_of_isTamelyRamifiedSheaf hY hfin htame eW hYW hi u hui (ξ' ≫ gW)).of_iso i₁
    have ht' : IsTameNear ξ' (aW ≫ e₁ ≫ p') hi'W (groupSheaf hF') :=
      (IsTameNear.of_baseChange gW ξ' hf hf' hξ hi hi'W hWi hfin₁ ht₁).of_iso i₂
    -- the condition on the ranks
    let c := complementToOpen ξ' hi'W ≫ u' ≫ e'₁ ≫ h
    have hc : c ≫ U.ι = (complementOpens ξ' (pullbackFunctions gW f)).ι ≫ (ξ'.fromSpecStrictLocalization ≫ aW ≫ e₁) ≫ g := by
      have h₁ := complementToOpen_comp ξ' hi'W
      calc c ≫ U.ι = complementToOpen ξ' hi'W ≫ u' ≫ e'₁ ≫ h ≫ U.ι := by simp only [c, Category.assoc]
        _ = complementToOpen ξ' hi'W ≫ (u' ≫ f₁) ≫ e₁ ≫ g := by simp only [Category.assoc, hU'.w, reassoc_of% hsq.w]
        _ = (complementToOpen ξ' hi'W ≫ i'W) ≫ aW ≫ e₁ ≫ g := by simp only [hu'i, Category.assoc]
        _ = _ := by rw [h₁]; simp only [Category.assoc]
    have hp' : IsPrimeToResidueChars (ξ'.fromSpecStrictLocalization ≫ aW ≫ e₁ ≫ p')
        (ξ'.fromSpecStrictLocalization ⁻¹' ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j}) (complementOpens ξ' (pullbackFunctions gW f))
        ((etalePullback c).obj (groupSheaf hF)) := by
      refine hprime.of_weaklyEtale hY hfin hX (ξ'.fromSpecStrictLocalization ≫ aW ≫ e₁) (by simp only [Category.assoc]) ?_ c hc
      rw [← hYW₁, hgW]
      rfl
    let i₃ : (etalePullback c).obj (groupSheaf hF) ≅ (etalePullback (complementToOpen ξ' hi'W)).obj (groupSheaf hF') :=
      ((Scheme.etalePullbackComp (complementToOpen ξ' hi'W) (u' ≫ e'₁ ≫ h)).app _).symm ≪≫
        (etalePullback (complementToOpen ξ' hi'W)).mapIso (((eqToIso (by rw [hWu]) : (etalePullback (u' ≫ e'₁ ≫ h)).obj (groupSheaf hF) ≅
          (etalePullback (hW ≫ u)).obj (groupSheaf hF))) ≪≫ ((Scheme.etalePullbackComp hW u).app _).symm ≪≫
            (etalePullback hW).mapIso i₁ ≪≫ i₂)
    -- the torsor is tame near the point, so it comes from `U`
    have hPt : IsTameNear ξ' (aW ≫ e₁ ≫ p') hi'W (etaleRestrictTorsor u' P').toSheaf :=
      isTameNear_torsor ξ' hf' hi'W hF' ht' (hp'.of_iso i₃) _
    obtain ⟨k, P, l, b, m, hm, Θ, hb, hmb, -, hΘ, -⟩ := exists_torsor_near_of_isTamelyRamifiedSheaf gW ξ' hf hf' hξ hi hi'W hWi hF₁ hF'
      H hΦ hfin₁ ht₁ (etaleRestrictTorsor u' P') hPt
    have hke : Etale k.nbhd.hom := k.nbhd.prop
    have hle : Etale l.nbhd.hom := l.nbhd.prop
    have hw : m ≫ nbhdSnd i k ≫ u = (nbhdSnd i'W l ≫ u') ≫ e'₁ ≫ h := by
      rw [reassoc_of% hm, hWu, Category.assoc]
    have hsq₁ : IsPullback (nbhdSnd i k ≫ u) (nbhdFst i k) U.ι (k.nbhd.hom ≫ eW) :=
      (IsPullback.of_hasPullback k.nbhd.hom i).flip.paste_horiz (IsPullback.of_hasPullback U.ι eW)
    have hsq₂ : IsPullback (nbhdSnd i'W l ≫ u') (nbhdFst i'W l) f₁ (l.nbhd.hom ≫ aW) :=
      (IsPullback.of_hasPullback l.nbhd.hom i'W).flip.paste_horiz (IsPullback.of_hasPullback f₁ aW)
    refine ⟨k.nbhd.left, _, k.nbhd.hom ≫ eW, inferInstance, nbhdSnd i k ≫ u, inferInstance, nbhdFst i k, hsq₁,
      P.ofGroupHom (restrictGroupComp F u (nbhdSnd i k)).hom, l.nbhd.left, _, l.nbhd.hom ≫ aW, inferInstance, b, ?_,
      nbhdSnd i'W l ≫ u', inferInstance, nbhdFst i'W l, hsq₂, m, hmb, hw, ?_,
      nonempty_torsorInverseImageMap_of_two_steps hF hWu hm hw Θ hΘ⟩
    · rw [reassoc_of% hb, hgW, Category.assoc]
    · obtain ⟨z, hz⟩ := imagePoint_mem_range_nbhd ξ' l
      exact ⟨z, (Scheme.Hom.comp_apply l.nbhd.hom aW z).trans ((congrArg aW (hz.trans hξ')).trans hw₁)⟩

include hU hY hfin htame hprime in
/-- **XIII 2.4 1), last assertion, case b)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`,
`U = X - Y`, and `F` a sheaf of groups on `U`, locally constant with finite values, tamely ramified along `Y` relative to `S`, and
prime to the residue characteristics of `S` (XIII 2.3 b)). Then `(F, i)` is cohomologically proper relative to `S` in dimension `≤ 1`,
for `i : U ⟶ X` the inclusion. `S` is arbitrary. As in the rest of §1, dimension `≤ 1` is the form (ii) of XIII 1.3.1. -/
theorem isCohomologicallyProperLEOneGroup_of_isPrimeToResidueChars : IsCohomologicallyProperLEOneGroup p U.ι hF :=
  isCohomologicallyProperLEOneGroup_iff_homSheaf.mpr
    ⟨fun _ _ e _ e' _ f₁ hsq P Q ↦
      isCohomologicallyProperLEZero_homSheaf_of_isPrimeToResidueChars hU hY hF hfin htame hprime e e' f₁ hsq P Q,
      isSurjectiveBaseChangeR1_of_isPrimeToResidueChars hU hY hF hfin htame hprime⟩

end Main

end SGA.SGA1.ExposeXIII
