/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMap
import SGA.Foundations.Etale.TorsorUnit

/-!
# Inverse images of torsors, by maps of sections

Let `Φ` be a map of sections from a sheaf of groups `G` on `T` to a sheaf of groups `G'` on `T'`, along `m : T' ⟶ T`, which makes
`G'` the inverse image of `G`. A torsor `P'` under `G'` is the inverse image of a torsor `P` under `G` as soon as there is an
equivariant map of sections from `P` to `P'` (`SectionMap.IsEquivariant`).

* `SectionMap.nonempty_torsorIso`: two inverse images of `P` are isomorphic.
* `SectionMap.exists_torsor`: every torsor has an inverse image.
* `SectionMap.exists_desc`: if `P'` is the inverse image of `P` on `T'`, and `P''` the inverse image of `P` on `T''`, then `P''` is
  the inverse image of `P'`, for `T'' ⟶ T' ⟶ T`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme.SectionMap

variable {T T' T'' : Scheme.{u}} {m : T' ⟶ T} {m' : T'' ⟶ T'} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {G'' : T''.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A map of sections between sheaves of groups, as a map between groups. -/
def gapp (Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)) {W : T.Etale} {V : T'.Etale}
    (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (g : G.obj (op W)) : G'.obj (op V) :=
  Φ.app k hk g

/-- A map of sections between sheaves of groups which is compatible with the products. -/
def IsGroupMap (Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)) : Prop :=
  ∀ ⦃W : T.Etale⦄ ⦃V : T'.Etale⦄ (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (g h : G.obj (op W)),
    Φ.gapp k hk (g * h) = Φ.gapp k hk g * Φ.gapp k hk h

/-- A map of sections between torsors which is compatible with the actions. -/
def IsEquivariant (Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat))
    {P : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'} (Θ : SectionMap m P.obj P'.obj) : Prop :=
  ∀ ⦃W : T.Etale⦄ ⦃V : T'.Etale⦄ (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (g : G.obj (op W)) (x : P.obj.obj (op W)),
    Θ.app k hk (g • x) = Φ.gapp k hk g • Θ.app k hk x

variable {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)}
  {Φ' : SectionMap m' (G' ⋙ CategoryTheory.forget GrpCat) (G'' ⋙ CategoryTheory.forget GrpCat)}

lemma IsGroupMap.comp (h : Φ.IsGroupMap) (h' : Φ'.IsGroupMap) (t : T'' ⟶ T) (ht : m' ≫ m = t) :
    (Φ.comp Φ' t ht).IsGroupMap := fun W V k hk g g' ↦ by
  refine (congrArg (Φ'.gapp (W := (Etale.pullback m).obj W)
    (pullback.lift k (V.hom ≫ m') (by rw [hk, Category.assoc, ht])) (pullback.lift_snd _ _ _)) (h _ _ g g')).trans ?_
  exact h' _ _ _ _

lemma IsGroupMap.restrict (h : Φ.IsGroupMap) {T₁ T'₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e] (e' : T'₁ ⟶ T') [Etale e']
    (m₁ : T'₁ ⟶ T₁) (hm₁ : m₁ ≫ e = e' ≫ m) :
    IsGroupMap (G := (Etale.map e).op ⋙ G) (G' := (Etale.map e').op ⋙ G') (Φ.restrict e e' m₁ hm₁) :=
  fun _ _ _ _ g g' ↦ h _ _ g g'

section

variable {P : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'} {P'' : Torsor T''.smallEtaleTopology G''}
  {Θ : SectionMap m P.obj P'.obj} {Θ' : SectionMap m' P'.obj P''.obj}

lemma IsEquivariant.comp (h : Φ.IsEquivariant Θ) (h' : Φ'.IsEquivariant Θ') (t : T'' ⟶ T) (ht : m' ≫ m = t) :
    (Φ.comp Φ' t ht).IsEquivariant (Θ.comp Θ' t ht) := fun W V k hk g x ↦ by
  refine (congrArg (Θ'.app (W := (Etale.pullback m).obj W)
    (pullback.lift k (V.hom ≫ m') (by rw [hk, Category.assoc, ht])) (pullback.lift_snd _ _ _)) (h _ _ g x)).trans ?_
  exact h' _ _ _ _

lemma IsEquivariant.restrict (h : Φ.IsEquivariant Θ) {T₁ T'₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e] (e' : T'₁ ⟶ T') [Etale e']
    (m₁ : T'₁ ⟶ T₁) (hm₁ : m₁ ≫ e = e' ≫ m) :
    IsEquivariant (G := (Etale.map e).op ⋙ G) (G' := (Etale.map e').op ⋙ G') (P := etaleRestrictTorsor e P)
      (P' := etaleRestrictTorsor e' P') (Φ.restrict e e' m₁ hm₁) (Θ.restrict e e' m₁ hm₁) :=
  fun _ _ _ _ g x ↦ h _ _ g x

lemma IsEquivariant.postcomp (h : Φ.IsEquivariant Θ) {P₁ : Torsor T'.smallEtaleTopology G'} (φ : P' ⟶ P₁) :
    Φ.IsEquivariant (P' := P₁) (SectionMap.postcomp Θ φ.hom) := fun W V k hk g x ↦
  (congrArg (φ.hom.app _) (h k hk g x)).trans (φ.map_smul _ _ _)

lemma IsGroupMap.restrictSource (h : Φ.IsGroupMap) {T₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e] (m₁ : T' ⟶ T₁) (hm₁ : m₁ ≫ e = m) :
    IsGroupMap (G := (Etale.map e).op ⋙ G) (Φ.restrictSource e m₁ hm₁) :=
  fun _ _ _ _ g g' ↦ h _ _ g g'

lemma IsEquivariant.restrictSource (h : Φ.IsEquivariant Θ) {T₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e] (m₁ : T' ⟶ T₁)
    (hm₁ : m₁ ≫ e = m) : IsEquivariant (G := (Etale.map e).op ⋙ G) (P := etaleRestrictTorsor e P) (P' := P')
      (Φ.restrictSource e m₁ hm₁) (Θ.restrictSource e m₁ hm₁) :=
  fun _ _ _ _ g x ↦ h _ _ g x

lemma IsGroupMap.restrictTarget (h : Φ.IsGroupMap) {T'₁ : Scheme.{u}} (e' : T'₁ ⟶ T') [Etale e'] (m₁ : T'₁ ⟶ T)
    (hm₁ : e' ≫ m = m₁) : IsGroupMap (G' := (Etale.map e').op ⋙ G') (Φ.restrictTarget e' m₁ hm₁) :=
  fun _ _ _ _ g g' ↦ h _ _ g g'

lemma IsEquivariant.restrictTarget (h : Φ.IsEquivariant Θ) {T'₁ : Scheme.{u}} (e' : T'₁ ⟶ T') [Etale e'] (m₁ : T'₁ ⟶ T)
    (hm₁ : e' ≫ m = m₁) : IsEquivariant (G' := (Etale.map e').op ⋙ G') (P := P) (P' := etaleRestrictTorsor e' P')
      (Φ.restrictTarget e' m₁ hm₁) (Θ.restrictTarget e' m₁ hm₁) :=
  fun _ _ _ _ g x ↦ h _ _ g x

lemma IsEquivariant.precomp (h : Φ.IsEquivariant Θ) {P₁ : Torsor T.smallEtaleTopology G} (φ : P₁ ⟶ P) :
    Φ.IsEquivariant (P := P₁) (SectionMap.precomp φ.hom Θ) := fun W V k hk g x ↦
  (congrArg (Θ.app k hk) (φ.map_smul _ _ _)).trans (h k hk g _)

end

/-- A map of sections between sheaves of groups, as a family of group homomorphisms. -/
def IsGroupMap.hom (h : Φ.IsGroupMap) (W : T.Etale) : G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W)) :=
  MonoidHom.mk' (fun g ↦ Φ.family W g) fun g g' ↦ h _ _ g g'

lemma IsInverseImage.isInverseImageMap_hom (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) :
    IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat) fun W g ↦ h.hom W g :=
  H.isInverseImageMap

/-- A family of group homomorphisms gives a map of sections between sheaves of groups. -/
lemma isGroupMap_ofFamily {α : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}
    (hα : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (g : G.obj (op W)),
      G'.map ((Etale.pullback m).map φ).op (α W g) = α W' (G.map φ.op g)) :
    IsGroupMap (ofFamily (A := G ⋙ CategoryTheory.forget GrpCat) (A' := G' ⋙ CategoryTheory.forget GrpCat)
      (fun W g ↦ α W g) hα) := fun W V k hk g g' ↦ by
  change G'.map (Etale.toPullback k hk).op (α W (g * g')) = G'.map (Etale.toPullback k hk).op (α W g) *
    G'.map (Etale.toPullback k hk).op (α W g')
  rw [map_mul, map_mul]

section Torsor

/-- Two inverse images of the same torsor are isomorphic. -/
theorem nonempty_torsorIso (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) {P : Torsor T.smallEtaleTopology G}
    {P₁ P₂ : Torsor T'.smallEtaleTopology G'} {Θ₁ : SectionMap m P.obj P₁.obj} {Θ₂ : SectionMap m P.obj P₂.obj}
    (h₁ : Φ.IsEquivariant Θ₁) (h₂ : Φ.IsEquivariant Θ₂) : Nonempty (P₁ ≅ P₂) :=
  (H.isInverseImageMap_hom h).exists_torsorIso Θ₁.family_naturality (fun _ g x ↦ h₁ _ _ g x) Θ₂.family_naturality
    (fun _ g x ↦ h₂ _ _ g x)

variable (m) in
/-- The map of sections from a sheaf of groups to its inverse image. -/
def unitGroup (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (etalePullbackGroup m hG ⋙ CategoryTheory.forget GrpCat) :=
  ofFamily (fun W g ↦ (etaleUnitGroup m hG).app (op W) g)
    (isInverseImageMap_unit m (PresheafOfGroups.toSheaf G hG)).naturality

lemma isInverseImage_unitGroup (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    (unitGroup m hG).IsInverseImage :=
  isInverseImage_ofFamily (isInverseImageMap_unit m (PresheafOfGroups.toSheaf G hG))

lemma isGroupMap_unitGroup (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    (unitGroup m hG).IsGroupMap := fun W V k hk g g' ↦ by
  change (etalePullbackGroup m hG).map (Etale.toPullback k hk).op ((etaleUnitGroup m hG).app (op W) (g * g')) =
    (etalePullbackGroup m hG).map (Etale.toPullback k hk).op ((etaleUnitGroup m hG).app (op W) g) *
      (etalePullbackGroup m hG).map (Etale.toPullback k hk).op ((etaleUnitGroup m hG).app (op W) g')
  rw [map_mul, map_mul]

/-- The map of sections from a torsor to its inverse image. -/
def unitTorsor (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (P : Torsor T.smallEtaleTopology G) : SectionMap m P.obj (etalePullbackTorsor m hG P).obj :=
  ofFamily (fun W x ↦ etaleUnitApp m P.toSheaf W x) (isInverseImageMap_unit m P.toSheaf).naturality

lemma isEquivariant_unitTorsor (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (P : Torsor T.smallEtaleTopology G) : (unitGroup m hG).IsEquivariant (unitTorsor hG P) := fun W V k hk g x ↦ by
  refine (congrArg ((etalePullbackTorsor m hG P).obj.map (Etale.toPullback k hk).op) (etaleUnitApp_smul m hG P W g x)).trans ?_
  exact (etalePullbackTorsor m hG P).map_smul' _ _ _

/-- The inverse image of a sheaf of groups is unique. -/
theorem exists_groupIso (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat)) {G₁ : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG₁ : Presieve.IsSheaf T'.smallEtaleTopology (G₁ ⋙ CategoryTheory.forget GrpCat))
    {Φ₁ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G₁ ⋙ CategoryTheory.forget GrpCat)} (H : Φ.IsInverseImage)
    (h : Φ.IsGroupMap) (H₁ : Φ₁.IsInverseImage) (h₁ : Φ₁.IsGroupMap) :
    ∃ ι : G' ⟶ G₁, IsIso ι ∧ ∀ (W : T.Etale) (V : T'.Etale) (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (g : G.obj (op W)),
      ι.app _ (Φ.gapp k hk g) = Φ₁.gapp k hk g := by
  obtain ⟨ι, hι, hι'⟩ := IsInverseImageMap.exists_groupIso hG hG' hG₁ (H.isInverseImageMap_hom h) (H₁.isInverseImageMap_hom h₁)
  refine ⟨ι, hι, fun W V k hk g ↦ ?_⟩
  have e₁ : Φ.gapp k hk g = G'.map (Etale.toPullback k hk).op (h.hom W g) :=
    (Φ.map_family _ k hk (Etale.toPullback_left_fst k hk) g).symm
  have e₂ : Φ₁.gapp k hk g = G₁.map (Etale.toPullback k hk).op (h₁.hom W g) :=
    (Φ₁.map_family _ k hk (Etale.toPullback_left_fst k hk) g).symm
  rw [e₁, e₂, NatTrans.naturality_apply, hι']

/-- Every torsor has an inverse image. -/
theorem exists_torsor (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat)) (H : Φ.IsInverseImage) (h : Φ.IsGroupMap)
    (P : Torsor T.smallEtaleTopology G) :
    ∃ (P' : Torsor T'.smallEtaleTopology G') (Θ : SectionMap m P.obj P'.obj), Φ.IsEquivariant Θ := by
  obtain ⟨ι, hι, hι'⟩ := exists_groupIso hG hG' (isSheaf_etalePullbackGroup m hG) H h (isInverseImage_unitGroup hG)
    (isGroupMap_unitGroup hG)
  refine ⟨(etalePullbackTorsor m hG P).ofGroupHom ι, unitTorsor hG P, fun W V k hk g x ↦ ?_⟩
  refine (isEquivariant_unitTorsor hG P k hk g x).trans ?_
  rw [← hι' W V k hk g]
  rfl

/-- Every torsor has an inverse image; more precisely, one whose sheaf of sets is the usual inverse image. -/
theorem exists_torsor_toSheaf (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat)) (H : Φ.IsInverseImage) (h : Φ.IsGroupMap)
    (P : Torsor T.smallEtaleTopology G) :
    ∃ (P' : Torsor T'.smallEtaleTopology G') (Θ : SectionMap m P.obj P'.obj), Φ.IsEquivariant Θ ∧
      P'.toSheaf = (etalePullback m).obj P.toSheaf := by
  obtain ⟨ι, hι, hι'⟩ := exists_groupIso hG hG' (isSheaf_etalePullbackGroup m hG) H h (isInverseImage_unitGroup hG)
    (isGroupMap_unitGroup hG)
  refine ⟨(etalePullbackTorsor m hG P).ofGroupHom ι, unitTorsor hG P, fun W V k hk g x ↦ ?_, rfl⟩
  refine (isEquivariant_unitTorsor hG P k hk g x).trans ?_
  rw [← hι' W V k hk g]
  rfl

/-- The sheaf of sets of an inverse image of a torsor is its inverse image. -/
theorem nonempty_toSheaf_iso (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) {P : Torsor T.smallEtaleTopology G}
    {P' : Torsor T'.smallEtaleTopology G'} {Θ : SectionMap m P.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) :
    Nonempty ((etalePullback m).obj P.toSheaf ≅ P'.toSheaf) := by
  have H₁ : IsInverseImageMap m P.toSheaf.obj P'.toSheaf.obj Θ.family :=
    (H.isInverseImageMap_hom h).torsor (P := P) (P' := P') Θ.family_naturality (fun _ g x ↦ hΘ _ _ g x)
  exact ⟨asIso H₁.toHom⟩

/-- Transitivity of the inverse image: let `T'' ⟶ T' ⟶ T`. If `P'` on `T'` and `P''` on `T''` are inverse images of `P`, then `P''`
is an inverse image of `P'`. -/
theorem exists_desc (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat))
    (hG'' : Presieve.IsSheaf T''.smallEtaleTopology (G'' ⋙ CategoryTheory.forget GrpCat)) (H : Φ.IsInverseImage)
    (h : Φ.IsGroupMap) (H' : Φ'.IsInverseImage) (h' : Φ'.IsGroupMap) (t : T'' ⟶ T) (ht : m' ≫ m = t)
    {P : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'} {P'' : Torsor T''.smallEtaleTopology G''}
    {Θ : SectionMap m P.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) {Θ'' : SectionMap t P.obj P''.obj}
    (hΘ'' : (Φ.comp Φ' t ht).IsEquivariant Θ'') : ∃ Θ' : SectionMap m' P'.obj P''.obj, Φ'.IsEquivariant Θ' := by
  obtain ⟨P₁, Θ₁, hΘ₁⟩ := exists_torsor hG' hG'' H' h' P'
  obtain ⟨i⟩ := nonempty_torsorIso (H.comp H' t ht) (h.comp h' t ht) (hΘ.comp hΘ₁ t ht) hΘ''
  exact ⟨postcomp Θ₁ i.hom.hom, hΘ₁.postcomp i.hom⟩

/-- Two torsors with the same inverse image have isomorphic inverse images in the usual sense. -/
theorem nonempty_etalePullbackTorsor_iso (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat)) (H : Φ.IsInverseImage) (h : Φ.IsGroupMap)
    {R₁ R₂ : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'} {Θ₁ : SectionMap m R₁.obj P'.obj}
    {Θ₂ : SectionMap m R₂.obj P'.obj} (h₁ : Φ.IsEquivariant Θ₁) (h₂ : Φ.IsEquivariant Θ₂) :
    Nonempty (etalePullbackTorsor m hG R₁ ≅ etalePullbackTorsor m hG R₂) := by
  obtain ⟨ι, hι, hι'⟩ := exists_groupIso hG (isSheaf_etalePullbackGroup m hG) hG' (isInverseImage_unitGroup hG)
    (isGroupMap_unitGroup hG) H h
  let P₁ : Torsor T'.smallEtaleTopology (etalePullbackGroup m hG) := P'.ofGroupHom ι
  have key {R : Torsor T.smallEtaleTopology G} {Θ : SectionMap m R.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) :
      Nonempty (etalePullbackTorsor m hG R ≅ P₁) := by
    refine nonempty_torsorIso (isInverseImage_unitGroup hG) (isGroupMap_unitGroup hG) (isEquivariant_unitTorsor hG R)
      (P₂ := P₁) (Θ₂ := Θ) fun W V k hk g x ↦ ?_
    refine (hΘ k hk g x).trans ?_
    rw [← hι' W V k hk g]
    rfl
  obtain ⟨i₁⟩ := key h₁
  obtain ⟨i₂⟩ := key h₂
  exact ⟨i₁ ≪≫ i₂.symm⟩

end Torsor

end AlgebraicGeometry.Scheme.SectionMap
