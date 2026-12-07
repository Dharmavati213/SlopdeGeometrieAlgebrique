/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorClassInverseImage
import SGA.SGA1.ExposeXIII.CohomologicalPropernessRestrict
import SGA.SGA1.ExposeXIII.SpecializationTorsors
import SGA.SGA1.ExposeXIII.TorsorSpread

/-!
# SGA 1, Exposé XIII, §1: the sheaf `R¹f_* F`

Let `f : X ⟶ S`, and `F` a sheaf of groups on `X`. The sheaf of sets `R¹f_* F` is associated with the presheaf `U ↦ H¹(X ×_S U, F)`, whose elements
are classes of torsors.

* `R1Torsor f F U`: the torsors under `F` on `X ×_S U`, for `U` étale over `S`.
* `IsRestriction a P Q`: the torsor `Q` is the restriction of `P` along `a : V ⟶ U`.
* `IsDirectImageR1`: a sheaf of sets `A` on `S`, with a class `c U P ∈ A(U)` for each torsor `P` on `X ×_S U`, is `R¹f_* F`. It means: the classes
  are compatible with restrictions, every section of `A` is locally a class, and torsors with the same class are locally isomorphic.

We say "is `R¹f_* F`" because the classes of torsors are in the next universe: so `R¹f_* F` is not defined here as a sheaf, but the sheaves
isomorphic to it are.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Def

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- The scheme `X ×_S U`. -/
noncomputable abbrev overEtale (U : S.Etale) : Scheme.{u} := pullback U.hom f

/-- The projection `X ×_S U ⟶ U`. -/
noncomputable abbrev overBase (U : S.Etale) : overEtale f U ⟶ U.left := pullback.fst U.hom f

/-- The projection `X ×_S U ⟶ X`. -/
noncomputable abbrev overProj (U : S.Etale) : overEtale f U ⟶ X := pullback.snd U.hom f

instance etale_overProj (U : S.Etale) : Etale (overProj f U) :=
  haveI : Etale U.hom := U.prop
  inferInstance

lemma isPullback_over (U : S.Etale) : IsPullback (overProj f U) (overBase f U) f U.hom := (IsPullback.of_hasPullback U.hom f).flip

/-- The map `X ×_S V ⟶ X ×_S U`. -/
noncomputable def overMap {U V : S.Etale} (a : V ⟶ U) : overEtale f V ⟶ overEtale f U :=
  pullback.lift (overBase f V ≫ a.left) (overProj f V) (by
    rw [Category.assoc, MorphismProperty.Over.w a]
    exact pullback.condition)

lemma overMap_base {U V : S.Etale} (a : V ⟶ U) : overMap f a ≫ overBase f U = overBase f V ≫ a.left := pullback.lift_fst _ _ _

lemma overMap_proj {U V : S.Etale} (a : V ⟶ U) : overMap f a ≫ overProj f U = overProj f V := pullback.lift_snd _ _ _

lemma overMap_comp {U V W : S.Etale} (a : V ⟶ U) (b : W ⟶ V) : overMap f b ≫ overMap f a = overMap f (b ≫ a) := by
  apply pullback.hom_ext
  · change (overMap f b ≫ overMap f a) ≫ overBase f U = overMap f (b ≫ a) ≫ overBase f U
    rw [Category.assoc, overMap_base, ← Category.assoc, overMap_base, overMap_base, Category.assoc]
    rfl
  · change (overMap f b ≫ overMap f a) ≫ overProj f U = overMap f (b ≫ a) ≫ overProj f U
    rw [Category.assoc, overMap_proj, overMap_proj, overMap_proj]

/-- The torsors under `F` on `X ×_S U`. -/
abbrev R1Torsor (U : S.Etale) : Type _ := Torsor (overEtale f U).smallEtaleTopology (restrictGroup F (overProj f U))

variable {f F}

section Inverse

variable {T : Scheme.{u}} {q : T ⟶ X} {FT : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (Φ : SectionMap q (F ⋙ forget GrpCat) (FT ⋙ forget GrpCat))

/-- The torsor `R` on `T` is the inverse image of `P`, for a map `n : T ⟶ X ×_S U`. The group on `T` is the inverse image `FT` of `F`. -/
def IsInverseTorsor {U : S.Etale} (n : T ⟶ overEtale f U) (hn : n ≫ overProj f U = q) (P : R1Torsor f F U)
    (R : Torsor T.smallEtaleTopology FT) : Prop :=
  SectionMap.IsTorsorInverseImage (G := restrictGroup F (overProj f U)) (Φ.restrictSource (overProj f U) n hn) P R

end Inverse

/-- The identity of `F`, as a map of sections to the restriction of `F` to a scheme étale over `X`. -/
noncomputable def idOn (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) {T : Scheme.{u}} (e : T ⟶ X) [Etale e] :
    SectionMap e (F ⋙ forget GrpCat) (restrictGroup F e ⋙ forget GrpCat) :=
  (SectionMap.id (F ⋙ forget GrpCat)).restrictTarget e e (Category.comp_id e)

lemma isInverseImage_idOn {T : Scheme.{u}} (e : T ⟶ X) [Etale e] : (idOn F e).IsInverseImage :=
  SectionMap.isInverseImage_id.restrictTarget e e (Category.comp_id e)

lemma isGroupMap_idOn {T : Scheme.{u}} (e : T ⟶ X) [Etale e] : SectionMap.IsGroupMap (G' := restrictGroup F e) (idOn F e) :=
  SectionMap.isGroupMap_id.restrictTarget e e (Category.comp_id e)

/-- The torsor `Q` on `X ×_S V` is the restriction of the torsor `P` on `X ×_S U`. -/
def IsRestriction {U V : S.Etale} (a : V ⟶ U) (P : R1Torsor f F U) (Q : R1Torsor f F V) : Prop :=
  IsInverseTorsor (FT := restrictGroup F (overProj f V)) (idOn F (overProj f V)) (overMap f a) (overMap_proj f a) P Q

variable (f F) in
/-- The sheaf of sets `A` on `S`, with a class `c U P ∈ A(U)` for each torsor `P` under `F` on `X ×_S U`, is `R¹f_* F`. -/
structure IsDirectImageR1 (A : Sheaf S.smallEtaleTopology (Type u)) (c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)) : Prop where
  map_eq {U V : S.Etale} (a : V ⟶ U) (P : R1Torsor f F U) (Q : R1Torsor f F V) (h : IsRestriction a P Q) :
    A.obj.map a.op (c U P) = c V Q
  exists_local (U : S.Etale) (x : A.obj.obj (op U)) (u : U.left) :
    ∃ (V : S.Etale) (a : V ⟶ U) (P : R1Torsor f F V), u ∈ Set.range a.left ∧ A.obj.map a.op x = c V P
  eq_local (U : S.Etale) (P Q : R1Torsor f F U) (h : c U P = c U Q) (u : U.left) : IsLocallyIsoOverAt (overBase f U) P Q u

end Def

section Lemmas

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {T : Scheme.{u}} {q : T ⟶ X} {FT : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFT : Presieve.IsSheaf T.smallEtaleTopology (FT ⋙ forget GrpCat))
  {Φ : SectionMap q (F ⋙ forget GrpCat) (FT ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (h : Φ.IsGroupMap)

include hF hFT H h in
/-- Every torsor has an inverse image. -/
lemma exists_isInverseTorsor {U : S.Etale} (n : T ⟶ overEtale f U) (hn : n ≫ overProj f U = q) (P : R1Torsor f F U) :
    ∃ R : Torsor T.smallEtaleTopology FT, IsInverseTorsor Φ n hn P R := by
  have h₁ : SectionMap.IsGroupMap (G := restrictGroup F (overProj f U)) (Φ.restrictSource (overProj f U) n hn) :=
    h.restrictSource (overProj f U) n hn
  obtain ⟨R, Θ, hΘ⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hF (overProj f U)) hFT (H.restrictSource (overProj f U) n hn) h₁ P
  exact ⟨R, Θ, hΘ⟩

include H h in
/-- Two inverse images of a torsor are isomorphic. -/
lemma IsInverseTorsor.nonempty_iso {U : S.Etale} {n : T ⟶ overEtale f U} {hn : n ≫ overProj f U = q} {P : R1Torsor f F U}
    {R R' : Torsor T.smallEtaleTopology FT} (h₁ : IsInverseTorsor Φ n hn P R) (h₂ : IsInverseTorsor Φ n hn P R') : Nonempty (R ≅ R') := by
  have h₃ : SectionMap.IsGroupMap (G := restrictGroup F (overProj f U)) (Φ.restrictSource (overProj f U) n hn) :=
    h.restrictSource (overProj f U) n hn
  exact SectionMap.IsTorsorInverseImage.nonempty_iso (H.restrictSource (overProj f U) n hn) h₃ h₁ h₂

lemma IsInverseTorsor.of_iso {U : S.Etale} {n : T ⟶ overEtale f U} {hn : n ≫ overProj f U = q} {P P' : R1Torsor f F U}
    {R R' : Torsor T.smallEtaleTopology FT} (h₁ : IsInverseTorsor Φ n hn P R) (i : P ≅ P') (i' : R ≅ R') : IsInverseTorsor Φ n hn P' R' :=
  SectionMap.IsTorsorInverseImage.of_iso i i' h₁

/-- The composite of the restriction and of the inverse image, on the group. -/
lemma idOn_comp_gapp {U V : S.Etale} (a : V ⟶ U) (n : T ⟶ overEtale f V) (hn : n ≫ overProj f V = q) (t : T ⟶ overEtale f U)
    (ht : n ≫ overMap f a = t) (ht' : t ≫ overProj f U = q) ⦃W : (overEtale f U).Etale⦄ ⦃N : T.Etale⦄ (j : N.left ⟶ W.left)
    (hj : j ≫ W.hom = N.hom ≫ t) (g : F.obj (op ((Scheme.Etale.map (overProj f U)).obj W))) :
    (((idOn F (overProj f V)).restrictSource (overProj f U) (overMap f a) (overMap_proj f a)).comp
      (Φ.restrictSource (overProj f V) n hn) t ht).app j hj g = (Φ.restrictSource (overProj f U) t ht').app j hj g := by
  let b : (Scheme.Etale.map (overProj f V)).obj ((Scheme.Etale.pullback (overMap f a)).obj W) ⟶ (Scheme.Etale.map (overProj f U)).obj W :=
    MorphismProperty.Over.homMk (pullback.fst W.hom (overMap f a)) (by
      change pullback.fst W.hom (overMap f a) ≫ W.hom ≫ overProj f U = pullback.snd W.hom (overMap f a) ≫ overProj f V
      rw [pullback.condition_assoc, overMap_proj])
  have hl : j ≫ W.hom = (N.hom ≫ n) ≫ overMap f a := by rw [hj, Category.assoc, ht]
  let l : N.left ⟶ pullback W.hom (overMap f a) := pullback.lift j (N.hom ≫ n) hl
  have hl₁ : l ≫ pullback.fst W.hom (overMap f a) = j := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd W.hom (overMap f a) = N.hom ≫ n := pullback.lift_snd _ _ _
  have hj₀ : j ≫ W.hom ≫ overProj f U = N.hom ≫ q := by rw [reassoc_of% hj, ht']
  have hl₀ : l ≫ pullback.snd W.hom (overMap f a) ≫ overProj f V = N.hom ≫ q := by rw [reassoc_of% hl₂, hn]
  exact Φ.app_map (W := (Scheme.Etale.map (overProj f U)).obj W)
    (W' := (Scheme.Etale.map (overProj f V)).obj ((Scheme.Etale.pullback (overMap f a)).obj W)) (V := N) l hl₀ b j hj₀ hl₁ g

/-- An inverse image of a restriction is an inverse image. -/
lemma IsRestriction.comp_isInverseTorsor {U V : S.Etale} {a : V ⟶ U} {P : R1Torsor f F U} {Q : R1Torsor f F V}
    {R : Torsor T.smallEtaleTopology FT} {n : T ⟶ overEtale f V} {hn : n ≫ overProj f V = q} (h₁ : IsRestriction a P Q)
    (h₂ : IsInverseTorsor Φ n hn Q R) {t : T ⟶ overEtale f U} (ht : n ≫ overMap f a = t) (ht' : t ≫ overProj f U = q) :
    IsInverseTorsor Φ t ht' P R :=
  SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (overProj f U)) (G' := restrictGroup F (overProj f V)) (ht := ht)
    (idOn_comp_gapp a n hn t ht ht') h₁ h₂

include hF hFT H h in
/-- If `R` is an inverse image of `P` and `Q` is a restriction of `P`, then `R` is an inverse image of `Q`. -/
lemma IsRestriction.desc {U V : S.Etale} {a : V ⟶ U} {P : R1Torsor f F U} {Q : R1Torsor f F V}
    {R : Torsor T.smallEtaleTopology FT} {t : T ⟶ overEtale f U} {ht' : t ≫ overProj f U = q} (h₁ : IsRestriction a P Q)
    (h₂ : IsInverseTorsor Φ t ht' P R) {n : T ⟶ overEtale f V} (hn : n ≫ overProj f V = q) (ht : n ≫ overMap f a = t) :
    IsInverseTorsor Φ n hn Q R := by
  obtain ⟨R', hR'⟩ := exists_isInverseTorsor hF hFT H h n hn Q
  obtain ⟨i⟩ := (h₁.comp_isInverseTorsor hR' ht ht').nonempty_iso H h h₂
  exact hR'.of_iso (Iso.refl _) i

include hF in
/-- Every torsor has a restriction. -/
lemma exists_isRestriction {U V : S.Etale} (a : V ⟶ U) (P : R1Torsor f F U) : ∃ Q, IsRestriction a P Q :=
  exists_isInverseTorsor hF (isSheaf_restrictGroup hF (overProj f V)) (isInverseImage_idOn _) (isGroupMap_idOn _) (overMap f a)
    (overMap_proj f a) P

/-- Two restrictions of a torsor are isomorphic. -/
lemma IsRestriction.nonempty_iso {U V : S.Etale} {a : V ⟶ U} {P : R1Torsor f F U} {Q Q' : R1Torsor f F V} (h₁ : IsRestriction a P Q)
    (h₂ : IsRestriction a P Q') : Nonempty (Q ≅ Q') :=
  IsInverseTorsor.nonempty_iso (isInverseImage_idOn _) (isGroupMap_idOn _) h₁ h₂

/-- Restrictions compose. -/
lemma IsRestriction.comp {U V W : S.Etale} {a : V ⟶ U} {b : W ⟶ V} {P : R1Torsor f F U} {Q : R1Torsor f F V} {R : R1Torsor f F W}
    (h₁ : IsRestriction a P Q) (h₂ : IsRestriction b Q R) : IsRestriction (b ≫ a) P R :=
  h₁.comp_isInverseTorsor h₂ (overMap_comp f a b) (overMap_proj f (b ≫ a))

end Lemmas

section LocalIso

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {U : S.Etale} (P P' : R1Torsor f F U)

/-- A scheme étale over `U`, as an object of the étale site of `S`. -/
noncomputable abbrev etaleOver (U : S.Etale) {V₀ : Scheme.{u}} (v : V₀ ⟶ U.left) [Etale v] : S.Etale :=
  haveI : Etale U.hom := U.prop
  Scheme.Etale.mk (v ≫ U.hom)

/-- The map from a scheme étale over `U`. -/
noncomputable abbrev etaleOverHom (U : S.Etale) {V₀ : Scheme.{u}} (v : V₀ ⟶ U.left) [Etale v] : etaleOver U v ⟶ U :=
  MorphismProperty.Over.homMk v rfl

variable {V₀ : Scheme.{u}} (v : V₀ ⟶ U.left) [Etale v]

/-- The map from `X ×_S V` to the fibre product of `X ×_S U` and `V`. -/
noncomputable def overToPullback : overEtale f (etaleOver U v) ⟶ pullback (overBase f U) v :=
  pullback.lift (overMap f (etaleOverHom U v)) (overBase f (etaleOver U v)) (overMap_base f (etaleOverHom U v))

lemma overToPullback_fst : overToPullback (f := f) v ≫ pullback.fst (overBase f U) v = overMap f (etaleOverHom U v) := pullback.lift_fst _ _ _

/-- The map from the fibre product of `X ×_S U` and `V` to `X ×_S V`. -/
noncomputable def pullbackToOver : pullback (overBase f U) v ⟶ overEtale f (etaleOver U v) :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ overProj f U) (by
    change pullback.snd _ _ ≫ v ≫ U.hom = _
    rw [← pullback.condition_assoc, pullback.condition, Category.assoc])

lemma pullbackToOver_proj : pullbackToOver (f := f) v ≫ overProj f (etaleOver U v) = pullback.fst _ _ ≫ overProj f U := pullback.lift_snd _ _ _

lemma pullbackToOver_map : pullbackToOver (f := f) v ≫ overMap f (etaleOverHom U v) = pullback.fst (overBase f U) v := by
  apply pullback.hom_ext
  · change (pullbackToOver v ≫ overMap f (etaleOverHom U v)) ≫ overBase f U = pullback.fst (overBase f U) v ≫ overBase f U
    rw [Category.assoc, overMap_base, pullback.condition]
    have h : pullbackToOver (f := f) v ≫ overBase f (etaleOver U v) = pullback.snd (overBase f U) v := pullback.lift_fst _ _ _
    rw [← Category.assoc, h]
    rfl
  · change (pullbackToOver v ≫ overMap f (etaleOverHom U v)) ≫ overProj f U = _
    rw [Category.assoc, overMap_proj, pullbackToOver_proj]

variable {P P' v} {Q Q' : R1Torsor f F (etaleOver U v)}

/-- Two torsors whose restrictions to the fibre product of `X ×_S U` and `V` are isomorphic have isomorphic restrictions to `X ×_S V`. -/
theorem IsRestriction.nonempty_iso_of_etaleRestrictTorsor (hQ : IsRestriction (etaleOverHom U v) P Q)
    (hQ' : IsRestriction (etaleOverHom U v) P' Q')
    (φ : etaleRestrictTorsor (pullback.fst (overBase f U) v) P ≅ etaleRestrictTorsor (pullback.fst (overBase f U) v) P') :
    Nonempty (Q ≅ Q') := by
  let r := pullback.fst (overBase f U) v
  let V := etaleOver U v
  let Φ := ((idOn F (overProj f V)).restrictSource (overProj f U) (overMap f (etaleOverHom U v)) (overMap_proj f _)).restrictSource r
    (overToPullback v) (overToPullback_fst v)
  have H : Φ.IsInverseImage := ((isInverseImage_idOn (F := F) (overProj f V)).restrictSource (overProj f U) _ (overMap_proj f _)).restrictSource r
    (overToPullback v) (overToPullback_fst v)
  have h₁ : SectionMap.IsGroupMap (G := restrictGroup F (overProj f U)) (G' := restrictGroup F (overProj f V))
      ((idOn F (overProj f V)).restrictSource (overProj f U) (overMap f (etaleOverHom U v)) (overMap_proj f _)) :=
    (isGroupMap_idOn (F := F) (overProj f V)).restrictSource (overProj f U) _ (overMap_proj f _)
  have h : SectionMap.IsGroupMap (G := restrictGroup (restrictGroup F (overProj f U)) r) (G' := restrictGroup F (overProj f V)) Φ :=
    h₁.restrictSource r (overToPullback v) (overToPullback_fst v)
  have key {R : R1Torsor f F U} {R' : R1Torsor f F V} (hR : IsRestriction (etaleOverHom U v) R R') :
      SectionMap.IsTorsorInverseImage (G := restrictGroup (restrictGroup F (overProj f U)) r) (G' := restrictGroup F (overProj f V)) Φ
        (etaleRestrictTorsor r R) R' := by
    obtain ⟨Θ, hΘ⟩ := hR
    exact ⟨Θ.restrictSource r (overToPullback v) (overToPullback_fst v), hΘ.restrictSource r (overToPullback v) (overToPullback_fst v)⟩
  exact SectionMap.IsTorsorInverseImage.nonempty_iso H h ((key hQ).of_iso φ (Iso.refl _)) (key hQ')

include hF in
/-- Two torsors whose restrictions to `X ×_S V` are isomorphic have isomorphic restrictions to the fibre product of `X ×_S U` and `V`. -/
theorem IsRestriction.nonempty_etaleRestrictTorsor_iso (hQ : IsRestriction (etaleOverHom U v) P Q)
    (hQ' : IsRestriction (etaleOverHom U v) P' Q') (φ : Q ≅ Q') :
    Nonempty (etaleRestrictTorsor (pullback.fst (overBase f U) v) P ≅ etaleRestrictTorsor (pullback.fst (overBase f U) v) P') := by
  let r := pullback.fst (overBase f U) v
  let V := etaleOver U v
  let Φ := (idOn F (overProj f U)).restrictTarget r (r ≫ overProj f U) rfl
  have H : Φ.IsInverseImage := (isInverseImage_idOn (F := F) (overProj f U)).restrictTarget r (r ≫ overProj f U) rfl
  have h : SectionMap.IsGroupMap (G' := restrictGroup (restrictGroup F (overProj f U)) r) Φ :=
    (isGroupMap_idOn (F := F) (overProj f U)).restrictTarget r (r ≫ overProj f U) rfl
  have hS := isSheaf_restrictGroup (isSheaf_restrictGroup hF (overProj f U)) r
  have key (R : R1Torsor f F U) : IsInverseTorsor Φ r rfl R (etaleRestrictTorsor r R) :=
    ⟨(SectionMap.id R.obj).restrictTarget r r (Category.comp_id r), fun W N k hk g x ↦ R.map_smul' _ g x⟩
  have h₁ := hQ.desc hF hS H h (key P) (pullbackToOver_proj v) (pullbackToOver_map v)
  have h₂ := hQ'.desc hF hS H h (key P') (pullbackToOver_proj v) (pullbackToOver_map v)
  exact IsInverseTorsor.nonempty_iso H h (h₁.of_iso φ (Iso.refl _)) h₂

end LocalIso

section Class

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}

include hF in
/-- Isomorphic torsors have the same class. -/
lemma IsDirectImageR1.eq_of_iso (hA : IsDirectImageR1 f F A c) {U : S.Etale} {P P' : R1Torsor f F U} (i : P ≅ P') : c U P = c U P' := by
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF (𝟙 U) P
  have h₁ := hA.map_eq (𝟙 U) P Q hQ
  have h₂ := hA.map_eq (𝟙 U) P' Q (hQ.of_iso i (Iso.refl _))
  have h₃ := h₁.trans h₂.symm
  rwa [op_id, Functor.map_id_apply, Functor.map_id_apply] at h₃

include hF in
/-- Torsors which are isomorphic near a point have the same class near this point. -/
lemma IsDirectImageR1.exists_map_eq (hA : IsDirectImageR1 f F A c) {U : S.Etale} {P P' : R1Torsor f F U} {u : U.left}
    (h : IsLocallyIsoOverAt (overBase f U) P P' u) :
    ∃ (V : S.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧ A.obj.map a.op (c U P) = A.obj.map a.op (c U P') := by
  obtain ⟨V₀, v, _, hu, ⟨φ⟩⟩ := h
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF (etaleOverHom U v) P
  obtain ⟨Q', hQ'⟩ := exists_isRestriction hF (etaleOverHom U v) P'
  obtain ⟨i⟩ := hQ.nonempty_iso_of_etaleRestrictTorsor hQ' φ
  refine ⟨etaleOver U v, etaleOverHom U v, hu, ?_⟩
  rw [hA.map_eq _ P Q hQ, hA.map_eq _ P' Q' hQ', hA.eq_of_iso (hF := hF) i]

end Class

end SGA.SGA1.ExposeXIII
