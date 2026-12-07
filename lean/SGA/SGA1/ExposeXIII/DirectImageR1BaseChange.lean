/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA1.ExposeXIII.TameR1BaseChange

/-!
# SGA 1, Exposé XIII, §1: the base change map `a₁ : g^*(R¹f_* F) ⟶ R¹f'_* F'`

Consider a commutative square `h ≫ f = f' ≫ g`, with `h : X' ⟶ X` and `g : S' ⟶ S`, and let `F'` be the inverse image on `X'` of a sheaf of groups `F`
on `X`. Let `A` be the sheaf `R¹f_* F` and `A'` the sheaf `R¹f'_* F'`.

* `IsDirectImageR1.existsUnique_baseChange`: there is exactly one map of sections `Ψ` from `A` to `A'` along `g` with the following property: if `P'` is
  the inverse image of a torsor `P`, then `Ψ` sends the class of `P` to the class of `P'`. This is the map `a₁` of XIII 1.3.1.
* `IsDirectImageR1.isInverseImage_baseChange`: if `F` is cohomologically proper in dimension `≤ 1`, the map `a₁` is an isomorphism of sheaves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor etalePullbackTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {h : X' ⟶ X} {g : S' ⟶ S}

section Change

/-- Let `k : V ⟶ U` be over `g : S' ⟶ S`, and `U₁ ⟶ U` étale, with a point over the image of a point `v` of `V`. Near `v`, the map `k` lifts to `U₁`. -/
lemma exists_lift_over {U U₁ : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (a : U₁ ⟶ U) (v : V.left)
    (u : U₁.left) (hu : a.left u = k v) : ∃ (V₁ : S'.Etale) (b : V₁ ⟶ V) (k₁ : V₁.left ⟶ U₁.left) (v₁ : V₁.left),
      k₁ ≫ U₁.hom = V₁.hom ≫ g ∧ k₁ ≫ a.left = b.left ≫ k ∧ b.left v₁ = v ∧ k₁ v₁ = u := by
  have hV : Etale V.hom := V.prop
  have ha := Scheme.etale_etaleHom_left a
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := k) (g := a.left) v u hu.symm
  let V₁ : S'.Etale := Scheme.Etale.mk (pullback.fst k a.left ≫ V.hom)
  refine ⟨V₁, MorphismProperty.Over.homMk (pullback.fst k a.left) rfl, pullback.snd k a.left, z, ?_, pullback.condition.symm, hz₁, hz₂⟩
  have h₁ : a.left ≫ U.hom = U₁.hom := MorphismProperty.Over.w a
  change pullback.snd k a.left ≫ U₁.hom = (pullback.fst k a.left ≫ V.hom) ≫ g
  rw [← h₁, ← pullback.condition_assoc, hk, Category.assoc]

variable (w : h ≫ f = f' ≫ g)

/-- The map `X' ×_{S'} V ⟶ X ×_S U`, for a map `V ⟶ U` over `S' ⟶ S`. -/
def overChange {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) : overEtale f' V ⟶ overEtale f U :=
  pullback.lift (overBase f' V ≫ k) (overProj f' V ≫ h) (by
    rw [Category.assoc, hk, Category.assoc, w]
    exact pullback.condition_assoc g)

variable {U U₁ : S.Etale} {V V₁ : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g)

lemma overChange_base : overChange w k hk ≫ overBase f U = overBase f' V ≫ k := pullback.lift_fst _ _ _

lemma overChange_proj : overChange w k hk ≫ overProj f U = overProj f' V ≫ h := pullback.lift_snd _ _ _

lemma overMap_comp_overChange (a : V₁ ⟶ V) (k' : V₁.left ⟶ U.left) (hk' : k' ≫ U.hom = V₁.hom ≫ g) (hkk : a.left ≫ k = k') :
    overMap f' a ≫ overChange w k hk = overChange w k' hk' := by
  apply pullback.hom_ext
  · change (overMap f' a ≫ overChange w k hk) ≫ overBase f U = overChange w k' hk' ≫ overBase f U
    rw [Category.assoc, overChange_base, overChange_base, ← Category.assoc, overMap_base, Category.assoc, hkk]
  · change (overMap f' a ≫ overChange w k hk) ≫ overProj f U = overChange w k' hk' ≫ overProj f U
    rw [Category.assoc, overChange_proj, overChange_proj, ← Category.assoc, overMap_proj]

lemma overChange_comp_overMap (b : U ⟶ U₁) (k' : V.left ⟶ U₁.left) (hk' : k' ≫ U₁.hom = V.hom ≫ g) (hkk : k ≫ b.left = k') :
    overChange w k hk ≫ overMap f b = overChange w k' hk' := by
  apply pullback.hom_ext
  · change (overChange w k hk ≫ overMap f b) ≫ overBase f U₁ = overChange w k' hk' ≫ overBase f U₁
    rw [Category.assoc, overMap_base, overChange_base, ← Category.assoc, overChange_base, Category.assoc, hkk]
  · change (overChange w k hk ≫ overMap f b) ≫ overProj f U₁ = overChange w k' hk' ≫ overProj f U₁
    rw [Category.assoc, overMap_proj, overChange_proj, overChange_proj]

variable {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat))

/-- The map of sections of the groups, for a map `V ⟶ U` over `S' ⟶ S`. -/
abbrev r1ChangeMap : SectionMap (overChange w k hk) (restrictGroup F (overProj f U) ⋙ forget GrpCat)
    (restrictGroup F' (overProj f' V) ⋙ forget GrpCat) :=
  Φ.restrict (overProj f U) (overProj f' V) (overChange w k hk) (overChange_proj w k hk)

/-- The torsor `P'` on `X' ×_{S'} V` is the inverse image of the torsor `P` on `X ×_S U`. -/
def IsR1Inverse (P : R1Torsor f F U) (P' : R1Torsor f' F' V) : Prop :=
  SectionMap.IsTorsorInverseImage (G := restrictGroup F (overProj f U)) (G' := restrictGroup F' (overProj f' V)) (r1ChangeMap w k hk Φ) P P'

variable {w k hk Φ} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include HΦ in
lemma isInverseImage_r1ChangeMap : (r1ChangeMap w k hk Φ).IsInverseImage := HΦ.restrict _ _ _ _

include hΦ in
lemma isGroupMap_r1ChangeMap : SectionMap.IsGroupMap (G := restrictGroup F (overProj f U)) (G' := restrictGroup F' (overProj f' V))
    (r1ChangeMap w k hk Φ) := hΦ.restrict _ _ _ _

include hF hF' HΦ hΦ in
/-- Every torsor has an inverse image. -/
lemma exists_isR1Inverse (P : R1Torsor f F U) : ∃ P' : R1Torsor f' F' V, IsR1Inverse w k hk Φ P P' := by
  obtain ⟨P', Θ, hΘ⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hF (overProj f U)) (isSheaf_restrictGroup hF' (overProj f' V))
    (isInverseImage_r1ChangeMap HΦ (w := w) (k := k) (hk := hk)) (isGroupMap_r1ChangeMap hΦ) P
  exact ⟨P', Θ, hΘ⟩

include HΦ hΦ in
/-- Two inverse images of a torsor are isomorphic. -/
lemma IsR1Inverse.nonempty_iso {P : R1Torsor f F U} {P' P'' : R1Torsor f' F' V} (h₁ : IsR1Inverse w k hk Φ P P')
    (h₂ : IsR1Inverse w k hk Φ P P'') : Nonempty (P' ≅ P'') :=
  SectionMap.IsTorsorInverseImage.nonempty_iso (isInverseImage_r1ChangeMap HΦ) (isGroupMap_r1ChangeMap hΦ) h₁ h₂

lemma IsR1Inverse.of_iso {P Q : R1Torsor f F U} {P' Q' : R1Torsor f' F' V} (H : IsR1Inverse w k hk Φ P P') (i : P ≅ Q) (i' : P' ≅ Q') :
    IsR1Inverse w k hk Φ Q Q' :=
  SectionMap.IsTorsorInverseImage.of_iso i i' H

/-- The restriction of an inverse image is an inverse image. -/
lemma IsR1Inverse.restrict {P : R1Torsor f F U} {P' : R1Torsor f' F' V} {Q' : R1Torsor f' F' V₁} (H : IsR1Inverse w k hk Φ P P')
    {a : V₁ ⟶ V} (hQ : IsRestriction a P' Q') {k' : V₁.left ⟶ U.left} {hk' : k' ≫ U.hom = V₁.hom ≫ g} (hkk : a.left ≫ k = k') :
    IsR1Inverse w k' hk' Φ P Q' := by
  refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (overProj f U)) (G' := restrictGroup F' (overProj f' V))
    (G'' := restrictGroup F' (overProj f' V₁)) (Φ := r1ChangeMap w k hk Φ)
    (Φ' := (SectionMap.id (F' ⋙ forget GrpCat)).restrict (overProj f' V) (overProj f' V₁) (overMap f' a)
      ((overMap_proj f' a).trans (Category.comp_id _).symm)) (ht := overMap_comp_overChange w k hk a k' hk' hkk) (fun W N j hj x ↦ ?_) H hQ
  have hj' : j ≫ W.hom ≫ overProj f U = (N.hom ≫ overProj f' V₁) ≫ h := by
    rw [reassoc_of% hj, overChange_proj, Category.assoc]
  refine (SectionMap.restrict_comp_app Φ (SectionMap.id (F' ⋙ forget GrpCat)) (Category.id_comp h) (overProj f U) (overProj f' V) (overProj f' V₁)
    (overChange w k hk) (overChange_proj w k hk) (overMap f' a) ((overMap_proj f' a).trans (Category.comp_id _).symm)
    (overMap_comp_overChange w k hk a k' hk' hkk) (W := W) (N := N) j hj hj' x).trans ?_
  exact SectionMap.comp_id_app Φ (W := (Scheme.Etale.map (overProj f U)).obj W) (N := (Scheme.Etale.map (overProj f' V₁)).obj N) j hj' x

/-- An inverse image of a restriction is an inverse image. -/
lemma IsR1Inverse.of_isRestriction {b : U ⟶ U₁} {P : R1Torsor f F U₁} {Q : R1Torsor f F U} {Q' : R1Torsor f' F' V} (hQ : IsRestriction b P Q)
    (H : IsR1Inverse w k hk Φ Q Q') {k' : V.left ⟶ U₁.left} {hk' : k' ≫ U₁.hom = V.hom ≫ g} (hkk : k ≫ b.left = k') :
    IsR1Inverse w k' hk' Φ P Q' := by
  refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (overProj f U₁)) (G' := restrictGroup F (overProj f U))
    (G'' := restrictGroup F' (overProj f' V)) (Φ := (SectionMap.id (F ⋙ forget GrpCat)).restrict (overProj f U₁) (overProj f U) (overMap f b)
      ((overMap_proj f b).trans (Category.comp_id _).symm)) (Φ' := r1ChangeMap w k hk Φ)
    (ht := overChange_comp_overMap w k hk b k' hk' hkk) (fun W N j hj x ↦ ?_) hQ H
  have hj' : j ≫ W.hom ≫ overProj f U₁ = (N.hom ≫ overProj f' V) ≫ h := by
    rw [reassoc_of% hj, overChange_proj, Category.assoc]
  refine (SectionMap.restrict_comp_app (SectionMap.id (F ⋙ forget GrpCat)) Φ (Category.comp_id h) (overProj f U₁) (overProj f U) (overProj f' V)
    (overMap f b) ((overMap_proj f b).trans (Category.comp_id _).symm) (overChange w k hk) (overChange_proj w k hk)
    (overChange_comp_overMap w k hk b k' hk' hkk) (W := W) (N := N) j hj hj' x).trans ?_
  exact SectionMap.id_comp_app Φ (W := (Scheme.Etale.map (overProj f U₁)).obj W) (N := (Scheme.Etale.map (overProj f' V)).obj N) j hj' x

end Change

section Map

variable (w : h ≫ f = f' ≫ g) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}
  {A' : Sheaf S'.smallEtaleTopology (Type u)} {c' : ∀ V : S'.Etale, R1Torsor f' F' V → A'.obj.obj (op V)}

include hF hF' HΦ hΦ in
/-- XIII 1.3.1: the base change map `a₁ : g^*(R¹f_* F) ⟶ R¹f'_* F'`, as a map of sections along `g`. It sends the class of a torsor to the class of
its inverse image, and it is the only such map. Here the square of schemes is commutative, and `F'` is the inverse image of `F`. -/
theorem IsDirectImageR1.existsUnique_baseChange (hA : IsDirectImageR1 f F A c) (hA' : IsDirectImageR1 f' F' A' c') :
    ∃! Ψ : SectionMap g A.obj A'.obj, ∀ ⦃U : S.Etale⦄ ⦃V : S'.Etale⦄ (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (P : R1Torsor f F U)
      (P' : R1Torsor f' F' V), IsR1Inverse w k hk Φ P P' → Ψ.app k hk (c U P) = c' V P' := by
  -- the function on torsors with values in `g_* A'`
  let B : Sheaf S.smallEtaleTopology (Type u) := (Scheme.etalePushforward g).obj A'
  let o (U : S.Etale) : S'.Etale := (Scheme.Etale.pullback g).obj U
  have hex (U : S.Etale) (P : R1Torsor f F U) : ∃ P' : R1Torsor f' F' (o U), IsR1Inverse w (V := o U) (pullback.fst U.hom g) pullback.condition Φ P P' :=
    exists_isR1Inverse hF hF' HΦ hΦ P
  let d (U : S.Etale) (P : R1Torsor f F U) : B.obj.obj (op U) := c' (o U) (hex U P).choose
  have hd ⦃U V : S.Etale⦄ (a : V ⟶ U) (P : R1Torsor f F U) (Q : R1Torsor f F V) (hPQ : IsRestriction a P Q) :
      B.obj.map a.op (d U P) = d V Q := by
    obtain ⟨R, hR⟩ := exists_isRestriction hF' ((Scheme.Etale.pullback g).map a) (hex U P).choose
    refine (hA'.map_eq ((Scheme.Etale.pullback g).map a) _ R hR).trans ?_
    have e₁ := (hex U P).choose_spec.restrict hR (k' := pullback.fst V.hom g ≫ a.left)
      (hk' := by rw [Category.assoc, MorphismProperty.Over.w a, pullback.condition]; rfl) (Scheme.Etale.pullback_map_left_fst g a)
    have e₂ := (hex V Q).choose_spec.of_isRestriction hPQ (k' := pullback.fst V.hom g ≫ a.left)
      (hk' := by rw [Category.assoc, MorphismProperty.Over.w a, pullback.condition]; rfl) rfl
    obtain ⟨i⟩ := e₁.nonempty_iso HΦ hΦ e₂
    exact hA'.eq_of_iso (hF := hF') i
  obtain ⟨φ, hφ, -⟩ := hA.existsUnique_hom hF d hd
  let Ψ : SectionMap g A.obj A'.obj := SectionMap.ofFamily (fun U x ↦ φ.hom.app (op U) x)
    fun U V a x ↦ (NatTrans.naturality_apply φ.hom a.op x).symm
  have hΨ ⦃U : S.Etale⦄ ⦃V : S'.Etale⦄ (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (P : R1Torsor f F U)
      (P' : R1Torsor f' F' V) (hP' : IsR1Inverse w k hk Φ P P') : Ψ.app k hk (c U P) = c' V P' := by
    let a : V ⟶ o U := Scheme.Etale.toPullback k hk
    obtain ⟨R, hR⟩ := exists_isRestriction hF' a (hex U P).choose
    have e₁ : Ψ.app k hk (c U P) = A'.obj.map a.op (d U P) := congrArg (A'.obj.map a.op) (hφ U P)
    rw [e₁]
    refine (hA'.map_eq a _ R hR).trans ?_
    have e₂ : IsR1Inverse w k hk Φ P R := (hex U P).choose_spec.restrict hR (Scheme.Etale.toPullback_left_fst k hk)
    obtain ⟨i⟩ := e₂.nonempty_iso HΦ hΦ hP'
    exact hA'.eq_of_iso (hF := hF') i
  refine ⟨Ψ, hΨ, fun Ψ' hΨ' ↦ ?_⟩
  · have key {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (x : A.obj.obj (op U)) :
        Ψ'.app k hk x = Ψ.app k hk x := by
      refine Scheme.eq_of_etaleAgreementLocus_eq_univ fun v ↦ ?_
      obtain ⟨U₁, a, P, ⟨u, hu⟩, hP⟩ := hA.exists_local U x (k v)
      obtain ⟨V₁, b, k₁, v₁, hk₁, hka, hv, -⟩ := exists_lift_over k hk a v u hu
      obtain ⟨P', hP'⟩ := exists_isR1Inverse (w := w) (k := k₁) (hk := hk₁) hF hF' HΦ hΦ P
      have hk₂ : (b.left ≫ k) ≫ U.hom = V₁.hom ≫ g := by
        have h₁ : b.left ≫ V.hom = V₁.hom := MorphismProperty.Over.w b
        rw [Category.assoc, hk, ← h₁, Category.assoc]
      have key₁ (Ξ : SectionMap g A.obj A'.obj) : A'.obj.map b.op (Ξ.app k hk x) = Ξ.app k₁ hk₁ (c U₁ P) := by
        rw [← hP]
        exact (Ξ.map_app k hk b _ hk₂ rfl x).trans (Ξ.app_map k₁ hk₁ a _ hk₂ hka x).symm
      refine ⟨V₁, b, v₁, ?_, hv⟩
      exact (key₁ Ψ').trans ((hΨ' k₁ hk₁ P P' hP').trans ((hΨ k₁ hk₁ P P' hP').symm.trans (key₁ Ψ).symm))
    have key' : @SectionMap.app _ _ _ _ _ Ψ' = @SectionMap.app _ _ _ _ _ Ψ := by
      funext U V k hk x
      exact key k hk x
    generalize Ψ = Ψ₀ at key'
    cases Ψ'
    cases Ψ₀
    cases key'
    rfl

end Map

section Iso

variable (hX : IsPullback h f' f g) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}
  {A' : Sheaf S'.smallEtaleTopology (Type u)} {c' : ∀ V : S'.Etale, R1Torsor f' (Scheme.etalePullbackGroup h hF) V → A'.obj.obj (op V)}
  {Ψ : SectionMap g A.obj A'.obj}

/-- The inverse image of sheaves of groups, as a map of sections. -/
abbrev r1Unit (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (h : X' ⟶ X) :
    SectionMap h (F ⋙ forget GrpCat) (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat) :=
  SectionMap.unitGroup h hF

include hX in
/-- If two torsors on `X ×_S U` have isomorphic inverse images on `X' ×_{S'} V`, then their inverse images are isomorphic near each point of `V`, seen
as a point of `U ×_S S'`. -/
lemma isLocallyIsoOverAt_etalePullbackTorsor {U : S.Etale} {V : S'.Etale} {k : V.left ⟶ U.left} {hk : k ≫ U.hom = V.hom ≫ g}
    {P Q : R1Torsor f F U} {P' Q' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V} (hP : IsR1Inverse hX.w k hk (r1Unit hF h) P P')
    (hQ : IsR1Inverse hX.w k hk (r1Unit hF h) Q Q') (φ : P' ≅ Q') (v : V.left) :
    IsLocallyIsoOverAt (pullback.snd (overBase f U) (pullback.fst U.hom g))
      (etalePullbackTorsor (pullback.fst (overBase f U) (pullback.fst U.hom g)) (isSheaf_restrictGroup hF (overProj f U)) P)
      (etalePullbackTorsor (pullback.fst (overBase f U) (pullback.fst U.hom g)) (isSheaf_restrictGroup hF (overProj f U)) Q)
      (pullback.lift k V.hom hk v) := by
  have hV : Etale V.hom := V.prop
  have hU : Etale U.hom := U.prop
  have hF₁ := isSheaf_restrictGroup hF (overProj f U)
  have hF' := Scheme.isSheaf_etalePullbackGroup h hF
  have hFV := isSheaf_restrictGroup hF' (overProj f' V)
  let f₁ := overBase f U
  let g₁ := pullback.fst U.hom g
  let eY := pullback.snd U.hom g
  let h₁ := pullback.fst f₁ g₁
  let f'₁ := pullback.snd f₁ g₁
  have hcond : h₁ ≫ f₁ = f'₁ ≫ g₁ := pullback.condition
  let v₀ : V.left ⟶ pullback U.hom g := pullback.lift k V.hom hk
  have hv₀₁ : v₀ ≫ g₁ = k := pullback.lift_fst _ _ _
  have hv₀₂ : v₀ ≫ eY = V.hom := pullback.lift_snd _ _ _
  have hv₀ : Etale v₀ := by
    have : Etale (v₀ ≫ eY) := by rw [hv₀₂]; infer_instance
    exact Etale.of_comp v₀ eY
  refine ⟨V.left, v₀, hv₀, ⟨v, rfl⟩, ?_⟩
  let d := pullback.fst f'₁ v₀
  let d' := pullback.snd f'₁ v₀
  have hd : d ≫ f'₁ = d' ≫ v₀ := pullback.condition
  let x' : pullback f'₁ v₀ ⟶ X' := hX.lift (d ≫ h₁ ≫ overProj f U) (d' ≫ V.hom) (by
    have e₁ : overProj f U ≫ f = f₁ ≫ U.hom := pullback.condition.symm
    simp only [Category.assoc]
    rw [e₁, reassoc_of% hcond, reassoc_of% hd, ← hk, reassoc_of% hv₀₁])
  have hx'₁ : x' ≫ h = d ≫ h₁ ≫ overProj f U := hX.lift_fst _ _ _
  have hx'₂ : x' ≫ f' = d' ≫ V.hom := hX.lift_snd _ _ _
  let m : pullback f'₁ v₀ ⟶ overEtale f' V := pullback.lift d' x' hx'₂.symm
  have hm₁ : m ≫ overBase f' V = d' := pullback.lift_fst _ _ _
  have hm₂ : m ≫ overProj f' V = x' := pullback.lift_snd _ _ _
  have hmk : m ≫ overChange hX.w k hk = d ≫ h₁ := by
    apply pullback.hom_ext
    · change (m ≫ overChange hX.w k hk) ≫ overBase f U = (d ≫ h₁) ≫ overBase f U
      rw [Category.assoc, overChange_base, reassoc_of% hm₁, Category.assoc]
      change d' ≫ k = d ≫ h₁ ≫ f₁
      rw [hcond, reassoc_of% hd, hv₀₁]
    · change (m ≫ overChange hX.w k hk) ≫ overProj f U = (d ≫ h₁) ≫ overProj f U
      rw [Category.assoc, overChange_proj, reassoc_of% hm₂, hx'₁, Category.assoc]
  have hFd := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h₁ hF₁) d
  have HΦk := isInverseImage_r1ChangeMap (w := hX.w) (k := k) (hk := hk) (SectionMap.isInverseImage_unitGroup (m := h) hF)
  have hΦk := isGroupMap_r1ChangeMap (w := hX.w) (k := k) (hk := hk) (SectionMap.isGroupMap_unitGroup (m := h) hF)
  obtain ⟨Φ', HΦ', hΦ', hcomp⟩ := exists_sectionMap_comp_eq hF₁ hFV hFd HΦk hΦk (d ≫ h₁) hmk
    (isInverseImage_unitGroupOn hF₁ d) (isGroupMap_unitGroupOn hF₁ d)
  have key {R : R1Torsor f F U} {R' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V} (hR : IsR1Inverse hX.w k hk (r1Unit hF h) R R') :
      SectionMap.classMap hFV hFd HΦ' hΦ' R'.class = (etaleRestrictTorsor d (etalePullbackTorsor h₁ hF₁ R)).class := by
    refine (congrArg _ (SectionMap.classMap_class hF₁ hFV HΦk hΦk hR).symm).trans ?_
    exact (SectionMap.classMap_comp hF₁ hFV hFd HΦk hΦk HΦ' hΦ' (isInverseImage_unitGroupOn hF₁ d) (isGroupMap_unitGroupOn hF₁ d) hcomp
      R.class).trans (SectionMap.classMap_class hF₁ hFd (isInverseImage_unitGroupOn hF₁ d) (isGroupMap_unitGroupOn hF₁ d)
        ⟨_, (SectionMap.isEquivariant_unitTorsor (m := h₁) hF₁ R).restrictTarget d (d ≫ h₁) rfl⟩)
  have hPQ : P'.class = Q'.class := (Torsor.class_eq_class_iff _ _).2 ⟨φ⟩
  exact (Torsor.class_eq_class_iff _ _).1 ((key hP).symm.trans ((congrArg _ hPQ).trans (key hQ)))

variable (hΨ : ∀ ⦃U : S.Etale⦄ ⦃V : S'.Etale⦄ (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (P : R1Torsor f F U)
  (P' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V), IsR1Inverse hX.w k hk (r1Unit hF h) P P' → Ψ.app k hk (c U P) = c' V P')

include hX hΨ in
/-- **XIII 1.3.1**: if `F` is cohomologically proper in dimension `≤ 1`, the base change map `a₁ : g^*(R¹f_* F) ⟶ R¹f'_* F'` is an isomorphism of
sheaves, for every change of base `g : S' ⟶ S`. This is stated as: the map of sections `Ψ` of `existsUnique_baseChange` makes `R¹f'_* F'` the inverse
image of `R¹f_* F`. -/
theorem IsDirectImageR1.isInverseImage_baseChange (hA : IsDirectImageR1 f F A c)
    (hA' : IsDirectImageR1 f' (Scheme.etalePullbackGroup h hF) A' c') (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) :
    Ψ.IsInverseImage := by
  have hF' := Scheme.isSheaf_etalePullbackGroup h hF
  have HΦ := SectionMap.isInverseImage_unitGroup (m := h) hF
  have hΦ := SectionMap.isGroupMap_unitGroup (m := h) hF
  have hg : IsPullback g (𝟙 S') (𝟙 S) g := IsPullback.of_vert_isIso ⟨by simp⟩
  refine ⟨fun V z v ↦ ?_, fun U x y V k hk hxy v ↦ ?_⟩
  · obtain ⟨V₁, α₁, P', ⟨v₁, hv₁⟩, hP'⟩ := hA'.exists_local V z v
    have hV₁ : Etale V₁.hom := V₁.prop
    obtain ⟨Y₁, X₁, e, he, e', he', f₁, hsq, P, Y'₂, X'₂, a, ha, b, hb, a', ha', f'₂, hsq', b', hb', w, hv, ⟨Θ⟩⟩ :=
      hcp.2 g (𝟙 S') g h f' hg hX V₁.hom (overProj f' V₁) (overBase f' V₁) (isPullback_over f' V₁) P' v₁
    let W : S.Etale := Scheme.Etale.mk e
    let V' : S'.Etale := Scheme.Etale.mk (a ≫ V₁.hom)
    let α : V' ⟶ V₁ := MorphismProperty.Over.homMk a rfl
    -- the torsor on the fibre product
    let r : overEtale f W ⟶ X₁ := hsq.lift (overProj f W) (overBase f W) pullback.condition.symm
    have hr₁ : r ≫ e' = overProj f W := hsq.lift_fst _ _ _
    have hr₂ : r ≫ f₁ = overBase f W := hsq.lift_snd _ _ _
    have hr₁' : r ≫ e' = overProj f W ≫ 𝟙 _ := hr₁.trans (Category.comp_id _).symm
    let Φr := (SectionMap.id (F ⋙ forget GrpCat)).restrict e' (overProj f W) r hr₁'
    have HΦr : Φr.IsInverseImage := SectionMap.isInverseImage_id.restrict _ _ _ _
    have hΦr : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup F (overProj f W)) Φr :=
      SectionMap.isGroupMap_id.restrict _ _ _ _
    have hF₁ := isSheaf_restrictGroup hF e'
    have hF₂ := isSheaf_restrictGroup hF (overProj f W)
    obtain ⟨P₀, Θ₀, hΘ₀⟩ := SectionMap.exists_torsor hF₁ hF₂ HΦr hΦr P
    -- the restriction of `P'`
    obtain ⟨R, hR⟩ := exists_isRestriction hF' α P'
    let s : overEtale f' V' ⟶ X'₂ := hsq'.lift (overMap f' α) (overBase f' V') (overMap_base f' α)
    have hs₁ : s ≫ a' = overMap f' α := hsq'.lift_fst _ _ _
    have hs₂ : s ≫ f'₂ = overBase f' V' := hsq'.lift_snd _ _ _
    have hbw : b ≫ W.hom = V'.hom ≫ g := hb.trans (Category.assoc _ _ _).symm
    -- the two ways from `P` to `R`
    have hsb : overChange hX.w (U := W) (V := V') b hbw ≫ r = s ≫ b' := by
      apply hsq.hom_ext
      · have e₁ := overChange_proj hX.w (U := W) (V := V') b hbw
        rw [Category.assoc, hr₁, e₁, Category.assoc, w, reassoc_of% hs₁, ← Category.assoc (overMap f' α), overMap_proj]
      · have e₁ := overChange_base hX.w (U := W) (V := V') b hbw
        rw [Category.assoc, hr₂, Category.assoc, hb', reassoc_of% hs₂]
        exact e₁
    have hsw : (s ≫ b') ≫ e' = overProj f' V' ≫ h := by
      rw [← hsb, Category.assoc, hr₁, overChange_proj]
    have hPR := isTorsorInverseImage_of_torsorInverseImageMap hF w s ((overMap_proj f' α).trans (Category.comp_id _).symm) hs₁ Θ (R := R) rfl hsw hR
    have hPR' : IsR1Inverse hX.w (U := W) (V := V') b hbw (r1Unit hF h) P₀ R := by
      obtain ⟨R', hR'⟩ := exists_isR1Inverse (w := hX.w) (U := W) (V := V') (k := b) (hk := hbw) hF hF' HΦ hΦ P₀
      let Ψ₀ := (SectionMap.unitGroup h hF).restrict e' (overProj f' V') (s ≫ b') hsw
      have HΨ₀ : Ψ₀.IsInverseImage := (SectionMap.isInverseImage_unitGroup hF).restrict _ _ _ _
      have hΨ₀ : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V')) Ψ₀ :=
        (SectionMap.isGroupMap_unitGroup hF).restrict _ _ _ _
      have e₁ : SectionMap.IsTorsorInverseImage (G := restrictGroup F e') (G' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V'))
          Ψ₀ P R' := by
        refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F e') (G' := restrictGroup F (overProj f W))
          (G'' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V')) (Φ := Φr)
          (Φ' := r1ChangeMap hX.w (U := W) (V := V') b hbw (r1Unit hF h)) (ht := hsb) (fun C N j hj x ↦ ?_) ⟨Θ₀, hΘ₀⟩ hR'
        have hj' : j ≫ C.hom ≫ e' = (N.hom ≫ overProj f' V') ≫ h := by
          rw [reassoc_of% hj, ← Category.assoc s, hsw, Category.assoc]
        refine (SectionMap.restrict_comp_app (SectionMap.id (F ⋙ forget GrpCat)) (SectionMap.unitGroup h hF) (Category.comp_id h)
          e' (overProj f W) (overProj f' V') r hr₁' (overChange hX.w (U := W) (V := V') b hbw) (overChange_proj hX.w (U := W) (V := V') b hbw)
          hsb j hj hj' x).trans ?_
        exact SectionMap.id_comp_app (SectionMap.unitGroup h hF) (W := (Scheme.Etale.map e').obj C)
          (N := (Scheme.Etale.map (overProj f' V')).obj N) j hj' x
      obtain ⟨i⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso HΨ₀ hΨ₀ e₁ hPR
      exact hR'.of_iso (Iso.refl _) i
    obtain ⟨v₂, hv₂⟩ := hv
    refine ⟨V', α ≫ α₁, W, b, hbw, c W P₀, ⟨v₂, ?_⟩, ?_⟩
    · rw [← hv₁, ← hv₂]
      exact Scheme.Hom.comp_apply _ _ _
    · rw [op_comp, Functor.map_comp_apply, hP', hA'.map_eq α P' R hR, hΨ (U := W) (V := V') b hbw P₀ R hPR']
  · -- near the image of `v`, the two sections are classes of torsors
    obtain ⟨U₁, a₁, P₁, ⟨u₁, hu₁⟩, hP₁⟩ := hA.exists_local U x (k v)
    obtain ⟨U₂, a₂, Q, ⟨u₂, hu₂⟩, hQ⟩ := hA.exists_local U₁ (A.obj.map a₁.op y) u₁
    obtain ⟨P, hP⟩ := exists_isRestriction hF a₂ P₁
    have hx : A.obj.map (a₂ ≫ a₁).op x = c U₂ P := by
      rw [op_comp, Functor.map_comp_apply, hP₁, hA.map_eq a₂ P₁ P hP]
    have hy : A.obj.map (a₂ ≫ a₁).op y = c U₂ Q := by rw [op_comp, Functor.map_comp_apply, hQ]
    have hu : (a₂ ≫ a₁).left u₂ = k v := (Scheme.Hom.comp_apply a₂.left a₁.left u₂).trans ((congrArg _ hu₂).trans hu₁)
    obtain ⟨V₁, b, k₁, v₁, hk₁, hka, hv, hku⟩ := exists_lift_over k hk (a₂ ≫ a₁) v u₂ hu
    have hk₂ : (b.left ≫ k) ≫ U.hom = V₁.hom ≫ g := by
      have h₁ : b.left ≫ V.hom = V₁.hom := MorphismProperty.Over.w b
      rw [Category.assoc, hk, ← h₁, Category.assoc]
    have key₁ (z : A.obj.obj (op U)) : A'.obj.map b.op (Ψ.app k hk z) = Ψ.app k₁ hk₁ (A.obj.map (a₂ ≫ a₁).op z) :=
      (Ψ.map_app k hk b _ hk₂ rfl z).trans (Ψ.app_map k₁ hk₁ (a₂ ≫ a₁) _ hk₂ hka z).symm
    obtain ⟨P', hP'⟩ := exists_isR1Inverse (w := hX.w) (k := k₁) (hk := hk₁) hF hF' HΦ hΦ P
    obtain ⟨Q', hQ'⟩ := exists_isR1Inverse (w := hX.w) (k := k₁) (hk := hk₁) hF hF' HΦ hΦ Q
    have hPQ : c' V₁ P' = c' V₁ Q' := by
      rw [← hΨ k₁ hk₁ P P' hP', ← hΨ k₁ hk₁ Q Q' hQ', ← hx, ← hy, ← key₁, ← key₁, hxy]
    -- near `v₁`, the two inverse images are isomorphic
    obtain ⟨V₀, v', _, ⟨v₂, hv₂⟩, ⟨φ⟩⟩ := hA'.eq_local V₁ P' Q' hPQ v₁
    obtain ⟨P₂, hP₂⟩ := exists_isRestriction hF' (etaleOverHom V₁ v') P'
    obtain ⟨Q₂, hQ₂⟩ := exists_isRestriction hF' (etaleOverHom V₁ v') Q'
    obtain ⟨ψ⟩ := hP₂.nonempty_iso_of_etaleRestrictTorsor hQ₂ φ
    let V₂ := etaleOver V₁ v'
    have hk₃ : (v' ≫ k₁) ≫ U₂.hom = V₂.hom ≫ g := (Category.assoc _ _ _).trans ((congrArg (v' ≫ ·) hk₁).trans (Category.assoc _ _ _).symm)
    have hloc := isLocallyIsoOverAt_etalePullbackTorsor hX hF (V := V₂) (hP'.restrict hP₂ (k' := v' ≫ k₁) (hk' := hk₃) rfl)
      (hQ'.restrict hQ₂ (k' := v' ≫ k₁) (hk' := hk₃) rfl) ψ v₂
    have hU₂ : Etale U₂.hom := U₂.prop
    obtain ⟨N, a₃, ⟨n, hn⟩, ha₃⟩ := hA.exists_map_eq (hF := hF) (hcp.1.2 g (𝟙 S') g hg U₂.hom (overProj f U₂) (overBase f U₂) (isPullback_over f U₂)
      (pullback.snd U₂.hom g) (pullback.fst U₂.hom g) (IsPullback.of_hasPullback U₂.hom g) _ _ (IsPullback.of_hasPullback _ _) P Q _ hloc)
    refine ⟨N, a₃ ≫ a₂ ≫ a₁, n, ?_, ?_⟩
    · have e₁ : pullback.lift (v' ≫ k₁) V₂.hom hk₃ ≫ pullback.fst U₂.hom g = v' ≫ k₁ := pullback.lift_fst _ _ _
      have hn' : a₃.left n = k₁ (v' v₂) := hn.trans ((Scheme.Hom.comp_apply _ _ v₂).symm.trans ((congr($e₁ v₂)).trans (Scheme.Hom.comp_apply _ _ v₂)))
      rw [hv₂, hku] at hn'
      exact (Scheme.Hom.comp_apply a₃.left (a₂ ≫ a₁).left n).trans ((congrArg _ hn').trans hu)
    · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx, hy, ha₃]

end Iso

end SGA.SGA1.ExposeXIII
