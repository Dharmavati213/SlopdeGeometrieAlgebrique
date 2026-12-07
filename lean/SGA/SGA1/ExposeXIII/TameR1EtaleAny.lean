/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameR1Sheaf

/-!
# SGA 1, Exposé XIII, 2.1.2: `R¹_tame` and étale morphisms, for every sheaf of groups

`TameR1Sheaf` proves that `R¹_tame i_* F` respects étale morphisms, if `F` is locally constant with finite values. Here `F` is any sheaf of groups.

* `IsTameOn.of_comp_eq`: tameness does not depend on the name of the open immersion.
* `nonempty_etalePullback_tameR1Sheaf_iso_of_etale`: the inverse image of `R¹_tame i_* F` on a scheme étale over `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Tame

variable {X S U : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i]

/-- Tameness depends only on the open immersion and the sheaf up to isomorphism. -/
lemma IsTameOn.of_comp_eq {A : Sheaf U.smallEtaleTopology (Type u)} (h : IsTameOn p Y i A) {U₁ : Scheme.{u}} (i₁ : U₁ ⟶ X) [IsOpenImmersion i₁]
    (c : U₁ ⟶ U) (hc : c ≫ i = i₁) : IsTameOn p Y i₁ ((etalePullback c).obj A) := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  let κ' : Spec (.of K) ⟶ (i.opensRange : Scheme.{u}) := κ ≫ i₁.isoOpensRange.inv ≫ c ≫ i.isoOpensRange.hom
  have hκ' : κ' ≫ i.opensRange.ι = κ ≫ i₁.opensRange.ι := by
    have h₁ : i.isoOpensRange.hom ≫ i.opensRange.ι = i := by simp
    have h₂ : i₁.isoOpensRange.inv ≫ i₁ = i₁.opensRange.ι := by simp
    simp only [κ', Category.assoc, h₁, hc, h₂]
  obtain ⟨L, _, _, _, _, _, hL, ⟨φ⟩⟩ := h Ω s y hy K κ' (hκ'.trans hκ)
  have hcomp : κ ≫ i₁.isoOpensRange.inv ≫ c = κ' ≫ i.isoOpensRange.inv := by simp [κ']
  let ψ : (etalePullback κ).obj ((etalePullback i₁.isoOpensRange.inv).obj ((etalePullback c).obj A)) ≅
      (etalePullback κ').obj ((etalePullback i.isoOpensRange.inv).obj A) :=
    (etalePullback κ).mapIso ((Scheme.etalePullbackComp i₁.isoOpensRange.inv c).app A) ≪≫ etalePullbackSquareIso hcomp A
  exact ⟨L, _, _, _, _, _, hL, ⟨(sheafToPresheaf _ _).mapIso ψ ≪≫ φ⟩⟩

end Tame

section Etale

variable {X S U X' U' : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] {i' : U' ⟶ X'} [IsOpenImmersion i'] {g : X' ⟶ X}
  {h : U' ⟶ U} [Etale g] [Etale h] (hX : IsPullback h i' i g) {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) (hY : IsNormalCrossingsSupport p Y)

/-- A torsor on `U ×_X T` is tame if and only if the same torsor, seen on `U' ×_{X'} T`, is tame. There is no condition on `F`. -/
lemma isTameTorsor_iff_of_isR1Inverse_of_etale {T : X'.Etale} {P : R1Torsor i F (etaleImage (g := g) T)} {P' : R1Torsor i' (restrictGroup F h) T}
    (hP : IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) P P') : IsTameTorsor p Y P ↔ IsTameTorsor (g ≫ p) (g ⁻¹' Y) P' := by
  let W := etaleImage (g := g) T
  let ε := etaleChange hX T
  obtain ⟨Θ, hΘ⟩ := hP
  have HΘ : Θ.IsInverseImage := Scheme.isInverseImage_of_isEquivariant (G := restrictGroup F (overProj i W))
    (G' := restrictGroup (restrictGroup F h) (overProj i' T)) (isInverseImage_r1ChangeMap (isInverseImage_idOn h))
      (isGroupMap_r1ChangeMap (isGroupMap_idOn h)) hΘ
  let j : (etalePullback ε).obj P.toSheaf ≅ P'.toSheaf := asIso (Scheme.IsInverseImageMap.toHom (A := P.toSheaf) (A' := P'.toSheaf) HΘ.isInverseImageMap)
  have hε : ε ≫ overBase i W = overBase i' T := (overChange_base _ _ _).trans (Category.comp_id _)
  constructor
  · intro hPt
    have h₁ := IsTameOn.of_comp_eq hPt (overBase i' T) ε hε
    refine IsTameOn.of_iso j ?_
    exact IsTamelyRamifiedSheaf.congr (Category.assoc _ _ _) rfl h₁
  · intro hPt
    have hε' : etaleChangeInv hX T ≫ overBase i' T = overBase i W := etaleChangeInv_base hX T
    have h₁ := IsTameOn.of_comp_eq hPt (overBase i W) (etaleChangeInv hX T) hε'
    let j' : (etalePullback (etaleChangeInv hX T)).obj P'.toSheaf ≅ P.toSheaf :=
      (etalePullback (etaleChangeInv hX T)).mapIso j.symm ≪≫ (Scheme.etalePullbackComp (etaleChangeInv hX T) ε).app _ ≪≫
        eqToIso (by rw [etaleChangeInv_change]) ≪≫ etalePullbackIdIso P.toSheaf
    refine IsTameOn.of_iso j' ?_
    exact IsTamelyRamifiedSheaf.congr (Category.assoc _ _ _).symm rfl h₁

variable {Ψ : SectionMap g (directImageR1 i hF).obj (directImageR1 i' (isSheaf_restrictGroup hF h)).obj} (hΨ : IsEtaleClassMap hX hF Ψ)

include hΨ in
/-- The map of sections sends the classes of tame torsors to the classes of tame torsors. -/
lemma app_mem_tameR1Subfunctor_of_etale ⦃W : X.Etale⦄ ⦃T : X'.Etale⦄ (k : T.left ⟶ W.left)
    (hk : k ≫ W.hom = T.hom ≫ g) {z : (directImageR1 i hF).obj.obj (op W)} (hz : z ∈ (tameR1Subfunctor hY hF (i := i)).obj (op W)) :
    Ψ.app k hk z ∈ (tameR1Subfunctor (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')).obj (op T) := fun t ↦ by
  have hF' : Presieve.IsSheaf U'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  obtain ⟨W₁, a, P, ⟨w₁, hw₁⟩, hP, hzP⟩ := hz (k t)
  obtain ⟨T₁, b, k₁, t₁, hk₁, hka, ht₁, hkt⟩ := exists_lift_over k hk a t w₁ hw₁
  let c := etaleImageHom k₁ hk₁
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF c P
  obtain ⟨Q', hQ'⟩ := exists_isR1Inverse (w := hX.w) (k := 𝟙 T₁.left) (hk := etaleImage_w T₁) hF hF' (isInverseImage_idOn h) (isGroupMap_idOn h) Q
  refine ⟨T₁, b, Q', ⟨t₁, ht₁⟩, (isTameTorsor_iff_of_isR1Inverse_of_etale hX hQ').1 (hP.restrict hY hF hQ), ?_⟩
  have hkb : (b.left ≫ k) ≫ W.hom = T₁.hom ≫ g := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w b]
  refine (Ψ.map_app k hk b (b.left ≫ k) hkb rfl z).trans ((Ψ.app_map k₁ hk₁ a (b.left ≫ k) hkb hka z).symm.trans ?_)
  refine (Ψ.app_map (𝟙 T₁.left) (etaleImage_w T₁) c k₁ hk₁ (Category.id_comp k₁) ((directImageR1 i hF).obj.map a.op z)).symm.trans ?_
  rw [hzP, (isDirectImageR1_directImageR1 i hF).map_eq c P Q hQ]
  exact hΨ T₁ Q Q' hQ'

/-- The map of sections from `R¹_tame i_* F` to `R¹_tame i'_* F'`. -/
def tameSectionMapOfEtale : SectionMap g (tameR1Subfunctor hY hF (i := i)).toFunctor
      (tameR1Subfunctor (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')).toFunctor where
  app k hk z := ⟨Ψ.app k hk z.1, app_mem_tameR1Subfunctor_of_etale hX hF hY hΨ k hk z.2⟩
  map_app k hk a k' hk' hkk z := Subtype.ext (Ψ.map_app k hk a k' hk' hkk z.1)
  app_map k hk b k' hk' hkk z := Subtype.ext (Ψ.app_map k hk b k' hk' hkk z.1)

lemma isInverseImage_tameSectionMapOfEtale : (tameSectionMapOfEtale hX hF hY hΨ).IsInverseImage where
  exists_local T z' t := by
    obtain ⟨T₁, b, P', ht, hP', hz'⟩ := z'.2 t
    obtain ⟨P, hP⟩ := exists_isR1Inverse_of_etale hX hF P'
    have hPt : IsTameTorsor p Y P := (isTameTorsor_iff_of_isR1Inverse_of_etale hX hP).2 hP'
    exact ⟨T₁, b, etaleImage (g := g) T₁, 𝟙 T₁.left, etaleImage_w T₁, tameR1SheafClass hY hF P hPt, ht,
      Subtype.ext (Eq.trans hz' (hΨ T₁ P P' hP).symm)⟩
  eq_local W z y T k hk hzy t := by
    obtain ⟨W', b, w, hw, e⟩ := exists_map_eq_of_app_eq' hX hF hΨ k hk (congrArg Subtype.val hzy) t
    exact ⟨W', b, w, hw, Subtype.ext e⟩

include hX in
/-- The inverse image of `R¹_tame i_* F` on a scheme étale over `X`, for every sheaf of groups `F`. -/
theorem nonempty_etalePullback_tameR1Sheaf_iso_of_etale :
    Nonempty ((etalePullback g).obj (tameR1Sheaf hY hF (i := i)) ≅ tameR1Sheaf (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isEtaleClassMap hX hF
  have H := isInverseImage_tameSectionMapOfEtale hX hF hY hΨ
  exact ⟨asIso (Scheme.IsInverseImageMap.toHom (A := tameR1Sheaf hY hF (i := i))
    (A' := tameR1Sheaf (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')) H.isInverseImageMap)⟩

end Etale

end SGA.SGA1.ExposeXIII
