/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.BaseChangeAlgClosed
import SGA.SGA1.ExposeX.SteinEtale

/-!
# SGA 1, X.1.7: the fundamental group of a product, for any geometric point

X.1.7: let `k` be an algebraically closed field, `X` and `Y` connected over `k`, `X` proper over `k`
and `Y` locally noetherian. For every geometric point `c` of `X ×ₖ Y` with values in an
algebraically closed field, `π₁(X ×ₖ Y, c) → π₁(X) × π₁(Y)` is an isomorphism
(`bijective_map_prod_of_isAlgClosed`).

`Product` proves this for `X` reduced and `c` rational over `k`. Here both conditions are removed:

* for a geometric point with values in any algebraically closed field, the geometric fibre of
  `X ×ₖ Y ⟶ Y` is `X ⊗ₖ L` with `L` algebraically closed, and `π₁(X ⊗ₖ L) = π₁(X)` by X.1.8. SGA
  proceeds in the other order: it proves X.1.7 for rational points, deduces X.1.8, and then X.1.7
  in general;
* `X` is replaced by `X_red`, which does not change the fundamental groups (IX.1.7).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

section Reduced

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sY : Y ⟶ Spec (.of k))

/-- X.1.7 for `X` reduced, at a geometric point with values in any algebraically closed field. -/
theorem bijective_map_prod_of_isReduced [IsProper sX] [IsReduced X] [ConnectedSpace X]
    [IsLocallyNoetherian Y] [ConnectedSpace Y] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (c : Spec (.of Ω) ⟶ pullback sX sY) :
    Function.Bijective ((ExposeV.etaleFundamentalGroup.map Ω (pullback.fst sX sY) c).prod
      (ExposeV.etaleFundamentalGroup.map Ω (pullback.snd sX sY) c)) := by
  have : IsSeparable sX :=
    (isSeparable_iff_of_field sX).mpr (GeometricallyReduced.of_perfectField sX)
  let f := pullback.snd sX sY
  let b := c ≫ f
  let y := b (IsLocalRing.closedPoint Ω)
  let φ := Y.descResidueField (Scheme.stalkClosedPointTo b)
  have hb : Spec.map φ ≫ Y.fromSpecResidueField y = b :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω Y b
  let _ : Algebra (Y.residueField y) Ω := φ.hom.toAlgebra
  let L := AlgebraicClosure (Y.residueField y)
  let ψ := IsAlgClosed.lift (R := Y.residueField y) (S := L) (M := Ω)
  let t : Spec (.of Ω) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have ht : t ≫ geometricPoint Y y = b := by
    rw [geometricPoint, ← Category.assoc, ← Spec.map_comp, ← hb]
    congr 2
    ext x
    exact ψ.commutes x
  let a : Spec (.of Ω) ⟶ pullback f (geometricPoint Y y) := pullback.lift c t ht.symm
  obtain ⟨hex, hsurj⟩ := homotopyExactSequence steinFactorizationEtaleStatement f
    (isIso_app_snd sX sY) y Ω a
  -- the geometric fibre is `X ⊗ₖ L`, and X.1.8 applies
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective (geometricPoint Y y ≫ sY)
  let _ : Algebra k L := ρ.hom.toAlgebra
  have hsq := (IsPullback.of_hasPullback f (geometricPoint Y y)).flip.paste_vert
    (IsPullback.of_hasPullback sX sY).flip
  have hequiv : (ExposeV.FEt.pullback
      (pullback.fst f (geometricPoint Y y) ≫ pullback.fst sX sY)).IsEquivalence := by
    have hρ' : Spec.map (CommRingCat.ofHom (algebraMap k L)) = geometricPoint Y y ≫ sY := hρ
    have h8 := baseChangeAlgClosedStatement k L sX
    have hsq' : IsPullback (pullback.fst f (geometricPoint Y y) ≫ pullback.fst sX sY)
        (pullback.snd f (geometricPoint Y y)) sX
        (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
      rw [hρ']
      exact hsq.flip
    have he : hsq'.isoPullback.hom ≫ pullback.fst sX _ =
        pullback.fst f (geometricPoint Y y) ≫ pullback.fst sX sY := hsq'.isoPullback_hom_fst
    have : (ExposeV.FEt.pullback (hsq'.isoPullback.hom ≫ pullback.fst sX _)).IsEquivalence :=
      ExposeV.FEt.isEquivalence_pullback_comp _ _
    exact Functor.isEquivalence_of_iso (MorphismProperty.Over.pullbackCongr he)
  have hbij : Function.Bijective
      ((ExposeV.etaleFundamentalGroup.map Ω (pullback.fst sX sY)
        (a ≫ pullback.fst f (geometricPoint Y y))).comp
        (ExposeV.etaleFundamentalGroup.map Ω (pullback.fst f (geometricPoint Y y)) a)) := by
    have : (ExposeV.FEt.pullback (pullback.fst sX sY) ⋙
        ExposeV.FEt.pullback (pullback.fst f (geometricPoint Y y))).IsEquivalence :=
      Functor.isEquivalence_of_iso
        (MorphismProperty.Over.pullbackComp (pullback.fst f (geometricPoint Y y))
          (pullback.fst sX sY))
    rw [ExposeV.etaleFundamentalGroup.map, ExposeV.etaleFundamentalGroup.map,
      ExposeV.autMap_comp]
    exact ExposeV.autMap_bijective _ _
  have key := bijective_prod_of_bijective_comp _ _ _ hbij hex hsurj
  rwa [pullback.lift_fst] at key

end Reduced

section AutMap

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- Two identifications of fibre functors give maps that differ by a conjugation. -/
lemma autMap_eq_conjAut (H : C ⥤ D) {F : D ⥤ FintypeCat.{u}} {F₁ F₂ : C ⥤ FintypeCat.{u}}
    (e₁ : H ⋙ F ≅ F₁) (e₂ : H ⋙ F ≅ F₂) :
    ExposeV.autMap H e₂ = (e₁.symm ≪≫ e₂).conjAut.toMonoidHom.comp (ExposeV.autMap H e₁) := by
  ext σ : 1
  apply Iso.ext
  refine NatTrans.ext (funext fun X ↦ ?_)
  change (ExposeV.autMap H e₂ σ).hom.app X =
    ((e₁.symm ≪≫ e₂).conjAut (ExposeV.autMap H e₁ σ)).hom.app X
  rw [Iso.conjAut_hom, Iso.conj_apply]
  simp [ExposeV.autMap_hom_app]

/-- Bijectivity of the map to a product, transported along equivalences: let `K` and `L` be
equivalences with `L ⋙ H₁' ≅ H₁ ⋙ K` and `H₂' ≅ H₂ ⋙ K`. If `(H₁', H₂')` induce a bijection
`π(Z') → π(X') × π(Y)`, then `(H₁, H₂)` induce a bijection `π(Z) → π(X) × π(Y)`. -/
lemma bijective_prod_autMap {CX CX' CY CZ CZ' : Type*} [Category CX] [Category CX'] [Category CY]
    [Category CZ] [Category CZ'] (K : CZ ⥤ CZ') [K.IsEquivalence] (L : CX ⥤ CX') [L.IsEquivalence]
    (H₁ : CX ⥤ CZ) (H₂ : CY ⥤ CZ) (H₁' : CX' ⥤ CZ') (H₂' : CY ⥤ CZ')
    (ρ₁ : L ⋙ H₁' ≅ H₁ ⋙ K) (ρ₂ : H₂' ≅ H₂ ⋙ K)
    {FX : CX ⥤ FintypeCat.{u}} {FX' : CX' ⥤ FintypeCat.{u}} {FY FY' : CY ⥤ FintypeCat.{u}}
    {FZ : CZ ⥤ FintypeCat.{u}} {FZ' : CZ' ⥤ FintypeCat.{u}} (eK : K ⋙ FZ' ≅ FZ)
    (eL : L ⋙ FX' ≅ FX) (e₁ : H₁ ⋙ FZ ≅ FX) (e₂ : H₂ ⋙ FZ ≅ FY) (e₁' : H₁' ⋙ FZ' ≅ FX')
    (e₂' : H₂' ⋙ FZ' ≅ FY')
    (h : Function.Bijective ((ExposeV.autMap H₁' e₁').prod (ExposeV.autMap H₂' e₂'))) :
    Function.Bijective ((ExposeV.autMap H₁ e₁).prod (ExposeV.autMap H₂ e₂)) := by
  have hK : Function.Bijective (ExposeV.autMap K eK) := ExposeV.autMap_bijective _ _
  have hL : Function.Bijective (ExposeV.autMap L eL) := ExposeV.autMap_bijective _ _
  -- the two ways around, up to conjugation
  have h₁ : ∃ θ : Aut FX ≃* Aut FX, (ExposeV.autMap H₁ e₁).comp (ExposeV.autMap K eK) =
      (θ.toMonoidHom.comp (ExposeV.autMap L eL)).comp (ExposeV.autMap H₁' e₁') := by
    let i := Functor.associator H₁ K FZ' ≪≫ Functor.isoWhiskerLeft H₁ eK ≪≫ e₁
    let i' := Functor.associator L H₁' FZ' ≪≫ Functor.isoWhiskerLeft L e₁' ≪≫ eL
    refine ⟨(i'.symm ≪≫ Functor.isoWhiskerRight ρ₁ FZ' ≪≫ i).conjAut, ?_⟩
    rw [ExposeV.autMap_comp, MonoidHom.comp_assoc, ExposeV.autMap_comp,
      ← ExposeV.autMap_congr ρ₁, autMap_eq_conjAut (L ⋙ H₁') i']
  have h₂ : ∃ θ : Aut FY' ≃* Aut FY, (ExposeV.autMap H₂ e₂).comp (ExposeV.autMap K eK) =
      θ.toMonoidHom.comp (ExposeV.autMap H₂' e₂') := by
    let i := Functor.associator H₂ K FZ' ≪≫ Functor.isoWhiskerLeft H₂ eK ≪≫ e₂
    refine ⟨(e₂'.symm ≪≫ Functor.isoWhiskerRight ρ₂ FZ' ≪≫ i).conjAut, ?_⟩
    rw [ExposeV.autMap_comp, ← ExposeV.autMap_congr ρ₂, autMap_eq_conjAut H₂' e₂']
  obtain ⟨θ₁, h₁⟩ := h₁
  obtain ⟨θ₂, h₂⟩ := h₂
  have hcomp : Function.Bijective (((ExposeV.autMap H₁ e₁).prod (ExposeV.autMap H₂ e₂)).comp
      (ExposeV.autMap K eK)) := by
    have : ((ExposeV.autMap H₁ e₁).prod (ExposeV.autMap H₂ e₂)).comp (ExposeV.autMap K eK) =
        ((θ₁.toMonoidHom.comp (ExposeV.autMap L eL)).prodMap θ₂.toMonoidHom).comp
          ((ExposeV.autMap H₁' e₁').prod (ExposeV.autMap H₂' e₂')) := by
      ext σ : 1
      exact Prod.ext (DFunLike.congr_fun h₁ σ) (DFunLike.congr_fun h₂ σ)
    rw [this, MonoidHom.coe_comp, MonoidHom.coe_prodMap]
    exact ((θ₁.bijective.comp hL).prodMap θ₂.bijective).comp h
  rw [MonoidHom.coe_comp] at hcomp
  exact (Function.Bijective.of_comp_iff _ hK).mp hcomp

end AutMap

section General

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sY : Y ⟶ Spec (.of k))

/-- A geometric point lifts along a surjective closed immersion. -/
lemma exists_comp_eq_of_isClosedImmersion {X' X : Scheme.{u}} (i : X' ⟶ X) [IsClosedImmersion i]
    [Surjective i] {Ω : Type u} [Field Ω] (c : Spec (.of Ω) ⟶ X) :
    ∃ c' : Spec (.of Ω) ⟶ X', c' ≫ i = c := by
  have : IsIso (pullback.snd i c) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd i c) ≫ pullback.fst i c, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **X.1.7.** Let `k` be an algebraically closed field, `X` and `Y` connected schemes over `k`, `X`
proper over `k` and `Y` locally noetherian, and `c` a geometric point of `X ×ₖ Y` with values in an
algebraically closed field. Then `π₁(X ×ₖ Y, c) → π₁(X, c) × π₁(Y, c)` is an isomorphism. -/
theorem bijective_map_prod_of_isAlgClosed [IsProper sX] [ConnectedSpace X] [IsLocallyNoetherian Y]
    [ConnectedSpace Y] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (c : Spec (.of Ω) ⟶ pullback sX sY) :
    Function.Bijective ((ExposeV.etaleFundamentalGroup.map Ω (pullback.fst sX sY) c).prod
      (ExposeV.etaleFundamentalGroup.map Ω (pullback.snd sX sY) c)) := by
  let i := X.nilradical.subschemeι
  have := isReduced_nilradical_subscheme X
  have hi : IsHomeomorph i :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, i.surjective⟩
  have : ConnectedSpace X.nilradical.subscheme :=
    (IsHomeomorph.homeomorph _ hi).symm.surjective.connectedSpace
      (IsHomeomorph.homeomorph _ hi).symm.continuous
  let i' : pullback (i ≫ sX) sY ⟶ pullback sX sY :=
    pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hw : i' ≫ pullback.fst sX sY = pullback.fst (i ≫ sX) sY ≫ i := by simp [i']
  have h₂ : i' ≫ pullback.snd sX sY = pullback.snd (i ≫ sX) sY := by simp [i']
  have hsq : IsPullback i' (pullback.fst (i ≫ sX) sY) (pullback.fst sX sY) i :=
    IsPullback.of_right (h₁₁ := i') (h₁₂ := pullback.snd sX sY)
      (by rw [h₂]; exact (IsPullback.of_hasPullback (i ≫ sX) sY).flip) hw
      (IsPullback.of_hasPullback sX sY).flip
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback hsq.flip
    (inferInstance : IsClosedImmersion X.nilradical.subschemeι)
  have : Surjective i' := MorphismProperty.of_isPullback hsq.flip
    (inferInstance : Surjective X.nilradical.subschemeι)
  have := FEt.isEquivalence_pullback_of_isClosedImmersion i
  have := FEt.isEquivalence_pullback_of_isClosedImmersion i'
  obtain ⟨c', rfl⟩ := exists_comp_eq_of_isClosedImmersion i' c
  have hx : (c' ≫ pullback.fst (i ≫ sX) sY) ≫ i = (c' ≫ i') ≫ pullback.fst sX sY := by
    rw [Category.assoc, Category.assoc, hw]
  exact bijective_prod_autMap (ExposeV.FEt.pullback i') (ExposeV.FEt.pullback i)
    (ExposeV.FEt.pullback (pullback.fst sX sY)) (ExposeV.FEt.pullback (pullback.snd sX sY))
    (ExposeV.FEt.pullback (pullback.fst (i ≫ sX) sY))
    (ExposeV.FEt.pullback (pullback.snd (i ≫ sX) sY))
    ((MorphismProperty.Over.pullbackComp (pullback.fst (i ≫ sX) sY) i).symm ≪≫
      MorphismProperty.Over.pullbackCongr hw.symm ≪≫
        MorphismProperty.Over.pullbackComp i' (pullback.fst sX sY))
    (MorphismProperty.Over.pullbackCongr h₂.symm ≪≫
      MorphismProperty.Over.pullbackComp i' (pullback.snd sX sY))
    (ExposeV.FEt.pullbackFiberIso Ω i' c')
    (ExposeV.FEt.pullbackFiberIso Ω i (c' ≫ pullback.fst (i ≫ sX) sY) ≪≫
      ExposeV.FEt.fiberCongr Ω hx)
    (ExposeV.FEt.pullbackFiberIso Ω (pullback.fst sX sY) (c' ≫ i'))
    (ExposeV.FEt.pullbackFiberIso Ω (pullback.snd sX sY) (c' ≫ i'))
    (ExposeV.FEt.pullbackFiberIso Ω (pullback.fst (i ≫ sX) sY) c')
    (ExposeV.FEt.pullbackFiberIso Ω (pullback.snd (i ≫ sX) sY) c')
    (bijective_map_prod_of_isReduced (i ≫ sX) sY Ω c')

end General

end SGA.SGA1.ExposeX
