/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorPullback

/-!
# Torsors and a functor which is fully faithful on some sheaves

Let `L` be a functor between categories of sheaves of sets, preserving finite limits and epimorphisms, and
`G` a sheaf of groups. Let `Φ` be a class of sheaves, stable under finite products and containing `G`, such
that `L` is bijective on the morphisms between sheaves of `Φ`.

* `Torsor.nonempty_iso_of_map_iso`: two `G`-torsors of `Φ` are isomorphic if their images under `L` are.
* `Torsor.exists_map_iso`: a torsor under `L(G)` whose sheaf is the image of a sheaf `A` of `Φ`, with `A` locally
  nonempty, is the image of a `G`-torsor with sheaf `A`.
-/

universe w v' u' v u

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (L : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteLimits L]
  {G : Cᵒᵖ ⥤ GrpCat.{w}} (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))

/-- The torsor under `G` given by an action of `G` on `X` such that `(g, x) ↦ (g • x, x)` is an isomorphism and
`X` is locally nonempty. -/
noncomputable def ofGroupAction [HasSheafify J (Type w)] {X : Sheaf J (Type w)}
    (a : MonObjAction (PresheafOfGroups.toSheaf G hG) X)
    (ha : IsIso (lift a.smul (snd (PresheafOfGroups.toSheaf G hG) X))) (hX : Epi (toUnit X)) :
    Torsor J G where
  obj := X.obj
  isSheaf := (isSheaf_iff_isSheaf_of_type _ _).1 X.property
  smul U g x := a.smul.hom.app U (show (PresheafOfGroups.toSheaf G hG ⊗ X).obj.obj U from (g, x))
  one_smul U x :=
    Sheaf.hom_app_congr _ a.one_smul U (show (𝟙_ _ ⊗ X).obj.obj U from (PUnit.unit, x))
  mul_smul U g h x := (Sheaf.hom_app_congr _ a.mul_smul U
    (show ((PresheafOfGroups.toSheaf G hG ⊗ PresheafOfGroups.toSheaf G hG) ⊗ X).obj.obj U from
      ((g, h), x)))
  map_smul f g x :=
    (NatTrans.naturality_apply a.smul.hom f
      (show (PresheafOfGroups.toSheaf G hG ⊗ X).obj.obj _ from (g, x))).symm
  existsUnique_smul U x y := by
    obtain ⟨⟨g, x'⟩, hgx⟩ := (bijective_hom_app_of_isIso
      (lift a.smul (snd (PresheafOfGroups.toSheaf G hG) X)) U).2 (show (X ⊗ X).obj.obj U from (y, x))
    have hx' : x' = x := congr_arg _root_.Prod.snd hgx
    subst hx'
    refine ⟨g, congr_arg _root_.Prod.fst hgx, fun g' hg' ↦ ?_⟩
    have := (bijective_hom_app_of_isIso (lift a.smul (snd (PresheafOfGroups.toSheaf G hG) X)) U).1
      (a₁ := show (PresheafOfGroups.toSheaf G hG ⊗ X).obj.obj U from (g', x')) (a₂ := (g, x'))
      (_root_.Prod.ext (hg'.trans (congr_arg _root_.Prod.fst hgx).symm) rfl)
    exact congr_arg _root_.Prod.fst this
  locallyNonempty U := by
    have := (Sheaf.isLocallySurjective_iff_epi (toUnit X)).2 hX
    refine ⟨_, Presheaf.imageSieve_mem J (toUnit X).hom
      (show (𝟙_ (Sheaf J (Type w))).obj.obj (op U) from PUnit.unit), fun V f hf ↦ ?_⟩
    obtain ⟨t, -⟩ := hf
    exact ⟨t⟩

variable [L.PreservesEpimorphisms] [HasSheafify J (Type w)] [HasSheafify K (Type w)]
  (Φ : Sheaf J (Type w) → Prop)
  (hbij : ∀ A B, Φ A → Φ B → Function.Bijective (L.map : (A ⟶ B) → (L.obj A ⟶ L.obj B)))
  (hprod : ∀ A B, Φ A → Φ B → Φ (A ⊗ B)) (hunit : Φ (𝟙_ _)) (hGP : Φ (PresheafOfGroups.toSheaf G hG))

include hbij hprod hGP in
/-- Two torsors are isomorphic if their images under a functor, bijective on the morphisms concerned, are. -/
theorem nonempty_iso_of_map_iso (P Q : Torsor J G) (hP : Φ P.toSheaf) (hQ : Φ Q.toSheaf)
    (e : Torsor.map L hG P ≅ Torsor.map L hG Q) : Nonempty (P ≅ Q) := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let := PresheafOfGroups.mapGrpObj L G hG
  let e₁ : L.obj P.toSheaf ⟶ L.obj Q.toSheaf := ObjectProperty.homMk e.hom.hom
  obtain ⟨φ, hφ⟩ := (hbij _ _ hP hQ).2 e₁
  have key : (P.action hG).smul ≫ φ = (PresheafOfGroups.toSheaf G hG) ◁ φ ≫ (Q.action hG).smul := by
    apply (hbij _ _ (hprod _ _ hGP hP) hQ).1
    rw [← cancel_epi (Functor.LaxMonoidal.μ L _ _), L.map_comp, L.map_comp, hφ,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, hφ]
    ext U ⟨g, x⟩
    exact e.hom.map_smul U g x
  let ψ : P ⟶ Q :=
    { hom := φ.hom
      map_smul := fun U g x ↦ Sheaf.hom_app_congr _ key U (show _ ⊗ _ from (g, x)) }
  exact ⟨asIso ψ⟩

include hbij hprod hunit hGP in
/-- A torsor under `L(G)` whose sheaf is `L(A)`, with `A` locally nonempty, is the image of a `G`-torsor with sheaf
`A`. -/
theorem exists_map_iso (P' : Torsor K (PresheafOfGroups.map L G hG)) (A : Sheaf J (Type w)) (hA : Φ A)
    (i : L.obj A ≅ P'.toSheaf) (hepi : Epi (toUnit A)) :
    ∃ P : Torsor J G, P.obj = A.obj ∧ Nonempty (Torsor.map L hG P ≅ P') := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let := PresheafOfGroups.mapGrpObj L G hG
  let Γ := PresheafOfGroups.toSheaf G hG
  -- the action of `L(G)` on `P'`
  let s : L.obj Γ ⊗ P'.toSheaf ⟶ P'.toSheaf := ObjectProperty.homMk
    { app U := ↾fun (x : (PresheafOfGroups.map L G hG).obj U × P'.obj.obj U) ↦ (x.1 • x.2 : P'.obj.obj U)
      naturality U V f := by
        ext ⟨g, x⟩
        exact (P'.map_smul' f g x).symm }
  have hs₁ : η[L.obj Γ] ▷ P'.toSheaf ≫ s = (λ_ P'.toSheaf).hom := by
    ext U ⟨⟨⟩, x⟩
    exact _root_.one_smul ((PresheafOfGroups.map L G hG).obj U) (show P'.obj.obj U from x)
  have hs₂ : μ[L.obj Γ] ▷ P'.toSheaf ≫ s = (α_ _ _ _).hom ≫ L.obj Γ ◁ s ≫ s := by
    ext U ⟨⟨g, h⟩, x⟩
    exact SemigroupAction.mul_smul (α := (PresheafOfGroups.map L G hG).obj U) g h
      (show P'.obj.obj U from x)
  -- transported to `L(A)`
  let α : L.obj Γ ⊗ L.obj A ⟶ L.obj A := L.obj Γ ◁ i.hom ≫ s ≫ i.inv
  have hα₁ : η[L.obj Γ] ▷ L.obj A ≫ α = (λ_ (L.obj A)).hom := by
    simp only [α]
    rw [← whisker_exchange_assoc, reassoc_of% hs₁, leftUnitor_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hα₂ : μ[L.obj Γ] ▷ L.obj A ≫ α = (α_ _ _ _).hom ≫ L.obj Γ ◁ α ≫ α := by
    simp only [α]
    rw [← whisker_exchange_assoc, reassoc_of% hs₂]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc (L.obj Γ) i.inv i.hom, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, associator_naturality_right_assoc]
  -- lifted to an action of `G` on `A`
  have hΓA := hprod _ _ hGP hA
  obtain ⟨a, ha⟩ := (hbij _ _ hΓA hA).2 (inv (Functor.LaxMonoidal.μ L Γ A) ≫ α)
  have haμ : Functor.LaxMonoidal.μ L Γ A ≫ L.map a = α := by rw [ha, IsIso.hom_inv_id_assoc]
  have ha₁ : η[Γ] ▷ A ≫ a = (λ_ A).hom := by
    apply (hbij _ _ (hprod _ _ hunit hA) hA).1
    rw [← cancel_epi (Functor.LaxMonoidal.ε L ▷ L.obj A ≫ Functor.LaxMonoidal.μ L (𝟙_ _) A),
      Category.assoc, Category.assoc, L.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, haμ,
      ← Functor.LaxMonoidal.left_unitality, ← hα₁, Functor.obj.η_def, comp_whiskerRight, Category.assoc]
  have ha₂ : μ[Γ] ▷ A ≫ a = (α_ Γ Γ A).hom ≫ Γ ◁ a ≫ a := by
    apply (hbij _ _ (hprod _ _ (hprod _ _ hGP hGP) hA) hA).1
    rw [← cancel_epi (Functor.LaxMonoidal.μ L Γ Γ ▷ L.obj A ≫ Functor.LaxMonoidal.μ L (Γ ⊗ Γ) A),
      Category.assoc, Category.assoc, L.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, haμ,
      L.map_comp, L.map_comp, Functor.LaxMonoidal.associativity_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, haμ, ← MonoidalCategory.whiskerLeft_comp_assoc, haμ,
      ← hα₂, Functor.obj.μ_def, comp_whiskerRight, Category.assoc]
  let act : MonObjAction Γ A := { smul := a, one_smul := ha₁, mul_smul := ha₂ }
  -- `(g, x) ↦ (g x, x)` is an isomorphism, as its image is one
  have hsiso : IsIso (lift s (snd (L.obj Γ) P'.toSheaf)) :=
    P'.isIso_lift_action_smul_snd (PresheafOfGroups.isSheaf_map L G hG)
  have hαiso : IsIso (lift α (snd (L.obj Γ) (L.obj A))) := by
    have h₁ : lift α (snd (L.obj Γ) (L.obj A)) =
        L.obj Γ ◁ i.hom ≫ lift s (snd (L.obj Γ) P'.toSheaf) ≫ (i.inv ⊗ₘ i.inv) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, Category.assoc, tensorHom_fst, lift_fst_assoc]
      · rw [lift_snd, Category.assoc, Category.assoc, tensorHom_snd, lift_snd_assoc,
          whiskerLeft_snd_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h₁]
    infer_instance
  have hLiso : IsIso (L.map (lift a (snd Γ A))) := by
    have h₁ : lift α (snd (L.obj Γ) (L.obj A)) = Functor.LaxMonoidal.μ L Γ A ≫ L.map (lift a (snd Γ A)) ≫
        inv (Functor.LaxMonoidal.μ L A A) := by
      rw [← Functor.Monoidal.lift_μ, Category.assoc, IsIso.hom_inv_id, Category.comp_id, comp_lift,
        Functor.Monoidal.μ_snd, haμ]
    have h₂ : L.map (lift a (snd Γ A)) = inv (Functor.LaxMonoidal.μ L Γ A) ≫
        lift α (snd (L.obj Γ) (L.obj A)) ≫ Functor.LaxMonoidal.μ L A A := by
      rw [h₁, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.inv_hom_id_assoc]
    rw [h₂]
    infer_instance
  have hAA := hprod _ _ hA hA
  have hiso : IsIso (lift a (snd Γ A)) := by
    obtain ⟨b, hb⟩ := (hbij _ _ hAA hΓA).2 (inv (L.map (lift a (snd Γ A))))
    refine ⟨b, (hbij _ _ hΓA hΓA).1 ?_, (hbij _ _ hAA hAA).1 ?_⟩
    · rw [L.map_comp, hb, IsIso.hom_inv_id, L.map_id]
    · rw [L.map_comp, hb, IsIso.inv_hom_id, L.map_id]
  let P : Torsor J G := ofGroupAction hG act hiso hepi
  have hPact : (P.action hG).smul = a := by
    ext U ⟨g, x⟩
    rfl
  let ψ : Torsor.map L hG P ⟶ P' :=
    { hom := i.hom.hom
      map_smul := fun U g x ↦ by
        have h₁ : ((P.action hG).map L).smul ≫ i.hom = L.obj Γ ◁ i.hom ≫ s := by
          change (Functor.LaxMonoidal.μ L Γ A ≫ L.map (P.action hG).smul) ≫ i.hom = _
          rw [hPact, haμ]
          simp [α]
        exact Sheaf.hom_app_congr _ h₁ U (show _ ⊗ _ from (g, x)) }
  exact ⟨P, rfl, ⟨asIso ψ⟩⟩

end CategoryTheory.Torsor
