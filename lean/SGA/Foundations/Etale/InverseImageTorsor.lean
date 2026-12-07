/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageMap
import SGA.Foundations.Etale.TorsorQuotient

/-!
# Inverse images of torsors, in terms of sections

Let `m : T' ⟶ T` be a morphism of schemes, `G` a sheaf of groups on `T`, and `G'` a sheaf of groups on `T'` which is
the inverse image of `G` by maps `α : G(W) → G'(W ×_T T')` (`Scheme.IsInverseImageMap`).

* `IsInverseImageMap.torsor`: if `P` is a `G`-torsor and `P'` a `G'`-torsor, maps `P(W) → P'(W ×_T T')` compatible with
  the actions make `P'` the inverse image of `P`.
* `Torsor.IsQuotient.inverseImage`: the inverse image of the quotient `Q/F` is the quotient of the inverse images.
* `Torsor.ofGroupHom`: a torsor seen as a torsor under an isomorphic group.
-/

universe w v' u' v u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Torsor

/-- A `G`-torsor as a torsor under `G₁`, for an isomorphism `ι : G₁ ⟶ G`. -/
def ofGroupHom {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G₁ G : Cᵒᵖ ⥤ GrpCat.{w}} (ι : G₁ ⟶ G)
    [IsIso ι] (P : Torsor J G) : Torsor J G₁ where
  obj := P.obj
  isSheaf := P.isSheaf
  smul U g x := ι.app U g • x
  one_smul U x := by rw [map_one, _root_.one_smul]
  mul_smul U g h x := by rw [map_mul, SemigroupAction.mul_smul]
  map_smul f g x := by rw [map_smul', NatTrans.naturality_apply]
  existsUnique_smul U x y := by
    have hb : Function.Bijective (ι.app U) := ConcreteCategory.bijective_of_isIso (ι.app U)
    obtain ⟨g, hg, hu⟩ := P.existsUnique_smul' x y
    obtain ⟨g₁, rfl⟩ := hb.2 g
    exact ⟨g₁, hg, fun g' hg' ↦ hb.1 (hu _ hg')⟩
  locallyNonempty := P.locallyNonempty

lemma ofGroupHom_smul {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G₁ G : Cᵒᵖ ⥤ GrpCat.{w}}
    (ι : G₁ ⟶ G) [IsIso ι] (P : Torsor J G) {U : Cᵒᵖ} (g : G₁.obj U) (x : P.obj.obj U) :
    (g • (show (ofGroupHom ι P).obj.obj U from x)) = (show (ofGroupHom ι P).obj.obj U from ι.app U g • x) :=
  rfl

end CategoryTheory.Torsor

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {α : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}

namespace IsInverseImageMap

variable (H : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)
    fun W g ↦ α W g)
  {P : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'}
  {θ : ∀ W : T.Etale, P.obj.obj (op W) → P'.obj.obj (op ((Etale.pullback m).obj W))}
  (hnat : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : P.obj.obj (op W)),
    P'.obj.map ((Etale.pullback m).map φ).op (θ W x) = θ W' (P.obj.map φ.op x))
  (hsmul : ∀ (W : T.Etale) (g : G.obj (op W)) (x : P.obj.obj (op W)), θ W (g • x) = α W g • θ W x)

include H hnat hsmul

/-- Maps from a torsor to a torsor, compatible with the actions, make the second one the inverse image of the
first one. -/
theorem torsor : IsInverseImageMap m P.obj P'.obj θ where
  naturality := hnat
  exists_local W' x' w := by
    -- a section of `P` near the image of `w`
    have hW' : Etale W'.hom := W'.prop
    obtain ⟨V, c, v, ⟨p⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Etale.top T))
      (m (W'.hom w))
    have hc : c.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    have hv' : V.hom v = (W'.hom ≫ m) w := (congr($hc.symm v).trans hv).trans (Scheme.Hom.comp_apply _ _ _).symm
    obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := W'.hom ≫ m) (g := V.hom) w v hv'.symm
    have hVe : Etale V.hom := V.prop
    let V' : T'.Etale := Etale.mk (pullback.fst (W'.hom ≫ m) V.hom ≫ W'.hom)
    let b : V' ⟶ W' := MorphismProperty.Over.homMk (pullback.fst (W'.hom ≫ m) V.hom) rfl
    let k : V' ⟶ (Etale.pullback m).obj V := MorphismProperty.Over.homMk
      (pullback.lift (pullback.snd (W'.hom ≫ m) V.hom) (pullback.fst (W'.hom ≫ m) V.hom ≫ W'.hom)
        (pullback.condition.symm.trans (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
    -- the given section differs from its image by a section of `G'`, which comes locally from `G`
    obtain ⟨g', hg'⟩ := (P'.existsUnique_smul' (P'.obj.map k.op (θ V p)) (P'.obj.map b.op x')).exists
    obtain ⟨N, a, W, l, g, ⟨n, hn⟩, hg⟩ := H.exists_local V' g' z
    have hg₁ : G'.map a.op g' = G'.map l.op (α W g) := hg
    let k' := Etale.liftFibreProd l (a ≫ k)
    refine ⟨N, a ≫ b, _, k', G.map (Etale.fibreFst W V).op g • P.obj.map (Etale.fibreSnd W V).op p,
      ⟨n, (Scheme.Hom.comp_apply a.left b.left n).trans ((congrArg _ hn).trans hz)⟩, ?_⟩
    have e₁ : G'.map k'.op (α _ (G.map (Etale.fibreFst W V).op g)) = G'.map a.op g' := by
      have : α _ (G.map (Etale.fibreFst W V).op g) =
        G'.map ((Etale.pullback m).map (Etale.fibreFst W V)).op (α W g) := (H.naturality _ g).symm
      rw [this, hg₁, ← Functor.map_comp_apply, ← op_comp, Etale.liftFibreProd_fst]
    have e₂ : P'.obj.map k'.op (θ _ (P.obj.map (Etale.fibreSnd W V).op p)) =
        P'.obj.map a.op (P'.obj.map k.op (θ V p)) := by
      rw [← hnat, ← Functor.map_comp_apply, ← op_comp, Etale.liftFibreProd_snd, op_comp, Functor.map_comp_apply]
    rw [hsmul, Torsor.map_smul', e₁, e₂, ← Torsor.map_smul', hg', op_comp, Functor.map_comp_apply]
  eq_local W x y W' k h w := by
    obtain ⟨g, rfl⟩ := (P.existsUnique_smul' x y).exists
    rw [hsmul, Torsor.map_smul'] at h
    have h₁ : G'.map k.op (α W g) = 1 := P'.eq_one_of_smul_eq h.symm
    have h₂ : (G' ⋙ CategoryTheory.forget GrpCat).map k.op (α W 1) =
        (G' ⋙ CategoryTheory.forget GrpCat).map k.op (α W g) := by
      change G'.map k.op (α W 1) = G'.map k.op (α W g)
      rw [h₁, map_one, map_one]
    obtain ⟨V, a, v, hv, hg⟩ := H.eq_local W 1 g W' k h₂ w
    have hg' : G.map a.op 1 = G.map a.op g := hg
    refine ⟨V, a, v, hv, ?_⟩
    rw [Torsor.map_smul', ← hg', map_one, _root_.one_smul]

end IsInverseImageMap

section Quotient

variable {F : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {φ' : F' ⟶ G'}
  {β : ∀ W : T.Etale, F.obj (op W) →* F'.obj (op ((Etale.pullback m).obj W))}
  (HG : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)
    fun W g ↦ α W g)
  (HF : IsInverseImageMap m (F ⋙ CategoryTheory.forget GrpCat) (F' ⋙ CategoryTheory.forget GrpCat)
    fun W g ↦ β W g)
  (hφ : ∀ U, Function.Injective (φ.app U)) (hφ' : ∀ U, Function.Injective (φ'.app U))
  (hF' : Presieve.IsSheaf T'.smallEtaleTopology (F' ⋙ CategoryTheory.forget GrpCat))
  (hc : ∀ (W : T.Etale) (f : F.obj (op W)), φ'.app _ (β W f) = α W (φ.app _ f))
  {Q : Torsor T.smallEtaleTopology G} {Q' : Torsor T'.smallEtaleTopology G'}
  {θ : ∀ W : T.Etale, Q.obj.obj (op W) → Q'.obj.obj (op ((Etale.pullback m).obj W))}
  (Hθ : IsInverseImageMap m Q.toSheaf.obj Q'.toSheaf.obj θ)
  (hsmul : ∀ (W : T.Etale) (g : G.obj (op W)) (x : Q.obj.obj (op W)), θ W (g • x) = α W g • θ W x)
  {A : Sheaf T.smallEtaleTopology (Type u)} {π : Q.toSheaf ⟶ A}

include HF hφ' hF' hc hsmul in
/-- The inverse image of the quotient `Q/F` is the quotient of the inverse images of `Q` and `F`. -/
theorem _root_.CategoryTheory.Torsor.IsQuotient.inverseImage (HQ : Torsor.IsQuotient φ Q A π.hom) :
    Torsor.IsQuotient φ' Q' ((etalePullback m).obj A) (Hθ.lift π).hom where
  app_eq_iff {U} x y := by
    let π' := Hθ.lift π
    have Hu := isInverseImageMap_unit m A
    constructor
    · intro h
      -- it suffices to find a section of `F'` locally
      have hloc (u : U.unop.left) : ∃ (V : T'.Etale) (a : V ⟶ U.unop), u ∈ Set.range a.left ∧
          ∃ f : F'.obj (op V), φ'.app _ f • Q'.obj.map a.op x = Q'.obj.map a.op y := by
        obtain ⟨V, a, W, k, x₁, y₁, ⟨v, rfl⟩, hx, hy⟩ := Hθ.exists_common Hθ x y u
        have h₁ : ((etalePullback m).obj A).obj.map k.op (etaleUnitApp m A W (π.hom.app _ x₁)) =
            ((etalePullback m).obj A).obj.map k.op (etaleUnitApp m A W (π.hom.app _ y₁)) := by
          rw [← Hθ.lift_app, ← Hθ.lift_app, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
          have hx' : Q'.toSheaf.obj.map k.op (θ W x₁) = Q'.toSheaf.obj.map a.op x := hx.symm
          have hy' : Q'.toSheaf.obj.map k.op (θ W y₁) = Q'.toSheaf.obj.map a.op y := hy.symm
          rw [hx', hy', NatTrans.naturality_apply, NatTrans.naturality_apply]
          exact congrArg _ h
        obtain ⟨V', b, V₁, a₁, l, ⟨v', rfl⟩, hl, h₂⟩ := Hu.exists_map_eq k h₁ v
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h₂
        obtain ⟨f, hf⟩ := (HQ.app_eq_iff _ _).1 h₂
        refine ⟨V', b ≫ a, ⟨v', Scheme.Hom.comp_apply b.left a.left v'⟩, F'.map l.op (β V₁ f), ?_⟩
        have e (z : Q'.obj.obj (op U.unop)) (z₁ : Q.obj.obj (op W))
            (hz : Q'.obj.map a.op z = Q'.obj.map k.op (θ W z₁)) :
            Q'.obj.map (b ≫ a).op z = Q'.obj.map l.op (θ V₁ (Q.obj.map a₁.op z₁)) := by
          rw [op_comp, Functor.map_comp_apply, hz, ← map_map_eq_of_comp_eq hl]
          exact congrArg _ (Hθ.naturality a₁ z₁)
        rw [e x x₁ hx, e y y₁ hy, NatTrans.naturality_apply, hc, ← Torsor.map_smul', ← hsmul]
        exact congrArg (fun z ↦ Q'.obj.map l.op (θ V₁ z)) hf
      let R : Sieve U.unop :=
        { arrows V a := ∃ f : F'.obj (op V), φ'.app _ f • Q'.obj.map a.op x = Q'.obj.map a.op y
          downward_closed := by
            rintro V V' a ⟨f, hf⟩ b
            refine ⟨F'.map b.op f, ?_⟩
            rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hf, Torsor.map_smul',
              NatTrans.naturality_apply] }
      have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
        obtain ⟨V, a, ⟨v, hv⟩, hf⟩ := hloc u
        exact ⟨V, a, v, hf, hv⟩
      choose f hf using fun (V : T'.Etale) (a : V ⟶ U.unop) (ha : R a) ↦
        (show ∃ f : F'.obj (op V), φ'.app _ f • Q'.obj.map a.op x = Q'.obj.map a.op y from ha)
      let fam : Presieve.FamilyOfElements (F' ⋙ CategoryTheory.forget GrpCat) R.arrows := fun V a ha ↦ f V a ha
      have hfam : fam.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
        have key {Y : T'.Etale} (b : Z ⟶ Y) (a : Y ⟶ U.unop) (ha) : φ'.app _ (F'.map b.op (f Y a ha)) •
            Q'.obj.map (b ≫ a).op x = Q'.obj.map (b ≫ a).op y := by
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hf Y a ha, Torsor.map_smul',
            NatTrans.naturality_apply]
        refine hφ' _ (Q'.smul_left_injective (Q'.obj.map (g₁ ≫ f₁).op x) ?_)
        refine (key g₁ f₁ h₁).trans ?_
        have := key g₂ f₂ h₂
        rw [← w] at this
        exact this.symm
      obtain ⟨t, ht, -⟩ := hF' _ hR fam hfam
      refine ⟨t, (Q'.isSheaf _ hR).isSeparatedFor.ext fun V a ha ↦ ?_⟩
      rw [Torsor.map_smul', ← NatTrans.naturality_apply, ← hf V a ha]
      exact congrArg (φ'.app (op V) · • Q'.obj.map a.op x) (ht a ha)
    · rintro ⟨f, rfl⟩
      let B := (etalePullback m).obj A
      let R : Sieve U.unop := Presheaf.equalizerSieve (F := B.obj) (X := U) (π'.hom.app U x)
        (π'.hom.app U (φ'.app U f • x))
      have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
        obtain ⟨V, a, W, k, f₁, x₁, ⟨v, hv⟩, hf, hx⟩ := HF.exists_common Hθ (show _ from f) x u
        have hf' : F'.map a.op f = F'.map k.op (β W f₁) := hf
        have hx' : Q'.obj.map a.op x = Q'.obj.map k.op (θ W x₁) := hx
        refine ⟨V, a, v, ?_, hv⟩
        change B.obj.map a.op (π'.hom.app U x) = B.obj.map a.op (π'.hom.app U (φ'.app U f • x))
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
        change π'.hom.app _ (Q'.obj.map a.op x) = π'.hom.app _ (Q'.obj.map a.op (φ'.app U f • x))
        have h₁ : φ'.app _ (F'.map a.op f) = G'.map k.op (α W (φ.app _ f₁)) := by
          rw [hf', NatTrans.naturality_apply, hc]
        rw [Torsor.map_smul', ← NatTrans.naturality_apply, h₁, hx', ← Torsor.map_smul', ← hsmul]
        change π'.hom.app _ (Q'.toSheaf.obj.map k.op _) = π'.hom.app _ (Q'.toSheaf.obj.map k.op _)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, Hθ.lift_app, Hθ.lift_app]
        have h₂ : π.hom.app (op W) x₁ =
            π.hom.app (op W) (φ.app _ f₁ • (show Q.obj.obj (op W) from x₁) : Q.obj.obj (op W)) :=
          (HQ.app_eq_iff _ _).2 ⟨f₁, rfl⟩
        rw [h₂]
      exact (((isSheaf_iff_isSheaf_of_type _ _).1 B.property) R hR).isSeparatedFor.ext fun V a ha ↦ ha
  exists_local {U} s := by
    have Hu := isInverseImageMap_unit m A
    let R : Sieve U :=
      { arrows V a := ∃ x : Q'.obj.obj (op V), (Hθ.lift π).hom.app _ x = ((etalePullback m).obj A).obj.map a.op s
        downward_closed := by
          rintro V V' a ⟨x, hx⟩ b
          refine ⟨Q'.obj.map b.op x, ?_⟩
          rw [op_comp, Functor.map_comp_apply, ← hx]
          exact NatTrans.naturality_apply (Hθ.lift π).hom b.op x }
    refine ⟨R, (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_, fun _ _ h ↦ h⟩
    obtain ⟨V, a, W, k, x, ⟨v, rfl⟩, hx⟩ := Hu.exists_local U s u
    -- `x` comes locally from `Q`
    obtain ⟨S, hS, h⟩ := HQ.exists_local x
    obtain ⟨W₁, c, w, hcS, hw⟩ := (mem_smallEtaleTopology_iff _ _).1 hS (pullback.fst W.hom m (k.left v))
    obtain ⟨q, hq⟩ := h c hcS
    obtain ⟨V', b, l, ⟨v', rfl⟩, hl⟩ : ∃ (V' : T'.Etale) (b : V' ⟶ V) (l : V' ⟶ (Etale.pullback m).obj W₁),
        v ∈ Set.range b.left ∧ l ≫ (Etale.pullback m).map c = b ≫ k := by
      exact exists_etale_lift_of_left_eq k c v w hw
    refine ⟨V', b ≫ a, v', ⟨Q'.obj.map l.op (θ W₁ q), ?_⟩, Scheme.Hom.comp_apply b.left a.left v'⟩
    refine (NatTrans.naturality_apply (Hθ.lift π).hom l.op (θ W₁ q)).trans ?_
    rw [Hθ.lift_app, op_comp, Functor.map_comp_apply, hx, ← map_map_eq_of_comp_eq hl, Hu.naturality]
    exact congrArg (fun z ↦ ((etalePullback m).obj A).obj.map l.op (etaleUnitApp m A W₁ z)) hq

end Quotient

end AlgebraicGeometry.Scheme
