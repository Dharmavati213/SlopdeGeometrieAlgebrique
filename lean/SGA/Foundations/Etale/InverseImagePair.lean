/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageGroup
import SGA.Foundations.Etale.TorsorAgreement

/-!
# Inverse images in terms of sections: pairs, torsors, graphs

* `pairSheaf`: the sheaf of pairs of sections of two sheaves. `IsInverseImageMap.pair`: its inverse image.
* `etaleUnitApp_smul`, `isInverseImageMap_torsorUnit`: the maps from a torsor to its inverse image are compatible with the actions.
* `isIso_baseChangeMap_of_isInverseImageMap`: the base change map of `A` is an isomorphism if the sections of the inverse image of
  `A` come locally from sections of `A`, in the sense of `IsInverseImageMap`.
* `IsInverseImageMap.exists_graphSection`: let `P` be a torsor under `F`, `Q` a torsor under `G`, `E` a sheaf with a map
  `κ : P × Q ⟶ E` constant on the orbits of `F`. An equivariant map `P' ⟶ Q'` of the inverse images defines a section of the
  inverse image of `E`. Take `E = Hom(P, Q)`: this is how a map of the inverse images is a section of the inverse image of
  `Hom(P, Q)`.
* `exists_nonempty_etalePullback`: a sheaf with at most one section, with sections near the points of the image of `T'`, has a
  section on `T'`.
-/

universe w v' u' v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

-- See the comment in `SGA.Foundations.Etale.TorsorPullback`.
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace CategoryTheory

section PairSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

lemma isSheaf_pairPresheaf {A B : Cᵒᵖ ⥤ Type w} (hA : Presieve.IsSheaf J A) (hB : Presieve.IsSheaf J B) :
    Presieve.IsSheaf J (pairPresheaf A B) := by
  intro U R hR a ha
  obtain ⟨s, hs, hsu⟩ := hA R hR (fun V f hf ↦ (a f hf).1) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congrArg _root_.Prod.fst (ha g₁ g₂ h₁ h₂ w)
  obtain ⟨t, ht, htu⟩ := hB R hR (fun V f hf ↦ (a f hf).2) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congrArg _root_.Prod.snd (ha g₁ g₂ h₁ h₂ w)
  refine ⟨(s, t), fun V f hf ↦ _root_.Prod.ext (hs f hf) (ht f hf), fun r hr ↦ ?_⟩
  exact _root_.Prod.ext (hsu r.1 fun V f hf ↦ congrArg _root_.Prod.fst (hr f hf))
    (htu r.2 fun V f hf ↦ congrArg _root_.Prod.snd (hr f hf))

/-- The sheaf of pairs of sections. -/
def pairSheaf (A B : Sheaf J (Type w)) : Sheaf J (Type w) :=
  ⟨pairPresheaf A.obj B.obj, (isSheaf_iff_isSheaf_of_type _ _).2
    (isSheaf_pairPresheaf ((isSheaf_iff_isSheaf_of_type _ _).1 A.property) ((isSheaf_iff_isSheaf_of_type _ _).1 B.property))⟩

lemma pairSheaf_map {A B : Sheaf J (Type w)} {U V : Cᵒᵖ} (f : U ⟶ V) (a : A.obj.obj U) (b : B.obj.obj U) :
    (pairSheaf A B).obj.map f (show (pairSheaf A B).obj.obj U from (a, b)) =
      (show (pairSheaf A B).obj.obj V from (A.obj.map f a, B.obj.map f b)) :=
  rfl

end PairSheaf

namespace Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {u : C ⥤ D} [u.IsContinuous J K]
  {L : Sheaf J (Type w) ⥤ Sheaf K (Type w)} [PreservesFiniteLimits L] [L.PreservesEpimorphisms] [HasSheafify J (Type w)]
  [HasSheafify K (Type w)] (adj : L ⊣ u.sheafPushforwardContinuous (Type w) J K)
  {G : Cᵒᵖ ⥤ GrpCat.{w}} (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) (P : Torsor J G)

open PresheafOfGroups in
/-- The map `P(U) → L(P)(u U)` is compatible with the actions. -/
lemma unitApp_smul (U : C) (g : G.obj (op U)) (x : P.obj.obj (op U)) :
    (show (P.map L hG).obj.obj (op (u.obj U)) from unitApp adj P.toSheaf U (g • x : P.obj.obj (op U))) =
      (show (PresheafOfGroups.map L G hG).obj (op (u.obj U)) from (unit (L := L) adj hG).app (op U) g) •
        (show (P.map L hG).obj.obj (op (u.obj U)) from unitApp adj P.toSheaf U x) := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let := mapGrpObj L G hG
  let Γ := PresheafOfGroups.toSheaf G hG
  let gx : (Γ ⊗ P.toSheaf).obj.obj (op U) := (show G.obj (op U) × P.obj.obj (op U) from (g, x))
  have h₁ : (CategoryTheory.inv (Functor.LaxMonoidal.μ L Γ P.toSheaf)).hom.app (op (u.obj U)) (unitApp adj (Γ ⊗ P.toSheaf) U gx) =
      (show (L.obj Γ ⊗ L.obj P.toSheaf).obj.obj (op (u.obj U)) from
        (unitApp adj Γ U g, unitApp adj P.toSheaf U x)) := by
    have hfst : CategoryTheory.inv (Functor.LaxMonoidal.μ L Γ P.toSheaf) ≫ fst (L.obj Γ) (L.obj P.toSheaf) = L.map (fst Γ P.toSheaf) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    have hsnd : CategoryTheory.inv (Functor.LaxMonoidal.μ L Γ P.toSheaf) ≫ snd (L.obj Γ) (L.obj P.toSheaf) = L.map (snd Γ P.toSheaf) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    refine _root_.Prod.ext ?_ ?_
    · exact (Sheaf.hom_app_congr _ hfst (op (u.obj U)) _).trans (unitApp_map adj (fst Γ P.toSheaf) U gx)
    · exact (Sheaf.hom_app_congr _ hsnd (op (u.obj U)) _).trans (unitApp_map adj (snd Γ P.toSheaf) U gx)
  have h₂ : CategoryTheory.inv (Functor.LaxMonoidal.μ L Γ P.toSheaf) ≫ ((P.action hG).map L).smul = L.map (P.action hG).smul :=
    IsIso.inv_hom_id_assoc _ _
  have h₃ := (Sheaf.hom_app_congr _ h₂ (op (u.obj U)) (unitApp adj (Γ ⊗ P.toSheaf) U gx)).trans
    (unitApp_map adj (P.action hG).smul U gx)
  refine Eq.trans h₃.symm ?_
  change ((P.action hG).map L).smul.hom.app (op (u.obj U))
    ((CategoryTheory.inv (Functor.LaxMonoidal.μ L Γ P.toSheaf)).hom.app (op (u.obj U)) (unitApp adj (Γ ⊗ P.toSheaf) U gx)) = _
  rw [h₁]
  rfl

end Torsor

end CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

section Torsor

variable {T T' : Scheme.{u}} (m : T' ⟶ T) {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) (P : Torsor T.smallEtaleTopology G)

/-- The map `P(W) → (m^* P)(W ×_T T')` is compatible with the actions. -/
lemma etaleUnitApp_smul (W : T.Etale) (g : G.obj (op W)) (x : P.obj.obj (op W)) :
    (show (etalePullbackTorsor m hG P).obj.obj (op ((Etale.pullback m).obj W)) from
      etaleUnitApp m P.toSheaf W (g • x : P.obj.obj (op W))) =
      (show (etalePullbackGroup m hG).obj (op ((Etale.pullback m).obj W)) from (etaleUnitGroup m hG).app (op W) g) •
        (show (etalePullbackTorsor m hG P).obj.obj (op ((Etale.pullback m).obj W)) from etaleUnitApp m P.toSheaf W x) :=
  Torsor.unitApp_smul (L := etalePullback m) (etaleAdjunction m) hG P W g x

end Torsor

namespace IsInverseImageMap

variable {T T' : Scheme.{u}} {m : T' ⟶ T}

/-- The inverse image of the sheaf of pairs. -/
theorem pair {A B : T.Etaleᵒᵖ ⥤ Type u} {A' B' : T'.Etaleᵒᵖ ⥤ Type u}
    {α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W))}
    {β : ∀ W : T.Etale, B.obj (op W) → B'.obj (op ((Etale.pullback m).obj W))}
    (H : IsInverseImageMap m A A' α) (H' : IsInverseImageMap m B B' β) :
    IsInverseImageMap m (pairPresheaf A B) (pairPresheaf A' B')
      (fun W (x : A.obj (op W) × B.obj (op W)) ↦ ((α W x.1, β W x.2) : A'.obj (op _) × B'.obj (op _))) where
  naturality W W' φ (x : A.obj (op W) × B.obj (op W)) := _root_.Prod.ext (H.naturality φ x.1) (H'.naturality φ x.2)
  exists_local W' (x' : A'.obj (op W') × B'.obj (op W')) w := by
    obtain ⟨V, a, W, k, x, y, hw, hx, hy⟩ := H.exists_common H' x'.1 x'.2 w
    exact ⟨V, a, W, k, ((x, y) : A.obj (op W) × B.obj (op W)), hw, _root_.Prod.ext hx hy⟩
  eq_local W (x : A.obj (op W) × B.obj (op W)) (y : A.obj (op W) × B.obj (op W)) W' k h w := by
    obtain ⟨V₁, a₁, v₁, hv₁, h₁⟩ := H.eq_local W x.1 y.1 W' k (congrArg _root_.Prod.fst h) w
    obtain ⟨V₂, a₂, v₂, hv₂, h₂⟩ := H'.eq_local W x.2 y.2 W' k (congrArg _root_.Prod.snd h) w
    obtain ⟨V, p, q, v, hpq, hp, -⟩ := Etale.exists_fibreProd_of_left_eq a₁ a₂ v₁ v₂ (hv₁.trans hv₂.symm)
    refine ⟨V, p ≫ a₁, v, ?_, _root_.Prod.ext ?_ ?_⟩
    · exact (Scheme.Hom.comp_apply p.left a₁.left v).trans ((congrArg _ hp).trans hv₁)
    · change A.map (p ≫ a₁).op x.1 = A.map (p ≫ a₁).op y.1
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₁]
    · change B.map (p ≫ a₁).op x.2 = B.map (p ≫ a₁).op y.2
      rw [hpq, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₂]

/-- Two maps of sheaves from `m^* A` agree if they agree on the images of the sections of `A`. -/
lemma hom_ext_unit {A : Sheaf T.smallEtaleTopology (Type u)} {A' : Sheaf T'.smallEtaleTopology (Type u)}
    {f g : (etalePullback m).obj A ⟶ A'}
    (h : ∀ (W : T.Etale) (x : A.obj.obj (op W)), f.hom.app _ (etaleUnitApp m A W x) = g.hom.app _ (etaleUnitApp m A W x)) :
    f = g := by
  refine ((etaleAdjunction m).homEquiv A A').injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W ↦ ConcreteCategory.hom_ext _ _ fun x ↦ h W.unop x))

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- The base change map of `A` is an isomorphism if it makes `f'_* h^* A` the inverse image of `f_* A`. -/
theorem isIso_baseChangeMap (w : h ≫ f = f' ≫ g) (A : Sheaf X.smallEtaleTopology (Type u))
    (H : IsInverseImageMap g ((etalePushforward f).obj A).obj ((etalePushforward f').obj ((etalePullback h).obj A)).obj
      fun V x ↦ ((etalePullback h).obj A).obj.map ((Etale.baseChangeComparison w).app V).op
        (etaleUnitApp h A ((Etale.pullback f).obj V) x)) :
    IsIso ((etaleBaseChangeMap w).app A) := by
  have e : (etaleBaseChangeMap w).app A = H.toHom := by
    refine hom_ext_unit fun V x ↦ ?_
    exact (etaleBaseChangeMap_app_unit w A V x).trans (H.toHom_unit V x).symm
  rw [e]
  infer_instance

/-- The maps in `isIso_baseChangeMap` are compatible with restriction. -/
lemma baseChange_naturality (w : h ≫ f = f' ≫ g) (A : Sheaf X.smallEtaleTopology (Type u)) ⦃V V' : Y.Etale⦄ (φ : V' ⟶ V)
    (x : ((etalePushforward f).obj A).obj.obj (op V)) :
    ((etalePushforward f').obj ((etalePullback h).obj A)).obj.map ((Etale.pullback g).map φ).op
      (((etalePullback h).obj A).obj.map ((Etale.baseChangeComparison w).app V).op
        (etaleUnitApp h A ((Etale.pullback f).obj V) x)) =
      ((etalePullback h).obj A).obj.map ((Etale.baseChangeComparison w).app V').op
        (etaleUnitApp h A ((Etale.pullback f).obj V') (((etalePushforward f).obj A).obj.map φ.op x)) := by
  refine (map_map_eq_of_comp_eq (A := ((etalePullback h).obj A).obj) ((Etale.baseChangeComparison w).naturality φ) _).trans ?_
  exact congrArg _ ((isInverseImageMap_unit h A).naturality ((Etale.pullback f).map φ) x)

end BaseChange

section Graph

variable {F G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {φ' : F' ⟶ G'}
  {β : ∀ W : T.Etale, F.obj (op W) →* F'.obj (op ((Etale.pullback m).obj W))}
  {α : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}
  (HF : IsInverseImageMap m (F ⋙ CategoryTheory.forget GrpCat) (F' ⋙ CategoryTheory.forget GrpCat) fun W g ↦ β W g)
  (hc : ∀ (W : T.Etale) (f : F.obj (op W)), φ'.app _ (β W f) = α W (φ.app _ f))
  {P : Torsor T.smallEtaleTopology F} {P' : Torsor T'.smallEtaleTopology F'}
  {Q : Torsor T.smallEtaleTopology G} {Q' : Torsor T'.smallEtaleTopology G'}
  {θ : ∀ W : T.Etale, P.obj.obj (op W) → P'.obj.obj (op ((Etale.pullback m).obj W))}
  {θ' : ∀ W : T.Etale, Q.obj.obj (op W) → Q'.obj.obj (op ((Etale.pullback m).obj W))}
  (Hθ : IsInverseImageMap m P.toSheaf.obj P'.toSheaf.obj θ) (Hθ' : IsInverseImageMap m Q.toSheaf.obj Q'.toSheaf.obj θ')
  (hs : ∀ (W : T.Etale) (g : F.obj (op W)) (x : P.obj.obj (op W)), θ W (g • x) = β W g • θ W x)
  (hs' : ∀ (W : T.Etale) (g : G.obj (op W)) (x : Q.obj.obj (op W)), θ' W (g • x) = α W g • θ' W x)
  {E : Sheaf T.smallEtaleTopology (Type u)} (κ : pairPresheaf P.obj Q.obj ⟶ E.obj)
  (hκ : ∀ (W : T.Etale) (g : F.obj (op W)) (p : P.obj.obj (op W)) (q : Q.obj.obj (op W)),
    κ.app (op W) ((g • p, φ.app _ g • q) : P.obj.obj (op W) × Q.obj.obj (op W)) =
      κ.app (op W) ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W)))
  (ι' : Torsor.HomOver φ' P' Q')

include HF hc Hθ Hθ' hs hs' hκ in
/-- An equivariant map `P' ⟶ Q'` between the inverse images of two torsors defines a section of the inverse image of `E`, if
`E` receives a map `P × Q ⟶ E` constant on the orbits of `F`. -/
theorem exists_graphSection :
    ∃ s : ∀ U, ((etalePullback m).obj E).obj.obj U,
      (∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback m).obj E).obj.map f (s U) = s V) ∧
      ∀ (V : T'.Etale) (W : T.Etale) (k : V ⟶ (Etale.pullback m).obj W) (p : P.obj.obj (op W)) (q : Q.obj.obj (op W)),
        ι'.hom.app (op V) (P'.obj.map k.op (θ W p)) = Q'.obj.map k.op (θ' W q) →
          s (op V) = ((etalePullback m).obj E).obj.map k.op
            (etaleUnitApp m E W (κ.app (op W) ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W)))) := by
  let B := (etalePullback m).obj E
  have hB := (isSheaf_iff_isSheaf_of_type _ _).1 B.property
  have Hpair : IsInverseImageMap m (pairSheaf P.toSheaf Q.toSheaf).obj (pairSheaf P'.toSheaf Q'.toSheaf).obj _ :=
    Hθ.pair Hθ'
  let κs : pairSheaf P.toSheaf Q.toSheaf ⟶ E := ObjectProperty.homMk (P := Presheaf.IsSheaf _) κ
  let κ' := Hpair.lift κs
  have hκ' {V : T'.Etale} {W : T.Etale} (k : V ⟶ (Etale.pullback m).obj W) (p : P.obj.obj (op W)) (q : Q.obj.obj (op W)) :
      κ'.hom.app (op V) ((P'.obj.map k.op (θ W p), Q'.obj.map k.op (θ' W q)) : P'.obj.obj (op V) × Q'.obj.obj (op V)) =
        B.obj.map k.op (etaleUnitApp m E W (κ.app (op W) ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W)))) := by
    refine (NatTrans.naturality_apply κ'.hom k.op
      ((θ W p, θ' W q) : P'.obj.obj (op ((Etale.pullback m).obj W)) × Q'.obj.obj (op ((Etale.pullback m).obj W)))).trans ?_
    exact congrArg (B.obj.map k.op) (Hpair.lift_app κs W ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W)))
  let τ : P'.obj ⟶ B.obj :=
    { app := fun U ↦ ↾fun p ↦ κ'.hom.app U ((p, ι'.hom.app U p) : P'.obj.obj U × Q'.obj.obj U)
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply κ'.hom f ((p, ι'.hom.app U p) : P'.obj.obj U × Q'.obj.obj U))
        exact congrArg (fun r ↦ κ'.hom.app V ((P'.obj.map f p, r) : P'.obj.obj V × Q'.obj.obj V))
          (NatTrans.naturality_apply ι'.hom f p) }
  have hindep (U : T'.Etale) (p p' : P'.obj.obj (op U)) : τ.app (op U) p = τ.app (op U) p' := by
    obtain ⟨g, rfl⟩ := (P'.existsUnique_smul' p p').exists
    let R : Sieve U := Presheaf.equalizerSieve (F := B.obj) (X := op U) (τ.app (op U) p) (τ.app (op U) (g • p))
    have hR : R ∈ T'.smallEtaleTopology U := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨V, a, W, k, (f₁ : F.obj (op W)), (x₁ : P.obj.obj (op W) × Q.obj.obj (op W)), ⟨v, hv⟩, hf, hx⟩ :=
        HF.exists_common Hpair (show _ from g)
          ((p, ι'.hom.app (op U) p) : P'.obj.obj (op U) × Q'.obj.obj (op U)) u
      obtain ⟨(p₁ : P.obj.obj (op W)), (q₁ : Q.obj.obj (op W))⟩ := x₁
      have hf' : F'.map a.op g = F'.map k.op (β W f₁) := hf
      have hp : P'.obj.map a.op p = P'.obj.map k.op (θ W p₁) := congrArg _root_.Prod.fst hx
      have hq : Q'.obj.map a.op (ι'.hom.app (op U) p) = Q'.obj.map k.op (θ' W q₁) := congrArg _root_.Prod.snd hx
      have hq' : ι'.hom.app (op V) (P'.obj.map a.op p) = Q'.obj.map k.op (θ' W q₁) :=
        (NatTrans.naturality_apply ι'.hom a.op p).trans hq
      refine ⟨V, a, v, ?_, hv⟩
      change B.obj.map a.op (τ.app (op U) p) = B.obj.map a.op (τ.app (op U) (g • p))
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      have h₁ : τ.app (op V) (P'.obj.map a.op p) = B.obj.map k.op
          (etaleUnitApp m E W (κ.app (op W) ((p₁, q₁) : P.obj.obj (op W) × Q.obj.obj (op W)))) := by
        refine Eq.trans ?_ (hκ' k p₁ q₁)
        change κ'.hom.app (op V) ((P'.obj.map a.op p, ι'.hom.app (op V) (P'.obj.map a.op p)) :
          P'.obj.obj (op V) × Q'.obj.obj (op V)) = _
        rw [hq', hp]
      have hp₂ : P'.obj.map a.op (g • p) = P'.obj.map k.op (θ W (f₁ • p₁)) := by
        rw [Torsor.map_smul', hf', hp, ← Torsor.map_smul', ← hs]
      have hq₂ : ι'.hom.app (op V) (P'.obj.map a.op (g • p)) = Q'.obj.map k.op (θ' W (φ.app _ f₁ • q₁)) := by
        rw [Torsor.map_smul', ι'.map_smul, hq', hf', NatTrans.naturality_apply, hc, ← Torsor.map_smul', ← hs']
      have h₂ : τ.app (op V) (P'.obj.map a.op (g • p)) = B.obj.map k.op
          (etaleUnitApp m E W (κ.app (op W) ((f₁ • p₁, φ.app _ f₁ • q₁) : P.obj.obj (op W) × Q.obj.obj (op W)))) := by
        refine Eq.trans ?_ (hκ' k _ _)
        change κ'.hom.app (op V) ((P'.obj.map a.op (g • p), ι'.hom.app (op V) (P'.obj.map a.op (g • p))) :
          P'.obj.obj (op V) × Q'.obj.obj (op V)) = _
        rw [hq₂, hp₂]
      rw [h₁, h₂, hκ]
    exact (hB R hR).isSeparatedFor.ext fun V a ha ↦ ha
  obtain ⟨s, hsc, hsτ⟩ := exists_globalSection hB (fun U ↦ P'.locallyNonempty U) τ hindep
  refine ⟨s, hsc, fun V W k p q h ↦ ?_⟩
  rw [← hsτ (op V) (P'.obj.map k.op (θ W p))]
  refine Eq.trans ?_ (hκ' k p q)
  change κ'.hom.app (op V) ((P'.obj.map k.op (θ W p), ι'.hom.app (op V) (P'.obj.map k.op (θ W p))) :
    P'.obj.obj (op V) × Q'.obj.obj (op V)) = _
  rw [h]

include HF hc Hθ Hθ' hs hs' hκ in
/-- With the notation of `exists_graphSection`, let `δ : E ⟶ A` be a map with `δ(κ(p, q)) = π(q)`, for a map `π : Q ⟶ A`. If the
map `P' ⟶ Q'` sends `P'` to a section `x'` of the inverse image `A'` of `A`, then the section of the inverse image of `E`
is sent to `x'`. -/
theorem exists_graphSection_map_eq {A : Sheaf T.smallEtaleTopology (Type u)} {A' : Sheaf T'.smallEtaleTopology (Type u)}
    {γ : ∀ W : T.Etale, A.obj.obj (op W) → A'.obj.obj (op ((Etale.pullback m).obj W))}
    (HA : IsInverseImageMap m A.obj A'.obj γ) (δ : E ⟶ A) {π : Q.obj ⟶ A.obj} {π' : Q'.obj ⟶ A'.obj}
    (hδ : ∀ (W : T.Etale) (p : P.obj.obj (op W)) (q : Q.obj.obj (op W)),
      δ.hom.app (op W) (κ.app (op W) ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W))) = π.app (op W) q)
    (hπ : ∀ (W : T.Etale) (q : Q.obj.obj (op W)), π'.app _ (θ' W q) = γ W (π.app (op W) q))
    {x' : ∀ U, A'.obj.obj U} (hx' : ∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), A'.obj.map f (x' U) = x' V)
    (hP : ∀ (U : T'.Etaleᵒᵖ) (p : P'.obj.obj U), π'.app U (ι'.hom.app U p) = x' U) :
    ∃ s : ∀ U, ((etalePullback m).obj E).obj.obj U,
      (∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback m).obj E).obj.map f (s U) = s V) ∧
      ∀ U, ((etalePullback m).map δ ≫ HA.toHom).hom.app U (s U) = x' U := by
  obtain ⟨s, hsc, hsp⟩ := exists_graphSection HF hc Hθ Hθ' hs hs' κ hκ ι'
  refine ⟨s, hsc, fun U ↦ ?_⟩
  let ψ := (etalePullback m).map δ ≫ HA.toHom
  have hψ (W : T.Etale) (z : E.obj.obj (op W)) : ψ.hom.app _ (etaleUnitApp m E W z) = γ W (δ.hom.app _ z) := by
    have h₁ : ((etalePullback m).map δ).hom.app _ (etaleUnitApp m E W z) = etaleUnitApp m A W (δ.hom.app _ z) :=
      (Sheaf.hom_app_congr _ ((etaleAdjunction m).unit.naturality δ) (op W) z).symm
    exact (congrArg (HA.toHom.hom.app _) h₁).trans (HA.toHom_unit W _)
  have hA' := (isSheaf_iff_isSheaf_of_type _ _).1 A'.property
  let R : Sieve U.unop := Presheaf.equalizerSieve (F := A'.obj) (X := U) (ψ.hom.app U (s U)) (x' U)
  have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨V₀, a₀, v₀, ⟨p'⟩, rfl⟩ := (mem_smallEtaleTopology_iff _ _).1 (P'.nonemptySieve_mem U.unop) u
    obtain ⟨V, a, W, k, (p : P.obj.obj (op W)), (q : Q.obj.obj (op W)), ⟨v, rfl⟩, hp, hq⟩ :=
      Hθ.exists_common Hθ' (show P'.toSheaf.obj.obj (op V₀) from p') (ι'.hom.app (op V₀) p') v₀
    have hp' : P'.obj.map a.op p' = P'.obj.map k.op (θ W p) := hp
    have hq' : Q'.obj.map a.op (ι'.hom.app (op V₀) p') = Q'.obj.map k.op (θ' W q) := hq
    have h₁ : ι'.hom.app (op V) (P'.obj.map k.op (θ W p)) = Q'.obj.map k.op (θ' W q) := by
      rw [← hp', ← hq']
      exact NatTrans.naturality_apply ι'.hom a.op p'
    refine ⟨V, a ≫ a₀, v, ?_, Scheme.Hom.comp_apply a.left a₀.left v⟩
    change A'.obj.map (a ≫ a₀).op (ψ.hom.app U (s U)) = A'.obj.map (a ≫ a₀).op (x' U)
    have h₂ : A'.obj.map k.op (γ W (π.app (op W) q)) = x' (op V) := by
      rw [← hP (op V) (P'.obj.map k.op (θ W p)), h₁, NatTrans.naturality_apply, hπ]
    have h₃ : ψ.hom.app (op V) (s (op V)) = A'.obj.map k.op (γ W (π.app (op W) q)) := by
      rw [hsp V W k p q h₁]
      refine (NatTrans.naturality_apply ψ.hom k.op _).trans (congrArg _ ((hψ W _).trans ?_))
      exact congrArg _ (hδ W p q)
    have h₄ : A'.obj.map (a ≫ a₀).op (ψ.hom.app U (s U)) = ψ.hom.app (op V) (s (op V)) := by
      rw [← hsc (a ≫ a₀).op]
      exact (NatTrans.naturality_apply ψ.hom (a ≫ a₀).op (s U)).symm
    exact h₄.trans (h₃.trans (h₂.trans (hx' (a ≫ a₀).op).symm))
  exact (hA' R hR).isSeparatedFor.ext fun V a ha ↦ ha

end Graph

end IsInverseImageMap

/-- Let `D` be a sheaf with at most one section over each scheme. If `D` has sections near the image of each point of `T'`, its
inverse image has a section on `T'`. -/
theorem exists_nonempty_etalePullback {T T' : Scheme.{u}} (m : T' ⟶ T) (D : Sheaf T.smallEtaleTopology (Type u))
    (hD : ∀ U, Subsingleton (D.obj.obj U)) (V : T'.Etale)
    (h : ∀ v : V.left, ∃ (W : T.Etale) (w : W.left), W.hom w = m (V.hom v) ∧ Nonempty (D.obj.obj (op W))) :
    Nonempty (((etalePullback m).obj D).obj.obj (op V)) := by
  let B := (etalePullback m).obj D
  have Hu := isInverseImageMap_unit m D
  have hB := (isSheaf_iff_isSheaf_of_type _ _).1 B.property
  have hsub (U : T'.Etale) (s t : B.obj.obj (op U)) : s = t := by
    have hR : Presheaf.equalizerSieve (F := B.obj) (X := op U) s t ∈ T'.smallEtaleTopology U :=
      (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
        obtain ⟨V, a, W, k, x, y, ⟨v, hv⟩, hx, hy⟩ := Hu.exists_common Hu s t u
        refine ⟨V, a, v, ?_, hv⟩
        change B.obj.map a.op s = B.obj.map a.op t
        rw [hx, hy, (hD (op W)).elim x y]
    exact (hB _ hR).isSeparatedFor.ext fun V a ha ↦ ha
  let R : Sieve V :=
    { arrows U a := Nonempty (B.obj.obj (op U))
      downward_closed := fun ⟨s⟩ g ↦ ⟨B.obj.map g.op s⟩ }
  have hR : R ∈ T'.smallEtaleTopology V := (mem_smallEtaleTopology_iff _ _).2 fun v ↦ by
    obtain ⟨W, w, hw, ⟨d⟩⟩ := h v
    have hV : Etale V.hom := V.prop
    obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := V.hom ≫ m) (g := W.hom) v w
      ((Scheme.Hom.comp_apply _ _ _).trans hw.symm)
    have hW : Etale W.hom := W.prop
    let U : T'.Etale := Etale.mk (pullback.fst (V.hom ≫ m) W.hom ≫ V.hom)
    let k : U ⟶ (Etale.pullback m).obj W := MorphismProperty.Over.homMk
      (pullback.lift (pullback.snd (V.hom ≫ m) W.hom) U.hom (by
        rw [← pullback.condition]
        exact (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
    exact ⟨U, MorphismProperty.Over.homMk (pullback.fst (V.hom ≫ m) W.hom) rfl, z,
      ⟨B.obj.map k.op (etaleUnitApp m D W d)⟩, hz⟩
  obtain ⟨s, -, -⟩ := hB R hR (fun U a ha ↦ Classical.choice ha) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ hsub Z _ _
  exact ⟨s⟩

end AlgebraicGeometry.Scheme
