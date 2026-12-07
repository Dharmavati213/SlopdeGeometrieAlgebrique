/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1BaseChange
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf

/-!
# The sheaf `R¹f_* F` depends only on the isomorphism class of `F`

* `transportTorsor`: a torsor under `G'` is a torsor under an isomorphic sheaf of groups `G`.
* `IsDirectImageR1.transport`, `nonempty_directImageR1_iso`: isomorphic sheaves of groups have isomorphic sheaves `R¹f_*`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Torsor

universe v₁ u₁ w

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {G G' : Cᵒᵖ ⥤ GrpCat.{w}} (ε : G ≅ G')

/-- A torsor under `G'` is a torsor under `G`, for an isomorphism `G ≅ G'`. -/
def transportTorsor (P : Torsor J G') : Torsor J G where
  obj := P.obj
  isSheaf := P.isSheaf
  smul U g x := P.smul U (ε.hom.app U g) x
  one_smul U x := (congrArg (fun a ↦ P.smul U a x) (map_one (ε.hom.app U).hom)).trans (P.one_smul U x)
  mul_smul U g h x := (congrArg (fun a ↦ P.smul U a x) (map_mul (ε.hom.app U).hom g h)).trans (P.mul_smul U _ _ x)
  map_smul {U V} f g x := (P.map_smul f _ x).trans (congrArg (fun a ↦ P.smul V a _) (NatTrans.naturality_apply ε.hom f g).symm)
  existsUnique_smul U x y := by
    obtain ⟨g, hg, hu⟩ := P.existsUnique_smul U x y
    have h₁ (a : G'.obj U) : ε.hom.app U (ε.inv.app U a) = a := by simp
    have h₂ (a : G.obj U) : ε.inv.app U (ε.hom.app U a) = a := by simp
    refine ⟨ε.inv.app U g, (congrArg (fun a ↦ P.smul U a x) (h₁ g)).trans hg, fun g' hg' ↦ ?_⟩
    rw [← hu _ hg']
    exact (h₂ g').symm
  locallyNonempty := P.locallyNonempty

/-- Transport along an isomorphism and back gives the same torsor. -/
def transportTorsorIso (P : Torsor J G) : transportTorsor ε (transportTorsor ε.symm P) ≅ P where
  hom := ⟨𝟙 _, fun U g x ↦ by
    have h₁ : ε.inv.app U (ε.hom.app U g) = g := by simp
    exact congrArg (fun a ↦ P.smul U a x) h₁⟩
  inv := ⟨𝟙 _, fun U g x ↦ by
    have h₁ : ε.inv.app U (ε.hom.app U g) = g := by simp
    exact (congrArg (fun a ↦ P.smul U a x) h₁).symm⟩
  hom_inv_id := by
    apply Torsor.Hom.ext
    exact Category.comp_id _
  inv_hom_id := by
    apply Torsor.Hom.ext
    exact Category.comp_id _

end Torsor

section R1

variable {X S : Scheme.{u}} {f : X ⟶ S} {F F' : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (ε : F ≅ F')

/-- The isomorphism of the restrictions of two isomorphic groups. -/
noncomputable def restrictGroupIso {X₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e] : restrictGroup F e ≅ restrictGroup F' e :=
  Functor.isoWhiskerLeft (Scheme.Etale.map e).op ε

/-- A torsor under `F` on `X ×_S U`, as a torsor under `F'`. -/
noncomputable def transportR1 {U : S.Etale} (P : R1Torsor f F' U) : R1Torsor f F U := transportTorsor (restrictGroupIso ε (overProj f U)) P

/-- The transport of a restriction is a restriction. -/
lemma IsRestriction.transport {U V : S.Etale} {a : V ⟶ U} {P : R1Torsor f F' U} {Q : R1Torsor f F' V} (h : IsRestriction a P Q) :
    IsRestriction a (transportR1 ε P) (transportR1 ε Q) := by
  obtain ⟨Θ, hΘ⟩ := h
  refine ⟨Θ, fun W N k hk g x ↦ (hΘ k hk _ x).trans (congrArg (fun b ↦ Q.smul _ b _) ?_)⟩
  exact (NatTrans.naturality_apply ε.hom _ g).symm

/-- Torsors whose transports are locally isomorphic are locally isomorphic. -/
lemma IsLocallyIsoOverAt.of_transport {U : S.Etale} {P Q : R1Torsor f F' U} {u : U.left}
    (h : IsLocallyIsoOverAt (overBase f U) (transportR1 ε P) (transportR1 ε Q) u) : IsLocallyIsoOverAt (overBase f U) P Q u := by
  obtain ⟨V, v, hv, hu, ⟨i⟩⟩ := h
  have key (P Q : R1Torsor f F' U) (φ : Scheme.etaleRestrictTorsor (pullback.fst (overBase f U) v) (transportR1 ε P) ⟶
      Scheme.etaleRestrictTorsor (pullback.fst (overBase f U) v) (transportR1 ε Q)) :
      Nonempty (Scheme.etaleRestrictTorsor (pullback.fst (overBase f U) v) P ⟶ Scheme.etaleRestrictTorsor (pullback.fst (overBase f U) v) Q) := by
    refine ⟨⟨φ.hom, fun W g x ↦ ?_⟩⟩
    let W' := op ((Scheme.Etale.map (overProj f U)).obj ((Scheme.Etale.map (pullback.fst (overBase f U) v)).obj W.unop))
    have h₁ : ε.hom.app W' (ε.inv.app W' g) = g := by simp
    have h₂ := φ.map_smul W (ε.inv.app W' g) x
    have h₃ : P.smul (op ((Scheme.Etale.map (pullback.fst (overBase f U) v)).obj W.unop)) (ε.hom.app W' (ε.inv.app W' g)) x =
        P.smul (op ((Scheme.Etale.map (pullback.fst (overBase f U) v)).obj W.unop)) g x := congrArg (fun a ↦ P.smul _ a x) h₁
    have h₄ : Q.smul (op ((Scheme.Etale.map (pullback.fst (overBase f U) v)).obj W.unop)) (ε.hom.app W' (ε.inv.app W' g)) (φ.hom.app W x) =
        Q.smul (op ((Scheme.Etale.map (pullback.fst (overBase f U) v)).obj W.unop)) g (φ.hom.app W x) := congrArg (fun a ↦ Q.smul _ a _) h₁
    exact (congrArg (φ.hom.app W) h₃).symm.trans (Eq.trans h₂ h₄)
  obtain ⟨φ⟩ := key P Q i.hom
  exact ⟨V, v, hv, hu, ⟨asIso φ⟩⟩

variable {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}

/-- If `A` is `R¹f_* F`, it is also `R¹f_* F'`, for `F' ≅ F`. -/
theorem IsDirectImageR1.transport (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hA : IsDirectImageR1 f F A c) : IsDirectImageR1 f F' A fun U P ↦ c U (transportR1 ε P) where
  map_eq a P Q h := hA.map_eq a _ _ (h.transport ε)
  exists_local U x u := by
    obtain ⟨V, a, P, hu, hx⟩ := hA.exists_local U x u
    refine ⟨V, a, transportR1 ε.symm P, hu, hx.trans ?_⟩
    exact hA.eq_of_iso (hF := hF) (transportTorsorIso (restrictGroupIso ε (overProj f V)) P).symm
  eq_local U P Q h u := IsLocallyIsoOverAt.of_transport ε (hA.eq_local U _ _ h u)

include ε in
/-- Isomorphic sheaves of groups have isomorphic sheaves `R¹f_*`. -/
theorem nonempty_directImageR1_iso (f : X ⟶ S) (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
    (hF' : Presieve.IsSheaf X.smallEtaleTopology (F' ⋙ forget GrpCat)) : Nonempty (directImageR1 f hF ≅ directImageR1 f hF') := by
  obtain ⟨φ, -⟩ := ((isDirectImageR1_directImageR1 f hF).transport ε hF).existsUnique_iso hF' (isDirectImageR1_directImageR1 f hF')
  exact ⟨φ⟩

end R1

section BaseChange

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {h : X' ⟶ X} (hX : IsPullback h f' f g)
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hX HΦ hΦ in
/-- **XIII 1.3.1**: if `F` is cohomologically proper in dimension `≤ 1`, the formation of `R¹f_* F` commutes with every change of base. Here the inverse image `F'` of `F` is any
sheaf of groups with a map of sections that makes it an inverse image. -/
theorem nonempty_etalePullback_directImageR1_iso (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) :
    Nonempty ((Scheme.etalePullback g).obj (directImageR1 f hF) ≅ directImageR1 f' hF') := by
  have hF₁ := Scheme.isSheaf_etalePullbackGroup h hF
  have HΦ₁ := SectionMap.isInverseImage_unitGroup (m := h) hF
  have hΦ₁ := SectionMap.isGroupMap_unitGroup (m := h) hF
  obtain ⟨ι, hι, -⟩ := Scheme.IsInverseImageMap.exists_groupIso hF hF₁ hF' (HΦ₁.isInverseImageMap_hom hΦ₁) (HΦ.isInverseImageMap_hom hΦ)
  obtain ⟨i⟩ := nonempty_directImageR1_iso (asIso ι) f' hF₁ hF'
  obtain ⟨Ψ, hΨ, -⟩ := IsDirectImageR1.existsUnique_baseChange hX.w hF hF₁ HΦ₁ hΦ₁ (isDirectImageR1_directImageR1 f hF) (isDirectImageR1_directImageR1 f' hF₁)
  have HΨ : Ψ.IsInverseImage := IsDirectImageR1.isInverseImage_baseChange hX hF hΨ (isDirectImageR1_directImageR1 f hF) (isDirectImageR1_directImageR1 f' hF₁) hcp
  exact ⟨asIso (Scheme.IsInverseImageMap.toHom (A := directImageR1 f hF) (A' := directImageR1 f' hF₁) HΨ.isInverseImageMap) ≪≫ i⟩

end BaseChange

end SGA.SGA1.ExposeXIII
