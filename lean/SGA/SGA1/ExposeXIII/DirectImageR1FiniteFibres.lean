/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.UniverseReduction
import SGA.SGA1.ExposeXIII.DirectImageR1StalkClass
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence

/-!
# The fibres of `R¹f_* C` are finite, for `f` proper and `C` a finite group

* `finite_H1_of_isTopologicallyFG`: if `π₁(Z)` is topologically finitely generated, there are finitely many torsors on `Z` under a finite constant group, up to isomorphism.
* `finite_fibre_directImageR1`: the fibre of `R¹f_* C` at a geometric point `s` is finite, if there are finitely many torsors on `X_s`.
* `finite_fibre_directImageR1_of_isProper`: so it is finite if `f` is proper, with connected geometric fibres (SGA 1 X.2.12 and XIII 1.4).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup locConstConstantGroup isSheaf_locConstGroup etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- If the fundamental group of `Z` is topologically finitely generated, there are finitely many torsors on `Z` under a finite constant group `C`, up to isomorphism. -/
theorem finite_H1_of_isTopologicallyFG {Z : Scheme.{u}} [ConnectedSpace Z] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Z)
    (hfg : IsTopologicallyFG (FundamentalGroup a)) (C : Type u) [Group C] [Finite C] : Finite (H1 Z.smallEtaleTopology (locConstGroup Z C)) := by
  let _ : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have hfin := finite_continuousMonoidHom_of_isTopologicallyFG hfg C
  have key : ∀ q : H1 Z.smallEtaleTopology (locConstGroup Z C), ∃ (Q : Torsor Z.smallEtaleTopology (locConstGroup Z C)) (M : TorsorModel Q)
      (e : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)) (Θ : ContinuousMonoidHom (FundamentalGroup a) C), Q.class = q ∧
      IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id (FundamentalGroup a)) e Θ.toMonoidHom := by
    intro q
    obtain ⟨Q, rfl⟩ := H1.mk_surjective q
    obtain ⟨M⟩ := nonempty_torsorModel Q
    have hM := isFibreTorsor_coveringHom M.isTorsorAction a
    obtain ⟨v, hv⟩ := M.isTorsorAction.surjective.surj (a (closedPoint Ω))
    have hE : Etale M.E.hom := M.E.prop
    obtain ⟨t, ht, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed M.E.hom a v
      (hv.trans (congrArg a (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
    obtain ⟨e, -⟩ := exists_fiberPoint_eq (E := coveringBase M.E) t ht
    obtain ⟨Θ, hΘ⟩ := exists_isMonodromyAt (h := MonoidHom.id (FundamentalGroup a)) hM e
    exact ⟨Q, M, e, ⟨Θ, hΘ.continuous hM continuous_id⟩, rfl, hΘ⟩
  choose Q M e Θ hQ hΘ using key
  refine Finite.of_injective Θ fun q q' h => ?_
  rw [← hQ q, ← hQ q', Torsor.class_eq_class_iff]
  exact (M q).nonempty_iso (M q') (hΘ q) (hΘ q') ⟨1, fun γ => by rw [h, one_mul, inv_one, mul_one]⟩

/-- The fibre of `R¹f_* F` at a geometric point is finite, if there are finitely many torsors on the geometric fibre of `f`, and `F` is cohomologically proper in
dimension `≤ 0`. -/
theorem finite_fibre_directImageR1 {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
    {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)} (hA : IsDirectImageR1 f F A c)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S} {Xs : Scheme.{u}} {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω)} (hXs : IsPullback m fs f s)
    {Fs : Xs.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFs : Presieve.IsSheaf Xs.smallEtaleTopology (Fs ⋙ forget GrpCat))
    {Φ : SectionMap m (F ⋙ forget GrpCat) (Fs ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
    (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF) (hfin : Finite (H1 Xs.smallEtaleTopology Fs)) :
    Finite (((etalePullback s).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) := by
  let top := Scheme.Etale.top (Spec (.of Ω))
  have key : ∀ z : ((etalePullback s).obj A).obj.obj (op top), ∃ (V : S.Etale) (k : Spec (.of Ω) ⟶ V.left) (hk : k ≫ V.hom = s) (P : R1Torsor f F V)
      (Q : Torsor Xs.smallEtaleTopology Fs), IsInverseTorsor Φ (fibreToOver hXs.w k hk) (fibreToOver_proj hXs.w k hk) P Q ∧
      (sheafUnitMap s A).app (W := V) (V := top) k (hk.trans (Category.id_comp s).symm) (c V P) = z := by
    intro z
    obtain ⟨W, k, hk, y, hy⟩ := exists_etale_app_eq_of_isSepClosed s A z
    obtain ⟨V, a, P, ⟨v, hv⟩, hP⟩ := hA.exists_local W y (k (closedPoint Ω))
    obtain ⟨k', hk', -⟩ := exists_lift_geometric a k v hv
    have ha : a.left ≫ W.hom = V.hom := MorphismProperty.Over.w a
    have hk's : k' ≫ V.hom = s := by
      rw [← ha, reassoc_of% hk', hk]
      exact Category.id_comp s
    obtain ⟨Q, hQ⟩ := exists_isInverseTorsor hF hFs HΦ hΦ (fibreToOver hXs.w k' hk's) (fibreToOver_proj hXs.w k' hk's) P
    refine ⟨V, k', hk's, P, Q, hQ, ?_⟩
    rw [← hP, ← hy]
    exact (sheafUnitMap s A).app_map (V := top) k' _ a k hk hk' y
  choose V k hk P Q hQ hz using key
  refine Finite.of_injective (fun z => (Q z).class) fun z z' h => ?_
  obtain ⟨i⟩ := (Torsor.class_eq_class_iff _ _).1 h
  obtain ⟨W, a, a', t, ht, ht', hW⟩ := exists_map_class_eq_of_iso hF hA hXs.w hFs HΦ hΦ (hQ z) (hQ z') hXs hcp i
  have ha : a.left ≫ (V z).hom = W.hom := MorphismProperty.Over.w a
  have hts : t ≫ W.hom = top.hom ≫ s := by
    rw [← ha, reassoc_of% ht, hk]
    exact (Category.id_comp s).symm
  rw [← hz z, ← hz z']
  have h₁ := (sheafUnitMap s A).app_map (V := top) t hts a (k z) ((hk z).trans (Category.id_comp s).symm) ht (c _ (P z))
  have h₂ := (sheafUnitMap s A).app_map (V := top) t hts a' (k z') ((hk z').trans (Category.id_comp s).symm) ht' (c _ (P z'))
  rw [← h₁, ← h₂, hW]

/-- The fibres of `R¹f_* C` are finite, if `f` is proper with connected geometric fibres, and `C` is a finite group. -/
theorem finite_fibre_directImageR1_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [GeometricallyConnected f] (C : Type u) [Group C] [Finite C]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    Finite (((etalePullback s).obj (directImageR1 f (isSheaf_locConstGroup X C))).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) := by
  have hXs := IsPullback.of_hasPullback f s
  have hconn : ConnectedSpace ↥(pullback f s) := GeometricallyConnected.geometrically_connectedSpace s _ _ hXs
  have hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C) :=
    isCohomologicallyProperLEOneGroup_of_isProper (𝟙 S) f (isSheaf_locConstGroup X C) (isIndFiniteGroup_locConstGroup (C := C) X)
  obtain ⟨p⟩ : Nonempty ↥(pullback f s) := ConnectedSpace.toNonempty
  let a := ExposeV.geometricPointAt (pullback f s) p
  have hfg := ExposeX.isTopologicallyFG_etaleFundamentalGroup_universe Ω (pullback.snd f s) _ a
  exact finite_fibre_directImageR1 (isSheaf_locConstGroup X C) (isDirectImageR1_directImageR1 f (isSheaf_locConstGroup X C)) hXs
    (isSheaf_locConstGroup _ C) (isInverseImage_lcMap C _) (isGroupMap_lcMap C _) hcp.1 (finite_H1_of_isTopologicallyFG a hfg C)

end SGA.SGA1.ExposeXIII
