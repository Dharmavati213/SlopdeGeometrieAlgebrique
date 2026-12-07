/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.HigherDirectImage
import SGA.Foundations.Etale.TorsorHomSheafEtale

/-!
# Sections of the first higher direct image of a sheaf of groups

`R¹F_* G` is the sheaf associated with the presheaf `V ↦ H¹(C/F(V), G)`
(`SGA.Foundations.Etale.HigherDirectImage`).

* `H1.toHigherDirectImage`: the section of `R¹F_* G` defined by a class of torsors.
* `H1.toHigherDirectImage_eq_iff`: two classes define the same section if and only if they agree on a
  covering.
* `H1.exists_covering_toHigherDirectImage_eq`: every section comes from classes of torsors on a covering.
* `Scheme.toEtaleR1Pushforward_eq_iff`: for `f : X ⟶ Y` and torsors `P`, `Q` on `X`, the sections of `R¹f_* G`
  defined by `P` and `Q` are equal if and only if `P` and `Q` are isomorphic étale locally on `Y`.
-/

universe w v' u' v u

open CategoryTheory Opposite Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {F : D ⥤ C}

/-- The restriction to `V` of the restriction of a torsor to `U` is its restriction to `V`. -/
noncomputable def Torsor.overOverMapIso (P : Torsor J G) {U V : C} (f : V ⟶ U) :
    (P.over U).overMap f ≅ P.over V where
  hom :=
    { hom := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ rfl }
      map_smul := fun _ _ _ ↦ rfl }
  inv :=
    { hom := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ rfl }
      map_smul := fun _ _ _ ↦ rfl }

namespace H1

variable [HasWeakSheafify K (Type (max u v (w + 1)))]

/-- The section of `R¹F_* G` over `V` defined by a class of torsors over `F(V)`. -/
noncomputable def toHigherDirectImage {V : D} (c : (higherDirectImagePresheaf J G F).obj (op V)) :
    (higherDirectImage J G K F).obj.obj (op V) :=
  (toSheafify K (higherDirectImagePresheaf J G F)).app (op V) c

lemma map_toHigherDirectImage {V W : D} (f : W ⟶ V) (c : (higherDirectImagePresheaf J G F).obj (op V)) :
    (higherDirectImage J G K F).obj.map f.op (toHigherDirectImage (K := K) c) =
      toHigherDirectImage ((higherDirectImagePresheaf J G F).map f.op c) :=
  (NatTrans.naturality_apply (toSheafify K (higherDirectImagePresheaf J G F)) f.op c).symm

/-- Two classes of torsors define the same section of `R¹F_* G` if and only if they agree on a covering. -/
theorem toHigherDirectImage_eq_iff [HasSheafify K (Type (max u v (w + 1)))]
    [Presheaf.IsLocallyInjective K (toSheafify K (higherDirectImagePresheaf J G F))] {V : D}
    (c c' : (higherDirectImagePresheaf J G F).obj (op V)) :
    toHigherDirectImage (K := K) c = toHigherDirectImage c' ↔
      ∃ R ∈ K V, ∀ ⦃W : D⦄ (f : W ⟶ V), R f → (higherDirectImagePresheaf J G F).map f.op c =
        (higherDirectImagePresheaf J G F).map f.op c' := by
  constructor
  · intro h
    exact ⟨Presheaf.equalizerSieve (F := higherDirectImagePresheaf J G F) (X := op V) c c',
      Presheaf.equalizerSieve_mem K (toSheafify K (higherDirectImagePresheaf J G F)) c c' h,
      fun _ _ hf ↦ hf⟩
  · rintro ⟨R, hR, h⟩
    refine (((isSheaf_iff_isSheaf_of_type _ _).1 (higherDirectImage J G K F).property).isSeparated R hR).ext
      fun W f hf ↦ ?_
    rw [map_toHigherDirectImage, map_toHigherDirectImage, h f hf]

/-- Every section of `R¹F_* G` comes from classes of torsors on a covering. -/
theorem exists_covering_toHigherDirectImage_eq
    [Presheaf.IsLocallySurjective K (toSheafify K (higherDirectImagePresheaf J G F))] {V : D}
    (z : (higherDirectImage J G K F).obj.obj (op V)) :
    ∃ R ∈ K V, ∀ ⦃W : D⦄ (f : W ⟶ V), R f → ∃ c : (higherDirectImagePresheaf J G F).obj (op W),
      toHigherDirectImage c = (higherDirectImage J G K F).obj.map f.op z :=
  ⟨Presheaf.imageSieve (toSheafify K (higherDirectImagePresheaf J G F)) z,
    Presheaf.imageSieve_mem K (toSheafify K (higherDirectImagePresheaf J G F)) z, fun _ _ hf ↦ hf⟩

end H1

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- The class of a torsor on `X` in `H¹(X ×_Y V, G)`. -/
noncomputable def etaleTorsorClassOver (P : Torsor X.smallEtaleTopology G) (V : Y.Etale) :
    (etaleR1PushforwardPresheaf f G).obj (op V) :=
  (P.over ((Etale.pullback f).obj V)).class

lemma map_etaleTorsorClassOver (P : Torsor X.smallEtaleTopology G) {V W : Y.Etale} (a : W ⟶ V) :
    (etaleR1PushforwardPresheaf f G).map a.op (etaleTorsorClassOver f P V) = etaleTorsorClassOver f P W :=
  (Torsor.class_eq_class_iff _ _).2 ⟨P.overOverMapIso ((Etale.pullback f).map a)⟩

/-- The section of `R¹f_* G` over `V` defined by a torsor on `X`. -/
noncomputable def toEtaleR1Pushforward (P : Torsor X.smallEtaleTopology G) (V : Y.Etale) :
    (etaleR1Pushforward f G).obj.obj (op V) :=
  (toSheafify Y.smallEtaleTopology (etaleR1PushforwardPresheaf f G)).app (op V)
    (etaleTorsorClassOver f P V)

lemma map_toEtaleR1Pushforward (P : Torsor X.smallEtaleTopology G) {V W : Y.Etale} (a : W ⟶ V) :
    (etaleR1Pushforward f G).obj.map a.op (toEtaleR1Pushforward f P V) = toEtaleR1Pushforward f P W := by
  rw [toEtaleR1Pushforward, toEtaleR1Pushforward, ← map_etaleTorsorClassOver f P a]
  exact (NatTrans.naturality_apply (toSheafify Y.smallEtaleTopology (etaleR1PushforwardPresheaf f G))
    a.op (etaleTorsorClassOver f P V)).symm

/-- For `V` étale over `Y`, isomorphic restrictions to `X ×_Y V` on the two sites used. -/
theorem etaleTorsorClassOver_eq_iff (P Q : Torsor X.smallEtaleTopology G) {V : Scheme.{u}} (v : V ⟶ Y)
    [Etale v] : etaleTorsorClassOver f P (Etale.mk v) = etaleTorsorClassOver f Q (Etale.mk v) ↔
      Nonempty (etaleRestrictTorsor (pullback.fst f v) P ≅ etaleRestrictTorsor (pullback.fst f v) Q) := by
  rw [← nonempty_etalePushforward_homSheaf_iff]
  refine (Torsor.class_eq_class_iff _ _).trans ?_
  constructor
  · rintro ⟨e⟩
    exact ⟨(Torsor.homSheafEquiv P Q _).symm e.hom⟩
  · rintro ⟨φ⟩
    exact ⟨asIso (Torsor.homSheafEquiv P Q _ φ)⟩

/-- Two torsors `P`, `Q` on `X` define the same section of `R¹f_* G` over `Y` if and only if every point of `Y`
has an étale neighbourhood `V` such that `P` and `Q` are isomorphic on `X ×_Y V`. -/
theorem toEtaleR1Pushforward_eq_iff (P Q : Torsor X.smallEtaleTopology G) :
    toEtaleR1Pushforward f P (Etale.top Y) = toEtaleR1Pushforward f Q (Etale.top Y) ↔
      ∀ y : Y, ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), y ∈ Set.range v ∧
        Nonempty (etaleRestrictTorsor (pullback.fst f v) P ≅
          etaleRestrictTorsor (pullback.fst f v) Q) := by
  constructor
  · intro h y
    have hS := Presheaf.equalizerSieve_mem Y.smallEtaleTopology
      (toSheafify Y.smallEtaleTopology (etaleR1PushforwardPresheaf f G)) _ _ h
    obtain ⟨W, a, w, ha, hw⟩ := (mem_smallEtaleTopology_iff _ _).1 hS y
    have hWet : Etale W.hom := W.prop
    have hWe : Etale.mk W.hom ≅ W := MorphismProperty.Over.isoMk (Iso.refl _) (by simp)
    have ha' : etaleTorsorClassOver f P W = etaleTorsorClassOver f Q W := by
      rw [← map_etaleTorsorClassOver f P a, ← map_etaleTorsorClassOver f Q a]
      exact ha
    refine ⟨W.left, W.hom, hWet, ⟨w, ?_⟩, (etaleTorsorClassOver_eq_iff f P Q W.hom).1 ?_⟩
    · have h₁ : a.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
      exact congr($h₁.symm w).trans hw
    · rw [← map_etaleTorsorClassOver f P hWe.hom, ← map_etaleTorsorClassOver f Q hWe.hom, ha']
  · intro h
    choose V v hv hy hiso using h
    let S : Sieve (Etale.top Y) := Sieve.ofArrows (fun y : Y ↦ haveI := hv y; Etale.mk (v y))
      fun y ↦ (Etale.isTerminalTop Y).from _
    have hS : S ∈ Y.smallEtaleTopology (Etale.top Y) := by
      refine (mem_smallEtaleTopology_iff _ _).2 fun y ↦ ?_
      obtain ⟨x, hx⟩ := hy y
      have := hv y
      exact ⟨Etale.mk (v y), (Etale.isTerminalTop Y).from _, x, Sieve.ofArrows_mk _ _ y, hx⟩
    refine (((isSheaf_iff_isSheaf_of_type _ _).1 (etaleR1Pushforward f G).property).isSeparated S hS).ext
      fun W a ha ↦ ?_
    obtain ⟨Z, b, c, ⟨y⟩, rfl⟩ := ha
    have := hv y
    rw [map_toEtaleR1Pushforward, map_toEtaleR1Pushforward, ← map_toEtaleR1Pushforward f P b,
      ← map_toEtaleR1Pushforward f Q b]
    have h₁ : toEtaleR1Pushforward f P (Etale.mk (v y)) = toEtaleR1Pushforward f Q (Etale.mk (v y)) :=
      congrArg _ ((etaleTorsorClassOver_eq_iff f P Q (v y)).2 (hiso y))
    rw [h₁]

end AlgebraicGeometry.Scheme
