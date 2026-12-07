/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DescentSheaves
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Sites.Over

/-!
# Čech nerves are acyclic

* `cechNerveCompIso`: a functor that preserves the wide pullbacks in question sends the Čech nerve of
  `g` to the Čech nerve of the image of `g`.
* `isAcyclicAug_augmentedCechNerve`: the Čech nerve of a covering morphism is acyclic.
* `isAcyclicAug_of_hypercovering`: a hypercovering is acyclic.
-/

universe u v u' v'

open CategoryTheory Limits Opposite

namespace CategoryTheory.CohomologicalDescent

section Comp

variable {D : Type u} [Category.{v} D] {D' : Type u'} [Category.{v'} D'] (F : D ⥤ D') (g : Arrow D)
  [∀ n : ℕ, HasWidePullback g.right (fun _ : Fin (n + 1) => g.left) fun _ => g.hom]
  [∀ n : ℕ, HasWidePullback (Arrow.mk (F.map g.hom)).right
    (fun _ : Fin (n + 1) => (Arrow.mk (F.map g.hom)).left) fun _ => (Arrow.mk (F.map g.hom)).hom]
  [∀ n : ℕ, PreservesLimitsOfShape (WidePullbackShape (Fin (n + 1))) F]

/-- The image of a wide pullback, as a map to the wide pullback of the images. -/
noncomputable def widePullbackComparison (n : ℕ) :
    F.obj (widePullback g.right (fun _ : Fin (n + 1) => g.left) fun _ => g.hom) ⟶
      widePullback (Arrow.mk (F.map g.hom)).right
        (fun _ : Fin (n + 1) => (Arrow.mk (F.map g.hom)).left)
        fun _ => (Arrow.mk (F.map g.hom)).hom :=
  WidePullback.lift (F.map (WidePullback.base _)) (fun i => F.map (WidePullback.π _ i))
    (fun _ => (F.map_comp _ _).symm.trans (congrArg F.map (WidePullback.π_arrow _ _)))

theorem widePullbackComparison_base (n : ℕ) : widePullbackComparison F g n ≫
    WidePullback.base (fun _ : Fin (n + 1) => (Arrow.mk (F.map g.hom)).hom) =
      F.map (WidePullback.base _) := WidePullback.lift_base _ _ _ _

instance isIso_widePullbackComparison (n : ℕ) : IsIso (widePullbackComparison F g n) := by
  let c : WidePullbackShape (Fin (n + 1)) ⥤ D :=
    WidePullbackShape.wideCospan g.right (fun _ => g.left) fun _ => g.hom
  let c' : WidePullbackShape (Fin (n + 1)) ⥤ D' :=
    WidePullbackShape.wideCospan (Arrow.mk (F.map g.hom)).right
      (fun _ => (Arrow.mk (F.map g.hom)).left) fun _ => (Arrow.mk (F.map g.hom)).hom
  let e : c ⋙ F ≅ c' := NatIso.ofComponents (fun j => match j with
    | none => Iso.refl _
    | some _ => Iso.refl _) (fun {j k} f => by
      rcases f with _ | j
      · rcases j with _ | j
        · exact ((congrArg (fun t => t ≫ _) ((c ⋙ F).map_id _)).trans (Category.id_comp _)).trans
            ((congrArg (fun t => _ ≫ t) (c'.map_id _)).trans (Category.comp_id _)).symm
        · exact ((congrArg (fun t => t ≫ _) ((c ⋙ F).map_id _)).trans (Category.id_comp _)).trans
            ((congrArg (fun t => _ ≫ t) (c'.map_id _)).trans (Category.comp_id _)).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let i : F.obj (limit c) ≅ limit c' := preservesLimitIso F c ≪≫ HasLimit.isoOfNatIso e
  have h : widePullbackComparison F g n = i.hom := by
    have hπ (j : WidePullbackShape (Fin (n + 1))) : i.hom ≫ limit.π c' j =
        F.map (limit.π c j) ≫ e.hom.app j := by
      simp [i]
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · refine (WidePullback.lift_π _ _ _ _ _).trans ?_
      exact ((hπ (some j)).trans (Category.comp_id _)).symm
    · refine (WidePullback.lift_base _ _ _ _).trans ?_
      exact ((hπ none).trans (Category.comp_id _)).symm
  rw [h]
  infer_instance

/-- The image of the Čech nerve of `g` is the Čech nerve of the image of `g`. -/
noncomputable def cechNerveCompIso : g.cechNerve ⋙ F ≅ (Arrow.mk (F.map g.hom)).cechNerve :=
  NatIso.ofComponents (fun n => asIso (widePullbackComparison F g n.unop.len)) (fun {n m} f => by
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (WidePullback.lift_π _ _ _ _ _)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fun t => (widePullbackComparison F g n.unop.len) ≫ t)
        (WidePullback.lift_π (fun _ => (Arrow.mk (F.map g.hom)).hom) _ _ _ _)).symm
      refine Eq.trans ?_ (WidePullback.lift_π (fun _ => (Arrow.mk (F.map g.hom)).hom) _ _ _ _).symm
      refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
      exact WidePullback.lift_π _ _ _ _ _
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (WidePullback.lift_base _ _ _ _)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg _ (WidePullback.lift_base _ _ _ _)).symm
      refine Eq.trans ?_ (WidePullback.lift_base _ _ _ _).symm
      refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
      exact WidePullback.lift_base _ _ _ _)

end Comp

section Cech

variable {D : Type u} [Category.{u} D] {J : GrothendieckTopology D}

theorem isLocallySurjective_yoneda_map {X Y : D} (f : X ⟶ Y)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J Y) :
    Presheaf.IsLocallySurjective J (yoneda.map f) where
  imageSieve_mem {T} t := by
    refine J.superset_covering ?_ (J.pullback_stable t hf)
    rintro Z h ⟨W, k, _, ⟨⟩, hk⟩
    exact ⟨k, hk⟩

/-- The Čech nerve of a covering morphism is acyclic. -/
theorem isAcyclicAug_augmentedCechNerve (g : Arrow D)
    [∀ n : ℕ, HasWidePullback g.right (fun _ : Fin (n + 1) => g.left) fun _ => g.hom]
    (hg : Sieve.generate (Presieve.singleton g.hom) ∈ J g.right) :
    IsAcyclicAug J g.augmentedCechNerve := by
  have hε : WidePullback.lift g.hom (fun _ => 𝟙 _) (fun _ => Category.id_comp _) ≫
      WidePullback.base (fun _ : Fin 1 => g.hom) = g.hom := WidePullback.lift_base _ _ _ _
  refine isAcyclicAug_of_sheafHomology ?_ ?_ ?_
  · refine J.superset_covering ?_ hg
    rintro Z h ⟨W, k, _, ⟨⟩, hk⟩
    refine ⟨_, k ≫ WidePullback.lift g.hom (fun _ => 𝟙 _) (fun _ => Category.id_comp _), _,
      Presieve.singleton_self _, ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ hε).trans hk)
  · intro T a a' ha
    refine ⟨⊤, J.top_mem T, fun T' t _ => ?_⟩
    have hb (k : T ⟶ widePullback g.right (fun _ : Fin 1 => g.left) fun _ => g.hom) :
        (k ≫ WidePullback.π (fun _ => g.hom) 0) ≫ g.hom =
          k ≫ WidePullback.base (fun _ => g.hom) := by
      rw [Category.assoc, WidePullback.π_arrow]
    have ha' : a ≫ WidePullback.base (fun _ : Fin 1 => g.hom) =
        a' ≫ WidePullback.base (fun _ : Fin 1 => g.hom) := ha
    let c : Fin 2 → (T' ⟶ g.left) := fun i => if i = 0 then t ≫ a' ≫ WidePullback.π (fun _ => g.hom) 0
      else t ≫ a ≫ WidePullback.π (fun _ => g.hom) 0
    have hc (i : Fin 2) : c i ≫ g.hom = t ≫ a ≫ WidePullback.base (fun _ => g.hom) := by
      by_cases hi : i = 0
      · rw [show c i = t ≫ a' ≫ WidePullback.π (fun _ => g.hom) 0 from ite_eq_left hi]
        exact (Category.assoc _ _ _).trans (congrArg (t ≫ ·) ((hb a').trans ha'.symm))
      · rw [show c i = t ≫ a ≫ WidePullback.π (fun _ => g.hom) 0 from ite_eq_right hi]
        exact (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (hb a))
    let e : T' ⟶ widePullback g.right (fun _ : Fin 2 => g.left) fun _ => g.hom :=
      WidePullback.lift (t ≫ a ≫ WidePullback.base (fun _ => g.hom)) c hc
    have hδ (j : Fin 2) (x : T ⟶ widePullback g.right (fun _ : Fin 1 => g.left) fun _ => g.hom)
        (hx : c (j.succAbove 0) = t ≫ x ≫ WidePullback.π (fun _ => g.hom) 0)
        (hx' : x ≫ WidePullback.base (fun _ => g.hom) = a ≫ WidePullback.base (fun _ => g.hom)) :
        e ≫ g.augmentedCechNerve.left.δ j = t ≫ x := by
      refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg _ (WidePullback.lift_π _ _ _ _ _)).trans ?_
        refine (WidePullback.lift_π _ _ _ _ _).trans ?_
        exact hx.trans (Category.assoc _ _ _).symm
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg _ (WidePullback.lift_base _ _ _ _)).trans ?_
        refine (WidePullback.lift_base _ _ _ _).trans ?_
        exact (congrArg _ hx'.symm).trans (Category.assoc _ _ _).symm
    exact ⟨e, hδ 0 a (ite_eq_right (by decide)) rfl, hδ 1 a' (ite_eq_left (by decide)) ha'.symm⟩
  · intro i hi
    have : ∀ n : ℕ, HasWidePullback (Arrow.mk (yoneda.map g.hom)).right
        (fun _ : Fin (n + 1) => (Arrow.mk (yoneda.map g.hom)).left)
        fun _ => (Arrow.mk (yoneda.map g.hom)).hom := fun n => inferInstance
    refine IsZero.of_iso (Presheaf.isZero_sheafHomology_cechNerve_of_isLocallySurjective J
      (yoneda.map g.hom) (isLocallySurjective_yoneda_map g.hom hg) i hi) ?_
    exact (SimplicialObject.sheafHomologyFunctor J i).mapIso (cechNerveCompIso yoneda g)

/-- The augmented simplicial presheaf represented by an augmented simplicial object. -/
abbrev yonedaAug (A : SimplicialObject.Augmented D) :
    SimplicialObject.Augmented (Dᵒᵖ ⥤ Type u) := mapAug A yoneda

/-- V.7.3.1: an augmented simplicial object `X_• → S` is a hypercovering for `J` when `X_0 → S`,
`X_1 → X_0 ×_S X_0` and `X_{n+1} → (cosk_n X)_{n+1}`, `n ≥ 1`, are covering maps. The fibre product
and the coskeleta are formed in the category of presheaves (so they may not be representable). -/
structure IsHypercover (J : GrothendieckTopology D) (A : SimplicialObject.Augmented D) : Prop where
  zero : Presheaf.IsLocallySurjective J ((yonedaAug A).hom.app (op (SimplexCategory.mk 0)))
  one : Presheaf.IsLocallySurjective J
    (SimplicialObject.Augmented.edgesToFiberProduct (yonedaAug A))
  matching (n : ℕ) (hn : 1 ≤ n) : Presheaf.IsLocallySurjective J
    (((SimplicialObject.coskAdj n).unit.app (yonedaAug A).left).app
      (op (SimplexCategory.mk (n + 1))))

/-- A hypercovering is acyclic. -/
theorem IsHypercover.isAcyclicAug {A : SimplicialObject.Augmented D} (hA : IsHypercover J A) :
    IsAcyclicAug J A := by
  refine isAcyclicAug_of_sheafHomology ?_ ?_ ?_
  · have h := hA.zero.imageSieve_mem (U := A.right) (𝟙 A.right)
    refine J.superset_covering ?_ h
    rintro Z f ⟨k, hk⟩
    refine ⟨_, k, _, Presieve.singleton_self _, ?_⟩
    have hk' : k ≫ A.hom.app (op (SimplexCategory.mk 0)) = f ≫ 𝟙 _ := by
      refine Eq.trans ?_ hk
      rfl
    exact hk'.trans (Category.comp_id f)
  · intro T a a' ha
    let K := yonedaAug A
    let ε := K.hom.app (op (SimplexCategory.mk 0))
    have hε (b : T ⟶ A.left.obj (op (SimplexCategory.mk 0))) :
        (yoneda.map b ≫ ε : yoneda.obj T ⟶ _) =
          yoneda.map (b ≫ A.hom.app (op (SimplexCategory.mk 0))) := by
      refine Eq.trans ?_ (yoneda.map_comp _ _).symm
      exact congrArg (fun t => yoneda.map b ≫ t) (Category.comp_id _)
    let x : yoneda.obj T ⟶ pullback ε ε := pullback.lift (yoneda.map a) (yoneda.map a')
      ((hε a).trans ((congrArg yoneda.map ha).trans (hε a').symm))
    refine ⟨_, hA.one.imageSieve_mem (U := T) (yonedaEquiv x), fun T' f hf => ?_⟩
    obtain ⟨t, ht⟩ := hf
    have hx : (pullback ε ε).map f.op (yonedaEquiv x) = x.app (op T') f := map_yonedaEquiv x f
    have ht' : (SimplicialObject.Augmented.edgesToFiberProduct K).app (op T') t =
        x.app (op T') f := ht.trans hx
    refine ⟨t, ?_, ?_⟩
    · have h1 := congrArg ((pullback.fst ε ε).app (op T')) ht'
      have e1 : SimplicialObject.Augmented.edgesToFiberProduct K ≫ pullback.fst ε ε =
        K.left.δ 0 := pullback.lift_fst _ _ _
      have e2 : x ≫ pullback.fst ε ε = yoneda.map a := pullback.lift_fst _ _ _
      exact (congrArg (fun k => k.app (op T') t) e1).symm.trans
        (h1.trans (congrArg (fun k => k.app (op T') f) e2))
    · have h1 := congrArg ((pullback.snd ε ε).app (op T')) ht'
      have e1 : SimplicialObject.Augmented.edgesToFiberProduct K ≫ pullback.snd ε ε =
        K.left.δ 1 := pullback.lift_snd _ _ _
      have e2 : x ≫ pullback.snd ε ε = yoneda.map a' := pullback.lift_snd _ _ _
      exact (congrArg (fun k => k.app (op T') t) e1).symm.trans
        (h1.trans (congrArg (fun k => k.app (op T') f) e2))
  · exact fun i hi =>
      SimplicialObject.Augmented.isZero_sheafHomology_of_isLocallySurjective_matchingMaps J (yonedaAug A) hA.zero hA.one hA.matching i hi

end Cech

end CategoryTheory.CohomologicalDescent
