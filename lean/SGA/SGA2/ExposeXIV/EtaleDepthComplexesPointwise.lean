/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthComplexes
import SGA.Foundations.Etale.BigEtaleSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DerivedPushforwardStalkStrictHenselization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SupportedSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange

/-!
# SGA 2, XIV.1.8: étale depth of complexes, point by point

Let `X` be a locally noetherian scheme, `U` an open subset with complement `Y`, and `K` a complex of abelian
étale sheaves on `X`, with degrees bounded below.

* `isZero_stalk_homology_directImage`: let `v : V ⟶ X` be quasi-compact and quasi-separated and `M` a complex on
  `V` in degrees `≥ m`. If the stalks of `H^m(M)` are zero at the points of `V` whose images specialize to `x`,
  then the stalks of `R^p v_* M` at `x` are zero for `p ≤ m`.
* `HasEtaleDepthComplexAt`: étale depth `≥ n` at a point.
* `hasEtaleDepthComplex_iff_forall_at` (XIV.1.8): the étale `Y`-depth is the infimum of the étale depths at the
  points of `Y`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### Stalks of derived direct images -/

section Stalks

/-- The point of `X` under a geometric point. -/
def geomPoint {X : Scheme.{u}} (ξ : GeometricPoint X) : X :=
  ξ.hom (IsLocalRing.closedPoint ξ.residueField)

theorem isGE_derivedGlobalSections (X : Scheme.{u}) (K : EtaleDerived X) (a : ℤ) (hK : K.IsGE a) :
    ((smallEtaleDerivedGlobalSections X).obj K).IsGE a := by
  let K' : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := ⟨K, ⟨a, hK⟩⟩
  have hK' : K'.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff K' a).mp hK
  obtain ⟨e⟩ := Stacks.Perfect.CechAugmentation.nonempty_obj_iso_rightDerivedFunctorPlus
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}) (smallEtaleDerivedGlobalSections X)
    (smallEtaleDerivedGlobalSectionsUnit X)
    (Stacks.Perfect.CechAugmentation.isIso_app_quotient_obj_of_isKInjective _ _ _
      Stacks.DerivedFunctor.exists_quasiIso_isKInjective) K' a hK
  have hR : DerivedCategory.TStructure.t.IsGE
      ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerivedFunctorPlus.obj K').obj a :=
    (DerivedCategory.Plus.isGE_ι_obj_iff _ a).mpr (Functor.isGE_rightDerivedFunctorPlus_obj _ K' a)
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a

/-- The points of the strict henselization go to generizations of the point. -/
theorem strictHenselizationToBase_specializes {X : Scheme.{u}} (B : BigEtaleSite.{u}) (hS : B.Contains X)
    (ξ : GeometricPoint X) (z : strictHenselization B X hS ξ) :
    strictHenselizationToBase B X hS ξ z ⤳ geomPoint ξ := by
  have h₂ : strictHenselizationToBase B X hS ξ z ∈
      Set.range (X.fromSpecStalk (ξ.hom (IsLocalRing.closedPoint ξ.residueField))) := by
    rw [strictHenselizationToBase, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at h₂
  exact h₂

/-- If the lowest cohomology sheaf of `M` has no stalks at the points of `V` whose images specialize to `x`, the
derived direct image has no stalks at `x` in degrees `≤ m`. -/
theorem isZero_stalk_homology_directImage_aux (B : BigEtaleSite.{u}) {X V : Scheme.{u}} (hS : B.Contains X)
    (v : V ⟶ X) [QuasiCompact v] [QuasiSeparated v] (ξ : GeometricPoint X) (M : EtaleDerived V) (m : ℤ) (hM : M.IsGE m)
    (hs : ∀ η : GeometricPoint V, v (geomPoint η) ⤳ geomPoint ξ →
      IsZero ((Scheme.etaleStalkAb η).obj ((DerivedCategory.homologyFunctor _ m).obj M)))
    (p : ℤ) (hp : p ≤ m) : IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ p).obj
      ((etaleAbelianDerivedDirectImage.{u, 0} v).obj M))) := by
  let q := strictHenselizationBaseChangeToSource B hS v ξ
  let N := (smallEtaleDerivedPullbackAb q).obj M
  let e (i : ℤ) : (DerivedCategory.homologyFunctor _ i).obj N ≅
      (smallEtalePullbackAb q).obj ((DerivedCategory.homologyFunctor _ i).obj M) :=
    (Functor.mapDerivedCategoryHomologyFunctorIso (smallEtalePullbackAb q) i).app M
  -- the inverse image on the base change to the strict henselization is in degrees `≥ m + 1`
  have hN : N.IsGE (m + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    refine IsZero.of_iso ?_ (e i)
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hi) with hi' | rfl
    · exact (smallEtalePullbackAb q).map_isZero (DerivedCategory.isZero_of_isGE M m i hi')
    · refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun η ↦ ?_
      let η' : GeometricPoint V := { residueField := η.residueField, hom := η.hom ≫ q }
      have hη : v (geomPoint η') ⤳ geomPoint ξ := by
        have h₁ : v (geomPoint η') = strictHenselizationToBase B X hS ξ
            (pullback.snd v (strictHenselizationToBase B X hS ξ) (geomPoint η)) := by
          have h₂ : q ≫ v = pullback.snd v (strictHenselizationToBase B X hS ξ) ≫
            strictHenselizationToBase B X hS ξ := pullback.condition
          have h₃ : v (q (geomPoint η)) = _ := (Scheme.Hom.comp_apply q v (geomPoint η)).symm.trans
            (congr($h₂ (geomPoint η)).trans (Scheme.Hom.comp_apply _ _ _))
          refine Eq.trans ?_ h₃
          exact congrArg v (Scheme.Hom.comp_apply η.hom q _)
        rw [h₁]
        exact strictHenselizationToBase_specializes B hS ξ _
      exact (hs η' hη).of_iso ((smallEtaleStalkPullbackAbIso q η.hom).app _)
  have h₁ := isGE_derivedGlobalSections _ N (m + 1) hN
  have hM' : DerivedCategory.IsGE M m := hM
  exact (DerivedCategory.isZero_of_isGE _ (m + 1) p (by lia)).of_iso
    (stalkDerivedPushforwardHomologyIsoStrictHenselization B hS v ξ M m p)

/-- If the lowest cohomology sheaf of `M` has no stalks at the points of `V` whose images specialize to `x`, the
derived direct image has no stalks at `x` in degrees `≤ m`. -/
theorem isZero_stalk_homology_directImage {X V : Scheme.{u}} (v : V ⟶ X) [QuasiCompact v] [QuasiSeparated v]
    (ξ : GeometricPoint X) (M : EtaleDerived V) (m : ℤ) (hM : M.IsGE m)
    (hs : ∀ η : GeometricPoint V, v (geomPoint η) ⤳ geomPoint ξ →
      IsZero ((Scheme.etaleStalkAb η).obj ((DerivedCategory.homologyFunctor _ m).obj M)))
    (p : ℤ) (hp : p ≤ m) : IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ p).obj
      ((etaleAbelianDerivedDirectImage.{u, 0} v).obj M))) :=
  isZero_stalk_homology_directImage_aux (BigEtaleSite.containing X) (BigEtaleSite.contains_containing _) v ξ M m
    hM hs p hp

end Stalks

/-! ### Factoring the unit, with its cone -/

section Factor

theorem distTriang_of_iso {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A B A' B' C : D} {f : A ⟶ B} {g : B ⟶ C}
    {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang D) {f' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B')
    (w : f ≫ b.hom = a.hom ≫ f') :
    Triangle.mk f' (b.inv ≫ g) (h ≫ a.hom⟦(1 : ℤ)⟧') ∈ distTriang D := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ a.symm b.symm (Iso.refl C) ?_ ?_ ?_)
  · change f' ≫ b.inv = a.inv ≫ f
    rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]
  · change (b.inv ≫ g) ≫ 𝟙 C = b.inv ≫ g
    rw [Category.comp_id]
  · change (h ≫ a.hom⟦(1 : ℤ)⟧') ≫ a.inv⟦(1 : ℤ)⟧' = 𝟙 C ≫ h
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

variable {X : Scheme.{u}} {U V : X.Opens}

/-- For `U ≤ V`, the unit for `U` is the unit for `V` followed by a morphism whose cone is `Rv_* v^* C`, where `C`
is the cone of the unit for `U` and `v : V ⟶ X`. -/
theorem exists_openUnit_fac_cone (hUV : U ≤ V) (K : EtaleDerived X) {C : EtaleDerived X}
    {g : (openDerived U).obj K ⟶ C} {h : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk (openUnit U K) g h ∈ distTriang _) :
    ∃ (κ : (openDerived V).obj K ⟶ (openDerived U).obj K) (g' : (openDerived U).obj K ⟶ (openDerived V).obj C)
      (h' : (openDerived V).obj C ⟶ ((openDerived V).obj K)⟦(1 : ℤ)⟧), openUnit V K ≫ κ = openUnit U K ∧
        Triangle.mk κ g' h' ∈ distTriang _ := by
  let π : U.toScheme ⟶ V.toScheme := X.homOfLE hUV
  have hc : U.ι = π ≫ V.ι := (X.homOfLE_ι hUV).symm
  let κ := (etaleAbelianDerivedUnitCompMap.{u, 0} π V.ι U.ι hc).app K
  have sq : IsPullback (𝟙 U.toScheme) π U.ι V.ι := by
    refine IsOpenImmersion.isPullback (𝟙 U.toScheme) π U.ι V.ι ?_ ?_
    · rw [← hc, Category.id_comp]
    · rw [Scheme.opensRange_homOfLE, Scheme.Opens.opensRange_ι]
  obtain ⟨e, he⟩ := exists_iso_unit_of_isPullback K U.ι V.ι (𝟙 U.toScheme) π sq
  have hT₁ := (etaleAbelianDerivedInverseImage.{u, 0} V.ι).map_distinguished _ hT
  have hT₂ := distTriang_of_iso (f' := (etaleAbelianDerivedAdjunction.{u, 0} π).unit.app
    ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K)) hT₁ (Iso.refl _) e
      (by rw [Iso.refl_hom]; exact he.trans (Category.id_comp _).symm)
  have hT₃ := (etaleAbelianDerivedDirectImage.{u, 0} V.ι).map_distinguished _ hT₂
  let e₂ := (etaleAbelianDerivedDirectImage.{u, 0} V.ι).mapIso
      ((etaleAbelianDerivedDirectImage.{u, 0} π).mapIso
        ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} π V.ι U.ι hc).symm.app K)) ≪≫
    (etaleAbelianDerivedDirectImageCompIso'.{u, 0} π V.ι U.ι hc).symm.app
      ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K)
  have hT₄ := distTriang_of_iso (f' := κ) hT₃ (Iso.refl _) e₂ (by
    rw [Iso.refl_hom]
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact (etaleAbelianDerivedUnitCompMap_app.{u, 0} π V.ι U.ι hc K).symm)
  exact ⟨κ, _, _, etaleAbelianDerivedAdjunction_unit_app_comp_unitCompMap.{u, 0} π V.ι U.ι hc K, hT₄⟩

end Factor

/-! ### Depth at a point -/

section Point

variable {X : Scheme.{u}}

/-- The complement of the closure of a point. -/
def complClosure (x : X) : X.Opens := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩

theorem notMem_complClosure (x : X) : x ∉ complClosure x := fun h ↦ h (subset_closure rfl)

theorem le_complClosure {U : X.Opens} {x : X} (hx : x ∉ U) : U ≤ complClosure x := by
  intro z hz hc
  exact hx ((specializes_iff_mem_closure.2 hc).mem_open U.isOpen hz)

/-- Stalks of complexes. -/
abbrev derivedStalk (ξ : GeometricPoint X) : EtaleDerived X ⥤ DerivedCategory AddCommGrpCat.{u + 1} :=
  (Scheme.etaleStalkAb ξ).mapDerivedCategory

theorem isGE_derivedStalk_iff (ξ : GeometricPoint X) (K : EtaleDerived X) (m : ℤ) :
    ((derivedStalk ξ).obj K).IsGE m ↔ ∀ i < m, IsZero ((Scheme.etaleStalkAb ξ).obj
      ((DerivedCategory.homologyFunctor _ i).obj K)) := by
  rw [DerivedCategory.isGE_iff]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  let e := (Functor.mapDerivedCategoryHomologyFunctorIso (Scheme.etaleStalkAb ξ) i).app K
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- A complex with all its stalks in degrees `≥ m` is in degrees `≥ m`. -/
theorem isGE_iff_forall_derivedStalk (K : EtaleDerived X) (m : ℤ) :
    K.IsGE m ↔ ∀ ξ : GeometricPoint X, ((derivedStalk ξ).obj K).IsGE m := by
  simp only [isGE_derivedStalk_iff]
  rw [DerivedCategory.isGE_iff]
  refine ⟨fun h ξ i hi ↦ (Scheme.etaleStalkAb ξ).map_isZero (h i hi), fun h i hi ↦ ?_⟩
  exact isZero_of_forall_isZero_smallEtaleStalkAb _ fun ξ ↦ h ξ i hi

theorem isCoconnected_derivedStalk (ξ : GeometricPoint X) {A B : EtaleDerived X} {u : A ⟶ B} {m : ℤ}
    (h : IsCoconnected DerivedCategory.TStructure.t u m) :
    IsCoconnected DerivedCategory.TStructure.t ((derivedStalk ξ).map u) m := by
  obtain ⟨C, v, w, hT, hC⟩ := (isCoconnected_iff_exists u m).1 h
  exact isCoconnected_of_distTriang ((derivedStalk ξ).map_distinguished _ hT)
    ((isGE_iff_forall_derivedStalk C m).1 hC ξ)

/-- **XIV.1.7**, complexes: étale depth `≥ n` at the point `x`. For every geometric point `x̄` over `x`, the stalk at
`x̄` of `K → Rv_* v^* K` has a cone in degrees `≥ n - 1`, where `v` is the inclusion of the complement of the closure
of `x`. If `X` is locally noetherian this stalk is `RΓ(X̄, K̄) → RΓ(X̄ - x̄, K̄)`, for the strict localization `X̄` at
`x̄` (Stacks 03Q9), so this is SGA's definition on `X̄`. The identification is not formalized here. -/
def HasEtaleDepthComplexAt (K : EtaleDerived X) (x : X) (n : ℤ) : Prop :=
  ∀ ξ : GeometricPoint X, geomPoint ξ = x → IsCoconnected DerivedCategory.TStructure.t
    ((derivedStalk ξ).map (openUnit (complClosure x) K)) (n - 1)

variable {U : X.Opens} {K : EtaleDerived X}

/-- **XIV.1.8.1**, complexes: étale depth along a closed set gives étale depth at its points. -/
theorem HasEtaleDepthComplex.at {n : ℤ} (h : HasEtaleDepthComplex U K n) {y : X} (hy : y ∉ U) :
    HasEtaleDepthComplexAt K y n := fun ξ _ ↦
  isCoconnected_derivedStalk ξ (h.of_le (le_complClosure hy))

/-- In a locally noetherian scheme, every nonempty set of points has a point that is not a specialization of another
point of the set. -/
theorem exists_minimal_generization [IsLocallyNoetherian X] {E : Set X} (hE : E.Nonempty) :
    ∃ x ∈ E, ∀ x' ∈ E, x' ⤳ x → x' = x := by
  let d (x : X) : ℕ∞ := Order.coheight x
  obtain ⟨x, hx, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ∞)) (d '' E) (hE.image d) |>.imp
    fun _ h ↦ h
  obtain ⟨x, hxE, rfl⟩ := hx
  refine ⟨x, hxE, fun x' hx' hs ↦ ?_⟩
  by_contra hne
  have hlt : x < x' := by
    refine lt_iff_le_not_ge.2 ⟨hs, fun h ↦ hne ?_⟩
    exact (hs.antisymm h).eq
  have hfin : Order.coheight x' < ⊤ := by
    have h₁ := ringKrullDim_stalk_eq_coheight x'
    have h₂ : ringKrullDim (X.presheaf.stalk x') < ⊤ := ringKrullDim_lt_top
    rw [h₁] at h₂
    exact WithBot.coe_lt_coe.1 h₂
  exact hmin (d x') ⟨x', hx', rfl⟩ (Order.coheight_strictAnti hlt hfin)

/-- The step of the induction in XIV.1.8. -/
theorem HasEtaleDepthComplex.succ_of_at [IsLocallyNoetherian X] {k : ℤ} (h : HasEtaleDepthComplex U K k)
    (hat : ∀ y, y ∉ U → HasEtaleDepthComplexAt K y (k + 1)) : HasEtaleDepthComplex U K (k + 1) := by
  obtain ⟨C, g, w, hT, hC⟩ := (isCoconnected_iff_exists _ _).1 h
  have hC' : C.IsGE (k - 1) := hC
  refine isCoconnected_of_distTriang hT ?_
  change C.IsGE (k + 1 - 1)
  rw [add_sub_cancel_right]
  -- the points at which the lowest cohomology sheaf of `C` has a stalk
  let G := (DerivedCategory.homologyFunctor _ (k - 1)).obj C
  let E : Set X := {x | ∃ ξ : GeometricPoint X, geomPoint ξ = x ∧ ¬ IsZero ((Scheme.etaleStalkAb ξ).obj G)}
  suffices hE : ¬ E.Nonempty by
    refine (isGE_iff_forall_derivedStalk C k).2 fun ξ ↦ (isGE_derivedStalk_iff ξ C k).2 fun i hi ↦ ?_
    rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hi) with hi' | rfl
    · exact (Scheme.etaleStalkAb ξ).map_isZero (DerivedCategory.isZero_of_isGE C (k - 1) i hi')
    · by_contra hne
      exact hE ⟨_, ξ, rfl, hne⟩
  intro hE
  obtain ⟨x, ⟨ξ, hξ, hne⟩, hmin⟩ := exists_minimal_generization hE
  -- the point is not in `U`
  have hxU : x ∉ U := by
    intro hx
    obtain ⟨s', hs'⟩ := exists_lift_opens_of_closedPoint_mem U ξ.hom (by
      change geomPoint ξ ∈ (U : Set X)
      rw [hξ]
      exact hx)
    have h₁ : IsZero ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj C) := by
      have hT₁ := (etaleAbelianDerivedInverseImage.{u, 0} U.ι).map_distinguished _ hT
      have h₂ : IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map (openUnit U K)) := isIso_map_openUnit K
      exact (Triangle.isZero₃_iff_isIso₁ _ hT₁).2 h₂
    have h₂ : IsZero ((etaleAbelianInverseImage.{u, 0} U.ι).obj G) :=
      ((DerivedCategory.homologyFunctor _ (k - 1)).map_isZero h₁).of_iso
        ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} U.ι) (k - 1)).symm.app C)
    have h₃ : IsZero ((smallEtalePullbackAb U.ι).obj G) :=
      h₂.of_iso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb U.ι).symm.app G)
    have h₄ : IsZero ((smallEtaleStalkAb (s' ≫ U.ι)).obj G) :=
      ((smallEtaleStalkAb s').map_isZero h₃).of_iso ((smallEtaleStalkPullbackAbIso U.ι s').symm.app G)
    rw [hs'] at h₄
    exact hne h₄
  -- compare with the complement of the closure of the point
  obtain ⟨κ, g', h', hκ, hT'⟩ := exists_openUnit_fac_cone (le_complClosure hxU) K hT
  let v := (complClosure x).ι
  let M := (etaleAbelianDerivedInverseImage.{u, 0} v).obj C
  have hM : M.IsGE (k - 1) := isGE_derivedInverseImage v C _ hC'
  have hMs : ∀ η : GeometricPoint (complClosure x).toScheme, v (geomPoint η) ⤳ geomPoint ξ →
      IsZero ((Scheme.etaleStalkAb η).obj ((DerivedCategory.homologyFunctor _ (k - 1)).obj M)) := by
    intro η hη
    let η' : GeometricPoint X := { residueField := η.residueField, hom := η.hom ≫ v }
    have hη' : geomPoint η' = v (geomPoint η) := Scheme.Hom.comp_apply η.hom v _
    have h₁ : IsZero ((smallEtaleStalkAb η'.hom).obj G) := by
      by_contra h₂
      have hη₂ : geomPoint η' ⤳ x := hξ ▸ (hη'.symm ▸ hη : geomPoint η' ⤳ geomPoint ξ)
      have h₃ := hmin (geomPoint η') ⟨η', rfl, h₂⟩ hη₂
      have h₄ : geomPoint η' ∈ complClosure x := hη'.symm ▸ (geomPoint η).2
      exact notMem_complClosure x (h₃ ▸ h₄)
    have h₂ : IsZero ((smallEtaleStalkAb η.hom).obj ((smallEtalePullbackAb v).obj G)) :=
      h₁.of_iso ((smallEtaleStalkPullbackAbIso v η.hom).app G)
    have h₃ : IsZero ((Scheme.etaleStalkAb η).obj ((etaleAbelianInverseImage.{u, 0} v).obj G)) :=
      h₂.of_iso ((Scheme.etaleStalkAb η).mapIso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb v).app G))
    exact h₃.of_iso ((Scheme.etaleStalkAb η).mapIso
      ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} v) (k - 1)).app C))
  have hκξ : IsCoconnected DerivedCategory.TStructure.t ((derivedStalk ξ).map κ) k := by
    refine isCoconnected_of_distTriang ((derivedStalk ξ).map_distinguished _ hT') ?_
    refine (isGE_derivedStalk_iff ξ _ k).2 fun i hi ↦ ?_
    exact isZero_stalk_homology_directImage v ξ M (k - 1) hM hMs i (Int.le_sub_one_of_lt hi)
  have hV := hat x hxU ξ hξ
  rw [add_sub_cancel_right] at hV
  have hU := hV.comp hκξ
  rw [← CategoryTheory.Functor.map_comp, hκ] at hU
  have hCξ : ((derivedStalk ξ).obj C).IsGE k := hU _ _ ((derivedStalk ξ).map_distinguished _ hT)
  exact hne ((isGE_derivedStalk_iff ξ C k).1 hCξ (k - 1) (by lia))

/-- **XIV.1.8**, complexes with degrees bounded below, on a locally noetherian scheme: `K` has étale depth `≥ n`
along the complement of `U` if and only if it has étale depth `≥ n` at each of its points. (SGA supposes only that
`U` is retrocompact.) -/
theorem hasEtaleDepthComplex_iff_forall_at [IsLocallyNoetherian X] {a : ℤ} (hK : K.IsGE a) (n : ℤ) :
    HasEtaleDepthComplex U K n ↔ ∀ y, y ∉ U → HasEtaleDepthComplexAt K y n := by
  refine ⟨fun h y hy ↦ h.at hy, fun hat ↦ ?_⟩
  rcases le_total n a with hna | hna
  · exact (hasEtaleDepthComplex_of_isGE hK).of_ge hna
  · obtain ⟨j, rfl⟩ := Int.le.dest hna
    have key : ∀ i : ℕ, i ≤ j → HasEtaleDepthComplex U K (a + i) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.cast_zero, add_zero]
        exact hasEtaleDepthComplex_of_isGE hK
      | succ i ih =>
        intro hi
        have h₁ := (ih (by lia)).succ_of_at (fun y hy ξ hξ ↦ (hat y hy ξ hξ).of_le (by lia))
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact h₁
    exact key j le_rfl

end Point

end SGA.SGA2.ExposeXIV
