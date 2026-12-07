/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.StrictLocalizationDepthGeneral

/-!
# SGA 2, XIV.1.7: the étale depth of a complex at a point, on the strict localization

Let `X` be a locally noetherian scheme, `x` a point and `K` a complex of abelian étale sheaves with degrees
bounded below. SGA defines the étale depth of `K` at `x` on the strict localization `X̄` at a geometric
point over `x`. `EtaleDepthComplexesPointwise` uses the stalk of `K → Rv_* v^* K`, where `v` is the inclusion
of the complement of the closure of `x`. The two definitions agree:

* `hasEtaleDepthComplexAt_iff_strictLocalization`.

The points of `X̄` outside the inverse image of this complement all lie over `x`
(`strictHenselizationToBase_eq_of_notMem`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}}

/-- A point of the strict localization at a geometric point over `x` that is not over the complement of the
closure of `x` lies over `x`. -/
theorem strictHenselizationToBase_eq_of_notMem (B : BigEtaleSite.{u}) (hX : B.Contains X)
    (ξ : GeometricPoint X) (z : strictHenselization B X hX ξ)
    (hz : z ∉ strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure (geomPoint ξ)) :
    strictHenselizationToBase B X hX ξ z = geomPoint ξ := by
  have h₁ := strictHenselizationToBase_specializes B hX ξ z
  have h₂ : geomPoint ξ ⤳ strictHenselizationToBase B X hX ξ z :=
    specializes_iff_mem_closure.2 (not_not.1 hz)
  exact (h₁.antisymm h₂).eq

/-- The image of a geometric point. -/
def mapGeometricPoint {W : Scheme.{u}} (η : GeometricPoint W) (f : W ⟶ X) : GeometricPoint X :=
  { residueField := η.residueField, hom := η.hom ≫ f }

theorem geomPoint_mapGeometricPoint {W : Scheme.{u}} (η : GeometricPoint W) (f : W ⟶ X) :
    geomPoint (mapGeometricPoint η f) = f (geomPoint η) :=
  Scheme.Hom.comp_apply η.hom f _

/-- The stalk of an inverse image is the stalk at the image of the geometric point. -/
theorem isZero_stalk_inverseImage_iff {W : Scheme.{u}} (f : W ⟶ X) (η : GeometricPoint W)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsZero ((Scheme.etaleStalkAb η).obj ((etaleAbelianInverseImage.{u, 0} f).obj G)) ↔
      IsZero ((Scheme.etaleStalkAb (mapGeometricPoint η f)).obj G) := by
  let e : (smallEtaleStalkAb η.hom).obj ((etaleAbelianInverseImage.{u, 0} f).obj G) ≅
      (smallEtaleStalkAb (η.hom ≫ f)).obj G :=
    (smallEtaleStalkAb η.hom).mapIso ((smallEtalePullbackAbIsoInverseImage f).symm.app G) ≪≫
      (smallEtaleStalkPullbackAbIso f η.hom).app G
  exact e.isZero_iff

/-- The same for the cohomology sheaves of a complex. -/
theorem isZero_stalk_homology_inverseImage_iff {W : Scheme.{u}} (f : W ⟶ X) (η : GeometricPoint W)
    (C : EtaleDerived X) (i : ℤ) :
    IsZero ((Scheme.etaleStalkAb η).obj ((DerivedCategory.homologyFunctor _ i).obj
      ((etaleAbelianDerivedInverseImage.{u, 0} f).obj C))) ↔
      IsZero ((Scheme.etaleStalkAb (mapGeometricPoint η f)).obj
        ((DerivedCategory.homologyFunctor _ i).obj C)) := by
  rw [← isZero_stalk_inverseImage_iff f η]
  exact ((Scheme.etaleStalkAb η).mapIso
    ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} f) i).app C)).isZero_iff

/-- The strict localization at `ξ`: the stalk at `ξ` of the lowest cohomology sheaf of `C` is zero if the
inverse image of `C` is in degrees `≥ m` and has no maps from `ℤ[-m]`. -/
theorem isZero_stalk_of_subsingleton_hom_of_isGE (B : BigEtaleSite.{u}) (hX : B.Contains X)
    (ξ : GeometricPoint X) {C : EtaleDerived X} {m : ℤ}
    (hD : ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj C).IsGE m)
    (h : Subsingleton (etaleConstantIntegers.{u, 0} (strictHenselization B X hX ξ) m ⟶
      (etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj C)) :
    IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ m).obj C)) := by
  let f := strictHenselizationToBase B X hX ξ
  let G := (DerivedCategory.homologyFunctor _ m).obj C
  let D := (etaleAbelianDerivedInverseImage.{u, 0} f).obj C
  have hD' : D.IsGE m := hD
  have hsec : Subsingleton (((DerivedCategory.homologyFunctor _ m).obj D).obj.obj
      (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ))))) :=
    (homEquivSectionsOfIsGE D m).symm.injective.subsingleton
  refine isZero_stalk_of_subsingleton_sections B hX ξ G ?_
  let i : (DerivedCategory.homologyFunctor _ m).obj D ≅ (smallEtalePullbackAb f).obj G :=
    (Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} f) m).app C ≪≫
      (smallEtalePullbackAbIsoInverseImage f).symm.app G
  have i' := ((sheafToPresheaf _ _).mapIso i).app
    (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ))))
  have h₁ := AddCommGrpCat.isZero_of_subsingleton (((DerivedCategory.homologyFunctor _ m).obj D).obj.obj
    (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ)))))
  exact AddCommGrpCat.isZero_iff_subsingleton.1 (h₁.of_iso i'.symm)

/-- Let `C` be the cone of `K → Rv_* v^* K`. If the stalks of `C` at all geometric points over `x` are in
degrees `≥ m`, so is the inverse image of `C` on the strict localization. -/
theorem isGE_inverseImage_of_stalks (B : BigEtaleSite.{u}) (hX : B.Contains X) (ξ : GeometricPoint X)
    {K C : EtaleDerived X} {v : (openDerived (complClosure (geomPoint ξ))).obj K ⟶ C} {w : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit (complClosure (geomPoint ξ)) K) v w ∈ distTriang (EtaleDerived X)) (m : ℤ)
    (h : ∀ ξ' : GeometricPoint X, geomPoint ξ' = geomPoint ξ → ∀ i < m,
      IsZero ((Scheme.etaleStalkAb ξ').obj ((DerivedCategory.homologyFunctor _ i).obj C))) :
    ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj C).IsGE m := by
  let f := strictHenselizationToBase B X hX ξ
  rw [DerivedCategory.isGE_iff]
  intro i hi
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun η ↦ ?_
  refine (isZero_stalk_homology_inverseImage_iff f η C i).2 ?_
  by_cases hη : geomPoint η ∈ f ⁻¹ᵁ complClosure (geomPoint ξ)
  · refine isZero_stalk_cone_of_mem hT i _ ?_
    rw [geomPoint_mapGeometricPoint]
    exact hη
  · refine h _ ?_ i hi
    rw [geomPoint_mapGeometricPoint]
    exact strictHenselizationToBase_eq_of_notMem B hX ξ _ hη

/-- **XIV.1.7**, complexes: let `X` be locally noetherian, and `K` a complex with degrees bounded below. The
étale depth of `K` at `x` is `≥ n` if and only if, for every geometric point over `x`, with strict
localization `X̄`, the restriction from `X̄` to the part over the complement of the closure of `x` is
bijective on `H^p` for `p < n - 1` and injective for `p = n - 1`.

SGA writes `X̄ - x̄` for this part of `X̄`. The points outside of it are the points over `x`. -/
theorem hasEtaleDepthComplexAt_iff_strictLocalization [IsLocallyNoetherian X] (B : BigEtaleSite.{u})
    (hX : B.Contains X) {K : EtaleDerived X} {a : ℤ} (hK : K.IsGE a) (x : X) {n : ℤ} :
    HasEtaleDepthComplexAt K x n ↔ ∀ ξ : GeometricPoint X, geomPoint ξ = x → ∀ p : ℤ,
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure x).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure x).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit (complClosure x) K)
  have hC : C.IsGE (a - 1) := hasEtaleDepthComplex_of_isGE hK v w hT
  have hstalk : HasEtaleDepthComplexAt K x n ↔ ∀ ξ : GeometricPoint X, geomPoint ξ = x → ∀ i < n - 1,
      IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ i).obj C)) := by
    refine forall_congr' fun ξ ↦ forall_congr' fun _ ↦ ?_
    rw [← isGE_derivedStalk_iff]
    exact ⟨fun h ↦ h _ _ ((derivedStalk ξ).map_distinguished _ hT),
      fun h ↦ isCoconnected_of_distTriang ((derivedStalk ξ).map_distinguished _ hT) h⟩
  rw [hstalk]
  constructor
  · intro h ξ hξ p
    subst hξ
    obtain ⟨v', w', hT'⟩ := exists_distTriang_of_commutes
      (commutesWithOpenDirectImage_of_strictHenselization_of_isGE B hX ξ hK) hT
    have hD := isGE_inverseImage_of_stalks B hX ξ hT (n - 1) h
    have hdep : HasEtaleDepthComplex
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure (geomPoint ξ))
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K) n :=
      isCoconnected_of_distTriang hT' hD
    exact ⟨(hdep.restriction_top p).1, fun hp ↦ (hdep.restriction_top p).2 hp.le⟩
  · intro h
    -- induction on the degree
    have key : ∀ k : ℕ, a - 1 + k ≤ n - 1 → ∀ ξ : GeometricPoint X, geomPoint ξ = x → ∀ i < a - 1 + k,
        IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ i).obj C)) := by
      intro k
      induction k with
      | zero =>
        intro _ ξ _ i hi
        exact (Scheme.etaleStalkAb ξ).map_isZero
          (DerivedCategory.isZero_of_isGE C (a - 1) i (by simpa using hi))
      | succ k ih =>
        intro hk ξ hξ i hi
        have hk' : a - 1 + (k : ℤ) < n - 1 := by push_cast at hk; lia
        rcases lt_or_eq_of_le (show i ≤ a - 1 + k by push_cast at hi; lia) with hi' | rfl
        · exact ih hk'.le ξ hξ i hi'
        · subst hξ
          have hD := isGE_inverseImage_of_stalks B hX ξ hT (a - 1 + k) (ih hk'.le)
          obtain ⟨v', w', hT'⟩ := exists_distTriang_of_commutes
            (commutesWithOpenDirectImage_of_strictHenselization_of_isGE B hX ξ hK) hT
          have hinj : Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
              (strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure (geomPoint ξ)).ι (a - 1 + k + 1)
              ((etaleAbelianDerivedInverseImage.{u, 0}
                (strictHenselizationToBase B X hX ξ)).obj K)) := by
            rcases lt_or_eq_of_le (Int.add_one_le_of_lt hk') with h1 | h1
            · exact ((h ξ rfl (a - 1 + k + 1)).1 h1).1
            · exact (h ξ rfl (a - 1 + k + 1)).2 h1
          exact isZero_stalk_of_subsingleton_hom_of_isGE B hX ξ hD
            ⟨fun y z ↦ (eq_zero_of_restriction hT' _ ((h ξ rfl _).1 hk').2 hinj y).trans
              (eq_zero_of_restriction hT' _ ((h ξ rfl _).1 hk').2 hinj z).symm⟩
    intro ξ hξ i hi
    rcases lt_or_ge i (a - 1) with hia | hia
    · exact (Scheme.etaleStalkAb ξ).map_isZero (DerivedCategory.isZero_of_isGE C (a - 1) i hia)
    · exact key (i - (a - 1) + 1).toNat (by lia) ξ hξ i (by lia)

end SGA.SGA2.ExposeXIV
