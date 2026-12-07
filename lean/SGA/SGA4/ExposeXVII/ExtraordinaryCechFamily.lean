/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.ExtraordinaryCech

/-!
# SGA 4, Exposé XVII, 6.2.9 in low degrees, for a family

Let `u_i : Z_i → Y` be étale maps that cover `Y`, and `Z_{ij} = Z_i ×_Y Z_j`. For a sheaf `F` on `Y`, the sequence
`⊕ u_{ij!} u_{ij}^* F → ⊕ u_{i!} u_i^* F → F → 0` is exact (`exact_familyDifference_familyCounit`). This is the form
used in XVIII 2.2. The family may be infinite.

The proof: use the simplicial sheaf of `ExtraordinaryCech` for the presheaf `∐_i Hom(-, Z_i)`.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial AlgebraicTopology Stacks.EtaleCohomology
open AlgebraicGeometry.Scheme.Etale

namespace SGA.SGA4.ExposeXVII

section Abstract

variable {C : Type*} [Category* C] [Abelian C] (X : SimplicialObject.Augmented C)

/-- The two faces `X₁ ⇉ X₀` have the same composite with the augmentation. -/
theorem δ_sub_δ_comp_augmentation :
    (X.left.δ (0 : Fin 2) - X.left.δ (1 : Fin 2)) ≫ X.hom.app (op ⦋0⦌) = 0 := by
  have h : ∀ i : Fin 2, X.left.δ i ≫ X.hom.app (op ⦋0⦌) = X.hom.app (op ⦋1⦌) := fun i =>
    (X.hom.naturality (SimplexCategory.δ i).op).trans (Category.comp_id _)
  rw [Preadditive.sub_comp, h, h, sub_self]

/-- If an augmented simplicial object is a resolution, then `X₁ → X₀ → X₋₁ → 0` is exact, where the first
map is the difference of the two faces. -/
theorem exact_of_quasiIso_ε (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) :
    (ShortComplex.mk _ _ (δ_sub_δ_comp_augmentation X)).Exact ∧ Epi (X.hom.app (op ⦋0⦌)) := by
  have h1 : QuasiIsoAt (AlternatingFaceMapComplex.ε.app X) 0 := h.quasiIsoAt 0
  have hg : ((alternatingFaceMapComplex C).obj X.left).d 0 0 = 0 :=
    HomologicalComplex.shape _ 0 0 (show ¬ (0 + 1 = 0) by omega)
  rw [ChainComplex.quasiIsoAt₀_iff] at h1
  rw [ShortComplex.quasiIso_iff_of_zeros' _ hg rfl rfl] at h1
  obtain ⟨h2, h3⟩ := h1
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 X.right
  have hε : (AlternatingFaceMapComplex.ε.app X).f 0 = X.hom.app (op ⦋0⦌) ≫ i.inv := ε_app_f_zero X
  have h3' : Epi ((AlternatingFaceMapComplex.ε.app X).f 0) := h3
  have hε' : (AlternatingFaceMapComplex.ε.app X).f 0 ≫ i.hom = X.hom.app (op ⦋0⦌) := by
    rw [hε, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨?_, ?_⟩
  · refine (ShortComplex.exact_iff_of_iso ?_).1 h2
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) i ?_ ?_
    · refine (Category.id_comp _).trans ?_
      symm
      refine (Category.comp_id _).trans ?_
      show ((alternatingFaceMapComplex C).obj X.left).d 1 0 = _
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
      simp [sub_eq_add_neg]
    · exact (Category.id_comp _).trans hε'.symm
  · rw [← hε']
    exact epi_comp _ _

end Abstract

section PreservesColimits

universe t w w' v v' u₀ u'

/-- The functor `T ↦ (V ↦ ∐_{T(V)} F(V))` commutes with colimits. -/
instance copowerFunctor_preservesColimitsOfShape {D : Type u₀} [Category.{v} D] {A : Type u'}
    [Category.{v'} A] [HasCoproducts.{t} A] (F : D ⥤ A) (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (Type t)] : PreservesColimitsOfShape J (copowerFunctor.{t} F) := by
  refine preservesColimitsOfShape_of_evaluation _ _ fun V => ?_
  have h : (copowerFunctor.{t} F) ⋙ (evaluation D A).obj V ≅
      (evaluation D (Type t)).obj V ⋙ sigmaConst.obj (F.obj V) := Iso.refl _
  exact preservesColimitsOfShape_of_natIso h.symm

end PreservesColimits

/-- The map to `Y` of an étale `Y`-scheme. -/
abbrev structureMap {Y : Scheme.{u}} (Z : Y.Etale) : Z.left ⟶ Y := Z.hom

variable (Λ : Type r) [Ring Λ] {Y : Scheme.{u}} (F : EtaleModules.{u, r} Λ Y)

/-- The functor that sends an étale `Y`-scheme `Z`, with `w : Z → Y`, to `w_! w^* F`, described as the sheaf associated
to `V ↦ ∐_{V → Z} F(V)`. It is defined on all presheaves of sets. -/
noncomputable def copowerSheaf : (Y.Etaleᵒᵖ ⥤ Type u) ⥤ EtaleModules.{u, r} Λ Y :=
  copowerFunctor F.obj ⋙ presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)

/-- `copowerSheaf` commutes with colimits of presheaves of sets. -/
instance copowerSheaf_preservesColimitsOfShape (J : Type*) [Category* J] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J (copowerSheaf Λ F) :=
  inferInstanceAs (PreservesColimitsOfShape J (copowerFunctor F.obj ⋙
    presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)))

/-- For an étale `Y`-scheme `Z`, with `w : Z → Y`, the sheaf `copowerSheaf` is `w_! w^* F`. -/
noncomputable def copowerSheafYonedaIso (Z : Y.Etale) [Etale Z.hom] :
    (copowerSheaf Λ F).obj (yoneda.obj Z) ≅
      (etaleModuleExtensionByZero.{u, r} Λ Z.hom).obj ((etaleModuleRestriction.{u, r} Λ Z.hom).obj F) :=
  (copowerSheaf Λ F).mapIso (yoneda.mapIso (composeTerminalIso Z).symm) ≪≫
    sheafifyEtaleCopowerIso Z.hom Λ F

/-- The map from `copowerSheaf` to `F`: the sum of the identities. -/
noncomputable def copowerSheafSum (T : Y.Etaleᵒᵖ ⥤ Type u) : (copowerSheaf Λ F).obj T ⟶ F :=
  (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map (copowerSum T F.obj) ≫
    (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).counit.app F

/-- This map is natural in `T`. -/
theorem copowerSheaf_map_sum {T T' : Y.Etaleᵒᵖ ⥤ Type u} (τ : T ⟶ T') :
    (copowerSheaf Λ F).map τ ≫ copowerSheafSum Λ F T' = copowerSheafSum Λ F T := by
  have h1 : (copowerFunctor F.obj).map τ ≫ copowerSum T' F.obj = copowerSum T F.obj := by
    refine NatTrans.ext (funext fun V => copower_hom_ext fun t => ?_)
    rw [NatTrans.comp_app, copowerι_app_assoc, copowerι_sum, copowerι_sum]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map_comp _ _).symm.trans
    (congrArg _ h1)

/-- Under `copowerSheafYonedaIso`, the sum is the counit `w_! w^* F → F`. -/
theorem copowerSheafYonedaIso_hom_counit (Z : Y.Etale) [Etale Z.hom] :
    (copowerSheafYonedaIso Λ F Z).hom ≫ (etaleModuleExtensionByZeroAdj.{u, r} Λ Z.hom).counit.app F =
      copowerSheafSum Λ F (yoneda.obj Z) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((copowerSheaf Λ F).mapIso (yoneda.mapIso (composeTerminalIso Z).symm)).hom ≫ ·)
    (sheafifyEtaleCopowerIso_hom_counit Z.hom Λ F)).trans ?_
  exact copowerSheaf_map_sum Λ F _

/-- Sheaves of modules have direct sums indexed by sets in the universe of the schemes. -/
theorem hasCoproducts_etaleModules (Y : Scheme.{u}) : HasCoproducts.{u} (EtaleModules.{u, r} Λ Y) := fun J =>
  have : HasColimitsOfShape (Discrete J) (ModuleCat.{max (u + 1) r} Λ) := inferInstance
  Sheaf.instHasColimitsOfShape

attribute [local instance] hasCoproducts_etaleModules

section Family

variable {ι : Type u} (Z : ι → Y.Etale)

/-- The presheaf `∐_i Hom_Y(-, Z_i)`. -/
noncomputable abbrev familySum : Y.Etaleᵒᵖ ⥤ Type u := ∐ fun i => yoneda.obj (Z i)

/-- The summand `u_{i!} u_i^* F`. -/
noncomputable abbrev familyTerm (i : ι) : EtaleModules.{u, r} Λ Y :=
  (copowerSheaf Λ F).obj (yoneda.obj (Z i))

/-- The summand `u_{ij!} u_{ij}^* F`, with `Z_{ij} = Z_i ×_Y Z_j`. -/
noncomputable abbrev familyTermPair (p : ι × ι) : EtaleModules.{u, r} Λ Y :=
  (copowerSheaf Λ F).obj (yoneda.obj (Z p.1 ⨯ Z p.2))

/-- The difference of the two projections, `⊕_{i,j} u_{ij!} u_{ij}^* F → ⊕_i u_{i!} u_i^* F`. -/
noncomputable def familyDifference : ∐ familyTermPair Λ F Z ⟶ ∐ familyTerm Λ F Z :=
  Sigma.desc fun p =>
    (copowerSheaf Λ F).map (yoneda.map prod.fst) ≫ Sigma.ι (familyTerm Λ F Z) p.1 -
      (copowerSheaf Λ F).map (yoneda.map prod.snd) ≫ Sigma.ι (familyTerm Λ F Z) p.2

/-- The sum of the counits, `⊕_i u_{i!} u_i^* F → F`. -/
noncomputable def familyCounit : ∐ familyTerm Λ F Z ⟶ F :=
  Sigma.desc fun i => copowerSheafSum Λ F (yoneda.obj (Z i))

variable {Z} in
/-- Some maps `S → T` give a map from `S` to a power of `T`. -/
def powersLift {S T : Y.Etaleᵒᵖ ⥤ Type u} {n : ℕ} (τ : Fin (n + 1) → (S ⟶ T)) :
    S ⟶ (powersFunctor T).obj (op ⦋n⦌) where
  app V := ↾fun s k => (τ k).app V s
  naturality V W h := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact funext fun (k : Fin (n + 1)) => congrArg (fun g => g s) (congrArg ConcreteCategory.hom ((τ k).naturality h))

/-- Leaving out one of the maps. -/
theorem powersLift_δ {S T : Y.Etaleᵒᵖ ⥤ Type u} {n : ℕ} (τ : Fin (n + 2) → (S ⟶ T)) (k : Fin (n + 2)) :
    powersLift τ ≫ (powersFunctor T).δ k = powersLift fun l => τ (k.succAbove l) := rfl

/-- Composing all the maps with one map. -/
theorem comp_powersLift {S S' T : Y.Etaleᵒᵖ ⥤ Type u} {n : ℕ} (α : S' ⟶ S) (τ : Fin (n + 1) → (S ⟶ T)) :
    α ≫ powersLift τ = powersLift fun l => α ≫ τ l := rfl

/-- The power `T^1` is `T`. -/
instance isIso_powersLift_one (T : Y.Etaleᵒᵖ ⥤ Type u) :
    IsIso (powersLift (n := 0) fun _ => 𝟙 T) := by
  refine ⟨{ app := fun V => ↾fun t => t 0, naturality := fun V W h => rfl }, rfl, ?_⟩
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun t => ?_)
  exact funext fun (k : Fin 1) => congrArg t (Subsingleton.elim 0 k)

/-- The pairs of maps from `V` to the `Z_i`. -/
noncomputable def familyPairs : (∐ fun p : ι × ι => yoneda.obj (Z p.1 ⨯ Z p.2)) ⟶
    (powersFunctor (familySum Z)).obj (op ⦋1⦌) :=
  Sigma.desc fun p => powersLift (n := 1)
    ![yoneda.map prod.snd ≫ Sigma.ι (fun i => yoneda.obj (Z i)) p.2,
      yoneda.map prod.fst ≫ Sigma.ι (fun i => yoneda.obj (Z i)) p.1]

/-- Every element of `∐_i Hom(V, Z_i)` is a map from `V` to some `Z_i`. -/
theorem exists_familySum (V : Y.Etaleᵒᵖ) (t : (familySum Z).obj V) :
    ∃ (i : ι) (g : (yoneda.obj (Z i)).obj V), (Sigma.ι (fun i => yoneda.obj (Z i)) i).app V g = t := by
  have h := isColimitOfPreserves ((evaluation Y.Etaleᵒᵖ (Type u)).obj V)
    (colimit.isColimit (Discrete.functor fun i => yoneda.obj (Z i)))
  obtain ⟨⟨i⟩, g, hg⟩ := Types.jointly_surjective_of_isColimit h t
  exact ⟨i, g, hg⟩

/-- Every pair of maps from `V` to the `Z_i` comes from a map `V → Z_i ×_Y Z_j`. -/
instance epi_familyPairs : Epi (familyPairs Z) := by
  rw [NatTrans.epi_iff_epi_app]
  intro V
  rw [epi_iff_surjective]
  intro t
  obtain ⟨i, g, hg⟩ := exists_familySum Z V (t (1 : Fin 2))
  obtain ⟨j, h, hh⟩ := exists_familySum Z V (t (0 : Fin 2))
  refine ⟨(Sigma.ι (fun p : ι × ι => yoneda.obj (Z p.1 ⨯ Z p.2)) (i, j)).app V (prod.lift g h), ?_⟩
  have h1 : Sigma.ι (fun p : ι × ι => yoneda.obj (Z p.1 ⨯ Z p.2)) (i, j) ≫ familyPairs Z = _ :=
    Sigma.ι_desc _ _
  have h2 := congrArg (fun α => α.app V (prod.lift g h)) h1
  refine Eq.trans h2 (funext fun (k : Fin 2) => ?_)
  match k with
  | 0 =>
    refine Eq.trans ?_ hh
    exact congrArg ((Sigma.ι (fun i => yoneda.obj (Z i)) j).app V) (prod.lift_snd g h)
  | 1 =>
    refine Eq.trans ?_ hg
    exact congrArg ((Sigma.ι (fun i => yoneda.obj (Z i)) i).app V) (prod.lift_fst g h)

/-- If the `Z_i` cover `Y`, the presheaf `∐_i Hom(-, Z_i)` is locally non-empty. -/
theorem locallyNonempty_familySum (hZ : ⋃ i, Set.range (structureMap (Z i)).base = Set.univ) :
    LocallyNonempty Y.smallEtaleTopology (familySum Z) := by
  intro V
  have : ∀ i, Etale (Z i).hom := fun i => (Z i).prop
  obtain ⟨R, hR, h⟩ := exists_covering_of_family (fun i => (Z i).hom) hZ V
  refine ⟨R, hR, fun V' g hg => ?_⟩
  obtain ⟨i, t⟩ := h g hg
  exact ⟨(Sigma.ι (fun i => yoneda.obj (Z i)) i).app _ (t ≫ (composeTerminalIso (Z i)).hom)⟩

/-- The map `⊕_i u_{i!} u_i^* F → F_0` to the degree `0` term of the simplicial sheaf. -/
noncomputable def familyToZero : ∐ familyTerm Λ F Z ⟶
    (copowerSheaf Λ F).obj ((powersFunctor (familySum Z)).obj (op ⦋0⦌)) :=
  sigmaComparison (copowerSheaf Λ F) (fun i => yoneda.obj (Z i)) ≫
    (copowerSheaf Λ F).map (powersLift (n := 0) fun _ => 𝟙 _)

/-- This map is an isomorphism. -/
instance isIso_familyToZero : IsIso (familyToZero Λ F Z) := by
  have h1 := isIso_powersLift_one (familySum Z)
  have h2 : IsIso (sigmaComparison (copowerSheaf Λ F) (fun i => yoneda.obj (Z i))) := inferInstance
  exact IsIso.comp_isIso

/-- The map `⊕_{i,j} u_{ij!} u_{ij}^* F → F_1` to the degree `1` term of the simplicial sheaf. -/
noncomputable def familyToOne :
    ∐ familyTermPair Λ F Z ⟶ (copowerSheaf Λ F).obj ((powersFunctor (familySum Z)).obj (op ⦋1⦌)) :=
  sigmaComparison (copowerSheaf Λ F) (fun p : ι × ι => yoneda.obj (Z p.1 ⨯ Z p.2)) ≫
    (copowerSheaf Λ F).map (familyPairs Z)

/-- This map is an epimorphism. -/
instance epi_familyToOne : Epi (familyToOne Λ F Z) := by
  have h1 : Epi ((copowerSheaf Λ F).map (familyPairs Z)) :=
    preserves_epi_of_preservesColimit (copowerSheaf Λ F) (familyPairs Z)
  have h2 : IsIso (sigmaComparison (copowerSheaf Λ F)
    (fun p : ι × ι => yoneda.obj (Z p.1 ⨯ Z p.2))) := inferInstance
  exact epi_comp _ _

/-- The map `familyToOne` on one summand. -/
theorem ι_familyToOne (p : ι × ι) : Sigma.ι (familyTermPair Λ F Z) p ≫ familyToOne Λ F Z =
    (copowerSheaf Λ F).map (powersLift (n := 1)
      ![yoneda.map prod.snd ≫ Sigma.ι (fun i => yoneda.obj (Z i)) p.2,
        yoneda.map prod.fst ≫ Sigma.ι (fun i => yoneda.obj (Z i)) p.1]) := by
  rw [familyToOne, ← Category.assoc, ι_comp_sigmaComparison, ← Functor.map_comp, familyPairs, Sigma.ι_desc]

/-- The map `familyToZero` on one summand. -/
theorem ι_familyToZero (i : ι) : Sigma.ι (familyTerm Λ F Z) i ≫ familyToZero Λ F Z =
    (copowerSheaf Λ F).map (powersLift (n := 0) fun _ => Sigma.ι (fun i => yoneda.obj (Z i)) i) := by
  rw [familyToZero, ← Category.assoc, ι_comp_sigmaComparison, ← Functor.map_comp]
  rfl

/-- The map `familyToZero` respects the maps to `F`. -/
theorem familyToZero_augmentation : familyToZero Λ F Z ≫
    copowerSheafSum Λ F ((powersFunctor (familySum Z)).obj (op ⦋0⦌)) = familyCounit Λ F Z := by
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [← Category.assoc, ι_familyToZero, familyCounit, Sigma.ι_desc]
  exact copowerSheaf_map_sum Λ F _

/-- The difference of the two faces `F_1 ⇉ F_0` of the simplicial sheaf. -/
noncomputable def faceDifference : (copowerSheaf Λ F).obj ((powersFunctor (familySum Z)).obj (op ⦋1⦌)) ⟶
    (copowerSheaf Λ F).obj ((powersFunctor (familySum Z)).obj (op ⦋0⦌)) :=
  (copowerSheaf Λ F).map ((powersFunctor (familySum Z)).δ (0 : Fin 2)) -
    (copowerSheaf Λ F).map ((powersFunctor (familySum Z)).δ (1 : Fin 2))

/-- The maps `familyToOne` and `familyToZero` respect the differences. -/
theorem familyToOne_difference : familyToOne Λ F Z ≫ faceDifference Λ F Z =
    familyDifference Λ F Z ≫ familyToZero Λ F Z := by
  refine Sigma.hom_ext _ _ fun p => ?_
  rw [← Category.assoc, ι_familyToOne, familyDifference, ← Category.assoc, Sigma.ι_desc, Preadditive.sub_comp,
    Category.assoc, Category.assoc, ι_familyToZero, ι_familyToZero, faceDifference, Preadditive.comp_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine ((copowerSheaf Λ F).map_comp _ _).symm.trans (Eq.trans ?_ ((copowerSheaf Λ F).map_comp _ _))
    refine congrArg (copowerSheaf Λ F).map ((powersLift_δ _ _).trans (Eq.trans ?_ (comp_powersLift _ _).symm))
    refine congrArg powersLift (funext fun l => ?_)
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    rfl
  · refine ((copowerSheaf Λ F).map_comp _ _).symm.trans (Eq.trans ?_ ((copowerSheaf Λ F).map_comp _ _))
    refine congrArg (copowerSheaf Λ F).map ((powersLift_δ _ _).trans (Eq.trans ?_ (comp_powersLift _ _).symm))
    refine congrArg powersLift (funext fun l => ?_)
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    rfl

/-- The augmentation of the simplicial sheaf in degree `0`. -/
theorem extraordinaryCechOf_hom_app_zero : (extraordinaryCechOf Λ (familySum Z) F).hom.app (op ⦋0⦌) =
    copowerSheafSum Λ F ((powersFunctor (familySum Z)).obj (op ⦋0⦌)) :=
  congrArg (· ≫ (sheafificationAdjunction Y.smallEtaleTopology
    (ModuleCat.{max (u + 1) r} Λ)).counit.app F) (Category.comp_id _)

/-- The two faces have the same sum. -/
theorem faceDifference_comp_sum : faceDifference Λ F Z ≫
    copowerSheafSum Λ F ((powersFunctor (familySum Z)).obj (op ⦋0⦌)) = 0 := by
  rw [faceDifference, Preadditive.sub_comp, copowerSheaf_map_sum, copowerSheaf_map_sum, sub_self]

/-- The two projections have the same counit. -/
theorem familyDifference_comp_counit : familyDifference Λ F Z ≫ familyCounit Λ F Z = 0 := by
  rw [← familyToZero_augmentation, ← Category.assoc, ← familyToOne_difference, Category.assoc,
    faceDifference_comp_sum, comp_zero]

/-- XVII.6.2.9 (i) in degrees `0` and `1`, for a family: let `u_i : Z_i → Y` be étale maps that cover `Y`, and
`Z_{ij} = Z_i ×_Y Z_j`. For every sheaf `F` of `Λ`-modules on `Y`, the sequence
`⊕_{i,j} u_{ij!} u_{ij}^* F → ⊕_i u_{i!} u_i^* F → F → 0` is exact, where the first map is the difference of the two
projections. (`copowerSheafYonedaIso` identifies the terms with `u_{i!} u_i^* F`.) -/
theorem exact_familyDifference_familyCounit (hZ : ⋃ i, Set.range (structureMap (Z i)).base = Set.univ) :
    (ShortComplex.mk _ _ (familyDifference_comp_counit Λ F Z)).Exact ∧ Epi (familyCounit Λ F Z) := by
  obtain ⟨h1, h2⟩ := exact_of_quasiIso_ε _
    (quasiIso_extraordinaryCechOf Λ (familySum Z) (locallyNonempty_familySum Z hZ) F)
  have h1' : (ShortComplex.mk _ _ (faceDifference_comp_sum Λ F Z)).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans ((extraordinaryCechOf_hom_app_zero Λ F Z).symm.trans
        (Category.comp_id _).symm)))).1 h1
  have h2' : Epi (copowerSheafSum Λ F ((powersFunctor (familySum Z)).obj (op ⦋0⦌))) := by
    rw [← extraordinaryCechOf_hom_app_zero]
    exact h2
  let φ : ShortComplex.mk _ _ (familyDifference_comp_counit Λ F Z) ⟶
      ShortComplex.mk _ _ (faceDifference_comp_sum Λ F Z) :=
    { τ₁ := familyToOne Λ F Z
      τ₂ := familyToZero Λ F Z
      τ₃ := 𝟙 F
      comm₁₂ := familyToOne_difference Λ F Z
      comm₂₃ := (familyToZero_augmentation Λ F Z).trans (Category.comp_id _).symm }
  have e1 : Epi φ.τ₁ := epi_familyToOne Λ F Z
  have e2 : IsIso φ.τ₂ := isIso_familyToZero Λ F Z
  have e3 : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 F))
  refine ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h1', ?_⟩
  rw [← familyToZero_augmentation]
  have e4 : IsIso (familyToZero Λ F Z) := isIso_familyToZero Λ F Z
  exact epi_comp _ _

end Family

end SGA.SGA4.ExposeXVII
