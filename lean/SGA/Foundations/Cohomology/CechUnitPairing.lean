/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CupContractionCech
import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.HypercohomologyCechComputes
import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.TensorOfStrictlyPerfectComplexes

/-!
# The product of a module and the structure sheaf, and Čech classes on a fixed covering

Two tools for Serre duality with Čech cocycles (`SerreDualityCech`).

* `smulPairing φ : F ⊗ 𝒪 ⟶ W`, for `φ : F ⟶ W`: the product `w ⊗ a ↦ φ(a w)`. On sections it is the
  bilinear map `smulBilinear φ` (`bilinearPairing_smulBilinear`), and it is perfect if `φ` is an
  isomorphism (`bijective_smulPairing`).
* On a fixed covering by affine opens, each cohomology class of a quasi-coherent module is the class
  of an explicit Čech cocycle (`exists_cechCocycleClass_eq`), and a cocycle with class `0` is a
  coboundary (`exists_cechD_eq_of_cechCocycleClass_eq_zero`). The Stacks library has these facts
  after a refinement of the covering.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace
open Stacks.Cech.Hypercohomology
open Stacks.SheafOfModules.Tensor (ringSheaf sheafTensor sheafTensorUnitIsoRight)

noncomputable section

namespace AlgebraicGeometry.CechDuality

section Generic

variable {T : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology T) CommRingCat.{u}}

/-- The bilinear map `(w, a) ↦ φ(a w)`. -/
def smulBilinear {F W : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)} (φ : F ⟶ W) :
    Stacks.BilinearMap F.val (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O)).val
      W.val where
  app U := AddMonoidHom.mk' (fun w ↦ AddMonoidHom.mk'
      (fun a : (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U ↦ φ.val.app U (a • w))
      fun a b ↦ (congrArg (φ.val.app U) (add_smul
        (show (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U from a) b w)).trans
          (map_add _ _ _))
    fun w w' ↦ by
      ext a
      exact (congrArg (φ.val.app U) (smul_add
        (show (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U from a) w w')).trans
          (map_add _ _ _)
  map_smul_left U r w a := by
    let a' : (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U := a
    change φ.val.app U (a' • r • w) = r • φ.val.app U (a' • w)
    rw [← map_smul, smul_smul, smul_smul]
    congr 2
    exact mul_comm (show O.obj.obj U from a') r
  map_smul_right U r w a := by
    let a' : (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U := a
    change φ.val.app U ((r * a') • w) = r • φ.val.app U (a' • w)
    rw [← map_smul, smul_smul]
  naturality {U V} g w a := by
    let a' : (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U := a
    change W.val.map g (φ.val.app U (a' • w)) =
      φ.val.app V (((Stacks.SheafOfModules.Tensor.ringSheaf O).obj.map g a') • F.val.map g w)
    refine Eq.trans ?_ (congrArg (φ.val.app V) (PresheafOfModules.map_smul F.val g a' w))
    exact (PresheafOfModules.naturality_apply φ.val g _).symm

theorem smulBilinear_app {F W : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)}
    (φ : F ⟶ W) (U : (Opens T)ᵒᵖ) (w : F.val.obj U)
    (a : (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U) :
    (smulBilinear φ).app U w a = φ.val.app U (a • w) := rfl

section RightUnit

/-- The monoidal structure on presheaves of modules. -/
local instance monoidalPresheaves (R : Sheaf (Opens.grothendieckTopology T) CommRingCat.{u}) :
    MonoidalCategory (PresheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R).obj) :=
  inferInstanceAs (MonoidalCategory
    (PresheafOfModules.{u} (R.obj ⋙ forget₂ CommRingCat RingCat)))

theorem counit_unit_apply' (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O))
    (U : (Opens T)ᵒᵖ) (y : M.val.obj U) :
    ((PresheafOfModules.sheafificationAdjunction (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).counit.app M).val.app U
      (((PresheafOfModules.sheafificationAdjunction (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app M.val).app U y) = y := by
  have h := (PresheafOfModules.sheafificationAdjunction
    (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
    (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).right_triangle_components (Y := M)
  exact (_root_.PresheafOfModules.comp_app_apply _ _ U y).symm.trans
    (congrArg (fun z => z.app U y) h)

theorem sheafTensorUnitIsoRight_hom_unit_tmul
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) (U : (Opens T)ᵒᵖ)
    (w : M.val.obj U) (a : (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U) :
    (sheafTensorUnitIsoRight O M).hom.val.app U
        ((Stacks.Cech.SheafTensorPairing.sheafifyUnit O M
          (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O))).app U
          (w ⊗ₜ[O.obj.obj U] a)) = a • w := by
  have h1 : ((PresheafOfModules.sheafification (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).map (ρ_ M.val).hom).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
          (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app _).app U
            (w ⊗ₜ[O.obj.obj U] a)) =
      ((PresheafOfModules.sheafificationAdjunction (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app M.val).app U
          ((ρ_ M.val).hom.app U (w ⊗ₜ[O.obj.obj U] a)) :=
    (congrArg (fun z ↦ z.app U (w ⊗ₜ[O.obj.obj U] a))
      ((PresheafOfModules.sheafificationAdjunction (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.naturality (ρ_ M.val).hom)).symm
  refine Eq.trans ?_ ((congrArg (fun y ↦ ((PresheafOfModules.sheafificationAdjunction
    (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
    (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).counit.app M).val.app U y) h1).trans
      ((counit_unit_apply' M U _).trans ?_))
  · rfl
  · let _i : CommRing ↑((Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U) :=
      inferInstanceAs (CommRing ↑(O.obj.obj U))
    change (ConcreteCategory.hom (ρ_ (M.val.obj U)).hom)
      (w ⊗ₜ[↑((Stacks.SheafOfModules.Tensor.ringSheaf O).obj.obj U)] a) = a • w
    rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply]

end RightUnit

/-- The pairing `F ⊗ 𝒪 ⟶ W` given by `φ : F ⟶ W`. -/
def smulPairing {F W : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)} (φ : F ⟶ W) :
    ((sheafTensor O).obj F).obj
      (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O)) ⟶ W :=
  (sheafTensorUnitIsoRight O F).hom ≫ φ

theorem bilinearPairing_smulBilinear
    {F W : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)} (φ : F ⟶ W) :
    bilinearPairing (smulBilinear φ) =
      Stacks.Cech.SheafTensorPairing.sheafTensorPairing O ⊤ F
          (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O)) ≫
        (Stacks.Cech.ModuleCupProduct.sectionsFunctor O ⊤).map (smulPairing φ) := by
  refine NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_))
  exact (congrArg (φ.val.app (op Z.unop.left))
    (sheafTensorUnitIsoRight_hom_unit_tmul F (op Z.unop.left) x y)).symm

theorem bijective_smulPairing
    {F W : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)} (φ : F ⟶ W) [IsIso φ]
    (A : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :
    Function.Bijective (fun g : A ⟶ F ↦
      ((sheafTensor O).map g).app
        (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O)) ≫ smulPairing φ) := by
  have h : (fun g : A ⟶ F ↦ ((sheafTensor O).map g).app
        (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O)) ≫ smulPairing φ) =
      fun g : A ⟶ F ↦ (sheafTensorUnitIsoRight O A).hom ≫ g ≫ φ := by
    funext g
    rw [smulPairing, ← Category.assoc,
      Stacks.SheafOfModules.Tensor.sheafTensorUnitIsoRight_naturality, Category.assoc]
  rw [h]
  constructor
  · intro g g' hg
    exact (cancel_mono φ).1 ((cancel_epi (sheafTensorUnitIsoRight O A).hom).1 hg)
  · intro t
    refine ⟨(sheafTensorUnitIsoRight O A).inv ≫ t ≫ inv φ, ?_⟩
    have e : ((sheafTensorUnitIsoRight O A).inv ≫ t ≫ inv φ) ≫ φ =
        (sheafTensorUnitIsoRight O A).inv ≫ t := by
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    beta_reduce
    rw [e, Iso.hom_inv_id_assoc]

end Generic

section FixedCover

variable {X : Scheme.{u}} [IsAffineHom (pullback.diagonal (terminal.from X))] {I : Type u}
  (U : I → X.Opens) (hU : ⊤ = ⨆ i, U i) (hUa : ∀ i, IsAffineOpen (U i)) (F : X.Modules)
  [F.IsQuasicoherent]

open Stacks.Cohomology.CechSheaf (SectionRing abSections)

include hUa in
/-- On a fixed covering by affine opens, every cohomology class of a quasi-coherent module is the
class of an explicit Čech cocycle. -/
theorem exists_cechCocycleClass_eq (p : ℕ)
    (x : hypercohomology X.sheaf (singlePlus X.sheaf F 0) (p : ℤ)) :
    ∃ (c : CechCochains.Cochain U (abSections F) p)
      (hc : CechCochains.cechD U (abSections F) p c = 0),
      cechCocycleClass (O := X.sheaf) U hU F c hc = x := by
  obtain ⟨z, rfl⟩ := (bijective_cechClass_of_acyclic X.sheaf U hU (singlePlus X.sheaf F 0)
    (isZero_rightDerived_singlePlus_of_isAffineOpen X U hUa F) p).2 x
  obtain ⟨zz, hzz, hz⟩ := Stacks.CupProduct.exists_liftCycles_homologyπ_eq
    ((cech X.sheaf U hU).obj (singlePlus X.sheaf F 0).obj) (p : ℤ) _
    (CochainComplex.next ℤ _) (toMor z)
  obtain ⟨c, hc⟩ := exists_cochainOfAtTo_eq (O := X.sheaf) U hU F 0 (p := p) (p : ℤ) (add_zero _) zz
  have hc' : cochainOf (O := X.sheaf) U hU F c = zz := hc
  have hcd : CechCochains.cechD U (abSections F) p c = 0 :=
    cechD_eq_zero_of_cochainOfAtTo (O := X.sheaf) U hU F 0 _ (add_zero _) c (by rw [hc]; exact hzz)
  refine ⟨c, hcd, ?_⟩
  have e : cocycleClass (p : ℤ) (cochainOf (O := X.sheaf) U hU F c)
      (cochainOf_d_eq_zero (O := X.sheaf) U hU F c hcd) = toMor z :=
    (cocycleClass_congr _ hc' _ _).trans hz
  have e' : (cocycleClass (p : ℤ) (cochainOf (O := X.sheaf) U hU F c)
      (cochainOf_d_eq_zero (O := X.sheaf) U hU F c hcd))
        (1 : SectionRing (Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf) ⊤) = z := by
    rw [e]
    exact toMor_apply_one z
  exact congrArg (cechClass X.sheaf U hU (singlePlus X.sheaf F 0) (p : ℤ)) e'

include hUa in
/-- On a fixed covering by affine opens, a Čech cocycle of positive degree whose class vanishes is
a coboundary. -/
theorem exists_cechD_eq_of_cechCocycleClass_eq_zero {q : ℕ}
    (c : CechCochains.Cochain U (abSections F) (q + 1))
    (hc : CechCochains.cechD U (abSections F) (q + 1) c = 0)
    (h0 : cechCocycleClass (O := X.sheaf) U hU F c hc = 0) :
    ∃ t : CechCochains.Cochain U (abSections F) q, c = CechCochains.cechD U (abSections F) q t := by
  have hi : (ComplexShape.up ℤ).prev ((q + 1 : ℕ) : ℤ) = (q : ℤ) := by
    rw [CochainComplex.prev]; push_cast; ring
  have hcl : cocycleClass ((q + 1 : ℕ) : ℤ) (cochainOf (O := X.sheaf) U hU F c)
      (cochainOf_d_eq_zero (O := X.sheaf) U hU F c hc) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (bijective_cechClass_of_acyclic X.sheaf U hU (singlePlus X.sheaf F 0)
      (isZero_rightDerived_singlePlus_of_isAffineOpen X U hUa F) ((q + 1 : ℕ) : ℤ)).1
        (h0.trans (map_zero _).symm)
  obtain ⟨A', π, hπ, x₁, hx₁⟩ :=
    (HomologicalComplex.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements _ _ _ _ hi
      (CochainComplex.next ℤ _) _ _).1 hcl
  obtain ⟨t, ht⟩ := exists_cochainOfAtTo_eq (O := X.sheaf) U hU F 0 (p := q) (q : ℤ) (add_zero _)
    (Projective.factorThru (𝟙 _) π ≫ x₁)
  have ht' : cochainOf (O := X.sheaf) U hU F t = Projective.factorThru (𝟙 _) π ≫ x₁ := ht
  refine ⟨t, cochainOfAtTo_injective (O := X.sheaf) U hU F 0 ((q + 1 : ℕ) : ℤ) (add_zero _) ?_⟩
  change cochainOf (O := X.sheaf) U hU F _ = cochainOf (O := X.sheaf) U hU F _
  have hd := cochainOf_d (O := X.sheaf) U hU F t
  refine Eq.trans ?_ hd
  rw [ht', Category.assoc]
  refine Eq.trans ?_ (congrArg (Projective.factorThru (𝟙 _) π ≫ ·) hx₁)
  rw [← Category.assoc, Projective.factorThru_comp, Category.id_comp]

end FixedCover

end AlgebraicGeometry.CechDuality
