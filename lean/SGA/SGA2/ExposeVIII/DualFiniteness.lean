/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.SupportedExtFinite
import StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.HomShift.DerivedShift
import StacksFrontier.RingTheory.Dualizing.LocalCohomology.LocalDualityExt
import StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.TensorBifunctorIso
import StacksFrontier.RingTheory.LocalCohomology.CechFormula.TensorCompatibility
import StacksFrontier.Homology.Perfect.Duality
import StacksFrontier.Homology.Perfect.Regular

/-!
# SGA 2, Exposé VIII: finiteness of one local cohomology module over a regular ring

Let `A` be a regular ring, `I` an ideal, `Y = V(I)`, `M` a finite `A`-module and `i ≥ 0`. If for
every `q` no point of `Y ∩ closure(Supp Ext^q(M, A) ∖ Y)` has height `q + i` (condition d) of
SGA 2 VIII.2), then `H^i_Y(M)` is finite (`finite_localCohomologyModule_of_forall_height_ne`).

SGA deduces this from the biduality spectral sequence VIII.1.1. Here it is done with truncations
instead. Let `K = RHom(M, A)`, which is a perfect complex, and `W = RΓ_Y(A)`. Then
`H^i_Y(M) = Hom(K, W[i])` by the duality of perfect complexes ([Stacks, Tag 07VI]) and the formula
`RΓ_Y(M) = RΓ_Y(A) ⊗ M`. Cutting `K` into its cohomology modules `Ext^q(M, A)` reduces the
finiteness of `Hom(K, W[i])` to that of `Hom(Ext^q(M, A)[0], W[q + i])`, which is
`finite_hom_localCohomology_of_forall_height_ne`.
-/

universe u

open CategoryTheory Limits StacksDraft.DerivedHom StacksDraft.Perfect
open SGA.SGA2.ExposeV SGA.SGA2.ExposeIV

attribute [local instance 10000] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeVIII

open DerivedCategory

section

variable {A : Type u} [CommRing A]

/-- `RHom(X, Y[a]) = RHom(X, Y)[a]`. -/
theorem nonempty_derivedHom_shift (X Y : DerivedCategory (ModuleCat.{u} A)) (a : ℤ) :
    Nonempty ((derivedHomAdjunction (R := A)).hom.obj (Opposite.op X, Y⟦a⟧) ≅
      ((derivedHomAdjunction (R := A)).hom.obj (Opposite.op X, Y))⟦a⟧) := by
  let d := derivedHomAdjunction (R := A)
  let L := Q.objPreimage X
  let eL : Q.obj L ≅ X := Q.objObjPreimageIso X
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := HomShift.exists_isKInjective_model Y
  have hJa : (J⟦a⟧).IsKInjective := inferInstance
  let eJa : Q.obj (J⟦a⟧) ≅ Y⟦a⟧ := (Q.commShiftIso a).app J ≪≫ (shiftFunctor _ a).mapIso eJ
  exact ⟨d.hom.mapIso (eL.op.prod eJa.symm) ≪≫ d.homIso L (J⟦a⟧) ≪≫
    Q.mapIso (HomShift.homComplexTargetShiftIso A L J a).symm ≪≫
    (Q.commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso ((d.homIso L J).symm ≪≫ d.hom.mapIso (eL.op.symm.prod eJ))⟩

/-- The cohomology of `RHom(X, Y)` in degree `q` is `Hom(X, Y[q])`. -/
theorem nonempty_homology_derivedHom (X Y : DerivedCategory (ModuleCat.{u} A)) (q : ℤ) :
    Nonempty (((homologyFunctor (ModuleCat.{u} A) q).obj
      ((derivedHomAdjunction (R := A)).hom.obj (Opposite.op X, Y)) : Type u) ≃ₗ[A] (X ⟶ Y⟦q⟧)) := by
  obtain ⟨e⟩ := nonempty_derivedHom_shift X Y q
  have e₁ : (homologyFunctor (ModuleCat.{u} A) q).obj
      ((derivedHomAdjunction (R := A)).hom.obj (Opposite.op X, Y)) ≅
      (homologyFunctor (ModuleCat.{u} A) 0).obj
        ((derivedHomAdjunction (R := A)).hom.obj (Opposite.op X, Y⟦q⟧)) :=
    (((homologyFunctor (ModuleCat.{u} A) 0).shiftIso q 0 q (by omega)).app _).symm ≪≫
      (homologyFunctor (ModuleCat.{u} A) 0).mapIso e.symm
  exact ⟨e₁.toLinearEquiv.trans
    (Dualizing.LocalDuality.extHomologyZeroLinearEquiv A X (Y⟦q⟧)).symm⟩

/-- `Hom(X[i], Y[j]) = Hom(X, Y[j - i])`. -/
theorem nonempty_hom_shift_linearEquiv (X Y : DerivedCategory (ModuleCat.{u} A)) (i j : ℤ) :
    Nonempty ((X ⟶ Y⟦j - i⟧) ≃ₗ[A] (X⟦i⟧ ⟶ Y⟦j⟧)) := by
  let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) i
  let e : (Y⟦j - i⟧)⟦i⟧ ≅ Y⟦j⟧ :=
    ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} A)) (j - i) i j (by omega)).app Y).symm
  let φ : (X ⟶ Y⟦j - i⟧) →ₗ[A] (X⟦i⟧ ⟶ Y⟦j⟧) :=
    { toFun := fun x => F.map x ≫ e.hom
      map_add' := fun x y => by rw [F.map_add, Preadditive.add_comp]
      map_smul' := fun r x => by rw [F.map_smul, Linear.smul_comp]; rfl }
  refine ⟨LinearEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun y => ?_⟩⟩
  · have hxy' : F.map x ≫ e.hom = F.map y ≫ e.hom := hxy
    exact F.map_injective ((cancel_mono e.hom).mp hxy')
  · refine ⟨F.preimage (y ≫ e.inv), ?_⟩
    change F.map (F.preimage (y ≫ e.inv)) ≫ e.hom = y
    rw [F.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

section Main

variable {B : Type u} [CommRing B]

/-- The tensor unit of `D(A)` is `A[0]`. -/
theorem nonempty_unitObject_iso : Nonempty (unitObject (R := B) ≅
    (singleFunctor (ModuleCat.{u} (ULift.{0} B)) 0).obj
      (ModuleCat.of (ULift.{0} B) (ULift.{0} B))) :=
  ⟨((singleFunctorIsoCompQ (ModuleCat.{u} (ULift.{0} B)) 0).app
    (ModuleCat.of (ULift.{0} B) (ULift.{0} B))).symm⟩

/-- **The finiteness theorem for modules** (SGA 2 VIII.2, "d) implies b)"). Let `A = ULift B` be a
regular ring, `I` an ideal, `Y = V(I)`, `M` a finite `A`-module and `i ≥ 0`. Suppose that for every
`q`, no point of `Y ∩ closure(Supp Ext^q(M, A) ∖ Y)` has height `q + i`. Then `H^i_Y(M)` is a finite
`A`-module. (Stated over `ULift B`, as is the Stacks Project's duality for perfect complexes.) -/
theorem finite_localCohomologyModule_of_forall_height_ne [IsRegularRing (ULift.{0} B)]
    (I : Ideal (ULift.{0} B)) (M : ModuleCat.{u} (ULift.{0} B))
    [Module.Finite (ULift.{0} B) M] (i : ℕ)
    (h : ∀ q : ℕ, ∀ w ∈ Module.support (ULift.{0} B)
        (moduleExtValue M (ModuleCat.of (ULift.{0} B) (ULift.{0} B)) q), ¬ I ≤ w.asIdeal →
      ∀ z : PrimeSpectrum (ULift.{0} B), w ≤ z → I ≤ z.asIdeal → z.asIdeal.height ≠ (q + i : ℕ)) :
    Module.Finite (ULift.{0} B) (Stacks.LocalCohomology.localCohomologyModule (ULift.{0} B) I
      (IsNoetherian.noetherian I) M i) := by
  let A := ULift.{0} B
  let hI : I.FG := IsNoetherian.noetherian I
  let G := Stacks.LocalCohomology.CechFormula.localCohomologyEndofunctor A I hI
  let A₀ := (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let M₀ := (singleFunctor (ModuleCat.{u} A) 0).obj M
  let X : DerivedCategory (ModuleCat.{u} A) := M₀⟦(i : ℤ)⟧
  let d := derivedHomAdjunction (R := A)
  obtain ⟨u⟩ := nonempty_unitObject_iso (B := B)
  have hperf := (isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology.{u, u}
    (R := A)).2
  have hcohX : ∀ j : ℤ, Module.Finite A ((homologyFunctor (ModuleCat.{u} A) j).obj X) := by
    intro j
    have e : (homologyFunctor (ModuleCat.{u} A) j).obj X ≅
        (homologyFunctor (ModuleCat.{u} A) (i + j)).obj M₀ :=
      ((homologyFunctor (ModuleCat.{u} A) 0).shiftIso (i : ℤ) j (i + j) rfl).app M₀
    have hfin : Module.Finite A ((homologyFunctor (ModuleCat.{u} A) (i + j)).obj M₀) := by
      by_cases hj : (i : ℤ) + j = 0
      · rw [hj]
        have : Module.Finite A ((𝟭 (ModuleCat.{u} A)).obj M) := inferInstanceAs (Module.Finite A M)
        exact Module.Finite.equiv
          ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app M).toLinearEquiv.symm
      · have hz : IsZero ((homologyFunctor (ModuleCat.{u} A) (i + j)).obj M₀) := by
          rcases lt_or_gt_of_ne hj with h | h
          · exact isZero_of_isGE M₀ 0 _ h
          · exact isZero_of_isLE M₀ 0 _ h
        have := ModuleCat.subsingleton_of_isZero hz
        infer_instance
    exact Module.Finite.equiv e.toLinearEquiv.symm
  have hX : IsPerfect X := by
    refine (hperf X).mpr ⟨⟨-i, ?_⟩, ⟨-i, ?_⟩, hcohX⟩
    · exact TStructure.t.isGE_shift M₀ 0 i (-i) (by omega)
    · exact TStructure.t.isLE_shift M₀ 0 i (-i) (by omega)
  let K : DerivedCategory (ModuleCat.{u} A) := derivedDual (R := B) X
  have hdual := isPerfect_derivedDual_and_naturalIsos (R := B) X hX
  have hK : IsPerfect K := hdual.dual_isPerfect
  have hdualK := isPerfect_derivedDual_and_naturalIsos (R := B) K hK
  have := hdual.biduality_isIso
  let bid : X ≅ derivedDual (R := B) K := asIso (biduality (R := B) X)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hfinK⟩ := (hperf K).mp hK
  -- the cohomology of the dual
  have hcohK : ∀ j : ℤ, Nonempty (((homologyFunctor (ModuleCat.{u} A) j).obj K : Type u) ≃ₗ[A]
      (M₀ ⟶ A₀⟦j - i⟧)) := by
    intro j
    obtain ⟨e₁⟩ := nonempty_homology_derivedHom X (unitObject (R := B)) j
    obtain ⟨e₂⟩ := nonempty_hom_shift_linearEquiv M₀ (unitObject (R := B)) i j
    let e₃ : (M₀ ⟶ (unitObject (R := B))⟦j - (i : ℤ)⟧) ≃ₗ[A] (M₀ ⟶ A₀⟦j - (i : ℤ)⟧) :=
      Linear.homCongr A (Iso.refl M₀) ((shiftFunctor _ (j - (i : ℤ))).mapIso u)
    exact ⟨e₁.trans (e₂.symm.trans e₃)⟩
  -- finiteness of `Hom(K, RΓ_Y(A))`
  have hKW : Module.Finite A (K ⟶ supportedRing I) := by
    refine finite_hom_of_bounded (supportedRing I) (b - a).toNat a K (fun j => ?_) ha
      (TStructure.t.isLE_of_le K b _ (by omega))
    have := hfinK j
    refine finite_hom_localCohomology_of_forall_height_ne I _ j
      fun w hw hIw z hwz hIz k hk hkj => ?_
    obtain ⟨e⟩ := hcohK j
    rcases lt_or_ge (j - (i : ℤ)) 0 with hj | hj
    · have hs := subsingleton_hom_single_shift_of_neg M (ModuleCat.of A A) (j - i) hj
      have : Subsingleton ((homologyFunctor (ModuleCat.{u} A) j).obj K) := e.toEquiv.subsingleton
      rw [Module.support_eq_empty] at hw
      exact hw
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hj
      rw [hq] at e
      have e' := e.trans (moduleExtLinearEquivHom M (ModuleCat.of A A) q).symm
      rw [LinearEquiv.support_eq e'] at hw
      exact h q w hw hIw z hwz hIz (by rw [hk]; exact_mod_cast (show k = q + i by omega))
  -- the Čech object
  obtain ⟨r, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  let C := Stacks.LocalCohomology.CechFormula.cechRegularObject.{u, u} f
  have eG : ∀ Z, G.obj Z ≅ d.tensor.obj (C, Z) := fun Z =>
    (Stacks.LocalCohomology.CechFormula.localCohomologyCechIso A I hI f hf).app Z ≪≫
      (Dualizing.derivedHomAdjunctionTensorNatIso A).app (C, Z)
  have eC : C ≅ supportedRing I :=
    (d.tensorUnitLeft C).symm ≪≫ d.tensorSwap _ C ≪≫
      d.tensor.mapIso ((Iso.refl C).prod u) ≪≫ (eG A₀).symm
  have hKC : Module.Finite A (K ⟶ C) :=
    Module.Finite.equiv (Linear.homCongr A (Iso.refl K) eC).symm
  have := hdualK.tensorDualHom_isIso C
  have e₀ : G.obj X ≅ d.hom.obj (Opposite.op K, C) :=
    eG X ≪≫ d.tensor.mapIso ((Iso.refl C).prod bid) ≪≫ asIso (tensorDualHom (R := B) K C)
  have h0 : Module.Finite A ((homologyFunctor (ModuleCat.{u} A) 0).obj (G.obj X)) :=
    Module.Finite.equiv ((Dualizing.LocalDuality.extHomologyZeroLinearEquiv A K C).trans
      ((homologyFunctor (ModuleCat.{u} A) 0).mapIso e₀).toLinearEquiv.symm)
  -- remove the shift
  let := Dualizing.LocalDuality.localCohomologyEndofunctorCommShift (A := A) I hI
  have e₄ : (homologyFunctor (ModuleCat.{u} A) 0).obj (G.obj X) ≅
      (homologyFunctor (ModuleCat.{u} A) i).obj (G.obj M₀) :=
    (homologyFunctor (ModuleCat.{u} A) 0).mapIso ((G.commShiftIso (i : ℤ)).app M₀) ≪≫
      ((homologyFunctor (ModuleCat.{u} A) 0).shiftIso (i : ℤ) 0 i (by omega)).app (G.obj M₀)
  exact Module.Finite.equiv e₄.toLinearEquiv

end Main

end SGA.SGA2.ExposeVIII
