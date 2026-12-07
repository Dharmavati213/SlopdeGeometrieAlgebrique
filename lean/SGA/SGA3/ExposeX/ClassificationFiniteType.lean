/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.ClassificationIsotrivial
import SGA.SGA3.ExposeX.OverField

/-!
# SGA 3, Exposé X, 1.2 and 1.4: groups of finite type

Let `S` be a connected scheme, `t` a geometric point of `S`, and `π` the fundamental group of `S` at `t`.

* `isEquivalence_ftCharModule` (1.2 for groups of finite type): the isotrivial groups of multiplicative type and of finite type are
  anti-equivalent to the Galois modules under `π` which are finitely generated over `ℤ`. Here "Galois module" is SGA's notion: the
  stabilizer of every element is open.
* `isEquivalence_ftCharModule_of_field` (1.4, second sentence): over a field, every group of multiplicative type and of finite type
  is isotrivial, so this describes all of them.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeV PreGaloisCategory

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} [ConnectedSpace S] {s : PointedFibre S} [FiberFunctor s.F] [ConnectedSpace s.base.left]
  {H : Grp (Over S)}

attribute [local instance] connectedSpace_toOver

/-- An isotrivial group is locally of finite type iff its group of characters at the geometric point is finitely generated. -/
theorem locallyOfFiniteType_iff_fg (hH : IsIsotrivial H) : LocallyOfFiniteType H.X.hom ↔ Group.FG (Chars H s.base) := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hH
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  obtain ⟨M, _, ⟨e⟩⟩ := id hsplit
  have hM : IsSplitBy ((GroupScheme.baseChange (toOver A).hom).obj H) M := ⟨e⟩
  have ε : M ≃* Chars H s.base := (charEquiv e (𝟙 (toOver A))).trans (MulEquiv.ofBijective _ (bijective_resPt hsplit a))
  have := nonempty_left_of_isGalois A
  have h1 : Group.FG M ↔ Group.FG (Chars H s.base) :=
    ⟨fun h ↦ Group.fg_of_surjective (f := ε.toMonoidHom) ε.surjective, fun h ↦
      Group.fg_of_surjective (f := ε.symm.toMonoidHom) ε.symm.surjective⟩
  rw [← h1]
  refine ⟨fun _ ↦ hM.fg (toOver A).hom, fun hfg ↦ ?_⟩
  refine (hH.isLocallyIsotrivial.isQuasiIsotrivial.isMultiplicativeType).locallyOfFiniteType_iff.mpr fun t N _ hN ↦ ?_
  obtain ⟨y, rfl⟩ := (FEt.range_eq_univ A).ge (Set.mem_univ t)
  obtain ⟨e'⟩ := (hM.hasType y).unique hN
  exact Group.fg_of_surjective (f := e'.toMonoidHom) e'.surjective

/-- The isotrivial groups of multiplicative type and of finite type over `S`. -/
abbrev ftIsotrivialGroups (S : Scheme.{u}) : ObjectProperty (Grp (Over S)) :=
  fun H ↦ IsIsotrivial H ∧ LocallyOfFiniteType H.X.hom

/-- The Galois modules under `π` which are finitely generated: the stabilizer of every element is open. -/
def IsFGGaloisModule (π : Type*) [Group π] [TopologicalSpace π] : ObjectProperty (Action CommGrpCat.{u} π) :=
  fun A ↦ Group.FG A.V ∧ ∀ m : A.V, IsOpen {σ : π | (A.ρ σ).hom m = m}

/-- The functor of X.1.2 on groups of finite type. -/
noncomputable abbrev ftGeomModule (s : PointedFibre S) [FiberFunctor s.F] [ConnectedSpace s.base.left] :
    (ftIsotrivialGroups S).FullSubcategoryᵒᵖ ⥤ Action CommGrpCat.{u} (Aut s.F) :=
  (ObjectProperty.ιOfLE (P := ftIsotrivialGroups S) (P' := isotrivialGroups S) fun _ h ↦ h.1).op ⋙ geomModule s

lemma isFGGaloisModule_ftGeomModule (H : (ftIsotrivialGroups S).FullSubcategoryᵒᵖ) :
    IsFGGaloisModule (Aut s.F) ((ftGeomModule s).obj H) := by
  have hfg := (locallyOfFiniteType_iff_fg (s := s) H.unop.property.1).mp H.unop.property.2
  constructor
  · let ε : Chars H.unop.obj s.base ≃* SmallChars H.unop.obj s.base := Shrink.mulEquiv.symm
    exact Group.fg_of_surjective (f := ε.toMonoidHom) ε.surjective
  · intro m
    let m' : SmallChars H.unop.obj s.base := m
    obtain ⟨U, hU, h⟩ := exists_open_acts_trivially (s := s) H.unop.property.1
    let St : Subgroup (Aut s.F) :=
      { carrier := {σ | geomAct H.unop.property.1 σ (Shrink.mulEquiv m') = Shrink.mulEquiv m'}
        mul_mem' {σ τ} hσ hτ := by
          change geomAct _ (σ * τ) _ = _
          rw [geomAct_mul_smul, show geomAct _ τ _ = _ from hτ, show geomAct _ σ _ = _ from hσ]
        one_mem' := geomAct_one _ _
        inv_mem' {σ} hσ := by
          have h1 : geomAct H.unop.property.1 σ⁻¹ (geomAct H.unop.property.1 σ (Shrink.mulEquiv m')) = Shrink.mulEquiv m' := by
            rw [← geomAct_mul_smul, inv_mul_cancel, geomAct_one]
          rwa [show geomAct _ σ _ = _ from hσ] at h1 }
    have hSt : IsOpen (St : Set (Aut s.F)) := Subgroup.isOpen_mono (H₁ := U) (fun σ hσ ↦ h σ hσ _) hU
    convert hSt using 1
    ext σ
    change smallHom (geomActHom H.unop.property.1 σ) m' = m' ↔ geomAct H.unop.property.1 σ (Shrink.mulEquiv m') = Shrink.mulEquiv m'
    rw [← (Shrink.mulEquiv (α := Chars H.unop.obj s.base)).injective.eq_iff, mulEquiv_smallHom]
    rfl

/-- X.1.2 for groups of finite type: the functor to finitely generated Galois modules. -/
noncomputable def ftCharModule (s : PointedFibre S) [FiberFunctor s.F] [ConnectedSpace s.base.left] :
    (ftIsotrivialGroups S).FullSubcategoryᵒᵖ ⥤ (IsFGGaloisModule.{u} (Aut s.F)).FullSubcategory :=
  (IsFGGaloisModule _).lift (ftGeomModule s) isFGGaloisModule_ftGeomModule

/-- A finitely generated Galois module is the group of characters of an isotrivial group of finite type. -/
lemma essSurj_ftCharModule : (ftCharModule s).EssSurj where
  mem_essImage A := by
    let _ : MulDistribMulAction (Aut s.F) A.obj.V :=
      { smul σ m := (A.obj.ρ σ).hom m
        one_smul m := by
          change (A.obj.ρ 1).hom m = m
          rw [map_one]
          rfl
        mul_smul σ τ m := by
          change (A.obj.ρ (σ * τ)).hom m = (A.obj.ρ σ).hom ((A.obj.ρ τ).hom m)
          rw [map_mul]
          rfl
        smul_mul σ m m' := map_mul (A.obj.ρ σ).hom m m'
        smul_one σ := map_one (A.obj.ρ σ).hom }
    have hfg : Group.FG A.obj.V := A.property.1
    obtain ⟨U, hU, hUA⟩ := exists_open_acts_trivially_of_fg (π := Aut s.F) (M := A.obj.V) A.property.2
    obtain ⟨⟨H, hH⟩, ⟨e⟩⟩ : ∃ H : (isotrivialGroups S).FullSubcategory, Nonempty ((geomModule s).obj (op H) ≅ A.obj) := by
      obtain ⟨H, ⟨e⟩⟩ := (essSurj_isotrivialCharModule (s := s)).mem_essImage ⟨A.obj, U, hU, fun σ hσ ↦
        CommGrpCat.hom_ext (MonoidHom.ext fun m ↦ hUA σ hσ m)⟩
      exact ⟨H.unop, ⟨(HasOpenKernel _).ι.mapIso e⟩⟩
    have hft : LocallyOfFiniteType H.X.hom := by
      rw [locallyOfFiniteType_iff_fg (s := s) hH]
      let f : A.obj.V →* Chars H s.base :=
        (Shrink.mulEquiv (α := Chars H s.base)).toMonoidHom.comp (show A.obj.V →* SmallChars H s.base from e.inv.hom.hom)
      refine Group.fg_of_surjective (f := f) fun χ ↦ ⟨e.hom.hom.hom (Shrink.mulEquiv.symm χ : SmallChars H s.base), ?_⟩
      have h1 : e.inv.hom.hom (e.hom.hom.hom (Shrink.mulEquiv.symm χ : SmallChars H s.base)) =
        (Shrink.mulEquiv.symm χ : SmallChars H s.base) := congr(($(e.hom_inv_id).hom).hom (Shrink.mulEquiv.symm χ : SmallChars H s.base))
      exact (congrArg (Shrink.mulEquiv (α := Chars H s.base)) h1).trans (MulEquiv.apply_symm_apply _ χ)
    exact ⟨op ⟨H, hH, hft⟩, ⟨(IsFGGaloisModule _).isoMk e⟩⟩

/-- X.1.2 for groups of finite type and any fibre functor whose elements are points with values in a connected `S`-scheme. -/
theorem isEquivalence_ftCharModule : (ftCharModule s).IsEquivalence where
  faithful := have := faithful_geomModule (s := s); inferInstanceAs ((IsFGGaloisModule _).lift _ _).Faithful
  full := have := full_geomModule (s := s); inferInstanceAs ((IsFGGaloisModule _).lift _ _).Full
  essSurj := essSurj_ftCharModule

section Field

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] {k : Type u} [Field k] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k))

/-- X.1.4: over a field, "isotrivial" may be replaced by "of multiplicative type", for groups of finite type. -/
theorem ftIsotrivialGroups_iff_of_field (H : Grp (Over (Spec (CommRingCat.of k)))) : ftIsotrivialGroups _ H ↔
    IsMultiplicativeType H ∧ LocallyOfFiniteType H.X.hom :=
  ⟨fun h ↦ ⟨h.1.isLocallyIsotrivial.isQuasiIsotrivial.isMultiplicativeType, h.2⟩, fun h ↦
    have := h.2
    ⟨isIsotrivial_of_field h.1, h.2⟩⟩

instance : ConnectedSpace (Spec (CommRingCat.of k)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum k))

/-- X.1.4, second sentence: the groups of multiplicative type and of finite type over a field `k` (`ftIsotrivialGroups_iff_of_field`)
are anti-equivalent to the Galois modules which are finitely generated over `ℤ`, under the Galois group of `k`. Here this group is
the fundamental group of `Spec k` at a geometric point. -/
theorem isEquivalence_ftCharModule_of_field : (ftCharModule (geomFibre Ω t)).IsEquivalence :=
  isEquivalence_ftCharModule

end Field

end SGA.SGA3.ExposeX
