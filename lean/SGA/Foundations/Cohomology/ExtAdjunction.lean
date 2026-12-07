/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Generator.Basic

/-!
# `Ext` and adjoint functors

Let `L ⊣ R` be adjoint functors between abelian categories, with `L` exact. For an object `N` of the
source of `L` and an object `F` of its target there is a map `Ext^q(N, R F) → Ext^q(L N, F)`.

Let `P` be a generating class of objects of the source of `L`. We say that `F` is `P`-acyclic if
`Ext^q(L G, F) = 0` for all `G` in `P` and `q ≥ 1`. Then:

* `Adjunction.extMap_bijective`: the map above is bijective for all `N` and `q`;
* `Adjunction.isZero_rightDerived`: the right derived functors of `R` vanish on `F` in degrees `≥
  1`.

Examples: `L` is sheafification (`R` the inclusion in presheaves), or `L` is the inverse image and
`R` the direct image for a morphism of topoi.
-/

universe w w' v v' u u'

namespace CategoryTheory

open Limits Abelian

namespace Adjunction

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B]
  {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

/-- The map `Ext^q(N, R F) → Ext^q(L N, F)` of an adjunction `L ⊣ R` with `L` exact. -/
noncomputable def extMap {N : B} {F : A} {q : ℕ} (x : Ext N (R.obj F) q) : Ext (L.obj N) F q :=
  (x.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app F)) (add_zero q)

theorem extMap_mk₀ {N : B} {F : A} (f : N ⟶ R.obj F) :
    adj.extMap (Ext.mk₀ f) = Ext.mk₀ ((adj.homEquiv N F).symm f) := by
  rw [extMap, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_counit]

theorem extMap_zero {N : B} {F : A} {q : ℕ} : adj.extMap (0 : Ext N (R.obj F) q) = 0 := by
  rw [extMap, Ext.mapExactFunctor_zero, Ext.zero_comp]

theorem extMap_add {N : B} {F : A} {q : ℕ} (x y : Ext N (R.obj F) q) :
    adj.extMap (x + y) = adj.extMap x + adj.extMap y := by
  rw [extMap, Ext.mapExactFunctor_add, Ext.add_comp]
  rfl

theorem extMap_sub {N : B} {F : A} {q : ℕ} (x y : Ext N (R.obj F) q) :
    adj.extMap (x - y) = adj.extMap x - adj.extMap y := by
  rw [eq_sub_iff_add_eq, ← extMap_add, sub_add_cancel]

/-- The map is compatible with maps of the second variable. -/
theorem extMap_comp_map {N : B} {F F' : A} {q : ℕ} (x : Ext N (R.obj F) q) (f : F ⟶ F') :
    adj.extMap (x.comp (Ext.mk₀ (R.map f)) (add_zero q)) =
      (adj.extMap x).comp (Ext.mk₀ f) (add_zero q) := by
  rw [extMap, extMap, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀]
  congr 2
  exact adj.counit.naturality f

/-- The map is compatible with maps of the first variable. -/
theorem extMap_map_comp {N N' : B} {F : A} {q : ℕ} (f : N' ⟶ N) (x : Ext N (R.obj F) q) :
    adj.extMap ((Ext.mk₀ f).comp x (zero_add q)) =
      (Ext.mk₀ (L.map f)).comp (adj.extMap x) (zero_add q) := by
  rw [extMap, extMap, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- The map is compatible with the connecting maps. -/
theorem extMap_comp_extClass {N : B} {S : ShortComplex A} [R.PreservesZeroMorphisms]
    (hS : S.ShortExact) (hS' : (S.map R).ShortExact) {q q' : ℕ} (x : Ext N (R.obj S.X₃) q)
    (hq : q + 1 = q') :
    adj.extMap (x.comp hS'.extClass hq) = (adj.extMap x).comp hS.extClass hq := by
  have h := ShortComplex.ShortExact.extClass_naturality (hS'.map_of_exact L) hS
    { τ₁ := adj.counit.app S.X₁
      τ₂ := adj.counit.app S.X₂
      τ₃ := adj.counit.app S.X₃
      comm₁₂ := (adj.counit.naturality S.f).symm
      comm₂₃ := (adj.counit.naturality S.g).symm }
  rw [extMap, extMap, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg (fun t ↦ (x.mapExactFunctor L).comp t hq) h).trans
    (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

/-! ### Acyclic objects -/

variable (L) in
/-- `F` is acyclic for a class `P` of objects if `Ext^q(L G, F) = 0` for all `G` in `P` and `q ≥ 1`.
-/
def IsAcyclicFor (P : ObjectProperty B) (F : A) : Prop :=
  ∀ ⦃G : B⦄, P G → ∀ q : ℕ, 1 ≤ q → Subsingleton (Ext (L.obj G) F q)

omit [Abelian B] [HasExt B] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
theorem isAcyclicFor_of_injective (P : ObjectProperty B) (I : A) [Injective I] :
    IsAcyclicFor L P I := fun G _ q hq ↦ by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
  exact Ext.subsingleton_of_injective _ _ _

variable {P : ObjectProperty B} {S : ShortComplex A} (hS : S.ShortExact)

omit [Abelian B] [HasExt B] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
include hS in
/-- If `0 → F → I → Q → 0` is exact with `I` injective and `F` acyclic, then `Q` is acyclic. -/
theorem IsAcyclicFor.quotient [Injective S.X₂] (h : IsAcyclicFor L P S.X₁) :
    IsAcyclicFor L P S.X₃ := fun G hG q hq ↦ by
  have := h hG (q + 1) (by lia)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS x rfl (Subsingleton.elim _ _)
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
  rw [(Ext.subsingleton_of_injective _ _ _).elim y 0, Ext.zero_comp]

omit [HasExt B] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
include adj hS in
/-- If `F` is acyclic for a generating class and `0 → F → I → Q → 0` is exact, then
`0 → R F → R I → R Q → 0` is exact. -/
theorem IsAcyclicFor.shortExact_map [R.PreservesZeroMorphisms] (hP : P.IsSeparating)
    (h : IsAcyclicFor L P S.X₁) : (S.map R).ShortExact := by
  have := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits R := inferInstance
  have := hS.mono_f
  have : Epi (R.map S.g) := by
    refine Preadditive.epi_of_cancel_zero _ fun {Z} t ht ↦ hP _ _ fun G hG g ↦ ?_
    rw [comp_zero]
    have := h hG 1 le_rfl
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS
      (Ext.mk₀ ((adj.homEquiv G S.X₃).symm g)) (zero_add 1) (Subsingleton.elim _ _)
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    have hy' := (Ext.mk₀_bijective _ _).1 hy
    have : g = (adj.homEquiv G S.X₂ y) ≫ R.map S.g := by
      rw [← Adjunction.homEquiv_naturality_right, hy', Equiv.apply_symm_apply]
    rw [this, Category.assoc, ht, comp_zero]
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel R inferInstance inferInstance
      mono_f := inferInstanceAs (Mono (R.map S.f))
      epi_g := this }

variable [EnoughInjectives A]

/-- If `F` is acyclic for a generating class, then `Ext^q(N, R F) → Ext^q(L N, F)` is bijective for
all `N` and `q`. -/
theorem extMap_bijective (hP : P.IsSeparating) {F : A} (hF : IsAcyclicFor L P F) (N : B) (q : ℕ) :
    Function.Bijective (adj.extMap : Ext N (R.obj F) q → Ext (L.obj N) F q) := by
  have : R.Additive := adj.right_adjoint_additive
  induction q generalizing F with
  | zero =>
      have h : (adj.extMap : Ext N (R.obj F) 0 → Ext (L.obj N) F 0) ∘ Ext.mk₀ =
          Ext.mk₀ ∘ (adj.homEquiv N F).symm := funext fun f ↦ adj.extMap_mk₀ f
      rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective N (R.obj F)), h]
      exact (Ext.mk₀_bijective _ _).comp (adj.homEquiv N F).symm.bijective
  | succ q ih =>
      let J := (EnoughInjectives.presentation F).some
      let S : ShortComplex A := ShortComplex.mk J.f (cokernel.π J.f) (cokernel.condition _)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_cokernel J.f
          mono_f := J.mono
          epi_g := inferInstanceAs (Epi (cokernel.π J.f)) }
      have hI : Injective S.X₂ := J.injective
      have hS' := hF.shortExact_map adj hS hP
      have hQ : IsAcyclicFor L P S.X₃ := hF.quotient hS
      have hRI : Injective (R.obj S.X₂) := by
        have : L.PreservesMonomorphisms := inferInstance
        exact adj.map_injective _ hI
      constructor
      · refine (injective_iff_map_eq_zero (AddMonoidHom.mk' _ adj.extMap_add)).2 fun x hx ↦ ?_
        change adj.extMap x = 0 at hx
        obtain ⟨x', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' x
          ((Ext.subsingleton_of_injective N (R.obj S.X₂) q).elim _ _) rfl
        rw [adj.extMap_comp_extClass hS hS'] at hx
        obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ _ hS _ _ hx
        obtain ⟨t', rfl⟩ := (ih (isAcyclicFor_of_injective P S.X₂)).2 t
        rw [← adj.extMap_comp_map] at ht
        have ht' := (ih hQ).1 ht
        rw [← ht']
        rw [Ext.comp_assoc_of_second_deg_zero]
        exact (congrArg (fun z ↦ t'.comp z rfl) hS'.comp_extClass).trans (Ext.comp_zero _ _ _ _ _)
      · intro y
        obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y
          ((Ext.subsingleton_of_injective _ S.X₂ q).elim _ _) rfl
        obtain ⟨z', rfl⟩ := (ih hQ).2 z
        exact ⟨z'.comp hS'.extClass rfl, adj.extMap_comp_extClass hS hS' _ _⟩

omit [HasExt B] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
include adj in
/-- The right derived functors of `R` vanish in degrees `≥ 1` on an object that is acyclic for a
generating class. -/
theorem isZero_rightDerived (hP : P.IsSeparating) {F : A} (hF : IsAcyclicFor L P F) (q : ℕ)
    [R.Additive] : IsZero ((R.rightDerived (q + 1)).obj F) := by
  let J : InjectiveResolution F := injectiveResolution F
  refine IsZero.of_iso ?_ (J.isoRightDerivedObj R (q + 1))
  change IsZero (((R.mapHomologicalComplex _).obj J.cocomplex).homology (q + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
  let a : J.cocomplex.X q ⟶ J.cocomplex.X (q + 1) := J.cocomplex.d q (q + 1)
  let b : J.cocomplex.X (q + 1) ⟶ J.cocomplex.X (q + 2) := J.cocomplex.d (q + 1) (q + 2)
  have hab : a ≫ b = 0 := J.cocomplex.d_comp_d _ _ _
  have hT : (ShortComplex.mk (R.map a) (R.map b) 
      (by rw [← R.map_comp, hab, R.map_zero])).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    refine Preadditive.epi_of_cancel_zero _ fun {Z} t ht ↦ hP _ _ fun G hG g ↦ ?_
    rw [comp_zero]
    -- `g` is a cocycle; it is a coboundary because `F` is acyclic
    let g' : G ⟶ R.obj (J.cocomplex.X (q + 1)) := g ≫ kernel.ι (R.map b)
    have hg' : g' ≫ R.map b = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
    let f : L.obj G ⟶ J.cocomplex.X (q + 1) := (adj.homEquiv _ _).symm g'
    have hf : f ≫ b = 0 := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, hg',
        Adjunction.homEquiv_unit, R.map_zero, comp_zero]
    have := hF hG (q + 1) (by lia)
    obtain ⟨h, hh⟩ := (J.extMk_eq_zero_iff f (q + 2) rfl hf q rfl).1 (Subsingleton.elim _ _)
    have hh' : adj.homEquiv _ _ h ≫ R.map a = g' := by
      rw [← Adjunction.homEquiv_naturality_right]
      exact (congrArg _ hh).trans (Equiv.apply_symm_apply _ _)
    have hg : g = adj.homEquiv _ _ h ≫
        kernel.lift (R.map b) (R.map a) (by rw [← R.map_comp, hab, R.map_zero]) := by
      rw [← cancel_mono (kernel.ι (R.map b)), Category.assoc, kernel.lift_ι, hh']
    rw [hg, Category.assoc, ht, comp_zero]
  exact hT

end Adjunction

end CategoryTheory
