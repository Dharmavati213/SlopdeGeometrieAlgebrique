/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.BoundedBelow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.AdjointExistenceUnbounded
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations

/-!
# SGA 4, Exposé XVIII, 2.1, 2.7 and 3.1.7: the top degree of `Rf_!`

Let `f` be separated of finite type with fibres of dimension at most `d`. By XVII 5.2.8.1 the
sheaves `R^i f_! F` vanish for `i > 2d`. Consequences:

* 2.1: `R^{2d} f_!` does not change when we remove a closed subset whose fibres have dimension `< d`;
* 2.7.2: `R^{2d} f_! (R^{2e} g_! F) ≅ R^{2(d + e)} (fg)_! F`;
* 3.1.7 (i): `Rf^!` lowers degrees by at most `2d`;
* 3.1.7 (ii): `Rf^!` does not raise the injective dimension.

The coefficients are modules over a constant commutative ring `Λ` in which some `m > 0` is zero.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-! ### A general lemma -/

section Abstract

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
  [F.IsTriangulated] (N : ℤ)
  (hF : ∀ (K : DerivedCategory A) (b : ℤ), K.IsLE b → (F.obj K).IsLE (b + N))

include hF

/-- Let `F` raise degrees by at most `N`, and let `K` live in degrees `≤ b`. Then the cohomology of
`F K` in the top degree `b + N` only depends on the top cohomology of `K`:
`H^{b + N}(F K) ≅ H^N(F (H^b K))`. -/
theorem nonempty_homology_top_iso (K : DerivedCategory A) (b : ℤ) (hK : K.IsLE b) :
    Nonempty ((DerivedCategory.homologyFunctor B (b + N)).obj (F.obj K) ≅
      (DerivedCategory.homologyFunctor B N).obj (F.obj ((DerivedCategory.singleFunctor A 0).obj
        ((DerivedCategory.homologyFunctor A b).obj K)))) := by
  let t := DerivedCategory.TStructure.t (C := A)
  let T := (t.triangleLEGE (b - 1) b (by omega)).obj K
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished (b - 1) b (by omega) K
  have h₁ : T.obj₁.IsLE (b - 1) := t.isLE_truncLE_obj K (b - 1) (b - 1) le_rfl
  have h₃ : T.obj₃.IsGE b := t.isGE_truncGE_obj K b b
  have hiso : ∀ i, b - 1 < i → IsIso ((DerivedCategory.homologyFunctor A i).map T.mor₂) :=
    fun i hi ↦ DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ T hT i (b - 1) h₁ hi
  have h₃' : T.obj₃.IsLE b := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    have := hiso i (by omega)
    exact (DerivedCategory.isZero_of_isLE K b i hi).of_iso
      (asIso ((DerivedCategory.homologyFunctor A i).map T.mor₂)).symm
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ b
  have hb := hiso b (by omega)
  -- `Y` is the top cohomology of `K`
  let eY : (DerivedCategory.homologyFunctor A b).obj K ≅ Y :=
    @asIso _ _ _ _ ((DerivedCategory.homologyFunctor A b).map T.mor₂) hb ≪≫
      (DerivedCategory.homologyFunctor A b).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A b).app Y
  -- `F` applied to the triangle
  have h₄ : IsIso ((DerivedCategory.homologyFunctor B (b + N)).map (F.mapTriangle.obj T).mor₂) :=
    DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ (F.mapTriangle.obj T)
      (F.map_distinguished T hT) (b + N) (b - 1 + N) (hF _ _ h₁) (by omega)
  let e₅ : (DerivedCategory.homologyFunctor B (b + N)).obj (F.obj K) ≅
      (DerivedCategory.homologyFunctor B (b + N)).obj (F.obj T.obj₃) :=
    @asIso _ _ _ _ _ h₄
  let e₆ : F.obj T.obj₃ ≅ (F.obj ((DerivedCategory.singleFunctor A 0).obj Y))⟦-b⟧ :=
    F.mapIso (e ≪≫
      (((DerivedCategory.singleFunctors A).shiftIso (-b) b 0 (by omega)).app Y).symm) ≪≫
      (F.commShiftIso (-b)).app _
  let e₇ : (DerivedCategory.homologyFunctor B (b + N)).obj
      ((F.obj ((DerivedCategory.singleFunctor A 0).obj Y))⟦-b⟧) ≅
      (DerivedCategory.homologyFunctor B N).obj
        (F.obj ((DerivedCategory.singleFunctor A 0).obj Y)) :=
    ((DerivedCategory.homologyFunctor B 0).shiftIso (-b) (b + N) N (by omega)).app _
  exact ⟨e₅ ≪≫ (DerivedCategory.homologyFunctor B (b + N)).mapIso e₆ ≪≫ e₇ ≪≫
    (DerivedCategory.homologyFunctor B N).mapIso
      (F.mapIso ((DerivedCategory.singleFunctor A 0).mapIso eY.symm))⟩

end Abstract

section InjectiveDimension

variable {B : Type*} [Category B] [Abelian B] [HasDerivedCategory B] (L : DerivedCategory B) (n : ℤ)

/-- The complex `L` has injective dimension at most `n`: for every object `M` and every `i > n`,
each map `M[-i] → L` is zero (that is, `Ext^i(M, L) = 0`). -/
def HasInjectiveDimensionAtMost : Prop :=
  ∀ (M : B) (i : ℤ), n < i → ∀ φ : (DerivedCategory.singleFunctor B i).obj M ⟶ L, φ = 0

variable {L n}

/-- If `L` has injective dimension at most `n`, and `K` is bounded and lives in degrees `≥ a > n`,
then every map `K → L` is zero. -/
theorem HasInjectiveDimensionAtMost.eq_zero (h : HasInjectiveDimensionAtMost L n) (a : ℤ)
    (ha : n < a) (k : ℕ) (K : DerivedCategory B) (hK : K.IsGE a) (hK' : K.IsLE (a + k - 1))
    (φ : K ⟶ L) : φ = 0 := by
  induction k generalizing K with
  | zero =>
    have : K.IsLE (a - 1) := by simpa using hK'
    exact (DerivedCategory.TStructure.t.isZero K (a - 1) a (by omega)).eq_of_src _ _
  | succ k ih =>
    let t := DerivedCategory.TStructure.t (C := B)
    let T := (t.triangleLEGE (a + k - 1) (a + k) (by omega)).obj K
    have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished (a + k - 1) (a + k) (by omega) K
    have h₁ : T.obj₁.IsLE (a + k - 1) := t.isLE_truncLE_obj K (a + k - 1) (a + k - 1) le_rfl
    have h₃ : T.obj₃.IsGE (a + k) := t.isGE_truncGE_obj K (a + k) (a + k)
    have h₁' : T.obj₁.IsGE a := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      have := DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ T hT i (a + k) h₃ (by omega)
      exact (DerivedCategory.isZero_of_isGE K a i hi).of_iso
        (@asIso _ _ _ _ _ this)
    have h₃' : T.obj₃.IsLE (a + k) := by
      rw [DerivedCategory.isLE_iff]
      intro i hi
      have := DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ T hT i (a + k - 1) h₁ (by omega)
      exact (DerivedCategory.isZero_of_isLE K (a + (k + 1 : ℕ) - 1) i
        (by push_cast; omega)).of_iso
        (asIso ((DerivedCategory.homologyFunctor B i).map T.mor₂)).symm
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ (a + k)
    obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ T hT φ (ih T.obj₁ h₁' h₁ _)
    have hz : e.inv ≫ ψ = 0 := h Y (a + k) (by omega) _
    have hψ' : ψ = 0 := by rw [← cancel_epi e.inv, hz, comp_zero]
    rw [hψ, hψ']
    exact comp_zero

end InjectiveDimension

variable (Λ : Type) [CommRing Λ] (m : ℕ) (hm : 0 < m) (hΛ : (m : Λ) = 0)

include hm hΛ

/-! ### 2.7: composition -/

/-- XVIII.2.7.2: let `g : X → Y` have fibres of dimension at most `e`, and `f : Y → S` fibres of
dimension at most `d` (both separated of finite type). For a sheaf `F` on `X`,
`R^{2e + 2d} (fg)_! F ≅ R^{2d} f_! (R^{2e} g_! F)`.

SGA takes a torsion sheaf `F`; here `F` is a sheaf of `Λ`-modules, and the schemes are quasi-compact
and quasi-separated. Each functor is computed with any compactification. -/
theorem nonempty_top_lowerShriek_comp_iso {X Y S : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ S)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (jg : CompactificationOf (Over.mk g)) (jf : CompactificationOf (Over.mk f))
    (j : CompactificationOf (Over.mk (g ≫ f))) (e d : ℕ)
    (he : ∀ y : Y, topologicalKrullDim (g.fiber y) ≤ e)
    (hd : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ d) (F : EtaleModules.{u, 0} Λ X) :
    Nonempty ((DerivedCategory.homologyFunctor _ (((2 * e : ℕ) : ℤ) + ((2 * d : ℕ) : ℤ))).obj
        ((derivedLowerShriekUnbounded.{u, 0} (g ≫ f) j Λ).obj
          ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      (DerivedCategory.homologyFunctor _ ((2 * d : ℕ) : ℤ)).obj
        ((derivedLowerShriekUnbounded.{u, 0} f jf Λ).obj ((DerivedCategory.singleFunctor _ 0).obj
          ((DerivedCategory.homologyFunctor _ ((2 * e : ℕ) : ℤ)).obj
            ((derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj
              ((DerivedCategory.singleFunctor _ 0).obj F)))))) := by
  let := derivedLowerShriekUnboundedCommShift.{u, 0} Λ jf
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} Λ jf
  have hK : ((derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj
      ((DerivedCategory.singleFunctor _ 0).obj F)).IsLE ((2 * e : ℕ) : ℤ) := by
    have := ExposeXVII.isLE_lowerShriek Λ m hm hΛ g jg e he
      ((DerivedCategory.singleFunctor _ 0).obj F) 0 inferInstance
    rwa [zero_add] at this
  obtain ⟨i⟩ := nonempty_homology_top_iso (derivedLowerShriekUnbounded.{u, 0} f jf Λ)
    ((2 * d : ℕ) : ℤ) (fun K b hb ↦ ExposeXVII.isLE_lowerShriek Λ m hm hΛ f jf d hd K b hb) _ _ hK
  exact ⟨(DerivedCategory.homologyFunctor _ _).mapIso
    ((derivedLowerShriekUnboundedCompIso Λ ⟨m, hm, hΛ⟩ g f jg jf j).app _) ≪≫ i⟩

/-! ### 2.1: small closed sets -/

/-- XVIII.2.1: let `f : X → S` be separated of finite type, `U ⊆ X` open (inclusion `jU`), with
closed complement `i : Z → X`. Let the fibres of `Z` have dimension at most `e`, and let `K` live in
degrees `≤ 0`, for example a sheaf. For every `q ≥ 2e + 2`, the canonical map
`R^q f_! (jU_! jU^* K) → R^q f_! K` is an isomorphism.

SGA writes `d` for `e + 1` and takes `q = 2d`; there the fibres of `X` have dimension at most `d`,
which is not needed here. The left-hand side is `R^q (f jU)_! jU^* K`, as
`derivedLowerShriekUnboundedRestrictOpenIso` shows. (For `d = 0`, `Z` is empty and there is nothing
to prove.) -/
theorem isIso_lowerShriek_open {X S U Z : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (jU : U ⟶ X)
    [IsOpenImmersion jU] (i : Z ⟶ X) [IsClosedImmersion i]
    (hij : Set.range jU.base = (Set.range i.base)ᶜ) (e : ℕ)
    (he : ∀ s : S, topologicalKrullDim ((i ≫ f).fiber s) ≤ e)
    (K : DerivedCategory (EtaleModules.{u, 0} Λ X)) (hK : K.IsLE 0) (q : ℤ) (hq : 2 * e + 2 ≤ q) :
    IsIso ((DerivedCategory.homologyFunctor _ q).map
      ((derivedLowerShriekUnbounded.{u, 0} f j Λ).map
        (((etaleModuleExtensionByZeroOfRestriction.{u, 0} Λ jU).mapDerivedCategoryTransToId
          (etaleModuleExtensionByZeroAdj.{u, 0} Λ jU).counit).app K))) := by
  obtain ⟨δ, hδ⟩ := exists_distTriang_etaleModuleExtensionByZero_directImage Λ i jU hij K
  let := derivedLowerShriekUnboundedCommShift.{u, 0} Λ j
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} Λ j
  let T := (derivedLowerShriekUnbounded.{u, 0} f j Λ).mapTriangle.obj (Triangle.mk
    (((etaleModuleExtensionByZeroOfRestriction.{u, 0} Λ jU).mapDerivedCategoryTransToId
      (etaleModuleExtensionByZeroAdj.{u, 0} Λ jU).counit).app K)
    (((etaleModuleDirectImageOfInverseImage.{u, 0} Λ i).mapDerivedCategoryTransFromId
      (etaleModuleInverseImageAdj.{u, 0} Λ i).unit).app K) δ)
  have hT : T ∈ distTriang _ :=
    (derivedLowerShriekUnbounded.{u, 0} f j Λ).map_distinguished _ hδ
  -- the third term is `Rh_! i^* K`, `h = f i`, which lives in degrees `≤ 2e`
  have hs : IsSeparated (i ≫ f) := inferInstance
  have hl : LocallyOfFiniteType (i ≫ f) := inferInstance
  have hc : QuasiCompact (i ≫ f) := inferInstance
  have hi : ((etaleModuleDerivedInverseImage.{u, 0} Λ i).obj K).IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    exact (Functor.map_isZero _ (DerivedCategory.isZero_of_isLE K 0 n hn)).of_iso
      (((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryHomologyIso n).app K)
  have h₃ : T.obj₃.IsLE (0 + (2 * e : ℕ)) := by
    have h := ExposeXVII.isLE_lowerShriek Λ m hm hΛ (i ≫ f) (j.restrictClosed i) e he _ 0 hi
    have h' : ((etaleModuleDerivedInverseImage.{u, 0} Λ i ⋙
        derivedLowerShriekUnbounded.{u, 0} (i ≫ f) (j.restrictClosed i) Λ).obj K).IsLE
          (0 + (2 * e : ℕ)) := h
    exact DerivedCategory.TStructure.t.isLE_of_iso
      ((derivedLowerShriekUnboundedRestrictClosedIso.{u, 0} Λ j i).app _ ≪≫
        (derivedLowerShriekUnbounded.{u, 0} f j Λ).mapIso
          ((Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app K)) _
  have hz : ∀ n : ℤ, 2 * e < n → IsZero ((DerivedCategory.homologyFunctor _ n).obj T.obj₃) :=
    fun n hn ↦ DerivedCategory.isZero_of_isLE T.obj₃ (0 + (2 * e : ℕ)) n (by push_cast; omega)
  have hepi : Epi ((DerivedCategory.homologyFunctor _ q).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT q]
    exact (hz q (by omega)).eq_zero_of_tgt _
  have hmono : Mono ((DerivedCategory.homologyFunctor _ q).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (q - 1) q (by omega)]
    exact (hz (q - 1) (by omega)).eq_zero_of_src _
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ q).map T.mor₁)

/-! ### 3.1.7: degrees of `Rf^!` -/

/-- XVIII.3.1.7 (i): let `f : X → S` be separated of finite type with fibres of dimension at most
`d`. If `L` lives in degrees `≥ a`, then `Rf^! L` lives in degrees `≥ a - 2d`. `Rf^!` is any right
adjoint `G` of `Rf_!`. -/
theorem isGE_upperShriek {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ d)
    {G : DerivedCategory (EtaleModules.{u, 0} Λ S) ⥤ DerivedCategory (EtaleModules.{u, 0} Λ X)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f j Λ ⊣ G)
    (L : DerivedCategory (EtaleModules.{u, 0} Λ S)) (a : ℤ) (hL : L.IsGE a) :
    (G.obj L).IsGE (a - (2 * d : ℕ)) :=
  DerivedUpperShriek.isGE_obj_of_adjunction adj ((2 * d : ℕ) : ℤ)
    (fun K c hK ↦ ExposeXVII.isLE_lowerShriek Λ m hm hΛ f j d hd K c hK) L a hL

/-- XVIII.3.1.7 (ii): let `f : X → S` be separated of finite type with fibres of dimension at most
`d`. If `L` has injective dimension at most `n`, so has `Rf^! L`. `Rf^!` is any right adjoint `G`
of `Rf_!`. (SGA asks `L` to be bounded; this is not needed.) -/
theorem hasInjectiveDimensionAtMost_upperShriek {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ d)
    {G : DerivedCategory (EtaleModules.{u, 0} Λ S) ⥤ DerivedCategory (EtaleModules.{u, 0} Λ X)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f j Λ ⊣ G)
    (L : DerivedCategory (EtaleModules.{u, 0} Λ S)) (n : ℤ)
    (hL : HasInjectiveDimensionAtMost L n) : HasInjectiveDimensionAtMost (G.obj L) n := by
  intro M i hi φ
  have h₁ : ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj
      ((DerivedCategory.singleFunctor _ i).obj M)).IsGE i :=
    isGE_derivedLowerShriekUnbounded_obj Λ j _ i
  have h₂ : ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj
      ((DerivedCategory.singleFunctor _ i).obj M)).IsLE (i + (2 * d + 1 : ℕ) - 1) := by
    have h := ExposeXVII.isLE_lowerShriek Λ m hm hΛ f j d hd
      ((DerivedCategory.singleFunctor _ i).obj M) i inferInstance
    have e : i + ((2 * d + 1 : ℕ) : ℤ) - 1 = i + (2 * d : ℕ) := by push_cast; omega
    rwa [e]
  have h : (adj.homEquiv _ L).symm φ = 0 := hL.eq_zero i hi (2 * d + 1) _ h₁ h₂ _
  rw [← (adj.homEquiv _ L).apply_symm_apply φ, h, adj.homAddEquiv_zero]

end SGA.SGA4.ExposeXVIII
