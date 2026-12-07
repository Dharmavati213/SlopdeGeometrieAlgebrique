/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The edge map of the spectral sequence of a composed functor

Let `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` be additive functors of abelian categories, with `G` left exact.
There is a natural map `Rⁿ(F ⋙ G)(X) ⟶ G(RⁿF(X))`, the edge map of the spectral sequence
`RᵖG(RᵠF(X)) ⇒ Rᵖ⁺ᵠ(F ⋙ G)(X)` ([Stacks, Tag 015M]). It is constructed here without the spectral
sequence.

* `ShortComplex.mapHomologyEdge`: the map `H(G(S)) ⟶ G(H(S))` for a left exact `G`.
* `HomologicalComplex.isIso_mapHomologyEdge`: `Hⁿ(G(K)) ⟶ G(Hⁿ(K))` is an isomorphism for a complex
  `K` of `G`-acyclic objects with `G`-acyclic cohomology in degrees `< n`. Acyclicity is a class of
  objects with three properties (`IsAcyclicClassFor`).
* `Functor.rightDerivedEdge`, `Functor.isIso_rightDerivedEdge_app`: the edge map of a composed
  functor, and the case where it is an isomorphism.
-/

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} [Category.{v₁} A] [Category.{v₂} B]
  [Category.{v₃} C] [Abelian A] [Abelian B] [Abelian C]

namespace ShortComplex

variable (S : ShortComplex B) (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]

/-- A left exact functor preserves cycles. -/
def mapCyclesEdge : (S.map G).cycles ≅ G.obj S.cycles :=
  (S.map G).cyclesIsKernel.conePointUniqueUpToIso (KernelFork.mapIsLimit _ S.cyclesIsKernel G)

@[reassoc (attr := simp)]
theorem mapCyclesEdge_hom_map_iCycles :
    (S.mapCyclesEdge G).hom ≫ G.map S.iCycles = (S.map G).iCycles :=
  (S.map G).cyclesIsKernel.conePointUniqueUpToIso_hom_comp
    (KernelFork.mapIsLimit _ S.cyclesIsKernel G) WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem toCycles_mapCyclesEdge_hom :
    (S.map G).toCycles ≫ (S.mapCyclesEdge G).hom = G.map S.toCycles := by
  rw [← cancel_mono (G.map S.iCycles), Category.assoc, mapCyclesEdge_hom_map_iCycles, toCycles_i,
    ← G.map_comp, toCycles_i]
  rfl

/-- The map `H(G(S)) ⟶ G(H(S))` for a left exact functor `G`. -/
def mapHomologyEdge : (S.map G).homology ⟶ G.obj S.homology :=
  (S.map G).descHomology ((S.mapCyclesEdge G).hom ≫ G.map S.homologyπ) (by
    rw [toCycles_mapCyclesEdge_hom_assoc, ← G.map_comp, toCycles_comp_homologyπ, G.map_zero])

@[reassoc (attr := simp)]
theorem homologyπ_mapHomologyEdge :
    (S.map G).homologyπ ≫ S.mapHomologyEdge G = (S.mapCyclesEdge G).hom ≫ G.map S.homologyπ :=
  (S.map G).π_descHomology _ _

variable {S} in
@[reassoc]
theorem mapCyclesEdge_naturality {T : ShortComplex B} (φ : S ⟶ T) :
    cyclesMap (G.mapShortComplex.map φ) ≫ (T.mapCyclesEdge G).hom =
      (S.mapCyclesEdge G).hom ≫ G.map (cyclesMap φ) := by
  rw [← cancel_mono (G.map T.iCycles)]
  simp only [Category.assoc, mapCyclesEdge_hom_map_iCycles, ← G.map_comp, cyclesMap_i]
  rw [G.map_comp, mapCyclesEdge_hom_map_iCycles_assoc]
  exact cyclesMap_i (G.mapShortComplex.map φ)

variable {S} in
@[reassoc]
theorem mapHomologyEdge_naturality {T : ShortComplex B} (φ : S ⟶ T) :
    homologyMap (G.mapShortComplex.map φ) ≫ T.mapHomologyEdge G =
      S.mapHomologyEdge G ≫ G.map (homologyMap φ) := by
  rw [← cancel_epi (S.map G).homologyπ]
  have h : (S.map G).homologyπ ≫ homologyMap (G.mapShortComplex.map φ) =
      cyclesMap (G.mapShortComplex.map φ) ≫ (T.map G).homologyπ :=
    homologyπ_naturality (G.mapShortComplex.map φ)
  rw [reassoc_of% h, homologyπ_mapHomologyEdge, mapCyclesEdge_naturality_assoc,
    homologyπ_mapHomologyEdge_assoc, ← G.map_comp, ← G.map_comp, homologyπ_naturality]

theorem toCycles_homologyπ_exact :
    (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ).Exact :=
  exact_of_g_is_cokernel _ S.homologyIsCokernel

/-- If `G` keeps the exact sequence `X₁ → Z → H → 0` exact, then `H(G(S)) ≅ G(H(S))`. -/
theorem isIso_mapHomologyEdge [Epi (G.map S.homologyπ)]
    (h : ((ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ).map G).Exact) :
    IsIso (S.mapHomologyEdge G) := by
  have : Epi ((ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ).map G).g :=
    inferInstanceAs (Epi (G.map S.homologyπ))
  let d : G.obj S.homology ⟶ (S.map G).homology :=
    h.desc ((S.mapCyclesEdge G).inv ≫ (S.map G).homologyπ) (by
      change G.map S.toCycles ≫ _ = 0
      rw [← toCycles_mapCyclesEdge_hom, Category.assoc, Iso.hom_inv_id_assoc,
        toCycles_comp_homologyπ])
  have hd : G.map S.homologyπ ≫ d = (S.mapCyclesEdge G).inv ≫ (S.map G).homologyπ := h.g_desc _ _
  refine ⟨d, ?_, ?_⟩
  · rw [← cancel_epi (S.map G).homologyπ, homologyπ_mapHomologyEdge_assoc, hd]
    simp
  · rw [← cancel_epi (G.map S.homologyπ), reassoc_of% hd, homologyπ_mapHomologyEdge]
    simp

end ShortComplex

/-- A class `P` of objects that behaves like the `G`-acyclic objects: it contains `0`, it is stable
under extensions and under quotients by members, and `G` keeps short exact sequences with kernel in
`P` exact on the right. -/
structure IsAcyclicClassFor (P : ObjectProperty B) (G : B ⥤ C) : Prop where
  zero : ∀ X : B, IsZero X → P X
  extension : ∀ S : ShortComplex B, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂
  quotient : ∀ S : ShortComplex B, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃
  epi : ∀ S : ShortComplex B, S.ShortExact → P S.X₁ → Epi (G.map S.g)

namespace HomologicalComplex

variable (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]

/-- The boundaries `Bⁿ ⊆ Zⁿ` of a complex, as the kernel of `Zⁿ ⟶ Hⁿ`. -/
abbrev boundariesObj (n : ℕ) : B := kernel (K.homologyπ n)

/-- `0 → Bⁿ → Zⁿ → Hⁿ → 0`. -/
theorem boundaries_shortExact (n : ℕ) :
    (ShortComplex.mk (kernel.ι (K.homologyπ n)) (K.homologyπ n) (kernel.condition _)).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := inferInstance
  epi_g := inferInstance

/-- The map `K^m ⟶ Bⁿ`, `m + 1 = n`. -/
def toBoundaries (m n : ℕ) : K.X m ⟶ K.boundariesObj n :=
  kernel.lift _ (K.toCycles m n) (K.toCycles_comp_homologyπ m n)

@[reassoc (attr := simp)]
theorem toBoundaries_ι (m n : ℕ) :
    K.toBoundaries m n ≫ kernel.ι (K.homologyπ n) = K.toCycles m n := kernel.lift_ι _ _ _

instance epi_toBoundaries (n : ℕ) : Epi (K.toBoundaries n (n + 1)) := by
  have h : (ShortComplex.mk (K.toCycles n (n + 1)) (K.homologyπ (n + 1))
      (K.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel n (n + 1) (by simp))
  exact h.epi_kernelLift

/-- `0 → Zⁿ → Kⁿ → Bⁿ⁺¹ → 0`. -/
theorem cycles_shortExact (n : ℕ) :
    (ShortComplex.mk (K.iCycles n) (K.toBoundaries n (n + 1)) (by
      rw [← cancel_mono (kernel.ι (K.homologyπ (n + 1)))]
      simp [← cancel_mono (K.iCycles (n + 1))])).ShortExact where
  exact := by
    have h : (ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (by simp)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n + 1) (by simp))
    refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := ShortComplex.mk (K.iCycles n)
      (K.toBoundaries n (n + 1)) _) (S₂ := ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) _)
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι _ ≫ K.iCycles (n + 1) }).mpr h
  mono_f := inferInstance
  epi_g := inferInstance

variable {K G} {P : ObjectProperty B} (hP : IsAcyclicClassFor P G)
include hP

omit [Abelian C] [G.Additive] [PreservesFiniteLimits G] in
/-- Cycles in degree `n` are acyclic if the objects and the cohomology up to degree `n` are. -/
theorem cycles_mem_of_isAcyclicClassFor (hK : ∀ q, P (K.X q)) (n : ℕ)
    (hH : ∀ q ≤ n, P (K.homology q)) : P (K.cycles n) ∧ P (K.boundariesObj (n + 1)) := by
  suffices h : P (K.cycles n) from ⟨h, hP.quotient _ (K.cycles_shortExact n) h (hK n)⟩
  induction n with
  | zero =>
    have h0 : IsZero (K.boundariesObj 0) := by
      have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (ComplexShape.up ℕ |>.prev 0) 0 rfl (by simp)
      exact isZero_kernel_of_mono _
    exact hP.extension _ (K.boundaries_shortExact 0) (hP.zero _ h0) (hH 0 le_rfl)
  | succ n ih =>
    exact hP.extension _ (K.boundaries_shortExact (n + 1))
      (hP.quotient _ (K.cycles_shortExact n) (ih fun q hq ↦ hH q (hq.trans n.le_succ)) (hK n))
      (hH (n + 1) le_rfl)

/-- `Hⁿ(G(K)) ≅ G(Hⁿ(K))` if the objects of `K`, and its cohomology in degrees `< n`, are acyclic. -/
theorem isIso_mapHomologyEdge (hK : ∀ q, P (K.X q)) (n : ℕ) (hH : ∀ q < n, P (K.homology q)) :
    IsIso ((K.sc n).mapHomologyEdge G) := by
  have hB : P (K.boundariesObj n) := by
    cases n with
    | zero =>
      have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (ComplexShape.up ℕ |>.prev 0) 0 rfl (by simp)
      exact hP.zero _ (isZero_kernel_of_mono _)
    | succ n => exact (cycles_mem_of_isAcyclicClassFor hP hK n fun q hq ↦ hH q (by omega)).2
  have : Epi (G.map (K.sc n).homologyπ) := hP.epi _ (K.boundaries_shortExact n) hB
  refine (K.sc n).isIso_mapHomologyEdge G ?_
  have hex : ((ShortComplex.mk (kernel.ι (K.homologyπ n)) (K.homologyπ n)
      (kernel.condition _)).map G).Exact :=
    (ShortComplex.ShortExact.mk' (K.boundaries_shortExact n).exact inferInstance
      inferInstance).exact.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have hepi : Epi (G.map (K.toBoundaries ((ComplexShape.up ℕ).prev n) n)) := by
    cases n with
    | zero =>
      have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (ComplexShape.up ℕ |>.prev 0) 0 rfl (by simp)
      exact (IsZero.epi (G.map_isZero (isZero_kernel_of_mono (K.homologyπ 0))) _)
    | succ n =>
      rw [CochainComplex.prev_nat_succ]
      exact hP.epi _ (K.cycles_shortExact n)
        (cycles_mem_of_isAcyclicClassFor hP hK n fun q hq ↦ hH q (by omega)).1
  let φ : (ShortComplex.mk (K.sc n).toCycles (K.sc n).homologyπ
      (K.sc n).toCycles_comp_homologyπ).map G ⟶ (ShortComplex.mk (kernel.ι (K.homologyπ n))
      (K.homologyπ n) (kernel.condition _)).map G :=
    { τ₁ := G.map (K.toBoundaries ((ComplexShape.up ℕ).prev n) n)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        refine (G.map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact congrArg G.map (K.toBoundaries_ι _ n)
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  have h₁ : Epi φ.τ₁ := hepi
  have h₂ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h₃ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hex

end HomologicalComplex

namespace Functor

variable [HasInjectiveResolutions A] (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits G]

/-- The edge map `Rⁿ(F ⋙ G)(X) ⟶ G(RⁿF(X))`, computed with an injective resolution. -/
def rightDerivedEdgeOf {X : A} (I : InjectiveResolution X) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ⟶ G.obj ((F.rightDerived n).obj X) :=
  (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
    (((F.mapHomologicalComplex _).obj I.cocomplex).sc n).mapHomologyEdge G ≫
    G.map (I.isoRightDerivedObj F n).inv

theorem rightDerivedEdgeOf_naturality {X Y : A} (f : X ⟶ Y) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫ F.rightDerivedEdgeOf G J n =
      F.rightDerivedEdgeOf G I n ≫ G.map ((F.rightDerived n).map f) := by
  have w := InjectiveResolution.desc_commutes_zero f J I
  have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J
    (InjectiveResolution.desc f J I) w (F ⋙ G) n
  have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality f I J
    (InjectiveResolution.desc f J I) w F n
  have h3 := ShortComplex.mapHomologyEdge_naturality G
    ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n).map
      ((F.mapHomologicalComplex _).map (InjectiveResolution.desc f J I)))
  have h2' := (G.map_comp _ _).symm.trans ((congrArg G.map h2).trans (G.map_comp _ _))
  simp only [rightDerivedEdgeOf, Category.assoc]
  rw [reassoc_of% h1]
  refine congrArg ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ G.map (J.isoRightDerivedObj F n).inv) h3).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (ShortComplex.mapHomologyEdge _ G ≫ ·) h2'.symm).trans (Category.assoc _ _ _).symm

/-- The edge map `Rⁿ(F ⋙ G) ⟶ RⁿF ⋙ G` of the spectral sequence of a composed functor. -/
def rightDerivedEdge (n : ℕ) : (F ⋙ G).rightDerived n ⟶ F.rightDerived n ⋙ G where
  app X := F.rightDerivedEdgeOf G (injectiveResolution X) n
  naturality _ _ f := F.rightDerivedEdgeOf_naturality G f _ _ n

theorem rightDerivedEdge_app_eq {X : A} (I : InjectiveResolution X) (n : ℕ) :
    (F.rightDerivedEdge G n).app X = F.rightDerivedEdgeOf G I n := by
  have h := F.rightDerivedEdgeOf_naturality G (𝟙 X) I (injectiveResolution X) n
  rw [Functor.map_id, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h

/-- The edge map is an isomorphism in degree `n` if `F` sends injective objects to acyclic ones and
`RᵠF(X)` is acyclic for `q < n`. -/
theorem isIso_rightDerivedEdge_app {P : ObjectProperty B} (hP : IsAcyclicClassFor P G)
    [P.IsClosedUnderIsomorphisms] (hF : ∀ I : A, Injective I → P (F.obj I)) (X : A) (n : ℕ)
    (hX : ∀ q < n, P ((F.rightDerived q).obj X)) : IsIso ((F.rightDerivedEdge G n).app X) := by
  let I := injectiveResolution X
  have h := HomologicalComplex.isIso_mapHomologyEdge
    (K := (F.mapHomologicalComplex _).obj I.cocomplex) hP
    (fun q ↦ hF _ (I.injective q)) n
    fun q hq ↦ P.prop_of_iso (I.isoRightDerivedObj F q) (hX q hq)
  rw [rightDerivedEdge_app_eq F G I, rightDerivedEdgeOf]
  have h' : IsIso ((((F.mapHomologicalComplex _).obj I.cocomplex).sc n).mapHomologyEdge G ≫
    G.map (I.isoRightDerivedObj F n).inv) :=
    IsIso.comp_isIso' h (G.mapIso (I.isoRightDerivedObj F n).symm).isIso_hom
  exact IsIso.comp_isIso' (I.isoRightDerivedObj (F ⋙ G) n).isIso_hom h'

end Functor

end CategoryTheory
