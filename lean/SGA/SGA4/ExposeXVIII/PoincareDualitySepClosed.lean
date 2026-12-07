/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.PoincareDualityComponents
import SGA.SGA4.ExposeXVII.CompactSupportComplexes
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ScalarExtension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

/-!
# SGA 4, Exposé XVIII, 3.2.5 and 3.2.6: Poincaré duality over a separably closed field

Let `k` be separably closed, `N` invertible in `k`, and `f : W → Spec k` smooth of relative dimension `d`,
with `W` noetherian.

* `Rf^!(ℤ/N) ≅ ℤ/N[2d]` (`nonempty_iso_upperShriek_unitSheaf_of_isSepClosed`);
* the same as an adjunction (`exists_trace_forall_bijective_of_isSepClosed`);
* for every sheaf `F` of `ℤ/N`-modules on `W`, the group `Ext^{2d - i}(F, ℤ/N)` is the dual of `H^i_c(W, F)`
  (`exists_trace_forall_existsUnique_ext`).

The first claim is reduced to an algebraic closure `K` of `k` (`PoincareDualityComponents`). The map
`Spec K → Spec k` is a universal homeomorphism, so the étale sheaves on `W` and on `W_K` are the same.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

/-- Let `g : S' → S` be a universal homeomorphism and `f' : X' → S'` the base change of `f`. Then `Rf^!` is
computed on `S'`: `Rf^! K ≅ Rg'_* Rf'^! g^* K`. -/
theorem nonempty_upperShriek_iso_of_universalHomeomorphism (Λ : Type) [CommRing Λ]
    (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0) {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g) [UniversalHomeomorphism g]
    [CompactSpace S] [QuasiSeparatedSpace S] (j : CompactificationOf (Over.mk f))
    {R : DerivedCategory (EtaleModules.{u, 0} Λ S) ⥤ DerivedCategory (EtaleModules.{u, 0} Λ X)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f j Λ ⊣ R)
    {R' : DerivedCategory (EtaleModules.{u, 0} Λ S') ⥤ DerivedCategory (EtaleModules.{u, 0} Λ X')}
    (adj' : derivedLowerShriekUnbounded.{u, 0} f' (j.baseChange sq) Λ ⊣ R')
    (K : DerivedCategory (EtaleModules.{u, 0} Λ S)) :
    Nonempty (R.obj K ≅ (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g').obj
      (R'.obj ((etaleModuleDerivedInverseImage.{u, 0} Λ g).obj K))) := by
  have := etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism.{u, 0} Λ g
  have : (etaleModuleDerivedInverseImage.{u, 0} Λ g).IsEquivalence :=
    Stacks.Injectives.mapDerivedCategory_isEquivalence _
  let a := etaleModuleDerivedInverseImageAdj.{u, 0} Λ g
  let a' := etaleModuleDerivedInverseImageAdj.{u, 0} Λ g'
  have h : IsIso a.unit := inferInstance
  let i := ((adj.comp a).ofNatIsoLeft
    (ExposeXVII.derivedLowerShriekUnboundedBaseChangeIso Λ hΛ sq j)).rightAdjointUniq (a'.comp adj')
  exact ⟨R.mapIso (asIso (a.unit.app K)) ≪≫ i.app _⟩

/-- Pulling back along a universal homeomorphism and pushing forward again changes nothing. -/
theorem nonempty_directImage_inverseImage_iso (Λ : Type) [CommRing Λ] {X S : Scheme.{u}} (g : X ⟶ S)
    [UniversalHomeomorphism g] (K : DerivedCategory (EtaleModules.{u, 0} Λ S)) :
    Nonempty ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g).obj
      ((etaleModuleDerivedInverseImage.{u, 0} Λ g).obj K) ≅ K) := by
  have := etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism.{u, 0} Λ g
  have : (etaleModuleDerivedInverseImage.{u, 0} Λ g).IsEquivalence :=
    Stacks.Injectives.mapDerivedCategory_isEquivalence _
  let a := etaleModuleDerivedInverseImageAdj.{u, 0} Λ g
  have h : IsIso a.unit := inferInstance
  exact ⟨(asIso (a.unit.app K)).symm⟩

variable {k : Type u} [Field k] [IsSepClosed k]

/-- XVIII.3.2.5 for the sheaf `ℤ/N` on `Spec k`, `k` separably closed, `N` invertible in `k`: if
`f : W → Spec k` is smooth of relative dimension `d`, and `W` is noetherian, then `R(ℤ/N) ≅ ℤ/N[2d]` for
every right adjoint `R` of `Rf_!`, computed with any compactification of `f`.

The proof passes to an algebraic closure of `k`: this does not change the étale topology.
SGA: any base, and any sheaf or complex killed by `N`. There is no twist: over `k` it does nothing, once
a root of unity is chosen. -/
theorem nonempty_iso_upperShriek_unitSheaf_of_isSepClosed (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] (jc : CompactificationOf (Over.mk f))
    {R : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N) ⊣ R) :
    Nonempty ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N) ≅ R.obj (pointUnit N k)) := by
  let K := AlgebraicClosure k
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hg : UniversalHomeomorphism g := specMap_universalHomeomorphism_of_isPurelyInseparable k K
  let g' : scalarExtension k K f ⟶ W := scalarExtensionFst k K f
  have hg' : UniversalHomeomorphism g' := scalarExtensionFst_universalHomeomorphism_of_isPurelyInseparable k K f
  let f' : scalarExtension k K f ⟶ Spec (.of K) := pullback.snd f g
  have sq : IsPullback g' f' f g := IsPullback.of_hasPullback f g
  have hf' : SmoothOfRelativeDimension d f' :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback sq inferInstance
  have hW' : TopologicalSpace.NoetherianSpace (scalarExtension k K f) :=
    (hg'.universally_isHomeomorph _ _ _ (IsPullback.of_id_snd (f := g'))).isInducing.noetherianSpace
  have hNK : IsUnit (N : K) := by
    have := hN.map (algebraMap k K)
    rwa [map_natCast] at this
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hN' := exists_natCast_zmod_eq_zero N hN0
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth d f
  have hsep : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  have : CompactSpace W := inferInstance
  have hqc : QuasiCompact f := inferInstance
  have hfin : LocallyOfFiniteType f := inferInstance
  have hsep' : IsSeparated f' := inferInstanceAs (IsSeparated (pullback.snd f g))
  have hqc' : QuasiCompact f' := inferInstanceAs (QuasiCompact (pullback.snd f g))
  have hfin' : LocallyOfFiniteType f' := inferInstanceAs (LocallyOfFiniteType (pullback.snd f g))
  let adj' := @Adjunction.ofIsLeftAdjoint _ _ _ _
    (derivedLowerShriekUnbounded.{u, 0} f' (jc.baseChange sq) (ZMod N))
    ((isLeftAdjoint_derivedLowerShriekUnbounded f' (ZMod N) hN').2 _)
  obtain ⟨i⟩ := nonempty_upperShriek_iso_of_universalHomeomorphism (ZMod N) hN' sq jc adj adj'
    (pointUnit N k)
  obtain ⟨i'⟩ := nonempty_iso_upperShriek_unitSheaf_of_smooth N hNK d f' (jc.baseChange sq) adj'
  obtain ⟨e⟩ := nonempty_directImage_inverseImage_iso (ZMod N) g'
    ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N))
  have c : ∀ {X Y : Scheme.{u}} (h : X ⟶ Y) (n : ℤ), Nonempty
      ((etaleModuleDerivedInverseImage.{u, 0} (ZMod N) h).obj ((singleShift _ n).obj (unitSheaf N)) ≅
        (singleShift _ n).obj (unitSheaf N)) := fun h n =>
    ⟨(mapSingleShiftIso (etaleModuleInverseImage.{u, 0} (ZMod N) h) (unitSheaf N) n).symm ≪≫
      (singleShift _ n).mapIso ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) h).app
        (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N))))⟩
  have c₀ : Nonempty ((etaleModuleDerivedInverseImage.{u, 0} (ZMod N) g).obj (pointUnit N k) ≅
      pointUnit N K) :=
    ⟨((etaleModuleInverseImage.{u, 0} (ZMod N) g).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso
        ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) g).app
          (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N))))⟩
  exact ⟨e.symm ≪≫ (etaleModuleDerivedDirectImageUnbounded.{u, 0} (ZMod N) g').mapIso
    ((c g' _).some ≪≫ i' ≪≫ (Functor.mapIso _ c₀.some.symm)) ≪≫ i.symm⟩

/-- XVIII.3.2.5, the same case, with the adjunction arrow: there is a map `t : Rf_!(ℤ/N[2d]) → ℤ/N` in
the derived category of `Spec k` such that `y ↦ Rf_!(y) ≫ t` is a bijection from `Hom(K, ℤ/N[2d])` to
`Hom(Rf_! K, ℤ/N)`, for every complex `K` of sheaves of `ℤ/N`-modules on `W`.

The differences with SGA are those of `nonempty_iso_upperShriek_unitSheaf_of_isSepClosed`. SGA says that `t`
is the trace map; this is not compared here. -/
theorem exists_trace_forall_bijective_of_isSepClosed (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] (jc : CompactificationOf (Over.mk f)) :
    ∃ t : (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)).obj
        ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N)) ⟶ pointUnit N k,
      ∀ K, Function.Bijective (fun y : K ⟶ (singleShift _ ((2 * d : ℕ) : ℤ)).obj
        (unitSheaf (X := W) N) => (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)).map y ≫ t) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  have : CompactSpace W := inferInstance
  have : QuasiCompact f := inferInstance
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  let adj := @Adjunction.ofIsLeftAdjoint _ _ _ _ (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N))
    ((isLeftAdjoint_derivedLowerShriekUnbounded f (ZMod N) (exists_natCast_zmod_eq_zero N hN0)).2 _)
  obtain ⟨θ⟩ := nonempty_iso_upperShriek_unitSheaf_of_isSepClosed N hN d f jc adj
  refine ⟨(adj.homEquiv _ _).symm θ.hom, fun K => ?_⟩
  have h : (fun y : K ⟶ (singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N) =>
        (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)).map y ≫ (adj.homEquiv _ _).symm θ.hom) =
      (adj.homEquiv _ _).symm ∘ (fun y => y ≫ θ.hom) := by
    funext y
    exact (Adjunction.homEquiv_naturality_left_symm adj y θ.hom).symm
  rw [h]
  exact (Equiv.bijective _).comp ((isIso_iff_yoneda_map_bijective θ.hom).1 inferInstance K)

/-- XVIII.3.2.6 (3.2.6.2) in terms of `Ext`, for every sheaf `F` of `ℤ/N`-modules on `W`. Let `k` be separably
closed, `N` invertible in `k`, `W` smooth over `k` of dimension `d` and noetherian, and `j : W → X` a
compactification, so that `H^i_c(W, F) = H^i(X, j_! F) = Ext^i(ℤ/N, j_! F)`. There is a linear form `t` on
`H^{2d}_c(W, ℤ/N)` such that, for `i + j = 2d`, every map of groups `H^i_c(W, F) → ℤ/N` is
`x ↦ t(x ∘ j_! y)` for exactly one `y` in `Ext^j(F, ℤ/N)`.

SGA: `k` algebraically closed, `F` lisse, and `H^j(W, F^∨)` in place of `Ext^j(F, ℤ/N)` (for `F` lisse they are the
same, since `ℤ/N` is an injective `ℤ/N`-module; this step is not done here). -/
theorem exists_trace_forall_existsUnique_ext (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] (jc : CompactificationOf (Over.mk f)) :
    ∃ t : Ext (unitSheaf (X := jc.space) N)
        ((etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion).obj (unitSheaf (X := W) N))
          (2 * d) →+ ZMod N,
      ∀ (F : EtaleModules.{u, 0} (ZMod N) W) (i j : ℕ) (h : i + j = 2 * d)
        (φ : Ext (unitSheaf (X := jc.space) N)
          ((etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion).obj F) i →+ ZMod N),
        ∃! y : Ext F (unitSheaf (X := W) N) j, ∀ x,
          t (x.comp (y.mapExactFunctor (etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion)) h) =
            φ x := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  obtain ⟨t, ht⟩ := exists_trace_forall_bijective_of_isSepClosed N hN d f jc
  obtain ⟨c⟩ := nonempty_end_pointUnit k N
  let G := etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion
  let Φ := derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)
  let O' := pointUnit N k
  let O := unitSheaf (X := jc.space) N
  let := derivedLowerShriekUnboundedCommShift.{u, 0} (ZMod N) jc
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} (ZMod N) jc
  have hΦ : Φ.Additive := inferInstance
  have hO' := bijective_homCompPairing_pointUnit k N
  let ψ := derivedLowerShriekUnboundedIsoMapDerivedCategory.{u, 0} (ZMod N) jc
  let adj' := etaleModuleDerivedInverseImageAdj.{u, 0} (ZMod N) jc.toBase
  have hL : (etaleModuleDerivedInverseImage.{u, 0} (ZMod N) jc.toBase).Additive := inferInstance
  let e : (DerivedCategory.singleFunctor _ 0).obj O ≅
      (etaleModuleDerivedInverseImage.{u, 0} (ZMod N) jc.toBase).obj O' :=
    (DerivedCategory.singleFunctor _ 0).mapIso
        ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) jc.toBase).symm.app
          (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)))) ≪≫
      (((etaleModuleInverseImage.{u, 0} (ZMod N) jc.toBase).mapDerivedCategorySingleFunctor
        0).symm.app (unitSheaf (X := Spec (.of k)) N))
  -- the group `Ext^n(O, j_! F)` is `Hom(O', Rf_! F[n])`
  let ex : ∀ (F : EtaleModules.{u, 0} (ZMod N) W) (n : ℕ), Ext O (G.obj F) n ≃+
      (O' ⟶ Φ.obj ((singleShift _ (n : ℤ)).obj F)) := fun F n =>
    (AddEquiv.mk' (Ext.homEquiv.trans (Equiv.ofBijective _ ((isIso_iff_yoneda_map_bijective
      (mapSingleShiftIso G F (n : ℤ)).hom).1 inferInstance _)))
      (fun x x' => by
        show (x + x').hom ≫ _ = x.hom ≫ _ + x'.hom ≫ _
        rw [Ext.add_hom, Preadditive.add_comp])).trans
      (homTransfer adj' ψ e ((singleShift _ (n : ℤ)).obj F)).symm
  let τ : (O' ⟶ Φ.obj ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N))) →+ ZMod N :=
    c.symm.toAddMonoidHom.comp (AddMonoidHom.mk' (fun x => x ≫ t) (fun x x' => Preadditive.add_comp _ _ _ _ _ _))
  refine ⟨τ.comp (ex _ _).toAddMonoidHom, fun F i j h φ => ?_⟩
  let ey : Ext F (unitSheaf (X := W) N) j ≃ ((singleShift _ (i : ℤ)).obj F ⟶
      (singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N)) :=
    Ext.homEquiv.trans (Equiv.ofBijective _ (bijective_shift_map
      ((DerivedCategory.singleFunctor _ 0).obj F) ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf N))
        (i := (i : ℤ)) (j := (j : ℤ)) (N := ((2 * d : ℕ) : ℤ)) (by omega)))
  have hcompat : ∀ (x : Ext O (G.obj F) i) (y : Ext F (unitSheaf (X := W) N) j),
      ex _ _ (x.comp (y.mapExactFunctor G) h) = ex F i x ≫ Φ.map (ey y) := by
    intro x y
    apply (homTransfer adj' ψ e _).injective
    rw [homTransfer_comp]
    refine ((homTransfer adj' ψ e _).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ G.mapDerivedCategory.map (ey y))
      ((homTransfer adj' ψ e _).apply_symm_apply _).symm)
    exact comp_mapExactFunctor_hom G h x y
  -- maps `(O' ⟶ Rf_! F[i]) → ℤ/N` are the same as maps `F[i] → ℤ/N[2d]`
  have hbij : ∀ φ' : (O' ⟶ Φ.obj ((singleShift _ (i : ℤ)).obj F)) →+ ZMod N,
      ∃! y' : (singleShift _ (i : ℤ)).obj F ⟶ (singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N),
        ∀ x, τ (x ≫ Φ.map y') = φ' x := by
    intro φ'
    obtain ⟨y', hy', huniq⟩ := ((hO' _).comp (ht ((singleShift _ (i : ℤ)).obj F))).existsUnique
      (c.toAddMonoidHom.comp φ')
    refine ⟨y', fun x => ?_, fun y'' h'' => huniq y'' ?_⟩
    · have h1 : x ≫ (Φ.map y' ≫ t) = c (φ' x) := DFunLike.congr_fun hy' x
      show c.symm ((x ≫ Φ.map y') ≫ t) = φ' x
      rw [Category.assoc, h1, AddEquiv.symm_apply_apply]
    · ext x
      have h1 : c.symm ((x ≫ Φ.map y'') ≫ t) = φ' x := h'' x
      rw [AddEquiv.symm_apply_eq, Category.assoc] at h1
      exact h1
  obtain ⟨y', hy', huniq⟩ := hbij (φ.comp (ex F i).symm.toAddMonoidHom)
  refine ⟨ey.symm y', fun x => ?_, fun y'' h'' => ?_⟩
  · show τ (ex _ _ (x.comp ((ey.symm y').mapExactFunctor G) h)) = φ x
    rw [hcompat, Equiv.apply_symm_apply, hy']
    exact congrArg φ ((ex F i).symm_apply_apply x)
  · rw [Equiv.eq_symm_apply]
    refine huniq _ fun x => ?_
    have h1 : τ (ex _ _ (((ex F i).symm x).comp (y''.mapExactFunctor G) h)) = φ ((ex F i).symm x) :=
      h'' _
    rw [hcompat, AddEquiv.apply_symm_apply] at h1
    exact h1

end SGA.SGA4.ExposeXVIII
