/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXIV.FiniteCohomology
import SGA.SGA4.ExposeXVIII.AffineEtaleGenerators
import SGA.SGA4.ExposeXVIII.ConstructibleDuality
import SGA.SGA4.ExposeXVIII.DualityAndAdjoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CohomologicalBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseCohomologicalDimension

/-!
# SGA 4, Exposé XVIII, 3.2.5: Poincaré duality over an algebraically closed field

Let `k` be algebraically closed, `ℓ` a prime invertible in `k`, and `f : W → Spec k` smooth of relative
dimension `d`, with `W` irreducible. Then `Rf^!(ℤ/ℓ) ≅ ℤ/ℓ[2d]` (`nonempty_iso_upperShriek_unitSheaf`).
This is SGA's theorem for the base `Spec k` and the sheaf `ℤ/ℓ` on it.

The differences with SGA are in the docstrings.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

/-! ### Linear algebra -/

section LinearAlgebra

variable {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- If a pairing of two `ℤ/ℓ`-vector spaces identifies `V` with the dual of `W`, and `V` is finite, then
it identifies `W` with the dual of `V`. -/
theorem existsUnique_of_bijective_of_finite_module [Module (ZMod ℓ) V] [Module (ZMod ℓ) W] [Finite V]
    (b : V →+ (W →+ ZMod ℓ)) (hb : Function.Bijective b) (φ : V →+ ZMod ℓ) :
    ∃! w : W, ∀ v, b v w = φ v := by
  have hadd : ∀ v v' : V, (b (v + v')).toZModLinearMap ℓ =
      (b v).toZModLinearMap ℓ + (b v').toZModLinearMap ℓ := by
    intro v v'
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.add_apply, AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.coe_toZModLinearMap,
      AddMonoidHom.coe_toZModLinearMap, map_add, AddMonoidHom.add_apply]
  let B : V →ₗ[ZMod ℓ] (W →ₗ[ZMod ℓ] ZMod ℓ) :=
    (AddMonoidHom.mk' (fun v => (b v).toZModLinearMap ℓ) hadd).toZModLinearMap ℓ
  have hBapp : ∀ v w, B v w = b v w := fun v w => by
    simp only [B, AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.mk'_apply]
  have hB : Function.Bijective B := by
    constructor
    · intro v v' h
      apply hb.1
      ext w
      rw [← hBapp, ← hBapp, h]
    · intro g
      obtain ⟨v, hv⟩ := hb.2 g.toAddMonoidHom
      refine ⟨v, LinearMap.ext fun w => ?_⟩
      rw [hBapp, hv]
      rfl
  let e : V ≃ₗ[ZMod ℓ] Module.Dual (ZMod ℓ) W := LinearEquiv.ofBijective B hB
  have h0 : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  have h1 : Module.Finite (ZMod ℓ) (Module.Dual (ZMod ℓ) W) := Module.Finite.equiv e
  have h2 : Module.Finite (ZMod ℓ) W := (Module.finite_dual_iff (ZMod ℓ)).1 h1
  let E : W ≃ₗ[ZMod ℓ] Module.Dual (ZMod ℓ) V := (Module.evalEquiv (ZMod ℓ) W).trans e.dualMap
  have hE : ∀ w v, E w v = b v w := fun w v => hBapp v w
  refine ⟨E.symm (φ.toZModLinearMap ℓ), fun v => ?_, fun w hw => ?_⟩
  · rw [← hE, LinearEquiv.apply_symm_apply, AddMonoidHom.coe_toZModLinearMap]
  · rw [LinearEquiv.eq_symm_apply]
    refine LinearMap.ext fun v => ?_
    rw [hE, hw, AddMonoidHom.coe_toZModLinearMap]

/-- If a pairing of two groups killed by `ℓ` identifies `V` with the dual of `W`, and `V` is finite,
then it identifies `W` with the dual of `V`. -/
theorem existsUnique_of_bijective_of_finite [Finite V] (hV : ∀ v : V, ℓ • v = 0)
    (hW : ∀ w : W, ℓ • w = 0) (b : V →+ (W →+ ZMod ℓ)) (hb : Function.Bijective b)
    (φ : V →+ ZMod ℓ) : ∃! w : W, ∀ v, b v w = φ v :=
  @existsUnique_of_bijective_of_finite_module ℓ _ V W _ _ (AddCommGroup.zmodModule hV)
    (AddCommGroup.zmodModule hW) _ b hb φ

end LinearAlgebra

/-! ### Finiteness -/

section Finite

variable (ℓ : ℕ)

/-- `Ext` groups of sheaves of `ℤ/ℓ`-modules are killed by `ℓ`. -/
theorem nsmul_ext_eq_zero {X : Scheme.{u}} {F G : EtaleModules.{u, 0} (ZMod ℓ) X} {q : ℕ}
    (x : Ext F G q) : ℓ • x = 0 := by
  have h : ℓ • (𝟙 G) = 0 := by
    rw [nsmul_id_sheaf_zmod_eq G (a := ℓ) (b := 0) (by simp), zero_smul]
  have h1 : (Ext.mk₀ (ℓ • 𝟙 G) : Ext G G 0) = ℓ • Ext.mk₀ (𝟙 G) :=
    map_nsmul (Ext.addEquiv₀ (X := G) (Y := G)).symm ℓ (𝟙 G)
  have h2 : x.comp (ℓ • Ext.mk₀ (𝟙 G)) (add_zero q) = ℓ • x.comp (Ext.mk₀ (𝟙 G)) (add_zero q) :=
    map_nsmul (Ext.bilinearComp _ _ _ _ _ _ (add_zero q) x) ℓ (Ext.mk₀ (𝟙 G))
  rw [Ext.comp_mk₀_id, ← h1, h, Ext.mk₀_zero, Ext.comp_zero] at h2
  exact h2.symm

variable [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

/-- `H^q(X, F) = Ext^q(ℤ/ℓ, F)` is finite for `X` proper over `k` and `F` constructible. -/
theorem finite_ext_unitSheaf {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (F : EtaleModules.{u, 0} (ZMod ℓ) X) (hF : IsConstructibleEtaleModule (ZMod ℓ) F) (q : ℕ) :
    Finite (Ext (unitSheaf (X := X) ℓ) F q) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hFt : IsTorsionEtaleModule (ZMod ℓ) X F := fun V x =>
    ⟨⊤, X.smallEtaleTopology.top_mem V, fun W g _ => ⟨ℓ, (Fact.out : ℓ.Prime).pos, by
      rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]⟩⟩
  have h := ExposeXIV.module_finite_rightDerived_etaleModuleGlobalSections_of_isProper p (ZMod ℓ) F hF
    hFt q
  have h2 : Finite (((etaleModuleGlobalSections.{u, 0} (ZMod ℓ) X).rightDerived q).obj F) :=
    Module.finite_of_finite (ZMod ℓ)
  have h3 : Finite (((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} (ZMod ℓ))).rightDerived q ⋙
      forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1}).obj F) := h2
  exact Finite.of_equiv _ (((Stacks.Cohomology.GlobalSections.extConstantModuleSheafIsoRightDerived
    (ZMod ℓ) X.smallEtaleTopology q).app F).addCommGroupIsoToAddEquiv.symm.toEquiv)

end Finite

/-! ### The theorem -/

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

/-- `W` is smooth irreducible of dimension `d` over `k`. For a constructible sheaf `F` on `W`, every
linear form on `H^i_c(W, F)` is `x ↦ t (x ∘ j_! y)` for exactly one `y ∈ Ext^j(F, ℤ/ℓ)`, `i + j = 2d`. -/
theorem existsUnique_ext_constructible (hℓ : IsUnit (ℓ : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    (hdim : topologicalKrullDim jc.space ≤ d)
    (t : Ext (unitSheaf (X := jc.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
        (2 * d) →+ ZMod ℓ) (ht : Function.Injective t) (F : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hF : IsConstructibleEtaleModule (ZMod ℓ) F) (i j : ℕ) (h : i + j = 2 * d)
    (φ : Ext (unitSheaf (X := jc.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj F) i →+ ZMod ℓ) :
    ∃! y : Ext F (unitSheaf (X := W) ℓ) j, ∀ x,
      t (x.comp (y.mapExactFunctor (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion)) h) =
        φ x := by
  have : CompactSpace jc.space := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := jc.toBase) Set.univ isOpen_univ
      isCompact_univ⟩
  have : IsLocallyNoetherian jc.space := LocallyOfFiniteType.isLocallyNoetherian jc.toBase
  have : IsNoetherian jc.space := ⟨⟩
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have : CompactSpace (Over.mk f).left := inferInstanceAs (CompactSpace W)
  obtain ⟨hPD, -⟩ := isDualityPerfect_constructible ℓ hℓ d W f jc hdim t ht F hF
  have hfin := finite_ext_unitSheaf ℓ jc.toBase _
    (isConstructibleEtaleModule_etaleModuleExtensionByZero (ZMod ℓ) jc.immersion F hF) i
  obtain ⟨w, hw, hw'⟩ := existsUnique_of_bijective_of_finite (nsmul_ext_eq_zero ℓ)
    (nsmul_ext_eq_zero ℓ) _ (hPD i j h) φ
  obtain ⟨y, hy⟩ := (bijective_mapExactFunctor_extensionByZero f jc ℓ (unitSheaf (X := W) ℓ) F j).2 w
  refine ⟨y, fun x => ?_, fun y' hy' => ?_⟩
  · rw [← hw x, ← hy]
    rfl
  · apply (bijective_mapExactFunctor_extensionByZero f jc ℓ (unitSheaf (X := W) ℓ) F j).1
    exact (hw' _ hy').trans hy.symm

/-- The sheaf `ℤ/ℓ` on `Spec k`, as an object of the derived category. -/
noncomputable abbrev pointObject (k : Type u) [Field k] :
    DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))) :=
  (DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := Spec (.of k)) ℓ)

variable (k) in
omit [IsAlgClosed k] in
/-- The endomorphisms of `ℤ/ℓ` on `Spec k` form a group isomorphic to `ℤ/ℓ`. -/
theorem nonempty_end_pointObject :
    Nonempty (ZMod ℓ ≃+ (pointObject ℓ k ⟶ pointObject ℓ k)) := by
  have hp : ℓ.Prime := Fact.out
  let e : Ext (unitSheaf (X := Spec (.of k)) ℓ) (unitSheaf (X := Spec (.of k)) ℓ) 0 ≃+
      (pointObject ℓ k ⟶ pointObject ℓ k) :=
    Ext.addEquiv₀.trans (AddEquiv.ofBijective
      ((DerivedCategory.singleFunctor (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))) 0).mapAddHom)
      ⟨(DerivedCategory.singleFunctor _ 0).map_injective, (DerivedCategory.singleFunctor _ 0).map_surjective⟩)
  have hcard : Nat.card (pointObject ℓ k ⟶ pointObject ℓ k) = ℓ := by
    rw [← Nat.card_congr e.toEquiv]
    exact LevelChange.natCard_ext_zero_unitSheaf ℓ
  have : IsAddCyclic (pointObject ℓ k ⟶ pointObject ℓ k) := isAddCyclic_of_prime_card hcard
  have hc : Nat.card (pointObject ℓ k ⟶ pointObject ℓ k) = Nat.card (ZMod ℓ) := by
    rw [hcard, Nat.card_zmod]
  exact ⟨(addEquivOfAddCyclicCardEq hc.symm)⟩

/-- XVIII.3.2.5, for the base `Spec k` (`k` algebraically closed), the sheaf `ℤ/ℓ` on it, and `ℓ` prime
and invertible in `k`: if `f : W → Spec k` is smooth of relative dimension `d`, and `W` is irreducible
and noetherian, then `Rf^!(ℤ/ℓ) ≅ ℤ/ℓ[2d]`.

`Rf_!` is computed with a compactification `jc` of dimension at most `d` (there is one, by
`exists_compactification_topologicalKrullDim_le`), and `R` is any right adjoint of `Rf_!`.

SGA: any base, any sheaf or complex killed by an invertible `n`, and the twist `(d)`. Over `k` the twist
does nothing, once a root of unity is chosen. SGA also says that the isomorphism comes from the trace
map; here it comes from some linear form on `H^{2d}_c(W, ℤ/ℓ)` (all nonzero ones work). -/
theorem nonempty_iso_upperShriek_unitSheaf (hℓ : IsUnit (ℓ : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    (hdim : topologicalKrullDim jc.space ≤ d)
    {R : DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) W)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f jc (ZMod ℓ) ⊣ R) :
    Nonempty (((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := W) ℓ))⟦((2 * d : ℕ) : ℤ)⟧ ≅
      R.obj (pointObject ℓ k)) := by
  let G := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion
  let Φ := derivedLowerShriekUnbounded.{u, 0} f jc (ZMod ℓ)
  let O' := pointObject ℓ k
  let O := unitSheaf (X := jc.space) ℓ
  let D := ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := W) ℓ))⟦((2 * d : ℕ) : ℤ)⟧
  let := derivedLowerShriekUnboundedCommShift.{u, 0} (ZMod ℓ) jc
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} (ZMod ℓ) jc
  have hΦ : Φ.Additive := inferInstance
  -- the point detects maps
  have hO' : ∀ Y, Function.Bijective (Stacks.RelativeDuality.homCompPairing O' O' Y) := by
    have := projective_etaleModule_of_isSepClosed k ℓ (unitSheaf (X := Spec (.of k)) ℓ)
    have := injective_etaleModule_of_isSepClosed k ℓ (unitSheaf (X := Spec (.of k)) ℓ)
    exact Stacks.RelativeDuality.bijective_comp_of_projective_of_injective _ _
      (bijective_homCompPairing_unitSheaf_of_isSepClosed k ℓ)
  -- `Hom(O', Rf_! K) = Hom(O, j_! K)`
  let ψ := derivedLowerShriekUnboundedIsoMapDerivedCategory.{u, 0} (ZMod ℓ) jc
  let adj' := etaleModuleDerivedInverseImageAdj.{u, 0} (ZMod ℓ) jc.toBase
  have hL : (etaleModuleDerivedInverseImage.{u, 0} (ZMod ℓ) jc.toBase).Additive := inferInstance
  let e : (DerivedCategory.singleFunctor _ 0).obj O ≅
      (etaleModuleDerivedInverseImage.{u, 0} (ZMod ℓ) jc.toBase).obj O' :=
    (DerivedCategory.singleFunctor _ 0).mapIso
        ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) jc.toBase).symm.app
          (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ≪≫
      (((etaleModuleInverseImage.{u, 0} (ZMod ℓ) jc.toBase).mapDerivedCategorySingleFunctor
        0).symm.app (unitSheaf (X := Spec (.of k)) ℓ))
  -- the trace
  obtain ⟨⟨t₀⟩, -⟩ := topCohomologyPointClass ℓ k hℓ d W f jc
  obtain ⟨c⟩ := nonempty_end_pointObject ℓ k
  let c₀ : Ext O (G.obj (unitSheaf (X := W) ℓ)) (2 * d) ≃+
      ((DerivedCategory.singleFunctor _ 0).obj O ⟶ G.mapDerivedCategory.obj D) :=
    AddEquiv.mk' (Ext.homEquiv.trans (Equiv.ofBijective _ ((isIso_iff_yoneda_map_bijective
      (mapSingleShiftIso G (unitSheaf (X := W) ℓ) ((2 * d : ℕ) : ℤ)).hom).1 inferInstance _)))
      (fun x x' => by
        show (x + x').hom ≫ _ = x.hom ≫ _ + x'.hom ≫ _
        rw [Ext.add_hom, Preadditive.add_comp])
  let τ : ((DerivedCategory.singleFunctor _ 0).obj O ⟶ G.mapDerivedCategory.obj D) →+ (O' ⟶ O') :=
    (c.toAddMonoidHom.comp t₀.toAddMonoidHom).comp c₀.symm.toAddMonoidHom
  have hτ : ∀ x : Ext O (G.obj (unitSheaf (X := W) ℓ)) (2 * d),
      τ (x.hom ≫ (mapSingleShiftIso G (unitSheaf (X := W) ℓ) ((2 * d : ℕ) : ℤ)).hom) =
        (c.toAddMonoidHom.comp t₀.toAddMonoidHom) x := fun x =>
    congrArg (c.toAddMonoidHom.comp t₀.toAddMonoidHom) (c₀.symm_apply_apply x)
  obtain ⟨θ, hθ⟩ := exists_map_to_rightAdjoint adj O' hO'
    (τ.comp (homTransfer adj' ψ e D).toAddMonoidHom)
  have hne : CompactSpace W := inferInstance
  have hqs : QuasiSeparatedSpace W := NoetherianSpace.to_quasiSeparatedSpace
  have hiso : IsIso θ := by
    refine isIso_of_constructible ℓ θ (fun F hF i => hθ _ ?_)
    refine bijective_tracePairingMap_transfer adj' ψ e τ _ ?_
    refine bijective_tracePairing_of_ext G O (unitSheaf (X := W) ℓ) (2 * d)
      (c.toAddMonoidHom.comp t₀.toAddMonoidHom) τ hτ F (fun a b hab φ => ?_)
      (fun q hq => subsingleton_ext_unitSheaf_of_proper jc.toBase d hdim _ q hq) (fun q hq => ?_) i
    · obtain ⟨y, hy, hy'⟩ := existsUnique_ext_constructible ℓ hℓ d f jc hdim t₀.toAddMonoidHom
        t₀.injective F hF a b hab (c.symm.toAddMonoidHom.comp φ)
      refine ⟨y, fun x => ?_, fun y' h' => hy' y' (fun x => ?_)⟩
      · exact (congrArg c (hy x)).trans (c.apply_symm_apply _)
      · apply c.injective
        exact (h' x).trans (c.apply_symm_apply _).symm
    · have h1 := (isDualityPerfect_constructible ℓ hℓ d W f jc hdim t₀.toAddMonoidHom t₀.injective F
        hF).2 q hq
      exact (bijective_mapExactFunctor_extensionByZero f jc ℓ (unitSheaf (X := W) ℓ) F
        q).injective.subsingleton
  exact ⟨asIso θ⟩

/-- XVIII.3.2.5, the same case, with the adjunction arrow: there is a map `t : Rf_!(ℤ/ℓ[2d]) → ℤ/ℓ` in
the derived category of `Spec k` such that `y ↦ Rf_!(y) ≫ t` is a bijection from `Hom(K, ℤ/ℓ[2d])` to
`Hom(Rf_! K, ℤ/ℓ)`, for every complex `K` of sheaves of `ℤ/ℓ`-modules on `W`.

The differences with SGA are those of `nonempty_iso_upperShriek_unitSheaf`. -/
theorem exists_trace_forall_bijective (hℓ : IsUnit (ℓ : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    (hdim : topologicalKrullDim jc.space ≤ d) :
    ∃ t : (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod ℓ)).obj
        (((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := W) ℓ))⟦((2 * d : ℕ) : ℤ)⟧) ⟶
          pointObject ℓ k,
      ∀ K, Function.Bijective (fun y : K ⟶ ((DerivedCategory.singleFunctor _ 0).obj
        (unitSheaf (X := W) ℓ))⟦((2 * d : ℕ) : ℤ)⟧ =>
          (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod ℓ)).map y ≫ t) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  have : CompactSpace W := inferInstance
  have : QuasiCompact f := inferInstance
  let adj := derivedLowerShriekUnboundedAdjunction.{u, 0} (ZMod ℓ) jc
    ⟨ℓ, (Fact.out : ℓ.Prime).pos, ZMod.natCast_self ℓ⟩
  obtain ⟨θ⟩ := nonempty_iso_upperShriek_unitSheaf ℓ hℓ d f jc hdim adj
  refine ⟨(adj.homEquiv _ _).symm θ.hom, fun K => ?_⟩
  have h : (fun y : K ⟶ ((DerivedCategory.singleFunctor _ 0).obj
      (unitSheaf (X := W) ℓ))⟦((2 * d : ℕ) : ℤ)⟧ =>
        (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod ℓ)).map y ≫ (adj.homEquiv _ _).symm θ.hom) =
      (adj.homEquiv _ _).symm ∘ (fun y => y ≫ θ.hom) := by
    funext y
    exact (Adjunction.homEquiv_naturality_left_symm adj y θ.hom).symm
  rw [h]
  exact (Equiv.bijective _).comp ((isIso_iff_yoneda_map_bijective θ.hom).1 inferInstance K)

end SGA.SGA4.ExposeXVIII
