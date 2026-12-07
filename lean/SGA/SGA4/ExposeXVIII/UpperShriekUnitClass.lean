/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.PoincareDualityField
import SGA.SGA4.ExposeXVIII.UpperShriekChangeOfRings
import StacksFrontier.Algebra.Module.Injective.ZModSelfInjective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.UnitSheafEndomorphism

/-!
# SGA 4, Exposé XVIII: a class of order `N` in `Rf^!(ℤ/N)`

Let `k` be algebraically closed, `N` invertible in `k`, and `f : W → Spec k` smooth of relative dimension
`d`, with `W` irreducible. We make a map `ℤ/N[2d] → Rf^!(ℤ/N)` whose order is exactly `N`
(`exists_hom_upperShriek_of_order`).

The proof: `H^{2d}_c(W, ℤ/N)` is isomorphic to `ℤ/N` (from the Stacks library). On `Spec k` the sheaf `ℤ/N` is
projective and injective. So a map `Rf_!(ℤ/N[2d]) → ℤ/N` is the same as a map of groups
`H^{2d}_c(W, ℤ/N) → ℤ/N`. Take an isomorphism of groups.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor Pretriangulated

namespace SGA.SGA4.ExposeXVIII

section Point

variable (k : Type u) [Field k] [IsSepClosed k] (N : ℕ)

/-- Global sections of the sheaf `ℤ/N` on `Spec k`, `k` separably closed, are `ℤ/N`. -/
noncomputable def globalSectionsUnitSheafIso :
    (etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))).obj (unitSheaf (X := Spec (.of k)) N) ≅
      ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)) :=
  have := isEquivalence_etaleModuleGlobalSections_of_isSepClosed.{u, 0} (ZMod N) k
  let e := (etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))).asEquivalence
  (e.functor.mapIso (((constantSheafΓAdj (Spec (.of k)).smallEtaleTopology
    (ModuleCat.{u + 1} (ZMod N))).leftAdjointUniq e.symm.toAdjunction).app _)) ≪≫ e.counitIso.app _

/-- The sheaf `ℤ/N` on `Spec k` is projective, `k` separably closed. -/
theorem projective_unitSheaf_of_isSepClosed : Projective (unitSheaf (X := Spec (.of k)) N) := by
  have := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let e := (etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))).asEquivalence
  refine (e.map_projective_iff _).1 (Projective.of_iso (globalSectionsUnitSheafIso k N).symm ?_)
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis (ZMod N) (ULift.{u + 1} (ZMod N)))

end Point

section Cyclic

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} {N : ℕ} [NeZero N]

/-- On a connected scheme, every endomorphism of `ℤ/N` is a multiple of the identity. -/
theorem exists_eq_nsmul_id [ConnectedSpace X] (w : unitSheaf (X := X) N ⟶ unitSheaf N) :
    ∃ c : ℕ, w = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := KummerFlag.exists_eq_smul_id w
  exact ⟨c.val, by rw [hc, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]⟩

omit [NeZero N] in
/-- The sheaf `ℤ/d`, seen as a sheaf of `ℤ/N`-modules. Its endomorphisms are multiples of the identity. -/
theorem exists_eq_nsmul_id_restrict [ConnectedSpace X] {e : ℕ} (h : e ∣ N) [NeZero e]
    (w : (LevelChange.restrict X h).obj (unitSheaf e) ⟶ (LevelChange.restrict X h).obj (unitSheaf e)) :
    ∃ c : ℕ, w = c • 𝟙 _ := by
  obtain ⟨w, rfl⟩ := (LevelChange.restrict X h).map_surjective w
  obtain ⟨c, rfl⟩ := exists_eq_nsmul_id w
  exact ⟨c, by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]⟩

/-- Every map from `ℤ/N` to `ℤ/d` is a multiple of the reduction. -/
theorem exists_eq_nsmul_reduction [ConnectedSpace X] {e : ℕ} (h : e ∣ N) [NeZero e]
    (w : unitSheaf (X := X) N ⟶ (LevelChange.restrict X h).obj (unitSheaf e)) :
    ∃ c : ℕ, w = c • LevelChange.reduction X h := by
  obtain ⟨w, rfl⟩ := (LevelChange.bijective_reduction_comp_map X h _).2 w
  obtain ⟨c, rfl⟩ := exists_eq_nsmul_id w
  refine ⟨c, ?_⟩
  show LevelChange.reduction X h ≫ (LevelChange.restrict X h).map (c • 𝟙 _) = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, Category.comp_id]

/-- If a full additive functor is given, multiples of a map go to multiples of its image. -/
theorem exists_eq_nsmul_map {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Full] [F.Additive] {X Y : C} (f : X ⟶ Y) (hf : ∀ g : X ⟶ Y, ∃ c : ℕ, g = c • f)
    (g : F.obj X ⟶ F.obj Y) : ∃ c : ℕ, g = c • F.map f := by
  obtain ⟨g, rfl⟩ := F.map_surjective g
  obtain ⟨c, rfl⟩ := hf g
  exact ⟨c, by rw [Functor.map_nsmul]⟩

end Cyclic

attribute [local instance] HasDerivedCategory.standard

/-- The order of the identity of `ℤ/N` is `N`. -/
theorem dvd_of_nsmul_id_unitSheaf {X : Scheme.{u}} [Nonempty X] {N : ℕ} {m : ℕ}
    (h : m • 𝟙 (unitSheaf (X := X) N) = 0) : N ∣ m := by
  have h1 := congrArg (KummerFlag.unitSheafEndEquiv (X := X) N) h
  have h2 : m • KummerFlag.unitSheafEndEquiv (X := X) N (𝟙 _) = 0 := by
    rw [← KummerFlag.unitSheafEndEquiv_nsmul, h1, ← zero_smul ℕ (𝟙 _),
      KummerFlag.unitSheafEndEquiv_nsmul, zero_smul]
  obtain ⟨x⟩ := ‹Nonempty X›
  have h3 := congrArg (fun f : LocallyConstant X (ULift.{u + 1} (ZMod N)) => (f x).down) h2
  simp only [LocallyConstant.smul_apply] at h3
  rw [KummerFlag.unitSheafEndEquiv_id] at h3
  have h4 : (m : ZMod N) = 0 := by
    have h5 : m • (1 : ZMod N) = 0 := h3
    rwa [nsmul_one] at h5
  exact (ZMod.natCast_eq_zero_iff _ _).1 h4

/-- The single object `F[0][n]`, as a functor of `F`. -/
noncomputable abbrev singleShift (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] (n : ℤ) :
    A ⥤ DerivedCategory A :=
  DerivedCategory.singleFunctor A 0 ⋙ shiftFunctor (DerivedCategory A) n

/-- The sheaf `ℤ/N` on `Spec k`, as an object of the derived category. -/
noncomputable abbrev pointUnit (N : ℕ) (k : Type u) [Field k] :
    DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) :=
  (DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := Spec (.of k)) N)

/-- The sheaf `ℤ/N` on `Spec k` is injective, `k` separably closed. -/
theorem injective_unitSheaf_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] (N : ℕ) [NeZero N] :
    Injective (unitSheaf (X := Spec (.of k)) N) := by
  have := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let e := (etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))).asEquivalence
  have h1 : Module.Injective (ZMod N) (ULift.{u + 1} (ZMod N)) :=
    Module.Baer.injective ((ZMod.baer_self N).of_equiv ULift.moduleEquiv.symm)
  have h2 : Injective (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N))) :=
    Module.injective_object_of_injective_module (ZMod N) _
  have h3 : Injective (e.functor.obj (unitSheaf (X := Spec (.of k)) N)) :=
    Injective.of_iso (globalSectionsUnitSheafIso k N).symm h2
  have h4 : Injective (e.inverse.obj (e.functor.obj (unitSheaf (X := Spec (.of k)) N))) :=
    @Injective.injective_of_adjoint _ _ _ _ _ _ inferInstance e.toAdjunction _ h3
  exact Injective.of_iso (e.unitIso.app _).symm h4

/-- Let `k` be separably closed. For a sheaf `M` of `ℤ/N`-modules on `Spec k`, a map `M → ℤ/N` is the same
as a map of groups `Hom(ℤ/N, M) → End(ℤ/N)`. -/
theorem bijective_homCompPairing_unitSheaf (k : Type u) [Field k] [IsSepClosed k] (N : ℕ)
    (M : EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) :
    Function.Bijective (Stacks.RelativeDuality.homCompPairing (unitSheaf (X := Spec (.of k)) N)
      (unitSheaf (X := Spec (.of k)) N) M) := by
  have := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let T := etaleSiteTerminal (Spec (.of k))
  let ev :=
    (sheafSections (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} (ZMod N))).obj (op T)
  have hev : ev.FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful
      (etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k)))).ofIso
      (Sheaf.ΓNatIsoSheafSections _ _ (etaleSiteTerminalIsTerminal (Spec (.of k))))
  let hM := homUnitSheafEquiv N M
  let hΛ := homUnitSheafEquiv N (unitSheaf (X := Spec (.of k)) N)
  have hadd : ∀ (M : EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))
      (x₁ x₂ : unitSheaf (X := Spec (.of k)) N ⟶ M),
      homUnitSheafEquiv N M (x₁ + x₂) = homUnitSheafEquiv N M x₁ + homUnitSheafEquiv N M x₂ := by
    intro M x₁ x₂
    simp only [homUnitSheafEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit, Functor.map_add,
      Preadditive.comp_add, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_add]
  have hcomp : ∀ {M M' : EtaleModules.{u, 0} (ZMod N) (Spec (.of k))}
      (x : unitSheaf (X := Spec (.of k)) N ⟶ M) (ψ : M ⟶ M'), homUnitSheafEquiv N M' (x ≫ ψ) =
      ψ.hom.app (op (etaleSiteTerminal (Spec (.of k)))) (homUnitSheafEquiv N M x) := by
    intro M M' x ψ
    rw [homUnitSheafEquiv_eq_app, homUnitSheafEquiv_eq_app N M]
    rfl
  constructor
  · intro ψ₁ ψ₂ hψ
    apply hev.map_injective
    ext s
    have h := DFunLike.congr_fun hψ (hM.symm s)
    change hM.symm s ≫ ψ₁ = hM.symm s ≫ ψ₂ at h
    have h' := congrArg hΛ h
    rwa [hcomp, hcomp, Equiv.apply_symm_apply] at h'
  · intro φ
    let g : M.obj.obj (op T) →+ (unitSheaf (X := Spec (.of k)) N).obj.obj (op T) :=
      AddMonoidHom.mk' (fun s => hΛ (φ (hM.symm s))) (fun s₁ s₂ => by
        have : hM.symm (s₁ + s₂) = hM.symm s₁ + hM.symm s₂ := by
          apply hM.injective
          rw [Equiv.apply_symm_apply, hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [this, map_add, hadd])
    refine ⟨hev.preimage (ModuleCat.ofHom (g.toZModLinearMap N)), AddMonoidHom.ext fun x => ?_⟩
    apply hΛ.injective
    show hΛ (x ≫ hev.preimage _) = hΛ (φ x)
    rw [hcomp]
    refine (congrArg (fun f => f (hM x))
      (hev.map_preimage (ModuleCat.ofHom (g.toZModLinearMap N)))).trans ?_
    simp [g, hM]

/-- The same in the derived category. -/
theorem bijective_homCompPairing_pointUnit (k : Type u) [Field k] [IsSepClosed k] (N : ℕ) [NeZero N]
    (Y : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))) :
    Function.Bijective (Stacks.RelativeDuality.homCompPairing (pointUnit N k) (pointUnit N k) Y) := by
  have := projective_unitSheaf_of_isSepClosed k N
  have := injective_unitSheaf_of_isSepClosed k N
  exact Stacks.RelativeDuality.bijective_comp_of_projective_of_injective _ _
    (bijective_homCompPairing_unitSheaf k N) Y

/-- The endomorphisms of `ℤ/N` on `Spec k` form a group isomorphic to `ℤ/N`. -/
theorem nonempty_end_pointUnit (k : Type u) [Field k] (N : ℕ) [NeZero N] :
    Nonempty (ZMod N ≃+ (pointUnit N k ⟶ pointUnit N k)) := by
  have hgen : ∀ w : pointUnit N k ⟶ pointUnit N k, ∃ c : ℕ, w = c • 𝟙 _ := by
    intro w
    obtain ⟨c, hc⟩ := exists_eq_nsmul_map (DerivedCategory.singleFunctor
      (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) 0) (𝟙 (unitSheaf N)) exists_eq_nsmul_id w
    exact ⟨c, by rw [hc, CategoryTheory.Functor.map_id]⟩
  have hcyc : IsAddCyclic (pointUnit N k ⟶ pointUnit N k) :=
    ⟨𝟙 _, fun w => by
      obtain ⟨c, rfl⟩ := hgen w
      exact ⟨c, natCast_zsmul _ _⟩⟩
  let e : Ext (unitSheaf (X := Spec (.of k)) N) (unitSheaf (X := Spec (.of k)) N) 0 ≃+
      (pointUnit N k ⟶ pointUnit N k) :=
    Ext.addEquiv₀.trans (AddEquiv.ofBijective
      ((DerivedCategory.singleFunctor (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) 0).mapAddHom)
      ⟨(DerivedCategory.singleFunctor _ 0).map_injective, (DerivedCategory.singleFunctor _ 0).map_surjective⟩)
  have hcard : Nat.card (pointUnit N k ⟶ pointUnit N k) = N := by
    rw [← Nat.card_congr e.toEquiv]
    exact LevelChange.natCard_ext_zero_unitSheaf N
  exact ⟨addEquivOfAddCyclicCardEq (by rw [hcard, Nat.card_zmod])⟩

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- There is a map `ℤ/N[2d] → Rf^!(ℤ/N)` whose order is exactly `N`. -/
theorem exists_hom_upperShriek_of_order (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    {R : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N) ⊣ R) :
    ∃ s : (singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N) ⟶ R.obj (pointUnit N k),
      ∀ m : ℕ, m • s = 0 → N ∣ m := by
  have : NeZero N := ⟨by rintro rfl; simp at hN⟩
  let G := etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion
  let Φ := derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)
  let O' := pointUnit N k
  let O := unitSheaf (X := jc.space) N
  let D := (singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N)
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
  obtain ⟨t₀⟩ := nonempty_ext_top_addEquiv_zmod_of_isAlgClosed N hN d W f jc
  obtain ⟨c⟩ := nonempty_end_pointUnit k N
  let c₀ : Ext O (G.obj (unitSheaf (X := W) N)) (2 * d) ≃+
      ((DerivedCategory.singleFunctor _ 0).obj O ⟶ G.mapDerivedCategory.obj D) :=
    AddEquiv.mk' (Ext.homEquiv.trans (Equiv.ofBijective _ ((isIso_iff_yoneda_map_bijective
      (mapSingleShiftIso G (unitSheaf (X := W) N) ((2 * d : ℕ) : ℤ)).hom).1 inferInstance _)))
      (fun x x' => by
        show (x + x').hom ≫ _ = x.hom ≫ _ + x'.hom ≫ _
        rw [Ext.add_hom, Preadditive.add_comp])
  let τ : (O' ⟶ Φ.obj D) ≃+ (O' ⟶ O') :=
    (((homTransfer adj' ψ e D).trans c₀.symm).trans t₀).trans c
  obtain ⟨t, ht⟩ := (hO' (Φ.obj D)).2 τ.toAddMonoidHom
  refine ⟨adj.homEquiv _ _ t, fun m hm => ?_⟩
  have h1 : m • t = 0 := by
    apply (adj.homAddEquiv _ _).injective
    rw [map_nsmul, map_zero]
    exact hm
  have h2 : m • 𝟙 O' = 0 := by
    have h3 : τ.symm (𝟙 O') ≫ t = 𝟙 O' :=
      (DFunLike.congr_fun ht (τ.symm (𝟙 O'))).trans (τ.apply_symm_apply _)
    rw [← h3, ← Preadditive.comp_nsmul, h1, comp_zero]
  have h3 : (DerivedCategory.singleFunctor (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) 0).map
      (m • 𝟙 (unitSheaf N)) = 0 := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact h2
  exact dvd_of_nsmul_id_unitSheaf ((DerivedCategory.singleFunctor _ 0).map_injective
    (h3.trans (Functor.map_zero _ _ _).symm))

end Main

end SGA.SGA4.ExposeXVIII
