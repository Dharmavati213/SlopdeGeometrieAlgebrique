/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.LocallyFreeRankDescent
import SGA.SGA2.ExposeXI.ParafactorialDescent
import SGA.SGA2.ExposeXII.UniversalCoherenceField
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic

/-!
# SGA 2, Exposé XI, 3.6: descent of parafactoriality

Let `X` be locally noetherian, `f : X₁ → X` faithfully flat and quasi-compact, and `Z ⊆ X` closed. If `(X₁, f⁻¹(Z))` is
parafactorial, so is `(X, Z)`.

* `isInvertibleModule_of_pullback_of_flat`: "invertible" descends along faithfully flat quasi-compact morphisms.
* `isParafactorialPair_of_flat` (3.6). In `ParafactorialDescent`, `X₁` is locally noetherian; here it is any scheme. This is SGA's
  proof: the direct image of an invertible module is invertible, because it is so on `X₁`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXI

section Descent

variable {S S' : Scheme.{u}}

/-- Invertible modules are the modules that are locally free of rank `1`. -/
theorem isInvertibleModule_iff_isLocallyFreeOfConstRank_one (M : S.Modules) :
    Stacks.Ample.IsInvertibleModule S M ↔ M.IsLocallyFreeOfConstRank 1 := by
  have efree : ∀ T : Scheme.{u}, Nonempty ((SheafOfModules.free (ULift.{u} (Fin 1)) : T.Modules) ≅ T.unitModule) := fun T ↦
    ⟨coproductUniqueIso (fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit T.ringCatSheaf)⟩
  constructor
  · intro hM x
    have : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatIsSheaf M :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 hM
    obtain ⟨U, hU, e⟩ := Stacks.Modules.exists_restrict_iso_unit_of_isInvertible M
    have hx : x ∈ ⨆ y, U y := by rw [hU]; trivial
    obtain ⟨y, hy⟩ := Opens.mem_iSup.1 hx
    exact ⟨(U y).toScheme, (U y).ι, inferInstance, by rw [Scheme.Opens.range_ι]; exact hy,
      ⟨((Scheme.Modules.restrictFunctorIsoPullback (U y).ι).symm.app M) ≪≫ (e y).some ≪≫ (efree _).some.symm⟩⟩
  · intro h
    refine isInvertibleModule_of_forall_exists M fun x ↦ ?_
    obtain ⟨T, j, hj, hx, ⟨e⟩⟩ := h x
    have h1 : Stacks.Ample.IsInvertibleModule T ((Scheme.Modules.pullback j).obj M) := by
      have hT : Stacks.Ample.IsInvertibleModule T T.unitModule := Stacks.Ample.isInvertibleModule_unit T
      exact isInvertibleModule_of_iso (e ≪≫ (efree T).some).symm
    have h2 : j.isoOpensRange.inv ≫ j = j.opensRange.ι := by
      rw [Iso.inv_comp_eq, Scheme.Hom.isoOpensRange_hom_ι]
    have h3 := isInvertibleModule_pullback j.isoOpensRange.inv ((Scheme.Modules.pullback j).obj M)
    refine ⟨j.opensRange, hx, ?_⟩
    exact @isInvertibleModule_of_iso _ _ _ ((Scheme.Modules.pullbackComp j.isoOpensRange.inv j).app M ≪≫
      (Scheme.Modules.pullbackCongr h2).app M ≪≫ (Scheme.Modules.restrictFunctorIsoPullback j.opensRange.ι).symm.app M) h3

/-- "Invertible" descends: if `g : S' → S` is faithfully flat and quasi-compact, and `M` is quasi-coherent on `S` with `g^*M`
invertible, then `M` is invertible. -/
theorem isInvertibleModule_of_pullback_of_flat (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g] (M : S.Modules)
    [M.IsQuasicoherent] (h : Stacks.Ample.IsInvertibleModule S' ((Scheme.Modules.pullback g).obj M)) :
    Stacks.Ample.IsInvertibleModule S M := by
  rw [isInvertibleModule_iff_isLocallyFreeOfConstRank_one] at h ⊢
  exact (SGA.SGA1.ExposeVIII.isLocallyFreeOfConstRank_pullback_iff_of_flat g M 1).1 h

/-- Let `W₁ → V₁` be obtained from `j : W → V` by a faithfully flat quasi-compact change of base `p : V₁ → V`, and let `L` be
invertible on `W`. Suppose that the inverse image of `L` on `W₁` comes from an invertible module `M₁` on `V₁`, and that
`M₁ → j₁_*j₁^*M₁` is an isomorphism. Then `j_*L` is invertible. -/
theorem isInvertibleModule_pushforward_of_flat {W V W₁ V₁ : Scheme.{u}} {q : W₁ ⟶ W} {j₁ : W₁ ⟶ V₁} {j : W ⟶ V} {p : V₁ ⟶ V}
    (H : IsPullback q j₁ j p) [Flat p] [Surjective p] [QuasiCompact p] [QuasiCompact j] [QuasiSeparated j] (L : W.Modules)
    [Stacks.Ample.IsInvertibleModule W L] (M₁ : V₁.Modules) (hM₁ : Stacks.Ample.IsInvertibleModule V₁ M₁)
    (hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j₁).unit.app M₁))
    (e : (Scheme.Modules.pullback j₁).obj M₁ ≅ (Scheme.Modules.pullback q).obj L) :
    Stacks.Ample.IsInvertibleModule V ((Scheme.Modules.pushforward j).obj L) := by
  let _ := HasDerivedCategory.standard W.Modules
  let _ := HasDerivedCategory.standard V.Modules
  have hLq : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have hq : ((Scheme.Modules.pushforward j).obj L).IsQuasicoherent := by
    have h1 : (((Scheme.Modules.pushforward j).rightDerivedPlus ((0 : ℕ) : ℤ)).obj L).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.Tag01XJQcohInduction.higherDirectImage_isQuasicoherent j L _
    have h2 : (((Scheme.Modules.pushforward j).rightDerived 0).obj L).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_of_iso
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward j) 0).app L).symm
    exact Scheme.Modules.isQuasicoherent_of_iso ((Scheme.Modules.pushforward j).rightDerivedZeroIsoSelf.app L)
  refine isInvertibleModule_of_pullback_of_flat p _ ?_
  let i : M₁ ≅ (Scheme.Modules.pullback p).obj ((Scheme.Modules.pushforward j).obj L) :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction j₁).unit.app M₁) ≪≫
      (Scheme.Modules.pushforward j₁).mapIso e ≪≫
      ((Scheme.Modules.pushforward j₁).rightDerivedZeroIsoSelf.app _).symm ≪≫
      (ExposeXII.rightDerivedPushforwardFlatIso H L 0).symm ≪≫
      (Scheme.Modules.pullback p).mapIso ((Scheme.Modules.pushforward j).rightDerivedZeroIsoSelf.app L)
  exact isInvertibleModule_of_iso i

end Descent

/-- The part of `f` over `V ∩ U` is the change of base of the part over `V`. -/
theorem isPullback_morphismRestrict_inf {X₁ X : Scheme.{u}} (f : X₁ ⟶ X) (V U : X.Opens) :
    IsPullback (f ∣_ (V ⊓ U)) (X₁.homOfLE (fun _ hx ↦ hx.1 : f ⁻¹ᵁ (V ⊓ U) ≤ f ⁻¹ᵁ V))
      (X.homOfLE (inf_le_left : V ⊓ U ≤ V)) (f ∣_ V) := by
  have h₁ : X₁.homOfLE (fun _ hx ↦ hx.1 : f ⁻¹ᵁ (V ⊓ U) ≤ f ⁻¹ᵁ V) ≫ (f ⁻¹ᵁ V).ι = (f ⁻¹ᵁ (V ⊓ U)).ι := Scheme.homOfLE_ι _ _
  have h₂ : X.homOfLE (inf_le_left : V ⊓ U ≤ V) ≫ V.ι = (V ⊓ U).ι := Scheme.homOfLE_ι _ _
  refine IsPullback.of_bot (v₂₁ := (f ⁻¹ᵁ V).ι) (v₂₂ := V.ι) (h₃₁ := f) ?_ ?_ (isPullback_morphismRestrict f V)
  · rw [h₁, h₂]
    exact isPullback_morphismRestrict f (V ⊓ U)
  · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, h₂, morphismRestrict_ι, morphismRestrict_ι, reassoc_of% h₁]

/-- **XI.3.6**: let `X` be locally noetherian, `Z ⊆ X` closed and `f : X₁ → X` faithfully flat and quasi-compact. If
`(X₁, f⁻¹(Z))` is parafactorial, so is `(X, Z)`. -/
theorem isParafactorialPair_of_flat {X X₁ : Scheme.{u}} [IsLocallyNoetherian X] (f : X₁ ⟶ X) [Flat f] [Surjective f]
    [QuasiCompact f] (Z : Closeds X)
    (h : IsParafactorialPair X₁ ⟨f.base ⁻¹' Z, Z.isClosed.preimage f.base.hom.continuous⟩) : IsParafactorialPair X Z := by
  let U : X.Opens := Z.compl
  let U₁ : X₁.Opens := f ⁻¹ᵁ U
  have hb₁ : ∀ V : X₁.Opens, Function.Bijective (X₁.presheaf.map (homOfLE (inf_le_left : V ⊓ U₁ ≤ V)).op) :=
    h.bijective_presheaf_map
  -- the direct image of the structure sheaf of `U` is invertible, so the depth is at least `2`
  let O : X.Modules := (Scheme.Modules.pushforward U.ι).obj U.toScheme.unitModule
  have hunitU : Stacks.Ample.IsInvertibleModule U.toScheme U.toScheme.unitModule :=
    Stacks.Ample.isInvertibleModule_unit U.toScheme
  have hunit₁ : Stacks.Ample.IsInvertibleModule X₁ X₁.unitModule := Stacks.Ample.isInvertibleModule_unit X₁
  have hOinv : Stacks.Ample.IsInvertibleModule X O :=
    isInvertibleModule_pushforward_of_flat (isPullback_morphismRestrict f U) U.toScheme.unitModule X₁.unitModule hunit₁
      ((SGA.SGA2.ExposeX.isIso_unit_iff_bijective U₁).2 hb₁)
      (Scheme.Modules.pullbackUnitIso U₁.ι ≪≫ (Scheme.Modules.pullbackUnitIso (f ∣_ U)).symm)
  have hff := (Scheme.Modules.restrictAdjunction U.ι).fullyFaithfulROfIsIsoCounit
  have hfull : (Scheme.Modules.pushforward U.ι).Full := hff.full
  have hfaith : (Scheme.Modules.pushforward U.ι).Faithful := hff.faithful
  have hOunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app O) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).isIso_unit_app_iff_mem_essImage (Y := O)).2 ⟨_, ⟨Iso.refl _⟩⟩
  have hOcoh : SheafOfModules.IsCoherent O := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X O
  have hOft : O.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent O).2
  have hdepth : ∀ x : X, x ∉ U → 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) := by
    intro x hx
    have h1 := Stacks.AlgebraicGeometry.PushforwardRegularity.two_le_depth_stalk_of_isIso_unit_of_notMem U O hOunit x hx
    obtain ⟨e⟩ := Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible O x
    exact h1.trans (Module.depth_eq_depth_of_linearEquiv _ e).le
  have hb := SGA.SGA2.ExposeX.bijective_of_two_le_depth_stalk U hdepth
  intro V
  refine ⟨fun L M _ _ ↦ bijective_pullback_map_of_forall_isIso
    (fun S ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hb S)) V L M, fun N _ ↦ ?_⟩
  -- the direct image of `N` is invertible
  have hsq := isPullback_morphismRestrict_inf f V U
  have hsurj : Surjective (f ∣_ V) :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict f V).flip inferInstance
  let N₁ : (f ⁻¹ᵁ (V ⊓ U)).toScheme.Modules := (Scheme.Modules.pullback (f ∣_ (V ⊓ U))).obj N
  have hN₁ : Stacks.Ample.IsInvertibleModule (f ⁻¹ᵁ (V ⊓ U)).toScheme N₁ := isInvertibleModule_pullback (f ∣_ (V ⊓ U)) N
  have hext := (h (f ⁻¹ᵁ V)).2
  obtain ⟨M₁, hM₁, ⟨e⟩⟩ := @hext N₁ hN₁
  have hc : IsIso (X₁.homOfLE (inf_le_left : f ⁻¹ᵁ V ⊓ U₁ ≤ f ⁻¹ᵁ V)).c :=
    isIso_c_homOfLE (fun S ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hb₁ S)) (f ⁻¹ᵁ V)
  have hpush := isInvertibleModule_pushforward_of_flat hsq N M₁ hM₁
    (Scheme.Modules.isIso_unit_app_of_isIso_c (X₁.homOfLE (inf_le_left : f ⁻¹ᵁ V ⊓ U₁ ≤ f ⁻¹ᵁ V)) M₁) e
  exact ⟨_, hpush, ⟨(Scheme.Modules.restrictFunctorIsoPullback _).symm.app _ ≪≫
    (asIso (Scheme.Modules.restrictAdjunction (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).counit).app N⟩⟩

end SGA.SGA2.ExposeXI
