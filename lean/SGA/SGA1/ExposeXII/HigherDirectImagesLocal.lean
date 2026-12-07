/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RelativeComparisonLocal
import SGA.SGA1.ExposeXII.RelativeProjectiveVanishing

/-!
# Higher direct images and restriction to open sets

* `subsingleton_H'_pullback`: if `Hᵠ(O, M) = 0` for `q > 0`, then the restriction of `M` along an open immersion `k` has
  no cohomology in degree `q > 0` on `k⁻¹(O)`, for `O` in the image of `k`.
* `isZero_rightDerived_pushforward_of_openCover`: `Rᵠ f_* F = 0` if this holds over the sets of an open cover of `Y`.
* `isZero_rightDerived_pushforward_of_affineCover`: let `V_i` be a cover of `Y` by affine open sets. If
  `Hᵠ(f⁻¹(V_i), F) = 0` for all `i`, then `Rᵠ f_* F = 0`, for `F` quasi-coherent and `q > 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}}

/-- If `Hᵠ⁺¹(O, M) = 0` and `O` is in the image of the open immersion `k`, then `Hᵠ⁺¹(k⁻¹ O, k^* M) = 0`. -/
theorem subsingleton_H'_pullback (k : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion k] (O : Opens Y)
    (hO : (O : Set Y) ⊆ Set.range k.base) (q : ℕ) :
    ∀ (M : Y.Modules) (_ : Subsingleton (M.toAbSheaf.H' (q + 1) O)),
      Subsingleton (((pullback k).obj M).toAbSheaf.H' (q + 1) ((Opens.map k.base).obj O)) := by
  have hl := preservesFiniteLimits_pullback_of_isOpenImmersion k
  induction q with
  | zero =>
    intro M hM
    let S : ShortComplex Y.Modules := ShortComplex.cokernelSequence (Injective.ι M)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := inferInstanceAs (Mono (Injective.ι M))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι M))) }
    have hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    have hS' : (S.map (pullback k)).ShortExact := hS.map_of_exact (pullback k)
    have hsurj : Function.Surjective (S.g.val.app (op O)) :=
      TopCat.Sheaf.surjective_app_of_subsingleton_H'_one (shortExact_map_toAbFunctor hS) O hM
    have hsurj' : Function.Surjective (((pullback k).map S.g).val.app (op ((Opens.map k.base).obj O))) := by
      intro t
      obtain ⟨n, rfl⟩ := (bijective_unitSections_of_isOpenImmersion k S.X₃ O hO).2 t
      obtain ⟨m, rfl⟩ := hsurj n
      refine ⟨unitSections k S.X₂ O m, ?_⟩
      exact (congrArg (fun t ↦ t.val.app (op O) m) ((pullbackPushforwardAdjunction k).unit.naturality S.g)).symm
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hz : H'.map (S.map (pullback k)).f 1 ((Opens.map k.base).obj O) x = 0 := by
      have := isFlasque_toAbSheaf_pullback k S.X₂
      exact @Subsingleton.elim _ (TopCat.Sheaf.subsingleton_H'_of_isFlasque 0 ((Opens.map k.base).obj O)
        ((pullback k).obj S.X₂).toAbSheaf) _ _
    obtain ⟨y, rfl⟩ := (H'.exact_δ_map hS' 0 ((Opens.map k.base).obj O) x).mp hz
    obtain ⟨z, rfl⟩ := CategoryTheory.Sheaf.H'.map_zero_surjective
      ((SheafOfModules.toSheaf X.ringCatSheaf).map (S.map (pullback k)).g) hsurj' y
    exact (H'.exact_map_δ hS' 0 ((Opens.map k.base).obj O) _).mpr ⟨z, rfl⟩
  | succ q ih =>
    intro M hM
    let S : ShortComplex Y.Modules := ShortComplex.cokernelSequence (Injective.ι M)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := inferInstanceAs (Mono (Injective.ι M))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι M))) }
    have hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    have hS' : (S.map (pullback k)).ShortExact := hS.map_of_exact (pullback k)
    have hQ : Subsingleton (S.X₃.toAbSheaf.H' (q + 1) O) := by
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have h₁ : H'.δ hS (q + 1) _ x = 0 := @Subsingleton.elim _ hM _ _
      obtain ⟨y, rfl⟩ := (H'.exact_map_δ hS (q + 1) _ x).mp h₁
      have hy : y = 0 := @Subsingleton.elim _ (subsingleton_H'_of_injective S.X₂ q _) _ _
      rw [hy, map_zero]
    have hQ' := ih S.X₃ hQ
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hz : H'.map (S.map (pullback k)).f (q + 1 + 1) ((Opens.map k.base).obj O) x = 0 := by
      have := isFlasque_toAbSheaf_pullback k S.X₂
      exact @Subsingleton.elim _ (TopCat.Sheaf.subsingleton_H'_of_isFlasque (q + 1) ((Opens.map k.base).obj O)
        ((pullback k).obj S.X₂).toAbSheaf) _ _
    obtain ⟨y, rfl⟩ := (H'.exact_δ_map hS' (q + 1) ((Opens.map k.base).obj O) x).mp hz
    have hy : y = 0 := @Subsingleton.elim _ hQ' _ _
    rw [hy, map_zero]
    rfl

/-- A module is `0` if its restrictions along a covering family of open immersions are. -/
theorem isZero_of_isZero_pullback {ι : Type*} {U : ι → LocallyRingedSpace.{u}} (j : ∀ i, U i ⟶ Y)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)] (hj : ∀ y : Y, ∃ i, y ∈ Set.range (j i).base) (M : Y.Modules)
    (h : ∀ i, IsZero ((pullback (j i)).obj M)) : IsZero M := by
  have hiso : IsIso (0 : M ⟶ M) := isIso_of_isIso_pullback j hj (0 : M ⟶ M) fun i ↦ (h i).isIso (h i) _
  exact IsZero.of_epi_zero M M

variable {f : X ⟶ Y}

/-- `Rᵠ f_* F = 0` if this holds over the sets of an open cover of `Y`. -/
theorem isZero_rightDerived_pushforward_of_openCover {ι : Type*} {U V : ι → LocallyRingedSpace.{u}} (j : ∀ i, U i ⟶ Y)
    (k : ∀ i, V i ⟶ X) (g : ∀ i, V i ⟶ U i) [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
    [∀ i, LocallyRingedSpace.IsOpenImmersion (k i)] (w : ∀ i, g i ≫ j i = k i ≫ f)
    (hj : ∀ y : Y, ∃ i, y ∈ Set.range (j i).base)
    (hr : ∀ i, f.base ⁻¹' Set.range (j i).base ⊆ Set.range (k i).base) (F : X.Modules) (q : ℕ)
    (h : ∀ i, IsZero (((pushforward (g i)).rightDerived q).obj ((pullback (k i)).obj F))) :
    IsZero (((pushforward f).rightDerived q).obj F) := by
  refine isZero_of_isZero_pullback j hj _ fun i ↦ ?_
  have l₁ := preservesFiniteLimits_pullback_of_isOpenImmersion (j i)
  have l₂ := preservesFiniteLimits_pullback_of_isOpenImmersion (k i)
  let I := injectiveResolution F
  have hb : IsIso (baseChangeNatTrans (w i)) :=
    have (M : X.Modules) : IsIso ((baseChangeNatTrans (w i)).app M) :=
      isIso_baseChangeMap_of_isOpenImmersion (w i) (hr i) M
    NatIso.isIso_of_isIso_app _
  have hd : IsIso (derivedComparison (baseChangeNatTrans (w i)) I (I.isExactUnder (pullback (k i))) (𝟙 _) q) :=
    isIso_derivedComparison _ (fun K _ q ↦ isZero_rightDerived_pushforward_pullback (k i) (g i) K q) q I _
  have h₁ : IsZero (((pushforward f ⋙ pullback (j i)).rightDerived q).obj F) :=
    (h i).of_iso (@asIso _ _ _ _ _ hd)
  exact h₁.of_iso (rightDerivedPostIso (F := pushforward f) (pullback (j i)) I q)

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

open LocallyRingedSpace.Modules

/-- Let `V_i` be a cover of `Y` by affine open sets. If `Hᵠ⁺¹(f⁻¹(V_i), F) = 0` for all `i`, then `Rᵠ⁺¹ f_* F = 0`. -/
theorem isZero_rightDerived_pushforward_of_affineCover {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] {ι : Type*} (V : ι → Y.Opens) (hV : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = ⊤) (q : ℕ) (h : ∀ i, Subsingleton (F.H' (q + 1) (f ⁻¹ᵁ V i))) :
    IsZero (((LocallyRingedSpace.Modules.pushforward f.toLRSHom).rightDerived (q + 1)).obj
      (show X.toLocallyRingedSpace.Modules from F)) := by
  have h₁ (i : ι) : LocallyRingedSpace.IsOpenImmersion (V i).ι.toLRSHom := inferInstanceAs (IsOpenImmersion (V i).ι)
  have h₂ (i : ι) : LocallyRingedSpace.IsOpenImmersion (f ⁻¹ᵁ V i).ι.toLRSHom :=
    inferInstanceAs (IsOpenImmersion (f ⁻¹ᵁ V i).ι)
  refine isZero_rightDerived_pushforward_of_openCover (f := f.toLRSHom) (fun i ↦ (V i).ι.toLRSHom)
    (fun i ↦ (f ⁻¹ᵁ V i).ι.toLRSHom) (fun i ↦ (f ∣_ V i).toLRSHom)
    (fun i ↦ congrArg Scheme.Hom.toLRSHom (morphismRestrict_ι f (V i))) (fun y ↦ ?_) (fun i x hx ↦ ?_) _ (q + 1)
    fun i ↦ ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ y))
    refine ⟨i, ?_⟩
    change y ∈ Set.range (V i).ι
    rw [Scheme.Opens.range_ι]
    exact hi
  · have hx' : f x ∈ Set.range (V i).ι := hx
    change x ∈ Set.range (f ⁻¹ᵁ V i).ι
    rw [Scheme.Opens.range_ι] at hx' ⊢
    exact hx'
  · have : IsAffine (V i) := hV i
    have hq : ((Scheme.Modules.pullback (f ⁻¹ᵁ V i).ι).obj F).IsQuasicoherent := inferInstance
    refine isZero_rightDerived_pushforward_of_subsingleton_H (f ∣_ V i)
      ((Scheme.Modules.pullback (f ⁻¹ᵁ V i).ι).obj F) (q + 1) ?_
    have h₃ := subsingleton_H'_pullback (f ⁻¹ᵁ V i).ι.toLRSHom (f ⁻¹ᵁ V i) (by
      intro x hx
      change x ∈ Set.range (f ⁻¹ᵁ V i).ι
      rw [Scheme.Opens.range_ι]
      exact hx) q F (h i)
    have e : (Opens.map (f ⁻¹ᵁ V i).ι.toLRSHom.base).obj (f ⁻¹ᵁ V i) = ⊤ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    rw [e] at h₃
    exact h₃

end SGA.SGA1.ExposeXII
