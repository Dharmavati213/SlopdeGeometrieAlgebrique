/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.QuasiCoherent.StalkModule
import SGA.SGA1.ExposeVIII.TopologicalDescent

/-!
# SGA 1, Exposé VIII, 4.9 (last example) and 4.10

VIII.4.10 says that the results of §4 stay true if "`g : Y' ⟶ Y` is flat" is replaced by: there is
a module `F` of finite type on `Y'`, with support `Y'`, which is flat over `Y`.

* `HasFullFlatModule g`: this condition, with `F` quasi-coherent.
* `HasFullFlatModule.generalizingMap`: then generizations lift along `g`. This is all that
  VIII.4.1–4.6 use.
* VIII.4.1–4.6 for maps along which generizations lift (names ending in `_of_generalizingMap`). For
  the maps of VIII.4.10 combine them with `HasFullFlatModule.generalizingMap`.

VIII.4.7 and VIII.4.8 for such `F` need that the condition is stable under base change. This is not
done here.

VIII.4.9, last example: `exists_flat_surjective_not_isQuotientMap`. The results fail if `g` is not
quasi-compact: take for `Y'` the sum of the spectra of the local rings of `Y = Spec ℤ`. The inverse
image of the generic point is open, but the generic point is not open.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty AlgebraicGeometry
  Topology TensorProduct

namespace SGA.SGA1.ExposeVIII

section Algebra

/-- VIII.4.10, the algebra: let `A → B` be a local homomorphism of local rings and `M ≠ 0` a finite
`B`-module which is flat over `A`. Then `M` is faithfully flat over `A`. -/
theorem faithfullyFlat_of_flat_module {A B M : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [AddCommGroup M] [Module A M]
    [Module B M] [IsScalarTower A B M] [Module.Finite B M] [Nontrivial M] [Module.Flat A M] :
    Module.FaithfullyFlat A M := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI h ↦ ?_⟩
  have h' : (⊤ : Submodule B M) ≤ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M) := by
    intro m _
    have hm : m ∈ I • (⊤ : Submodule A M) := by
      rw [h]
      exact Submodule.mem_top
    refine Submodule.smul_induction_on hm (fun a ha n _ ↦ ?_) fun x y hx hy ↦ add_mem hx hy
    rw [← algebraMap_smul B a n]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact fun hu ↦ hI (Ideal.eq_top_of_isUnit_mem _ ha hu)
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal B)
    (⊤ : Submodule B M) Module.Finite.fg_top h' (IsLocalRing.maximalIdeal_le_jacobson _)
  exact top_ne_bot hbot

/-- VIII.4.10, the algebra: let `A → B` be a local homomorphism of local rings and `M ≠ 0` a finite
`B`-module which is flat over `A`. Then `Spec B → Spec A` is surjective. -/
theorem comap_surjective_of_flat_module {A B : Type*} (M : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M] [Nontrivial M]
    [Module.Flat A M] : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) := by
  intro p
  have := faithfullyFlat_of_flat_module (A := A) (B := B) (M := M)
  have hne : Nontrivial (p.asIdeal.ResidueField ⊗[A] M) := inferInstance
  rw [← Set.mem_range, ← p.nontrivial_iff_mem_rangeComap]
  by_contra hB
  rw [not_nontrivial_iff_subsingleton] at hB
  -- every `x ⊗ m` is `0`, because `1 ⊗ 1 = 0` in `κ(p) ⊗ B`
  let φ (m : M) : p.asIdeal.ResidueField ⊗[A] B →ₗ[A] p.asIdeal.ResidueField ⊗[A] M :=
    LinearMap.lTensor _ ((LinearMap.toSpanSingleton B M m).restrictScalars A)
  have hzero (z : p.asIdeal.ResidueField ⊗[A] M) : z = 0 := by
    induction z with
    | zero => rfl
    | tmul x m =>
      have h₁ : φ m (x ⊗ₜ 1) = x ⊗ₜ m := by simp [φ]
      rw [← h₁, Subsingleton.elim (x ⊗ₜ[A] (1 : B)) 0, map_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  obtain ⟨z, hz⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[A] M)
  exact hz (hzero z)

end Algebra

section Module

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)

/-- VIII.4.10: there is a quasi-coherent module of finite type on `Y'`, with support `Y'`, which is
flat over `Y`. -/
def HasFullFlatModule : Prop :=
  ∃ F : Y'.Modules, F.IsQuasicoherent ∧ F.IsFiniteType ∧ (∀ y, F.FlatAt g y) ∧
    ∀ y, Nontrivial (F.presheaf.stalk y)

/-- The stalks of a quasi-coherent module of finite type are finite modules. -/
lemma finite_stalk_module {V : Y.Opens} (hV : IsAffineOpen V) (F : Y.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] (y : V) :
    Module.Finite (Y.presheaf.stalk (y : Y)) (F.presheaf.stalk (y : Y)) := by
  have : Module.Finite Γ(Y, V) Γ(F, V) := F.finite_sections hV
  exact Module.Finite.equiv (F.isBaseChange_germₗ hV y).equiv

variable {g}

/-- VIII.4.10: under this condition, generizations lift along `g`. -/
theorem HasFullFlatModule.generalizingMap (h : HasFullFlatModule g) : GeneralizingMap g := by
  obtain ⟨F, hqc, hft, hfl, hne⟩ := h
  intro y' y₁ hy₁
  let _ : Algebra (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') := (g.stalkMap y').hom.toAlgebra
  let _ : Module (Y.presheaf.stalk (g y')) (F.presheaf.stalk y') := F.stalkModuleOver g y'
  have : IsScalarTower (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') (F.presheaf.stalk y') :=
    IsScalarTower.of_compHom _ _ _
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y')) :=
    inferInstanceAs (IsLocalHom (g.stalkMap y').hom)
  have : Module.Flat (Y.presheaf.stalk (g y')) (F.presheaf.stalk y') := hfl y'
  have := hne y'
  have : Module.Finite (Y'.presheaf.stalk y') (F.presheaf.stalk y') := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      Y'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y') isOpen_univ
    exact finite_stalk_module hV F ⟨y', hyV⟩
  have hsurj := comap_surjective_of_flat_module (A := Y.presheaf.stalk (g y'))
    (B := Y'.presheaf.stalk y') (F.presheaf.stalk y')
  have hy₁' : y₁ ∈ Set.range (Y.fromSpecStalk (g y')) := by
    rw [Scheme.range_fromSpecStalk]
    exact hy₁
  obtain ⟨p, rfl⟩ := hy₁'
  obtain ⟨q, rfl⟩ := hsurj p
  refine ⟨Y'.fromSpecStalk y' q, ?_, ?_⟩
  · have : Y'.fromSpecStalk y' q ∈ Set.range (Y'.fromSpecStalk y') := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  · exact (congr($(Scheme.SpecMap_stalkMap_fromSpecStalk (f := g) (x := y')) q)).symm

end Module

section Closure

variable {X Y Y' : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] {g : Y' ⟶ Y} (hg : GeneralizingMap g)

include hg

/-- VIII.4.1 for VIII.4.10: if generizations lift along `g` and `f` is quasi-compact, then
`g⁻¹(closure f(X)) = closure (g⁻¹ f(X))`. -/
theorem preimage_closure_range_of_generalizingMap :
    g ⁻¹' closure (Set.range f) = closure (g ⁻¹' Set.range f) := by
  refine subset_antisymm (fun y' hy' ↦ ?_) (g.continuous.closure_preimage_subset _)
  obtain ⟨x, hx⟩ := exists_specializes_of_mem_closure_range f hy'
  obtain ⟨y'', hy'', e⟩ := hg hx
  have : y'' ∈ g ⁻¹' Set.range f := ⟨x, e.symm⟩
  exact closure_mono (Set.singleton_subset_iff.mpr this) (specializes_iff_mem_closure.mp hy'')

/-- VIII.4.1 for VIII.4.10, for the image of a closed subset. -/
theorem preimage_closure_image_of_generalizingMap {T : Set X} (hT : IsClosed T) :
    g ⁻¹' closure (f '' T) = closure (g ⁻¹' (f '' T)) := by
  obtain ⟨W, k, hk, e⟩ := exists_quasiCompact_range_eq_image f hT
  rw [← e]
  exact preimage_closure_range_of_generalizingMap k hg

end Closure

section Quotient

variable {Y Y' : Scheme.{u}} {g : Y' ⟶ Y} (hg : GeneralizingMap g) [QuasiCompact g]

include hg

/-- VIII.4.2 for VIII.4.10: a closed subset `Z'` of `Y'` which is saturated for `g` satisfies
`Z' = g⁻¹(closure g(Z'))`. -/
theorem eq_preimage_closure_image_of_generalizingMap {Z' : Set Y'} (hZ' : IsClosed Z')
    (hsat : g ⁻¹' (g '' Z') = Z') : Z' = g ⁻¹' closure (g '' Z') := by
  rw [preimage_closure_image_of_generalizingMap g hg hZ', hsat, hZ'.closure_eq]

/-- VIII.4.3 for VIII.4.10: a surjective quasi-compact morphism along which generizations lift is a
topological quotient map. -/
theorem isQuotientMap_of_generalizingMap [Surjective g] : IsQuotientMap g := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨g.surjective, fun s ↦ ⟨fun hs ↦ hs.preimage g.continuous, fun hs ↦ ?_⟩⟩
  have himg : g '' (g ⁻¹' s) = s := Set.image_preimage_eq _ g.surjective
  have key := eq_preimage_closure_image_of_generalizingMap hg hs (by rw [himg])
  rw [himg] at key
  have : s = closure s := (Set.preimage_injective.mpr g.surjective) key
  rw [this]
  exact isClosed_closure

/-- VIII.4.4 (open sets) for VIII.4.10. -/
theorem existsUnique_isOpen_preimage_eq_of_generalizingMap [Surjective g] {U' : Set Y'}
    (hU' : IsOpen U') (h : pullback.fst g g ⁻¹' U' = pullback.snd g g ⁻¹' U') :
    ∃! U : Set Y, IsOpen U ∧ g ⁻¹' U = U' := by
  obtain ⟨U, hU, hU₁⟩ := existsUnique_preimage_eq g h
  exact ⟨U, ⟨(isQuotientMap_of_generalizingMap hg).isOpen_preimage.mp (hU ▸ hU'), hU⟩,
    fun V hV ↦ hU₁ V hV.2⟩

/-- VIII.4.4 (closed sets) for VIII.4.10. -/
theorem existsUnique_isClosed_preimage_eq_of_generalizingMap [Surjective g] {F' : Set Y'}
    (hF' : IsClosed F') (h : pullback.fst g g ⁻¹' F' = pullback.snd g g ⁻¹' F') :
    ∃! F : Set Y, IsClosed F ∧ g ⁻¹' F = F' := by
  obtain ⟨F, hF, hF₁⟩ := existsUnique_preimage_eq g h
  exact ⟨F, ⟨(isQuotientMap_of_generalizingMap hg).isClosed_preimage.mp (hF ▸ hF'), hF⟩,
    fun V hV ↦ hF₁ V hV.2⟩

/-- VIII.4.5 for VIII.4.10: the image of a quasi-compact `f` is locally closed iff its inverse image
in `Y'` is. -/
theorem isLocallyClosed_preimage_iff_of_generalizingMap [Surjective g] {X : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] :
    IsLocallyClosed (g ⁻¹' Set.range f) ↔ IsLocallyClosed (Set.range f) :=
  ⟨isLocallyClosed_of_isQuotientMap (isQuotientMap_of_generalizingMap hg)
    (preimage_closure_range_of_generalizingMap f hg), fun h ↦ h.preimage g.continuous⟩

end Quotient

section Maps

variable {A X Y Z : Scheme.{u}} {fst : A ⟶ X} {snd : A ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (h : IsPullback fst snd f g) (hf : GeneralizingMap f) [Surjective f]

include h hf

/-- VIII.4.6 (open maps) for VIII.4.10. -/
theorem isOpenMap_of_generalizingMap [QuasiCompact f] (hfst : IsOpenMap fst) : IsOpenMap g := by
  intro U hU
  rw [← (isQuotientMap_of_generalizingMap hf).isOpen_preimage,
    ← Scheme.image_preimage_eq_of_isPullback h.flip]
  exact hfst _ (hU.preimage snd.continuous)

/-- VIII.4.6 (closed maps) for VIII.4.10. -/
theorem isClosedMap_of_generalizingMap [QuasiCompact f] (hfst : IsClosedMap fst) :
    IsClosedMap g := by
  intro F hF
  rw [← (isQuotientMap_of_generalizingMap hf).isClosed_preimage,
    ← Scheme.image_preimage_eq_of_isPullback h.flip]
  exact hfst _ (hF.preimage snd.continuous)

/-- VIII.4.6 (homeomorphisms into) for VIII.4.10. As in SGA's N.B., `f` need not be
quasi-compact. -/
theorem isEmbedding_of_generalizingMap [QuasiCompact g] (hfst : IsEmbedding fst) :
    IsEmbedding g := by
  have : Surjective snd := MorphismProperty.of_isPullback h ‹_›
  refine isEmbedding_of_isClosed_eq g.continuous (injective_of_isPullback h hfst.injective)
    fun F hF ↦ ?_
  apply (Set.preimage_injective.mpr snd.surjective)
  have e₁ : fst '' (snd ⁻¹' F) = f ⁻¹' (g '' F) := Scheme.image_preimage_eq_of_isPullback h.flip F
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, ← h.w,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
    preimage_closure_image_of_generalizingMap g hf hF, ← e₁,
    ← hfst.isInducing.closure_eq_preimage_closure_image, (hF.preimage snd.continuous).closure_eq]

/-- VIII.4.6 (homeomorphisms) for VIII.4.10. -/
theorem isHomeomorph_of_generalizingMap [QuasiCompact f] (hfst : IsHomeomorph fst) :
    IsHomeomorph g :=
  ⟨g.continuous, isOpenMap_of_generalizingMap h hf hfst.isOpenMap,
    bijective_of_isPullback h hfst.bijective⟩

end Maps

section Example

/-- The sum of the spectra of the local rings of `Spec R`, over `Spec R`. -/
noncomputable def sumOfLocalRings (R : Type u) [CommRing R] :
    (∐ fun p : PrimeSpectrum R ↦ Spec (.of (Localization.AtPrime p.asIdeal))) ⟶ Spec (.of R) :=
  Sigma.desc fun p ↦ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime p.asIdeal)))

set_option backward.isDefEq.respectTransparency.types false in
instance (R : Type u) [CommRing R] : Flat (sumOfLocalRings R) := by
  refine IsZariskiLocalAtSource.sigmaDesc fun p ↦ ?_
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change RingHom.Flat (algebraMap R (Localization.AtPrime p.asIdeal))
  rw [RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat _ p.asIdeal.primeCompl

instance (R : Type u) [CommRing R] : Surjective (sumOfLocalRings R) := by
  refine ⟨fun p ↦ ?_⟩
  change PrimeSpectrum R at p
  let q : Spec (.of (Localization.AtPrime p.asIdeal)) :=
    IsLocalRing.closedPoint (Localization.AtPrime p.asIdeal)
  refine ⟨Sigma.ι (fun p : PrimeSpectrum R ↦ Spec (.of (Localization.AtPrime p.asIdeal))) p q, ?_⟩
  rw [← Scheme.Hom.comp_apply, sumOfLocalRings, Sigma.ι_desc]
  exact PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := PrimeSpectrum.asIdeal p))

set_option backward.isDefEq.respectTransparency false in
/-- For `R` a domain of dimension at most one, the inverse image of the generic point in the sum of
the spectra of the local rings is open. -/
theorem isOpen_preimage_sumOfLocalRings (R : Type u) [CommRing R] [IsDomain R]
    [Ring.DimensionLEOne R] :
    IsOpen (sumOfLocalRings R ⁻¹' ({⊥} : Set (PrimeSpectrum R))) := by
  -- it is enough to look at each of the spectra
  let X := fun p : PrimeSpectrum R ↦ Spec (.of (Localization.AtPrime p.asIdeal))
  let 𝒰 := AlgebraicGeometry.sigmaOpenCover X
  rw [𝒰.isOpenCover_opensRange.isOpen_iff_inter]
  intro p
  change PrimeSpectrum R at p
  have h𝒰 : 𝒰.f p = Sigma.ι X p := rfl
  rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
  refine (𝒰.f p).isOpenEmbedding.isOpenMap _ ?_
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, h𝒰, sumOfLocalRings,
    Sigma.ι_desc]
  change IsOpen (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal)) ⁻¹' {⊥})
  by_cases hp : p.asIdeal = ⊥
  · -- the local ring is the fraction field
    convert isOpen_univ
    rw [Set.eq_univ_iff_forall]
    intro x
    refine PrimeSpectrum.ext (le_bot_iff.1 ?_)
    rw [← hp]
    exact ((IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime p.asIdeal) p.asIdeal)
      ⟨x.asIdeal, x.2⟩).2.2
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    convert (PrimeSpectrum.basicOpen (algebraMap R (Localization.AtPrime p.asIdeal) a)).isOpen
    ext x
    have hle : x.asIdeal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) ≤ p.asIdeal :=
      ((IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime p.asIdeal) p.asIdeal)
        ⟨x.asIdeal, x.2⟩).2.2
    have hxp : (x.asIdeal.comap (algebraMap R (Localization.AtPrime p.asIdeal))).IsPrime :=
      inferInstance
    constructor
    · intro hx hax
      have h₁ : x.asIdeal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ :=
        congrArg PrimeSpectrum.asIdeal (show _ = (⊥ : PrimeSpectrum R) from hx)
      have h₂ : a ∈ x.asIdeal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) := hax
      rw [h₁] at h₂
      exact ha0 h₂
    · intro hx
      refine PrimeSpectrum.ext (by_contra fun hne ↦ hx ?_)
      have hmax := hxp.isMaximal hne
      have heq := hmax.eq_of_le p.2.ne_top hle
      change a ∈ x.asIdeal.comap (algebraMap R (Localization.AtPrime p.asIdeal))
      rw [heq]
      exact ha

/-- VIII.4.9, last example: a flat surjective morphism which is not quasi-compact need not be a
topological quotient map. SGA's example with `Y = Spec ℤ`: in the sum of the spectra of the local
rings, the inverse image of the generic point is open, but the generic point is not open. -/
theorem exists_flat_surjective_not_isQuotientMap :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y), Surjective f ∧ Flat f ∧ ¬ IsQuotientMap f := by
  refine ⟨_, _, sumOfLocalRings ℤ, inferInstance, inferInstance, fun h ↦ ?_⟩
  exact not_isOpen_singleton_bot_int
    (h.isOpen_preimage.1 (isOpen_preimage_sumOfLocalRings ℤ))

end Example

end SGA.SGA1.ExposeVIII
