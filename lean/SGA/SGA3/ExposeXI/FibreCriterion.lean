/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.LocalRing.Module

/-!
# SGA 3, Exposé XI: a closed subscheme that contains a fibre

Let `Y ⟶ S` be a morphism, and `Z` a closed subscheme of `Y` which is flat over `S` and of finite presentation in `Y`. If `Z` contains the fibre of
`Y` over a point `s` of `S`, then `Z` contains an open neighbourhood of every point of this fibre.

This is used in place of the infinitesimal arguments in the proof of XI 3.8. (It is a part of the fibre criterion for isomorphisms.)
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeXI

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Let `I` be a finitely generated ideal of the `A`-algebra `B`, with `B / I` flat over `A`, and `q` a prime ideal of `B`. If all elements of `I`
are zero in `κ(q) ⊗_A B`, then `I` is killed by some `f ∉ q`. -/
theorem exists_notMem_forall_mul_eq_zero (I : Ideal B) (hI : I.FG) [Module.Flat A (B ⧸ I)] (q : Ideal B) [q.IsPrime]
    (h : ∀ x ∈ I, (1 : q.ResidueField) ⊗ₜ[A] x = 0) : ∃ f ∉ q, ∀ x ∈ I, f * x = 0 := by
  have hfin : Module.Finite B I := Module.Finite.iff_fg.mpr hI
  -- `κ(q) ⊗_A I` is contained in `κ(q) ⊗_A B`
  let g : I →ₗ[A] B := (Submodule.subtype I).restrictScalars A
  let f : B →ₗ[A] B ⧸ I := (Submodule.mkQ I).restrictScalars A
  have hex : Function.Exact g f := fun y ↦ by
    change Submodule.mkQ I y = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat f (Submodule.mkQ_surjective I) g Subtype.val_injective hex q.ResidueField
  have h1 (x : I) : (1 : q.ResidueField) ⊗ₜ[A] x = 0 := hinj (by
    rw [LinearMap.lTensor_tmul, map_zero]
    exact h x x.2)
  -- so `κ(q) ⊗_B I` is zero
  have h2 (x : I) : (1 : q.ResidueField) ⊗ₜ[B] x = 0 := by
    let k : q.ResidueField ⊗[A] I →ₗ[A] q.ResidueField ⊗[B] I := TensorProduct.mapOfCompatibleSMul B A B q.ResidueField I |>.restrictScalars A
    have := congrArg k (h1 x)
    rwa [map_zero] at this
  have h3 : Subsingleton (q.ResidueField ⊗[B] I) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    induction z with
    | zero => rfl
    | tmul c x =>
      have : c ⊗ₜ[B] x = c • ((1 : q.ResidueField) ⊗ₜ[B] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, h2, smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  have h4 : (⟨q, inferInstance⟩ : PrimeSpectrum B) ∉ Module.support B I := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr h3
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at h4
  obtain ⟨f, hf, hfq⟩ := h4
  refine ⟨f, hfq, fun x hx ↦ ?_⟩
  exact congrArg Subtype.val (Module.mem_annihilator.mp hf ⟨x, hx⟩)

end Algebra

/-- A map from the spectrum of a field with value `s` factors through the residue field of `s`. -/
lemma exists_comp_fromSpecResidueField {S : Scheme.{u}} {K : Type u} [Field K] (f : Spec (.of K) ⟶ S) {s : S}
    (h : f (IsLocalRing.closedPoint K) = s) : ∃ b : Spec (.of K) ⟶ Spec (S.residueField s), b ≫ S.fromSpecResidueField s = f := by
  subst h
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S f⟩

/-- Let `i : Z ⟶ Y` be a closed immersion of finite presentation over `S`, with `Z` flat over `S`, and `y` a point of `Y` over `s ∈ S`. If `Z`
contains the fibre of `Y` over `s`, then `Z` contains an open neighbourhood of `y` in `Y`. -/
theorem exists_opens_factor {S Y Z : Scheme.{u}} (p : Y ⟶ S) (i : Z ⟶ Y) [IsClosedImmersion i] [LocallyOfFinitePresentation i] [Flat (i ≫ p)]
    (y : Y) (s : S) (hy : p y = s) (h : ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ Y) (b : T ⟶ Spec (S.residueField s)),
      a ≫ p = b ≫ S.fromSpecResidueField s → ∃ c : T ⟶ Z, c ≫ i = a) : ∃ O : Y.Opens, y ∈ O ∧ ∃ c : (O : Scheme.{u}) ⟶ Z, c ≫ i = O.ι := by
  subst hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p y)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ p ⁻¹ᵁ V from hyV) (p ⁻¹ᵁ V).isOpen
  replace hW : IsAffineOpen W := hW
  let A : CommRingCat.{u} := Γ(S, V)
  let B : CommRingCat.{u} := Γ(Y, W)
  let φ : A ⟶ B := p.appLE V W hWV
  let : Algebra A B := φ.hom.toAlgebra
  have hφ : Spec.map φ ≫ hV.fromSpec = hW.fromSpec ≫ p := hV.SpecMap_appLE_fromSpec p hW hWV
  let j : pullback i hW.fromSpec ⟶ Spec B := pullback.snd _ _
  obtain ⟨I, e, hI⟩ := IsClosedImmersion.Spec_iff.mp (show IsClosedImmersion j from MorphismProperty.pullback_snd _ _ ‹_›)
  let m : B ⟶ .of (B ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hm : Spec.map m = e.inv ≫ j := by rw [hI, Iso.inv_hom_id_assoc]
  -- `I` is finitely generated
  have hfp : LocallyOfFinitePresentation (Spec.map m) := by
    rw [hm]
    infer_instance
  have hfp' : m.hom.FinitePresentation := (LocallyOfFinitePresentation.SpecMap_iff m).mp hfp
  have hfg : I.FG := by
    let : Algebra B (B ⧸ I) := m.hom.toAlgebra
    have : Algebra.FinitePresentation B (B ⧸ I) := hfp'
    have h1 := Algebra.FinitePresentation.ker_fG_of_surjective (R := B) (Algebra.ofId B (B ⧸ I)) Ideal.Quotient.mk_surjective
    have h2 : RingHom.ker (Algebra.ofId B (B ⧸ I)).toRingHom = I := Ideal.mk_ker
    rwa [h2] at h1
  -- `B / I` is flat over `A`
  have hflat : Flat (Spec.map m ≫ Spec.map φ) := by
    have h1 : Flat ((Spec.map m ≫ Spec.map φ) ≫ hV.fromSpec) := by
      rw [Category.assoc, hφ, hm, Category.assoc]
      change Flat (e.inv ≫ pullback.snd _ _ ≫ _ ≫ p)
      rw [← pullback.condition_assoc]
      infer_instance
    have h2 : IsPullback (𝟙 _) (Spec.map m ≫ Spec.map φ) ((Spec.map m ≫ Spec.map φ) ≫ hV.fromSpec) hV.fromSpec :=
      ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst) (fun c ↦ by simp)
        (fun c ↦ (cancel_mono hV.fromSpec).mp (by simpa using c.condition)) fun c k hk _ ↦ by simpa using hk⟩⟩
    exact MorphismProperty.of_isPullback (P := @Flat) h2 h1
  have hflat' : Module.Flat A (B ⧸ I) := by
    rw [← Spec.map_comp, Flat.SpecMap_iff] at hflat
    exact hflat
  -- the prime ideal of `y`
  let q : Spec B := hW.primeIdealOf ⟨y, hyW⟩
  have hq : hW.fromSpec q = y := hW.fromSpec_primeIdealOf ⟨y, hyW⟩
  let K := q.asIdeal.ResidueField
  let T := K ⊗[A] B
  let l : CommRingCat.of K ⟶ .of T := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom)
  let r : B ⟶ .of T := CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[A] T).toRingHom
  let κ : B ⟶ .of K := CommRingCat.ofHom (algebraMap B K)
  have hlr : φ ≫ r = (φ ≫ κ) ≫ l := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    change (1 : K) ⊗ₜ[A] (algebraMap A B a) = algebraMap A K a ⊗ₜ[A] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hcl : Spec.map κ (IsLocalRing.closedPoint K) = q := PrimeSpectrum.ext (by
    have h1 : IsLocalRing.maximalIdeal K = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    change (IsLocalRing.maximalIdeal K).comap (algebraMap B K) = q.asIdeal
    rw [h1, ← RingHom.ker_eq_comap_bot]
    exact Ideal.ker_algebraMap_residueField q.asIdeal)
  obtain ⟨b, hb⟩ := exists_comp_fromSpecResidueField (Spec.map κ ≫ hW.fromSpec ≫ p) (s := p y) (by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hcl, hq])
  obtain ⟨c, hc⟩ := h (Spec.map r ≫ hW.fromSpec) (Spec.map l ≫ b) (by
    rw [Category.assoc, Category.assoc, hb, ← hφ, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hlr, Category.assoc])
  let d : Spec (.of T) ⟶ Spec (.of (B ⧸ I)) := pullback.lift c (Spec.map r) hc ≫ e.hom
  have hd : d ≫ Spec.map m = Spec.map r := by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_snd _ _ _
  have hzero (x : B) (hx : x ∈ I) : (1 : K) ⊗ₜ[A] x = 0 := by
    obtain ⟨d', hd'⟩ := Spec.map_surjective d
    rw [← hd', ← Spec.map_comp, Spec.map_inj] at hd
    have h1 : d'.hom (Ideal.Quotient.mk I x) = (1 : K) ⊗ₜ[A] x := congr(($hd).hom x)
    rw [← h1, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  obtain ⟨f, hfq, hf⟩ := exists_notMem_forall_mul_eq_zero (A := A) I hfg q.asIdeal hzero
  -- the open subset of `Y` defined by `f`
  let L : CommRingCat.{u} := .of (Localization.Away f)
  let g : B ⟶ L := CommRingCat.ofHom (algebraMap B (Localization.Away f))
  have hg : IsOpenImmersion (Spec.map g) := IsOpenImmersion.of_isLocalization f
  have hgI (x : B) (hx : x ∈ I) : g.hom x = 0 := by
    have h1 : g.hom f * g.hom x = 0 := by rw [← map_mul, hf x hx, map_zero]
    exact (IsLocalization.Away.algebraMap_isUnit f : IsUnit (algebraMap B (Localization.Away f) f)).mul_right_eq_zero.mp h1
  let g' : CommRingCat.of (B ⧸ I) ⟶ L := CommRingCat.ofHom (Ideal.Quotient.lift I g.hom hgI)
  have hg' : m ≫ g' = g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    exact Ideal.Quotient.lift_mk I g.hom hgI
  let v : Spec L ⟶ Y := Spec.map g ≫ hW.fromSpec
  refine ⟨v.opensRange, ?_, v.isoOpensRange.inv ≫ Spec.map g' ≫ e.inv ≫ pullback.fst _ _, ?_⟩
  · have h1 : q ∈ Set.range (Spec.map g) := by
      have h2 := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
      exact (Set.ext_iff.mp h2 q).mpr hfq
    obtain ⟨z, hz⟩ := h1
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, hq]⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition]
    change _ ≫ _ ≫ _ ≫ j ≫ _ = _
    rw [← reassoc_of% hm, ← Spec.map_comp_assoc, hg']
    exact v.isoOpensRange_inv_comp

end SGA.SGA3.ExposeXI
