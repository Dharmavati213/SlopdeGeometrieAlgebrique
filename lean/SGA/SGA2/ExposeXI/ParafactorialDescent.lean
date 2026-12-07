/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.ParafactorialLocal
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# SGA 2, Exposé XI, 3.6: descent of parafactoriality

SGA 2 XI.3.6: let `f : X₁ ⟶ X` be faithfully flat and quasi-compact, `Z ⊆ X` closed. If
`(X₁, f⁻¹(Z))` is parafactorial, so is `(X, Z)`. SGA descends the direct image `i_* ℒ`. Here, by
XI.3.3, it is enough to treat local rings: for `z ∈ Z` choose `z₁` above `z` with no proper
generization above `z`. Then `A = 𝒪_{X,z} → B = 𝒪_{X₁,z₁}` is flat and local and `𝔪_B` is the only
prime above `𝔪_A`; so `depth A = depth B ≥ 2`, the punctured spectrum of `B` is the inverse image of
that of `A`, and `Pic` of the latter injects into `Pic` of the former ([Stacks, Tag 0CDY]).

* `IsParafactorial.of_flat`: the statement for local rings;
* `parafactorialDescentStatement`: XI.3.6 (for `X₁` locally noetherian).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXI

section Local

variable {A B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B]
  [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Module.Flat A B]
  (hfib : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = maximalIdeal A →
    q = maximalIdeal B)

include hfib

omit [IsNoetherianRing A] in
/-- Let `A → B` be a flat local homomorphism of noetherian local rings such that `𝔪_B` is the only
prime above `𝔪_A`. Then `depth B = depth A` ([Stacks, Tag 0337]: the fibre has dimension `0`). -/
theorem depth_eq_of_flat_of_forall_comap_eq : Module.depth B (maximalIdeal B) B =
    Module.depth A (maximalIdeal A) A := by
  let I := (maximalIdeal A).map (algebraMap A B)
  have hI : I ≤ maximalIdeal B := ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 1 3).1 ‹_›
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hI)
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty B (B ⧸ I)
  have hpI : I ≤ p := by
    have h1 := hp.annihilator_le
    rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at h1
  have hpm : p = maximalIdeal B := hfib p hp.isPrime (le_antisymm
    (le_maximalIdeal (Ideal.comap_ne_top _ hp.isPrime.ne_top)) (Ideal.map_le_iff_le_comap.1 hpI))
  subst hpm
  have h0 := Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes hp
  have hdim : ringKrullDim (B ⧸ maximalIdeal B) = 0 :=
    ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
      (maximalIdeal.isMaximal B))
  rw [hdim] at h0
  have h0' : Module.depth B (maximalIdeal B) (B ⧸ I) = 0 :=
    le_antisymm (by exact_mod_cast h0) bot_le
  rw [Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal A B]
  exact (congrArg _ h0').trans (add_zero _)

/-- XI.3.6 for local rings: let `A → B` be a flat local homomorphism of noetherian local rings such
that `𝔪_B` is the only prime above `𝔪_A`. If `B` is parafactorial, so is `A`. -/
theorem IsParafactorial.of_flat (hB : IsParafactorial B) : IsParafactorial A := by
  have hdepth : 2 ≤ Module.depth A (maximalIdeal A) A := by
    rw [← depth_eq_of_flat_of_forall_comap_eq hfib]
    exact hB.two_le_depth
  refine isParafactorial_of_depth A hdepth ?_
  let P : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let U : (Spec (.of A)).Opens := Stacks.puncturedSpectrum A
  -- the punctured spectrum of `B` is the inverse image of that of `A`
  have hpre : P ⁻¹ᵁ U = Stacks.puncturedSpectrum B := by
    refine Opens.ext (Set.ext fun x ↦ not_congr ?_)
    change P x = closedPoint A ↔ x = closedPoint B
    constructor
    · intro hx
      exact PrimeSpectrum.ext (hfib (PrimeSpectrum.asIdeal x) (PrimeSpectrum.isPrime x)
        (congrArg PrimeSpectrum.asIdeal hx))
    · rintro rfl
      exact PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap (algebraMap A B))
  have hpicB : Subsingleton (P ⁻¹ᵁ U).toScheme.picardGroup :=
    subsingleton_picardGroup_of_eq hpre.symm hB.subsingleton_picardGroup
  have hcompact : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (U.1 : Set (PrimeSpectrum A)))
  have hiso : IsIso ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop) :=
    IsIso.comp_isIso' inferInstance
      (Stacks.AlgebraicGeometry.PicardBaseChange.isIso_puncturedSpectrum_ι_appTop A hdepth)
  have hlocal : IsLocalRing Γ(U.toScheme, ⊤) :=
    (asIso ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop)).commRingCatIsoToRingEquiv.isLocalRing
  have hff : (algebraMap A B).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj := open Stacks.AlgebraicGeometry.PicardBaseChange in
    injective_schemePullbackClass_of_faithfullyFlat (algebraMap A B) hff U.ι
  let e := (isPullback_morphismRestrict P U).isoPullback
  have hpb : Subsingleton (Stacks.Picard.ofScheme (pullback U.ι P)) :=
    Stacks.PuncturedSpectrumPicard.subsingleton_picard_of_schemeIso e.symm hpicB
  exact hinj.subsingleton

end Local

/-- **SGA 2 XI.3.6**: let `X` and `X₁` be locally noetherian, `Z ⊆ X` closed and `f : X₁ ⟶ X`
faithfully flat and quasi-compact. If `(X₁, f⁻¹(Z))` is parafactorial, so is `(X, Z)`.

Compared with SGA: `X₁` is assumed locally noetherian (SGA assumes it only of `X`). -/
theorem parafactorialDescentStatement : ParafactorialDescentStatement.{u} := by
  intro X X₁ _ _ f _ _ _ Z h
  refine isParafactorialPair_of_forall_isParafactorial Z fun z hz ↦ ?_
  -- a point above `z` with no proper generization above `z`
  obtain ⟨z₁, hz₁C, hz₁⟩ := exists_mem_forall_specializes_eq (C := f ⁻¹' closure {z})
    (isClosed_closure.preimage f.continuous) (by
      obtain ⟨y, hy⟩ := f.surjective z
      exact ⟨y, by rw [Set.mem_preimage, hy]; exact subset_closure rfl⟩)
  have hgen : f z₁ = z := by
    obtain ⟨y, hy, hyz⟩ := (Flat.generalizingMap f) (specializes_iff_mem_closure.2 hz₁C)
    rw [← hz₁ y (by rw [Set.mem_preimage, hyz]; exact subset_closure rfl) hy, hyz]
  subst hgen
  have hB : IsParafactorial (X₁.presheaf.stalk z₁) :=
    isParafactorial_stalk_of_isParafactorialPair h hz
  algebraize [(f.stalkMap z₁).hom]
  have hflat : Module.Flat (X.presheaf.stalk (f z₁)) (X₁.presheaf.stalk z₁) := Flat.stalkMap f z₁
  have hloc : IsLocalHom (algebraMap (X.presheaf.stalk (f z₁)) (X₁.presheaf.stalk z₁)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap z₁).hom)
  refine IsParafactorial.of_flat (B := X₁.presheaf.stalk z₁) (fun q hq hqc ↦ ?_) hB
  -- a prime above `𝔪` is a generization of `z₁` above `z`
  let y : Spec (X₁.presheaf.stalk z₁) := ⟨q, hq⟩
  have hy : X₁.fromSpecStalk z₁ y = z₁ := by
    refine hz₁ _ ?_ ?_
    · have h1 : Spec.map (f.stalkMap z₁) y = closedPoint (X.presheaf.stalk (f z₁)) :=
        PrimeSpectrum.ext hqc
      have h2 : f (X₁.fromSpecStalk z₁ y) = f z₁ := by
        change (X₁.fromSpecStalk z₁ ≫ f) y = f z₁
        rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
        change X.fromSpecStalk (f z₁) (Spec.map (f.stalkMap z₁) y) = f z₁
        rw [h1]
        exact Scheme.fromSpecStalk_closedPoint
      rw [Set.mem_preimage, h2]
      exact subset_closure rfl
    · have := (IsLocalRing.specializes_closedPoint y).map (X₁.fromSpecStalk z₁).continuous
      rwa [Scheme.fromSpecStalk_closedPoint] at this
  have hyc : y = closedPoint (X₁.presheaf.stalk z₁) :=
    (X₁.fromSpecStalk z₁).isEmbedding.injective
      (hy.trans Scheme.fromSpecStalk_closedPoint.symm)
  exact congrArg PrimeSpectrum.asIdeal hyc

end SGA.SGA2.ExposeXI
