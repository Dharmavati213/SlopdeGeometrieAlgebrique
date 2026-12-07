/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.PurityHypersurface
import SGA.SGA2.ExposeXII.NormalFlatness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityPowerSeriesFullyFaithful
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.PuncturedComplement

/-!
# SGA 2, Exposé XII, 4.5: sections on the punctured spectrum of a complete local ring

Let `A` be a noetherian local ring, `J` a proper ideal with `A` `J`-adically complete, `U` the
punctured spectrum of `A` and `U₀ = V(J) ∩ U`, with the closed immersion `puncturedι A J : U₀ ⟶ U`.
Suppose `depth A/Jⁿ⁺¹ ≥ 2` for all `n`. (Under SGA's hypothesis that `gr_J(A)` is free over
`A₀ = A/J` this follows from `depth A₀ ≥ 2`.)

* `sectionsCompleteFiniteLocallyFree_puncturedι`: XII.4.5, full faithfulness:
  `Γ(U, E) = lim_n Γ(U_n, E_n)` for every finite locally free `E` on `U`;
* `fullyFaithful_pullback_puncturedι`: XII.4.6 a): the restriction of étale coverings from `U` to
  `U₀` is fully faithful.

SGA deduces this from the comparison theorem of Exposé IX on the Rees algebra of `J`. Here it is
elementary: `Γ(U_n, 𝒪) = A/Jⁿ⁺¹` because of the depth, so `lim_n Γ(U_n, 𝒪) = A`, which is a retract
of `Γ(U, 𝒪)`, hence equal to it; and the general `E` is the kernel of a map between free modules
([Stacks, Tag 0EKP]).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (nthInfinitesimalNeighbourhood nthInfinitesimalNeighbourhoodι)

section ClosedImmersions

/-- Two closed immersions with the same ideal have isomorphic sources. -/
theorem exists_iso_of_ker_eq {Y Z X : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X) [IsClosedImmersion f]
    [IsClosedImmersion g] (h : f.ker = g.ker) : ∃ e : Y ≅ Z, e.hom ≫ g = f := by
  have h1 : IsClosedImmersion.lift g f h.ge ≫ g = f := IsClosedImmersion.lift_fac _ _ _
  have h2 : IsClosedImmersion.lift f g h.le ≫ f = g := IsClosedImmersion.lift_fac _ _ _
  refine ⟨⟨IsClosedImmersion.lift g f h.ge, IsClosedImmersion.lift f g h.le, ?_, ?_⟩, h1⟩
  · rw [← cancel_mono f, Category.assoc, h2, h1, Category.id_comp]
  · rw [← cancel_mono g, Category.assoc, h1, h2, Category.id_comp]

end ClosedImmersions

variable (A : Type u) [CommRing A] (J : Ideal A)

/-- The closed immersion `Spec(A/Jⁿ) ⟶ Spec A`. -/
noncomputable abbrev specQuotient (K : Ideal A) : Spec (.of (A ⧸ K)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))

instance (K : Ideal A) : IsClosedImmersion (specQuotient A K) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance (K : Ideal A) (W : (Spec (.of A)).Opens) : IsClosedImmersion (specQuotient A K ∣_ W) :=
  IsZariskiLocalAtTarget.restrict (inferInstanceAs (IsClosedImmersion (specQuotient A K))) W

/-- The ideal of `V(Jⁿ) ∩ W` in `W` is the `n`-th power of the ideal of `V(J) ∩ W`. -/
theorem ker_specQuotient_pow_restrict (n : ℕ) (W : (Spec (.of A)).Opens) :
    (specQuotient A (J ^ n) ∣_ W).ker = (specQuotient A J ∣_ W).ker ^ n := by
  rw [AlgebraicGeometry.ker_morphismRestrict_spec_quotientMk,
    AlgebraicGeometry.ker_morphismRestrict_spec_quotientMk, Ideal.map_pow]
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_pow]

/-- The `n`-th infinitesimal neighbourhood of `V(J) ∩ W` in `W` is `V(Jⁿ⁺¹) ∩ W`. -/
theorem exists_iso_nthInfinitesimalNeighbourhood (n : ℕ) (W : (Spec (.of A)).Opens) :
    ∃ e : nthInfinitesimalNeighbourhood (specQuotient A J ∣_ W) n ≅
        (specQuotient A (J ^ (n + 1)) ⁻¹ᵁ W).toScheme,
      e.hom ≫ (specQuotient A (J ^ (n + 1)) ∣_ W) =
        nthInfinitesimalNeighbourhoodι (specQuotient A J ∣_ W) n :=
  exists_iso_of_ker_eq _ _ <| by
    rw [Stacks.Algebraization.ker_nthInfinitesimalNeighbourhoodι, ker_specQuotient_pow_restrict]

variable [IsLocalRing A]

/-- The preimage of the punctured spectrum of `A` is that of `A/K`. -/
theorem specQuotient_preimage_puncturedSpectrum (K : Ideal A) [Nontrivial (A ⧸ K)] :
    specQuotient A K ⁻¹ᵁ Stacks.puncturedSpectrum A = Stacks.puncturedSpectrum (A ⧸ K) := by
  have : IsLocalHom (Ideal.Quotient.mk K) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  ext x
  change PrimeSpectrum.comap (Ideal.Quotient.mk K) x ≠ closedPoint A ↔ x ≠ closedPoint (A ⧸ K)
  rw [← IsLocalRing.comap_closedPoint (Ideal.Quotient.mk K)]
  exact not_congr
    (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective).eq_iff

/-- `U₀ ⟶ U`: the closed immersion of the punctured spectrum of `A/J` into that of `A`. -/
noncomputable abbrev puncturedι : (specQuotient A J ⁻¹ᵁ Stacks.puncturedSpectrum A).toScheme ⟶
    (Stacks.puncturedSpectrum A).toScheme :=
  specQuotient A J ∣_ Stacks.puncturedSpectrum A

variable [IsNoetherianRing A]

/-- If `depth A/Jⁿ⁺¹ ≥ 2`, the functions on the `n`-th infinitesimal neighbourhood of `U₀` in `U`
are `A/Jⁿ⁺¹`. -/
theorem exists_ringEquiv_sections_nthInfinitesimalNeighbourhood (n : ℕ)
    [Nontrivial (A ⧸ J ^ (n + 1))]
    (hdepth : 2 ≤ Module.depth (A ⧸ J ^ (n + 1)) (maximalIdeal (A ⧸ J ^ (n + 1)))
      (A ⧸ J ^ (n + 1))) :
    ∃ e : (A ⧸ J ^ (n + 1)) ≃+* Γ(nthInfinitesimalNeighbourhood (puncturedι A J) n, ⊤),
      ∀ a : A, e (Ideal.Quotient.mk _ a) =
        (nthInfinitesimalNeighbourhoodι (puncturedι A J) n).appTop
          ((Stacks.puncturedSpectrum A).ι.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) := by
  set Q := specQuotient A (J ^ (n + 1)) with hQ
  obtain ⟨ε, hε⟩ := exists_iso_nthInfinitesimalNeighbourhood A J n (Stacks.puncturedSpectrum A)
  have hV := specQuotient_preimage_puncturedSpectrum A (J ^ (n + 1))
  -- the open immersion into `Spec A/Jⁿ⁺¹`
  let j : nthInfinitesimalNeighbourhood (puncturedι A J) n ⟶ Spec (.of (A ⧸ J ^ (n + 1))) :=
    ε.hom ≫ (Q ⁻¹ᵁ Stacks.puncturedSpectrum A).ι
  have hj : Set.range j = {closedPoint (A ⧸ J ^ (n + 1))}ᶜ := by
    have h1 : Set.range j = Set.range (Q ⁻¹ᵁ Stacks.puncturedSpectrum A).ι := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨ε.hom y, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨y, rfl⟩ := ε.hom.surjective y
        exact ⟨y, rfl⟩
    rw [h1, Scheme.Opens.range_ι, hV]
    rfl
  have hbij : Function.Bijective ((Scheme.ΓSpecIso (.of (A ⧸ J ^ (n + 1)))).inv ≫ j.appTop) :=
    Stacks.LocalCohomology.bijective_appTop_of_punctured_of_depth_ge_two _ j hj hdepth
  have hfac : j ≫ Q = nthInfinitesimalNeighbourhoodι (puncturedι A J) n ≫
      (Stacks.puncturedSpectrum A).ι := by
    rw [← hε, Category.assoc, Category.assoc, morphismRestrict_ι]
  refine ⟨RingEquiv.ofBijective
    ((Scheme.ΓSpecIso (.of (A ⧸ J ^ (n + 1)))).inv ≫ j.appTop).hom hbij, fun a ↦ ?_⟩
  have hnat : (Scheme.ΓSpecIso (.of A)).inv ≫ Q.appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))) ≫
        (Scheme.ΓSpecIso (.of (A ⧸ J ^ (n + 1)))).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have key : CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))) ≫
      (Scheme.ΓSpecIso (.of (A ⧸ J ^ (n + 1)))).inv ≫ j.appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (Stacks.puncturedSpectrum A).ι.appTop ≫
        (nthInfinitesimalNeighbourhoodι (puncturedι A J) n).appTop := by
    rw [← Category.assoc, ← hnat, Category.assoc, ← Scheme.Hom.comp_appTop, hfac,
      Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom key a

omit [IsNoetherianRing A] in
/-- The depth of `A/K` over `A` is its depth as a local ring. -/
theorem depth_quotient_eq (K : Ideal A) [Nontrivial (A ⧸ K)] :
    Module.depth (A ⧸ K) (maximalIdeal (A ⧸ K)) (A ⧸ K) =
      Module.depth A (maximalIdeal A) (A ⧸ K) := by
  have h : Function.Surjective (algebraMap A (A ⧸ K)) := Ideal.Quotient.mk_surjective
  rw [Module.depth_eq_depth_map_algebraMap h (maximalIdeal A) (A ⧸ K),
    IsLocalRing.map_maximalIdeal_of_surjective _ h]

/-- **XII.4.5, full faithfulness for the structure sheaf**: let `A` be a noetherian local ring and
`J` a proper ideal such that `A` is `J`-adically complete and `depth A/Jⁿ⁺¹ ≥ 2` for all `n`. Then
`Γ(U, 𝒪_U) = lim_n Γ(U_n, 𝒪_{U_n})`. -/
theorem isInfinitesimalSectionsComplete_unit (hJ : J ≠ ⊤) [IsAdicComplete J A]
    (hdepth : ∀ n : ℕ, 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1))) :
    Stacks.Algebraization.IsInfinitesimalSectionsComplete (puncturedι A J)
      (SheafOfModules.unit (Stacks.puncturedSpectrum A).toScheme.ringCatSheaf) := by
  have hnt (n : ℕ) : Nontrivial (A ⧸ J ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hJ <|
      eq_top_iff.mpr (h.ge.trans (Ideal.pow_le_self n.succ_ne_zero))
  choose e he using fun n ↦ exists_ringEquiv_sections_nthInfinitesimalNeighbourhood A J n
    ((hdepth n).trans_eq (depth_quotient_eq A (J ^ (n + 1))).symm)
  exact Stacks.FundamentalGroup.isInfinitesimalSectionsComplete_of_quotientEquivs A J
    (Stacks.puncturedSpectrum A) (TopologicalSpace.NoetherianSpace.isCompact _) (puncturedι A J) e
    he

/-- **XII.4.5, full faithfulness**: under the same hypotheses, `Γ(U, E) = lim_n Γ(U_n, E_n)` for
every finite locally free `E` on `U`; equivalently `F ↦ F̂` is fully faithful on locally free
coherent `𝒪_U`-modules. -/
theorem sectionsCompleteFiniteLocallyFree_puncturedι (hJ : J ≠ ⊤) [IsAdicComplete J A]
    (hdepth : ∀ n : ℕ, 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1))) :
    Stacks.FundamentalGroup.SectionsCompleteFiniteLocallyFree (puncturedι A J) := by
  have : IsNoetherian (Stacks.puncturedSpectrum A).toScheme :=
    AlgebraicGeometry.isNoetherian_opens_spec A _
  have hqa : Scheme.IsQuasiAffine (Stacks.puncturedSpectrum A).toScheme := inferInstance
  have h := Stacks.Algebraization.sectionsComplete_chain (puncturedι A J)
  exact h.2.1 (h.1 ⟨hqa, isInfinitesimalSectionsComplete_unit A J hJ hdepth⟩)

/-- **XII.4.6 a), on coverings**: under the same hypotheses, the restriction from the étale
coverings of `U` to those of `U₀` is fully faithful. -/
theorem fullyFaithful_pullback_puncturedι (hJ : J ≠ ⊤) [IsAdicComplete J A]
    (hdepth : ∀ n : ℕ, 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1))) :
    Nonempty (SGA.SGA1.ExposeV.FEt.pullback (puncturedι A J)).FullyFaithful := by
  have : IsNoetherian (Stacks.puncturedSpectrum A).toScheme :=
    AlgebraicGeometry.isNoetherian_opens_spec A _
  open Stacks.FundamentalGroup in
  exact fullyFaithful_finiteEtaleBaseChange_of_completionFullyFaithfulOnFiniteLocallyFree
    _ ((Stacks.Algebraization.sectionsComplete_chain _).2.2.1
      (sectionsCompleteFiniteLocallyFree_puncturedι A J hJ hdepth))

end SGA.SGA2.ExposeXII
