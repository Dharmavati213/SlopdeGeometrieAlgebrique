/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DesingularizationCurvesStrong
import SGA.SGA1.ExposeXIII.NormalCrossingsSpecialization
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullbackCycles.SchemeTheoreticImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-!
# Smooth curves over an algebraically closed field: change of the field

Let `V` be a smooth curve over an algebraically closed field `k`, and `L` the set of the primes which are invertible in `k`.

* `exists_proper_normalCrossings`: `V` is an open part of a proper scheme, and the complement is a divisor with normal crossings. (The proper scheme is a smooth curve, and
  the complement is a finite set of points.)
* `exists_bijective_proLMap_of_smooth_curve`: the fundamental groups of `V` and of `V_Ω` have the same maximal pro-`L` quotient, for every separably closed field `Ω`
  over `k`.

This is a case of SGA 4 XVI 1.6. The proof uses the theory of tame coverings (SGA 1 XIII 2.9).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

namespace SGA.SGA4.ExposeXVI

/-- A separably closed field is a strictly henselian local ring. -/
lemma isStrictlyHenselian_field (k : Type u) [Field k] [IsSepClosed k] : IsStrictlyHenselian k where
  isSepClosed_residueField := by
    have : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.1 (Field.toIsField k)
    let e : k ≃+* IsLocalRing.ResidueField k :=
      RingEquiv.ofBijective (IsLocalRing.residue k) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
    exact IsSepClosed.of_ringEquiv' e

variable {k : Type u} [Field k] [IsAlgClosed k] {V : Scheme.{u}} (g : V ⟶ Spec (.of k))

/-- A smooth integral scheme `V` of dimension at most one over an algebraically closed field, separated and of finite type, is an open part of a proper scheme `Z`, and the
complement is a divisor with normal crossings. -/
theorem exists_proper_normalCrossings [Smooth g] [IsSeparated g] [QuasiCompact g] [IsIntegral V] (hdim : topologicalKrullDim V ≤ 1) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ Spec (.of k)) (_ : IsProper p) (X : Z.Opens) (e : V ≅ X), e.hom ≫ X.ι ≫ p = g ∧
      IsNormalCrossingsSupport p (X : Set Z)ᶜ := by
  obtain ⟨c, hc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace g
  let i : V ⟶ c.space := c.immersion
  have hq : QuasiCompact i := hc
  have hint : IsIntegral i.image := Stacks.Chow.isIntegral_image i
  have hdom : IsDominant i.toImage := AlgebraicGeometry.Scheme.instIsDominantToImageOfQuasiCompact i
  have hopen : IsOpenImmersion i.toImage := isOpenImmersion_toImage i (.inl hq)
  let p₀ : i.image ⟶ Spec (.of k) := i.imageι ≫ c.toBase
  have hp₀ : IsProper p₀ := inferInstance
  have hw : i.toImage ≫ p₀ = g := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact CompactificationOf.immersion_toBase c
  have hp₁ : LocallyOfFiniteType p₀ := IsProper.toLocallyOfFiniteType
  have hp₂ : UniversallyClosed p₀ := IsProper.toUniversallyClosed
  have hp₃ : QuasiCompact p₀ := instQuasiCompactOfUniversallyClosed _
  have hdim₀ : topologicalKrullDim i.image ≤ 1 :=
    (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange k p₀ i.toImage i.toImage.denseRange).trans hdim
  -- a resolution of the singularities of the boundary
  let U : i.image.Opens := i.toImage.opensRange
  let ε : V ≅ U := i.toImage.isoOpensRange
  have hU : (U : Set i.image).Nonempty := by
    obtain ⟨v⟩ : Nonempty V := inferInstance
    exact ⟨i.toImage v, v, rfl⟩
  have hUreg : ExposeX.IsRegularScheme U := ExposeX.isRegularScheme_of_smooth k (ε.inv ≫ g)
  obtain ⟨Z, q, hqp, -, hiso, hnc⟩ := isStronglyDesingularizable_of_topologicalKrullDim_le_one p₀ hdim₀ U hU hUreg
  refine ⟨Z, q ≫ p₀, inferInstance, q ⁻¹ᵁ U, ε ≪≫ (asIso (q ∣_ U)).symm, ?_, hnc⟩
  have h₁ : inv (q ∣_ U) ≫ (q ⁻¹ᵁ U).ι ≫ q = U.ι := by
    rw [IsIso.inv_comp_eq, morphismRestrict_ι]
  have h₂ : ε.hom ≫ U.ι = i.toImage := i.toImage.isoOpensRange_hom_ι
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, hw]

/-- Let `V` be a smooth integral scheme of dimension at most one over an algebraically closed field `k`, separated and of finite type, and `L` the set of the primes which are
invertible in `k`. There is a scheme `X` isomorphic to `V` such that, for every separably closed field `Ω₀` over `k`, the map `π₁^L(V_{Ω₀}) → π₁^L(X)` is bijective. (We
state it with `X` in order to avoid a change of base points.) -/
theorem exists_bijective_proLMap_of_smooth_curve [Smooth g] [IsSeparated g] [QuasiCompact g] [IsIntegral V] (hdim : topologicalKrullDim V ≤ 1) :
    ∃ (X : Scheme.{u}) (e : V ≅ X), ∀ {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] [Algebra k Ω₀] {W : Scheme.{u}} {m : W ⟶ V} {f : W ⟶ Spec (.of Ω₀)},
      IsPullback m f g (Spec.map (CommRingCat.ofHom (algebraMap k Ω₀))) → ∀ [ConnectedSpace W] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ W),
        Function.Bijective (proLMap (primesInvertibleOn (Spec (.of k))) (SGA1.ExposeXIII.FundamentalGroup.map (m ≫ e.hom) a)
          (SGA1.ExposeXIII.FundamentalGroup.continuous_map (m ≫ e.hom) a)) := by
  obtain ⟨Z, p, hp, X, e, hw, hnc⟩ := exists_proper_normalCrossings g hdim
  refine ⟨X, e, ?_⟩
  intro Ω₀ _ _ _ W m f hsq _ Ω _ _ a
  have hloc : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsStrictlyHenselian (CommRingCat.of k) := isStrictlyHenselian_field k
  have : ConnectedSpace V := inferInstance
  have : ConnectedSpace ↥(X : Scheme.{u}) := e.hom.surjective.connectedSpace e.hom.continuous
  have hsq' : IsPullback (m ≫ e.hom) f (X.ι ≫ p) (Spec.map (CommRingCat.ofHom (algebraMap k Ω₀))) := by
    refine IsPullback.of_iso hsq (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simpa using hw.symm
    · simp
  exact bijective_proLMap_of_isNormalCrossingsSupport (α := CommRingCat.ofHom (algebraMap k Ω₀)) hnc (compl_compl _).symm hsq' a

end SGA.SGA4.ExposeXVI
