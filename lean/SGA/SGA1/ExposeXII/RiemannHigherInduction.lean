/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherPresFrames
import SGA.SGA1.ExposeXII.RiemannHigherDominant
import SGA.SGA1.ExposeXII.RiemannHigherQuasiSection
import SGA.SGA1.ExposeXII.RiemannHigherGenericDescent
import SGA.SGA1.ExposeXII.RiemannHigherAssembly
import SGA.SGA1.ExposeXII.FiniteLimits
import SGA.Foundations.Topology.LocallyContractible

/-!
# SGA 1, Exposé XII, 5.1: the generic Riemann existence theorem in every dimension

Every finite covering of `X(ℂ)`, `X` an integral affine scheme of finite type over `ℂ`, is algebraic over a
dense basic open subset of `X` (`genericRiemannExistenceStatement : GenericRiemannExistenceStatement`).

By the existing reduction it is enough to treat the complement of a hypersurface in `𝔸ᵈ`, by induction on
`d`. Let `A = ℂ[x₁, …, x_d]` and let `E` be a finite covering of the points of `A[X][1/r]`.

1. Some algebraic family of presentations, over a domain `B ⊇ A`, presents `E` at every point of `B`
   (`exists_dominant_presData`).
2. After a finite étale extension `A'` of `A[1/t]`, the family is defined over `A'`
   (`exists_finite_etale_quasiSection`).
3. The root space of the family and `E` become isomorphic over a finite covering `M` of `A'(ℂ)`
   (`PresData.exists_frames`).
4. By induction `M` is algebraic over a dense open subset. So `E` becomes algebraic over `S[X][1/G]`, where
   `S` is a domain, algebraic over `A` (`PresData.mem_essImage_of_bijective`).
5. Hence `E` is generically algebraic (`isGenericallyAlgebraic_of_isAlgebraic`).

This route is not SGA's: SGA uses resolution of singularities and GAGA.
-/
noncomputable section

open Polynomial Topology Set CategoryTheory Opposite TopCat.FiniteCovering CommAlgCat

namespace SGA.SGA1.ExposeXII

namespace RiemannHigher

/-- The points of an étale algebra over a polynomial ring form a strongly locally contractible space. -/
lemma stronglyLocallyContractibleSpace_of_etale {d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    [Algebra (MvPolynomial (Fin d) ℂ) R] [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) R]
    [Algebra.Etale (MvPolynomial (Fin d) ℂ) R] : StronglyLocallyContractibleSpace (Points ℂ R) := by
  have h₁ : IsLocalHomeomorph (Points.proj (K := ℂ) (MvPolynomial (Fin d) ℂ) R) :=
    Points.isLocalHomeomorph_proj_of_etale
  have h₂ : IsLocalHomeomorph (Points.homeomorphMvPolynomial (K := ℂ) (Fin d) ∘
      Points.proj (K := ℂ) (MvPolynomial (Fin d) ℂ) R) :=
    (Points.homeomorphMvPolynomial (Fin d)).isLocalHomeomorph.comp h₁
  exact h₂.stronglyLocallyContractibleSpace

section Descend

attribute [local instance] Polynomial.algebra

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {r : A[X]}

/-- Steps 4 and 5: if the inverse image of `E` on `S[X][1/G]` is algebraic, with `S ⊇ A` a domain of finite
type which is algebraic over `A`, then `E` is generically algebraic. -/
theorem isGenericallyAlgebraic_of_presData {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] [Algebra A S] [IsScalarTower ℂ A S] [Algebra.IsAlgebraic A S]
    (hinj : Function.Injective (algebraMap A S)) (hr : r ≠ 0) (D : PresData r S)
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r))))
    (hE : (pointsFunctor ℂ (Localization.Away D.G)).essImage
      ((baseChange (pointsHom D.awayHom)).obj E)) : IsGenericallyAlgebraic E := by
  have hrA : Submonoid.powers r ≤ nonZeroDivisors A[X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hr
  have hG : Submonoid.powers D.G ≤ nonZeroDivisors S[X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors D.monic_G.ne_zero
  have : IsDomain (Localization.Away r) := IsLocalization.isDomain_localization hrA
  have : IsDomain (Localization.Away D.G) := IsLocalization.isDomain_localization hG
  let : Algebra (Localization.Away r) (Localization.Away D.G) := algebraOfAlgHom D.awayHom
  have : IsScalarTower ℂ (Localization.Away r) (Localization.Away D.G) :=
    isScalarTower_of_algHom D.awayHom
  have : IsScalarTower A[X] S[X] (Localization.Away D.G) := inferInstance
  have hAS : ∀ p : A[X], algebraMap A[X] (Localization.Away D.G) p =
      algebraMap S[X] (Localization.Away D.G) (p.map (algebraMap A S)) := fun p ↦
    IsScalarTower.algebraMap_apply A[X] S[X] (Localization.Away D.G) p
  have : IsScalarTower A[X] (Localization.Away r) (Localization.Away D.G) :=
    .of_algebraMap_eq fun p ↦ (hAS p).trans (D.awayHom_algebraMap p).symm
  have hinjX : Function.Injective (algebraMap A[X] S[X]) := by
    change Function.Injective (Polynomial.map (algebraMap A S))
    exact Polynomial.map_injective _ hinj
  have hinjC : Function.Injective (algebraMap A[X] (Localization.Away D.G)) := by
    rw [IsScalarTower.algebraMap_eq A[X] S[X] (Localization.Away D.G)]
    exact (IsLocalization.injective (Localization.Away D.G) hG).comp hinjX
  have hinjT : Function.Injective (algebraMap (Localization.Away r) (Localization.Away D.G)) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
    have h₁ : algebraMap (Localization.Away r) (Localization.Away D.G)
        (algebraMap A[X] (Localization.Away r) a) = 0 := by
      have h₂ := IsLocalization.mk'_spec (Localization.Away r) a s
      rw [← h₂, map_mul, hx, zero_mul]
    rw [← IsScalarTower.algebraMap_apply] at h₁
    have h₃ : a = 0 := hinjC (h₁.trans (map_zero _).symm)
    subst h₃
    exact IsLocalization.mk'_zero s
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr hinj
  have h₁ : Algebra.IsAlgebraic A[X] S[X] := inferInstance
  have h₂ : Algebra.IsAlgebraic S[X] (Localization.Away D.G) :=
    IsLocalization.isAlgebraic _ (Submonoid.powers D.G)
  have h₃ : Algebra.IsAlgebraic A[X] (Localization.Away D.G) := .trans A[X] S[X] _
  have h₄ : Algebra.IsAlgebraic (Localization.Away r) (Localization.Away D.G) :=
    Algebra.IsAlgebraic.extendScalars (R := A[X])
      (IsLocalization.injective (Localization.Away r) hrA)
  have : Algebra.FiniteType ℂ (Localization.Away r) := inferInstance
  have : Algebra.FiniteType ℂ (Localization.Away D.G) := inferInstance
  refine isGenericallyAlgebraic_of_isAlgebraic (T := Localization.Away r)
    (C := Localization.Away D.G) hinjT E ?_
  exact hE

end Descend

/-- **The induction step**: if the generic form of XII.5.1 holds for complements of hypersurfaces in `𝔸ᵈ`,
every finite covering of the points of `ℂ[x₁, …, x_d][X][1/r]`, `r ≠ 0`, is generically algebraic. -/
theorem isGenericallyAlgebraic_polyAway {d : ℕ} (H : GenericHypersurfaceComplementStatement d)
    {r : (MvPolynomial (Fin d) ℂ)[X]} (hr : r ≠ 0)
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r)))) :
    IsGenericallyAlgebraic E := by
  let A := MvPolynomial (Fin d) ℂ
  obtain ⟨B, _, _, _, _, _, _, D, hinj, hD⟩ := exists_dominant_presData hr E
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType ℂ A B
  obtain ⟨t, ht, A', _, _, _, _, _, hfin, het, ⟨q⟩⟩ :=
    exists_finite_etale_quasiSection (A := A) (B := B) hinj
  let At := Localization.Away t
  let Bt : FiniteEtale.{0} At := FiniteEtale.of At A'
  let iA' : Algebra ℂ A' := algebraOfFiniteEtale ℂ At Bt
  have : IsScalarTower ℂ At A' := isScalarTower_of_finiteEtale ℂ At Bt
  have : IsScalarTower ℂ A A' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ At A', IsScalarTower.algebraMap_apply ℂ A At,
      ← IsScalarTower.algebraMap_apply A At A']
  have : Algebra.Etale A At := .of_isLocalizationAway t
  have : Algebra.Etale A A' := .comp A At A'
  have : Algebra.FiniteType ℂ At := inferInstance
  have : Algebra.FiniteType ℂ A' := .trans (S := At) inferInstance inferInstance
  have : StronglyLocallyContractibleSpace (Points ℂ A') :=
    stronglyLocallyContractibleSpace_of_etale (d := d)
  -- the family over `A'`
  let D₁ : PresData r A' := D.map q
  have hD₁ : ∀ z : Points ℂ A', FibreMatch r E (Points.proj A A' z) (D₁.G.map z.toRingHom)
      (D₁.P.map (mapRingHom z.toRingHom)) := fun z ↦ by
    let zB : Points ℂ B := Points.map (q.restrictScalars ℂ) z
    have h := hD zB
    have h₁ : Points.proj A B zB = Points.proj A A' z := Points.ext fun a ↦
      congrArg z (q.commutes a)
    have h₂ : D₁.G.map z.toRingHom = D.G.map zB.toRingHom := by
      change (D.G.map _).map _ = _
      rw [Polynomial.map_map]
      rfl
    have h₃ : D₁.P.map (mapRingHom z.toRingHom) = D.P.map (mapRingHom zB.toRingHom) := by
      change (D.P.map _).map _ = _
      rw [Polynomial.map_map, mapRingHom_comp]
      rfl
    rw [h₂, h₃, ← h₁]
    exact h
  obtain ⟨M, hM, Φ, hΦ, hΦb, hΦq⟩ := D₁.exists_frames E hD₁
  -- the covering `M` is generically algebraic
  have hMg : IsGenericallyAlgebraic M :=
    IsGenericallyAlgebraic.of_compCovering (A := At) Bt M (H t ht _)
  obtain ⟨g, hg, S₀op, ⟨i⟩⟩ := hMg
  let A'g := Localization.Away g
  let S₀ : FiniteEtale.{0} A'g := S₀op.unop
  let iS₀ : Algebra ℂ S₀ := algebraOfFiniteEtale ℂ A'g S₀
  have : IsScalarTower ℂ A'g S₀ := isScalarTower_of_finiteEtale ℂ A'g S₀
  have hgA' : Submonoid.powers g ≤ nonZeroDivisors A' := Submonoid.powers_le.mpr hg
  have hdom : IsDomain A'g := IsLocalization.isDomain_localization hgA'
  have : Algebra.FiniteType ℂ A'g := inferInstance
  have : Algebra.FiniteType ℂ S₀ := .trans (S := A'g) inferInstance inferInstance
  have : IsNoetherianRing S₀ := Algebra.FiniteType.isNoetherianRing ℂ S₀
  -- `S₀` is not zero, because `M → A'(ℂ)` is surjective
  have hnt : Nontrivial S₀ := by
    obtain ⟨z⟩ : Nonempty (Points ℂ A'g) := (Points.nonempty_iff_nontrivial ℂ A'g).mpr inferInstance
    let f := pointsHom (IsScalarTower.toAlgHom ℂ A' A'g)
    obtain ⟨m, hm⟩ := hM (f z)
    let m' : ((baseChange f).obj M).obj.left := baseChangeMk f M z m hm.symm
    let s : Points ℂ S₀ := i.inv.hom.left m'
    exact s.toRingHom.domain_nontrivial
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal S₀
  obtain ⟨𝔮, h𝔮, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S₀)) (J := 𝔪) bot_le
  have h𝔮p : 𝔮.IsPrime := h𝔮.1.1
  let S := S₀ ⧸ 𝔮
  have : IsDomain S := inferInstanceAs (IsDomain (S₀ ⧸ 𝔮))
  have : Algebra.FiniteType ℂ S :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ 𝔮) Ideal.Quotient.mk_surjective
  have hinjS : Function.Injective (algebraMap A'g S) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
    by_contra h0
    have hreg : IsSMulRegular S₀ (algebraMap A'g S₀ a) :=
      IsSMulRegular.of_flat (S := S₀) (IsRegular.of_ne_zero h0).left
    have hnz : algebraMap A'g S₀ a ∈ nonZeroDivisors S₀ :=
      mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ hreg (by
        change algebraMap A'g S₀ a * x = algebraMap A'g S₀ a * 0
        rw [mul_comm, hx, mul_zero])
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔮)
      (Ideal.Quotient.eq_zero_iff_mem.mp ha) hnz
  let i₁ : Algebra A' S := ((algebraMap A'g S).comp (algebraMap A' A'g)).toAlgebra
  have : IsScalarTower A' A'g S := .of_algebraMap_eq fun _ ↦ rfl
  let i₂ : Algebra A S := ((algebraMap A' S).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' S := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℂ A'g S := inferInstance
  have : IsScalarTower ℂ A' S := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ A'g S, IsScalarTower.algebraMap_apply A' A'g S,
      ← IsScalarTower.algebraMap_apply ℂ A' A'g]
  have : IsScalarTower ℂ A S := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ A' S, IsScalarTower.algebraMap_apply A A' S,
      ← IsScalarTower.algebraMap_apply ℂ A A']
  -- the lift of `S(ℂ) → A'(ℂ)` to `M`
  let f := pointsHom (IsScalarTower.toAlgHom ℂ A' A'g)
  let σ₀ : Points ℂ S → ((baseChange f).obj M).obj.left := fun s ↦
    i.hom.hom.left (show Points ℂ S₀ from Points.map (Ideal.Quotient.mkₐ ℂ 𝔮) s)
  have hσ₀ : Continuous σ₀ := i.hom.hom.left.hom.continuous.comp (Points.continuous_map _)
  let σ : Points ℂ S → M.obj.left := fun s ↦ baseChangeSnd f M (σ₀ s)
  have hσ : Continuous σ := (baseChangeSnd f M).hom.continuous.comp hσ₀
  have hσM : ∀ s, M.obj.hom (σ s) = Points.proj A' S s := fun s ↦ by
    have h₁ : ((baseChange f).obj M).obj.hom (σ₀ s) = Points.proj A'g S s := by
      have := congrArg (fun k ↦ k (show Points ℂ S₀ from Points.map (Ideal.Quotient.mkₐ ℂ 𝔮) s))
        (Over.w i.hom.hom)
      exact this
    refine (hom_baseChangeSnd f M (σ₀ s)).trans ?_
    rw [h₁]
    rfl
  obtain ⟨Θ, hΘ, hΘb, hΘq⟩ := D₁.exists_bijective_of_lift E M Φ hΦ hΦb hΦq σ hσ hσM
  have hE := (D₁.map (IsScalarTower.toAlgHom A A' S)).mem_essImage_of_bijective E hΘ hΘb hΘq
  -- `S` is algebraic over `A`
  have hAt : Submonoid.powers t ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ht
  have : IsDomain At := IsLocalization.isDomain_localization hAt
  have hinjAt : Function.Injective (algebraMap A At) := IsLocalization.injective At hAt
  have hinjA' : Function.Injective (algebraMap At A') := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
    by_contra h0
    have hreg : IsSMulRegular A' (algebraMap At A' a) :=
      IsSMulRegular.of_flat (S := A') (IsRegular.of_ne_zero h0).left
    rw [ha] at hreg
    exact one_ne_zero (hreg (by simp : (0 : A') • (1 : A') = (0 : A') • 0))
  have hinjAA' : Function.Injective (algebraMap A A') := by
    rw [IsScalarTower.algebraMap_eq A At A']
    exact hinjA'.comp hinjAt
  have hinjA'S : Function.Injective (algebraMap A' S) := by
    rw [IsScalarTower.algebraMap_eq A' A'g S]
    exact hinjS.comp (IsLocalization.injective A'g hgA')
  have hinjAS : Function.Injective (algebraMap A S) := by
    rw [IsScalarTower.algebraMap_eq A A' S]
    exact hinjA'S.comp hinjAA'
  have : FaithfulSMul A At := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjAt
  have : FaithfulSMul At A' := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjA'
  have : FaithfulSMul A'g S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjS
  have : FaithfulSMul A' A'g :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective A'g hgA')
  have a₁ : Algebra.IsAlgebraic A At := IsLocalization.isAlgebraic _ (Submonoid.powers t)
  have a₂ : Algebra.IsAlgebraic At A' := inferInstance
  have a₃ : Algebra.IsAlgebraic A' A'g := IsLocalization.isAlgebraic _ (Submonoid.powers g)
  have : Module.Finite A'g S :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A'g 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  have a₄ : Algebra.IsAlgebraic A'g S := inferInstance
  have a₅ : Algebra.IsAlgebraic A A' := .trans A At A'
  have a₆ : Algebra.IsAlgebraic A' S := .trans A' A'g S
  have a₇ : Algebra.IsAlgebraic A S := .trans A A' S
  exact isGenericallyAlgebraic_of_presData (A := A) (S := S) hinjAS hr _ E hE

end RiemannHigher

open RiemannHigher

/-- The generic form of XII.5.1 for complements of hypersurfaces in `𝔸ᵈ`, for every `d`. -/
theorem genericHypersurfaceComplementStatement (d : ℕ) : GenericHypersurfaceComplementStatement d := by
  induction d with
  | zero =>
    exact genericHypersurfaceComplement_of_hypersurfaceComplement
      hypersurfaceComplementRiemannExistence_zero
  | succ d ih =>
    intro f hf E
    let e : MvPolynomial (Fin (d + 1)) ℂ ≃ₐ[ℂ] (MvPolynomial (Fin d) ℂ)[X] :=
      MvPolynomial.finSuccEquiv ℂ d
    have hr : e f ≠ 0 := fun h ↦ hf (e.injective (h.trans (map_zero e).symm))
    let ε := awayAlgEquiv e f
    exact IsGenericallyAlgebraic.of_algEquiv ε.symm (isGenericallyAlgebraic_polyAway ih hr _)

/-- **The generic form of XII.5.1**: for `A` a domain of finite type over `ℂ`, every finite covering of
`X(ℂ)`, `X = Spec A`, is algebraic over a dense basic open subset of `X`. This proves
`GenericRiemannExistenceStatement`. -/
theorem genericRiemannExistenceStatement : GenericRiemannExistenceStatement :=
  genericRiemannExistence_of_generic_hypersurfaceComplement genericHypersurfaceComplementStatement

end SGA.SGA1.ExposeXII
