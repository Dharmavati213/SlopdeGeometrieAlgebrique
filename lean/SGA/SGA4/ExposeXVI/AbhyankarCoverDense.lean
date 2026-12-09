/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RootAdjunctionAnyBase
import SGA.SGA1.ExposeXIII.TameStrata
import SGA.SGA4.ExposeXVI.CoveringsDenseOpen

/-!
# SGA 4 XVI 3.5: the scheme `X' = X[z]/(zⁿ - t)`, and density in the fibres

Notation of XVI 3.5. `p : X ⟶ S` is a morphism and `t` a function on `X` such that `Y = {t = 0}` is smooth of codimension one
relative to `S` (in Lean: `IsStrictNormalCrossings p (fun _ : Unit ↦ t)`, SGA 1 XIII 5.4). `U = X - Y` is the basic open set
of `t`, and `X' = X[z]/(zⁿ - t)` (`rootCover t n`, the covering `globalKummer` of SGA 1 XIII with one function).

* `exists_specializes_mem_basicOpen`: every point of `X` is a specialization of a point of `U` in the same fibre over `S`.
* `dense_fiberι_basicOpen`: so `U` is dense in each fibre of `X`.
* `flat_rootCoverMap`: `X' ⟶ X` is flat, if `n ≠ 0`.
* `dense_fiberι_rootCoverOpen`: `U' = U ×_X X'` is dense in each fibre of `X'`.

The density is the hypothesis of XVI 3.2 and 3.2.1, which give the uniqueness in 3.5.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1.ExposeXIII

section Topology

variable {X S : Scheme.{u}}

/-- If every point of `X` is a specialization of a point of `A` in the same fibre over `S`, then `A` is dense in every fibre. -/
theorem dense_fiberι_preimage_of_forall_specializes (q : X ⟶ S) {A : Set X} (h : ∀ x, ∃ z, z ⤳ x ∧ q z = q x ∧ z ∈ A) (s : S) :
    Dense (q.fiberι s ⁻¹' A) := by
  intro y
  obtain ⟨z, hzx, hq, hzA⟩ := h (q.fiberι s y)
  have hy : q.fiberι s y ∈ q ⁻¹' {s} := by
    rw [← q.range_fiberι s]
    exact ⟨y, rfl⟩
  have hz : z ∈ q ⁻¹' {s} := by
    rw [Set.mem_preimage, hq]
    exact hy
  let y' := (q.fiberHomeo s).symm ⟨z, hz⟩
  have hy' : q.fiberι s y' = z := by
    rw [← q.fiberHomeo_apply s y']
    simp only [y', Homeomorph.apply_symm_apply]
  have hind : Topology.IsInducing (q.fiberι s) := by
    have h₁ : ⇑(q.fiberι s) = Subtype.val ∘ ⇑(q.fiberHomeo s) := funext fun w ↦ (q.fiberHomeo_apply s w).symm
    rw [h₁]
    exact Topology.IsInducing.subtypeVal.comp (q.fiberHomeo s).isInducing
  have hspec : y' ⤳ y := by
    rw [← hind.specializes_iff, hy']
    exact hzx
  refine closure_mono (Set.singleton_subset_iff.2 ?_) (specializes_iff_mem_closure.1 hspec)
  rw [Set.mem_preimage, hy']
  exact hzA

end Topology

section Coordinates

variable {X S : Scheme.{u}} {p : X ⟶ S} {t : Γ(X, ⊤)}

/-- Let `t = 0` define a smooth divisor relative to `S`. Every point `x` of `X` is a specialization of a point `z` where `t` does
not vanish, with `p z = p x`. Proof: in étale coordinates over `Spec R` (`exists_etale_coordinates`), take the generic point of the
fibre of the affine space through the image of `x`, and lift it to a generization of `x` (étale maps are flat). -/
theorem exists_specializes_mem_basicOpen (hf : IsStrictNormalCrossings p fun _ : Unit ↦ t) (x : X) :
    ∃ z, z ⤳ x ∧ p z = p x ∧ z ∈ X.basicOpen t := by
  by_cases hx : x ∈ ⋃ _ : Unit, X.zeroLocus {t}
  swap
  · refine ⟨x, specializes_rfl, rfl, ?_⟩
    by_contra h
    exact hx (Set.mem_iUnion.2 ⟨(), (X.mem_zeroLocus_iff _ x).2 fun g hg ↦ by rw [Set.mem_singleton_iff.1 hg]; exact h⟩)
  obtain ⟨R, bS, _, k, B, b, _, θ, hθ, ⟨xB, rfl⟩, hp, hθX⟩ := exists_etale_coordinates p (fun _ : Unit ↦ t) hf x hx
  have hI : b xB ∈ X.zeroLocus {t} := by simpa using hx
  let i₀ : {i : Unit | b xB ∈ X.zeroLocus {t}} := ⟨(), hI⟩
  let g : Spec B ⟶ Spec (.of (MvPolynomial ({i : Unit | b xB ∈ X.zeroLocus {t}} ⊕ Fin k) R)) := Spec.map (CommRingCat.ofHom θ)
  have hge : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hθ
  -- the generic point `a'` of the fibre of the affine space through `g xB`
  let r : Ideal R := (g xB).asIdeal.comap MvPolynomial.C
  have hker : RingHom.ker (MvPolynomial.map (σ := {i : Unit | b xB ∈ X.zeroLocus {t}} ⊕ Fin k) (Ideal.Quotient.mk r)) =
      Ideal.map MvPolynomial.C r := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]
  let a' : PrimeSpectrum (MvPolynomial ({i : Unit | b xB ∈ X.zeroLocus {t}} ⊕ Fin k) R) :=
    ⟨RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk r)), RingHom.ker_isPrime _⟩
  have ha' : a' ⤳ g xB := by
    rw [← PrimeSpectrum.le_iff_specializes]
    change RingHom.ker _ ≤ _
    rw [hker]
    exact Ideal.map_le_of_le_comap le_rfl
  obtain ⟨zB, hzB, hgz⟩ := Flat.generalizingMap g ha'
  refine ⟨b zB, hzB.map b.continuous, ?_, ?_⟩
  · have h₁ (y : Spec B) : p (b y) = bS (Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C)) y) := by
      rw [← Scheme.Hom.comp_apply, ← hp, Scheme.Hom.comp_apply]
      rfl
    have h₂ (y : Spec B) : Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C)) y = PrimeSpectrum.comap MvPolynomial.C (g y) := rfl
    rw [h₁, h₁, h₂, h₂, hgz]
    congr 1
    refine PrimeSpectrum.ext ?_
    change Ideal.comap MvPolynomial.C (RingHom.ker _) = r
    rw [RingHom.comap_ker, MvPolynomial.map_comp_C, RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective _ _), Ideal.mk_ker]
  · have h₄ : θ (MvPolynomial.X (Sum.inl i₀)) ∉ zB.asIdeal := by
      intro h
      have h₅ : MvPolynomial.X (Sum.inl i₀) ∈ (g zB).asIdeal := h
      rw [hgz] at h₅
      have h₆ : MvPolynomial.map (Ideal.Quotient.mk r) (MvPolynomial.X (Sum.inl i₀) :
          MvPolynomial ({i : Unit | b xB ∈ X.zeroLocus {t}} ⊕ Fin k) R) = 0 := h₅
      rw [MvPolynomial.map_X] at h₆
      exact MvPolynomial.X_ne_zero _ h₆
    have h₇ : zB ∈ b ⁻¹ᵁ X.basicOpen t := by
      rw [Scheme.preimage_basicOpen, basicOpen_eq_of_affine']
      change (Scheme.ΓSpecIso B).hom (b.appTop t) ∉ zB.asIdeal
      rw [← hθX i₀]
      exact h₄
    exact h₇

/-- `U` is dense in each fibre of `X`, if `t = 0` defines a smooth divisor relative to `S`. -/
theorem dense_fiberι_basicOpen (hf : IsStrictNormalCrossings p fun _ : Unit ↦ t) (s : S) :
    Dense (p.fiberι s ⁻¹' (X.basicOpen t : Set X)) :=
  dense_fiberι_preimage_of_forall_specializes p (exists_specializes_mem_basicOpen hf) s

end Coordinates

section Flat

variable {B : Type u} [CommRing B] {ι : Type} [Subsingleton ι] (i₀ : ι) (n : ℕ) (f : ι → B)

/-- With one variable, the Kummer algebra `B[T]/(Tⁿ - f)` is `AdjoinRoot (Tⁿ - f)`. -/
def kummerAlgebraEquivAdjoinRoot :
    KummerAlgebra (fun _ : ι ↦ n) f ≃ₐ[B] AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f i₀)) := by
  have hroot : AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (f i₀)) ^ n =
      algebraMap B (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f i₀))) (f i₀) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ n - Polynomial.C (f i₀))
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
    exact h
  have hT : Polynomial.aeval (KummerAlgebra.T (fun _ : ι ↦ n) f i₀) (Polynomial.X ^ n - Polynomial.C (f i₀)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, KummerAlgebra.T_pow, sub_self]
  refine AlgEquiv.ofAlgHom (KummerAlgebra.lift (fun _ ↦ AdjoinRoot.root _) fun i ↦ by rw [Subsingleton.elim i i₀]; exact hroot)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (KummerAlgebra.T _ f i₀) (by rw [← hT, Polynomial.aeval_def]; rfl)) ?_ ?_
  · refine AdjoinRoot.algHom_ext ?_
    rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, KummerAlgebra.lift_T, AlgHom.id_apply]
  · refine KummerAlgebra.algHom_ext fun i ↦ ?_
    rw [Subsingleton.elim i i₀, AlgHom.comp_apply, KummerAlgebra.lift_T, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]

include i₀ in
/-- With one variable and `n ≠ 0`, the Kummer algebra `B[T]/(Tⁿ - f)` is flat over `B` (it is free of rank `n`). -/
theorem flat_kummerAlgebra (hn : n ≠ 0) : Module.Flat B (KummerAlgebra (fun _ : ι ↦ n) f) := by
  have hm : (Polynomial.X ^ n - Polynomial.C (f i₀)).Monic := Polynomial.monic_X_pow_sub_C _ hn
  have : Module.Free B (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f i₀))) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  exact Module.Flat.of_linearEquiv (kummerAlgebraEquivAdjoinRoot i₀ n f).toLinearEquiv

end Flat

section Cover

variable {X S : Scheme.{u}} (t : Γ(X, ⊤)) (n : ℕ)

/-- The scheme `X' = X[z]/(zⁿ - t)` of XVI 3.5: the covering `globalKummer` of SGA 1 XIII, for the one function `t`. -/
abbrev rootCover : Scheme.{u} := globalKummer (fun _ : Unit ↦ t) Set.univ fun _ ↦ n

/-- The map `X' ⟶ X`. -/
abbrev rootCoverMap : rootCover t n ⟶ X := globalKummerMap _ _ _

/-- The open set `U' = U ×_X X'` of `X'`, where `U` is the open set where `t` does not vanish. -/
abbrev rootCoverOpen : (rootCover t n).Opens := rootCoverMap t n ⁻¹ᵁ X.basicOpen t

/-- `X' ⟶ X` is flat, if `n ≠ 0`. -/
theorem flat_rootCoverMap (hn : n ≠ 0) : Flat (rootCoverMap t n) := by
  have h₁ : Module.Flat Γ(X, ⊤) (KummerAlgebra (fun _ : (Set.univ : Set Unit) ↦ n) fun i ↦ (fun _ : Unit ↦ t) i) :=
    flat_kummerAlgebra ⟨(), trivial⟩ n _ hn
  have h₂ : Flat (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤)
      (KummerAlgebra (fun _ : (Set.univ : Set Unit) ↦ n) fun i ↦ (fun _ : Unit ↦ t) i)))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 h₁)
  exact MorphismProperty.pullback_fst _ _ h₂

variable {t n} {p : X ⟶ S}

/-- `U' = U ×_X X'` is dense in each fibre of `X'` over `S`, if `t = 0` defines a smooth divisor relative to `S` and `n ≠ 0`. -/
theorem dense_fiberι_rootCoverOpen (hf : IsStrictNormalCrossings p fun _ : Unit ↦ t) (hn : n ≠ 0) (s : S) :
    Dense ((rootCoverMap t n ≫ p).fiberι s ⁻¹' Set.range (rootCoverOpen t n).ι) := by
  have : Flat (rootCoverMap t n) := flat_rootCoverMap t n hn
  refine dense_fiberι_preimage_of_forall_specializes _ (fun x' ↦ ?_) s
  obtain ⟨z, hzx, hpz, hz⟩ := exists_specializes_mem_basicOpen hf (rootCoverMap t n x')
  obtain ⟨z', hz'x', rfl⟩ := Flat.generalizingMap (rootCoverMap t n) hzx
  refine ⟨z', hz'x', ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hpz]
  · rw [Scheme.Opens.range_ι]
    exact hz

end Cover

end SGA.SGA4.ExposeXVI
