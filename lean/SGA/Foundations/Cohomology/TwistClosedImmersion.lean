/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.TwistGeneration
import SGA.Foundations.Cohomology.UniformVanishing
import SGA.Foundations.Cohomology.ProjectiveMorphism

/-!
# Serre's theorems on closed subschemes of `Proj A[x₀, …, x_r]`

Let `A` be a noetherian ring, `j : X ⟶ ℙʳ_A = Proj A[x₀, …, x_r]` a closed immersion,
`𝒪_X(1) = j^* 𝒪(1)` the inverse image of Serre's twisting bundle
(`projectiveSpace.twistingBundle`) and `M` a coherent `𝒪_X`-module. Then, for `n ≫ 0`:

* `Hᵖ(X, M(n)) = 0` for every `p > 0`
  (`projectiveSpace.exists_H_twist_pullback_subsingleton`; EGA III 2.2.1 (ii), Hartshorne
  III.5.2 (b));
* `M(n)` is a quotient of `𝒪_X^k` via finitely many global sections
  (`projectiveSpace.exists_epi_twist_pullback`; EGA III 2.2.1 (i), Hartshorne II.5.17).

Both follow from the case of `ℙʳ_A` (`projectiveSpace.exists_H_twist_subsingleton`,
`projectiveSpace.exists_generating_twist_sections`) applied to the coherent module `j_* M`,
through the projection formula `j_*(M ⊗ (j^* 𝒪(1))^{⊗n}) ≅ j_* M ⊗ 𝒪(1)^{⊗n}`
(`Scheme.LineBundle.twistPushforwardIso`) and `Hᵖ(X, N) ≅ Hᵖ(ℙʳ_A, j_* N)` for quasi-coherent `N`
(`CohomologyAux.pushforwardHAddEquiv`, `j` being affine).

We also record that on a trivializing open `Uₖ` of a line bundle `L`, the non-vanishing locus of a
section `s` of `L^{⊗m}` is the basic open subset of its `k`-th component
(`Scheme.LineBundle.mem_nonvanishingLocus_iff_of_mem`).
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite MvPolynomial

namespace AlgebraicGeometry

namespace Scheme.LineBundle

variable {X : Scheme.{u}} (L : X.LineBundle)

/-- On the trivializing open `Uₖ`, a section `s` of `L^{⊗m}` does not vanish at `p` iff its
`k`-th component does not: the components differ by the units `gₖⱼᵐ`. -/
lemma mem_nonvanishingLocus_iff_of_mem {p : X} {k : L.ι} (hp : p ∈ L.U k) {m : ℕ}
    (s : L.sections m) : p ∈ L.nonvanishingLocus s ↔ p ∈ X.basicOpen (s.1 k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (L.mem_nonvanishingLocus s).mpr ⟨k, h⟩⟩
  obtain ⟨j, hj⟩ := (L.mem_nonvanishingLocus s).mp h
  have hpj : p ∈ L.U j := X.basicOpen_le _ hj
  have e := congrArg X.basicOpen (s.2 k j)
  rw [Scheme.basicOpen_res, Scheme.basicOpen_mul, Scheme.basicOpen_res,
    Scheme.basicOpen_of_isUnit _ ((L.g k j).isUnit.pow m)] at e
  have : p ∈ (L.U k ⊓ L.U j) ⊓ ((L.U k ⊓ L.U j) ⊓ X.basicOpen (s.1 j)) :=
    ⟨⟨hp, hpj⟩, ⟨hp, hpj⟩, hj⟩
  rw [← e] at this
  exact this.2

end Scheme.LineBundle

namespace projectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {r : ℕ} {X : Scheme.{u}}
  (j : X ⟶ Proj (homogeneousSubmodule (Fin (r + 1)) A)) [IsClosedImmersion j]

/-- The finite intersections of the standard opens `D₊(xᵢ)` of `Proj A[x₀, …, x_r]` are
affine. -/
lemma isAffineOpen_cechOpen_stdCover {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) :
    IsAffineOpen (TopCat.Presheaf.cechOpen (stdCover (Fin (r + 1)) A) x) := by
  classical
  rw [cechOpen_stdCover]
  exact Proj.isAffineOpen_basicOpen _ _ (prodX_mem _) (image_nonempty x).card_pos

/-- Cohomology of a quasi-coherent module on a closed subscheme of `Proj A[x₀, …, x_r]` vanishes
as soon as that of its direct image does (`j` is affine; Leray for the standard cover). -/
lemma subsingleton_H_of_pushforward (N : X.Modules) [N.IsQuasicoherent] (p : ℕ)
    [Subsingleton (((Scheme.Modules.pushforward j).obj N).H p)] : Subsingleton (N.H p) := by
  have : ((Scheme.Modules.pushforward j).obj N).IsQuasicoherent :=
    CohomologyAux.isQuasicoherent_pushforward j N
  exact (CohomologyAux.pushforwardHAddEquiv j N (stdCover (Fin (r + 1)) A)
    (iSup_stdCover (Fin (r + 1)) A) isAffineOpen_cechOpen_stdCover
    (fun x q ↦ N.H'_subsingleton_of_isAffineOpen ((isAffineOpen_cechOpen_stdCover x).preimage j) q)
    p).injective.subsingleton

/-- **Serre's vanishing theorem on a closed subscheme of projective space** (EGA III 2.2.1 (ii);
Hartshorne III.5.2 (b)): for `A` noetherian, `j : X ⟶ Proj A[x₀, …, x_r]` a closed immersion and
`M` coherent on `X`, there is `n₀` with `Hᵖ(X, M ⊗ (j^* 𝒪(1))^{⊗n}) = 0` for all `p > 0` and
`n ≥ n₀`. -/
theorem exists_H_twist_pullback_subsingleton [IsNoetherianRing A] (M : X.Modules)
    [M.IsCoherent] :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ p : ℕ,
      Subsingleton ((((twistingBundle (Fin (r + 1)) A).pullback j).twist M n).H (p + 1)) := by
  have : M.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  obtain ⟨n₀, hn₀⟩ := exists_H_twist_subsingleton (IsStdFinite.pushforward j M)
  refine ⟨n₀, fun n hn p ↦ ?_⟩
  let L := twistingBundle (Fin (r + 1)) A
  have := hn₀ n hn p
  have : Subsingleton (((Scheme.Modules.pushforward j).obj ((L.pullback j).twist M n)).H
      (p + 1)) :=
    CohomologyAux.subsingleton_H'_of_iso (L.twistPushforwardIso j M n) (p + 1) ⊤
  exact subsingleton_H_of_pushforward j _ (p + 1)

/-- **Global generation on a closed subscheme of projective space** (EGA III 2.2.1 (i);
Hartshorne II.5.17): for `A` noetherian, `j : X ⟶ Proj A[x₀, …, x_r]` a closed immersion and `M`
coherent on `X`, for all `n ≫ 0` finitely many global sections of `M ⊗ (j^* 𝒪(1))^{⊗n}` define an
epimorphism `𝒪_X^k ⟶ M ⊗ (j^* 𝒪(1))^{⊗n}`. -/
theorem exists_epi_twist_pullback [IsNoetherianRing A] (M : X.Modules) [M.IsCoherent] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (k : ℕ)
      (t : Fin k → Γ(((twistingBundle (Fin (r + 1)) A).pullback j).twist M n, ⊤)),
      Epi (biproduct.desc fun l ↦ CohomologyAux.homOfSection _ (t l)) := by
  classical
  let L := twistingBundle (Fin (r + 1)) A
  have : M.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have hF := IsStdFinite.pushforward j M
  have := hF.isQuasicoherent
  obtain ⟨n₀, hn₀⟩ := exists_generating_twist_sections _ hF.finite
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨J, _, t, hgen⟩ := hn₀ n hn
  let E := L.twistPushforwardIso j M n
  let t' : J → Γ((L.pullback j).twist M n, ⊤) := fun l ↦
    ((L.pullback j).twist M n).presheaf.map (homOfLE le_top : ⊤ ⟶ j ⁻¹ᵁ ⊤).op
      (E.inv.app ⊤ (t l))
  refine ⟨Fintype.card J, fun l ↦ t' ((Fintype.equivFin J).symm l), ?_⟩
  refine CohomologyAux.epi_biproduct_desc_homOfSection _ _
    (fun i ↦ j ⁻¹ᵁ topStd (Fin (r + 1)) A i) ?_
    (fun i ↦ (isAffineOpen_topStd i).preimage j) fun i ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_topStd, Scheme.Hom.preimage_top]
  · have h := CohomologyAux.span_eq_top_of_pushforward_iso j E t (hgen i)
    rw [← h, ← (Fintype.equivFin J).symm.surjective.range_comp]
    congr 2
    funext l
    exact CohomologyAux.modules_map_map_apply _ _ _ _ _

end projectiveSpace

end AlgebraicGeometry
