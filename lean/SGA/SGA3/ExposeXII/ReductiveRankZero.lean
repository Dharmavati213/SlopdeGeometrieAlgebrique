/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.NilpotentDecomposition
import SGA.SGA3.ExposeXII.MaximalTorusContainsCentre

/-!
# SGA 3, Exposé XII: connected groups without tori, and the structure of connected nilpotent groups

Let `G = Spec C` be a smooth connected affine group over an algebraically closed field `Ω`.

* `exists_unipotent_flag_of_reductiveRank_eq_zero`: if the reductive rank of `G` is zero, `G` is a group of triangular matrices with `1` on the diagonal, on the
  points. (SGA uses this in 4.9; it quotes it from BIBLE 6, th. 4, cor. 3.)
* `exists_torus_prod_unipotent_fieldPoints`: if the group of points of `G` is nilpotent, it is the product of a central torus and a group of unipotent matrices.
  (SGA quotes this in 1.0 from BIBLE 6, th. 2, for group schemes.)
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- A smooth connected affine group over an algebraically closed field, whose reductive rank is zero, has a faithful representation in which all points are
triangular matrices with `1` on the diagonal, for some flag. The representation is given by a matrix `a` that generates the Hopf algebra `C` of `G`. -/
theorem exists_unipotent_flag_of_reductiveRank_eq_zero (h : reductiveRank G (closedPoint Ω) = 0) {C : Type u} [CommRing C] [HopfAlgebra Ω C]
    (eG : G ≅ specGrp Ω C) : ∃ (N : ℕ) (a : Matrix (Fin N) (Fin N) C) (x : ℕ → Fin N → Ω),
      (∀ i j, Coalgebra.comul (R := Ω) (a i j) = ∑ l, a i l ⊗ₜ[Ω] a l j) ∧ Algebra.adjoin Ω (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) = ⊤ ∧
      flagOf x N = ⊤ ∧ ∀ (y : C →ₐ[Ω] Ω) (i : ℕ), ∀ w ∈ flagOf x i, a.map y *ᵥ w - w ∈ flagOf x (i - 1) := by
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  have hinf := IsAlgClosed.instInfinite (K := Ω)
  obtain ⟨N, a, ha, hco, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hco hgen
  obtain ⟨x, hx, htop⟩ := Subgroup.exists_unipotent_flag hρcl (isIrreducibleGroup_range (isIrreducibleFor_fieldPoints hρ)) fun τ hτ hτρ t ↦ by
    obtain ⟨ψ, hψ, hτψ⟩ := exists_groupAlgHom_of_torusHom ha hgen hρ hτ hτρ
    obtain ⟨φ, hφ⟩ := exists_homSections_of_groupAlgHom eG ψ hψ
    obtain ⟨L, hL, hval, -⟩ := exists_torus_of_homSections φ
    obtain ⟨r, φL, hφL, rfl⟩ := exists_torusSections_mono hL
    -- the rank of this torus is zero
    have hr : r = 0 := by
      have h1 : HasRankAt (imageSections φL) (closedPoint Ω) r := hasTypeAt_of_imageSections (𝟙 _) hφL (SubgroupSections.res_id _) _
      have h2 := HasRankAt.le_reductiveRank (T := Over.mk (𝟙 (Spec (.of Ω)))) hL.1 h1
      have h3 : (Over.mk (𝟙 (Spec (.of Ω)))).hom (closedPoint Ω) = closedPoint Ω := rfl
      rw [h3, h] at h2
      exact Nat.le_zero.mp h2
    subst hr
    obtain ⟨y, hy⟩ := hval (𝟙 _) (torusPoint t)
    obtain ⟨s, hs⟩ := exists_app_eq eG (torusIso Ω 0) φL y
    obtain ⟨s', hs'⟩ := exists_app_eq eG (torusIso Ω 0) φL 1
    have hss : s = s' := Subsingleton.elim _ _
    have h1 : φL.app (𝟙 _) y = 1 := by
      rw [hs, hss, ← hs']
      exact map_one (φL.1 _ _)
    rw [hτψ, show (1 : GL (Fin N) Ω) = ρ 1 from (map_one ρ).symm]
    congr 1
    refine (fieldPointsHom_bijective eG).1 ?_
    rw [map_one, ← hφ, ← app_torusPoint eG, ← hy, h1]
  rw [Fintype.card_fin] at htop
  refine ⟨N, a, x, ha, hgen, htop, fun y i w hw ↦ ?_⟩
  have h1 : a.map y = ρ (algPoint y) := Matrix.ext fun i j ↦ (hρ y i j).symm
  have h2 := (hx ⟨algPoint y, rfl⟩).2 i w hw
  rwa [sub_mulVec, one_mulVec, ← h1] at h2

omit [IsAffineHom G.X.hom] in
/-- XII 1.0, quoted there from BIBLE, on the points: a smooth connected affine group over an algebraically closed field, whose group of points is nilpotent, has
a faithful representation `ρ` on its points and a central torus `τ` of matrices, such that every point is in exactly one way the product of a point of the torus
and a unipotent point. (SGA: the group scheme is a product.) -/
theorem exists_torus_prod_unipotent_fieldPoints [Group.IsNilpotent (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] {C : Type u} [CommRing C] [HopfAlgebra Ω C]
    (eG : G ≅ specGrp Ω C) : ∃ (N r : ℕ) (ρ : FieldPoints Ω C →* GL (Fin N) Ω) (τ : (Fin r → Ωˣ) →* GL (Fin N) Ω) (x : ℕ → Fin N → Ω),
      Function.Injective ρ ∧ IsTorusHom τ ∧ (∀ t, τ t ∈ ρ.range) ∧ (∀ t p, Commute (τ t) (ρ p)) ∧ ρ.range ≤ flagStabilizer x ∧ flagOf x N = ⊤ ∧
      ∀ p, ∃! q : GL (Fin N) Ω × GL (Fin N) Ω, q.1 ∈ Set.range τ ∧ (q.2 ∈ ρ.range ∧ q.2 ∈ flagUnipotent x 1) ∧ q.1 * q.2 = ρ p := by
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  obtain ⟨N, a, ha, hco, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hco hgen
  have hns : Group.IsNilpotent (FieldPoints Ω C) := Group.nilpotent_of_mulEquiv (MulEquiv.ofBijective _ (fieldPointsHom_bijective eG)).symm
  have hn : Group.IsNilpotent ρ.range := Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hρinj)
  obtain ⟨r, τ, x, hτ, hτΓ, hcen, hx, htop, hdec⟩ :=
    Subgroup.exists_torus_prod_unipotent hρcl (isIrreducibleGroup_range (isIrreducibleFor_fieldPoints hρ))
  rw [Fintype.card_fin] at htop
  exact ⟨N, r, ρ, τ, x, hρinj, hτ, hτΓ, fun t p ↦ hcen t _ ⟨p, rfl⟩, hx, htop, fun p ↦ hdec _ ⟨p, rfl⟩⟩

end SGA.SGA3.ExposeXII
