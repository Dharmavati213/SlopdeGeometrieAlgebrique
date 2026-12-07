/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.TorusCentralizers
import SGA.SGA3.ExposeXII.CartanSubgroups
import SGA.SGA3.ExposeXII.MatrixTori

/-!
# SGA 3, Exposé XII: a connected group with a central maximal torus is nilpotent

* `isNilpotent_fieldPoints_of_isCentralSubgroup`: let `G` be a smooth connected affine group over an algebraically closed field `Ω`. If a maximal torus of `G`
  is central, the group of points `G(Ω)` is nilpotent.
* `isNilpotent_of_isCentralSubgroup`: the same for the geometric fibres of a smooth affine group over a base.

SGA 3 quotes this from the Chevalley seminar ("BIBLE", exposé 6), in No. 1.0. It is the converse of 1.16.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

/-- The image of an irreducible group under its representation is irreducible. -/
lemma isIrreducibleGroup_range {k : Type*} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Type*} [Group Γ] {ρ : Γ →* GL n k}
    (h : IsIrreducibleFor ρ (Set.univ : Set Γ)) : ρ.range.IsIrreducibleGroup := by
  intro f hf f' hf' x _ y _ hx hy
  obtain ⟨x, rfl⟩ := ρ.rangeRestrict_surjective x
  obtain ⟨y, rfl⟩ := ρ.rangeRestrict_surjective y
  obtain ⟨z, -, hz, hz'⟩ := h _ (comp_mem_regularFunctions hf ρ.rangeRestrict) _ (comp_mem_regularFunctions hf' ρ.rangeRestrict) x trivial y trivial hx hy
  exact ⟨_, trivial, hz, hz'⟩

section Field

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- Let `G = Spec C` be a smooth affine group over an algebraically closed field, with a central maximal torus. The tori of matrices in the group of points are
central. -/
lemma commute_torusHom_of_isCentralSubgroup {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hK : Maximal IsTorusSubgroup K) (hc : IsCentralSubgroup K)
    {C : Type u} [CommRing C] [HopfAlgebra Ω C] (eG : G ≅ specGrp Ω C) {N : ℕ} {a : Matrix (Fin N) (Fin N) C}
    (ha : ∀ i j, Coalgebra.comul (R := Ω) (a i j) = ∑ l, a i l ⊗ₜ[Ω] a l j)
    (hgen : Algebra.adjoin Ω (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) = ⊤) {ρ : FieldPoints Ω C →* GL (Fin N) Ω}
    (hρ : ∀ (x : C →ₐ[Ω] Ω) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) Ω) i j = x (a i j)) {r : ℕ} {τ : (Fin r → Ωˣ) →* GL (Fin N) Ω}
    (hτ : IsTorusHom τ) (hτρ : ∀ t, τ t ∈ ρ.range) (t : Fin r → Ωˣ) (p : FieldPoints Ω C) : Commute (τ t) (ρ p) := by
  have := IsAlgClosed.instInfinite (K := Ω)
  obtain ⟨ψ, hψ, hτψ⟩ := exists_groupAlgHom_of_torusHom ha hgen hρ hτ hτρ
  obtain ⟨φ, hφ⟩ := exists_homSections_of_groupAlgHom eG ψ hψ
  obtain ⟨L, hL, hval, -⟩ := exists_torus_of_homSections φ
  have hle : L ≤ K := le_of_commute (isMaximalTorus_of_maximal hK) hL fun Z f x y _ hy ↦ (hc f x y hy).eq
  have h1 := hc (𝟙 _) (fieldPointsHom eG p) _ (hle _ (hval (𝟙 _) (torusPoint t)))
  rw [app_torusPoint eG, hφ] at h1
  have h2 : Commute p (algPoint ((torusEval t).comp ψ)) := by
    refine (fieldPointsHom_bijective eG).1 ?_
    rw [map_mul, map_mul]
    exact h1.eq
  rw [hτψ]
  exact (h2.map ρ).symm

/-- XII 1.0, quoted there from BIBLE: let `G` be a smooth connected affine group over an algebraically closed field. If a maximal torus of `G` is central, the
group of the points of `G` with values in the field is nilpotent. -/
theorem isNilpotent_fieldPoints_of_isCentralSubgroup [ConnectedSpace G.X.left] {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))}
    (hK : Maximal IsTorusSubgroup K) (hc : IsCentralSubgroup K) : Group.IsNilpotent (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X) := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) G
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  obtain ⟨N, a, ha, hco, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hco hgen
  have hn : Group.IsNilpotent ρ.range := Subgroup.isNilpotent_of_central_tori hρcl (isIrreducibleGroup_range (isIrreducibleFor_fieldPoints hρ))
    fun τ hτ hτρ t g hg ↦ by
      obtain ⟨p, rfl⟩ := hg
      exact commute_torusHom_of_isCentralSubgroup hK hc eG ha hgen hρ hτ hτρ t p
  have e1 : FieldPoints Ω C ≃* ρ.range := MonoidHom.ofInjective hρinj
  have e2 : FieldPoints Ω C ≃* (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X) := MulEquiv.ofBijective (fieldPointsHom eG) (fieldPointsHom_bijective eG)
  exact Group.nilpotent_of_mulEquiv (e1.symm.trans e2)

end Field

section Base

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}

/-- The fibre of a central subgroup is central. -/
lemma isCentralSubgroup_fibreSubgroup {k : Type u} [Field k] {q : Spec (.of k) ⟶ S} {L : SubgroupSections G (Over.mk q)} (h : IsCentralSubgroup L) :
    IsCentralSubgroup (fibreSubgroup L) := fun Z f x y hy ↦ by
  have h1 := h _ (GroupScheme.pointsMulEquiv q G.X Z x) (GroupScheme.pointsMulEquiv q G.X Z y) ((mem_fibreSubgroup f y).mp hy)
  refine (GroupScheme.pointsMulEquiv q G.X Z).injective ?_
  exact (map_mul (GroupScheme.pointsMulEquiv q G.X Z) x y).trans (h1.eq.trans (map_mul (GroupScheme.pointsMulEquiv q G.X Z) y x).symm)

/-- XII 1.0 for geometric fibres: let `G` be a smooth affine group over `S`, and `q` a geometric point of `S` over which the fibre of `G` is connected. If a
maximal subtorus of the fibre is central, the group of the points of `G` over `q` is nilpotent. -/
theorem isNilpotent_of_isCentralSubgroup [IsAffineHom G.X.hom] [Smooth G.X.hom] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S}
    (hconn : ConnectedSpace ↥(pullback G.X.hom q)) {K : SubgroupSections G (Over.mk q)} (hK : Maximal IsTorusSubgroup K) (hc : IsCentralSubgroup K) :
    Group.IsNilpotent (Over.mk q ⟶ G.X) := by
  let G' := (GroupScheme.baseChange q).obj G
  have i1 : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  have i3 : ConnectedSpace G'.X.left := hconn
  have hn : Group.IsNilpotent (Over.mk (𝟙 _) ⟶ G'.X) :=
    isNilpotent_fieldPoints_of_isCentralSubgroup (maximal_fibreSubgroup hK) (isCentralSubgroup_fibreSubgroup hc)
  exact Group.nilpotent_of_mulEquiv (fibrePointsEquiv q).symm

end Base

end SGA.SGA3.ExposeXII
