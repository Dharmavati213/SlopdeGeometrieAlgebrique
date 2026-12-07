/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.TorusCentralizerRadical
import SGA.SGA3.ExposeXIX.CartanSubgroups

/-!
# SGA 3, Exposé XIX, 1.3.1 and 1.6.2 (i): centralizers of tori in reductive groups

Let `G` be a smooth connected affine group over an algebraically closed field `k`, and `Q` a subtorus of `G`. Write the rational points of `G` as a closed group of matrices.

* `exists_torusHom_of_torus`: the points of `Q` form a torus of matrices.
* `exists_normal_of_centralizer`: 1.3.1, on rational points. A connected solvable group of unipotent points of `Centr(Q)`, normal in `Centr(Q)`, is in the points of a smooth connected
  unipotent normal closed subgroup of `G`, so in the points of the unipotent radical of `G`.
* `IsReductiveGroup.eq_bot_of_centralizer`: 1.6.2 (i), on rational points. If `G` is reductive, such a group is trivial.

SGA proves 1.3.1 with the Chevalley seminar (Exp. 12, § 3). The proof here uses no Borel subgroups; see `Foundations/LinearGroup/TorusCentralizerRadical`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- A subtorus `K` of `G`, as a torus of matrices: the points of the torus of matrices are the points of `K`. -/
theorem exists_torusHom_of_torus {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : IsTorusSubgroup K) {C : Type u} [CommRing C] [HopfAlgebra k C]
    (eG : G ≅ specGrp k C) (P : PointMatrices (k := k) C) : ∃ (r : ℕ) (τ : (Fin r → kˣ) →* GL (Fin P.N) k), IsTorusHom τ ∧ (∀ t, τ t ∈ P.ρ.range) ∧
      ∀ p : Pt k C k, P.ρ p ∈ Set.range τ ↔ ptPoints eG p ∈ K.carrier (𝟙 _) := by
  have hinf := IsAlgClosed.instInfinite (K := k)
  obtain ⟨r, φ, rfl⟩ := exists_torusSections hK
  let ρ : FieldPoints k C →* GL (Fin P.N) k := P.ρ.comp (ptField C).symm.toMonoidHom
  have hρ (x : C →ₐ[k] k) (i j : Fin P.N) : (ρ (algPoint x) : Matrix (Fin P.N) (Fin P.N) k) i j = x (P.a i j) := by
    have h1 : (ptField C).symm (algPoint x) = WithConv.toConv x := (ptField C).symm_apply_eq.mpr rfl
    change (P.ρ ((ptField C).symm (algPoint x)) : Matrix (Fin P.N) (Fin P.N) k) i j = _
    rw [h1, P.ρ_apply]
  have hρ' (x : C →ₐ[k] k) : ρ (algPoint x) = P.ρ (WithConv.toConv x) := by
    have h1 : (ptField C).symm (algPoint x) = WithConv.toConv x := (ptField C).symm_apply_eq.mpr rfl
    change P.ρ ((ptField C).symm (algPoint x)) = _
    rw [h1]
  obtain ⟨τ, hτ, hτρ⟩ := exists_torusHom P.comul ρ hρ _ (isGroupAlgHom_coefHom (toDiagHom eG (torusIso k r) φ))
  let q (t : Fin r → kˣ) : Pt k C k := WithConv.toConv ((torusEval t).comp (coefHom (toDiagHom eG (torusIso k r) φ)))
  have hq (t) : τ t = P.ρ (q t) := (hτρ t).trans (hρ' _)
  have hqK (t) : ptPoints eG (q t) = φ.app (𝟙 _) (torusPoint t) := (app_torusPoint eG φ t).symm
  refine ⟨r, τ, hτ, fun t ↦ ⟨q t, (hq t).symm⟩, fun p ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    rw [hq] at ht
    rw [← P.injective ht, hqK]
    exact ⟨_, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, ht⟩ := exists_app_eq eG (torusIso k r) φ y
    refine ⟨t, ?_⟩
    have h1 : ptPoints eG (q t) = ptPoints eG p := ht.symm.trans hy
    rw [hq, (ptPoints eG).injective h1]

variable [ConnectedSpace G.X.left]

/-- XIX 1.3.1, on rational points: let `K` be a subtorus of `G`. Let `R` be an irreducible (connected) solvable group of points of `G` that are unipotent matrices, which commute with `K`,
such that `R` is normal in the group of points that commute with `K`. Then `R` is contained in the points of a smooth connected unipotent normal closed subgroup `U ⟶ G`. (SGA: the unipotent
radical of `Centr(K)` is `rad^u(G) ∩ Centr(K)` itself, which XIX 1.4 shows to be smooth and connected; as group schemes this is
`exists_unipotentRadical_centralizer` in `CentralizerUnipotentRadical`. This is the main inclusion, for the group of points of `rad^u(Centr(K))`. Every `U` as above lies in the
unipotent radical, `exists_unipotentRadical`.) -/
theorem exists_normal_of_centralizer {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : IsTorusSubgroup K) {C : Type u} [CommRing C] [HopfAlgebra k C]
    (eG : G ≅ specGrp k C) (P : PointMatrices (k := k) C) {R : Subgroup (GL (Fin P.N) k)} (hRΓ : R ≤ P.ρ.range)
    (hRc : ∀ h ∈ R, ∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute h (P.ρ p))
    (hRn : ∀ g : Pt k C k, (∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute (P.ρ g) (P.ρ p)) → ∀ h ∈ R, P.ρ g * h * (P.ρ g)⁻¹ ∈ R)
    (hRi : R.IsIrreducibleGroup) (hRs : Group.IsSolvable R) (hRu : ∀ h ∈ R, ∃ N : ℕ, ((h : Matrix (Fin P.N) (Fin P.N) k) - 1) ^ N = 0) :
    ∃ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i ∧ ∀ p : Pt k C k, P.ρ p ∈ R → ∃ x : Over.mk (𝟙 (Spec (.of k))) ⟶ U.X,
      x ≫ i.hom.hom = ptPoints eG p := by
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  obtain ⟨K', hle, hK'⟩ := exists_maximal_subtorus_ge hK
  obtain ⟨r, τ, hτ, hτρ, hmem, hmax⟩ := exists_torusHom_of_maximal hK' eG P
  obtain ⟨q, S, hS, hSρ, hSmem⟩ := exists_torusHom_of_torus hK eG P
  have hSτ (s) : S s ∈ Set.range τ := by
    obtain ⟨p, hp⟩ := hSρ s
    rw [← hp]
    exact (hmem p).mpr (hle _ ((hSmem p).mp ⟨s, hp.symm⟩))
  have hRc' (h) (hh : h ∈ R) (s) : Commute h (S s) := by
    obtain ⟨p, hp⟩ := hSρ s
    rw [← hp]
    exact hRc h hh p ((hSmem p).mp ⟨s, hp.symm⟩)
  have hRn' (c) (hc : c ∈ P.ρ.range) (hcS : ∀ s, Commute c (S s)) (h) (hh : h ∈ R) : c * h * c⁻¹ ∈ R := by
    obtain ⟨g, rfl⟩ := hc
    refine hRn g (fun p hp ↦ ?_) h hh
    obtain ⟨s, hs⟩ := (hSmem p).mpr hp
    rw [← hs]
    exact hcS s
  obtain ⟨N, x, hNle, hNc, hNi, hNn, hNu, hx, hRN⟩ := Subgroup.exists_normal_unipotent_of_centralizer P.isZariskiClosed P.isIrreducibleGroup_range hτ hτρ hmax hS hSτ hRΓ hRc' hRn' hRi
    hRs hRu
  obtain ⟨D, _, _, π, hπ, hD, hDn, -, hpt⟩ := P.exists_closedSubgroup hNle hNi hNc hNn
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  rw [Fintype.card_fin] at hx
  obtain ⟨D', _, _, π', hπ', hker, hU⟩ := exists_isConnectedUnipotentNormal eG (J := RingHom.ker (π : C →+* D))
    ⟨D, inferInstance, inferInstance, π, hπ, rfl, hD, P.isCounipotent_of_flag hπ hx fun q ↦ hNu ((hpt _).mpr ⟨q, rfl⟩), hDn⟩
  refine ⟨specGrp k D', grpHom π' ≫ eG.inv, hU, fun p hp ↦ ?_⟩
  obtain ⟨q, hq⟩ := (hpt p).mp (hRN hp)
  -- the point of the other model of the subgroup
  obtain ⟨q', hq'⟩ : ∃ q' : Pt k D' k, res π' q' = res π q := by
    have hle (c : C) (hc : c ∈ RingHom.ker (π' : C →+* D')) : (res π q).ofConv c = 0 := by
      rw [hker] at hc
      have h2 : π c = 0 := hc
      change q (π c) = 0
      rw [h2]
      exact map_zero q.ofConv
    exact ⟨WithConv.toConv (AlgHom.liftOfSurjective (π' : C →ₐ[k] D') hπ' (res π q).ofConv hle), pt_ext fun c ↦
      AlgHom.liftOfSurjective_apply (π' : C →ₐ[k] D') hπ' (res π q).ofConv hle c⟩
  have hcG : eG.inv ≫ eG.hom = 𝟙 _ := eG.inv_hom_id
  have h1 : ptPoints (Iso.refl (specGrp k D')) q' ≫ (grpHom π' ≫ eG.inv).hom.hom = ptPoints eG (res π' q') := ptPoints_comp eG (Iso.refl _) (by
    rw [Category.assoc, hcG, Category.comp_id]
    exact (Category.id_comp _).symm) q'
  exact ⟨ptPoints (Iso.refl (specGrp k D')) q', by rw [h1, hq', hq]⟩

/-- XIX 1.6.2 (i), on rational points: let `G` be reductive, and `K` a subtorus. Every irreducible (connected) solvable group `R` of points of `G` that are unipotent matrices, which commute
with `K`, and which is normal in the group of points that commute with `K`, is trivial. (SGA: `Centr(K)` is reductive. This is the statement for the group of points of the unipotent radical
of `Centr(K)`; that group of points has the properties of `R`.) -/
theorem IsReductiveGroup.eq_bot_of_centralizer (hG : IsReductiveGroup G) {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : IsTorusSubgroup K) {C : Type u} [CommRing C]
    [HopfAlgebra k C] (eG : G ≅ specGrp k C) (P : PointMatrices (k := k) C) {R : Subgroup (GL (Fin P.N) k)} (hRΓ : R ≤ P.ρ.range)
    (hRc : ∀ h ∈ R, ∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute h (P.ρ p))
    (hRn : ∀ g : Pt k C k, (∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute (P.ρ g) (P.ρ p)) → ∀ h ∈ R, P.ρ g * h * (P.ρ g)⁻¹ ∈ R)
    (hRi : R.IsIrreducibleGroup) (hRs : Group.IsSolvable R) (hRu : ∀ h ∈ R, ∃ N : ℕ, ((h : Matrix (Fin P.N) (Fin P.N) k) - 1) ^ N = 0) : R = ⊥ := by
  obtain ⟨U, i, hi, hpt⟩ := exists_normal_of_centralizer hK eG P hRΓ hRc hRn hRi hRs hRu
  have h1 := hG.eq_one U i hi
  refine (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ ?_
  obtain ⟨p, rfl⟩ := hRΓ hh
  obtain ⟨x, hx⟩ := hpt p hh
  rw [h1, MonObj.comp_one] at hx
  have h2 : p = 1 := (ptPoints eG).injective (by rw [← hx, map_one])
  rw [h2, map_one]

end SGA.SGA3.ExposeXIX
