/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.QuotientsReductive
import SGA.SGA3.ExposeXVII.UnipotentToMultiplicative

/-!
# SGA 3, Exposé XIX, for 1.5: homomorphisms to groups of multiplicative type

Let `G` be a smooth connected affine group over an algebraically closed field `k`, and `K` a maximal torus of `G`.

* `counit_eq_of_torus`: a homomorphism from `G` to a group of multiplicative type that is trivial on `K` is trivial.

The proof. Let `N` be the kernel. All conjugates of `K` are in `N`, so `G = N · Norm(K)` (Frattini). A point that commutes with `K` is a point of `K` times a point of a
unipotent group (1.3.2), so it is in `N`. The centralizer of `K` has finite index in the normalizer. So `N` has finite index in `G`, and `N = G`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso isUnipotent_iff_isCounipotent)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- An affine group with an algebra of finite type is of finite type. -/
lemma locallyOfFiniteType_specGrp (D : Type u) [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D] : LocallyOfFiniteType (specGrp k D).X.hom := by
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k D))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap (A := k) (B := D)).mpr inferInstance
  exact h

/-- The homomorphism of groups defined by a homomorphism of Hopf algebras is trivial iff the latter is the counit. -/
lemma eq_counit_of_grpHom_eq_one {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] {f : B →ₐc[k] C} (h : (grpHom f).hom.hom = 1) (b : B) :
    f b = algebraMap k C (Coalgebra.counit (R := k) b) := by
  refine eq_counit_of_res_eq_one ((ptEquiv (k := k) (C := B) C).injective ?_) b
  rw [← ptEquiv_res, h, map_one, MonObj.comp_one]

/-- A homomorphism from a unipotent group to a group of multiplicative type is trivial, for the algebras of functions. -/
lemma eq_counit_of_isCounipotent {D E : Type u} [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k D] [Algebra.FiniteType k E]
    (hD : HopfUnipotent.IsCounipotent k D) (hE : IsMultiplicativeType (specGrp k E)) (g : E →ₐc[k] D) (e : E) :
    g e = algebraMap k D (Coalgebra.counit (R := k) e) := by
  have h1 : IsAffineHom (specGrp k D).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have h2 := locallyOfFiniteType_specGrp (k := k) D
  have h3 := locallyOfFiniteType_specGrp (k := k) E
  exact eq_counit_of_grpHom_eq_one
    (ExposeXVII.hom_eq_one_of_unipotent_to_multiplicative ((isUnipotent_iff_isCounipotent (Iso.refl (specGrp k D))).mpr hD) hE (grpHom g)) e

variable [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- Let `G` be a smooth connected affine group over an algebraically closed field, and `K` a maximal torus of `G`. A homomorphism from `G` to a group of multiplicative type
(with the algebra `E`) that is trivial on the rational points of `K` is trivial. (SGA uses this kind of fact from the Chevalley seminar, for 1.5. It is stated for the algebras of
functions.) -/
theorem counit_eq_of_torus {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) {C E : Type u} [CommRing C] [HopfAlgebra k C] [CommRing E]
    [HopfAlgebra k E] (eG : G ≅ specGrp k C) [Algebra.FiniteType k E] (hE : IsMultiplicativeType (specGrp k E)) (f : E →ₐc[k] C)
    (hKf : ∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → res f p = 1) (e : E) : f e = algebraMap k C (Coalgebra.counit (R := k) e) := by
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  obtain ⟨P⟩ := exists_pointMatrices (k := k) C
  obtain ⟨r, τ, hτ, hτρ, hmem, hmax⟩ := exists_torusHom_of_maximal hK eG P
  -- the kernel, as a group of matrices
  let S : Subgroup (Pt k C k) := (res f : Pt k C k →* Pt k E k).ker
  let N : Subgroup (GL (Fin P.N) k) := S.map P.ρ
  have hNmem (p : Pt k C k) : P.ρ p ∈ N ↔ res f p = 1 := by
    constructor
    · rintro ⟨p', hp', h⟩
      rw [← P.injective h]
      exact hp'
    · exact fun h ↦ ⟨p, h, rfl⟩
  have hNle : N ≤ P.ρ.range := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
  have hNcl : N.IsZariskiClosed := by
    have hpoly (c : C) : ∃ F : MvPolynomial (Fin P.N × Fin P.N) k, ∀ p : Pt k C k, MvPolynomial.eval (P.ρ p : Matrix (Fin P.N) (Fin P.N) k).coords F = p c := by
      have h4 : c ∈ Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) := P.adjoin ▸ Algebra.mem_top
      rw [Algebra.adjoin_range_eq_range_aeval] at h4
      obtain ⟨F, hF⟩ := h4
      refine ⟨F, fun p ↦ ?_⟩
      have h5 : (p.ofConv.comp (MvPolynomial.aeval fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2)) = MvPolynomial.aeval (P.ρ p : Matrix (Fin P.N) (Fin P.N) k).coords := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact (P.ρ_apply p i.1 i.2).symm
      rw [← MvPolynomial.aeval_eq_eval, ← hF]
      exact congr($h5.symm F)
    choose F hF using fun e : E ↦ hpoly (f e - algebraMap k C (Coalgebra.counit (R := k) e))
    refine P.isZariskiClosed.of_forall F fun g ↦ ?_
    constructor
    · rintro hg
      obtain ⟨p, rfl⟩ := hNle hg
      refine ⟨⟨p, rfl⟩, fun e ↦ ?_⟩
      have h4 := congr($((hNmem p).mp hg).ofConv e)
      rw [hF]
      change p.ofConv (f e - algebraMap k C (Coalgebra.counit (R := k) e)) = 0
      rw [map_sub, sub_eq_zero, AlgHom.commutes]
      exact h4
    · rintro ⟨⟨p, rfl⟩, h⟩
      refine (hNmem p).mpr (pt_ext fun e ↦ ?_)
      have h4 := h e
      rw [hF] at h4
      have h5 : p.ofConv (f e - algebraMap k C (Coalgebra.counit (R := k) e)) = 0 := h4
      rw [map_sub, sub_eq_zero, AlgHom.commutes] at h5
      exact h5
  have hNn : ∀ h ∈ P.ρ.range, ∀ g ∈ N, h * g * h⁻¹ ∈ N := by
    rintro _ ⟨h, rfl⟩ _ ⟨p, hp, rfl⟩
    refine ⟨h * p * h⁻¹, ?_, by rw [map_mul, map_mul, map_inv]⟩
    exact (MonoidHom.normal_ker (res f : Pt k C k →* Pt k E k)).conj_mem p hp h
  have hτN (t) : τ t ∈ N := by
    obtain ⟨p, hp⟩ := hτρ t
    rw [← hp]
    exact (hNmem p).mpr (hKf p ((hmem p).mp ⟨t, hp.symm⟩))
  -- points that commute with the torus
  obtain ⟨D, _, _, π, hπ, hD, hDu, hDn, hdec⟩ := exists_unipotentNormal_mul hK eG
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  have hcen : ∀ g ∈ P.ρ.range, (∀ t, Commute g (τ t)) → g ∈ N := by
    rintro _ ⟨g, rfl⟩ hg
    obtain ⟨p, q, hp, hpq⟩ := hdec g fun p hp ↦ by
      obtain ⟨t, ht⟩ := (hmem p).mpr hp
      have h4 := hg t
      rw [ht] at h4
      exact P.injective (by rw [map_mul, map_mul]; exact h4)
    refine (hNmem g).mpr ?_
    have h5 : res f (res π q) = 1 := pt_ext fun e ↦ by
      rw [res_apply, res_apply, HopfNormal.one_apply]
      have h6 := eq_counit_of_isCounipotent hDu hE (π.comp f) e
      have h7 : π (f e) = algebraMap k D (Coalgebra.counit (R := k) e) := h6
      rw [h7]
      exact q.ofConv.commutes _
    rw [hpq, map_mul, hKf p hp, h5, _root_.one_mul]
  have hle := Subgroup.le_of_torus_le P.isIrreducibleGroup_range hτ hτρ hmax hcen hNle hNcl hNn hτN
  by_contra hne
  obtain ⟨y, hy⟩ := HopfRadical.exists_point (k := k) (sub_ne_zero.mpr hne)
  have h4 := congr($((hNmem (WithConv.toConv y)).mp (hle ⟨_, rfl⟩)).ofConv e)
  refine hy ?_
  rw [map_sub, sub_eq_zero, AlgHom.commutes]
  exact h4

end SGA.SGA3.ExposeXIX
