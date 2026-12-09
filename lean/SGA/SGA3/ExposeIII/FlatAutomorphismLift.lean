/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Flat.EquationalCriterion
import SGA.SGA3.ExposeIII.LieCoefficients


/-!
# SGA 3, Exposé III, 2.9 (ii) with one hypothesis: lifts of automorphisms

`LieCoefficients` proves 2.9 (ii) by lifting an automorphism `u₀` of `X₀` and its inverse, so it
assumes the vanishing of `H²(X₀, Lie(X₀))` for both actions (by `u₀` and by `u₀⁻¹`). SGA's footnote
does the same, then uses 0.7. Here a single lift suffices:

* `bijective_of_bijective_redMap`: let `J` be a nilpotent ideal of `R` and `A` a flat `R`-algebra.
  An endomorphism of `A` which is bijective modulo `J` is bijective. It is onto by Nakayama
  (`eq_top_of_le_sup_smul`), and into because `ker φ ⊆ J ker φ`, by the equational criterion of
  flatness.
* `isIso_of_isIso_baseChange`: so an endomorphism of a flat affine group over `Spec R` which
  induces an automorphism over `Spec (R / J)` is an automorphism (a variant of 0.7 a)).
* `exists_iso_lift_of_isIso`: **2.9 (ii)** with one vanishing hypothesis.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits GroupScheme GroupPoints Opposite TensorProduct AffOver
open SGA.SGA3.ExposeIX
open scoped MonObj

namespace SGA.SGA3.ExposeIII

section Algebra

open Submodule

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {J : Ideal R}

/-- Nakayama for a nilpotent ideal: if `M = S + J M` with `J` nilpotent, then `M = S`. -/
lemma eq_top_of_le_sup_smul (hJ : IsNilpotent J) (S : Submodule R A)
    (h : ⊤ ≤ S ⊔ J • (⊤ : Submodule R A)) : S = ⊤ := by
  obtain ⟨n, hn⟩ := hJ
  have key : ∀ m : ℕ, ⊤ ≤ S ⊔ (J ^ m) • (⊤ : Submodule R A) := by
    intro m
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top, top_smul]; exact le_sup_right
    | succ m ih =>
      calc (⊤ : Submodule R A) ≤ S ⊔ J • ⊤ := h
        _ ≤ S ⊔ J • (S ⊔ (J ^ m) • ⊤) := sup_le_sup_left (smul_mono_right _ ih) _
        _ = S ⊔ (J • S ⊔ (J ^ (m + 1)) • ⊤) := by
          rw [smul_sup, ← mul_smul, ← pow_succ']
        _ ≤ S ⊔ (J ^ (m + 1)) • ⊤ := by
          rw [← sup_assoc]
          exact sup_le_sup_right (sup_le le_rfl (smul_le_right)) _
  have := key n
  rw [hn, zero_smul, Submodule.zero_eq_bot, sup_bot_eq] at this
  exact eq_top_iff.mpr this

/-- **SGA 3 III 0.7** for algebras: let `J` be a nilpotent ideal of `R` and `A` a flat `R`-algebra.
An endomorphism `φ` of `A` which is bijective modulo `J` is bijective. (Onto by Nakayama; into
since `ker φ ⊆ J ker φ`, by the equational criterion of flatness.) -/
theorem bijective_of_bijective_redMap [Module.Flat R A] (hJ : IsNilpotent J) (φ : A →ₐ[R] A)
    (h : Function.Bijective (redMap J φ)) : Function.Bijective φ := by
  have hext : (extIdeal J A).restrictScalars R = J • (⊤ : Submodule R A) :=
    (Ideal.smul_top_eq_map J).symm
  have hsurj : Function.Surjective φ := by
    have htop := eq_top_of_le_sup_smul hJ (LinearMap.range φ.toLinearMap) (fun a _ ↦ by
      obtain ⟨b', hb'⟩ := h.2 (red J A a)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      have hmem : a - φ b ∈ extIdeal J A := by
        rw [← Ideal.Quotient.eq]
        exact hb'.symm
      refine Submodule.mem_sup.mpr ⟨φ b, ⟨b, rfl⟩, a - φ b, ?_, by abel⟩
      rw [← hext]
      exact hmem)
    intro a
    have ha : a ∈ LinearMap.range φ.toLinearMap := htop ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, hb⟩
  refine ⟨?_, hsurj⟩
  let K := LinearMap.ker φ.toLinearMap
  have hK : K ≤ J • K := by
    intro k hk
    have hk0 : φ k = 0 := hk
    have hkJ : k ∈ J • Submodule.span R (Set.range (id : A → A)) := by
      rw [Set.range_id, Submodule.span_univ, ← hext]
      change k ∈ extIdeal J A
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply h.1
      change red J A (φ k) = redMap J φ 0
      rw [hk0, map_zero, map_zero]
    obtain ⟨a, haJ, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum J id k).1 hkJ
    have hrel : ∑ i : a.support, a i • φ (i : A) = 0 := by
      rw [Finset.sum_coe_sort a.support (fun i ↦ a i • φ i), ← hk0]
      simp only [Finsupp.sum, id, map_sum, map_smul]
    obtain ⟨m, c, y, hx, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := A)
      (f := fun i : a.support ↦ a i) (x := fun i ↦ φ i) hrel
    choose z hz using fun j ↦ hsurj (y j)
    have hκ (i : a.support) : (i : A) - ∑ j, c i j • z j ∈ K := by
      change φ _ = 0
      have hxi : φ (i : A) = ∑ j, c i j • y j := hx i
      rw [map_sub, map_sum, hxi]
      simp only [map_smul, hz, sub_self]
    have hsum : a.sum (fun i r ↦ r • id i) =
        ∑ i : a.support, a i • ((i : A) - ∑ j, c i j • z j) := by
      have h1 : ∑ i : a.support, a i • ∑ j, c i j • z j = 0 := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.sum_smul, hc j, zero_smul]
      simp only [smul_sub, Finset.sum_sub_distrib, h1, sub_zero, Finsupp.sum, id]
      exact (Finset.sum_coe_sort a.support (fun i ↦ a i • i)).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (haJ i) (hκ i)
  obtain ⟨n, hn⟩ := hJ
  have hKn : ∀ m : ℕ, K ≤ (J ^ m) • K := by
    intro m
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top, top_smul]
    | succ m ih =>
      calc K ≤ J • K := hK
        _ ≤ J • ((J ^ m) • K) := smul_mono_right _ ih
        _ = (J ^ (m + 1)) • K := by rw [← mul_smul, ← pow_succ']
  have hbot : K = ⊥ := by
    have := hKn n
    rw [hn, zero_smul, Submodule.zero_eq_bot] at this
    exact eq_bot_iff.mpr this
  exact LinearMap.ker_eq_bot.mp hbot

end Algebra

section Points

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
  {B : Type u} [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]
  {G H K : Grp (Over (Spec (.of R)))}

lemma pointsMap_comp (u₀ : (GroupScheme.baseChange (specBase R R')).obj H ⟶
      (GroupScheme.baseChange (specBase R R')).obj G)
    (v₀ : (GroupScheme.baseChange (specBase R R')).obj G ⟶
      (GroupScheme.baseChange (specBase R R')).obj K) (x : Pt (algPoints H.X) B) :
    pointsMap (u₀ ≫ v₀) B x = pointsMap v₀ B (pointsMap u₀ B x) := by
  refine (groupBasePoints (R' := R') K B).injective ?_
  rw [groupBasePoints_pointsMap, groupBasePoints_pointsMap, groupBasePoints_pointsMap,
    Category.assoc]
  rfl

lemma pointsMap_id (x : Pt (algPoints H.X) B) :
    pointsMap (𝟙 ((GroupScheme.baseChange (specBase R R')).obj H)) B x = x := by
  refine (groupBasePoints (R' := R') H B).injective ?_
  rw [groupBasePoints_pointsMap]
  exact Category.comp_id _

end Points

section Automorphisms

variable {R : Type u} [CommRing R] {J : Ideal R} {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- A variant of **III.0.7 a)**: over `S = Spec R`, `J` nilpotent, an endomorphism `u` of a flat
affine group `X = Spec A` which induces an automorphism of `X₀` is an automorphism. -/
theorem isIso_of_isIso_baseChange [Module.Flat R A] (hJ : IsNilpotent J)
    (u : specGrp R A ⟶ specGrp R A) [IsIso ((GroupScheme.baseChange (specBase R (R ⧸ J))).map u)] :
    IsIso u := by
  let u₀ := (GroupScheme.baseChange (specBase R (R ⧸ J))).map u
  let v₀ := inv u₀
  have specPt_injective {x y : A →ₐ[R] A ⧸ extIdeal J A} (h : specPt x = specPt y) : x = y :=
    congrArg WithConv.ofConv
      ((Spec.mapMulEquiv (R := R) (S := A) (T := A ⧸ extIdeal J A)).injective h)
  obtain ⟨φ, hφ⟩ := exists_specPt_eq (homPt u)
  obtain ⟨ψ, hψ⟩ :=
    exists_specPt_eq (pointsMap (R' := R ⧸ J) v₀ (A ⧸ extIdeal J A) (specPt (red J A)))
  let σ : A ⧸ extIdeal J A →ₐ[R] A ⧸ extIdeal J A := (liftBase J ψ).restrictScalars R
  have hσ : σ.comp (red J A) = ψ := liftBase_comp_red J ψ
  have hu : pointsMap (R' := R ⧸ J) u₀ (A ⧸ extIdeal J A) (specPt (red J A)) =
      specPt ((red J A).comp φ) := by
    rw [pointsMap_map, specPt_comp, ← hφ, pt_specPt]
  have ha : (redMap J φ).comp ψ = red J A := by
    apply specPt_injective
    rw [← pt_specPt, hψ, ← redMapBase_restrictScalars, ← pointsMap_pt, pt_specPt,
      redMapBase_restrictScalars, redMap_comp_red, ← hu, ← pointsMap_comp, IsIso.hom_inv_id,
      pointsMap_id]
  have hb : ψ.comp φ = red J A := by
    apply specPt_injective
    rw [← pt_specPt, hφ, ← specPt_comp, hψ, ← pointsMap_map (R' := R ⧸ J), ← pointsMap_comp,
      IsIso.inv_hom_id,
      pointsMap_id]
  have hbij : Function.Bijective (redMap J φ) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨σ, fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      change σ (redMap J φ (red J A x)) = red J A x
      rw [← AlgHom.comp_apply (redMap J φ), redMap_comp_red, AlgHom.comp_apply,
        ← AlgHom.comp_apply σ,
        hσ, ← AlgHom.comp_apply, hb]
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      change redMap J φ (σ (red J A x)) = red J A x
      rw [← AlgHom.comp_apply σ, hσ, ← AlgHom.comp_apply, ha]
  have hb' := bijective_of_bijective_redMap hJ φ hbij
  have hleft : u.hom.hom.left = Spec.map (CommRingCat.ofHom φ.toRingHom) :=
    (congrArg ptLeft hφ).symm
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr hb'
  have : IsIso ((Over.forget _).map u.hom.hom) := by
    change IsIso u.hom.hom.left
    rw [hleft]
    exact inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom φ.toRingHom).op))
  have : IsIso u.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((Mon.forget _).map u.hom) := this
  have : IsIso ((Grp.forget₂Mon _).map u) := isIso_of_reflects_iso u.hom (Mon.forget _)
  exact isIso_of_reflects_iso u (Grp.forget₂Mon _)

/-- **III.2.9 (ii)**, for finitely generated projective modules `Jⁿ⁺¹ / Jⁿ⁺²`: let `X = Spec A` be a
smooth affine group over `S`. If `H²(X₀, Lie(X₀)) = 0`, every automorphism `u₀` of `X₀` extends to
an automorphism of `X`. The action of `X₀` on `Lie(X₀)` is the one defined by `u₀` and the adjoint
action (SGA: the adjoint action; the two cohomologies are isomorphic). Unlike `exists_iso_lift`,
only one vanishing is assumed: a lift of `u₀` is an automorphism (`isIso_of_isIso_baseChange`). -/
theorem exists_iso_lift_of_isIso [Module.Flat R A] [Smooth (specGrp R A).X.hom]
    (hJ : IsNilpotent J) (hgr : GradedProjective J)
    (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A)) [IsIso u₀]
    (h : IsZero ((GModule.cohomology _ _ 2).obj
      (lieModule (isGluing_algPoints (specGrp R A).X) (isHomPoint_pointsMap J u₀) (R ⧸ J)))) :
    ∃ u : specGrp R A ≅ specGrp R A,
      (GroupScheme.baseChange (specBase R (R ⧸ J))).map u.hom = u₀ := by
  obtain ⟨u, hu⟩ := exists_endo_lift hJ hgr u₀ h
  have : IsIso ((GroupScheme.baseChange (specBase R (R ⧸ J))).map u) := by rw [hu]; infer_instance
  have := isIso_of_isIso_baseChange hJ u
  exact ⟨asIso u, hu⟩

end Automorphisms

end SGA.SGA3.ExposeIII
