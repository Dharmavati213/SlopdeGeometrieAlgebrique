/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.SpreadingOut
import SGA.Foundations.GroupScheme.MulNCotangent
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedCharacteristicZeroGeneral

/-!
# A finite group scheme over an algebraically closed field is killed by an integer

Let `N` be a finite group scheme over an algebraically closed field `k`, not necessarily
commutative. There is `n > 0` such that `x ^ n = 1` for every point `x` of `N` with values in a
`k`-scheme (`GroupScheme.exists_pow_id_eq_one`).

Let `m` be the number of `k`-points of `N`. The map `x ↦ x ^ m` sends every point of the space `N`
to the origin. In characteristic `0`, `N` is reduced, so `x ^ m = 1`. In characteristic `p`, the
map `x ↦ x ^ p` sends the maximal ideal `𝔪` of the local ring at the origin into `𝔪 ^ 2`, because
it acts as multiplication by `p` on `𝔪 / 𝔪 ^ 2`. Since `𝔪` is nilpotent, `x ↦ x ^ (p ^ j)` is
trivial near the origin for `j` large, so `x ^ (m p ^ j) = 1`.

(Deligne proved that one can take for `n` the degree of `N` if `N` is commutative, over any base.)

## References

* SGA 3, Exposé VII_A, 8.5; Exposé VIII, 7.3.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing

namespace AlgebraicGeometry.GroupScheme

section Nilpotent

/-- A ring endomorphism which sends the maximal ideal into its square has iterates which send the
maximal ideal into higher and higher powers. -/
lemma iterate_mem_pow_of_map_le_sq {R : Type*} [CommRing R] (I : Ideal R) (φ : R →+* R)
    (h : ∀ t ∈ I, φ t ∈ I ^ 2) (j : ℕ) : ∀ t ∈ I, (φ^[j]) t ∈ I ^ (j + 1) := by
  have hmap (i : ℕ) : ∀ t ∈ I ^ (i + 1), φ t ∈ I ^ (i + 2) := fun t ht ↦ by
    have h1 : Ideal.map φ I ≤ I ^ 2 := Ideal.map_le_iff_le_comap.2 h
    have h2 : φ t ∈ Ideal.map φ (I ^ (i + 1)) := Ideal.mem_map_of_mem φ ht
    rw [Ideal.map_pow] at h2
    have h3 := Ideal.pow_right_mono h1 (i + 1) h2
    rw [← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3
  induction j with
  | zero => exact fun t ht ↦ by simpa using ht
  | succ j ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    exact hmap j _ (ih t ht)

end Nilpotent

section Origin

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [MonObj A]

lemma specPt_id_comp_left (g : A ⟶ A) (hg : g.left (originPt A) = originPt A) :
    A.left.fromSpecStalk (originPt A) ≫ g.left = Scheme.specPt (originPt A) (stalkEnd A g hg) := by
  have h := Scheme.specPt_comp (originPt A) (𝟙 _) g.left
  rw [Scheme.specPt, Spec.map_id, Category.id_comp] at h
  rw [h, Scheme.specPt_congr hg, Category.comp_id]
  rfl

lemma stalkEnd_comp (g g' : A ⟶ A) (hg : g.left (originPt A) = originPt A)
    (hg' : g'.left (originPt A) = originPt A)
    (h : (g ≫ g').left (originPt A) = originPt A) :
    stalkEnd A (g ≫ g') h = stalkEnd A g' hg' ≫ stalkEnd A g hg := by
  apply Scheme.specPt_injective
  rw [← specPt_id_comp_left, Over.comp_left, ← Category.assoc, specPt_id_comp_left A g hg,
    Scheme.specPt, Category.assoc, specPt_id_comp_left A g' hg', Scheme.specMap_comp_specPt]

lemma originAlgebraMap_comp_stalkEnd (g : A ⟶ A) (hg : g.left (originPt A) = originPt A) :
    originAlgebraMap A ≫ stalkEnd A g hg = originAlgebraMap A := by
  rw [← Spec.map_inj, ← specPt_comp_hom, ← specPt_id_comp_left, Category.assoc, Over.w]
  have h := specPt_comp_hom A (𝟙 _)
  rwa [Scheme.specPt, Spec.map_id, Category.id_comp, Category.comp_id] at h

/-- If `g` kills the maximal ideal of the local ring at the origin, it is trivial on the spectrum
of this local ring. -/
lemma fromSpecStalk_comp_eq_one (g : A ⟶ A) (hg : g.left (originPt A) = originPt A)
    (h : ∀ t ∈ maximalIdeal (A.left.presheaf.stalk (originPt A)), (stalkEnd A g hg).hom t = 0) :
    A.left.fromSpecStalk (originPt A) ≫ g.left =
      A.left.fromSpecStalk (originPt A) ≫ (1 : A ⟶ A).left := by
  have h1 : (1 : A ⟶ A).left = A.hom ≫ (η[A].left : Spec (.of k) ⟶ A.left) := by
    rw [Hom.one_def, Over.comp_left, Over.toUnit_left]
  have h2 := specPt_comp_hom A (𝟙 _)
  rw [Scheme.specPt, Spec.map_id, Category.id_comp, Category.comp_id] at h2
  rw [specPt_id_comp_left A g hg, h1, ← Category.assoc, h2, ← specPt_evalOrigin,
    Scheme.specMap_comp_specPt]
  congr 1
  ext t
  have ht : t - originAlgebraMap A (evalOrigin A t) ∈
      maximalIdeal (A.left.presheaf.stalk (originPt A)) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h3 := hu.map (evalOrigin A).hom
    have h4 : evalOrigin A (originAlgebraMap A (evalOrigin A t)) = evalOrigin A t :=
      congrArg (fun f ↦ f (evalOrigin A t)) (originAlgebraMap_comp_evalOrigin A)
    rw [map_sub, show (evalOrigin A).hom (originAlgebraMap A (evalOrigin A t)) =
      (evalOrigin A).hom t from h4, sub_self] at h3
    exact not_isUnit_zero h3
  have h5 := h _ ht
  have h6 : (stalkEnd A g hg).hom (originAlgebraMap A (evalOrigin A t)) =
      originAlgebraMap A (evalOrigin A t) :=
    congrArg (fun f ↦ f (evalOrigin A t)) (originAlgebraMap_comp_stalkEnd A g hg)
  rw [map_sub, h6, sub_eq_zero] at h5
  exact h5

end Origin

section Finite

variable {k : Type u} [Field k] (N : Over (Spec (.of k))) [GrpObj N]

/-- In characteristic `p`, the map `x ↦ x ^ (p ^ j)` of a group scheme whose local ring at the
origin is Artinian is trivial on the spectrum of this local ring, for some `j`. -/
lemma exists_fromSpecStalk_comp_pow_eq_one (p : ℕ) [CharP k p]
    [IsArtinianRing (N.left.presheaf.stalk (originPt N))] :
    ∃ j : ℕ, N.left.fromSpecStalk (originPt N) ≫ ((𝟙 N) ^ (p ^ j)).left =
      N.left.fromSpecStalk (originPt N) ≫ (1 : N ⟶ N).left := by
  obtain ⟨r, hr⟩ := IsArtinianRing.isNilpotent_jacobson_bot
    (R := N.left.presheaf.stalk (originPt N))
  rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hr
  let h0 (n : ℕ) := origin_comp_closedPoint (A := N) ((𝟙 N) ^ n) eta_comp_pow
  have hp (t) (ht : t ∈ maximalIdeal (N.left.presheaf.stalk (originPt N))) :
      (stalkEnd N ((𝟙 N) ^ p) (h0 p)).hom t ∈
        maximalIdeal (N.left.presheaf.stalk (originPt N)) ^ 2 := by
    have h1 := powStalkEnd_sub_mem_sq N p ht
    have h2 : ((p : ℕ) : originStalk N) = 0 := by
      rw [← map_natCast (originAlgebraMap N).hom]
      have h3 : ((p : ℕ) : k) = 0 := CharP.cast_eq_zero k p
      exact (congrArg (originAlgebraMap N).hom h3).trans (map_zero _)
    rw [h2, zero_mul, sub_zero] at h1
    exact h1
  have hpow (j : ℕ) (t) : (stalkEnd N ((𝟙 N) ^ (p ^ j)) (h0 _)).hom t =
      ((stalkEnd N ((𝟙 N) ^ p) (h0 p)).hom^[j]) t := by
    induction j generalizing t with
    | zero =>
      have h1 : (stalkEnd N ((𝟙 N) ^ (p ^ 0)) (h0 _)) = 𝟙 _ := by
        apply Scheme.specPt_injective
        rw [← specPt_id_comp_left, pow_zero, pow_one, Over.id_left, Category.comp_id,
          Scheme.specPt, Spec.map_id, Category.id_comp]
      rw [h1]
      rfl
    | succ j ih =>
      have h1 : (𝟙 N) ^ (p ^ (j + 1)) = ((𝟙 N) ^ (p ^ j)) ≫ ((𝟙 N) ^ p) := by
        rw [MonObj.comp_pow, Category.comp_id, ← pow_mul, pow_succ]
      have h2 : (stalkEnd N ((𝟙 N) ^ (p ^ (j + 1))) (h0 _)) =
          stalkEnd N ((𝟙 N) ^ p) (h0 p) ≫ stalkEnd N ((𝟙 N) ^ (p ^ j)) (h0 _) := by
        rw [← stalkEnd_comp N ((𝟙 N) ^ (p ^ j)) ((𝟙 N) ^ p) (h0 _) (h0 _)
          (by rw [← h1]; exact h0 _)]
        congr 1
      rw [h2, CommRingCat.comp_apply, Function.iterate_succ_apply]
      exact ih _
  refine ⟨r, fromSpecStalk_comp_eq_one N _ (h0 _) fun t ht ↦ ?_⟩
  rw [hpow]
  have h1 := iterate_mem_pow_of_map_le_sq _ _ hp r t ht
  rw [pow_succ, hr, zero_mul] at h1
  exact h1

variable [IsAlgClosed k] [IsFinite N.hom]

/-- A finite group scheme over an algebraically closed field is killed by an integer: there is
`n > 0` with `x ^ n = 1` for every point `x`. -/
theorem exists_pow_id_eq_one : ∃ n : ℕ, 0 < n ∧ (𝟙 N : N ⟶ N) ^ n = 1 := by
  let s : Spec (.of k) := closedPoint k
  have hs (x : N.left) : N.hom x = s := Subsingleton.elim (α := PrimeSpectrum k) _ _
  have huniv : N.hom ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall hs
  have hdisc : DiscreteTopology N.left := by
    have h1 := N.hom.isDiscrete_preimage_singleton s
    rw [huniv] at h1
    have := h1.to_subtype
    exact (Homeomorph.Set.univ N.left).symm.isEmbedding.discreteTopology
  have : IsLocallyNoetherian N.left := LocallyOfFiniteType.isLocallyNoetherian N.hom
  have : IsLocallyArtinian N.left :=
    IsLocallyArtinian.of_isLocallyNoetherian_of_discreteTopology
  have hfin : Finite N.left := by
    have h1 := N.hom.finite_preimage_singleton s
    rw [huniv] at h1
    exact Set.finite_univ_iff.1 h1
  have : Finite (𝟙_ (Over (Spec (.of k))) ⟶ N) :=
    Finite.of_injective (fun x : 𝟙_ (Over (Spec (.of k))) ⟶ N ↦
      (x.left : Spec (.of k) ⟶ N.left) (closedPoint k)) fun x y h ↦
        Over.OverMorphism.ext (ext_of_apply_closedPoint_eq N.hom (Over.w x) (Over.w y) h)
  let m := Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ N)
  have hm : 0 < m := Nat.card_pos
  have hu (x : N.left) : ((𝟙 N : N ⟶ N) ^ m).left x = originPt N := by
    have hx : IsClosed {x} := isClosed_discrete _
    let y : 𝟙_ (Over (Spec (.of k))) ⟶ N :=
      Over.homMk (pointOfClosedPoint N.hom x hx) (pointOfClosedPoint_comp N.hom x hx)
    have hy : (y.left : Spec (.of k) ⟶ N.left) (closedPoint k) = x :=
      pointOfClosedPoint_apply N.hom x hx _
    have h1 : y ≫ ((𝟙 N) ^ m) = η[N] := by
      rw [MonObj.comp_pow, Category.comp_id, pow_card_eq_one', MonObj.one_eq_one]
    rw [← hy]
    exact congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ N ↦
      (f.left : Spec (.of k) ⟶ N.left) (closedPoint k)) h1
  have hone (x : N.left) : (1 : N ⟶ N).left x = originPt N := by
    rw [Hom.one_def, Over.comp_left, Over.toUnit_left]
    exact congrArg (η[N].left : Spec (.of k) ⟶ N.left) (hs x)
  rcases CharP.exists k with ⟨p, hp⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have : CharZero k := CharP.charP_to_charZero k
    have : GrpObj (Over.mk N.hom) := ‹GrpObj N›
    have : IsReduced N.left := isReduced_of_grpObj_of_charZero k N.left N.hom
    refine ⟨m, hm, Over.OverMorphism.ext ?_⟩
    have : LocallyOfFiniteType (((𝟙 N : N ⟶ N) ^ m).left ≫ N.hom) := by
      rw [Over.w]; infer_instance
    exact ext_of_apply_eq N.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
      (fun x _ _ ↦ (hu x).trans (hone x).symm) ((Over.w _).trans (Over.w _).symm)
  · have : IsArtinianRing (N.left.presheaf.stalk (originPt N)) :=
      AlgebraicGeometry.isArtinianRing_stalk _
    obtain ⟨j, hj⟩ := exists_fromSpecStalk_comp_pow_eq_one N p
    refine ⟨m * p ^ j, Nat.mul_pos hm (Nat.pow_pos hp0), ?_⟩
    have h1 : (𝟙 N : N ⟶ N) ^ (m * p ^ j) = ((𝟙 N) ^ m) ≫ ((𝟙 N) ^ (p ^ j)) := by
      rw [MonObj.comp_pow, Category.comp_id, ← pow_mul]
    have h2 : (1 : N ⟶ N) = ((𝟙 N) ^ m) ≫ 1 := by rw [MonObj.comp_one]
    rw [h1, h2]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    have hloc (x : N.left) : ∃ U : N.left.Opens, x ∈ U ∧
        U.ι ≫ ((𝟙 N : N ⟶ N) ^ m).left ≫ ((𝟙 N) ^ (p ^ j)).left =
          U.ι ≫ ((𝟙 N : N ⟶ N) ^ m).left ≫ (1 : N ⟶ N).left := by
      refine spread_out_unique_of_isGermInjective' _ _ ?_
      rw [← Scheme.SpecMap_stalkMap_fromSpecStalk_assoc,
        ← Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]
      congr 1
      rw [hu x]
      exact hj
    choose U hxU hU using hloc
    refine (Scheme.openCoverOfIsOpenCover N.left U ?_).hom_ext _ _ fun x ↦ hU x
    exact .mk (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩)

end Finite

end AlgebraicGeometry.GroupScheme
