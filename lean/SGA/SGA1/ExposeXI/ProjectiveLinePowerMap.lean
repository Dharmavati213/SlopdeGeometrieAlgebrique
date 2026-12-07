/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.CuspidalCubic
import SGA.SGA1.ExposeXI.ZariskiExampleLine

/-!
# The map `z ↦ zⁿ` from the projective line to itself

Let `k` be a field and `n ≥ 1`. The map `(s : t) ↦ (sⁿ : tⁿ)` from the projective line to itself is finite
and flat. The group `μ_n(k)` acts on the line by `(s : t) ↦ (s : ζ t)`.

* `isPullback_chart`: over each of the two standard charts, the map is the covering `k[t][x]/(xⁿ - t)`.
* `etale_pullback_snd_powLine`: the map is étale off `0` and `∞`, if `n` is not zero in `k`.
* `exists_comp_act_eq`: the group permutes the points of each fibre transitively, if `k` is separably
  closed.

This is the covering of the line in Zariski's example (XI.3).
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry
open IndexedProjectiveSpace (grading mem_grading X_mem_grading iSup_basicOpen_X)
open SGA.SGA1.ExposeXI.CuspidalCubic (Two vs vt LGr line exists_mem_basicOpen ringHom_ext_two)

noncomputable section

namespace SGA.SGA1.ExposeXI.LinePower

open ExposeV

variable (k : Type u) [Field k] (n : ℕ)

lemma forall_two {P : Two.{u} → Prop} (h₀ : P vs) (h₁ : P vt) (i : Two.{u}) : P i := by
  obtain ⟨i⟩ := i
  fin_cases i
  exacts [h₀, h₁]

section PowerMap

/-- The substitution `s ↦ sⁿ`, `t ↦ tⁿ`. -/
def powHom : MvPolynomial Two.{u} k →ₐ[k] MvPolynomial Two.{u} k := aeval fun i ↦ X i ^ n

lemma powHom_X (i : Two.{u}) : powHom k n (X i) = X i ^ n := aeval_X _ _

lemma powHom_mem (d : ℕ) : ∀ a ∈ LGr.{u} k d,
    (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) a ∈ LGr.{u} k (d * n) := by
  intro P hP
  rw [mem_grading, mul_comm]
  exact (mem_grading.mp hP).aeval (fun i ↦ X i ^ n) fun i ↦ by simpa using (isHomogeneous_X k i).pow n

variable [NeZero n]

lemma exists_mem_pow (p : line.{u} k) :
    ∃ (d : ℕ) (t : MvPolynomial Two.{u} k) (_ : 0 < d) (_ : t ∈ LGr.{u} k d),
      p ∈ Proj.basicOpen (LGr.{u} k)
        ((powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) t) := by
  obtain ⟨i, hi⟩ := exists_mem_basicOpen k p
  refine ⟨1, X i, one_pos, X_mem_grading i, ?_⟩
  change p ∈ Proj.basicOpen (LGr.{u} k) (powHom k n (X i))
  rw [powHom_X, Proj.basicOpen_pow _ _ _ (Nat.pos_of_ne_zero (NeZero.ne n))]
  exact hi

/-- The map `(s : t) ↦ (sⁿ : tⁿ)`. -/
def powLine : line.{u} k ⟶ line.{u} k :=
  Proj.powMap (LGr.{u} k) (LGr.{u} k) X (X_mem_grading (R := k)) (iSup_basicOpen_X Two.{u} k)
    (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) (powHom_mem k n) (exists_mem_pow k n)

lemma powLine_preimage (i : Two.{u}) : powLine k n ⁻¹ᵁ Proj.basicOpen (LGr.{u} k) (X i) =
    Proj.basicOpen (LGr.{u} k) (X i) := by
  rw [powLine, Proj.powMap_preimage_basicOpen _ _ _ _ _ _ _ _ (X_mem_grading i) one_pos]
  change Proj.basicOpen (LGr.{u} k) (powHom k n (X i)) = _
  rw [powHom_X, Proj.basicOpen_pow _ _ _ (Nat.pos_of_ne_zero (NeZero.ne n))]

/-- The map is a morphism over `k`. -/
@[reassoc]
lemma powLine_toSpecBase : powLine k n ≫ Proj.toSpecBase (LGr.{u} k) = Proj.toSpecBase (LGr.{u} k) :=
  Proj.powMap_toSpecBase (LGr.{u} k) (LGr.{u} k) X (X_mem_grading (R := k)) (iSup_basicOpen_X Two.{u} k)
    (powHom k n) (powHom_mem k n) (exists_mem_pow k n) fun i ↦ ⟨_, X_mem_grading i, powHom_X k n i⟩

end PowerMap

section Chart

/-- The substitution `xᵢ ↦ 1`, `xⱼ ↦ X`. -/
def dehom (i : Two.{u}) : MvPolynomial Two.{u} k →ₐ[k] Polynomial k :=
  aeval fun j ↦ if j = i then 1 else Polynomial.X

lemma dehom_X (i j : Two.{u}) : dehom k i (X j) = if j = i then 1 else Polynomial.X := aeval_X _ _

lemma dehom_self (i : Two.{u}) : (dehom k i : MvPolynomial Two.{u} k →+* Polynomial k) (X i) = 1 :=
  (dehom_X k i i).trans (ite_eq_left rfl)

/-- The other variable. -/
def other (i : Two.{u}) : Two.{u} := ⟨i.down.rev⟩

lemma other_ne (i : Two.{u}) : other i ≠ i := by
  obtain ⟨i⟩ := i
  fin_cases i <;> simp [other]

lemma eq_other {i j : Two.{u}} (h : j ≠ i) : j = other i := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  fin_cases i <;> fin_cases j <;> simp_all [other]

/-- The ring of functions on the chart `xᵢ ≠ 0`. -/
abbrev ChartRing (i : Two.{u}) : Type u :=
  HomogeneousLocalization.Away (LGr.{u} k) (X i : MvPolynomial Two.{u} k)

/-- The coordinate on the chart: a homomorphism to the polynomial ring. -/
def chartHom (i : Two.{u}) : ChartRing k i →+* Polynomial k :=
  HomogeneousLocalization.awayLift (dehom k i : MvPolynomial Two.{u} k →+* Polynomial k)
    (Proj.isUnit_of_eq_one' (dehom_self k i))

lemma chartHom_awayFrac (i : Two.{u}) {d : ℕ} {a : MvPolynomial Two.{u} k} (ha : a ∈ LGr.{u} k d) :
    chartHom k i (HomogeneousLocalization.awayFrac (LGr.{u} k) (X_mem_grading i) a ha) = dehom k i a :=
  Proj.awayLift_awayFrac_of_eq_one _ _ _ _ (dehom_self k i) ha

/-- The homomorphism in the other direction. -/
def chartInv (i : Two.{u}) : Polynomial k →ₐ[k] ChartRing k i :=
  Polynomial.aeval (HomogeneousLocalization.awayFrac (LGr.{u} k) (X_mem_grading i) (X (other i)) (X_mem_grading (other i)))

lemma chartInv_comp_dehom (i : Two.{u}) :
    (chartInv k i : Polynomial k →+* ChartRing k i).comp
      (dehom k i : MvPolynomial Two.{u} k →+* Polynomial k) =
      Proj.dehomAway (LGr.{u} k) (X_mem_grading i) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · have h1 : chartInv k i (dehom k i (C r)) = algebraMap k (ChartRing k i) r := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    refine h1.trans ?_
    rw [Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading i),
      ← Proj.dehomAway_apply (LGr.{u} k) (X_mem_grading i)]
    rfl
  · change chartInv k i (dehom k i (X j)) = _
    rw [dehom_X, Proj.dehomAway_apply (LGr.{u} k) (X_mem_grading i) (X_mem_grading j)]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, map_one, HomogeneousLocalization.awayFrac_self]
    · obtain rfl := eq_other h
      rw [ite_eq_right h, chartInv, Polynomial.aeval_X]

/-- The ring of functions on the chart is the polynomial ring. -/
def chartEquiv (i : Two.{u}) : ChartRing k i ≃+* Polynomial k :=
  RingEquiv.ofRingHom (chartHom k i) (chartInv k i : Polynomial k →+* ChartRing k i)
    (by
      refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
      · change chartHom k i (chartInv k i (Polynomial.C r)) = Polynomial.C r
        have h1 : chartInv k i (Polynomial.C r) = algebraMap k (ChartRing k i) r :=
          (chartInv k i).commutes r
        rw [h1, Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading i), chartHom_awayFrac,
          AlgHom.commutes]
        rfl
      · change chartHom k i (chartInv k i Polynomial.X) = Polynomial.X
        rw [chartInv, Polynomial.aeval_X, chartHom_awayFrac, dehom_X, ite_eq_right (other_ne i)])
    (by
      refine RingHom.ext fun z ↦ ?_
      obtain ⟨d, a, ha, rfl⟩ := HomogeneousLocalization.awayFrac_surjective (LGr.{u} k) (X_mem_grading i) z
      change chartInv k i (chartHom k i _) = _
      rw [chartHom_awayFrac]
      refine (RingHom.congr_fun (chartInv_comp_dehom k i) a).trans ?_
      rw [Proj.dehomAway_apply (LGr.{u} k) (X_mem_grading i) ha]
      rfl)

/-- The chart of the projective line. -/
def chart (i : Two.{u}) : Spec (.of (Polynomial k)) ⟶ line.{u} k :=
  Spec.map (CommRingCat.ofHom (chartHom k i)) ≫ Proj.awayι (LGr.{u} k) (X i) (X_mem_grading i) one_pos

instance (i : Two.{u}) : IsIso (Spec.map (CommRingCat.ofHom (chartHom k i))) := by
  have : IsIso (CommRingCat.ofHom (chartHom k i)) :=
    inferInstanceAs (IsIso (chartEquiv k i).toCommRingCatIso.hom)
  infer_instance

instance (i : Two.{u}) : IsOpenImmersion (chart k i) := by
  unfold chart
  infer_instance

lemma opensRange_chart (i : Two.{u}) :
    (chart k i).opensRange = Proj.basicOpen (LGr.{u} k) (X i) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

lemma exists_mem_opensRange_chart (p : line.{u} k) : ∃ i : Two.{u}, p ∈ (chart k i).opensRange := by
  obtain ⟨i, hi⟩ := exists_mem_basicOpen k p
  exact ⟨i, by rwa [opensRange_chart]⟩

/-- The charts cover the line. -/
def chartCover : (line.{u} k).OpenCover where
  I₀ := Two.{u}
  X _ := Spec (.of (Polynomial k))
  f i := chart k i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun p ↦ exists_mem_opensRange_chart k p, fun i ↦ inferInstance⟩

end Chart

section ChartMap

variable [NeZero n]

omit [NeZero n] in
/-- On the charts the map is `X ↦ Xⁿ`. -/
lemma chartHom_comp (i : Two.{u}) :
    (chartHom k i).comp (HomogeneousLocalization.awayLift ((Proj.dehomAway (LGr.{u} k) (X_mem_grading i)).comp
      (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k))
      (Proj.isUnit_dehomAway (LGr.{u} k) X (X_mem_grading (R := k)) _ (powHom_X k n i))) =
      (Polynomial.expand k n : Polynomial k →+* Polynomial k).comp (chartHom k i) := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨d, a, ha, rfl⟩ := HomogeneousLocalization.awayFrac_surjective (LGr.{u} k) (X_mem_grading i) z
  have h1 : ((Proj.dehomAway (LGr.{u} k) (X_mem_grading i)).comp
      (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k)) (X i) = 1 := by
    have h := (congrArg (Proj.dehomAway (LGr.{u} k) (X_mem_grading i)) (powHom_X k n i)).trans
      (by rw [map_pow, Proj.dehomAway_self, one_pow])
    exact h
  have h2 := Proj.awayLift_awayFrac_of_eq_one (LGr.{u} k) (X_mem_grading i) _
    (Proj.isUnit_dehomAway (LGr.{u} k) X (X_mem_grading (R := k)) _ (powHom_X k n i)) h1 ha
  have h3 : (Polynomial.expand k n).comp (dehom k i) = (dehom k i).comp (powHom k n) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, powHom_X, map_pow, dehom_X]
    split_ifs
    · rw [map_one, one_pow]
    · rw [Polynomial.expand_X]
  refine (congrArg (chartHom k i) (h2.trans (Proj.dehomAway_apply (LGr.{u} k) (X_mem_grading i)
    (powHom_mem k n d a ha)))).trans ?_
  rw [chartHom_awayFrac, RingHom.comp_apply, chartHom_awayFrac]
  exact (DFunLike.congr_fun h3 a).symm

lemma chart_powLine (i : Two.{u}) : chart k i ≫ powLine k n =
    Spec.map (CommRingCat.ofHom (Polynomial.expand k n : Polynomial k →+* Polynomial k)) ≫ chart k i := by
  rw [chart, Category.assoc, powLine, Proj.awayι_powMap (LGr.{u} k) (LGr.{u} k) X
    (X_mem_grading (R := k)) (iSup_basicOpen_X Two.{u} k)
    (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) (powHom_mem k n) (exists_mem_pow k n)
    (X_mem_grading i) (powHom_X k n i), ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, chartHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

open ZariskiExample KummerAction

/-- Over a chart the map is the covering `k[t][x]/(xⁿ - t)`. -/
lemma isPullback_chart (i : Two.{u}) :
    IsPullback (cover (Polynomial k) n (Polynomial.X : Polynomial k))
      (Spec.map (CommRingCat.ofHom (kummerLineEquiv k n).symm.toRingHom) ≫ chart k i)
      (chart k i) (powLine k n) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (kummerLineEquiv k n).symm.toRingHom)) := by
    have : IsIso (CommRingCat.ofHom (kummerLineEquiv k n).symm.toRingHom) :=
      inferInstanceAs (IsIso (kummerLineEquiv k n).symm.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · rw [Category.assoc, chart_powLine, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    congr 3
    refine RingHom.ext fun f ↦ ?_
    change (kummerLineEquiv k n).symm (Polynomial.expand k n f) = AdjoinRoot.of _ f
    rw [AlgEquiv.symm_apply_eq]
    exact (kummerLineHom_of f).symm
  · rw [Scheme.Hom.opensRange_comp_of_isIso, opensRange_chart, powLine_preimage]

instance : IsProper (powLine k n) := by
  have : IsProper (powLine k n ≫ Proj.toSpecBase (LGr.{u} k)) := by
    rw [powLine_toSpecBase]
    change IsProper (IndexedProjectiveSpace.projToSpec Two.{u} k)
    rw [← IndexedProjectiveSpace.isoProj_hom_over]
    infer_instance
  exact IsProper.of_comp _ (Proj.toSpecBase (LGr.{u} k))

/-- A property that is local on the target holds for the map if it holds for `k[t][x]/(xⁿ - t)`. -/
lemma of_cover (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : P (cover (Polynomial k) n (Polynomial.X : Polynomial k))) : P (powLine k n) := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := P) (chartCover k)).mpr fun i : Two.{u} ↦ ?_
  have e := (isPullback_chart k n i).flip.isoPullback_hom_snd
  have : pullback.snd (powLine k n) (chart k i) =
      (isPullback_chart k n i).flip.isoPullback.inv ≫ cover (Polynomial k) n Polynomial.X := by
    rw [Iso.eq_inv_comp, e]
  change P (pullback.snd (powLine k n) (chart k i))
  rw [this]
  exact (MorphismProperty.cancel_left_of_respectsIso P _ _).mpr h

instance : IsFinite (powLine k n) := of_cover k n @IsFinite inferInstance

instance : Flat (powLine k n) := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
  exact of_cover k n @Flat inferInstance

instance : Surjective (powLine k n) := of_cover k n @Surjective inferInstance

instance : Smooth (Proj.toSpecBase (LGr.{u} k)) := by
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (chartCover k)).mpr fun i : Two.{u} ↦ ?_
  change Smooth (chart k i ≫ Proj.toSpecBase (LGr.{u} k))
  rw [chart, Category.assoc, Proj.awayι_toSpecBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h1 : (chartHom k i).comp (algebraMap k (ChartRing k i)) = algebraMap k (Polynomial k) := by
    refine RingHom.ext fun r ↦ ?_
    rw [RingHom.comp_apply, Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading i), chartHom_awayFrac,
      AlgHom.commutes]
  rw [h1]
  have h₀ : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr h₀)

end ChartMap

section Points

variable {k n} {K : Type u} [Field K]

/-- A point of the line, and its coordinates. -/
lemma exists_coordinates (p : Spec (.of K) ⟶ line.{u} k) {i : Two.{u}}
    (hi : p default ∈ Proj.basicOpen (LGr.{u} k) (X i)) :
    ∃ (Φ : MvPolynomial Two.{u} k →+* K) (h1 : Φ (X i) = 1),
      p = Proj.fieldPoint (LGr.{u} k) Φ (X_mem_grading i) (Proj.isUnit_of_eq_one' h1) :=
  Proj.exists_eq_fieldPoint (LGr.{u} k) p (X_mem_grading i) hi

section Map

variable [NeZero n]

/-- The image of a point under the map. -/
lemma fieldPoint_powLine (Φ : MvPolynomial Two.{u} k →+* K) {i : Two.{u}} (h1 : Φ (X i) = 1) :
    Proj.fieldPoint (LGr.{u} k) Φ (X_mem_grading i) (Proj.isUnit_of_eq_one' h1) ≫ powLine k n =
      Proj.fieldPoint (LGr.{u} k)
        (Φ.comp (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k)) (X_mem_grading i)
        (Proj.isUnit_of_eq_one' (by
          change Φ (powHom k n (X i)) = 1
          rw [powHom_X, map_pow, h1, one_pow])) :=
  Proj.fieldPoint_powMap (LGr.{u} k) (LGr.{u} k) X (X_mem_grading (R := k)) (iSup_basicOpen_X Two.{u} k)
    (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) (powHom_mem k n) (exists_mem_pow k n)
    (X_mem_grading i) (powHom_X k n i) Φ h1

/-- The map is étale off `0` and `∞`. -/
lemma etale_pullback_snd_powLine (hn : (n : K) ≠ 0) (t : Spec (.of K) ⟶ line.{u} k)
    (h₀ : t default ∈ Proj.basicOpen (LGr.{u} k) (X vs))
    (h₁ : t default ∈ Proj.basicOpen (LGr.{u} k) (X vt)) : Etale (pullback.snd (powLine k n) t) := by
  have hrange : Set.range t ⊆ Set.range (chart k vs) := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    have : t default ∈ (chart k vs).opensRange := by rwa [opensRange_chart]
    exact this
  obtain ⟨τ, hτ⟩ := Spec.map_surjective (IsOpenImmersion.lift (chart k vs) t hrange)
  have ht : t = Spec.map τ ≫ chart k vs := by rw [hτ, IsOpenImmersion.lift_fac]
  have hτX : τ.hom Polynomial.X ≠ 0 := by
    obtain ⟨Φ, h1, hΦ⟩ := exists_coordinates t h₀
    have h2 := (Proj.mem_basicOpen_fieldPoint (LGr.{u} k) Φ (X_mem_grading vs) _ h1 (X_mem_grading vt)
      one_pos).mp (by rw [← hΦ]; exact h₁)
    have h3 : τ.hom.comp (chartHom k vs) = HomogeneousLocalization.awayLift Φ
        (Proj.isUnit_of_eq_one' h1) := by
      rw [ht, chart, Proj.fieldPoint, ← Category.assoc, cancel_mono, ← Spec.map_comp] at hΦ
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hΦ)
    have h4 := RingHom.congr_fun h3 (HomogeneousLocalization.awayFrac (LGr.{u} k) (X_mem_grading vs)
      (X vt) (X_mem_grading vt))
    rw [RingHom.comp_apply, chartHom_awayFrac, dehom_X, ite_eq_right (by simp),
      Proj.awayLift_awayFrac_of_eq_one (LGr.{u} k) (X_mem_grading vs) Φ _ h1] at h4
    rwa [h4]
  have hE := KummerAction.etale_pullback_snd n (Polynomial.X : Polynomial k) hn τ.hom hτX
  have hsq := (isPullback_chart k n vs).flip
  have h5 : IsPullback (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (ZariskiExample.kummerLineEquiv k n).symm.toRingHom)
      ≫ chart k vs) (pullback.snd (KummerAction.cover (Polynomial k) n (Polynomial.X : Polynomial k))
      (Spec.map (CommRingCat.ofHom τ.hom))) (powLine k n) t := by
    have := (IsPullback.of_hasPullback (KummerAction.cover (Polynomial k) n (Polynomial.X : Polynomial k))
      (Spec.map (CommRingCat.ofHom τ.hom))).paste_horiz hsq
    rw [ht]
    exact this
  rw [← h5.isoPullback_inv_snd]
  infer_instance

end Map

section Action

/-- The substitution `s ↦ s`, `t ↦ c t`. -/
def scaleHom (c : k) : MvPolynomial Two.{u} k →ₐ[k] MvPolynomial Two.{u} k :=
  aeval fun j ↦ C (if j = vt then c else 1) * X j

lemma scaleHom_X (c : k) (j : Two.{u}) : scaleHom c (X j) = C (if j = vt then c else 1) * X j :=
  aeval_X _ _

lemma scaleHom_vs (c : k) : scaleHom c (X vs) = X vs := by
  rw [scaleHom_X, ite_eq_right (by simp), C_1, one_mul]

lemma scaleHom_vt (c : k) : scaleHom c (X vt) = C c * X vt := by
  rw [scaleHom_X, ite_eq_left rfl]

/-- The substitution as a graded homomorphism. -/
def scaleGraded (c : k) : LGr.{u} k →+*ᵍ LGr.{u} k where
  toRingHom := (scaleHom c).toRingHom
  map_mem := by
    intro i P hP
    refine mem_grading.mpr ?_
    have h := (mem_grading.mp hP).aeval (fun j : Two.{u} ↦ C (if j = vt then c else 1) * X j) (n := 1)
      fun j ↦ (isHomogeneous_X k j).C_mul _
    rwa [one_mul] at h

lemma scaleHom_mul (c d : k) : scaleHom.{u} (c * d) = (scaleHom c).comp (scaleHom d) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, scaleHom_X, scaleHom_X, map_mul, scaleHom_X, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq]
  split_ifs
  · rw [C_mul]; ring
  · rw [C_1, one_mul, one_mul]

lemma scaleHom_one : scaleHom.{u} (1 : k) = AlgHom.id k _ := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [scaleHom_X, ite_self, C_1, one_mul, AlgHom.id_apply]

lemma irrelevant_le {c : k} (hc : c ≠ 0) : HomogeneousIdeal.irrelevant (LGr.{u} k) ≤
    (HomogeneousIdeal.irrelevant (LGr.{u} k)).map (scaleGraded c) := by
  refine Proj.irrelevant_le_map_of_surjective _ fun x ↦ ⟨scaleHom c⁻¹ x, ?_⟩
  change scaleHom c (scaleHom c⁻¹ x) = x
  rw [← AlgHom.comp_apply, ← scaleHom_mul, mul_inv_cancel₀ hc, scaleHom_one, AlgHom.id_apply]

/-- The action of `μ_n(k)` on the line: `(s : t) ↦ (s : ζ t)`. -/
def act (n : ℕ) (ζ : rootsOfUnity n k) : line.{u} k ⟶ line.{u} k :=
  Proj.map (scaleGraded ((ζ : kˣ) : k)) (irrelevant_le (ζ : kˣ).ne_zero)

theorem isRightAction_act : IsRightAction (act (k := k) n) where
  map_one := by
    rw [act, ← Proj.map_id]
    refine Proj.map_congr' (GradedRingHom.ext fun x ↦ ?_) _ _
    exact DFunLike.congr_fun scaleHom_one x
  map_mul ζ η := by
    rw [act, act, act, ← Proj.map_comp]
    refine Proj.map_congr' (GradedRingHom.ext fun x ↦ ?_) _ _
    exact DFunLike.congr_fun (scaleHom_mul ((ζ : kˣ) : k) ((η : kˣ) : k)) x

lemma fieldPoint_congr (Φ : MvPolynomial Two.{u} k →+* K) {r r' : MvPolynomial Two.{u} k} (h : r = r')
    (hr : r ∈ LGr.{u} k 1) (hr' : r' ∈ LGr.{u} k 1) (hu : IsUnit (Φ r)) (hu' : IsUnit (Φ r')) :
    Proj.fieldPoint (LGr.{u} k) Φ hr hu = Proj.fieldPoint (LGr.{u} k) Φ hr' hu' := by
  subst h
  rfl

/-- The image of a point with `s ≠ 0` under the action. -/
lemma fieldPoint_act (Φ : MvPolynomial Two.{u} k →+* K) (ζ : rootsOfUnity n k) (hu : IsUnit (Φ (X vs)))
    (hu' : IsUnit ((Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom) (X vs))) :
    Proj.fieldPoint (LGr.{u} k) Φ (X_mem_grading vs) hu ≫ act n ζ =
      Proj.fieldPoint (LGr.{u} k) (Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom) (X_mem_grading vs) hu' := by
  have h := Proj.fieldPoint_map (LGr.{u} k) (LGr.{u} k) (scaleGraded ((ζ : kˣ) : k))
    (irrelevant_le (ζ : kˣ).ne_zero) Φ (X_mem_grading vs) hu'
  refine Eq.trans (congrArg (· ≫ act n ζ) (fieldPoint_congr Φ ?_ _ _ _ _)) h
  exact (scaleHom_vs _).symm

lemma fieldPoint_act' (Φ : MvPolynomial Two.{u} k →+* K) (ζ : rootsOfUnity n k) (h1 : Φ (X vs) = 1) :
    ∃ h1' : (Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom) (X vs) = 1,
      Proj.fieldPoint (LGr.{u} k) Φ (X_mem_grading vs) (Proj.isUnit_of_eq_one' h1) ≫ act n ζ =
        Proj.fieldPoint (LGr.{u} k) (Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom) (X_mem_grading vs)
          (Proj.isUnit_of_eq_one' h1') := by
  have h1' : (Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom) (X vs) = 1 := by
    change Φ (scaleHom _ (X vs)) = 1
    rw [scaleHom_vs, h1]
  exact ⟨h1', fieldPoint_act Φ ζ _ _⟩

/-- The action is free off `0` and `∞`. -/
lemma eq_one_of_comp_act_eq (p : Spec (.of K) ⟶ line.{u} k)
    (h₀ : p default ∈ Proj.basicOpen (LGr.{u} k) (X vs))
    (h₁ : p default ∈ Proj.basicOpen (LGr.{u} k) (X vt)) (ζ : rootsOfUnity n k) (h : p ≫ act n ζ = p) :
    ζ = 1 := by
  obtain ⟨Φ, h1, rfl⟩ := exists_coordinates p h₀
  have h2 := (Proj.mem_basicOpen_fieldPoint (LGr.{u} k) Φ (X_mem_grading vs) _ h1 (X_mem_grading vt)
    one_pos).mp h₁
  obtain ⟨h1', e⟩ := fieldPoint_act' Φ ζ h1
  have e' := Proj.fieldPoint_injective (LGr.{u} k) (X_mem_grading vs) h1' h1 _ _ (e.symm.trans h)
  have e'' : Φ (scaleHom ((ζ : kˣ) : k) (X vt)) = Φ (X vt) := RingHom.congr_fun e' (X vt)
  rw [scaleHom_vt, map_mul] at e''
  have e3 : (Φ.comp C) ((ζ : kˣ) : k) = (Φ.comp C) 1 := by
    rw [map_one]
    exact mul_right_cancel₀ h2 (e''.trans (one_mul _).symm)
  exact Subtype.ext (Units.ext ((Φ.comp C).injective e3))

lemma powHom_comp_scaleHom (ζ : rootsOfUnity n k) :
    (scaleHom ((ζ : kˣ) : k)).comp (powHom k n) = powHom.{u} k n := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, powHom_X, map_pow, scaleHom_X, mul_pow, ← C_pow]
  split_ifs
  · rw [KummerAction.val_pow_eq_one, C_1, one_mul]
  · rw [one_pow, C_1, one_mul]

@[reassoc]
lemma act_toSpecBase (ζ : rootsOfUnity n k) :
    act n ζ ≫ Proj.toSpecBase (LGr.{u} k) = Proj.toSpecBase (LGr.{u} k) := by
  have h := Proj.map_toSpecBase (RingHom.id k) (scaleGraded.{u} ((ζ : kˣ) : k))
    (fun r ↦ (scaleHom ((ζ : kˣ) : k)).commutes r) (irrelevant_le (ζ : kˣ).ne_zero)
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] at h
  exact h

variable (k) in
/-- The line is integral. -/
instance isIntegral_line : IsIntegral (line.{u} k) :=
  Proj.isIntegral_of_isDomain (X_mem_grading vs) one_pos (X_ne_zero vs)

variable (k) in
instance isSeparated_toSpecBase : IsSeparated (Proj.toSpecBase (LGr.{u} k)) := by
  change IsSeparated (IndexedProjectiveSpace.projToSpec Two.{u} k)
  rw [← IndexedProjectiveSpace.isoProj_hom_over]
  infer_instance

variable [NeZero n]

/-- The map is invariant. -/
lemma act_powLine (ζ : rootsOfUnity n k) : act n ζ ≫ powLine k n = powLine k n := by
  let η : line.{u} k := genericPoint (line.{u} k)
  let p : Spec (.of ((line.{u} k).residueField η)) ⟶ line.{u} k := (line.{u} k).fromSpecResidueField η
  have hp : p default = η := Scheme.fromSpecResidueField_apply _ _
  have hdom : IsDominant p := by
    refine ⟨dense_iff_closure_eq.mpr ?_⟩
    rw [Set.eq_univ_iff_forall]
    intro x
    have hx : x ∈ closure {η} := (genericPoint_spec (line.{u} k)).specializes trivial |>.mem_closure
    refine closure_mono ?_ hx
    rintro _ rfl
    exact ⟨default, hp⟩
  have hs : p default ∈ Proj.basicOpen (LGr.{u} k) (X vs) := by
    rw [hp, ← opensRange_chart]
    refine ((genericPoint_spec (line.{u} k)).mem_open_set_iff (chart k vs).opensRange.2).mpr ?_
    obtain ⟨x⟩ : Nonempty (Spec (.of (Polynomial k))) := inferInstance
    exact ⟨chart k vs x, trivial, x, rfl⟩
  refine ext_of_isDominant_of_isSeparated (Proj.toSpecBase (LGr.{u} k)) ?_ p ?_
  · rw [Category.assoc, powLine_toSpecBase, act_toSpecBase]
  · obtain ⟨Φ, h1, hΦ⟩ := exists_coordinates p hs
    obtain ⟨h1', e⟩ := fieldPoint_act' Φ ζ h1
    rw [hΦ, reassoc_of% e, fieldPoint_powLine _ h1', fieldPoint_powLine Φ h1]
    have hEq : (Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom).comp
        (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) =
        Φ.comp (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) :=
      RingHom.ext fun x ↦ congrArg Φ (DFunLike.congr_fun (powHom_comp_scaleHom ζ) x)
    simp only [hEq]

/-- The group permutes the points of each fibre transitively. -/
theorem exists_comp_act_eq [IsSepClosed k] [NeZero (n : k)] (p q : Spec (.of K) ⟶ line.{u} k)
    (h : p ≫ powLine k n = q ≫ powLine k n) : ∃ ζ : rootsOfUnity n k, p ≫ act n ζ = q := by
  have hpq (i : Two.{u}) : p default ∈ Proj.basicOpen (LGr.{u} k) (X i) ↔
      q default ∈ Proj.basicOpen (LGr.{u} k) (X i) := by
    rw [← powLine_preimage k n i]
    change (p ≫ powLine k n) default ∈ Proj.basicOpen (LGr.{u} k) (X i) ↔
      (q ≫ powLine k n) default ∈ Proj.basicOpen (LGr.{u} k) (X i)
    rw [h]
  -- the coordinates of two points with the same image
  have key (i : Two.{u}) (hi : p default ∈ Proj.basicOpen (LGr.{u} k) (X i)) :
      ∃ (Φ Ψ : MvPolynomial Two.{u} k →+* K) (h1 : Φ (X i) = 1) (h2 : Ψ (X i) = 1),
        p = Proj.fieldPoint (LGr.{u} k) Φ (X_mem_grading i) (Proj.isUnit_of_eq_one' h1) ∧
        q = Proj.fieldPoint (LGr.{u} k) Ψ (X_mem_grading i) (Proj.isUnit_of_eq_one' h2) ∧
        (∀ r, Φ (C r) = Ψ (C r)) ∧ ∀ j, Φ (X j) ^ n = Ψ (X j) ^ n := by
    obtain ⟨Φ, h1, hΦ⟩ := exists_coordinates p hi
    obtain ⟨Ψ, h2, hΨ⟩ := exists_coordinates q ((hpq i).mp hi)
    rw [hΦ, hΨ, fieldPoint_powLine Φ h1, fieldPoint_powLine Ψ h2] at h
    have e := Proj.fieldPoint_injective (LGr.{u} k) (X_mem_grading i)
      (by change Φ (powHom k n (X i)) = 1; rw [powHom_X, map_pow, h1, one_pow])
      (by change Ψ (powHom k n (X i)) = 1; rw [powHom_X, map_pow, h2, one_pow]) _ _ h
    refine ⟨Φ, Ψ, h1, h2, hΦ, hΨ, fun r ↦ ?_, fun j ↦ ?_⟩
    · have e1 : Φ (powHom k n (C r)) = Ψ (powHom k n (C r)) := RingHom.congr_fun e (C r)
      rwa [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq] at e1
    · have e1 : Φ (powHom k n (X j)) = Ψ (powHom k n (X j)) := RingHom.congr_fun e (X j)
      rwa [powHom_X, map_pow, map_pow] at e1
  have hn0 : n ≠ 0 := NeZero.ne n
  by_cases hs : p default ∈ Proj.basicOpen (LGr.{u} k) (X vs)
  · obtain ⟨Φ, Ψ, h1, h2, hΦ, hΨ, hC, hX⟩ := key vs hs
    obtain ⟨ζ, hζ⟩ : ∃ ζ : rootsOfUnity n k, Φ (C ((ζ : kˣ) : k)) * Φ (X vt) = Ψ (X vt) := by
      by_cases h0 : Φ (X vt) = 0
      · refine ⟨1, ?_⟩
        have := hX vt
        rw [h0, zero_pow hn0, eq_comm, pow_eq_zero_iff hn0] at this
        rw [h0, this, mul_zero]
      · obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
        have hprim : IsPrimitiveRoot ((Φ.comp C) ζ₀) n :=
          hζ₀.map_of_injective (Φ.comp C).injective
        have h3 : (Ψ (X vt) / Φ (X vt)) ^ n = 1 := by
          rw [div_pow, ← hX, div_self (pow_ne_zero n h0)]
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one h3
        have hu : ζ₀ ^ i ≠ 0 := pow_ne_zero i (hζ₀.ne_zero hn0)
        refine ⟨⟨Units.mk0 (ζ₀ ^ i) hu, (mem_rootsOfUnity n _).mpr (Units.ext ?_)⟩, ?_⟩
        · rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one,
            one_pow, Units.val_one]
        · rw [Units.val_mk0]
          have hi' : Φ (C (ζ₀ ^ i)) = Ψ (X vt) / Φ (X vt) := by
            rw [← hi, map_pow, map_pow, RingHom.comp_apply]
          rw [hi', div_mul_cancel₀ _ h0]
    refine ⟨ζ, ?_⟩
    obtain ⟨h1', e⟩ := fieldPoint_act' Φ ζ h1
    rw [hΦ, e, hΨ]
    have hEq : Φ.comp (scaleHom ((ζ : kˣ) : k)).toRingHom = Ψ := by
      refine ringHom_ext_two k (fun r ↦ ?_) (h1'.trans h2.symm) ?_
      · change Φ (scaleHom _ (C r)) = _
        rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, hC]
      · change Φ (scaleHom _ (X vt)) = _
        rw [scaleHom_vt, map_mul, hζ]
    subst hEq
    rfl
  · have ht : p default ∈ Proj.basicOpen (LGr.{u} k) (X vt) := by
      obtain ⟨i, hi⟩ := exists_mem_basicOpen k (p default)
      revert hi
      exact forall_two (P := fun i ↦ p default ∈ Proj.basicOpen (LGr.{u} k) (X i) → _)
        (fun hi ↦ (hs hi).elim) id i
    obtain ⟨Φ, Ψ, h1, h2, hΦ, hΨ, hC, hX⟩ := key vt ht
    refine ⟨1, ?_⟩
    rw [isRightAction_act.map_one, Category.comp_id, hΦ, hΨ]
    have hEq : Φ = Ψ := by
      refine ringHom_ext_two k hC ?_ (h1.trans h2.symm)
      have hs' : q default ∉ Proj.basicOpen (LGr.{u} k) (X vs) := fun h' ↦ hs ((hpq vs).mpr h')
      rw [hΦ, Proj.mem_basicOpen_fieldPoint (LGr.{u} k) Φ (X_mem_grading vt) _ h1 (X_mem_grading vs)
        one_pos, not_not] at hs
      rw [hΨ, Proj.mem_basicOpen_fieldPoint (LGr.{u} k) Ψ (X_mem_grading vt) _ h2 (X_mem_grading vs)
        one_pos, not_not] at hs'
      rw [hs, hs']
    subst hEq
    rfl

end Action

section Zero

variable (k) in
/-- The coordinates `(1, 0)`. -/
def zeroHom : MvPolynomial Two.{u} k →ₐ[k] k := aeval fun j ↦ if j = vt then 0 else 1

lemma zeroHom_vs : (zeroHom k : MvPolynomial Two.{u} k →+* k) (X vs) = 1 :=
  (aeval_X _ _).trans (ite_eq_right (by simp))

lemma zeroHom_vt : (zeroHom k : MvPolynomial Two.{u} k →+* k) (X vt) = 0 :=
  (aeval_X _ _).trans (ite_eq_left rfl)

variable (k) in
/-- The point `0` of the line. -/
def zero : Spec (.of k) ⟶ line.{u} k :=
  Proj.fieldPoint (LGr.{u} k) (zeroHom k : MvPolynomial Two.{u} k →+* k) (X_mem_grading vs)
    (Proj.isUnit_of_eq_one' zeroHom_vs)

variable (k) in
lemma zero_toSpecBase : zero.{u} k ≫ Proj.toSpecBase (LGr.{u} k) = 𝟙 _ := by
  rw [zero, Proj.fieldPoint, Category.assoc, Proj.awayι_toSpecBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have h : (HomogeneousLocalization.awayLift (zeroHom k : MvPolynomial Two.{u} k →+* k)
      (Proj.isUnit_of_eq_one' zeroHom_vs)).comp (algebraMap k (ChartRing k vs)) = RingHom.id k := by
    refine RingHom.ext fun r ↦ ?_
    rw [RingHom.comp_apply, Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading vs),
      Proj.awayLift_awayFrac_of_eq_one (LGr.{u} k) (X_mem_grading vs) _ _ zeroHom_vs]
    exact (zeroHom k).commutes r
  rw [h]
  exact Spec.map_id _

/-- The point `0` is fixed. -/
lemma zero_act (ζ : rootsOfUnity n k) : zero k ≫ act n ζ = zero k := by
  obtain ⟨h1', e⟩ := fieldPoint_act' (zeroHom k : MvPolynomial Two.{u} k →+* k) ζ zeroHom_vs
  rw [zero, e]
  have hEq : (zeroHom k : MvPolynomial Two.{u} k →+* k).comp (scaleHom ((ζ : kˣ) : k)).toRingHom =
      (zeroHom k : MvPolynomial Two.{u} k →+* k) := by
    have h : (zeroHom k).comp (scaleHom ((ζ : kˣ) : k)) = zeroHom.{u} k := by
      refine MvPolynomial.algHom_ext (forall_two ?_ ?_)
      · rw [AlgHom.comp_apply, scaleHom_vs]
      · rw [AlgHom.comp_apply, scaleHom_vt, map_mul]
        have h0 : zeroHom k (X vt) = 0 := zeroHom_vt
        rw [h0, mul_zero]
    exact congrArg AlgHom.toRingHom h
  simp only [hEq]

/-- The map sends `0` to `0`. -/
lemma zero_powLine [NeZero n] : zero k ≫ powLine k n = zero k := by
  rw [zero, fieldPoint_powLine _ zeroHom_vs]
  have hEq : (zeroHom k : MvPolynomial Two.{u} k →+* k).comp
      (powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) =
      (zeroHom k : MvPolynomial Two.{u} k →+* k) := by
    have h : (zeroHom k).comp (powHom k n) = zeroHom.{u} k := by
      refine MvPolynomial.algHom_ext (forall_two ?_ ?_)
      · rw [AlgHom.comp_apply, powHom_X, map_pow]
        have h0 : zeroHom k (X vs) = 1 := zeroHom_vs
        rw [h0, one_pow]
      · rw [AlgHom.comp_apply, powHom_X, map_pow]
        have h0 : zeroHom k (X vt) = 0 := zeroHom_vt
        rw [h0, zero_pow (NeZero.ne n)]
    exact congrArg AlgHom.toRingHom h
  simp only [hEq]

end Zero

end Points

end SGA.SGA1.ExposeXI.LinePower
