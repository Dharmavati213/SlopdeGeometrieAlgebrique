/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfaceNearMap
import SGA.Foundations.Projective.ProjPartialMap

/-!
# Serre's surface: the map `f` away from `a` (SGA 1, XI.3)

On the Fermat surface `F : xⁿ + yⁿ + zⁿ + tⁿ = 0`, the pencil `(x : y)` is a morphism on the
open set `x ≠ 0 or y ≠ 0`, the complement of the base locus `x = y = 0`. Followed by
`(s : t) ↦ (sⁿ : tⁿ)`, it is the map `(xⁿ : yⁿ)`, which is invariant under `μ_n(k)`. So it passes
down to the quotient `V = F/μ_n`, on the complement of the point `a` (the image of the base locus).

* `offOpen`: the open set `x ≠ 0 or y ≠ 0` of `F`.
* `offMap`: the map `(xⁿ : yⁿ)` from `offOpen` to `ℙ¹_k`.
* `exists_offMap`: the map `V − {a} ⟶ ℙ¹_k` it induces.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open IndexedProjectiveSpace (mem_grading X_mem_grading)

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

open FermatHypersurface ExposeV
open CuspidalCubic (Two LGr line)

section FixedChart

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜]

/-- If a graded endomorphism `f` fixes `s` of degree `1`, then `Proj f` maps the chart `D₊(s)` to
itself, by the ring map `a / sᵈ ↦ f a / sᵈ`. -/
lemma awayι_comp_map_of_fixed (f : 𝒜 →+*ᵍ 𝒜)
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {s : A}
    (hs : s ∈ 𝒜 1) (hfs : f s = s) :
    Proj.awayι 𝒜 s hs one_pos ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (awayLift ((Proj.dehomAway 𝒜 hs).comp f.toRingHom)
        (Proj.isUnit_of_eq_one' (show Proj.dehomAway 𝒜 hs (f s) = 1 from
          (congrArg (Proj.dehomAway 𝒜 hs) hfs).trans (Proj.dehomAway_self 𝒜 hs))))) ≫
        Proj.awayι 𝒜 s hs one_pos := by
  have key : ∀ (t : A) (ht : t ∈ 𝒜 1) (e : f s = t),
      Proj.awayι 𝒜 t ht one_pos ≫ Proj.map f hf =
        Spec.map (CommRingCat.ofHom (awayLift ((Proj.dehomAway 𝒜 ht).comp f.toRingHom)
          (Proj.isUnit_of_eq_one' (show Proj.dehomAway 𝒜 ht (f s) = 1 from
            (congrArg (Proj.dehomAway 𝒜 ht) e).trans (Proj.dehomAway_self 𝒜 ht))))) ≫
          Proj.awayι 𝒜 s hs one_pos := by
    rintro t ht rfl
    rw [Proj.awayι_comp_map _ _ one_pos s hs]
    congr 3
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨d, a, ha, rfl⟩ := awayFrac_surjective 𝒜 hs z
    rw [awayMap_awayFrac, Proj.awayLift_awayFrac_of_eq_one 𝒜 hs
      ((Proj.dehomAway 𝒜 ht).comp f.toRingHom) _ (Proj.dehomAway_self 𝒜 ht) ha,
      RingHom.comp_apply, Proj.dehomAway_apply 𝒜 ht (f.map_mem ha)]
    rfl
  exact key s hs hfs

end FixedChart

section Off

variable (k : Type u) [Field k] (n : ℕ)

/-- The coordinate of `F` for each coordinate of the line: `s ↦ x`, `t ↦ y`. -/
def offVar (i : Two.{u}) : Var.{u} 4 := ![vx, vy] i.down

/-- The graded map `k[s, t] ⟶ k[x, y, z, t]/(xⁿ + yⁿ + zⁿ + tⁿ)`, `s ↦ x`, `t ↦ y`. -/
def offGraded : LGr.{u} k →+*ᵍ Gr k 4 n where
  toRingHom := (aeval fun i : Two.{u} ↦ coord (k := k) (n := n) (offVar i)).toRingHom
  map_mem := fun hP ↦ ProjHypersurface.aeval_mem_of_isHomogeneous (Gr k 4 n) _
    (fun _ ↦ coord_mem _) (mem_grading.mp hP)

lemma offGraded_X (i : Two.{u}) : offGraded k n (X i) = coord (offVar i) := aeval_X _ _

/-- The open set `x ≠ 0 or y ≠ 0` of the Fermat surface. -/
abbrev offOpen : (hypersurface k 4 n).Opens := Proj.supBasicOpen (offGraded k n) X

/-- The chart `x ≠ 0` of `offOpen`. -/
abbrev offChart : Spec (.of (Away (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)))) ⟶
    (offOpen k n).toScheme :=
  Proj.awayιLift (offGraded k n) X (X_mem_grading (R := k)) (fun _ ↦ one_pos) CuspidalCubic.vs

variable [NeZero n]

/-- The map `(xⁿ : yⁿ)` from `x ≠ 0 or y ≠ 0` to `ℙ¹_k`: the pencil `(x : y)`, then
`(s : t) ↦ (sⁿ : tⁿ)`. -/
def offMap : (offOpen k n).toScheme ⟶ line.{u} k :=
  Proj.mapOfFamily (offGraded k n) X (X_mem_grading (R := k)) (fun _ ↦ one_pos) ≫
    LinePower.powLine k n

variable {k n}

omit [NeZero n] in
lemma mem_offOpen_iff (p : hypersurface k 4 n) : p ∈ offOpen k n ↔ p ∉ baseLocus k n := by
  rw [Proj.mem_supBasicOpen_iff]
  simp only [offGraded_X, Proj.mem_basicOpen, baseLocus, Set.mem_ofPred_eq, not_and_or]
  constructor
  · rintro ⟨⟨i⟩, hi⟩
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  · rintro (h | h)
    exacts [⟨CuspidalCubic.vs, h⟩, ⟨CuspidalCubic.vt, h⟩]

omit [NeZero n] in
/-- The group fixes `x`. -/
lemma scale_offGraded_vs (ζ : _root_.rootsOfUnity n k) :
    scaleGraded (root_pow ζ) (offGraded k n (X CuspidalCubic.vs)) =
      offGraded k n (X CuspidalCubic.vs) := by
  change scaleCoord (root_pow ζ) (offGraded k n (X CuspidalCubic.vs)) = _
  rw [offGraded_X]
  change scaleCoord (root_pow ζ) (coord vx) = coord vx
  rw [scaleCoord_coord]
  simp

/-- The group fixes `x`, so it maps the chart `x ≠ 0` to itself. -/
lemma awayι_comp_act (ζ : _root_.rootsOfUnity n k) :
    Proj.awayι (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs))
        ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs)) one_pos ≫ act k 4 n ζ =
      Spec.map (CommRingCat.ofHom (awayLift ((Proj.dehomAway (Gr k 4 n)
        ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))).comp
          (scaleGraded (root_pow ζ)).toRingHom)
        (Proj.isUnit_of_eq_one' ((congrArg (Proj.dehomAway (Gr k 4 n)
          ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))) (scale_offGraded_vs ζ)).trans
            (Proj.dehomAway_self _ _))))) ≫
        Proj.awayι (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs))
          ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs)) one_pos :=
  awayι_comp_map_of_fixed _ _ _ (scale_offGraded_vs ζ)

lemma awayFrac_eq_of_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {r : A} (hr : r ∈ 𝒜 1) {d : ℕ} {s s' : A}
    (h : s = s') (hs : s ∈ 𝒜 d) (hs' : s' ∈ 𝒜 d) : awayFrac 𝒜 hr s hs = awayFrac 𝒜 hr s' hs' := by
  subst h
  rfl

omit [NeZero n] in
/-- The group fixes `xⁿ` and `yⁿ`. -/
lemma scale_offGraded_powHom (ζ : _root_.rootsOfUnity n k) (b : MvPolynomial Two.{u} k) :
    scaleGraded (root_pow ζ) (offGraded k n (LinePower.powHom k n b)) =
      offGraded k n (LinePower.powHom k n b) := by
  have h : (scaleCoord (root_pow ζ)).comp
      ((aeval fun i : Two.{u} ↦ coord (k := k) (n := n) (offVar i)).comp (LinePower.powHom k n)) =
      (aeval fun i : Two.{u} ↦ coord (k := k) (n := n) (offVar i)).comp (LinePower.powHom k n) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, LinePower.powHom_X, map_pow, aeval_X, scaleCoord_coord]
    rw [mul_pow, pow_right_comm, ← map_pow, root_pow, map_one, one_pow, one_mul]
  exact DFunLike.congr_fun h b

/-- The ring map of `act ζ` on the chart `x ≠ 0`. -/
abbrev actChartRing (ζ : _root_.rootsOfUnity n k) :
    Away (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)) →+*
      Away (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)) :=
  awayLift ((Proj.dehomAway (Gr k 4 n)
    ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))).comp
      (scaleGraded (root_pow ζ)).toRingHom)
    (Proj.isUnit_of_eq_one' ((congrArg (Proj.dehomAway (Gr k 4 n)
      ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))) (scale_offGraded_vs ζ)).trans
        (Proj.dehomAway_self _ _)))

omit [NeZero n] in
lemma actChartRing_awayFrac (ζ : _root_.rootsOfUnity n k) {d : ℕ} {c : Coord k 4 n}
    (hc : c ∈ Gr k 4 n d) :
    actChartRing ζ (awayFrac _ ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs)) c hc) =
      awayFrac _ ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))
        (scaleGraded (root_pow ζ) c) ((scaleGraded (root_pow ζ)).map_mem hc) := by
  rw [Proj.awayLift_awayFrac_of_eq_one _ _ ((Proj.dehomAway (Gr k 4 n)
      ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))).comp
        (scaleGraded (root_pow ζ)).toRingHom) _ ((congrArg (Proj.dehomAway (Gr k 4 n)
      ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))) (scale_offGraded_vs ζ)).trans
        (Proj.dehomAway_self _ _)) hc, RingHom.comp_apply,
    Proj.dehomAway_apply _ _ ((scaleGraded (root_pow ζ)).map_mem hc)]
  rfl

variable (k n) in
/-- The ring map of `(s : t) ↦ (sⁿ : tⁿ)` on the chart `s ≠ 0`. -/
abbrev powChartRing :
    Away (LGr.{u} k) (X CuspidalCubic.vs) →+* Away (LGr.{u} k) (X CuspidalCubic.vs) :=
  awayLift ((Proj.dehomAway (LGr.{u} k) (X_mem_grading CuspidalCubic.vs)).comp
    (LinePower.powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k))
    (Proj.isUnit_dehomAway _ X (X_mem_grading (R := k)) _ (i := CuspidalCubic.vs)
      (LinePower.powHom_X k n CuspidalCubic.vs))

omit [NeZero n] in
lemma powChartRing_awayFrac {d : ℕ} {b : MvPolynomial Two.{u} k} (hb : b ∈ LGr.{u} k d) :
    powChartRing k n (awayFrac _ (X_mem_grading CuspidalCubic.vs) b hb) =
      awayFrac _ (X_mem_grading CuspidalCubic.vs)
        ((LinePower.powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) b)
        (LinePower.powHom_mem k n d b hb) := by
  have h1 : ((Proj.dehomAway (LGr.{u} k) (X_mem_grading CuspidalCubic.vs)).comp
      (LinePower.powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k))
        (X CuspidalCubic.vs) = 1 := by
    rw [RingHom.comp_apply, RingHom.coe_coe, LinePower.powHom_X, map_pow, Proj.dehomAway_self,
      one_pow]
  rw [Proj.awayLift_awayFrac_of_eq_one _ _ _ _ h1 hb, RingHom.comp_apply,
    Proj.dehomAway_apply _ _ (LinePower.powHom_mem k n d b hb)]

lemma offChart_offMap : offChart k n ≫ offMap k n =
    Spec.map (CommRingCat.ofHom ((Away.map (offGraded k n) (X CuspidalCubic.vs)).comp
      (powChartRing k n))) ≫
      Proj.awayι (LGr.{u} k) (X CuspidalCubic.vs) (X_mem_grading CuspidalCubic.vs) one_pos := by
  rw [offMap, Proj.awayιLift_mapOfFamily_assoc, Proj.chartMap, Category.assoc, LinePower.powLine,
    Proj.awayι_powMap _ _ _ _ _
      (LinePower.powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k) _ _
      (i := CuspidalCubic.vs) (X_mem_grading CuspidalCubic.vs)
      (LinePower.powHom_X k n CuspidalCubic.vs), ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]

/-- **`(xⁿ : yⁿ)` is invariant, on the chart `x ≠ 0`.** If `h` is `act ζ` on `offOpen`, then
`offMap` and `h ≫ offMap` agree on the chart `x ≠ 0`. -/
lemma offChart_comp_offMap_of_act (ζ : _root_.rootsOfUnity n k)
    {h : (offOpen k n).toScheme ⟶ (offOpen k n).toScheme}
    (hh : h ≫ (offOpen k n).ι = (offOpen k n).ι ≫ act k 4 n ζ) :
    offChart k n ≫ h ≫ offMap k n = offChart k n ≫ offMap k n := by
  have h1 : offChart k n ≫ h = Spec.map (CommRingCat.ofHom (actChartRing ζ)) ≫ offChart k n := by
    rw [← cancel_mono (offOpen k n).ι, Category.assoc, hh, Category.assoc, Proj.awayιLift_ι,
      Proj.awayιLift_ι_assoc]
    exact awayι_comp_act ζ
  rw [reassoc_of% h1, offChart_offMap, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨d, b, hb, rfl⟩ := awayFrac_surjective (LGr.{u} k) (X_mem_grading CuspidalCubic.vs) z
  simp only [RingHom.comp_apply, powChartRing_awayFrac]
  rw [awayMap_awayFrac, actChartRing_awayFrac]
  exact awayFrac_eq_of_eq ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs))
    (scale_offGraded_powHom ζ b) _ _

end Off

section Descent

variable {k : Type u} [Field k] {n : ℕ}

/-- The generic point of the Fermat surface lies on `x ≠ 0`. -/
lemma exists_mem_basicOpen_vx [IsAlgClosed k] (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) :
    ∃ p : hypersurface k 4 n, p ∈ Proj.basicOpen (Gr k 4 n) (coord vx) := by
  have := isDomain_coord (k := k) (M := 4) (by norm_num) hn hnk
  have hX : coord (k := k) (n := n) vx ≠ 0 := coord_ne_zero hn vx
  refine ⟨⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, fun h ↦ hX ?_⟩, ?_⟩
  · have hirr : coord vx ∈ HomogeneousIdeal.irrelevant (Gr k 4 n) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (coord_mem vx) one_ne_zero]
    have := h hirr
    rwa [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
  · change coord vx ∉ (⊥ : HomogeneousIdeal (Gr k 4 n))
    intro h
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact hX h

variable {V : Scheme.{u}} {a : V} (ha : IsClosed ({a} : Set V))

/-- The open set `V − {a}`. -/
def offBase : V.Opens := ⟨{a}ᶜ, ha.isOpen_compl⟩

variable [NeZero n] {q : hypersurface k 4 n ⟶ V}

omit [NeZero n] in
lemma preimage_offBase (hqa : ∀ p, p ∈ baseLocus k n ↔ q p = a) :
    q ⁻¹ᵁ offBase ha = offOpen k n := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_offOpen_iff, hqa]
  exact Iff.rfl

variable [IsAlgClosed k] [NeZero (n : k)] (hTq : ∀ ζ, act k 4 n ζ ≫ q = q) [IsFinite q]
  (hsec : ∀ U, SectionsAreInvariant (act k 4 n) q hTq U)

include hsec in
/-- **XI.3, the map `f` away from `a`.** Let `k` be algebraically closed, `n ≥ 2` not zero in `k`,
and `q : F ⟶ V` a quotient of the Fermat surface by `μ_n(k)` (V.1.3: `q` finite and
`𝒪_V = (q_* 𝒪_F)^G`). Let `a` be the closed point of `V` whose fibre is the base locus `x = y = 0`
(`exists_point`). Then there is a morphism `g : V − {a} ⟶ ℙ¹_k` with `g ∘ q = (xⁿ : yⁿ)` on
`q⁻¹(V − {a}) = (x ≠ 0 or y ≠ 0)`.

SGA writes this map as the function `f = (x/y)ⁿ` of `k(V)`. -/
theorem exists_offMap (hn : 2 ≤ n) (hqa : ∀ p, p ∈ baseLocus k n ↔ q p = a) :
    ∃ g : (offBase ha).toScheme ⟶ line.{u} k,
      q ∣_ offBase ha ≫ g =
        (hypersurface k 4 n).homOfLE (preimage_offBase ha hqa).le ≫ offMap k n := by
  have hW := preimage_offBase ha hqa
  have hq := isQuotient_restrict hTq (isRightAction_act (k := k) (M := 4) (n := n))
    (fun U _ ↦ hsec U) (offBase ha)
  refine ⟨hq.desc _ fun ζ ↦ ?_, hq.fac _ _⟩
  have : IsIntegral (hypersurface k 4 n) := isIntegral_hypersurface (by norm_num) hn (NeZero.ne _)
  obtain ⟨p, hp⟩ := exists_mem_basicOpen_vx hn (NeZero.ne (n : k))
  let ι := offChart k n ≫ (hypersurface k 4 n).homOfLE hW.ge
  have hι : ι ≫ (q ⁻¹ᵁ offBase ha).ι = Proj.awayι (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs))
      ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs)) one_pos := by
    simp only [ι, Category.assoc, Scheme.homOfLE_ι, Proj.awayιLift_ι]
  have : IsDominant (Proj.awayι (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs))
      ((offGraded k n).map_mem (X_mem_grading CuspidalCubic.vs)) one_pos) := by
    refine ⟨(Scheme.Hom.isOpenEmbedding _).isOpen_range.dense ⟨p, ?_⟩⟩
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι, offGraded_X]
    exact hp
  have : IsDominant ι := by
    have : IsDominant (ι ≫ (q ⁻¹ᵁ offBase ha).ι) := by
      rw [hι]
      infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion ι (q ⁻¹ᵁ offBase ha).ι
  refine ext_of_isDominant ι ?_
  have e : (hypersurface k 4 n).homOfLE hW.ge ≫ (hypersurface k 4 n).homOfLE hW.le = 𝟙 _ := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]
  have h := offChart_comp_offMap_of_act ζ (h := (hypersurface k 4 n).homOfLE hW.ge ≫
    restrictAction hTq (offBase ha) ζ ≫ (hypersurface k 4 n).homOfLE hW.le) (by
      simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι,
        Scheme.homOfLE_ι_assoc])
  simp only [Category.assoc] at h
  simp only [ι, Category.assoc, h, reassoc_of% e]

end Descent

end SGA.SGA1.ExposeXI.SerreSurface
