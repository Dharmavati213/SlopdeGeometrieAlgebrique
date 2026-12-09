/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfaceGlue
import SGA.Foundations.Projective.Segre

/-!
# Serre's surface: the morphism `f : X₁ ⟶ ℙ¹` (SGA 1, XI.3)

Near the point `a` of Serre's surface `V`, the map `f` is the pencil `(u : v)` followed by
`(s : t) ↦ (sⁿ : e tⁿ)` (`SerreSurfaceNearMap`); away from `a` it is the map `g` with
`g ∘ q = (xⁿ : yⁿ)` (`SerreSurfaceOffMap`). This file shows that they agree over `D(u)`, and glues
them (`exists_glue_of_agree_on_chart`) to a morphism on the blow-up `X₁` of `V` at `a`.

* `ringHom_ext_lineChart`: two ring maps out of the chart `s ≠ 0` of `ℙ¹_k` agree if they agree on
  the constants and on `t/s`.
* `exists_cst`: the constants of `k` descend to the open `U ∋ a` of `V`.
* `offBase_agree`: over `D(u)`, `g` is `t/s ↦ e vⁿ / uⁿ`. It is checked on the chart
  `x z t ≠ 0` of the Fermat surface, which maps onto `D(u)`; there both maps are given by
  sections, and they agree by `uⁿ (y/z)ⁿ = e vⁿ (x/z)ⁿ` (`fracSection_mul_fu_pow`).
* `exists_map`: **the morphism `f : X₁ ⟶ ℙ¹_k`**, equal to `g ∘ π` away from `a` and to the pencil
  followed by `(s : t) ↦ (sⁿ : e tⁿ)` near `a`.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open IndexedProjectiveSpace (mem_grading X_mem_grading)

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

open FermatHypersurface ExposeV
open CuspidalCubic (Two LGr line)

attribute [local instance] Stacks.Blowup.instGradedAlgebraMvPolynomialFin

section LineChart

variable {k : Type u} [Field k]

/-- Two ring maps out of the chart `s ≠ 0` of `ℙ¹_k` agree if they agree on the constants and on
`t/s`. -/
lemma ringHom_ext_lineChart {T : Type*} [CommRing T]
    {f g : Away (LGr.{u} k) (X CuspidalCubic.vs) →+* T}
    (hC : ∀ c : k, f (algebraMap k _ c) = g (algebraMap k _ c))
    (ht : f (awayFrac _ (X_mem_grading (R := k) CuspidalCubic.vs) (X CuspidalCubic.vt)
        (X_mem_grading (R := k) CuspidalCubic.vt)) =
      g (awayFrac _ (X_mem_grading (R := k) CuspidalCubic.vs) (X CuspidalCubic.vt)
        (X_mem_grading (R := k) CuspidalCubic.vt))) :
    f = g := by
  let δ := Proj.dehomAway (LGr.{u} k) (X_mem_grading (R := k) CuspidalCubic.vs)
  have hsurj : Function.Surjective δ := by
    intro z
    obtain ⟨d, s, hs, rfl⟩ := awayFrac_surjective _ (X_mem_grading (R := k) CuspidalCubic.vs) z
    exact ⟨s, Proj.dehomAway_apply _ _ hs⟩
  have h : f.comp δ = g.comp δ := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · have e : δ (C c) = algebraMap k _ c := by
        rw [Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading (R := k) CuspidalCubic.vs)]
        exact Proj.dehomAway_apply _ _ _
      simp only [RingHom.comp_apply, e, hC]
    · have hX : ∀ i : Fin 2, f (δ (X ⟨i⟩)) = g (δ (X ⟨i⟩)) := by
        intro i
        match i with
        | 0 =>
          have e : δ (X CuspidalCubic.vs) = 1 := Proj.dehomAway_self _ _
          rw [show (⟨0⟩ : Two.{u}) = CuspidalCubic.vs from rfl, e, map_one, map_one]
        | 1 =>
          have e : δ (X CuspidalCubic.vt) = awayFrac _ (X_mem_grading (R := k) CuspidalCubic.vs)
              (X CuspidalCubic.vt) (X_mem_grading (R := k) CuspidalCubic.vt) :=
            Proj.dehomAway_apply (LGr.{u} k) (X_mem_grading (R := k) CuspidalCubic.vs)
              (X_mem_grading (R := k) CuspidalCubic.vt)
          rw [show (⟨1⟩ : Two.{u}) = CuspidalCubic.vt from rfl, e]
          exact ht
      exact hX i.down
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨s, rfl⟩ := hsurj z
  exact congr($h s)

end LineChart

/-- The spectrum of an injective ring homomorphism is dominant. -/
lemma isDominant_specMap_of_injective' {B C : CommRingCat.{u}} (f : B ⟶ C)
    (hf : Function.Injective f) : IsDominant (Spec.map f) := by
  refine ⟨?_⟩
  have h : DenseRange (PrimeSpectrum.comap f.hom) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot f.hom).mp hf]
    exact bot_le
  exact h

section AwayToSection

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)

/-- The open immersion `awayι` is the inclusion of the affine open `D₊(f)`, through the
isomorphism `A_(f) ≅ Γ(D₊(f))`. -/
lemma SpecMap_awayToSection_awayι :
    Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f f_deg hm =
      (Proj.isAffineOpen_basicOpen 𝒜 f f_deg hm).fromSpec := by
  rw [IsAffineOpen.fromSpec, Proj.awayι, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec,
    ← IsAffineOpen.isoSpec_hom (Proj.isAffineOpen_basicOpen 𝒜 f f_deg hm), Iso.inv_hom_id_assoc]

end AwayToSection

section Agree

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- The open set `x z t ≠ 0` of the Fermat surface. -/
abbrev agreeOpen : (hypersurface k 4 n).Opens :=
  Proj.basicOpen (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs) * (coord vz * coord vt))

lemma agreeOpen_eq : agreeOpen k n =
    Proj.basicOpen (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)) ⊓ chartW k n :=
  Proj.basicOpen_mul _ _ _

lemma agreeOpen_le_chartW : agreeOpen k n ≤ chartW k n :=
  agreeOpen_eq.trans_le inf_le_right

lemma agreeOpen_le_x :
    agreeOpen k n ≤ Proj.basicOpen (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)) :=
  agreeOpen_eq.trans_le inf_le_left

lemma agreeOpen_le_offOpen : agreeOpen k n ≤ offOpen k n :=
  agreeOpen_le_x.trans
    (le_iSup (fun i ↦ Proj.basicOpen (Gr k 4 n) (offGraded k n (X i))) CuspidalCubic.vs)

lemma agree_mem : offGraded k n (X CuspidalCubic.vs) * (coord vz * coord vt) ∈ Gr k 4 n (1 + 2) :=
  SetLike.mul_mem_graded ((offGraded k n).map_mem (X_mem_grading (R := k) CuspidalCubic.vs)) zt_mem

lemma isAffineOpen_agreeOpen : IsAffineOpen (agreeOpen k n) :=
  Proj.isAffineOpen_basicOpen _ _ agree_mem (by norm_num)

/-- Restriction from `z t ≠ 0` to `x z t ≠ 0`. -/
abbrev resAgree : Γ(hypersurface k 4 n, chartW k n) ⟶ Γ(hypersurface k 4 n, agreeOpen k n) :=
  (hypersurface k 4 n).presheaf.map (homOfLE agreeOpen_le_chartW).op

lemma offGraded_powHom_vt :
    offGraded k n ((LinePower.powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k)
      (X CuspidalCubic.vt)) = coord vy ^ n := by
  rw [RingHom.coe_coe, LinePower.powHom_X, map_pow, offGraded_X]
  rfl

lemma offGraded_vs : offGraded k n (X CuspidalCubic.vs) = coord vx := by
  rw [offGraded_X]
  rfl

/-- On `x z t ≠ 0`: `(y/x)ⁿ uⁿ = e vⁿ`. -/
lemma fracSection_mul_fu_pow {d m : ℕ} (hd : d = n) (hm : m = n)
    (hy : offGraded k n ((LinePower.powHom k n : MvPolynomial Two.{u} k →+* MvPolynomial Two.{u} k)
      (X CuspidalCubic.vt)) ∈ Gr k 4 n d)
    (hx : offGraded k n (X CuspidalCubic.vs) ^ m ∈ Gr k 4 n d)
    (hle : agreeOpen k n ≤ Proj.basicOpen (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs) ^ m)) :
    Proj.fracSection _ hy hx (agreeOpen k n) hle * resAgree fu ^ n =
      resAgree fe * resAgree fv ^ n := by
  subst hd
  subst hm
  simp only [fu, fe, fv, fa, fb, fd, overZ, map_mul, map_pow, Proj.map_fracSection]
  refine Proj.section_ext _ fun p ↦ ?_
  simp only [Proj.val_mul_apply, Proj.val_pow_apply, Proj.val_fracSection_apply,
    Localization.mk_pow, Localization.mk_mul, offGraded_powHom_vt]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, offGraded_vs]
  ring

/-- The ring map of `x z t ≠ 0 ⟶ (x ≠ 0) ⟶ ℙ¹_k`, `(xⁿ : yⁿ)`, on the chart `s ≠ 0`. -/
def offAgreeRing : Away (LGr.{u} k) (X CuspidalCubic.vs) →+* Γ(hypersurface k 4 n, agreeOpen k n) :=
  (Proj.awayToSection (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)) ≫
    (hypersurface k 4 n).presheaf.map (homOfLE agreeOpen_le_x).op).hom.comp
      ((Away.map (offGraded k n) (X CuspidalCubic.vs)).comp (powChartRing k n))

lemma offAgreeRing_awayFrac {d : ℕ} {b : MvPolynomial Two.{u} k} (hb : b ∈ LGr.{u} k d) :
    offAgreeRing (awayFrac _ (X_mem_grading (R := k) CuspidalCubic.vs) b hb) =
      Proj.fracSection (Gr k 4 n)
        (show offGraded k n ((LinePower.powHom k n : MvPolynomial Two.{u} k →+* _) b) ∈
          Gr k 4 n ((d * n) • 1) by
          simpa using (offGraded k n).map_mem (LinePower.powHom_mem k n d b hb))
        (SetLike.pow_mem_graded (d * n)
          ((offGraded k n).map_mem (X_mem_grading (R := k) CuspidalCubic.vs)))
        (agreeOpen k n) (agreeOpen_le_x.trans (Proj.basicOpen_le_basicOpen_pow _ _ _)) := by
  rw [offAgreeRing, RingHom.comp_apply, RingHom.comp_apply, powChartRing_awayFrac, awayMap_awayFrac]
  rw [awayFrac, CommRingCat.hom_comp, RingHom.comp_apply, Proj.awayToSection_mk]
  rfl

/-- The map of `pencilChart_nearMap` sends the constant `c` to `φ c`. -/
lemma nearValue_algebraMap {R : Type u} [CommRing R] (φ : k →+* R) (e u v : R) (c : k) :
    (Pencil.pencilPointRing ![u, v] 0).comp (nearChartRing φ n e) (algebraMap k _ c) =
      algebraMap R (Localization.Away (![u, v] 0)) (φ c) := by
  have hΦ : ((Proj.dehomAway _ (lineCoord_mem (R := R) CuspidalCubic.vs)).comp
      (nearHom φ n e)) (X CuspidalCubic.vs) = 1 := by
    rw [RingHom.comp_apply, nearHom_vs, map_pow, Proj.dehomAway_self, one_pow]
  have hC : (C (φ c) : MvPolynomial (Fin 2) R) ∈ homogeneousSubmodule (Fin 2) R 0 :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C _ _)
  have h1 : nearHom φ n e (algebraMap k (MvPolynomial Two.{u} k) c) = C (φ c) := by
    simp [nearHom]
  rw [Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading (R := k) CuspidalCubic.vs),
    RingHom.comp_apply, nearChartRing, Proj.awayLift_awayFrac_of_eq_one _ _ _ _ hΦ,
    RingHom.comp_apply, h1, Proj.dehomAway_apply _ _ hC]
  let Ψ := (algebraMap R (Localization.Away (![u, v] 0))).comp (MvPolynomial.eval ![u, v])
  have h3 : Ψ (lineCoord CuspidalCubic.vs) = algebraMap R _ u := by
    change algebraMap R _ (eval ![u, v] (X 0)) = _
    rw [eval_X]
    rfl
  have h2 := awayLift_awayFrac_mul (𝒜 := homogeneousSubmodule (Fin 2) R)
    (hr := lineCoord_mem CuspidalCubic.vs) Ψ
    (by rw [h3]; exact IsLocalization.Away.algebraMap_isUnit (![u, v] 0)) hC
  rw [pow_zero, mul_one] at h2
  rw [Pencil.pencilPointRing]
  convert h2 using 1
  change _ = algebraMap R _ (eval ![u, v] (C (φ c)))
  rw [eval_C]

/-- The generic point of the Fermat surface lies on `x z t ≠ 0`. -/
lemma exists_mem_agreeOpen [IsAlgClosed k] (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) :
    ∃ p : hypersurface k 4 n, p ∈ agreeOpen k n := by
  have := isDomain_coord (k := k) (M := 4) (by norm_num) hn hnk
  have hX : offGraded k n (X CuspidalCubic.vs) * (coord vz * coord vt) ≠ 0 := by
    rw [offGraded_vs]
    exact mul_ne_zero (coord_ne_zero hn _) (mul_ne_zero (coord_ne_zero hn _) (coord_ne_zero hn _))
  refine ⟨⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, fun h ↦ hX ?_⟩, ?_⟩
  · have hirr : offGraded k n (X CuspidalCubic.vs) * (coord vz * coord vt) ∈
        HomogeneousIdeal.irrelevant (Gr k 4 n) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ agree_mem (by norm_num : (1 + 2 : ℕ) ≠ 0)]
    have := h hirr
    rwa [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
  · change _ ∉ (⊥ : HomogeneousIdeal (Gr k 4 n))
    intro h
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact hX h

lemma agreeOpen_le_vx : agreeOpen k n ≤ Proj.basicOpen (Gr k 4 n) (coord vx) := by
  have := agreeOpen_le_x (k := k) (n := n)
  rwa [offGraded_vs] at this

lemma isUnit_resAgree_fu : IsUnit (resAgree (fu (k := k) (n := n))) := by
  have hz : agreeOpen k n ≤ Proj.basicOpen (Gr k 4 n) (coord vz) :=
    agreeOpen_le_chartW.trans chartW_le_z
  have ht : agreeOpen k n ≤ Proj.basicOpen (Gr k 4 n) (coord vt) :=
    agreeOpen_le_chartW.trans chartW_le_t
  have hfa : IsUnit (resAgree (fa (k := k) (n := n))) :=
    IsUnit.of_mul_eq_one (Proj.fracSection _ (coord_mem vz) (coord_mem vx) _ agreeOpen_le_vx)
      (Proj.fracSection_mul_fracSection_swap _ _ _ agreeOpen_le_vx hz)
  have hfd : IsUnit (resAgree (fd (k := k) (n := n))) :=
    IsUnit.of_mul_eq_one (Proj.fracSection _ (coord_mem vz) (coord_mem vt) _ ht)
      (Proj.fracSection_mul_fracSection_swap _ _ _ ht hz)
  rw [fu, map_mul, map_pow]
  exact hfa.mul (hfd.pow 2)

/-- The image of `D(r) ⊆ Spec Γ(X, U)` in `X` is `X_r`. -/
lemma range_SpecMap_algebraMap_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (r : Γ(X, U)) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Localization.Away r))) ≫
      hU.fromSpec).base = X.basicOpen r := by
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]
  have h : Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, U) (Localization.Away r)))).base =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Γ(X, U))) :=
    PrimeSpectrum.localization_away_comap_range _ r
  rw [h]
  exact congrArg (fun O : X.Opens ↦ (O : Set X)) (hU.fromSpec_image_basicOpen r)

variable [IsAlgClosed k] [NeZero n] [NeZero (n : k)] {V : Scheme.{u}} {q : hypersurface k 4 n ⟶ V}
  {U : V.Opens} (hU : IsAffineOpen U) (hUW : q ⁻¹ᵁ U = chartW k n) {u v e : Γ(V, U)} {a : V}
  (ha : IsClosed ({a} : Set V))

/-- **XI.3, the two halves of `f` agree over `D(u)`.** Let `q : F ⟶ V` be the quotient of the Fermat
surface, `U` an affine open of `V` with `q⁻¹ U = (z t ≠ 0)` carrying `u, v, e` that pull back to
`x t²/z³`, `y t/z²`, `(t/z)ⁿ`, and `φ : k → Γ(V, U)` the constants. Let `g : V − {a} ⟶ ℙ¹_k` be the
map with `g ∘ q = (xⁿ : yⁿ)`. Then on `D(u)` (any `j : Spec R_u ⟶ V − {a}` over `U`), `g` is the
map `t/s ↦ e vⁿ / uⁿ` of `pencilChart_nearMap`. -/
theorem offBase_agree (hn : 2 ≤ n)
    (hinj : Function.Injective (q.appLE U (chartW k n) hUW.ge))
    (hu : q.appLE U (chartW k n) hUW.ge u = fu) (hv : q.appLE U (chartW k n) hUW.ge v = fv)
    (he : q.appLE U (chartW k n) hUW.ge e = fe)
    (φ : k →+* Γ(V, U)) (hφ : ∀ c, q.appLE U (chartW k n) hUW.ge (φ c) = cst c)
    (hqa : ∀ p, p ∈ baseLocus k n ↔ q p = a)
    (g : (offBase ha).toScheme ⟶ line.{u} k)
    (hg : q ∣_ offBase ha ≫ g =
      (hypersurface k 4 n).homOfLE (preimage_offBase ha hqa).le ≫ offMap k n)
    (j : Spec (.of (Localization.Away (![u, v] 0))) ⟶ (offBase ha).toScheme)
    (hj : j ≫ (offBase ha).ι = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(V, U) (Localization.Away (![u, v] 0)))) ≫ hU.fromSpec) :
    j ≫ g = Spec.map (CommRingCat.ofHom
      ((Pencil.pencilPointRing ![u, v] 0).comp (nearChartRing φ n e))) ≫
      Proj.awayι (LGr.{u} k) (X CuspidalCubic.vs) (X_mem_grading (R := k) CuspidalCubic.vs)
        one_pos := by
  have : IsIntegral (hypersurface k 4 n) := isIntegral_hypersurface (by norm_num) hn (NeZero.ne _)
  have hDU : agreeOpen k n ≤ q ⁻¹ᵁ U := agreeOpen_le_chartW.trans hUW.ge
  have hD := isAffineOpen_agreeOpen (k := k) (n := n)
  let β' := q.appLE U (agreeOpen k n) hDU
  have hβ' (r : Γ(V, U)) : β' r = resAgree (q.appLE U (chartW k n) hUW.ge r) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hu' : IsUnit (β'.hom (![u, v] 0)) := by
    change IsUnit (β' u)
    rw [hβ', hu]
    exact isUnit_resAgree_fu
  let β := IsLocalization.Away.lift (S := Localization.Away (![u, v] 0)) (![u, v] 0) hu'
  have : Nonempty (agreeOpen k n) := by
    obtain ⟨p, hp⟩ := exists_mem_agreeOpen (k := k) hn (NeZero.ne _)
    exact ⟨⟨p, hp⟩⟩
  have hβ'inj : Function.Injective β' := by
    intro x y hxy
    rw [hβ', hβ'] at hxy
    exact hinj (map_injective_of_isIntegral _ (homOfLE agreeOpen_le_chartW) hxy)
  have hβinj : Function.Injective β := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (![u, v] 0))
      (S := Localization.Away (![u, v] 0)) _).mpr fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [hβ'inj h]⟩
    have h' := congrArg β h
    simpa only [β, IsLocalization.Away.lift_eq] using h'
  let ι := Spec.map (CommRingCat.ofHom β)
  have : IsDominant ι := isDominant_specMap_of_injective' (CommRingCat.ofHom β) hβinj
  have : _root_.IsReduced Γ(V, U) := isReduced_of_injective _ hinj
  refine ext_of_isDominant ι ?_
  -- the off side, through the chart `x z t ≠ 0` of `F`
  have hfac : ι ≫ j ≫ (offBase ha).ι = hD.fromSpec ≫ q := by
    rw [hj, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp,
      CommRingCat.ofHom_hom]
    exact IsAffineOpen.SpecMap_appLE_fromSpec q hU hD hDU
  have hκ : agreeOpen k n ≤ q ⁻¹ᵁ offBase ha :=
    agreeOpen_le_offOpen.trans (preimage_offBase ha hqa).ge
  have h1 : ι ≫ j = hD.isoSpec.inv ≫ (hypersurface k 4 n).homOfLE hκ ≫ (q ∣_ offBase ha) := by
    rw [← cancel_mono (offBase ha).ι, Category.assoc, hfac, Category.assoc, Category.assoc,
      morphismRestrict_ι, Scheme.homOfLE_ι_assoc, IsAffineOpen.isoSpec_inv_ι_assoc]
  let θ := Proj.awayToSection (Gr k 4 n) (offGraded k n (X CuspidalCubic.vs)) ≫
    (hypersurface k 4 n).presheaf.map (homOfLE agreeOpen_le_x).op
  have h2 : hD.isoSpec.inv ≫ (hypersurface k 4 n).homOfLE agreeOpen_le_offOpen =
      Spec.map θ ≫ offChart k n := by
    rw [← cancel_mono (offOpen k n).ι, Category.assoc, Scheme.homOfLE_ι,
      IsAffineOpen.isoSpec_inv_ι, Category.assoc, Proj.awayιLift_ι, Spec.map_comp,
      Category.assoc, SpecMap_awayToSection_awayι, IsAffineOpen.map_fromSpec]
  have hoff : ι ≫ j ≫ g = Spec.map (CommRingCat.ofHom (offAgreeRing (k := k) (n := n))) ≫
      Proj.awayι (LGr.{u} k) (X CuspidalCubic.vs) (X_mem_grading (R := k) CuspidalCubic.vs)
        one_pos := by
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, hg, ← Category.assoc
      ((hypersurface k 4 n).homOfLE hκ), Scheme.homOfLE_homOfLE, ← Category.assoc, h2,
      Category.assoc, offChart_offMap, ← Spec.map_comp_assoc]
    rfl
  rw [hoff, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  refine congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (LGr.{u} k)
    (X CuspidalCubic.vs) (X_mem_grading (R := k) CuspidalCubic.vs) one_pos) ?_
  refine ringHom_ext_lineChart (fun c ↦ ?_) ?_
  · -- the constants
    rw [RingHom.comp_apply, nearValue_algebraMap, IsLocalization.Away.lift_eq, hβ', hφ,
      Proj.algebraMap_eq_awayFrac (LGr.{u} k) (X_mem_grading (R := k) CuspidalCubic.vs),
      offAgreeRing_awayFrac]
    change _ = Proj.fracSection (Gr k 4 n) (smul_z_mem c) (coord_mem vz) (agreeOpen k n)
      (agreeOpen_le_chartW.trans chartW_le_z)
    refine Proj.fracSection_eq _ _ _ _ _ _ _ ?_
    have e1 : offGraded k n ((LinePower.powHom k n : MvPolynomial Two.{u} k →+* _)
        (algebraMap k (MvPolynomial Two.{u} k) c)) = algebraMap k (Coord k 4 n) c := by
      rw [RingHom.coe_coe, AlgHom.commutes]
      exact AlgHom.commutes _ c
    rw [e1, zero_mul, pow_zero, mul_one, Algebra.smul_def]
  · -- `t/s`
    refine (isUnit_resAgree_fu.pow n).mul_left_injective ?_
    change offAgreeRing _ * resAgree fu ^ n = β (_) * resAgree fu ^ n
    rw [offAgreeRing_awayFrac]
    refine (fracSection_mul_fu_pow (k := k) (n := n) (d := (1 * n) • 1) (m := 1 * n) (by simp)
      (by simp) _ _ _).trans ?_
    have h3 := congrArg β (nearValue_mul φ n (e := e) u v)
    rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hβ', hβ',
      map_mul, map_pow, hu, he, map_mul, map_pow] at h3
    rw [hv] at h3
    exact h3.symm

omit [IsAlgClosed k] [NeZero n] [NeZero (n : k)] in
/-- `x z t ≠ 0` lies over `D(u)`. -/
lemma agreeOpen_le_preimage_basicOpen (hu : q.appLE U (chartW k n) hUW.ge u = fu) :
    agreeOpen k n ≤ q ⁻¹ᵁ V.basicOpen u := by
  have hDU : agreeOpen k n ≤ q ⁻¹ᵁ U := agreeOpen_le_chartW.trans hUW.ge
  have h1 : q.appLE U (agreeOpen k n) hDU u = resAgree fu := by
    rw [← hu, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have h2 := Scheme.basicOpen_appLE q (agreeOpen k n) U hDU u
  rw [h1, Scheme.basicOpen_of_isUnit _ isUnit_resAgree_fu] at h2
  exact h2.le.trans inf_le_right

variable (hTq : ∀ ζ, act k 4 n ζ ≫ q = q) [IsFinite q]
  (hsec : ∀ U, SectionsAreInvariant (act k 4 n) q hTq U)

omit [IsAlgClosed k] [NeZero (n : k)] [IsFinite q] in
include hsec in
/-- The constants of `k` descend to `U`. -/
lemma exists_cst : ∃ φ : k →+* Γ(V, U), ∀ c, q.appLE U (chartW k n) hUW.ge (φ c) = cst c := by
  obtain ⟨hinj, hsurj⟩ := sectionsAreInvariant_appLE (hsec U) hUW hUW.ge
    (fun ζ ↦ (act_preimage_chartW ζ).ge)
  choose φ hφ using fun c : k ↦ hsurj (cst c) fun ζ ↦ isInvariant_cst c ζ
  have h1 : φ 1 = 1 := hinj (by rw [hφ, map_one, map_one])
  have h0 : φ 0 = 0 := hinj (by rw [hφ, map_zero, map_zero])
  have hmul (x y : k) : φ (x * y) = φ x * φ y := hinj (by rw [map_mul, hφ, hφ, hφ, map_mul])
  have hadd (x y : k) : φ (x + y) = φ x + φ y := hinj (by rw [map_add, hφ, hφ, hφ, map_add])
  exact ⟨RingHom.mk' ⟨⟨φ, h1⟩, hmul⟩ hadd, hφ⟩

end Agree

section Map

open Stacks.Blowup

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] [NeZero (n : k)]
  {V : Scheme.{u}} {q : hypersurface k 4 n ⟶ V} (hTq : ∀ ζ, act k 4 n ζ ≫ q = q) [IsFinite q]
  (hsec : ∀ U, SectionsAreInvariant (act k 4 n) q hTq U)

include hsec in
/-- **XI.3: on the blow-up of Serre's surface at `a`, `f` is a morphism.** Let `k` be algebraically
closed, `n ≥ 2` not zero in `k`, and `q : F ⟶ V` a quotient of the Fermat surface
`xⁿ + yⁿ + zⁿ + tⁿ = 0` by `μ_n(k)` (V.1.3), with `V` smooth and proper over `k`. Let `a` be the
point of `V` under the base locus `x = y = 0`, and `π : X₁ ⟶ V` the blow-up of `a`. There is a
morphism `f : X₁ ⟶ ℙ¹_k` such that

* away from `a`, `f = g ∘ π`, where `g : V − {a} ⟶ ℙ¹_k` is the map with `g ∘ q = (xⁿ : yⁿ)`
  (SGA's `f = (x/y)ⁿ`, up to the names of the coordinates of `ℙ¹`);
* near `a`, on the affine open `U ∋ a` where the ideal of `a` is `(u, v)` with `u = x t²/z³`,
  `v = y t/z²` and `e = (t/z)ⁿ` a unit, `f` is the pencil `(u : v)` (a morphism on the blow-up)
  followed by `(s : t) ↦ (sⁿ : e tⁿ)`.

This is SGA's "replacing `X` by the scheme obtained by blowing up `a` … `f` is a morphism
`X₁ ⟶ ℙ¹`". -/
theorem exists_map (w : V ⟶ Spec (.of k)) [IsProper w] [Smooth w] (hn : 2 ≤ n) :
    ∃ (a : V) (ha : IsClosed ({a} : Set V)) (hqa : ∀ p, p ∈ baseLocus k n ↔ q p = a)
      (g : (offBase ha).toScheme ⟶ line.{u} k) (f : pointBlowUp a ha ⟶ line.{u} k),
      q ∣_ offBase ha ≫ g =
        (hypersurface k 4 n).homOfLE (preimage_offBase ha hqa).le ≫ offMap k n ∧
      (pointBlowUpToBase a ha ⁻¹ᵁ offBase ha).ι ≫ f = (pointBlowUpToBase a ha ∣_ offBase ha) ≫ g ∧
      ∃ (U : V.Opens) (hU : IsAffineOpen U) (haU : a ∈ U) (hUW : q ⁻¹ᵁ U = chartW k n)
        (u v e : Γ(V, U)) (huv : ∀ s : Γ(V, U), s ∈ Ideal.span {u, v} ↔ a ∉ V.basicOpen s)
        (heU : IsUnit e) (φ : k →+* Γ(V, U))
        (h : blowUpSpec (hU.primeIdealOf ⟨a, haU⟩).asIdeal ⟶ pointBlowUp a ha),
        q.appLE U (chartW k n) hUW.ge u = fu ∧ q.appLE U (chartW k n) hUW.ge v = fv ∧
        q.appLE U (chartW k n) hUW.ge e = fe ∧
        (∀ c, q.appLE U (chartW k n) hUW.ge (φ c) = cst c) ∧
        IsOpenImmersion h ∧ Set.range h.base = pointBlowUpToBase a ha ⁻¹' U ∧
        h ≫ f = blowUpSpecToProjSpace _ ![u, v] (mem_primeIdealOf_pencil hU haU huv)
          (primeIdealOf_eq_span hU haU huv) ≫ nearMap φ n heU (by omega) := by
  obtain ⟨a, U, hUW, u, v, e, hU, haU, ha, hqa, hu, hv, he, heU, huv⟩ :=
    exists_affine_parameters hTq hsec
  obtain ⟨g, hg⟩ := exists_offMap ha hTq hsec hn hqa
  have : Surjective q := ⟨(surjective_and_orbit_of_sectionsAreInvariant isRightAction_act
    (hTp := hTq) (fun U _ ↦ hsec U)).1⟩
  obtain ⟨-, hreg, hint, hdim⟩ := quotient_isRegular (q := q) w hn (NeZero.ne _)
  obtain ⟨-, -, hX₁, -, -, hiso, -⟩ := blowUp_point w a ha hreg hdim
  obtain ⟨hinj, -⟩ := sectionsAreInvariant_appLE (hsec U) hUW hUW.ge
    (fun ζ ↦ (act_preimage_chartW ζ).ge)
  obtain ⟨φ, hφ⟩ := exists_cst hUW hTq hsec
  obtain ⟨h, hoi, -, hr, hj⟩ := exists_pencil hU haU ha huv
  let π := pointBlowUpToBase a ha
  let c := Pencil.pencilChart _ ![u, v] (mem_primeIdealOf_pencil hU haU huv) 0
  have hw0 : c ≫ h ≫ π = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(V, U) (Localization.Away (![u, v] 0)))) ≫ hU.fromSpec := by
    rw [← Category.assoc]
    exact (hj 0).1
  have hrange0 : Set.range (c ≫ h ≫ π).base = V.basicOpen u := by
    rw [hw0]
    exact range_SpecMap_algebraMap_fromSpec hU (![u, v] 0)
  have hau : a ∉ V.basicOpen u := (huv u).1 (Ideal.subset_span (Set.mem_insert _ _))
  have hc : Set.range (c ≫ h ≫ π).base ⊆ Set.range (offBase ha).ι.base := by
    rw [hrange0, Scheme.Opens.range_ι]
    rintro y hy (rfl : y = a)
    exact hau hy
  -- `c ≫ h` is dominant: its image contains `π⁻¹ D(u)`, where `π` is an isomorphism
  have hdom : IsDominant (c ≫ h) := by
    have : IsIso (π ∣_ V.basicOpen u) := hiso _ hau
    have hsub : (π ⁻¹ᵁ V.basicOpen u : Set (pointBlowUp a ha)) ⊆ Set.range (c ≫ h).base := by
      intro x hx
      have hx' : π.base x ∈ Set.range (c ≫ h ≫ π).base := by rw [hrange0]; exact hx
      obtain ⟨y, hy⟩ := hx'
      refine ⟨y, ?_⟩
      have hy' : π.base ((c ≫ h).base y) = π.base x := by
        rw [← hy]
        rfl
      have hmem : (c ≫ h).base y ∈ π ⁻¹ᵁ V.basicOpen u := by
        change π.base ((c ≫ h).base y) ∈ V.basicOpen u
        rw [hy']
        exact hx
      have := (π ∣_ V.basicOpen u).isOpenEmbedding.injective
        (a₁ := ⟨(c ≫ h).base y, hmem⟩) (a₂ := ⟨x, hx⟩)
        (Subtype.ext (by erw [morphismRestrict_base_coe, morphismRestrict_base_coe]; exact hy'))
      exact congrArg Subtype.val this
    obtain ⟨p, hp⟩ := exists_mem_agreeOpen (k := k) hn (NeZero.ne _)
    have hqp : q.base p ∈ Set.range (c ≫ h ≫ π).base := by
      rw [hrange0]
      exact agreeOpen_le_preimage_basicOpen hUW hu hp
    obtain ⟨y, hy⟩ := hqp
    have hne : (π ⁻¹ᵁ V.basicOpen u : Set (pointBlowUp a ha)).Nonempty := by
      refine ⟨(c ≫ h).base y, ?_⟩
      change π.base ((c ≫ h).base y) ∈ V.basicOpen u
      have : π.base ((c ≫ h).base y) = q.base p := hy
      rw [this, ← SetLike.mem_coe, ← hrange0]
      exact ⟨y, hy⟩
    have : IrreducibleSpace (pointBlowUp a ha) := inferInstance
    exact ⟨((π ⁻¹ᵁ V.basicOpen u).isOpen.dense hne).mono hsub⟩
  let j := IsOpenImmersion.lift (offBase ha).ι (c ≫ h ≫ π) hc
  have hjfac : j ≫ (offBase ha).ι = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(V, U) (Localization.Away (![u, v] 0)))) ≫ hU.fromSpec := by
    rw [IsOpenImmersion.lift_fac, hw0]
  have hagree := offBase_agree hU hUW ha hn hinj hu hv he φ hφ hqa g hg j hjfac
  obtain ⟨f, hf₀, hf₁⟩ := exists_glue_of_agree_on_chart π ha haU h hr
    (blowUpSpecToProjSpace _ ![u, v] (mem_primeIdealOf_pencil hU haU huv)
      (primeIdealOf_eq_span hU haU huv) ≫ nearMap φ n heU (by omega)) g c hc (by
        rw [pencilChart_nearMap φ n _ (primeIdealOf_eq_span hU haU huv) heU (by omega)]
        exact hagree.symm)
  exact ⟨a, ha, hqa, g, f, hg, hf₁, U, hU, haU, hUW, u, v, e, huv, heU, φ, h, hu, hv, he, hφ,
    hoi, hr, hf₀⟩

end Map

end SGA.SGA1.ExposeXI.SerreSurface
