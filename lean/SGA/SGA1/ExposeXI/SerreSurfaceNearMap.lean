/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfacePencil
import SGA.SGA1.ExposeXI.ProjectiveLinePowerMap

/-!
# Serre's surface: the map `f` near `a` (SGA 1, XI.3)

Near the point `a` of Serre's surface, the function `f = (x/y)ⁿ` is `uⁿ / (e vⁿ)`, where `u, v`
generate the ideal of `a` and `e` is a unit (`exists_parameters`). On the blow-up of `a`, the
pencil `(u : v)` is a morphism to `ℙ¹` (`exists_pencil`). So near `a` the map `f` is the pencil
followed by `(s : t) ↦ (sⁿ : e tⁿ)`. This file builds that second map.

Let `R` be a ring, `φ : k → R` a ring homomorphism from a field, `e` a unit of `R` and `n > 0`.

* `nearMap φ n e`: the morphism `ℙ¹_R ⟶ ℙ¹_k`, `(s : t) ↦ (sⁿ : e tⁿ)` (a `Proj.powMap`).
* `awayι_nearMap`: on the chart `s ≠ 0` it is given by `nearChartRing`, `t/s ↦ e X₁ⁿ / X₀ⁿ`.
* `pencilChart_nearMap`: composed with the pencil `(u : v)` of the blow-up of `(u, v)`, over
  `D(u)` it is `Spec R_u ⟶ D₊(s) ⊆ ℙ¹_k`, `t/s ↦ e vⁿ / uⁿ` (`nearValue_mul`).
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Stacks.Blowup
open IndexedProjectiveSpace (mem_grading X_mem_grading iSup_basicOpen_X)

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

open CuspidalCubic (Two LGr line)

attribute [local instance] Stacks.Blowup.instGradedAlgebraMvPolynomialFin

variable {k : Type u} [Field k] {R : Type u} [CommRing R] (φ : k →+* R) (n : ℕ) (e : R)

/-- The coordinates `X₀, X₁` of `ℙ¹_R`, indexed by `Two`. -/
abbrev lineCoord (i : Two.{u}) : MvPolynomial (Fin 2) R := X i.down

lemma lineCoord_mem (i : Two.{u}) :
    lineCoord (R := R) i ∈ homogeneousSubmodule (Fin 2) R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i.down)

lemma iSup_basicOpen_lineCoord :
    ⨆ i : Two.{u}, Proj.basicOpen (homogeneousSubmodule (Fin 2) R) (lineCoord i) = ⊤ :=
  (Equiv.ulift.iSup_comp
    (g := fun j : Fin 2 ↦ Proj.basicOpen (homogeneousSubmodule (Fin 2) R) (X j))).trans
    (iSup_basicOpen_X (σ := Fin 2) (R := R))

/-- The substitution `s ↦ X₀ⁿ`, `t ↦ e X₁ⁿ`, with the constants mapped by `φ`. -/
def nearHom : MvPolynomial Two.{u} k →+* MvPolynomial (Fin 2) R :=
  eval₂Hom (C.comp φ) fun i ↦ ![X 0 ^ n, C e * X 1 ^ n] i.down

lemma nearHom_vs : nearHom φ n e (X CuspidalCubic.vs) = lineCoord CuspidalCubic.vs^ n := by
  simp [nearHom]

lemma nearHom_vt : nearHom φ n e (X CuspidalCubic.vt) = C e * lineCoord CuspidalCubic.vt^ n := by
  simp [nearHom]

lemma nearHom_mem (d : ℕ) : ∀ a ∈ LGr.{u} k d,
    nearHom φ n e a ∈ homogeneousSubmodule (Fin 2) R (d * n) := by
  intro P hP
  rw [mem_homogeneousSubmodule, mul_comm]
  refine (mem_grading.mp hP).eval₂ _ _ (fun r ↦ isHomogeneous_C _ _) fun i ↦ ?_
  obtain ⟨i⟩ := i
  fin_cases i
  · simpa using (isHomogeneous_X R (0 : Fin 2)).pow n
  · simpa using (isHomogeneous_C (Fin 2) e).mul ((isHomogeneous_X R (1 : Fin 2)).pow n)

variable {e} in
/-- `(sⁿ : e tⁿ)` has no zero on `ℙ¹_R`. -/
lemma exists_mem_basicOpen_nearHom (he : IsUnit e) (hn : 0 < n)
    (p : AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R)) :
    ∃ (d : ℕ) (t : MvPolynomial Two.{u} k) (_ : 0 < d) (_ : t ∈ LGr.{u} k d),
      p ∈ Proj.basicOpen (homogeneousSubmodule (Fin 2) R) (nearHom φ n e t) := by
  have hp : p ∈ (⊤ : (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R)).Opens) := trivial
  rw [← iSup_basicOpen_lineCoord, TopologicalSpace.Opens.mem_iSup] at hp
  obtain ⟨⟨i⟩, hi⟩ := hp
  fin_cases i
  · refine ⟨1, X CuspidalCubic.vs, one_pos, X_mem_grading CuspidalCubic.vs, ?_⟩
    rw [nearHom_vs, Proj.basicOpen_pow _ _ _ hn]
    exact hi
  · refine ⟨1, X CuspidalCubic.vt, one_pos, X_mem_grading CuspidalCubic.vt, ?_⟩
    rw [nearHom_vt, Proj.basicOpen_mul, Proj.basicOpen_pow _ _ _ hn]
    refine ⟨?_, hi⟩
    change C e ∉ p.asHomogeneousIdeal
    exact fun h ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (he.map C))

variable {e} in
/-- **The map `(s : t) ↦ (sⁿ : e tⁿ)` from `ℙ¹_R` to `ℙ¹_k`**, for `e` a unit of `R`; the
constants are mapped by `φ : k → R`. -/
def nearMap (he : IsUnit e) (hn : 0 < n) :
    AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R) ⟶ line.{u} k :=
  Proj.powMap (LGr.{u} k) (homogeneousSubmodule (Fin 2) R) lineCoord lineCoord_mem
    iSup_basicOpen_lineCoord (nearHom φ n e) (nearHom_mem φ n e)
    (exists_mem_basicOpen_nearHom φ n he hn)

/-- The ring map of `nearMap` on the chart `s ≠ 0`: `P(s, t) / sᵈ ↦ P(X₀ⁿ, e X₁ⁿ) / X₀ⁿᵈ`. -/
def nearChartRing :
    Away (LGr.{u} k) (X CuspidalCubic.vs) →+*
      Away (homogeneousSubmodule (Fin 2) R) (lineCoord CuspidalCubic.vs) :=
  awayLift ((Proj.dehomAway _ (lineCoord_mem (R := R) CuspidalCubic.vs)).comp (nearHom φ n e))
    (Proj.isUnit_dehomAway _ lineCoord lineCoord_mem (nearHom φ n e) (i := CuspidalCubic.vs)
      (nearHom_vs φ n e))

variable {e} in
/-- `nearMap` on the chart `s ≠ 0`. -/
lemma awayι_nearMap (he : IsUnit e) (hn : 0 < n) :
    Proj.awayι _ (lineCoord (R := R) CuspidalCubic.vs) (lineCoord_mem CuspidalCubic.vs)
        one_pos ≫ nearMap φ n he hn =
      Spec.map (CommRingCat.ofHom (nearChartRing φ n e)) ≫
        Proj.awayι (LGr.{u} k) (X CuspidalCubic.vs) (X_mem_grading CuspidalCubic.vs) one_pos := by
  have h := Proj.awayι_powMap (LGr.{u} k) (homogeneousSubmodule (Fin 2) R) lineCoord
    lineCoord_mem iSup_basicOpen_lineCoord (nearHom φ n e) (nearHom_mem φ n e)
    (exists_mem_basicOpen_nearHom φ n he hn) (i := CuspidalCubic.vs)
    (X_mem_grading CuspidalCubic.vs) (nearHom_vs φ n e)
  exact h

variable {e} in
/-- **XI.3, `f` near `a`, on a chart.** Let `u, v` generate an ideal `I` of `R`. Over `D(u)`, the
pencil `(u : v)` of the blow-up of `Spec R` in `I`, followed by `(s : t) ↦ (sⁿ : e tⁿ)`, is the
map `Spec R_u ⟶ D₊(s) ⊆ ℙ¹_k` given by `t/s ↦ e vⁿ / uⁿ` (`nearValue_mul`). -/
lemma pencilChart_nearMap {I : Ideal R} {u v : R} (hx : ∀ i, ![u, v] i ∈ I)
    (hspan : I = Ideal.span (Set.range ![u, v])) (he : IsUnit e) (hn : 0 < n) :
    Pencil.pencilChart I ![u, v] hx 0 ≫ blowUpSpecToProjSpace I ![u, v] hx hspan ≫
        nearMap φ n he hn =
      Spec.map (CommRingCat.ofHom ((Pencil.pencilPointRing ![u, v] 0).comp
        (nearChartRing φ n e))) ≫
        Proj.awayι (LGr.{u} k) (X CuspidalCubic.vs) (X_mem_grading CuspidalCubic.vs) one_pos := by
  rw [← Category.assoc, Pencil.pencilChart_toProjSpace _ _ _ hspan, Pencil.pencilPoint,
    Category.assoc]
  refine (congrArg (Spec.map (CommRingCat.ofHom (Pencil.pencilPointRing ![u, v] 0)) ≫ ·)
    (awayι_nearMap φ n he hn)).trans ?_
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

variable {e} in
/-- The map of `pencilChart_nearMap` sends `t/s` to `e vⁿ / uⁿ`. -/
lemma nearValue_mul (u v : R) :
    (Pencil.pencilPointRing ![u, v] 0).comp (nearChartRing φ n e)
        (awayFrac _ (X_mem_grading CuspidalCubic.vs) (X CuspidalCubic.vt)
          (X_mem_grading CuspidalCubic.vt)) * algebraMap R (Localization.Away (![u, v] 0)) u ^ n =
      algebraMap R (Localization.Away (![u, v] 0)) (e * v ^ n) := by
  have hΦ : ((Proj.dehomAway _ (lineCoord_mem (R := R) CuspidalCubic.vs)).comp
      (nearHom φ n e)) (X CuspidalCubic.vs) = 1 := by
    rw [RingHom.comp_apply, nearHom_vs, map_pow, Proj.dehomAway_self, one_pow]
  have h1 := awayLift_awayFrac_mul (𝒜 := LGr.{u} k) (hr := X_mem_grading CuspidalCubic.vs) _
    (Proj.isUnit_dehomAway _ lineCoord lineCoord_mem (nearHom φ n e) (i := CuspidalCubic.vs)
      (nearHom_vs φ n e)) (X_mem_grading CuspidalCubic.vt)
  have hmem : C e * lineCoord (R := R) CuspidalCubic.vt ^ n ∈
      homogeneousSubmodule (Fin 2) R (1 * n) := by
    have h := nearHom_mem φ n e 1 _ (X_mem_grading CuspidalCubic.vt)
    rwa [nearHom_vt] at h
  rw [hΦ, one_pow, mul_one, RingHom.comp_apply, nearHom_vt, Proj.dehomAway_apply _ _ hmem] at h1
  let Ψ := (algebraMap R (Localization.Away (![u, v] 0))).comp (MvPolynomial.eval ![u, v])
  have h3 : Ψ (lineCoord CuspidalCubic.vs) = algebraMap R _ u := by
    change algebraMap R _ (eval ![u, v] (X 0)) = _
    rw [eval_X]
    rfl
  have h4 : Ψ (C e * lineCoord CuspidalCubic.vt ^ n) = algebraMap R _ (e * v ^ n) := by
    change algebraMap R _ (eval ![u, v] (C e * X 1 ^ n)) = _
    simp
  have h2 := awayLift_awayFrac_mul (𝒜 := homogeneousSubmodule (Fin 2) R)
    (hr := lineCoord_mem CuspidalCubic.vs) Ψ
    (by rw [h3]; exact IsLocalization.Away.algebraMap_isUnit (![u, v] 0)) hmem
  simp only [h3, h4, one_mul] at h2
  rw [RingHom.comp_apply, nearChartRing, h1, Pencil.pencilPointRing]
  convert h2 using 3
  apply HomogeneousLocalization.val_injective
  simp only [val_awayFrac, one_mul]

end SGA.SGA1.ExposeXI.SerreSurface
