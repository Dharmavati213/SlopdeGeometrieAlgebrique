/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherFibreDatum
import SGA.SGA1.ExposeXII.RiemannHigherGeneric

/-!
# A covering presented by a polynomial is algebraic

Let `D` be a presentation datum over an `A`-algebra `R` for `T = A[X][1/r]`, and `E` a finite covering of
`T(ℂ)`. There is a map `T → R[X][1/G]` (`PresData.awayHom`). If the root space of `P` and the inverse image
of `E` are homeomorphic over `{(z, x) | G_z(x) ≠ 0}`, then the inverse image of `E` on the points of
`R[X][1/G]` is algebraic: it is given by `R[X][1/G][Y]/(P)` (`PresData.mem_essImage_of_bijective`).

This is part of step 1 (h) of the induction for XII.5.1 in higher dimension
(`SGA.SGA1.ExposeXII.RiemannHigher`).
-/
noncomputable section

open Polynomial Topology Set CategoryTheory TopCat.FiniteCovering

namespace SGA.SGA1.ExposeXII.RiemannHigher

namespace PresData

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : A[X]} {R : Type} [CommRing R] [Algebra ℂ R]
  [Algebra A R] [IsScalarTower ℂ A R] (D : PresData r R)

omit [Algebra ℂ A] [Algebra ℂ R] [IsScalarTower ℂ A R] in
lemma isUnit_map_r : IsUnit (((algebraMap R[X] (Localization.Away D.G)).comp
    (mapRingHom (algebraMap A R))) r) := by
  have h₁ : algebraMap R[X] (Localization.Away D.G) (D.U * r.map (algebraMap A R)) =
      algebraMap R[X] (Localization.Away D.G) D.G ^ D.N := by rw [D.dvd_r, map_pow]
  have h₂ : IsUnit (algebraMap R[X] (Localization.Away D.G) D.G ^ D.N) :=
    (IsLocalization.Away.algebraMap_isUnit D.G).pow _
  rw [← h₁, map_mul] at h₂
  exact isUnit_of_mul_isUnit_right h₂

/-- The map `A[X][1/r] → R[X][1/G]`. -/
def awayHom : Localization.Away r →ₐ[ℂ] Localization.Away D.G :=
  { IsLocalization.Away.lift (S := Localization.Away r) r D.isUnit_map_r with
    commutes' := fun c ↦ by
      have e₁ : algebraMap ℂ (Localization.Away r) c =
          algebraMap A[X] (Localization.Away r) (C (algebraMap ℂ A c)) :=
        IsScalarTower.algebraMap_apply ℂ A[X] (Localization.Away r) c
      have e₂ : algebraMap ℂ (Localization.Away D.G) c =
          algebraMap R[X] (Localization.Away D.G) (C (algebraMap ℂ R c)) :=
        IsScalarTower.algebraMap_apply ℂ R[X] (Localization.Away D.G) c
      change IsLocalization.Away.lift (S := Localization.Away r) r D.isUnit_map_r
        (algebraMap ℂ (Localization.Away r) c) = _
      rw [e₁, IsLocalization.Away.lift_eq, e₂, RingHom.comp_apply, coe_mapRingHom,
        Polynomial.map_C, ← IsScalarTower.algebraMap_apply ℂ A R] }

lemma awayHom_algebraMap (p : A[X]) : D.awayHom (algebraMap A[X] (Localization.Away r) p) =
    algebraMap R[X] (Localization.Away D.G) (p.map (algebraMap A R)) :=
  IsLocalization.Away.lift_eq r D.isUnit_map_r p

/-- The map `T → R[X][1/G]` on points. -/
lemma pointsHom_awayHom (c : Points ℂ (Localization.Away D.G)) :
    pointsHom D.awayHom c = D.basePoint (polyAwayHomeomorph D.G c) := by
  refine (polyAwayHomeomorph r).injective ?_
  rw [polyAwayHomeomorph_basePoint]
  refine Subtype.ext (Prod.ext (Points.ext fun a ↦ ?_) ?_)
  · change c (D.awayHom (algebraMap A (Localization.Away r) a)) =
      c (algebraMap R (Localization.Away D.G) (algebraMap A R a))
    have e₁ : algebraMap A (Localization.Away r) a =
        algebraMap A[X] (Localization.Away r) (C a) :=
      IsScalarTower.algebraMap_apply A A[X] (Localization.Away r) a
    have e₂ : algebraMap R (Localization.Away D.G) (algebraMap A R a) =
        algebraMap R[X] (Localization.Away D.G) (C (algebraMap A R a)) :=
      IsScalarTower.algebraMap_apply R R[X] (Localization.Away D.G) _
    rw [e₁, awayHom_algebraMap, e₂, Polynomial.map_C]
  · change c (D.awayHom (algebraMap A[X] (Localization.Away r) X)) =
      c (algebraMap R[X] (Localization.Away D.G) X)
    rw [awayHom_algebraMap, Polynomial.map_X]

variable (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r))))

omit [Algebra ℂ A] [IsScalarTower ℂ A R] in
/-- The polynomial `P` at a point of `R[X][1/G]`. -/
lemma map_P (c : Points ℂ (Localization.Away D.G)) :
    (D.P.map (algebraMap R[X] (Localization.Away D.G))).map c.toRingHom =
      D.rootPoly (polyAwayHomeomorph D.G c) := by
  rw [rootPoly, fibrePoly, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · change c (algebraMap R[X] (Localization.Away D.G) (C a)) =
      eval _ ((C a).map (polyAwayHomeomorph D.G c).1.1.toRingHom)
    rw [Polynomial.map_C, eval_C]
    exact congrArg c (IsScalarTower.algebraMap_apply R R[X] (Localization.Away D.G) a).symm
  · change c (algebraMap R[X] (Localization.Away D.G) X) =
      eval _ ((X : R[X]).map (polyAwayHomeomorph D.G c).1.1.toRingHom)
    rw [Polynomial.map_X, eval_X]
    rfl

/-- **A covering presented by a polynomial is algebraic**: if the root space of `P` is homeomorphic to the
inverse image of `E` over the base, then the inverse image of `E` on the points of `R[X][1/G]` is
algebraic. -/
theorem mem_essImage_of_bijective {Θ : RootSpace D.rootPoly → D.PullSpace E} (hΘ : Continuous Θ)
    (hb : Function.Bijective Θ) (hq : ∀ y, (Θ y).fst = rootProj D.rootPoly y) :
    (pointsFunctor ℂ (Localization.Away D.G)).essImage
      ((baseChange (pointsHom D.awayHom)).obj E) := by
  classical
  have hhom : IsHomeomorph Θ := isHomeomorph_of_isLocalHomeomorph
    D.isCoveringMap_rootProj.isLocalHomeomorph (D.isCoveringMap_pullSpace E).isLocalHomeomorph hΘ hb
    hq
  let Θ' := hhom.homeomorph Θ
  -- the points of the pulled back covering, as points of the pullback over the base
  let E' := (baseChange (pointsHom D.awayHom)).obj E
  let j : E'.obj.left → D.PullSpace E := fun q ↦
    ⟨(polyAwayHomeomorph D.G (E'.obj.hom q), baseChangeSnd (pointsHom D.awayHom) E q), by
      rw [← pointsHom_awayHom]
      exact (hom_baseChangeSnd _ _ q).symm⟩
  have hj : Continuous j := Continuous.subtype_mk
    (((polyAwayHomeomorph D.G).continuous.comp E'.obj.hom.hom.continuous).prodMk
      (baseChangeSnd (pointsHom D.awayHom) E).hom.continuous) _
  have hjinj : Function.Injective j := fun q q' h ↦ by
    refine baseChange_ext ?_ ?_
    · exact (polyAwayHomeomorph D.G).injective (congrArg (fun z : D.PullSpace E ↦ z.1.1) h)
    · exact congrArg (fun z : D.PullSpace E ↦ z.1.2) h
  let F : E'.obj.left → ℂ := fun q ↦ (Θ'.symm (j q)).1.2
  have hF : Continuous F :=
    (continuous_snd.comp continuous_subtype_val).comp (Θ'.symm.continuous.comp hj)
  have hfst : ∀ q, rootProj D.rootPoly (Θ'.symm (j q)) = polyAwayHomeomorph D.G (E'.obj.hom q) :=
    fun q ↦ by
      rw [← hq]
      exact congrArg (fun z : D.PullSpace E ↦ z.1.1) (Θ'.apply_symm_apply (j q))
  let P : (Localization.Away D.G)[X] := D.P.map (algebraMap R[X] (Localization.Away D.G))
  have hP : P.Monic := D.monic_P.map _
  have hsep : P.Separable := by
    have h := congrArg (Polynomial.map (algebraMap R[X] (Localization.Away D.G))) D.sep_P
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← derivative_map] at h
    obtain ⟨u, hu⟩ : IsUnit (algebraMap R[X] (Localization.Away D.G) (D.G ^ D.N)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit D.G).pow _
    refine ⟨C (↑u⁻¹ : Localization.Away D.G) * D.a.map (algebraMap R[X] (Localization.Away D.G)),
      C (↑u⁻¹ : Localization.Away D.G) * D.b.map (algebraMap R[X] (Localization.Away D.G)), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add]
    refine (congrArg (C (↑u⁻¹ : Localization.Away D.G) * ·) h).trans ?_
    rw [← hu, ← C_mul, Units.inv_mul, C_1]
  refine SeparableCovering.mem_essImage_pointsFunctor hP hsep (F := F) (fun ψ ↦ ?_) hF
  have hfinψ : (E'.obj.hom ⁻¹' {ψ}).Finite := E'.property.2 ψ
  refine ⟨hfinψ.toFinset, fun e ↦ hfinψ.mem_toFinset, ?_⟩
  rw [map_P]
  set c := polyAwayHomeomorph D.G ψ with hc
  have hm := D.monic_rootPoly c
  have hs := D.separable_rootPoly c
  have hprod := (IsAlgClosed.splits (D.rootPoly c)).eq_prod_roots_of_monic hm
  have hnd : (D.rootPoly c).roots.Nodup := nodup_roots hs
  have hroots : (D.rootPoly c).roots.toFinset = hfinψ.toFinset.image F := by
    ext y
    rw [Multiset.mem_toFinset, mem_roots hm.ne_zero, Finset.mem_image]
    constructor
    · intro hy
      let ρ : RootSpace D.rootPoly := ⟨(c, y), hy⟩
      let z : D.PullSpace E := Θ ρ
      have hz₁ : z.1.1 = c := hq ρ
      have hz₂ : D.basePoint z.1.1 = E.obj.hom z.1.2 := z.2
      have hψ : pointsHom D.awayHom ψ = E.obj.hom z.1.2 := by
        rw [pointsHom_awayHom, ← hc, ← hz₁]
        exact hz₂
      let q : E'.obj.left := baseChangeMk (pointsHom D.awayHom) E ψ z.1.2 hψ
      have hjq : j q = z := Subtype.ext (Prod.ext hz₁.symm rfl)
      refine ⟨q, ?_, ?_⟩
      · rw [Finite.mem_toFinset]
        exact hom_baseChangeMk _ _ _ _ _
      · change (Θ'.symm (j q)).1.2 = y
        rw [hjq]
        have : Θ'.symm z = ρ := Θ'.symm_apply_apply ρ
        rw [this]
    · rintro ⟨q, hq', rfl⟩
      rw [Finite.mem_toFinset] at hq'
      have hq'' : E'.obj.hom q = ψ := hq'
      have h₁ := (Θ'.symm (j q)).2
      have h₂ := hfst q
      rw [hq'', ← hc] at h₂
      change (D.rootPoly c).eval _ = 0
      rw [← h₂]
      exact h₁
  have hFinj : Set.InjOn F hfinψ.toFinset := by
    intro q hq₁ q' hq₂ h
    have hq₁' : E'.obj.hom q = ψ := hfinψ.mem_toFinset.mp hq₁
    have hq₂' : E'.obj.hom q' = ψ := hfinψ.mem_toFinset.mp hq₂
    refine hjinj (Θ'.symm.injective (Subtype.ext (Prod.ext ?_ h)))
    exact (hfst q).trans (by rw [hq₁', ← hq₂']; exact (hfst q').symm)
  rw [hprod, ← Finset.prod_image (f := fun y : ℂ ↦ X - C y) hFinj, ← hroots,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]

end PresData

end SGA.SGA1.ExposeXII.RiemannHigher
