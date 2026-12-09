/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootCentralizers
import SGA.SGA3.ExposeXIX.CartanSubgroups
import SGA.SGA3.ExposeXIX.SemisimpleRankOne

/-!
# SGA 3, Exposé XIX, 1.10.3 (one inclusion) and 1.13 ((ii) ⇒ (i) for a reductive group)

Let `j : D(M) ⟶ G` be a homomorphism and `R` the set of roots (`groupRoots j`).

* `toAlgHom_eq_one_of_commute`: XIX 1.10.3, the inclusion `Centr(G) ∩ T ⊆ ⋂_{α ∈ R} Ker(α)`, on rational points. If
  `t ∈ D(M)(k)` and `j(t)` is central in `G`, then `α(t) = 1` for every root `α`. This holds over any field, for any `G`
  and any `j`.
* `infinite_points_torus`: `D(ℤ ^ r)` has infinitely many rational points if `r > 0` and `k` is infinite.
* `IsReductiveGroup.isSemisimpleGroup_of_finite_kernel_roots`: XIX 1.13, (ii) ⇒ (i), for a group that is already known to
  be reductive with `T` maximal. If `⋂_{α ∈ R} Ker(α)` has finitely many rational points, then `G` is semisimple.

## Comparison with SGA

* 1.10.3 says `Centr(G) = ⋂_{α ∈ R} Ker(α)`, when `T` is its own centralizer. Only `⊆` is proved here, on rational points.
  The other inclusion is XII 4.8 (`ExposeXII.isReductiveCentre_of_rootWeights_of_field`) once the weights of `T` on
  `I / I²` are compared with the roots on `𝔤 = (I / I²)^∨`; that comparison is not in the repo.
* In 1.13 (ii), "`⋂_{α ∈ R} Ker(α)` is finite" is read on rational points of `D(M)`: the set of `t ∈ D(M)(k)` with
  `α(t) = 1` for all roots `α`. Over an algebraically closed field, a group of multiplicative type is finite iff it
  has finitely many rational points.
-/

universe u

open CategoryTheory Opposite SquareZero AlgebraicGeometry LieAffineScheme MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX (specGrp)
open SGA.SGA3.ExposeXI (SubgroupSections)

namespace SGA.SGA3.ExposeXIX

section Central

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))}

/-- Conjugation by a central point is the identity on the Lie algebra. -/
lemma conj_eq_self_of_commute {Z : Over (Spec (.of R))} (g : Z ⟶ G.X)
    (hg : ∀ ⦃Z' : Over (Spec (.of R))⦄ (h : Z' ⟶ Z) (y : Z' ⟶ G.X), Commute (h ≫ g) y)
    (X : Lie (structureRing (Spec (.of R))) (yonedaGrpObj G.X) Z ((structureRing (Spec (.of R))).obj (op Z))) :
    Lie.conj (asPoint g) X = X := by
  refine Lie.ext ?_
  rw [Lie.val_conj]
  let p := ρ (structureRing (Spec (.of R))) Z ((structureRing (Spec (.of R))).obj (op Z))
  let x : I (structureRing (Spec (.of R))) Z ((structureRing (Spec (.of R))).obj (op Z)) ⟶ G.X := X.val
  have h := hg p x
  change (p ≫ g) * x * (p ≫ g)⁻¹ = x
  rw [h.eq, mul_inv_cancel_right]

end Central

section Field

variable {k : Type u} [Field k] {G : Grp (Over (Spec (.of k)))} {M : Type u} [CommGroup M]

/-- A nonzero element of `Γ(Spec k, 𝒪)` is a unit. -/
lemma isUnit_baseRing {c : (structureRing (Spec (.of k))).obj (op (base k))} (hc : c ≠ 0) : IsUnit c := by
  obtain ⟨a, rfl⟩ := (baseRingEquiv k).surjective c
  have ha : a ≠ 0 := fun h ↦ hc (by rw [h, map_zero])
  exact (Ne.isUnit ha).map (baseRingEquiv k)

/-- XIX 1.10.3, the inclusion `Centr(G) ∩ T ⊆ ⋂_{α ∈ R} Ker(α)`, on rational points: let `t` be a rational point of
`D(M)` whose image `j(t)` is central in `G` (it commutes with every point, after every base change). Then `α(t) = 1` for
every root `α`. Over any field, for any `G` and any `j : D(M) ⟶ G`. SGA states the equality, for a torus `T` that is its
own centralizer in a smooth connected group over an algebraically closed field. -/
theorem toAlgHom_eq_one_of_commute (j : specGrp k (MonoidAlgebra k M) ⟶ G) (t : base k ⟶ group k (MonoidAlgebra k M))
    (ht : ∀ ⦃Z' : Over (Spec (.of k))⦄ (h : Z' ⟶ base k) (y : Z' ⟶ G.X), Commute (h ≫ t ≫ j.hom.hom) y)
    {α : M} (hα : α ∈ groupRoots j) : toAlgHom t (MonoidAlgebra.single α 1) = 1 := by
  obtain ⟨X, hX, hX0⟩ := (AddSubgroup.bot_or_exists_ne_zero (weightSubgroup j α)).resolve_left hα.2
  have h1 := hX (base k) (𝟙 _) t
  have e : Lie.dualRestrict (𝟙 (base k)) X = X := Lie.ext (by rw [Lie.val_dualRestrict, dualMap_id, gres_id])
  rw [e, conj_eq_self_of_commute _ ht X] at h1
  by_contra hc
  have hu : IsUnit (toAlgHom t (MonoidAlgebra.single α 1) - 1) := isUnit_baseRing (sub_ne_zero.mpr hc)
  have h2 : (toAlgHom t (MonoidAlgebra.single α 1) - 1) • X = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  exact hX0 (hu.smul_eq_zero.mp h2)

/-- `D(ℤ ^ r)` has infinitely many rational points, if `r > 0` and `k` is infinite. -/
lemma infinite_points_torus [Infinite k] {r : ℕ} (hr : 0 < r) :
    Infinite (base k ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))) := by
  let B := (structureRing (Spec (.of k))).obj (op (base k))
  let i0 : ULift.{u} (Fin r) := ⟨⟨0, hr⟩⟩
  let χ (c : kˣ) : ExposeXII.TorusChar.{u} r →* B :=
    { toFun m := baseRingEquiv k ((c ^ (Multiplicative.toAdd m i0) : kˣ) : k)
      map_one' := by simp
      map_mul' a b := by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, map_mul] }
  let pt (c : kˣ) : base k ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) :=
    (toAlgHom_bijective.2 (MonoidAlgebra.lift k B (ExposeXII.TorusChar.{u} r) (χ c))).choose
  have hpt (c : kˣ) : toAlgHom (pt c) = MonoidAlgebra.lift k B _ (χ c) :=
    (toAlgHom_bijective.2 (MonoidAlgebra.lift k B (ExposeXII.TorusChar.{u} r) (χ c))).choose_spec
  have := (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  have : Infinite kˣ := Infinite.of_injective
    (fun c : ↥(({0} : Set k)ᶜ) ↦ Units.mk0 c.1 (Set.mem_compl_singleton_iff.mp c.2))
    (fun c d h ↦ Subtype.ext (congrArg Units.val h))
  refine Infinite.of_injective pt fun c d hcd ↦ ?_
  have h1 : MonoidAlgebra.lift k B _ (χ c) (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i0 1)) 1) =
      MonoidAlgebra.lift k B _ (χ d) (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i0 1)) 1) := by
    rw [← hpt, ← hpt, hcd]
  simp only [MonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Pi.single_eq_same, zpow_one, χ] at h1
  exact Units.ext ((baseRingEquiv k).injective h1)

end Field

section Semisimple

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} {M : Type u} [CommGroup M]

/-- XIX 1.13, (ii) ⇒ (i), for a group already known to be reductive. Let `G` be reductive over an algebraically closed
field, `K` a maximal torus, and `j : D(M) ⟶ G` a homomorphism whose image has the points of `K`. If
`⋂_{α ∈ R} Ker(α)` has finitely many rational points, then `G` is semisimple.

How this differs from SGA: SGA's (ii) asks `𝔤^0 = 𝔱` and that each `Z_α` is reductive, and gets "reductive, `T`
maximal" from 1.12; here these are hypotheses. "`⋂ Ker(α)` is finite" is read on rational points of `D(M)`.

The proof: a smooth connected solvable normal subgroup `R` of `G` is a central torus (1.6.2 (iv)), so it lies in `K`
(1.6.2 (iii)), and its points `j(t)` have `α(t) = 1` for every root (1.10.3, `toAlgHom_eq_one_of_commute`). So the
rational points of a torus `D(ℤ ^ r)` of `R` inject into a finite set, so `r = 0`. Then `R` is unipotent (1.5), so it is
trivial, since `G` is reductive. -/
theorem IsReductiveGroup.isSemisimpleGroup_of_finite_kernel_roots (hG : IsReductiveGroup G)
    {K : SubgroupSections G (base k)} (hK : Maximal ExposeXII.IsTorusSubgroup K) (j : specGrp k (MonoidAlgebra k M) ⟶ G)
    (hjK : ∀ (Z : Over (Spec (.of k))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x)
    (hfin : {t : base k ⟶ group k (MonoidAlgebra k M) |
      ∀ α ∈ groupRoots j, toAlgHom t (MonoidAlgebra.single α 1) = 1}.Finite) :
    IsSemisimpleGroup G := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  refine ⟨hG.isAffineHom, hG.smooth, hG.connectedSpace, fun R i hi ↦ ?_⟩
  have hc := hG.isCentralHom_of_solvable_normal hi
  have := hi.isClosedImmersion
  have := hi.smooth
  have := hi.connectedSpace
  have : IsAffineHom R.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  have hr : ExposeXII.reductiveRank R (IsLocalRing.closedPoint k) = 0 := by
    obtain ⟨L, hL, hLr⟩ := ExposeXII.exists_subtorus_of_isAlgClosed (G := R) (IsLocalRing.closedPoint k)
      (𝟙 (Spec (.of k))) rfl
    obtain ⟨r, jR, hrank, -, hjR⟩ := exists_torusHom hL
    rw [← hrank.eq hLr]
    by_contra hr0
    have hinf := infinite_points_torus (k := k) (Nat.pos_of_ne_zero hr0)
    have hmem (s : base k ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))) :
        ∃ t, t ≫ j.hom.hom = s ≫ jR.hom.hom ≫ i.hom.hom := by
      refine (hjK _ _).mp (hG.mem_maximalTorus_of_central hK (toBase (base k)) fun Z' h y ↦ ?_)
      have e : h ≫ s ≫ jR.hom.hom ≫ i.hom.hom = (h ≫ s ≫ jR.hom.hom) ≫ i.hom.hom := by
        simp only [Category.assoc]
      rw [e]
      exact (hc _ y).symm
    choose τ hτ using hmem
    have hτF (s : base k ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))) :
        ∀ α ∈ groupRoots j, toAlgHom (τ s) (MonoidAlgebra.single α 1) = 1 := fun α hα ↦ by
      refine toAlgHom_eq_one_of_commute j (τ s) (fun Z' h y ↦ ?_) hα
      have e : h ≫ τ s ≫ j.hom.hom = (h ≫ s ≫ jR.hom.hom) ≫ i.hom.hom := by
        rw [hτ]
        simp only [Category.assoc]
      rw [e]
      exact (hc _ y).symm
    have hinj : Function.Injective (fun s ↦ (⟨τ s, hτF s⟩ : ↥{t : base k ⟶ group k (MonoidAlgebra k M) |
        ∀ α ∈ groupRoots j, toAlgHom t (MonoidAlgebra.single α 1) = 1})) := fun s s' h ↦ by
      have h1 : (s ≫ jR.hom.hom) ≫ i.hom.hom = (s' ≫ jR.hom.hom) ≫ i.hom.hom := by
        simp only [Category.assoc]
        rw [← hτ, ← hτ]
        have h2 : τ s = τ s' := congrArg Subtype.val h
        rw [h2]
      exact hjR _ _ _ ((cancel_mono i.hom.hom).mp h1)
    have := hfin.to_subtype
    exact not_finite_iff_infinite.mpr hinf (Finite.of_injective _ hinj)
  exact hG.eq_one R i ⟨hi.isClosedImmersion, hi.smooth, hi.connectedSpace, isUnipotent_of_reductiveRank_eq_zero hr,
    hi.isNormal⟩

end Semisimple

end SGA.SGA3.ExposeXIX
