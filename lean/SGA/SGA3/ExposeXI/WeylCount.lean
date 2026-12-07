/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PointsOverAlgClosed
import SGA.SGA1.ExposeI.GeometricPoints
import SGA.SGA3.ExposeXI.WeylGroup

/-!
# SGA 3, Exposé XI, 5.10: the order of the quotient of the normalizer by the centralizer

Let `G` be a smooth affine group over `S`, and `H` a subgroup of multiplicative type of `G`.

* `weylIndex h T`: the index of the group of the points of the centralizer of `H` with values in `T` in the group of the points of the normalizer.
* `exists_weylScheme_count`: 5.10. Let `w(s)` be this index over an algebraically closed field over the point `s`. The function `w` is lower
  semicontinuous. It is constant near `s` iff the quotient of 5.9 is finite over a neighbourhood of `s`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)} (h : H ⟶ G)

/-- The group of the points of the centralizer of `H` with values in `T`. -/
noncomputable def centralizerPoints (T : Over S) : Subgroup (T ⟶ G.X) where
  carrier := {g | g ∈ (centralizerFunctor h).obj (op T)}
  mul_mem' {a b} ha hb := by
    have ha' : conjSections a (constSections h T) = constSections h T := ha
    have hb' : conjSections b (constSections h T) = constSections h T := hb
    change conjSections (a * b) (constSections h T) = constSections h T
    rw [conjSections_mul, hb', ha']
  one_mem' := conjSections_one _
  inv_mem' {a} ha := by
    have ha' : conjSections a (constSections h T) = constSections h T := ha
    change conjSections a⁻¹ (constSections h T) = constSections h T
    conv_lhs => rw [← ha']
    rw [← conjSections_mul, inv_mul_cancel, conjSections_one]

lemma mem_centralizerPoints {T : Over S} (g : T ⟶ G.X) : g ∈ centralizerPoints h T ↔ g ∈ (centralizerFunctor h).obj (op T) := Iff.rfl

/-- The index of the group of the points of the centralizer of `H` with values in `T` in the group of the points of the normalizer. -/
noncomputable def weylIndex (T : Over S) : ℕ := (centralizerPoints h T).relIndex ((subgroupNormalizer (subgroupOf h)).obj (op T))

variable [Mono h.hom.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom]

omit [Mono h.hom.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom] in
/-- Let `ρ : N ⟶ W` be a smooth surjective map from the normalizer, such that two points of `N` have the same image iff they differ by a point of the
centralizer. The points of `W` with values in an algebraically closed field are counted by the index. -/
lemma natCard_pointsOver_eq_weylIndex {N W : Over S} (c : N ⟶ G.X) [GrpObj N] [IsMonHom c] [Mono c]
    (hc : rangeFunctor c = subgroupNormalizer (subgroupOf h)) (ρ : N ⟶ W) [Smooth ρ.left] [Surjective ρ.left]
    (hρ : ∀ ⦃T : Over S⦄ (g g' : T ⟶ N), g ≫ ρ = g' ≫ ρ ↔ (g⁻¹ * g') ≫ c ∈ (centralizerFunctor h).obj (op T))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S) : Nat.card (W.hom.PointsOver t) = weylIndex h (Over.mk t) := by
  let T : Over S := Over.mk t
  let A : Subgroup (T ⟶ G.X) := centralizerPoints h T
  let B : Subgroup (T ⟶ G.X) := (subgroupNormalizer (subgroupOf h)).obj (op T)
  have hB (g : T ⟶ G.X) : g ∈ B ↔ ∃ l : T ⟶ N, l ≫ c = g := by
    have h1 : g ∈ (rangeFunctor c).obj (op T) ↔ g ∈ (subgroupNormalizer (subgroupOf h)).obj (op T) := by rw [hc]
    exact h1.symm
  -- the group of the points of `N`
  let ν : (T ⟶ N) → B := fun l ↦ ⟨l ≫ c, (hB _).mpr ⟨l, rfl⟩⟩
  have hν : Function.Bijective ν := by
    refine ⟨fun a b hab ↦ (cancel_mono c).mp (congrArg Subtype.val hab), fun ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨l, hl⟩ := (hB g).mp hg
    exact ⟨l, Subtype.ext hl⟩
  let e := Equiv.ofBijective ν hν
  -- the map from the cosets to the points of `W`
  have hmem (a b : T ⟶ N) : a ≫ ρ = b ≫ ρ ↔ ((ν a)⁻¹ * ν b : B) ∈ A.subgroupOf B := by
    rw [hρ, Subgroup.mem_subgroupOf]
    have h2 : (((ν a)⁻¹ * ν b : B) : T ⟶ G.X) = (a⁻¹ * b) ≫ c := by
      rw [MonObj.mul_comp, GrpObj.inv_comp]
      rfl
    rw [h2]
    rfl
  let q : B ⧸ A.subgroupOf B → W.hom.PointsOver t := Quotient.lift (fun b ↦ ⟨(e.symm b ≫ ρ).left, Over.w (e.symm b ≫ ρ)⟩) fun a b hab ↦ by
    refine Subtype.ext (congrArg CommaMorphism.left ((hmem _ _).mpr ?_))
    have h3 := QuotientGroup.leftRel_apply.mp hab
    have ha : ν (e.symm a) = a := e.apply_symm_apply a
    have hb : ν (e.symm b) = b := e.apply_symm_apply b
    rw [ha, hb]
    exact h3
  have hq : Function.Bijective q := by
    constructor
    · intro x x' hxx
      induction x using QuotientGroup.induction_on with | _ b
      induction x' using QuotientGroup.induction_on with | _ b'
      have h1 : (e.symm b ≫ ρ).left = (e.symm b' ≫ ρ).left := congrArg Subtype.val hxx
      have h2 := (hmem _ _).mp (Over.OverMorphism.ext h1)
      have ha : ν (e.symm b) = b := e.apply_symm_apply b
      have hb : ν (e.symm b') = b' := e.apply_symm_apply b'
      rw [ha, hb] at h2
      exact QuotientGroup.eq.mpr h2
    · rintro ⟨w, hw⟩
      obtain ⟨l, hl⟩ := exists_pointOver_of_surjective ρ.left w
      let l' : T ⟶ N := Over.homMk l (by
        rw [← Over.w ρ, ← Category.assoc, hl]
        exact hw)
      refine ⟨QuotientGroup.mk (ν l'), Subtype.ext ?_⟩
      have h1 : e.symm (ν l') = l' := e.symm_apply_apply l'
      change (e.symm (ν l') ≫ ρ).left = w
      rw [h1]
      exact hl
  exact (Nat.card_congr (Equiv.ofBijective q hq)).symm

/-- XI 5.10: let `H` be a subgroup of multiplicative type of a smooth affine group `G`. There are a scheme `W`, étale, separated and quasi-compact over `S`,
and a smooth surjective map `ρ : N ⟶ W` from the normalizer `N`, such that two points have the same image iff they differ by a point of the centralizer
(5.9). For `s` in `S`, let `w(s)` be the number of geometric points of the fibre of `W` at `s` (SGA: the rank of the fibre). This is the index
of the group of the points of the centralizer in the group of the points of the normalizer, over every algebraically closed field over `s`. The
function `w` is lower semicontinuous, and it is constant near `s` iff `W` is finite over a neighbourhood of `s`. -/
theorem exists_weylScheme_count (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] :
    ∃ (N : Over S) (c : N ⟶ G.X) (_ : GrpObj N) (_ : IsMonHom c) (W : Over S) (ρ : N ⟶ W), IsClosedImmersion c.left ∧
    rangeFunctor c = subgroupNormalizer (subgroupOf h) ∧ Etale W.hom ∧ IsSeparated W.hom ∧ QuasiCompact W.hom ∧ Smooth ρ.left ∧ Surjective ρ.left ∧
    (∀ ⦃T : Over S⦄ (g g' : T ⟶ N), g ≫ ρ = g' ≫ ρ ↔ (g⁻¹ * g') ≫ c ∈ (centralizerFunctor h).obj (op T)) ∧
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S), weylIndex h (Over.mk t) = W.hom.geometricFiberCard (t (closedPoint Ω))) ∧
    (∀ s : S, ∃ U : S.Opens, s ∈ U ∧ ∀ s' ∈ U, W.hom.geometricFiberCard s ≤ W.hom.geometricFiberCard s') ∧
    ∀ s : S, (∃ U : S.Opens, s ∈ U ∧ ∀ s' ∈ U, W.hom.geometricFiberCard s' = W.hom.geometricFiberCard s) ↔
      ∃ U : S.Opens, s ∈ U ∧ IsFinite (W.hom ∣_ U) := by
  obtain ⟨N, c, grp, hmon, W, ρ, hc, hNs, hrange, het, hsep, hqc, hρs, hρsurj, hρ⟩ := exists_weylScheme hH h
  have hcm : Mono c := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono c.left))
  refine ⟨N, c, grp, hmon, W, ρ, hc, hrange, het, hsep, hqc, hρs, hρsurj, hρ, fun Ω _ _ t ↦ ?_, ?_, ?_⟩
  · rw [← natCard_pointsOver_eq_weylIndex h c hrange ρ hρ t]
    exact W.hom.natCard_pointsOver' t (W.hom.finite_preimage_singleton _)
  · exact fun s ↦ SGA.SGA1.ExposeI.exists_le_geometricFiberCard W.hom s
  · exact fun s ↦ SGA.SGA1.ExposeI.exists_geometricFiberCard_eq_iff W.hom s

end SGA.SGA3.ExposeXI
