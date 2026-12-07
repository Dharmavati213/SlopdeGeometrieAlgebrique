/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import SGA.Foundations.QuasiCoherent.SchemeTheoreticImage
import SGA.SGA3.ExposeVIA.Dominant

/-!
# SGA 3, Exposé VI_A, 6.4: the closed image of a homomorphism

Let `u : H ⟶ G` be a quasi-compact homomorphism of group schemes over a field. No finiteness is assumed.

* `exists_closedImage`: 6.4, the closed image of `u` is a closed subgroup scheme `H'` of `G`, and `H ⟶ H'` is a
  schematically dominant, quasi-compact and surjective homomorphism.
* `exists_quotient_of_charZero`: 6.7 in characteristic zero, `u` is the composition of a faithfully flat
  homomorphism `H ⟶ H/N` and a closed immersion, where `N` is the kernel of `u`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

/-- Let `f` be schematically dominant and `j` a closed immersion. If `f ≫ g` factors through `j`, so does
`g`. -/
lemma exists_fac_of_isSchemeTheoreticallyDominant {S : Scheme.{u}} {X Y Z W : Over S} (f : X ⟶ Y)
    (g : Y ⟶ W) (j : Z ⟶ W) [IsSchemeTheoreticallyDominant f.left] [IsClosedImmersion j.left] (l : X ⟶ Z)
    (h : f ≫ g = l ≫ j) : ∃ m : Y ⟶ Z, m ≫ j = g := by
  have h1 : f.left ≫ g.left = l.left ≫ j.left := congrArg (·.left) h
  have h2 : j.left.ker ≤ g.left.ker := by
    have h3 : (f.left ≫ g.left).ker = g.left.ker := by
      rw [Scheme.Hom.ker_comp, f.left.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← h3, h1]
    exact Scheme.Hom.le_ker_comp _ _
  refine ⟨Over.homMk (IsClosedImmersion.lift j.left g.left h2) ?_, ?_⟩
  · rw [← Over.w j, ← Category.assoc, IsClosedImmersion.lift_fac, Over.w]
  · ext1
    exact IsClosedImmersion.lift_fac _ _ _

variable {k : Type u} [Field k] {H G : Grp (Over (Spec (.of k)))} (u : H.X ⟶ G.X) [IsMonHom u]

/-- VI_A 6.4: let `u : H ⟶ G` be a quasi-compact homomorphism of group schemes over a field. There is a closed
subgroup scheme `i : H' ⟶ G`, such that `u = u' ≫ i` for a homomorphism `u' : H ⟶ H'` which is schematically
dominant, quasi-compact and surjective. So `H'` is the closed image of `u`. -/
theorem exists_closedImage [QuasiCompact u.left] :
    ∃ (H' : Grp (Over (Spec (.of k)))) (u' : H.X ⟶ H'.X) (i : H'.X ⟶ G.X) (_ : IsMonHom u')
      (_ : IsMonHom i), u' ≫ i = u ∧ IsClosedImmersion i.left ∧
        IsSchemeTheoreticallyDominant u'.left ∧ QuasiCompact u'.left ∧ Surjective u'.left := by
  let J : Over (Spec (.of k)) := Over.mk (u.left.imageι ≫ G.X.hom)
  let i : J ⟶ G.X := Over.homMk u.left.imageι
  let r : H.X ⟶ J := Over.homMk u.left.toImage (by
    change u.left.toImage ≫ u.left.imageι ≫ G.X.hom = _
    rw [Scheme.Hom.toImage_imageι_assoc, Over.w])
  have hri : r ≫ i = u := by
    ext1
    exact u.left.toImage_imageι
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion u.left.imageι)
  have him : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  have hr : IsSchemeTheoreticallyDominant r.left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant u.left.toImage)
  have hrq : QuasiCompact r.left := inferInstanceAs (QuasiCompact u.left.toImage)
  -- the square of `r` is schematically dominant
  have hrr : IsSchemeTheoreticallyDominant (r ⊗ₘ r).left := by
    have h1 : IsSchemeTheoreticallyDominant (r ▷ H.X).left := by
      have hflat : Flat (fst J H.X).left := inferInstanceAs (Flat (pullback.fst J.hom H.X.hom))
      exact .of_isPullback (isPullback_fst_left r H.X)
    have h2 : IsSchemeTheoreticallyDominant (J ◁ r).left := by
      have hflat : Flat (snd J J).left := inferInstanceAs (Flat (pullback.snd J.hom J.hom))
      exact .of_isPullback (ExposeVIB.isPullback_whiskerLeft_snd_left J r).flip
    rw [MonoidalCategory.tensorHom_def, Over.comp_left]
    infer_instance
  -- the group law of `G` induces one on `J`
  obtain ⟨m, hm⟩ := exists_fac_of_isSchemeTheoreticallyDominant (r ⊗ₘ r) ((i ⊗ₘ i) ≫ μ[G.X]) i
    (μ[H.X] ≫ r) (by
      rw [← Category.assoc, tensorHom_comp_tensorHom, hri, Category.assoc, hri, IsMonHom.mul_hom])
  obtain ⟨n, hn⟩ := exists_fac_of_isSchemeTheoreticallyDominant r (i ≫ ι[G.X]) i (ι[H.X] ≫ r) (by
    rw [← Category.assoc, hri, Category.assoc, hri]
    have : u ≫ ι[G.X] = ι[H.X] ≫ u := by
      rw [GrpObj.inv_eq_inv (G := H.X), GrpObj.inv_comp, Category.id_comp, Hom.inv_def]
    exact this)
  have hone : (η[H.X] ≫ r) ≫ i = η[G.X] := by rw [Category.assoc, hri, IsMonHom.one_hom]
  let hJ : GrpObj J :=
    { one := η[H.X] ≫ r
      mul := m
      inv := n
      one_mul := by
        rw [← cancel_mono i, Category.assoc, hm, ← Category.assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom, hone, Category.id_comp, MonoidalCategory.tensorHom_def',
          Category.assoc, MonObj.one_mul, leftUnitor_naturality]
      mul_one := by
        rw [← cancel_mono i, Category.assoc, hm, ← Category.assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom, hone, Category.id_comp, MonoidalCategory.tensorHom_def,
          Category.assoc, MonObj.mul_one, rightUnitor_naturality]
      mul_assoc := by
        rw [← cancel_mono i, Category.assoc, hm, ← Category.assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom, hm, Category.id_comp, Category.assoc, Category.assoc, hm,
          ← Category.assoc (J ◁ m), ← id_tensorHom, tensorHom_comp_tensorHom, hm, Category.id_comp]
        have e1 : (((i ⊗ₘ i) ≫ μ[G.X]) ⊗ₘ i) = ((i ⊗ₘ i) ⊗ₘ i) ≫ μ[G.X] ▷ G.X := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
        have e2 : (i ⊗ₘ ((i ⊗ₘ i) ≫ μ[G.X])) = (i ⊗ₘ (i ⊗ₘ i)) ≫ G.X ◁ μ[G.X] := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
        rw [e1, e2, Category.assoc, Category.assoc, MonObj.mul_assoc, associator_naturality_assoc]
      left_inv := by
        rw [← cancel_mono i, Category.assoc, hm, ← Category.assoc, lift_map, hn, Category.id_comp,
          Category.assoc, hone]
        have e1 : lift (i ≫ ι[G.X]) i = i ≫ lift ι[G.X] (𝟙 G.X) := by
          rw [comp_lift, Category.comp_id]
        rw [e1, Category.assoc, GrpObj.left_inv, ← Category.assoc, toUnit_unique (i ≫ toUnit _) (toUnit _)]
      right_inv := by
        rw [← cancel_mono i, Category.assoc, hm, ← Category.assoc, lift_map, hn, Category.id_comp,
          Category.assoc, hone]
        have e1 : lift i (i ≫ ι[G.X]) = i ≫ lift (𝟙 G.X) ι[G.X] := by
          rw [comp_lift, Category.comp_id]
        rw [e1, Category.assoc, GrpObj.right_inv, ← Category.assoc,
          toUnit_unique (i ≫ toUnit _) (toUnit _)] }
  have hiM : IsMonHom i := { one_hom := hone, mul_hom := hm }
  have hrM : IsMonHom r := by
    refine { one_hom := rfl, mul_hom := ?_ }
    rw [← cancel_mono i, Category.assoc, hri, IsMonHom.mul_hom]
    have : (r ⊗ₘ r) ≫ m ≫ i = (u ⊗ₘ u) ≫ μ[G.X] := by
      rw [hm, ← Category.assoc, tensorHom_comp_tensorHom, hri]
    exact this.symm.trans (Category.assoc _ _ _).symm
  have hdom : IsDominant r.left := inferInstance
  exact ⟨Grp.mk J, r, i, hrM, hiM, hri, hi, hr, hrq,
    surjective_of_isDominant (H := Grp.mk J) (G := H) r⟩

/-- VI_A 6.7 in characteristic zero: let `u : H ⟶ G` be a quasi-compact homomorphism of group schemes over a
field of characteristic zero, with kernel `N`. Then `u = u' ≫ i`, where `i : H' ⟶ G` is a closed subgroup
scheme, and `u' : H ⟶ H'` is a faithfully flat homomorphism which identifies `H'` with the fpqc quotient
`H/N`. -/
theorem exists_quotient_of_charZero [CharZero k] [QuasiCompact u.left] {N : Over (Spec (.of k))}
    {j : N ⟶ H.X} (hN : IsPullback j (toUnit N) u η[G.X]) :
    ∃ (H' : Grp (Over (Spec (.of k)))) (u' : H.X ⟶ H'.X) (i : H'.X ⟶ G.X) (_ : IsMonHom u')
      (_ : IsMonHom i), u' ≫ i = u ∧ IsClosedImmersion i.left ∧
        IsFpqcCoequalizer (H.X ◁ j ≫ μ[H.X]) (fst H.X N) u' := by
  obtain ⟨H', u', i, hu', hi, hui, hic, hd, hq, -⟩ := exists_closedImage u
  refine ⟨H', u', i, hu', hi, hui, hic, ?_⟩
  have hdom : IsDominant u'.left := inferInstance
  have him : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  refine isFpqcCoequalizer_of_charZero u' (IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ hN.lift s.fst s.snd ?_) (fun s ↦ hN.lift_fst _ _ _) (fun s ↦ toUnit_unique _ _)
    (fun s m h₁ _ ↦ ?_)))
  · rw [← cancel_mono i, Category.assoc, hui, hN.w, Category.assoc, IsMonHom.one_hom]
  · rw [← hui, reassoc_of% s.condition, IsMonHom.one_hom]
  · refine hN.hom_ext ?_ (toUnit_unique _ _)
    rw [h₁, hN.lift_fst]

end SGA.SGA3.ExposeVIA
