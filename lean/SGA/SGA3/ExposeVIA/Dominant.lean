/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.Supplements
import SGA.SGA3.ExposeVIB.IdentityComponent
import SGA.Foundations.GroupScheme.FpqcQuotient
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.GenericPoints

/-!
# SGA 3, Exposé VI_A, 6.2: dominant homomorphisms of group schemes over a field

Let `u : G ⟶ H` be a quasi-compact dominant homomorphism of group schemes over a field. No finiteness is
assumed for `G` and `H`.

* `surjective_of_isDominant`: 6.2 (i), `u` is surjective.
* `flat_of_isDominant`: 6.2 (ii), if `H` is reduced, `u` is flat. So `u` is faithfully flat.
* `isFpqcCoequalizer_of_isDominant`: if `H` is reduced and `N` is the kernel of `u`, then `H` is the fpqc
  quotient `G/N`. This is 6.7 in this case; in characteristic zero every `H` is reduced (6.9).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] {G H : Grp (Over (Spec (.of k)))} (u : G.X ⟶ H.X) [IsMonHom u]

omit [IsMonHom u] in
/-- Over a field, two points of `G` and `H` can be lifted to a product: let `f, g` be morphisms `X ⟶ X'`
and `Y ⟶ Y'` of schemes over a field, and `v` a point of `X' × Y'` whose projections are images of points
of `X` and `Y`. Then `v` is the image of a point of `X × Y`. -/
lemma exists_tensorHom_eq {X X' Y Y' : Over (Spec (.of k))} (f : X ⟶ X') (g : Y ⟶ Y')
    (v : (X' ⊗ Y').left) (h₁ : (fst X' Y').left v ∈ Set.range f.left)
    (h₂ : (snd X' Y').left v ∈ Set.range g.left) :
    ∃ w : (X ⊗ Y).left, (f ⊗ₘ g).left w = v := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨q, -, hq⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (isPullback_fst_left f Y') a v ha
  have hqb : (snd X Y').left q = g.left b := by
    rw [hb, ← hq, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerRight_snd]
  obtain ⟨r, hr, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (ExposeVIB.isPullback_whiskerLeft_snd_left X g) q b hqb
  refine ⟨r, ?_⟩
  rw [← hq, ← hr, ← Scheme.Hom.comp_apply, ← Over.comp_left, MonoidalCategory.tensorHom_def']

/-- VI_A 6.2 (i): a quasi-compact dominant homomorphism of group schemes over a field is surjective. -/
theorem surjective_of_isDominant [QuasiCompact u.left] [IsDominant u.left] : Surjective u.left := by
  have hgen := (isDominant_iff_genericPoints_subset_range u.left).mp ‹_›
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨v, hv, h1, h2⟩ := exists_mul_eq_of_maximal H h
  obtain ⟨w, hw⟩ := exists_tensorHom_eq u u v (hgen h1) (hgen h2)
  refine ⟨μ[G.X].left w, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsMonHom.mul_hom, Over.comp_left,
    Scheme.Hom.comp_apply, hw, hv]

/-- VI_A 6.2 (ii): a quasi-compact dominant homomorphism of group schemes over a field, with reduced
target, is flat. With (i), it is faithfully flat. -/
theorem flat_of_isDominant [QuasiCompact u.left] [IsDominant u.left] [IsReduced H.X.left] :
    Flat u.left := by
  have hgen := (isDominant_iff_genericPoints_subset_range u.left).mp ‹_›
  let C := (⟨irreducibleComponent (identityPoint k H),
    irreducibleComponent_mem_irreducibleComponents _⟩ : irreducibleComponents H.X.left)
  obtain ⟨x, hx⟩ := hgen (genericPoints.ofComponent C).2
  exact flat_of_genericPoint_mem_range u (x := x) (hx ▸ (genericPoints.ofComponent C).2)

/-- VI_A 6.7, for a dominant homomorphism with reduced target: let `u : G ⟶ H` be a quasi-compact
dominant homomorphism of group schemes over a field, with `H` reduced and with kernel `N`. Then `H` is the
fpqc quotient of `G` by `N`. -/
theorem isFpqcCoequalizer_of_isDominant [QuasiCompact u.left] [IsDominant u.left]
    [IsReduced H.X.left] {N : Over (Spec (.of k))} {i : N ⟶ G.X}
    (hN : IsPullback i (toUnit N) u η[H.X]) :
    IsFpqcCoequalizer (G.X ◁ i ≫ μ[G.X]) (fst G.X N) u :=
  isFpqcCoequalizer_of_kernel hN (flat_of_isDominant u) ‹_› (surjective_of_isDominant u)

/-- VI_A 6.6 and 6.7 in characteristic zero: let `u : G ⟶ H` be a quasi-compact dominant homomorphism of
group schemes over a field of characteristic zero, with kernel `N`. Then `u` is faithfully flat, and `H` is
the fpqc quotient of `G` by `N`. -/
theorem isFpqcCoequalizer_of_charZero [CharZero k] [QuasiCompact u.left] [IsDominant u.left]
    {N : Over (Spec (.of k))} {i : N ⟶ G.X} (hN : IsPullback i (toUnit N) u η[H.X]) :
    IsFpqcCoequalizer (G.X ◁ i ≫ μ[G.X]) (fst G.X N) u :=
  have := isReduced_left_of_charZero H
  isFpqcCoequalizer_of_isDominant u hN

end SGA.SGA3.ExposeVIA
