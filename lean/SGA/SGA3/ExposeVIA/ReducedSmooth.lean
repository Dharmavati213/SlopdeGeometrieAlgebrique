/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.OverField
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import StacksFrontier.AlgebraicGeometry.Descent.SmoothFpqcLocalAtTarget
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# SGA 3, Exposé VI_A, 1.3.1 (2), (i) ⇒ (ii), over any field

Let `G` be a group scheme locally of finite type over a field `k` and `K` a perfect field extension
of `k` (SGA: the perfect closure). If `G ⊗_k K` is reduced, then `G` is smooth over `k`
(`smooth_of_isReduced_baseChange`): `G ⊗_k K` is smooth over the perfect field `K`
(`smooth_of_isReduced`), and smoothness descends along the faithfully flat quasi-compact morphism
`Spec K → Spec k` (Stacks 02VL). SGA allows an artinian base; this is the case of a field.

1.3.1 (1), for points given by sections: the local rings at a rational point and at the origin are
isomorphic (`nonempty_stalk_iso_of_section`); over an algebraically closed field, at every closed
point (`nonempty_stalk_iso_of_isClosed`), as SGA states it for `G ⊗ k̄`.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme

universe u

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

/-- **VI_A 1.3.1 (2), (i) ⇒ (ii)**: a group scheme locally of finite type over a field `k` is smooth
if it becomes reduced over a perfect extension `K` of `k` (for example the perfect closure). -/
theorem smooth_of_isReduced_baseChange {K : Type u} [Field K] [Algebra k K] [PerfectField K]
    [LocallyOfFiniteType G.X.hom]
    [IsReduced ((baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G).X.left] :
    Smooth G.X.hom := by
  let φ : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK := (baseChange φ).obj G
  have : LocallyOfFiniteType GK.X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom φ)
    infer_instance
  have hK : Smooth GK.X.hom := smooth_of_isReduced GK.X
  have : Flat φ := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective φ := by
    refine ⟨fun x ↦ ?_⟩
    have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    exact ⟨y, Subsingleton.elim _ _⟩
  have : QuasiCompact φ := inferInstance
  have hφ := Scheme.Hom.singleton_mem_fpqcPrecoverage φ
  let 𝒰 : Scheme.fpqcPrecoverage.ZeroHypercover.{0} (Spec (.of k)) := .singleton φ hφ
  exact MorphismProperty.IsLocalAtTarget.of_zeroHypercover (K := Scheme.fpqcPrecoverage) 𝒰
    fun _ ↦ hK

section LocalRings

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S : Scheme.{u}} {G' : Over S} [GrpObj G']

/-- **VI_A 1.3.1 (1)**, for points given by sections: for a group scheme `G` over `S`, a section
`x` and a point `s` of `S`, the local rings of `G` at `x(s)` and at `e(s)` are isomorphic (left
translation by `x` is an automorphism of `G` taking `e` to `x`). SGA states it at the closed points
of `G ⊗ k̄`, which are rational over `k̄`. -/
theorem nonempty_stalk_iso_of_section (x : 𝟙_ (Over S) ⟶ G') (s : S) :
    Nonempty (G'.left.presheaf.stalk (x.left s) ≅
      G'.left.presheaf.stalk ((η[G'] : 𝟙_ (Over S) ⟶ G').left s)) := by
  let e := (Over.forget S).mapIso (AlgebraicGeometry.GroupScheme.leftTranslation x)
  have hf : e.hom ((η[G'] : 𝟙_ (Over S) ⟶ G').left s) = x.left s := by
    have h := AlgebraicGeometry.GroupScheme.comp_leftTranslation_hom x (η[G'])
    have h1 : (η[G'] : 𝟙_ (Over S) ⟶ G') = 1 := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [h1, _root_.mul_one] at h
    change ((η[G'] : 𝟙_ (Over S) ⟶ G') ≫
      (AlgebraicGeometry.GroupScheme.leftTranslation x).hom).left s = x.left s
    rw [h1, h]
  have : IsIso (e.hom.stalkMap ((η[G'] : 𝟙_ (Over S) ⟶ G').left s)) := inferInstance
  exact ⟨(G'.left.presheaf.stalkCongr (.of_eq hf)).symm ≪≫ asIso (e.hom.stalkMap _)⟩

/-- **VI_A 1.3.1 (1)**: let `G` be a group scheme locally of finite type over an algebraically
closed field `K` (for example `G ⊗_k k̄`). For every closed point `x` of `G`, the local rings of `G`
at `x` and at the unit `e` are isomorphic: `x` is rational (mathlib's `pointOfClosedPoint`), and
left translation by it takes `e` to `x`. -/
theorem nonempty_stalk_iso_of_isClosed {K : Type u} [Field K] [IsAlgClosed K]
    (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom] (x : G.left)
    (hx : IsClosed ({x} : Set G.left)) (s : Spec (.of K)) :
    Nonempty (G.left.presheaf.stalk x ≅
      G.left.presheaf.stalk ((η[G] : 𝟙_ (Over (Spec (.of K))) ⟶ G).left s)) := by
  let σ : 𝟙_ (Over (Spec (.of K))) ⟶ G :=
    Over.homMk (pointOfClosedPoint G.hom x hx) (pointOfClosedPoint_comp G.hom x hx)
  have hσ : σ.left s = x := pointOfClosedPoint_apply G.hom x hx s
  rw [← hσ]
  exact nonempty_stalk_iso_of_section σ s

end LocalRings

end SGA.SGA3.ExposeVIA
