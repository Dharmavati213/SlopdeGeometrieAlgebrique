/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.KernelOverField
import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiFinite
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.BaseChangeLocus

/-!
# Quasi-finite and unramified homomorphisms, in terms of the kernel

Let `u : G ⟶ H` be a homomorphism of group schemes over any base, locally of finite type, with
kernel `N`.

* `GroupScheme.locallyQuasiFinite_iff_kernel`: `u` is locally quasi-finite iff `N` is.
* `GroupScheme.unramified_iff_kernel`: `u` is unramified iff `N` is.

Both conditions on points are compatible with every base change. So one may replace `u` by its base
change along itself, which is the projection `G × N ⟶ G`.

Also, over a field:

* `GroupScheme.kernel_of_fiber`: properties of one fibre of `u` are properties of the kernel.

## References

* SGA 3, Exposé VI_B, 1.4, 1.4.1 and 2.8.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Topology

namespace AlgebraicGeometry

/-- Being quasi-finite at a point is compatible with every base change. -/
lemma quasiFiniteAt_iff_of_isPullback {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {q : Y' ⟶ Y} (h : IsPullback p f' f q) [LocallyOfFiniteType f] (x' : X') :
    quasiFiniteAt f' x' ↔ quasiFiniteAt f (p x') := by
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback h ‹_›
  rw [quasiFiniteAt_iff_fiberDimensionAt_eq_zero f' x',
    quasiFiniteAt_iff_fiberDimensionAt_eq_zero f (p x'),
    topologicalKrullDimAt_fiber_eq_of_isPullback h x']

/-- A morphism which is quasi-finite at every point is locally quasi-finite. -/
lemma locallyQuasiFinite_of_forall {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ x, quasiFiniteAt f x) : LocallyQuasiFinite f := by
  exact HoldsAt.forall_iff.mp fun x ↦
    ⟨quasiFiniteLocus f, (mem_quasiFiniteLocus_iff f x).mpr (h x), inferInstance⟩

namespace GroupScheme

section Base

variable {S : Scheme.{u}} {N G H : Over S} [GrpObj G] [GrpObj H] {u : G ⟶ H} [IsMonHom u]
  {i : N ⟶ G}

omit [IsMonHom u] in
/-- Every point of `G` is the product of itself and the unit of the kernel. -/
lemma exists_whiskerLeft_mul_eq (hN : IsPullback i (toUnit N) u η[H]) [IsMonHom u] (x : G.left) :
    ∃ p : (G ⊗ N).left, (G ◁ i ≫ μ[G]).left p = x := by
  let e : 𝟙_ (Over S) ⟶ N := hN.lift η[G] (𝟙 _) (by rw [IsMonHom.one_hom, Category.id_comp])
  have he : e ≫ i = η[G] := hN.lift_fst _ _ _
  refine ⟨(lift (𝟙 G) (toUnit G ≫ e)).left x, ?_⟩
  have h : lift (𝟙 G) (toUnit G ≫ e) ≫ G ◁ i ≫ μ[G] = 𝟙 G := by
    rw [← Category.assoc, lift_whiskerLeft, Category.assoc, he]
    exact MonObj.lift_comp_one_right _ _
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]
  rfl

/-- A homomorphism of group schemes, locally of finite type, is locally quasi-finite iff its kernel
is. -/
theorem locallyQuasiFinite_iff_kernel [LocallyOfFiniteType u.left]
    (hN : IsPullback i (toUnit N) u η[H]) :
    LocallyQuasiFinite u.left ↔ LocallyQuasiFinite N.hom := by
  refine ⟨fun h ↦ kernel_of_prop @LocallyQuasiFinite hN h, fun h ↦ ?_⟩
  refine locallyQuasiFinite_of_forall _ fun x ↦ ?_
  obtain ⟨p, rfl⟩ := exists_whiskerLeft_mul_eq hN x
  rw [← quasiFiniteAt_iff_of_isPullback (isPullback_kernel_left hN)]
  have h1 : LocallyQuasiFinite (fst G N).left := fst_left_of_prop @LocallyQuasiFinite h
  have h2 : LocallyOfFiniteType (fst G N).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (isPullback_kernel_left hN) ‹_›
  exact ⟨finiteTypeAt_of_locallyOfFiniteType _ p, (fst G N).left.quasiFiniteAt p⟩

/-- A homomorphism of group schemes, locally of finite type, is unramified iff its kernel is. -/
theorem unramified_iff_kernel [LocallyOfFiniteType u.left]
    (hN : IsPullback i (toUnit N) u η[H]) :
    Unramified u.left ↔ Unramified N.hom := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · exact (unramifiedAt_iff_of_isPullback (isPullback_kernel_hom hN) x).mp
      (Unramified.unramifiedAt _)
  · obtain ⟨p, rfl⟩ := exists_whiskerLeft_mul_eq hN x
    have h1 : LocallyOfFiniteType N.hom := kernel_of_prop @LocallyOfFiniteType hN ‹_›
    rw [unramifiedAt_iff_of_isPullback (isPullback_kernel_left hN)]
    exact (unramifiedAt_iff_of_isPullback
      (IsPullback.of_hasPullback G.hom N.hom).flip p).mp (Unramified.unramifiedAt _)

omit [GrpObj H] in
/-- Let `x` be a section of `G`. The kernel of `u` is the fibre of `u` at `u(x)`. -/
lemma isPullback_kernel_translate [GrpObj H] (hN : IsPullback i (toUnit N) u η[H]) [IsMonHom u]
    (x : 𝟙_ (Over S) ⟶ G) :
    IsPullback (i ≫ (leftTranslation x).hom) (toUnit N) u (x ≫ u) := by
  have h1 : IsPullback (leftTranslation x).hom u u (leftTranslation (x ≫ u)).hom :=
    IsPullback.of_horiz_isIso ⟨leftTranslation_hom_comp u x⟩
  have h2 := hN.paste_horiz h1
  have h3 : (η[H] : 𝟙_ (Over S) ⟶ H) ≫ (leftTranslation (x ≫ u)).hom = x ≫ u := by
    rw [comp_leftTranslation_hom]
    have : (η[H] : 𝟙_ (Over S) ⟶ H) = 1 := by
      rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [this, _root_.mul_one]
  rwa [h3] at h2

end Base

section Field

variable {k : Type u} [Field k] {G H N : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] {u : G ⟶ H} [IsMonHom u] {i : N ⟶ G}

/-- Over a field, let `u : G ⟶ H` be a homomorphism of group schemes, with `G` locally of finite
type. If one nonempty fibre of `u` has a property which is stable under base change and descends
along faithfully flat quasi-compact morphisms, then the kernel of `u` has this property. -/
theorem kernel_of_fiber (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hN : IsPullback i (toUnit N) u η[H]) (x₀ : G.left)
    (hx : P (u.left.fiberToSpecResidueField (u.left x₀))) : P N.hom := by
  let h := u.left x₀
  let K := AlgebraicClosure (H.left.residueField h)
  let c : Spec (.of K) ⟶ Spec (H.left.residueField h) :=
    Spec.map (CommRingCat.ofHom (algebraMap (H.left.residueField h) K))
  let a : Spec (.of K) ⟶ H.left := c ≫ H.left.fromSpecResidueField h
  let f : Spec (.of K) ⟶ Spec (.of k) := a ≫ H.hom
  let _ : GrpObj ((Over.pullback f).obj G) := GroupScheme.grpObjPullbackObj f G
  let _ : GrpObj ((Over.pullback f).obj H) := GroupScheme.grpObjPullbackObj f H
  let v : (Over.pullback f).obj G ⟶ (Over.pullback f).obj H := (Over.pullback f).map u
  have hvm : IsMonHom v := GroupScheme.isMonHom_pullback_map f u
  have hsq := isPullback_pullback_map_left f u
  -- the point `h`, with values in `K`
  let b : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback f).obj H :=
    Over.homMk (pullback.lift a (𝟙 _) (by rw [Category.id_comp])) (pullback.lift_snd _ _ _)
  have hb : b.left ≫ pullback.fst H.hom f = a := pullback.lift_fst _ _ _
  -- the fibre of `u` at this point
  have hfib : IsPullback (pullback.fst v.left b.left ≫ pullback.fst G.hom f)
      (pullback.snd v.left b.left) u.left a := by
    have := (IsPullback.of_hasPullback v.left b.left).paste_horiz hsq
    rwa [hb] at this
  have hcart : IsPullback (pullback.fst u.left (H.left.fromSpecResidueField h))
      (u.left.fiberToSpecResidueField h) u.left (H.left.fromSpecResidueField h) :=
    IsPullback.of_hasPullback _ _
  have hfib' := IsPullback.of_right' hfib hcart
  have hPfib : P (pullback.snd v.left b.left) := MorphismProperty.of_isPullback hfib' hx
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  -- it has a rational point
  obtain ⟨y, hy⟩ : ∃ y : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback f).obj G, y ≫ v = b := by
    have hv : LocallyOfFiniteType v.left := by
      have : LocallyOfFiniteType (v.left ≫ ((Over.pullback f).obj H).hom) := by
        rw [Over.w]
        exact hG
      exact locallyOfFiniteType_of_comp v.left ((Over.pullback f).obj H).hom
    let F : Over (Spec (.of K)) := Over.mk (pullback.snd v.left b.left)
    have hF : LocallyOfFiniteType F.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd v.left b.left))
    have hFne : Nonempty F.left := by
      have : Subsingleton (Spec (H.left.residueField h)) :=
        inferInstanceAs (Subsingleton (PrimeSpectrum _))
      obtain ⟨z, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hfib'
        (u.left.asFiber x₀) (⊥ : PrimeSpectrum K) (Subsingleton.elim _ _)
      exact ⟨z⟩
    obtain ⟨z, -⟩ := exists_pt_mem (G := F) isOpen_univ Set.univ_nonempty
    have hz : z.left ≫ pullback.snd v.left b.left = 𝟙 _ := Over.w z
    refine ⟨Over.homMk (z.left ≫ pullback.fst v.left b.left) ?_, ?_⟩
    · rw [Category.assoc, ← Over.w v, pullback.condition_assoc, reassoc_of% hz]
      exact Over.w b
    · ext1
      change (z.left ≫ pullback.fst v.left b.left) ≫ v.left = b.left
      rw [Category.assoc, pullback.condition, reassoc_of% hz]
  have h1 : IsPullback _ ((toUnit ((Over.pullback f).obj N)).left) v.left (y ≫ v).left :=
    (isPullback_kernel_translate (isPullback_kernel_baseChange hN f) y).map (Over.forget _)
  rw [hy] at h1
  have hNK : P (pullback.snd N.hom f) := by
    have h2 : P (toUnit ((Over.pullback f).obj N)).left := by
      rw [← h1.isoPullback_hom_snd]
      exact (P.cancel_left_of_respectsIso _ _).mpr hPfib
    have h3 : (toUnit ((Over.pullback f).obj N)).left = pullback.snd N.hom f :=
      (Category.comp_id _).symm.trans (Over.w (toUnit ((Over.pullback f).obj N)))
    rwa [← h3]
  refine MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
    (IsPullback.of_hasPullback N.hom f).flip ⟨⟨?_, ?_⟩, ?_⟩ hNK
  · exact inferInstanceAs (Surjective f)
  · exact inferInstanceAs (Flat f)
  · exact inferInstanceAs (QuasiCompact f)

end Field

end GroupScheme

end AlgebraicGeometry
