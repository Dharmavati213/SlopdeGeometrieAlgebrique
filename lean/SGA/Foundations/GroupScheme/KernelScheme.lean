/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import SGA.Foundations.GroupScheme.Basic
import SGA.Foundations.GroupScheme.Quotient

/-!
# Kernels of homomorphisms of group schemes

* `GroupScheme.IsKernel i u`: the homomorphism `i : K ⟶ G` is the kernel of `u : G ⟶ H`.
* `GroupScheme.exists_isKernel`: kernels exist.
* `GroupScheme.IsKernel.baseChange`: kernels commute with base change.
* `GroupScheme.IsKernel.iso`: the kernel is unique.

## References

* SGA 3, Exposé I, 2.3.6.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

variable {S S' : Scheme.{u}} {K K' G H : Grp (Over S)}

/-- The homomorphism `i : K ⟶ G` is the kernel of `u : G ⟶ H`: the square formed by `i`, `u` and the unit section
of `H` is cartesian. -/
def IsKernel (i : K ⟶ G) (u : G ⟶ H) : Prop :=
  IsPullback i.hom.hom (toUnit K.X) u.hom.hom η[H.X]

variable {i : K ⟶ G} {i' : K' ⟶ G} {u : G ⟶ H}

lemma comp_eq_one_iff {T : Over S} (x : T ⟶ G.X) :
    x ≫ u.hom.hom = 1 ↔ x ≫ u.hom.hom = toUnit T ≫ η[H.X] := Iff.rfl

/-- The identification `G_T(X) = G(X)` is functorial in `G`. -/
lemma pointsMulEquiv_comp_map (f : S' ⟶ S) (u : G ⟶ H) {X : Over S'} (x : X ⟶ (Over.pullback f).obj G.X) :
    pointsMulEquiv f H.X X (x ≫ (Over.pullback f).map u.hom.hom) =
      pointsMulEquiv f G.X X x ≫ u.hom.hom := by
  ext
  have h := (isPullback_pullback_map_left f u.hom.hom).w
  exact (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)

namespace IsKernel

lemma comp_eq_one (h : IsKernel i u) {T : Over S} (y : T ⟶ K.X) : (y ≫ i.hom.hom) ≫ u.hom.hom = 1 := by
  have hw : i.hom.hom ≫ u.hom.hom = toUnit K.X ≫ η[H.X] := CommSq.w (IsPullback.toCommSq h)
  rw [Category.assoc, hw, ← Category.assoc, Hom.one_def, toUnit_unique (y ≫ toUnit _) (toUnit _)]

/-- The points of the kernel. -/
lemma exists_fac (h : IsKernel i u) {T : Over S} (x : T ⟶ G.X) (hx : x ≫ u.hom.hom = 1) :
    ∃ y : T ⟶ K.X, y ≫ i.hom.hom = x :=
  ⟨IsPullback.lift h x (toUnit T) hx, IsPullback.lift_fst ..⟩

lemma mono_hom (h : IsKernel i u) : Mono i.hom.hom :=
  ⟨fun _ _ e ↦ IsPullback.hom_ext h e (toUnit_unique _ _)⟩

lemma mono (h : IsKernel i u) : Mono i :=
  ⟨fun _ _ e ↦ Grp.hom_ext _ _ (IsPullback.hom_ext h congr(($(e)).hom.hom) (toUnit_unique _ _))⟩

/-- A homomorphism which is a monomorphism and whose points are the points with trivial image is the kernel. -/
lemma of_points [Mono i.hom.hom] (h₁ : i.hom.hom ≫ u.hom.hom = 1)
    (h₂ : ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), x ≫ u.hom.hom = 1 → ∃ y : T ⟶ K.X, y ≫ i.hom.hom = x) :
    IsKernel i u := by
  have hex {T : Over S} (a : T ⟶ G.X) (b : T ⟶ 𝟙_ (Over S)) (e : a ≫ u.hom.hom = b ≫ η[H.X]) :
      ∃ y : T ⟶ K.X, y ≫ i.hom.hom = a :=
    h₂ a (e.trans (congrArg (· ≫ η[H.X]) (toUnit_unique _ _)))
  refine IsPullback.of_isLimit' ⟨h₁⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ (hex s.fst s.snd s.condition).choose)
    (fun s ↦ (hex s.fst s.snd s.condition).choose_spec)
    (fun s ↦ toUnit_unique _ _) (fun s m e₁ _ ↦ ?_))
  rw [← cancel_mono i.hom.hom, e₁, (hex s.fst s.snd s.condition).choose_spec]

/-- The kernel is unique up to a unique isomorphism. -/
lemma exists_iso (h : IsKernel i u) (h' : IsKernel i' u) : ∃ e : K ≅ K', e.hom ≫ i' = i := by
  have := h.mono_hom
  have := h'.mono_hom
  have hiu : i.hom.hom ≫ u.hom.hom = 1 := by
    have := h.comp_eq_one (𝟙 _)
    rwa [Category.id_comp] at this
  have hiu' : i'.hom.hom ≫ u.hom.hom = 1 := by
    have := h'.comp_eq_one (𝟙 _)
    rwa [Category.id_comp] at this
  obtain ⟨a, ha⟩ := h'.exists_fac i.hom.hom hiu
  obtain ⟨b, hb⟩ := h.exists_fac i'.hom.hom hiu'
  let e : K.X ≅ K'.X := ⟨a, b, by rw [← cancel_mono i.hom.hom, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono i'.hom.hom, Category.assoc, ha, hb, Category.id_comp]⟩
  have hmon : IsMonHom e.hom := by
    constructor
    · rw [← cancel_mono i'.hom.hom, Category.assoc]
      change η[K.X] ≫ a ≫ _ = _
      rw [ha, IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono i'.hom.hom, Category.assoc, Category.assoc]
      change μ[K.X] ≫ a ≫ _ = (a ⊗ₘ a) ≫ _
      rw [ha, IsMonHom.mul_hom, IsMonHom.mul_hom, ← Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom, ha]
  exact ⟨Grp.mkIso' e, Grp.hom_ext _ _ ha⟩

/-- Kernels can be computed after replacing `G` and `H` by isomorphic groups. -/
lemma of_iso (h : IsKernel i u) {G₁ H₁ : Grp (Over S)} {u₁ : G₁ ⟶ H₁} (e : G ≅ G₁) (e' : H ≅ H₁)
    (hu : u = e.hom ≫ u₁ ≫ e'.inv) : IsKernel (i ≫ e.hom) u₁ := by
  have := h.mono_hom
  have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  have : Mono (i ≫ e.hom).hom.hom := inferInstanceAs (Mono (i.hom.hom ≫ e.hom.hom.hom))
  have hu' : e.hom.hom.hom ≫ u₁.hom.hom = u.hom.hom ≫ e'.hom.hom.hom := by
    have : e.hom ≫ u₁ = u ≫ e'.hom := by rw [hu, Category.assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]
    exact congr(($(this)).hom.hom)
  refine of_points ?_ fun T x hx ↦ ?_
  · have hiu : i.hom.hom ≫ u.hom.hom = 1 := by
      have := h.comp_eq_one (𝟙 _)
      rwa [Category.id_comp] at this
    change (i.hom.hom ≫ e.hom.hom.hom) ≫ u₁.hom.hom = 1
    rw [Category.assoc, hu', ← Category.assoc, hiu, MonObj.one_comp]
  · have h1 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
    have h2 : e'.hom.hom.hom ≫ e'.inv.hom.hom = 𝟙 _ := congr(($(e'.hom_inv_id)).hom.hom)
    have h3 : x ≫ e.inv.hom.hom ≫ u.hom.hom = 1 := by
      have : u.hom.hom = (u.hom.hom ≫ e'.hom.hom.hom) ≫ e'.inv.hom.hom := by
        rw [Category.assoc, h2, Category.comp_id]
      rw [this, ← hu', Category.assoc, reassoc_of% h1, reassoc_of% hx, MonObj.one_comp]
    obtain ⟨y, hy⟩ := h.exists_fac (x ≫ e.inv.hom.hom) (by rwa [Category.assoc])
    refine ⟨y, ?_⟩
    change y ≫ i.hom.hom ≫ e.hom.hom.hom = x
    rw [reassoc_of% hy, h1, Category.comp_id]

/-- Kernels commute with base change. -/
lemma baseChange (h : IsKernel i u) (f : S' ⟶ S) :
    IsKernel ((GroupScheme.baseChange f).map i) ((GroupScheme.baseChange f).map u) := by
  have hm : Mono ((Over.pullback f).map i.hom.hom) := by
    have := h.mono_hom
    infer_instance
  have : Mono ((GroupScheme.baseChange f).map i).hom.hom := hm
  refine of_points ?_ fun T x hx ↦ ?_
  · change (Over.pullback f).map i.hom.hom ≫ (Over.pullback f).map u.hom.hom = 1
    have hiu : i.hom.hom ≫ u.hom.hom = 1 := by
      have := h.comp_eq_one (𝟙 _)
      rwa [Category.id_comp] at this
    rw [← Functor.map_comp, hiu]
    exact Functor.map_one (F := Over.pullback f) (X := K.X) (M := H.X)
  · have h0 : pointsMulEquiv f G.X T x ≫ u.hom.hom = 1 :=
      (pointsMulEquiv_comp_map f u x).symm.trans
        ((congrArg (pointsMulEquiv f H.X T) hx).trans (map_one (pointsMulEquiv f H.X T)))
    obtain ⟨y, hy⟩ := h.exists_fac _ h0
    refine ⟨(pointsMulEquiv f K.X T).symm y, (pointsMulEquiv f G.X T).injective ?_⟩
    refine (pointsMulEquiv_comp_map f i _).trans ?_
    rw [MulEquiv.apply_symm_apply, hy]

end IsKernel

/-- Kernels exist. -/
lemma exists_isKernel (u : G ⟶ H) : ∃ (K : Grp (Over S)) (i : K ⟶ G), IsKernel i u := by
  refine ⟨pullback u (Grp.ofHom η[H.X]), pullback.fst _ _, ?_⟩
  have h := (IsPullback.of_hasPullback u (Grp.ofHom η[H.X])).map (Grp.forget (Over S))
  have e : (Grp.forget (Over S)).map (pullback.snd u (Grp.ofHom η[H.X])) = toUnit _ := toUnit_unique _ _
  rwa [e] at h

end AlgebraicGeometry.GroupScheme
