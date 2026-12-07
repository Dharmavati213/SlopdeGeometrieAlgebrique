/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstantAlongSpecializations
import SGA.SGA1.ExposeXIII.SpecializationFiniteStalks

/-!
# SGA 1, Exposé XIII, 2.4 2): sheaves that are locally constant along strata

* `isLocallyConstantFiniteSheaf_of_isGoodAt`: let `t : T ⟶ X`. If, near each point of the image of `t`, finitely many sections of `B` represent each germ at
  the points of the image exactly once, then `t^* B` is locally constant with finite values.
* `isConstructibleSheaf_of_strata`: a sheaf on an affine scheme is constructible, if it is locally constant with finite values on the strata given by finitely
  many functions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

section Good

variable {X T : Scheme.{u}} (t : T ⟶ X) {B : Sheaf X.smallEtaleTopology (Type u)} {W : X.Etale} {E : Type u} {x : E → B.obj.obj (op W)}

/-- The inverse image of a good family is good, at the points that go to good points. -/
lemma IsGoodAt.pullback {p : ((Scheme.Etale.pullback t).obj W).left} (h : IsGoodAt x (pullback.fst W.hom t p)) :
    IsGoodAt (A := (etalePullback t).obj B) (fun e ↦ (sheafUnitMap t B).family W (x e)) p := by
  let κ := geometricPointAt _ p
  have hκ : κ (closedPoint _) = p := (κ.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt p)
  let V := (Scheme.Etale.pullback t).obj W
  let m := κ ≫ V.hom
  have hVh : V.hom ≫ t = pullback.fst W.hom t ≫ W.hom := pullback.condition.symm
  have hκV : κ ≫ V.hom = (Scheme.Etale.top (Spec (.of _))).hom ≫ m := (Category.id_comp _).symm
  have hκW : (κ ≫ pullback.fst W.hom t) ≫ W.hom = (Scheme.Etale.top (Spec (.of _))).hom ≫ m ≫ t := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [Category.assoc, hVh]
  let Θ := sheafUnitMap t B
  let Θ' := sheafUnitMap m ((etalePullback t).obj B)
  have H := (isInverseImage_sheafUnitMap t B).comp (isInverseImage_sheafUnitMap m ((etalePullback t).obj B)) (m ≫ t) rfl
  have hb := bijective_of_isGoodAt H (κ ≫ pullback.fst W.hom t) hκW (by
    rw [Scheme.Hom.comp_apply, hκ]
    exact h)
  refine isGoodAt_of_bijective (isInverseImage_sheafUnitMap m ((etalePullback t).obj B)) κ hκV ?_ hκ
  have e₁ (e : E) : (Θ.comp Θ' (m ≫ t) rfl).app (W := W) (V := Scheme.Etale.top (Spec (.of _))) (κ ≫ pullback.fst W.hom t) hκW (x e) =
      Θ'.app (W := V) (V := Scheme.Etale.top (Spec (.of _))) κ hκV (Θ.family W (x e)) :=
    Θ.comp_app (V := V) (N := Scheme.Etale.top (Spec (.of _))) Θ' (m ≫ t) rfl (pullback.fst W.hom t) pullback.condition κ hκV _ hκW rfl (x e)
  rw [← funext e₁]
  exact hb

/-- If, near each point of the image of `t`, finitely many sections of `B` represent each germ at the points of the image exactly once, then `t^* B` is
locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_of_isGoodAt (h : ∀ z : T, ∃ (W : X.Etale) (w : W.left) (E : Type u) (_ : Finite E) (x : E → B.obj.obj (op W)),
    W.hom w = t z ∧ ∀ w' : W.left, W.hom w' ∈ Set.range t → IsGoodAt x w') : IsLocallyConstantFiniteSheaf ((etalePullback t).obj B) := fun z ↦ by
  obtain ⟨W, w, E, hE, x, hw, hx⟩ := h z
  have hW : Etale W.hom := W.prop
  obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := t) w z hw
  let V := (Scheme.Etale.pullback t).obj W
  have hV : Etale V.hom := V.prop
  have hgood (p : V.left) : IsGoodAt (A := (etalePullback t).obj B) (fun e ↦ (sheafUnitMap t B).family W (x e)) p :=
    IsGoodAt.pullback t (hx _ ⟨pullback.snd W.hom t p, by
      refine (Scheme.Hom.comp_apply (pullback.snd W.hom t) t p).symm.trans (Eq.trans ?_ (Scheme.Hom.comp_apply (pullback.fst W.hom t) W.hom p))
      exact congrArg (fun q : pullback W.hom t ⟶ X ↦ q p) (pullback.condition (f := W.hom) (g := t)).symm⟩)
  obtain ⟨i⟩ := nonempty_iso_constantSheaf_of_forall_isGoodAt (A := (etalePullback t).obj B) (v := V.hom)
    (x := fun e ↦ (sheafUnitMap t B).family W (x e)) (V := V) (𝟙 V) fun p ↦ hgood p
  exact ⟨V.left, V.hom, hV, y, hy, E, hE, ⟨i⟩⟩

end Good

section Strata

variable {X : Scheme.{u}} {κ : Type} (g : κ → Γ(X, ⊤))

/-- The points where exactly the functions `g_k` with `k ∈ M` are invertible. -/
def unitStratum (M : Set κ) : Set X := {x | ∀ k, x ∈ X.basicOpen (g k) ↔ k ∈ M}

variable [Finite κ] [IsAffine X]

lemma isConstructible_unitStratum (M : Set κ) : Topology.IsConstructible (unitStratum g M) := by
  have hb (k : κ) : Topology.IsConstructible (X.basicOpen (g k) : Set X) :=
    ((isAffineOpen_top X).basicOpen (g k)).isCompact.isConstructible (X.basicOpen (g k)).2
  have h : unitStratum g M = ⋂ k, {x | x ∈ X.basicOpen (g k) ↔ k ∈ M} := by
    ext x
    simp [unitStratum]
  rw [h]
  refine .iInter fun k ↦ ?_
  by_cases hk : k ∈ M
  · simpa [hk] using hb k
  · have h₁ : {x | x ∈ X.basicOpen (g k) ↔ k ∈ M} = (X.basicOpen (g k) : Set X)ᶜ := by
      ext x
      simp [hk]
    rw [h₁, Topology.isConstructible_compl]
    exact hb k

omit [IsAffine X] in
/-- A stratum is the image of an immersion. -/
lemma exists_isImmersion_range_eq_unitStratum (M : Set κ) : ∃ (T : Scheme.{u}) (t : T ⟶ X), IsImmersion t ∧ Set.range t = unitStratum g M := by
  have hM : Finite M := inferInstance
  let O : X.Opens := ⨅ k : M, X.basicOpen (g k)
  let Z : Set X := ⋂ k : (Mᶜ : Set κ), (X.basicOpen (g k) : Set X)ᶜ
  have hZ : IsClosed Z := isClosed_iInter fun k ↦ (X.basicOpen (g k)).2.isClosed_compl
  let Z' : TopologicalSpace.Closeds (O : Scheme.{u}) := ⟨O.ι ⁻¹' Z, hZ.preimage O.ι.continuous⟩
  let J := Scheme.IdealSheafData.vanishingIdeal Z'
  refine ⟨J.subscheme, J.subschemeι ≫ O.ι, inferInstance, ?_⟩
  have hr : Set.range J.subschemeι = O.ι ⁻¹' Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hr, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  ext x
  have hO : x ∈ (O : Set X) ↔ ∀ k ∈ M, x ∈ X.basicOpen (g k) := by
    rw [Opens.coe_iInf, Set.mem_iInter]
    exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k.1 k.2⟩
  have hZ' : x ∈ Z ↔ ∀ k, k ∉ M → x ∉ X.basicOpen (g k) := by
    rw [Set.mem_iInter]
    exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k.1 k.2⟩
  rw [Set.mem_inter_iff, hO, hZ']
  refine ⟨fun h k ↦ ⟨fun hx ↦ ?_, h.2 k⟩, fun h ↦ ⟨fun k hk hx ↦ ?_, fun k hk ↦ (h k).2 hk⟩⟩
  · by_contra hk
    exact h.1 k hk hx
  · exact hk ((h k).1 hx)

/-- A sheaf on an affine scheme is constructible, if it is locally constant with finite values on the strata given by finitely many functions. -/
theorem isConstructibleSheaf_of_strata {B : Sheaf X.smallEtaleTopology (Type u)} (h : ∀ (M : Set κ) (T : Scheme.{u}) (t : T ⟶ X), IsImmersion t →
    Set.range t = unitStratum g M → IsLocallyConstantFiniteSheaf ((etalePullback t).obj B)) : IsConstructibleSheaf B := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set κ)
  choose T t ht hr using fun M ↦ exists_isImmersion_range_eq_unitStratum g M
  refine ⟨n, fun j ↦ T (e.symm j), fun j ↦ t (e.symm j), fun j ↦ ht _, fun j ↦ ?_, fun j k hjk ↦ ?_, ?_, fun j ↦ h _ _ _ (ht _) (hr _)⟩
  · rw [hr]
    exact isConstructible_unitStratum g _
  · change Disjoint (Set.range (t (e.symm j))) (Set.range (t (e.symm k)))
    rw [hr, hr, Set.disjoint_left]
    intro x hx hx'
    exact hjk (e.symm.injective (Set.ext fun i ↦ (hx i).symm.trans (hx' i)))
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨e {k | x ∈ X.basicOpen (g k)}, ?_⟩
    rw [hr, Equiv.symm_apply_apply]
    exact fun k ↦ Iff.rfl

end Strata

end SGA.SGA1.ExposeXIII
