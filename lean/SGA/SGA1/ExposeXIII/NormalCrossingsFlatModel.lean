/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitFlat
import SGA.SGA1.ExposeXIII.NormalCrossingsNoetherianModel

/-!
# SGA 1, Exposé XIII: a divisor with normal crossings in a proper flat scheme comes from a noetherian base

The same as `NormalCrossingsNoetherianModel`, with "flat and of finite presentation" instead of "smooth".

* `exists_proper_flat_limitModel`: a proper flat morphism comes from a finite stage, where it is proper and flat (Stacks 04AI, `Scheme.limitDescends_flat`).
* `exists_normalCrossings_flatNoetherianModel`: the divisor comes from a finitely generated subalgebra too.

This file imports few modules on purpose: with more Stacks modules in scope, the instance search for `QuasiSeparated f` in these long proofs does not end.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open Algebra in
/-- A proper flat morphism of finite presentation over an affine base, with a quasi-compact open part, comes from a finite stage, where it is proper and flat. -/
lemma exists_proper_flat_limitModel {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {X : Scheme.{u}} (f : X ⟶ (FGSubalgebra.specCone R A).pt)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] {U : X.Opens} (hU : IsCompact (U : Set X)) :
    ∃ (j : (FGSubalgebra R A)ᵒᵖ) (M : Scheme.LimitModel (FGSubalgebra.specCone R A) f j) (Uj : M.obj.Opens), IsProper M.hom ∧ Flat M.hom ∧ IsCompact (Uj : Set M.obj) ∧
      M.proj ⁻¹ᵁ Uj = U := by
  let E := FGSubalgebra.schemeDiagram R A
  let c := FGSubalgebra.specCone R A
  have hc : IsLimit c := FGSubalgebra.isLimitSpecCone R A
  have hE (k) : IsAffine (E.obj k) := inferInstance
  obtain ⟨j, Xj, qj, eX, _, _, _, h⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc f
  obtain ⟨k₁, g₁, hk₁⟩ := Scheme.properLimitStatement E c hc qj eX f h ‹IsProper f›
  let M₀ : Scheme.LimitModel c f j := { obj := Xj, hom := qj, proj := eX, isPullback := h }
  let M₁ := M₀.lower g₁
  have hM₁ : IsProper M₁.hom := hk₁
  obtain ⟨k₂, g₂, hk₂⟩ := Scheme.limitDescends_flat E c hc M₁.hom M₁.proj f M₁.isPullback ‹Flat f›
  let M₂ := M₁.lower g₂
  have hM₂ : Flat M₂.hom := hk₂
  have hM₂p : IsProper M₂.hom := MorphismProperty.pullback_snd _ _ hM₁
  have hcD₂ := Scheme.compactSpace_baseChangeDiagram (E := E) M₂.hom
  obtain ⟨o₀, V₀, hV₀, hV₀U⟩ := exists_preimage_eq (Scheme.baseChangeDiagramOver E M₂.hom) (Scheme.baseChangeConeOver (E := E) (c := c) M₂.isPullback)
    (Scheme.isLimitBaseChangeConeOver hc M₂.isPullback) U hU
  exact ⟨o₀.left, M₂.lower o₀.hom, V₀, MorphismProperty.pullback_snd _ _ hM₂p, MorphismProperty.pullback_snd _ _ hM₂, hV₀, hV₀U⟩

open Algebra in
/-- A divisor with normal crossings in a proper flat scheme over an affine base comes from a noetherian base: as `exists_normalCrossings_noetherianModel`, with "flat and of finite
presentation" instead of "smooth". -/
theorem exists_normalCrossings_flatNoetherianModel (R : Type*) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] {U : X.Opens} (hUc : IsCompact (U : Set X)) (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) :
    ∃ (B : FGSubalgebra R A) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of B.1)) (U₀ : X₀.Opens) (e : X ⟶ X₀), IsProper f₀ ∧ Flat f₀ ∧ IsCompact (U₀ : Set X₀) ∧
      IsNormalCrossingsSupport f₀ (U₀ : Set X₀)ᶜ ∧ IsPullback e f f₀ (Spec.map (CommRingCat.ofHom (algebraMap B.1 A))) ∧ e ⁻¹ᵁ U₀ = U := by
  classical
  let E := FGSubalgebra.schemeDiagram R A
  let c := FGSubalgebra.specCone R A
  have hc : IsLimit c := FGSubalgebra.isLimitSpecCone R A
  let f' : X ⟶ c.pt := f
  have hf₁ : IsProper f' := ‹IsProper f›
  have hf₂ : Flat f' := ‹Flat f›
  have hf₃ : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  obtain ⟨j, M, Uj, hMp, hMs, hUj, hUjU⟩ := exists_proper_flat_limitModel f' hUc
  have hcD := Scheme.compactSpace_baseChangeDiagram (E := E) M.hom
  let D := Scheme.baseChangeDiagramOver E M.hom
  let C := Scheme.baseChangeConeOver (E := E) (c := c) M.isPullback
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc M.isPullback
  let pX (a : Over j) : D.obj a ⟶ M.obj := pullback.fst M.hom (E.map a.hom)
  have hpX {a b : Over j} (g : b ⟶ a) : D.map g ≫ pX a = pX b := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hCp (a : Over j) : C.π.app a ≫ pX a = M.proj := pullback.lift_fst _ _ _
  -- the charts
  choose κ hκ B w hw hwq v hv hxw hvp hwU using fun x : ((U : Set X)ᶜ : Set X) ↦ exists_polySpec_chart hY x.2
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hcl : IsCompact ((U : Set X)ᶜ) := U.isOpen.isClosed_compl.isCompact
  obtain ⟨t, ht⟩ := hcl.elim_finite_subcover (fun x : ((U : Set X)ᶜ : Set X) ↦ Set.range (w x)) (fun x ↦ (w x).isOpenMap.isOpen_range) fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxw ⟨x, hx⟩⟩
  -- each chart comes from a finite stage
  choose k g N w₀ hw₀ v₀ hv₀ eN hvw hwv heN using fun x : ((U : Set X)ᶜ : Set X) ↦
    exists_chart_model (R := R) (A := A) f' M Uj hUj (w x) (v x) (hvp x) (by rw [hUjU]; exact hwU x)
  let ob (x : ((U : Set X)ᶜ : Set X)) : Over j := Over.mk (g x)
  obtain ⟨o, ho⟩ := IsCofiltered.inf_objs_exists (t.image ob)
  let φ (x : t) : o ⟶ ob x.1 := (ho (Finset.mem_image_of_mem ob x.2)).some
  let V (x : ((U : Set X)ᶜ : Set X)) : (D.obj (ob x)).Opens := ⟨Set.range (w₀ x), (w₀ x).isOpenMap.isOpen_range⟩
  let V' : (D.obj o).Opens := (pX o) ⁻¹ᵁ Uj ⊔ ⨆ x : t, D.map (φ x) ⁻¹ᵁ V x.1
  have hV' : C.π.app o ⁻¹ᵁ V' = ⊤ := by
    refine top_le_iff.1 fun y _ ↦ ?_
    change C.π.app o y ∈ V'
    by_cases hy : y ∈ U
    · refine TopologicalSpace.Opens.mem_sup.2 (Or.inl ?_)
      change pX o (C.π.app o y) ∈ Uj
      have h₁ : pX o (C.π.app o y) = M.proj y := (Scheme.Hom.comp_apply _ _ y).symm.trans congr($(hCp o) y)
      rw [h₁]
      have h₂ : y ∈ M.proj ⁻¹ᵁ Uj := by rwa [hUjU]
      exact h₂
    · obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.1 (ht hy)
      refine TopologicalSpace.Opens.mem_sup.2 (Or.inr (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hxt⟩, ?_⟩))
      change D.map (φ ⟨x, hxt⟩) (C.π.app o y) ∈ Set.range (w₀ x)
      obtain ⟨z, rfl⟩ := hx
      refine ⟨eN x z, ?_⟩
      have h₁ : C.π.app o ≫ D.map (φ ⟨x, hxt⟩) = C.π.app (ob x) := C.w _
      have h₂ : eN x ≫ w₀ x = w x ≫ C.π.app (ob x) := heN x
      have e₁ : w₀ x (eN x z) = C.π.app (ob x) (w x z) := (Scheme.Hom.comp_apply _ _ z).symm.trans (congr($h₂ z).trans (Scheme.Hom.comp_apply _ _ z))
      have e₂ : D.map (φ ⟨x, hxt⟩) (C.π.app o (w x z)) = C.π.app (ob x) (w x z) := (Scheme.Hom.comp_apply _ _ (w x z)).symm.trans congr($h₁ (w x z))
      exact e₁.trans e₂.symm
  obtain ⟨o', g', hg'⟩ := exists_map_eq_top D C hC V' hV'
  -- the model
  let f₀ : D.obj o' ⟶ E.obj o'.left := pullback.snd M.hom (E.map o'.hom)
  let U₀ : (D.obj o').Opens := (pX o') ⁻¹ᵁ Uj
  have hpa : IsAffineHom (pX o') := MorphismProperty.pullback_fst _ _ inferInstance
  let ψ (x : t) : o' ⟶ ob x.1 := g' ≫ φ x
  choose Z z hz hzr hloc using fun x : t ↦
    have := hw₀ x.1
    have := hκ x.1
    have := hv₀ x.1
    exists_chart_lower M.hom Uj (ψ x) (w₀ x.1) (v₀ x.1) (hvw x.1) (hwv x.1)
  have hNC : IsNormalCrossingsSupport f₀ (U₀ : Set (D.obj o'))ᶜ := by
    refine isNormalCrossingsSupport_of_charts U₀ Z z hz (fun y hyU ↦ ?_) hloc
    have hy : D.map g' y ∈ V' := by
      have h₁ : y ∈ D.map g' ⁻¹ᵁ V' := by
        rw [hg']
        trivial
      exact h₁
    rcases TopologicalSpace.Opens.mem_sup.1 hy with h₁ | h₁
    · refine (hyU ?_).elim
      have h₂ : pX o (D.map g' y) ∈ Uj := h₁
      have h₃ : pX o (D.map g' y) = pX o' y := (Scheme.Hom.comp_apply _ _ y).symm.trans congr($(hpX g') y)
      rw [h₃] at h₂
      exact h₂
    · obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.1 h₁
      refine ⟨x, ?_⟩
      rw [hzr]
      have h₂ : D.map (φ x) (D.map g' y) ∈ Set.range (w₀ x.1) := hx
      have h₃ : D.map (φ x) (D.map g' y) = D.map (ψ x) y := by
        have h₄ : D.map g' ≫ D.map (φ x) = D.map (ψ x) := (D.map_comp g' (φ x)).symm
        exact (Scheme.Hom.comp_apply _ _ y).symm.trans congr($h₄ y)
      rw [h₃] at h₂
      exact h₂
  refine ⟨o'.left.unop, D.obj o', f₀, U₀, C.π.app o', MorphismProperty.pullback_snd _ _ hMp, MorphismProperty.pullback_snd _ _ hMs, (pX o').isCompact_preimage hUj, hNC,
    Scheme.isPullback_baseChangeCone M.isPullback o', ?_⟩
  change (C.π.app o' ≫ pX o') ⁻¹ᵁ Uj = U
  rw [hCp, hUjU]

end SGA.SGA1.ExposeXIII
