/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.NormalCrossingsModel

/-!
# SGA 1, Exposé XIII: a divisor with normal crossings comes from a noetherian base

Let `A` be an algebra over a noetherian ring `R`, and `f : X ⟶ Spec A` proper and smooth. Let `U` be the complement of the support of a divisor with normal crossings relative to `A`.

* `exists_normalCrossings_noetherianModel`: the situation comes from a finitely generated `R`-subalgebra of `A`, which is a noetherian ring.

The divisor is covered by finitely many charts (`exists_polySpec_chart`). Each of them comes from a finite stage (`exists_chart_model`). Together they show that the divisor of the model has
normal crossings (`isNormalCrossingsSupport_of_charts`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A divisor has normal crossings if charts cover it. -/
lemma isNormalCrossingsSupport_of_charts {X S : Scheme.{u}} {p : X ⟶ S} (U : X.Opens) {T : Type u} (Z : T → Scheme.{u}) (z : ∀ x, Z x ⟶ X) (hz : ∀ x, Etale (z x))
    (hcov : ∀ y, y ∉ U → ∃ x, y ∈ Set.range (z x))
    (h : ∀ x, ∃ (ι : Type) (_ : Finite ι) (h : ι → Γ(Z x, ⊤)), IsStrictNormalCrossings (z x ≫ p) h ∧ (z x) ⁻¹' (U : Set X)ᶜ = ⋃ i, (Z x).zeroLocus {h i}) :
    IsNormalCrossingsSupport p (U : Set X)ᶜ := by
  refine ⟨Option T, fun s ↦ s.elim (U : Scheme.{u}) Z, fun s ↦ match s with
    | none => U.ι
    | some x => z x, fun s ↦ ?_, ?_, fun s ↦ ?_⟩
  · rcases s with _ | x
    · exact inferInstanceAs (Etale U.ι)
    · exact hz x
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ U
    · refine Set.mem_iUnion.2 ⟨none, ?_⟩
      change y ∈ Set.range U.ι
      rw [Scheme.Opens.range_ι]
      exact hy
    · obtain ⟨x, hx⟩ := hcov y hy
      exact Set.mem_iUnion.2 ⟨some x, hx⟩
  · rcases s with _ | x
    · refine ⟨PEmpty, inferInstance, fun i ↦ i.elim, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hy
        exact i.elim
      · ext y
        constructor
        · intro hy
          exact (hy y.2).elim
        · intro hy
          obtain ⟨i, -⟩ := Set.mem_iUnion.1 hy
          exact i.elim
    · exact h x

/-- A chart near a point of a divisor with normal crossings: an étale affine `X`-scheme with a smooth map to an affine space, where the divisor is the inverse image of the coordinate
hyperplanes. -/
lemma exists_polySpec_chart {R : CommRingCat.{u}} {X : Scheme.{u}} {f : X ⟶ Spec R} [QuasiSeparated f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {x : X}
    (hx : x ∉ U) : ∃ (κ : Type) (_ : Finite κ) (B : CommRingCat.{u}) (w : Spec B ⟶ X) (_ : Etale w) (_ : QuasiCompact w) (v : Spec B ⟶ polySpec κ R) (_ : Smooth v),
      x ∈ Set.range w ∧ v ≫ polyProj κ R = w ≫ f ∧ w ⁻¹ᵁ U = v ⁻¹ᵁ polyTorus κ R := by
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
  obtain ⟨a, y, hy⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x : x ∈ ⋃ a, Set.range (e a))
  have := he a
  obtain ⟨ι, _, h₀, hh₀, hYa⟩ := hloc a
  have hyY : y ∈ ⋃ i, (W a).zeroLocus {h₀ i} := by
    rw [← hYa]
    change e a y ∉ U
    rwa [hy]
  obtain ⟨κ, hκ, B, b, hb, v, hv, hyb, hvp, hbY⟩ := exists_smooth_chart hh₀ hyY
  let w : Spec B ⟶ X := b ≫ e a
  have hwq : QuasiCompact (w ≫ f) := inferInstance
  refine ⟨κ, hκ, B, w, inferInstance, QuasiCompact.of_comp w f, v, hv, ?_, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hyb
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hy]⟩
  · rw [hvp, Category.assoc]
  · ext z
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_preimage_polyTorus_iff]
    have h₁ : z ∈ b ⁻¹' (⋃ i, (W a).zeroLocus {h₀ i}) ↔ z ∉ w ⁻¹ᵁ U := by
      rw [← hYa]
      change e a (b z) ∉ U ↔ w z ∉ U
      rw [Scheme.Hom.comp_apply]
    rw [hbY, Set.mem_iUnion] at h₁
    rw [← not_iff_not, ← h₁, not_forall]
    exact exists_congr fun i ↦ not_not.symm

open Algebra in
/-- A proper smooth scheme over an affine base, with a quasi-compact open part, comes from a finite stage. -/
lemma exists_proper_smooth_limitModel {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {X : Scheme.{u}} (f : X ⟶ (FGSubalgebra.specCone R A).pt)
    [IsProper f] [Smooth f] {U : X.Opens} (hU : IsCompact (U : Set X)) :
    ∃ (j : (FGSubalgebra R A)ᵒᵖ) (M : Scheme.LimitModel (FGSubalgebra.specCone R A) f j) (Uj : M.obj.Opens), IsProper M.hom ∧ Smooth M.hom ∧ IsCompact (Uj : Set M.obj) ∧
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
  obtain ⟨k₂, g₂, hk₂⟩ := Scheme.limitDescends_smooth E c hc M₁.hom M₁.proj f M₁.isPullback ‹Smooth f›
  let M₂ := M₁.lower g₂
  have hM₂ : Smooth M₂.hom := hk₂
  have hM₂p : IsProper M₂.hom := MorphismProperty.pullback_snd _ _ hM₁
  have hcD₂ := Scheme.compactSpace_baseChangeDiagram (E := E) M₂.hom
  obtain ⟨o₀, V₀, hV₀, hV₀U⟩ := exists_preimage_eq (Scheme.baseChangeDiagramOver E M₂.hom) (Scheme.baseChangeConeOver (E := E) (c := c) M₂.isPullback)
    (Scheme.isLimitBaseChangeConeOver hc M₂.isPullback) U hU
  exact ⟨o₀.left, M₂.lower o₀.hom, V₀, MorphismProperty.pullback_snd _ _ hM₂p, MorphismProperty.pullback_snd _ _ hM₂, hV₀, hV₀U⟩

open Algebra in
/-- The base change of a chart. -/
lemma exists_chart_lower {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {j : (FGSubalgebra R A)ᵒᵖ} {X : Scheme.{u}}
    (q : X ⟶ (FGSubalgebra.schemeDiagram R A).obj j) (Uj : X.Opens) {κ : Type} [Finite κ] {a o : Over j} (ψ : o ⟶ a) {N : Scheme.{u}}
    (w₀ : N ⟶ (Scheme.baseChangeDiagramOver (FGSubalgebra.schemeDiagram R A) q).obj a) [Etale w₀] (v₀ : N ⟶ polySpec κ (stageRing a.left)) [Smooth v₀]
    (hvw : v₀ ≫ polyProj κ (stageRing a.left) = w₀ ≫ pullback.snd q ((FGSubalgebra.schemeDiagram R A).map a.hom))
    (hwv : w₀ ⁻¹ᵁ (pullback.fst q ((FGSubalgebra.schemeDiagram R A).map a.hom)) ⁻¹ᵁ Uj = v₀ ⁻¹ᵁ polyTorus κ (stageRing a.left)) :
    ∃ (Z : Scheme.{u}) (z : Z ⟶ (Scheme.baseChangeDiagramOver (FGSubalgebra.schemeDiagram R A) q).obj o), Etale z ∧
      Set.range z = (Scheme.baseChangeDiagramOver (FGSubalgebra.schemeDiagram R A) q).map ψ ⁻¹' Set.range w₀ ∧
      ∃ (ι : Type) (_ : Finite ι) (h : ι → Γ(Z, ⊤)), IsStrictNormalCrossings (z ≫ pullback.snd q ((FGSubalgebra.schemeDiagram R A).map o.hom)) h ∧
        z ⁻¹' (((pullback.fst q ((FGSubalgebra.schemeDiagram R A).map o.hom)) ⁻¹ᵁ Uj :
          ((Scheme.baseChangeDiagramOver (FGSubalgebra.schemeDiagram R A) q).obj o).Opens) : Set _)ᶜ = ⋃ i, Z.zeroLocus {h i} := by
  let E := FGSubalgebra.schemeDiagram R A
  let D := Scheme.baseChangeDiagramOver E q
  let pX (a : Over j) : D.obj a ⟶ X := pullback.fst q (E.map a.hom)
  have hpX : D.map ψ ≫ pX a = pX o := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  let b := pullback.fst w₀ (D.map ψ)
  let z := pullback.snd w₀ (D.map ψ)
  have hsq : IsPullback b z w₀ (D.map ψ) := .of_hasPullback _ _
  have hsq' : IsPullback b (z ≫ pullback.snd q (E.map o.hom)) (w₀ ≫ pullback.snd q (E.map a.hom)) (E.map ψ.left) :=
    hsq.paste_vert (Scheme.isPullback_baseChangeDiagram_map q ψ)
  have hstrict : IsStrictNormalCrossings (w₀ ≫ pullback.snd q (E.map a.hom)) fun i : κ ↦ v₀.appTop (polyCoord i) := isStrictNormalCrossings_of_smooth _ v₀ hvw fun _ ↦ rfl
  refine ⟨_, z, inferInstance, ?_, κ, inferInstance, fun i ↦ b.appTop (v₀.appTop (polyCoord i)), hstrict.of_isPullback hsq', ?_⟩
  · ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨b q, (Scheme.Hom.comp_apply _ _ q).symm.trans (congr($hsq.w q).trans (Scheme.Hom.comp_apply _ _ q))⟩
    · rintro ⟨n, hn⟩
      obtain ⟨q, -, hq⟩ := Scheme.Pullback.exists_preimage_pullback (f := w₀) (g := D.map ψ) n y hn
      exact ⟨q, hq⟩
  · ext q
    have h₁ : pX o (z q) = pX a (w₀ (b q)) := by
      have h₂ : z ≫ pX o = b ≫ w₀ ≫ pX a := by
        rw [← hpX, ← reassoc_of% hsq.w]
      exact (Scheme.Hom.comp_apply _ _ q).symm.trans (congr($h₂ q).trans ((Scheme.Hom.comp_apply _ _ q).trans (Scheme.Hom.comp_apply _ _ _)))
    have h₃ : pX o (z q) ∉ Uj ↔ b q ∉ v₀ ⁻¹ᵁ polyTorus κ (stageRing a.left) := by
      rw [← hwv, h₁]
      rfl
    refine Iff.trans (show _ ↔ pX o (z q) ∉ Uj from Iff.rfl) ?_
    rw [h₃, mem_preimage_polyTorus_iff, not_forall, Set.mem_iUnion]
    exact exists_congr fun i ↦ not_not.trans (mem_zeroLocus_appTop_iff (h := b) _ q).symm

open Algebra in
/-- A divisor with normal crossings in a proper smooth scheme over an affine base comes from a noetherian base: let `R` be a noetherian ring, `A` an `R`-algebra, `f : X ⟶ Spec A` proper
and smooth, and `U` the complement of the support of a divisor with normal crossings relative to `A`, quasi-compact. Then there are a finitely generated `R`-subalgebra `B` of `A`, a proper
smooth `f₀ : X₀ ⟶ Spec B`, and an open `U₀` of `X₀` whose complement is the support of a divisor with normal crossings, such that `f` and `U` are the inverse images of `f₀` and `U₀`. -/
theorem exists_normalCrossings_noetherianModel (R : Type*) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f] {U : X.Opens} (hUc : IsCompact (U : Set X)) (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) :
    ∃ (B : FGSubalgebra R A) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of B.1)) (U₀ : X₀.Opens) (e : X ⟶ X₀), IsProper f₀ ∧ Smooth f₀ ∧ IsCompact (U₀ : Set X₀) ∧
      IsNormalCrossingsSupport f₀ (U₀ : Set X₀)ᶜ ∧ IsPullback e f f₀ (Spec.map (CommRingCat.ofHom (algebraMap B.1 A))) ∧ e ⁻¹ᵁ U₀ = U := by
  classical
  let E := FGSubalgebra.schemeDiagram R A
  let c := FGSubalgebra.specCone R A
  have hc : IsLimit c := FGSubalgebra.isLimitSpecCone R A
  let f' : X ⟶ c.pt := f
  have hf₁ : IsProper f' := ‹IsProper f›
  have hf₂ : Smooth f' := ‹Smooth f›
  obtain ⟨j, M, Uj, hMp, hMs, hUj, hUjU⟩ := exists_proper_smooth_limitModel f' hUc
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
