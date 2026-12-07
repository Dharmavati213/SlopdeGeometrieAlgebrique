/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.ProperSmoothNoetherianModel
import SGA.SGA1.ExposeXIII.NormalCrossingsSmoothCharts

/-!
# SGA 1, Exposé XIII: a chart of a divisor with normal crossings comes from a smaller base ring

Let `A` be an algebra over a ring `R`, and `X` an `A`-scheme of finite presentation, with a quasi-compact open part `U`. A chart of the complement of `U` is an étale `W ⟶ X` with a smooth
map from `W` to an affine space over `A`, such that the complement of `U` is the union of the coordinate hyperplanes.

* `exists_preimage_le`: an inclusion of open subsets over a limit holds at a finite stage.
* `exists_chart_model`: a chart comes from a chart over a finitely generated `R`-subalgebra of `A`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Opens

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)] {c : Cone D}

/-- If an inclusion of open subsets holds over the limit, it holds at a finite stage. -/
theorem exists_preimage_le (hc : IsLimit c) {i : I} (O₁ O₂ : (D.obj i).Opens) (h₁ : IsCompact (O₁ : Set (D.obj i))) (h : c.π.app i ⁻¹ᵁ O₁ ≤ c.π.app i ⁻¹ᵁ O₂) :
    ∃ (j : I) (g : j ⟶ i), D.map g ⁻¹ᵁ O₁ ≤ D.map g ⁻¹ᵁ O₂ := by
  have hcomp (j : Over i) : CompactSpace ((opensDiagram D i O₁).obj j) :=
    isCompact_iff_compactSpace.1 ((D.map j.hom).isCompact_preimage h₁)
  let j₀ : Over i := Over.mk (𝟙 i)
  let V : ((opensDiagram D i O₁).obj j₀).Opens := (D.map (𝟙 i) ⁻¹ᵁ O₁).ι ⁻¹ᵁ (D.map (𝟙 i) ⁻¹ᵁ O₂)
  have hid (y : D.obj i) : D.map (𝟙 i) y = y := by
    rw [D.map_id]
    rfl
  have hV : (opensCone D c i O₁).π.app j₀ ⁻¹ᵁ V = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    have e₁ : (opensCone D c i O₁).π.app j₀ ≫ (D.map (𝟙 i) ⁻¹ᵁ O₁).ι = (c.π.app i ⁻¹ᵁ O₁).ι ≫ c.π.app i := Scheme.Hom.resLE_comp_ι _ _
    have e₂ : (D.map (𝟙 i) ⁻¹ᵁ O₁).ι ((opensCone D c i O₁).π.app j₀ x) = c.π.app i ((c.π.app i ⁻¹ᵁ O₁).ι x) :=
      (Scheme.Hom.comp_apply _ _ x).symm.trans (congr($e₁ x).trans (Scheme.Hom.comp_apply _ _ x))
    change D.map (𝟙 i) ((D.map (𝟙 i) ⁻¹ᵁ O₁).ι ((opensCone D c i O₁).π.app j₀ x)) ∈ O₂
    rw [hid, e₂]
    exact h x.2
  obtain ⟨j, g, hg⟩ := exists_map_eq_top (opensDiagram D i O₁) (opensCone D c i O₁) (isLimitOpensCone D c hc i O₁) V hV
  refine ⟨j.left, j.hom, fun x hx ↦ ?_⟩
  let x' : (opensDiagram D i O₁).obj j := (⟨x, hx⟩ : (D.map j.hom ⁻¹ᵁ O₁ : Scheme.{u}))
  have h₂ : x' ∈ ((opensDiagram D i O₁).map g) ⁻¹ᵁ V := by
    rw [hg]
    trivial
  have e₁ : (opensDiagram D i O₁).map g ≫ (D.map (𝟙 i) ⁻¹ᵁ O₁).ι = (D.map j.hom ⁻¹ᵁ O₁).ι ≫ D.map g.left := Scheme.Hom.resLE_comp_ι _ _
  have e₂ : (D.map (𝟙 i) ⁻¹ᵁ O₁).ι ((opensDiagram D i O₁).map g x') = D.map g.left x :=
    (Scheme.Hom.comp_apply _ _ x').symm.trans (congr($e₁ x').trans (Scheme.Hom.comp_apply _ _ x'))
  have h₃ : D.map (𝟙 i) ((D.map (𝟙 i) ⁻¹ᵁ O₁).ι ((opensDiagram D i O₁).map g x')) ∈ O₂ := h₂
  rw [hid, e₂] at h₃
  have h₄ : g.left = j.hom := (Category.comp_id _).symm.trans (Over.w g)
  have h₅ : D.map j.hom x ∈ O₂ := by
    rw [← h₄]
    exact h₃
  exact h₅

end Opens

section Affine

/-- The affine space commutes with a change of the base ring. -/
lemma isPullback_polyMap {κ : Type} {R R' : CommRingCat.{u}} (α : R ⟶ R') :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map α.hom)) : polySpec κ R' ⟶ polySpec κ R) (polyProj κ R') (polyProj κ R) (Spec.map α) := by
  let _ : Algebra R R' := α.hom.toAlgebra
  have h₁ := CommRingCat.isPushout_tensorProduct R (MvPolynomial κ R) R'
  let e : TensorProduct R (MvPolynomial κ R) R' ≃+* MvPolynomial κ R' :=
    (Algebra.TensorProduct.comm R (MvPolynomial κ R) R').toRingEquiv.trans (MvPolynomial.algebraTensorAlgEquiv R R').toRingEquiv
  refine isPullback_SpecMap_of_isPushout _ _ _ _ (h₁.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
    · change MvPolynomial.algebraTensorAlgEquiv R R' (Algebra.TensorProduct.comm R (MvPolynomial κ R) R' (MvPolynomial.C r ⊗ₜ[R] (1 : R'))) = MvPolynomial.map α.hom (MvPolynomial.C r)
      rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_C, MvPolynomial.map_C]
      rfl
    · change MvPolynomial.algebraTensorAlgEquiv R R' (Algebra.TensorProduct.comm R (MvPolynomial κ R) R' (MvPolynomial.X i ⊗ₜ[R] (1 : R'))) = MvPolynomial.map α.hom (MvPolynomial.X i)
      rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X, MvPolynomial.map_X]
  · refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    change MvPolynomial.algebraTensorAlgEquiv R R' (Algebra.TensorProduct.comm R (MvPolynomial κ R) R' ((1 : MvPolynomial κ R) ⊗ₜ[R] r)) = MvPolynomial.C r
    rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, map_one, MvPolynomial.smul_eq_C_mul, mul_one]

/-- The coordinates of affine spaces under a change of the base ring. -/
lemma appTop_polyMap {κ : Type} {R R' : CommRingCat.{u}} (α : R ⟶ R') (i : κ) :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.map α.hom)) : polySpec κ R' ⟶ polySpec κ R).appTop (polyCoord i) = polyCoord i := by
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.map (σ := κ) α.hom))) (MvPolynomial.X i)).symm.trans ?_
  change (Scheme.ΓSpecIso (.of (MvPolynomial κ R'))).inv (MvPolynomial.map α.hom (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]

/-- A map to the affine space with given coordinates. -/
lemma exists_map_polySpec {κ : Type} {R : CommRingCat.{u}} {Z : Scheme.{u}} (q : Z ⟶ Spec R) (t : κ → Γ(Z, ⊤)) :
    ∃ v : Z ⟶ polySpec κ R, v ≫ polyProj κ R = q ∧ ∀ i, v.appTop (polyCoord i) = t i := by
  let ρ : R ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso R).inv ≫ q.appTop
  let φ : CommRingCat.of (MvPolynomial κ R) ⟶ Γ(Z, ⊤) := CommRingCat.ofHom (MvPolynomial.eval₂Hom ρ.hom t)
  let v : Z ⟶ polySpec κ R := Z.toSpecΓ ≫ Spec.map φ
  have hv (a : MvPolynomial κ R) : v.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial κ R))).inv a) = φ a := by
    have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a
    rw [Scheme.Hom.comp_appTop]
    change Z.toSpecΓ.appTop ((Spec.map φ).appTop ((Scheme.ΓSpecIso (.of (MvPolynomial κ R))).inv a)) = _
    have h₂ : (Spec.map φ).appTop ((Scheme.ΓSpecIso (.of (MvPolynomial κ R))).inv a) = (Scheme.ΓSpecIso Γ(Z, ⊤)).inv (φ a) := h₁.symm
    rw [h₂, Scheme.toSpecΓ_appTop]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(Z, ⊤)).inv_hom_id (φ a)
  refine ⟨v, ?_, fun i ↦ ?_⟩
  · refine ext_of_isAffine ?_
    rw [← cancel_epi (Scheme.ΓSpecIso R).inv]
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.C (σ := κ) (R := R)))) r
    change (v ≫ polyProj κ R).appTop ((Scheme.ΓSpecIso R).inv r) = q.appTop ((Scheme.ΓSpecIso R).inv r)
    rw [Scheme.Hom.comp_appTop]
    change v.appTop ((polyProj κ R).appTop ((Scheme.ΓSpecIso R).inv r)) = _
    have h₂ : (polyProj κ R).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso (.of (MvPolynomial κ R))).inv (MvPolynomial.C r) := h₁.symm
    rw [h₂, hv]
    exact MvPolynomial.eval₂_C ρ.hom t r
  · rw [hv]
    exact MvPolynomial.eval₂_X ρ.hom t i

/-- A map to an affine space is quasi-compact if its composition with the projection is. -/
lemma quasiCompact_of_comp_polyProj {κ : Type} {R : CommRingCat.{u}} {Z : Scheme.{u}} (v : Z ⟶ polySpec κ R) (h : QuasiCompact (v ≫ polyProj κ R)) : QuasiCompact v :=
  QuasiCompact.of_comp v (polyProj κ R)

/-- The complement of the coordinate hyperplanes in an affine space. -/
noncomputable def polyTorus (κ : Type) [Finite κ] (R : CommRingCat.{u}) : (polySpec κ R).Opens :=
  PrimeSpectrum.basicOpen (∏ i ∈ (Set.toFinite (Set.univ : Set κ)).toFinset, MvPolynomial.X i : MvPolynomial κ R)

lemma isCompact_polyTorus (κ : Type) [Finite κ] (R : CommRingCat.{u}) : IsCompact (polyTorus κ R : Set (polySpec κ R)) := PrimeSpectrum.isCompact_basicOpen _

lemma mem_polyTorus_iff {κ : Type} [Finite κ] {R : CommRingCat.{u}} (z : polySpec κ R) :
    z ∈ polyTorus κ R ↔ ∀ i, z ∉ (polySpec κ R).zeroLocus {polyCoord i} := by
  have hz : (PrimeSpectrum.asIdeal z).IsPrime := PrimeSpectrum.isPrime z
  have h₁ : z ∈ polyTorus κ R ↔ ∀ i : κ, (MvPolynomial.X i : MvPolynomial κ R) ∉ PrimeSpectrum.asIdeal z := by
    change (∏ i ∈ (Set.toFinite (Set.univ : Set κ)).toFinset, MvPolynomial.X i : MvPolynomial κ R) ∉ PrimeSpectrum.asIdeal z ↔ _
    rw [Ideal.IsPrime.prod_mem_iff, not_exists]
    exact ⟨fun h i hi ↦ h i ⟨by simp, hi⟩, fun h i hi ↦ h i hi.2⟩
  rw [h₁]
  refine forall_congr' fun i ↦ not_congr ?_
  rw [Scheme.zeroLocus_singleton]
  change _ ↔ ¬ z ∈ (polySpec κ R).basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial κ R))).inv (MvPolynomial.X i))
  rw [basicOpen_eq_of_affine]
  change _ ↔ ¬ ((MvPolynomial.X i : MvPolynomial κ R) ∉ PrimeSpectrum.asIdeal z)
  rw [not_not]

/-- The part of a scheme where given coordinates are invertible. -/
lemma mem_preimage_polyTorus_iff {κ : Type} [Finite κ] {R : CommRingCat.{u}} {Z : Scheme.{u}} (v : Z ⟶ polySpec κ R) (z : Z) :
    z ∈ v ⁻¹ᵁ polyTorus κ R ↔ ∀ i, z ∉ Z.zeroLocus {v.appTop (polyCoord i)} := by
  have h₁ : z ∈ v ⁻¹ᵁ polyTorus κ R ↔ v z ∈ polyTorus κ R := Iff.rfl
  rw [h₁, mem_polyTorus_iff]
  exact forall_congr' fun i ↦ not_congr (mem_zeroLocus_appTop_iff (h := v) (polyCoord i) z).symm

lemma preimage_polyMap_polyTorus {κ : Type} [Finite κ] {R R' : CommRingCat.{u}} (α : R ⟶ R') :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.map α.hom)) : polySpec κ R' ⟶ polySpec κ R) ⁻¹ᵁ polyTorus κ R = polyTorus κ R' := by
  ext z
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_preimage_polyTorus_iff, mem_polyTorus_iff]
  refine forall_congr' fun i ↦ ?_
  rw [appTop_polyMap]

end Affine

section Lower

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  {c : Cone D} {X : Scheme.{u}} {q : X ⟶ c.pt}

/-- An inclusion of open subsets of a model which holds over the limit holds at a later stage. -/
theorem LimitModel.exists_lowerFst_preimage_le (hc : IsLimit c) {j : I} (M : Scheme.LimitModel c q j) (O₁ O₂ : M.obj.Opens) (h₁ : IsCompact (O₁ : Set M.obj))
    (h : M.proj ⁻¹ᵁ O₁ ≤ M.proj ⁻¹ᵁ O₂) : ∃ (k : I) (g : k ⟶ j), M.lowerFst g ⁻¹ᵁ O₁ ≤ M.lowerFst g ⁻¹ᵁ O₂ := by
  have := Scheme.compactSpace_baseChangeDiagram (E := D) M.hom
  let T := Scheme.baseChangeDiagramOver D M.hom
  let C := Scheme.baseChangeConeOver M.isPullback
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc M.isPullback
  let o : Over j := Over.mk (𝟙 j)
  let a : T.obj o ⟶ M.obj := pullback.fst M.hom (D.map (𝟙 j))
  have ha : IsAffineHom a := MorphismProperty.pullback_fst _ _ inferInstance
  have hCa : C.π.app o ≫ a = M.proj := pullback.lift_fst _ _ _
  obtain ⟨k, g, hg⟩ := exists_preimage_le hC (i := o) (a ⁻¹ᵁ O₁) (a ⁻¹ᵁ O₂) (a.isCompact_preimage h₁) (by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hCa]
    exact h)
  have hga : T.map g ≫ a = M.lowerFst k.hom := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  refine ⟨k.left, k.hom, ?_⟩
  rw [← hga, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  exact hg

end Lower

section Chart

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

open Algebra in
/-- The base ring at a stage. -/
noncomputable abbrev stageRing (k : (FGSubalgebra R A)ᵒᵖ) : CommRingCat.{u} := (FGSubalgebra.diagram R A).obj k.unop

open Algebra in
/-- The map from a stage to `A`. -/
noncomputable abbrev stageToA (k : (FGSubalgebra R A)ᵒᵖ) : stageRing k ⟶ CommRingCat.of A := (FGSubalgebra.cocone R A).ι.app k.unop

open Algebra in
/-- The map between stages. -/
noncomputable abbrev stageMap {k l : (FGSubalgebra R A)ᵒᵖ} (g : l ⟶ k) : stageRing k ⟶ stageRing l := (FGSubalgebra.diagram R A).map g.unop

/-- A map from a scheme to an affine space, after a change of the base ring. -/
lemma exists_map_polySpec_of_isPullback {κ : Type} {R₁ R₂ : CommRingCat.{u}} (β : R₁ ⟶ R₂) {N N' : Scheme.{u}} {q : N ⟶ Spec R₁} {q' : N' ⟶ Spec R₂} {a : N' ⟶ N}
    (h : IsPullback a q' q (Spec.map β)) (v : N ⟶ polySpec κ R₁) (hv : v ≫ polyProj κ R₁ = q) :
    ∃ v' : N' ⟶ polySpec κ R₂, v' ≫ polyProj κ R₂ = q' ∧ (∀ i, v'.appTop (polyCoord i) = a.appTop (v.appTop (polyCoord i))) ∧
      IsPullback a v' v (Spec.map (CommRingCat.ofHom (MvPolynomial.map β.hom))) := by
  obtain ⟨v', hv', ht⟩ := exists_map_polySpec (κ := κ) q' fun i ↦ a.appTop (v.appTop (polyCoord i))
  have hm := isPullback_polyMap (κ := κ) β
  refine ⟨v', hv', ht, IsPullback.of_bot (by rw [hv, hv']; exact h) ?_ hm⟩
  refine polySpec_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, hv, Category.assoc, hm.w, ← Category.assoc, hv', h.w]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    change a.appTop (v.appTop (polyCoord i)) = v'.appTop ((Spec.map (CommRingCat.ofHom (MvPolynomial.map β.hom)) : polySpec κ R₂ ⟶ polySpec κ R₁).appTop (polyCoord i))
    rw [appTop_polyMap, ht]

open Algebra in
/-- **A chart comes from a smaller base ring**: let `X` be an `A`-scheme with a model `M` over a finitely generated `R`-subalgebra of `A`, and `Uⱼ` a quasi-compact open part of the model. Let
`w : Spec B ⟶ X` be étale, and `v` a smooth map from `Spec B` to an affine space over `A`, such that the part over `Uⱼ` is the part where the coordinates are invertible. Then there are such a
`w₀` and such a `v₀` over a bigger finitely generated subalgebra, and `w` factors through `w₀`. -/
theorem exists_chart_model {X : Scheme.{u}} (f : X ⟶ (FGSubalgebra.specCone R A).pt) {j : (FGSubalgebra R A)ᵒᵖ} (M : Scheme.LimitModel (FGSubalgebra.specCone R A) f j) (Uj : M.obj.Opens)
    (hUj : IsCompact (Uj : Set M.obj)) {κ : Type} [Finite κ] {B : CommRingCat.{u}} (w : Spec B ⟶ X) [Etale w] [QuasiCompact w] (v : Spec B ⟶ polySpec κ (.of A))
    [Smooth v] (hv : v ≫ polyProj κ (.of A) = w ≫ f) (hU : w ⁻¹ᵁ M.proj ⁻¹ᵁ Uj = v ⁻¹ᵁ polyTorus κ (.of A)) :
    ∃ (k : (FGSubalgebra R A)ᵒᵖ) (g : k ⟶ j) (N : Scheme.{u}) (w₀ : N ⟶ pullback M.hom ((FGSubalgebra.schemeDiagram R A).map g)) (_ : Etale w₀)
      (v₀ : N ⟶ polySpec κ (stageRing k)) (_ : Smooth v₀) (e : Spec B ⟶ N),
      v₀ ≫ polyProj κ (stageRing k) = w₀ ≫ pullback.snd M.hom ((FGSubalgebra.schemeDiagram R A).map g) ∧
      w₀ ⁻¹ᵁ (pullback.fst M.hom ((FGSubalgebra.schemeDiagram R A).map g)) ⁻¹ᵁ Uj = v₀ ⁻¹ᵁ polyTorus κ (stageRing k) ∧ e ≫ w₀ = w ≫ (M.lower g).proj := by
  classical
  let E := FGSubalgebra.schemeDiagram R A
  let c := FGSubalgebra.specCone R A
  have hc : IsLimit c := FGSubalgebra.isLimitSpecCone R A
  have hE (k) : IsAffine (E.obj k) := inferInstance
  have hEc (k) : CompactSpace (E.obj k) := inferInstance
  have hEq (k) : QuasiSeparatedSpace (E.obj k) := inferInstance
  have hcD := Scheme.compactSpace_baseChangeDiagram (E := E) M.hom
  have hqD := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) M.hom
  let D := Scheme.baseChangeDiagramOver E M.hom
  let C := Scheme.baseChangeConeOver M.isPullback
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc M.isPullback
  let w' : Spec B ⟶ C.pt := w
  have hw₁ : Etale w' := ‹Etale w›
  have hw₂ : QuasiCompact w' := ‹QuasiCompact w›
  -- the étale map
  obtain ⟨o, No, uo, eo, _, _, _, ho⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hC w'
  let N₀ : Scheme.LimitModel C w' o := { obj := No, hom := uo, proj := eo, isPullback := ho }
  obtain ⟨o₁, l₁, hl₁⟩ := Scheme.limitDescends_etale D C hC N₀.hom N₀.proj w' N₀.isPullback hw₁
  let N₁ := N₀.lower l₁
  have hN₁ : Etale N₁.hom := hl₁
  -- the coordinates
  have hcD₁ := Scheme.compactSpace_baseChangeDiagram (E := D) N₁.hom
  have hqD₁ := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := D) N₁.hom
  let D₁ := Scheme.baseChangeDiagramOver D N₁.hom
  let C₁ := Scheme.baseChangeConeOver N₁.isPullback
  have hC₁ : IsLimit C₁ := Scheme.isLimitBaseChangeConeOver hC N₁.isPullback
  have hfun (i : κ) : ∃ (k : Over o₁) (t : Γ(D₁.obj k, ⊤)), v.appTop (polyCoord i) = (C₁.π.app k).appTop t := exists_appTop_π_eq_of_isLimit D₁ C₁ hC₁ _
  choose k t ht using hfun
  have := Fintype.ofFinite κ
  obtain ⟨k₀, hk₀⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  let φ (i : κ) : k₀ ⟶ k i := (hk₀ (Finset.mem_image_of_mem k (Finset.mem_univ i))).some
  let N₂ := N₁.lower k₀.hom
  have hN₂ : Etale N₂.hom := MorphismProperty.pullback_snd _ _ hN₁
  let t₂ (i : κ) : Γ(N₂.obj, ⊤) := (D₁.map (φ i)).appTop (t i)
  have ht₂ (i : κ) : N₂.proj.appTop (t₂ i) = v.appTop (polyCoord i) := by
    have h₁ : N₂.proj ≫ D₁.map (φ i) = C₁.π.app (k i) := C₁.w (φ i)
    rw [ht, ← h₁, Scheme.Hom.comp_appTop]
    rfl
  let q₂ : N₂.obj ⟶ Spec (stageRing k₀.left.left) := N₂.hom ≫ pullback.snd M.hom (E.map k₀.left.hom)
  have hsq₂ : IsPullback N₂.proj (w ≫ f) q₂ (Spec.map (stageToA k₀.left.left)) := N₂.isPullback.paste_vert (Scheme.isPullback_baseChangeCone M.isPullback k₀.left)
  obtain ⟨v₂, hv₂, hv₂t⟩ := exists_map_polySpec q₂ t₂
  have hm₂ := isPullback_polyMap (κ := κ) (stageToA k₀.left.left)
  have hY : IsPullback N₂.proj v v₂ (Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageToA k₀.left.left).hom))) := by
    refine IsPullback.of_bot (by rw [hv, hv₂]; exact hsq₂) ?_ hm₂
    refine polySpec_hom_ext ?_ fun i ↦ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (N₂.proj ≫ ·) hv₂).trans (hsq₂.w.trans ?_))
      rw [Category.assoc v, hm₂.w, ← Category.assoc v, hv]
    · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      change N₂.proj.appTop (v₂.appTop (polyCoord i)) = v.appTop ((Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageToA k₀.left.left).hom)) : polySpec κ (.of A) ⟶ _).appTop (polyCoord i))
      rw [appTop_polyMap, hv₂t, ht₂]
  -- the map to the affine space is smooth at a later stage
  have hπs : Smooth (polyProj κ (stageRing k₀.left.left)) := (smoothOfRelativeDimension_polyProj (ι := κ) (R := stageRing k₀.left.left)).smooth _
  have hv₂p : LocallyOfFinitePresentation (v₂ ≫ polyProj κ (stageRing k₀.left.left)) := by rw [hv₂]; infer_instance
  have hv₂q : QuasiCompact (v₂ ≫ polyProj κ (stageRing k₀.left.left)) := by rw [hv₂]; infer_instance
  have hv₂s : QuasiSeparated (v₂ ≫ polyProj κ (stageRing k₀.left.left)) := by rw [hv₂]; infer_instance
  have hv₂p' : LocallyOfFinitePresentation v₂ := LocallyOfFinitePresentation.of_comp v₂ (polyProj κ (stageRing k₀.left.left))
  have hv₂q' : QuasiCompact v₂ := QuasiCompact.of_comp v₂ (polyProj κ (stageRing k₀.left.left))
  have hv₂s' : QuasiSeparated v₂ := QuasiSeparated.of_comp v₂ (polyProj κ (stageRing k₀.left.left))
  obtain ⟨l, hl⟩ := Scheme.limitDescends_relative (E := E) Scheme.limitDescends_smooth hc (j := k₀.left.left) (polyProj κ (stageRing k₀.left.left)) v₂ hm₂ hY ‹Smooth v›
  let o₃ : Over j := Over.mk (l.hom ≫ k₀.left.hom)
  let g₃ : o₃ ⟶ k₀.left := Over.homMk l.hom rfl
  let N₃ := N₂.lower g₃
  have hN₃ : Etale N₃.hom := MorphismProperty.pullback_snd _ _ hN₂
  -- the lowering of a chart
  have hlow {a b : Over j} (N : Scheme.LimitModel C w' a) (g : b ⟶ a) : IsPullback (N.lowerFst g) ((N.lower g).hom ≫ pullback.snd M.hom (E.map b.hom))
      (N.hom ≫ pullback.snd M.hom (E.map a.hom)) (Spec.map (stageMap g.left)) :=
    (IsPullback.of_hasPullback N.hom (D.map g)).paste_vert (Scheme.isPullback_baseChangeDiagram_map M.hom g)
  obtain ⟨v₃, hv₃, hv₃t, hY₃⟩ := exists_map_polySpec_of_isPullback (stageMap g₃.left) (hlow N₂ g₃) v₂ hv₂
  have hv₃s : Smooth v₃ := by
    have hP := isPullback_polyMap (κ := κ) (stageMap g₃.left)
    have hfst : hP.isoPullback.hom ≫ pullback.fst (polyProj κ (stageRing k₀.left.left)) (E.map l.hom) = Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageMap g₃.left).hom)) :=
      hP.isoPullback_hom_fst
    have hY₃' : IsPullback (N₂.lowerFst g₃) v₃ v₂ (hP.isoPullback.hom ≫ pullback.fst (polyProj κ (stageRing k₀.left.left)) (E.map l.hom)) := by
      rw [hfst]
      exact hY₃
    have sq := IsPullback.of_right' hY₃' (IsPullback.of_hasPullback v₂ (pullback.fst (polyProj κ (stageRing k₀.left.left)) (E.map l.hom)))
    exact MorphismProperty.of_isPullback sq hl
  -- the open parts
  let pX (a : Over j) : D.obj a ⟶ M.obj := pullback.fst M.hom (E.map a.hom)
  have hpX {a b : Over j} (g : b ⟶ a) : D.map g ≫ pX a = pX b := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hpr {a : Over j} (N : Scheme.LimitModel C w' a) : N.proj ≫ N.hom ≫ pX a = w ≫ M.proj := by
    have h₁ : C.π.app a ≫ pX a = M.proj := pullback.lift_fst _ _ _
    rw [← Category.assoc, N.isPullback.w, Category.assoc, h₁]
  have hv₃p : N₃.proj ≫ v₃ = v ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageToA o₃.left).hom)) := by
    have hm₃ := isPullback_polyMap (κ := κ) (stageToA o₃.left)
    refine polySpec_hom_ext ?_ fun i ↦ ?_
    · have h₁ : N₃.proj ≫ N₃.hom ≫ pullback.snd M.hom (E.map o₃.hom) = (w ≫ f) ≫ Spec.map (stageToA o₃.left) :=
        (N₃.isPullback.paste_vert (Scheme.isPullback_baseChangeCone M.isPullback o₃)).w
      rw [Category.assoc, hv₃, h₁, Category.assoc v, hm₃.w, ← Category.assoc v, hv]
    · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      change N₃.proj.appTop (v₃.appTop (polyCoord i)) = v.appTop ((Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageToA o₃.left).hom)) : polySpec κ (.of A) ⟶ _).appTop (polyCoord i))
      rw [appTop_polyMap, hv₃t, hv₂t, ← ht₂]
      have h₁ : N₃.proj ≫ N₂.lowerFst g₃ = N₂.proj := N₂.lower_proj_lowerFst g₃
      rw [← h₁, Scheme.Hom.comp_appTop]
      rfl
  let O₁ : N₃.obj.Opens := (N₃.hom ≫ pX o₃) ⁻¹ᵁ Uj
  let O₂ : N₃.obj.Opens := v₃ ⁻¹ᵁ polyTorus κ (stageRing o₃.left)
  have hO : N₃.proj ⁻¹ᵁ O₁ = N₃.proj ⁻¹ᵁ O₂ := by
    have e₁ : N₃.proj ⁻¹ᵁ O₁ = w ⁻¹ᵁ M.proj ⁻¹ᵁ Uj := by
      change (N₃.proj ≫ N₃.hom ≫ pX o₃) ⁻¹ᵁ Uj = (w ≫ M.proj) ⁻¹ᵁ Uj
      rw [hpr]
    have e₂ : N₃.proj ⁻¹ᵁ O₂ = v ⁻¹ᵁ polyTorus κ (.of A) := by
      change (N₃.proj ≫ v₃) ⁻¹ᵁ polyTorus κ (stageRing o₃.left) = _
      rw [hv₃p, Scheme.Hom.comp_preimage, preimage_polyMap_polyTorus]
    rw [e₁, e₂, hU]
  have hO₁ : IsCompact (O₁ : Set N₃.obj) := by
    have h₁ : IsAffineHom (pX o₃) := MorphismProperty.pullback_fst _ _ inferInstance
    exact N₃.hom.isCompact_preimage ((pX o₃).isCompact_preimage hUj)
  have hO₂ : IsCompact (O₂ : Set N₃.obj) := by
    have h₁ : QuasiCompact (v₃ ≫ polyProj κ (stageRing o₃.left)) := by rw [hv₃]; infer_instance
    have h₂ : QuasiCompact v₃ := quasiCompact_of_comp_polyProj v₃ h₁
    exact v₃.isCompact_preimage (isCompact_polyTorus κ _)
  obtain ⟨o₄, g₄, hg₄⟩ := LimitModel.exists_lowerFst_preimage_le hC N₃ O₁ O₂ hO₁ hO.le
  let N₄ := N₃.lower g₄
  have hN₄ : Etale N₄.hom := MorphismProperty.pullback_snd _ _ hN₃
  have hfq : QuasiCompact (N₃.lowerFst g₄) := by
    have h₁ : IsAffineHom (D.map g₄) := inferInstance
    exact MorphismProperty.pullback_fst (P := @QuasiCompact) _ _ inferInstance
  obtain ⟨o₅, g₅, hg₅⟩ := LimitModel.exists_lowerFst_preimage_le hC N₄ (N₃.lowerFst g₄ ⁻¹ᵁ O₂) (N₃.lowerFst g₄ ⁻¹ᵁ O₁) ((N₃.lowerFst g₄).isCompact_preimage hO₂) (by
    have h₁ : N₄.proj ≫ N₃.lowerFst g₄ = N₃.proj := N₃.lower_proj_lowerFst g₄
    have key (O : N₃.obj.Opens) : N₄.proj ⁻¹ᵁ N₃.lowerFst g₄ ⁻¹ᵁ O = N₃.proj ⁻¹ᵁ O := by
      rw [← Scheme.Hom.comp_preimage, h₁]
    rw [key, key]
    exact hO.ge)
  let N₅ := N₄.lower g₅
  have hN₅ : Etale N₅.hom := MorphismProperty.pullback_snd _ _ hN₄
  obtain ⟨v₄, hv₄, hv₄t, hY₄⟩ := exists_map_polySpec_of_isPullback (stageMap g₄.left) (hlow N₃ g₄) v₃ hv₃
  have hv₄s : Smooth v₄ := MorphismProperty.of_isPullback hY₄ hv₃s
  obtain ⟨v₅, hv₅, hv₅t, hY₅⟩ := exists_map_polySpec_of_isPullback (stageMap g₅.left) (hlow N₄ g₅) v₄ hv₄
  have hv₅s : Smooth v₅ := MorphismProperty.of_isPullback hY₅ hv₄s
  refine ⟨o₅.left, o₅.hom, N₅.obj, N₅.hom, hN₅, v₅, hv₅s, N₅.proj, hv₅, ?_, N₅.isPullback.w⟩
  -- the two open parts at the last stage
  let a : N₅.obj ⟶ N₃.obj := N₄.lowerFst g₅ ≫ N₃.lowerFst g₄
  have ha₂ : v₅ ⁻¹ᵁ polyTorus κ (stageRing o₅.left) = a ⁻¹ᵁ O₂ := by
    have h₁ : a ≫ v₃ = v₅ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageMap g₅.left).hom)) ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (stageMap g₄.left).hom)) := by
      simp only [a, Category.assoc]
      rw [hY₄.w, reassoc_of% hY₅.w]
    change _ = a ⁻¹ᵁ v₃ ⁻¹ᵁ polyTorus κ (stageRing o₃.left)
    rw [← Scheme.Hom.comp_preimage, h₁, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, preimage_polyMap_polyTorus, preimage_polyMap_polyTorus]
  have ha₁ : (N₅.hom ≫ pX o₅) ⁻¹ᵁ Uj = a ⁻¹ᵁ O₁ := by
    have h₁ : a ≫ N₃.hom ≫ pX o₃ = N₅.hom ≫ pX o₅ := by
      have e₁ : N₃.lowerFst g₄ ≫ N₃.hom = N₄.hom ≫ D.map g₄ := pullback.condition
      have e₂ : N₄.lowerFst g₅ ≫ N₄.hom = N₅.hom ≫ D.map g₅ := pullback.condition
      simp only [a, Category.assoc]
      rw [reassoc_of% e₁, reassoc_of% e₂, hpX, hpX]
    change _ = (a ≫ N₃.hom ≫ pX o₃) ⁻¹ᵁ Uj
    rw [h₁]
  have hfin : (N₅.hom ≫ pX o₅) ⁻¹ᵁ Uj = v₅ ⁻¹ᵁ polyTorus κ (stageRing o₅.left) := by
    rw [ha₁, ha₂]
    refine le_antisymm ?_ ?_
    · exact fun x hx ↦ hg₄ (show N₄.lowerFst g₅ x ∈ N₃.lowerFst g₄ ⁻¹ᵁ O₁ from hx)
    · exact hg₅
  exact hfin

end Chart

end SGA.SGA1.ExposeXIII
