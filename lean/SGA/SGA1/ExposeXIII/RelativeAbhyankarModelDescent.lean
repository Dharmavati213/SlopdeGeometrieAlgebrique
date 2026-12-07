/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.FiniteEtale
import SGA.Foundations.Limits.PolynomialApproximation
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModel

/-!
# SGA 1, Exposé XIII, 5.5: models of `V₁` over finite type `ℤ`-algebras

`HasModel R ρ a V₁`: the covering `V₁` of `U₁ ⊆ Spec A` is the inverse image of an étale covering of
`D(∏ tᵢ) ⊆ Y`, with `Y` affine and étale over `Spec R[tᵢ, u_k]`, along a morphism `Spec A ⟶ Y` under
which `tᵢ ↦ aᵢ`. (A scheme version of the models of `RelativeAbhyankarModel`.)

* `HasModel.exists_fg`: a model over `R` comes from a model over a finitely generated subring of `R`.
* `HasModel.exists_ring`: the ring form used by `exists_hasSections_of_model`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace Opposite
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {A : Type u} [CommRing A] {I κ : Type} [Fintype I]

/-- The open subset `D(∏ tᵢ)` of `Spec R[tᵢ, u_k]`. -/
noncomputable abbrev coordOpen (R : Type u) [CommRing R] (I κ : Type) [Fintype I] :
    (Spec (.of (MvPolynomial (I ⊕ κ) R))).Opens :=
  PrimeSpectrum.basicOpen (∏ i : I, MvPolynomial.X (Sum.inl i))

/-- The morphism `Spec A ⟶ Spec R[tᵢ, u_k]`, `tᵢ ↦ aᵢ`, `u_k ↦ h_k`. -/
noncomputable abbrev coordSpec (R : Type u) [CommRing R] (ρ : R →+* A) (a : I → A) (h : κ → A) :
    Spec (.of A) ⟶ Spec (.of (MvPolynomial (I ⊕ κ) R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom ρ (Sum.elim a h)))

variable (κ) in
/-- `V₁` has a model over `R` (a ring mapping to `A`): an affine étale `Y` over `Spec R[tᵢ, u_k]`, a
morphism `Spec A ⟶ Y` with `tᵢ ↦ aᵢ`, and an étale covering of `D(∏ tᵢ) ⊆ Y` with inverse image
`V₁`. The finite set `s ⊆ A` is required to come from functions on `Y`. -/
def HasModel (R : Type u) [CommRing R] (ρ : R →+* A) (a : I → A) {U₁ : (Spec (.of A)).Opens}
    (V₁ : FEt (U₁ : Scheme.{u})) (s : Finset A) : Prop :=
  ∃ (h : κ → A) (Y : Scheme.{u}) (_ : IsAffine Y) (q : Y ⟶ Spec (.of (MvPolynomial (I ⊕ κ) R)))
    (_ : Etale q) (m : Spec (.of A) ⟶ Y) (V : FEt ((q ⁻¹ᵁ coordOpen R I κ : Y.Opens) : Scheme.{u}))
    (w : (U₁ : Scheme.{u}) ⟶ (q ⁻¹ᵁ coordOpen R I κ : Y.Opens)),
    m ≫ q = coordSpec R ρ a h ∧ w ≫ (q ⁻¹ᵁ coordOpen R I κ).ι = U₁.ι ≫ m ∧
      Nonempty (V₁ ≅ (FEt.pullback w).obj V) ∧
      ∀ x ∈ s, ∃ y : Γ(Y, ⊤), (Scheme.ΓSpecIso (.of A)).hom (m.appTop y) = x

/-- Pulling a model back along `ε : Y' ⟶ Y`, when `Spec A ⟶ Y` factors through `ε`. -/
lemma exists_refine {Y Y' : Scheme.{u}} {D : Y.Opens} (V : FEt (D : Scheme.{u}))
    {U₁ : (Spec (.of A)).Opens} {m : Spec (.of A) ⟶ Y} (w : (U₁ : Scheme.{u}) ⟶ D)
    (hw : w ≫ D.ι = U₁.ι ≫ m) (ε : Y' ⟶ Y) (m' : Spec (.of A) ⟶ Y') (hm' : m' ≫ ε = m) :
    ∃ w' : (U₁ : Scheme.{u}) ⟶ (ε ⁻¹ᵁ D : Y'.Opens), w' ≫ (ε ⁻¹ᵁ D).ι = U₁.ι ≫ m' ∧
      Nonempty ((FEt.pullback w).obj V ≅
        (FEt.pullback w').obj ((FEt.pullback (ε ∣_ D)).obj V)) := by
  have sq := isPullback_morphismRestrict ε D
  let w' : (U₁ : Scheme.{u}) ⟶ (ε ⁻¹ᵁ D : Y'.Opens) := sq.lift w (U₁.ι ≫ m') (by
    rw [hw, Category.assoc, hm'])
  have h₁ : w' ≫ (ε ∣_ D) = w := sq.lift_fst _ _ _
  exact ⟨w', sq.lift_snd _ _ _,
    ⟨((MorphismProperty.Over.pullbackCongr h₁.symm).app V) ≪≫
      (MorphismProperty.Over.pullbackComp w' (ε ∣_ D)).app V⟩⟩

/-- The ring form of a model. -/
theorem HasModel.exists_ring {R : Type u} [CommRing R] {ρ : R →+* A} {a : I → A}
    {U₁ : (Spec (.of A)).Opens} {V₁ : FEt (U₁ : Scheme.{u})} {s : Finset A}
    (H : HasModel κ R ρ a V₁ s) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (MvPolynomial (I ⊕ κ) R) B)
      (_ : Algebra.Etale (MvPolynomial (I ⊕ κ) R) B) (β : B →+* A) (U₀ : (Spec (.of B)).Opens)
      (_ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R B i))
      (V : FEt (U₀ : Scheme.{u})) (w : (U₁ : Scheme.{u}) ⟶ U₀),
      (∀ x, β (algebraMap (MvPolynomial (I ⊕ κ) R) B (MvPolynomial.C x)) = ρ x) ∧
      (∀ i, β (modelCoord (κ := κ) R B i) = a i) ∧ (∀ x ∈ s, x ∈ Set.range β) ∧
      w ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β) ∧
      Nonempty (V₁ ≅ (FEt.pullback w).obj V) := by
  obtain ⟨h, Y, _, q, _, m, V, w, hm, hw, ⟨e⟩, hs⟩ := H
  let P := MvPolynomial (I ⊕ κ) R
  let ε : Spec Γ(Y, ⊤) ⟶ Y := Y.isoSpec.inv
  let φ : CommRingCat.of P ⟶ Γ(Y, ⊤) := Spec.preimage (ε ≫ q)
  have hφ : Spec.map φ = ε ≫ q := Spec.map_preimage _
  let β : Γ(Y, ⊤) ⟶ CommRingCat.of A := Spec.preimage (m ≫ Y.isoSpec.hom)
  have hβ : Spec.map β = m ≫ Y.isoSpec.hom := Spec.map_preimage _
  have hφβ : φ ≫ β = CommRingCat.ofHom (MvPolynomial.eval₂Hom ρ (Sum.elim a h)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hβ, hφ, Category.assoc, Iso.hom_inv_id_assoc, hm]
  have hβm : Spec.map β ≫ ε = m := by
    rw [hβ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨w', hw', ⟨e'⟩⟩ := exists_refine V w hw ε (Spec.map β) hβm
  let _ : Algebra P Γ(Y, ⊤) := φ.hom.toAlgebra
  have het : Algebra.Etale P Γ(Y, ⊤) := by
    have h₁ : Etale (Spec.map φ) := by
      rw [hφ]
      infer_instance
    exact RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h₁)
  refine ⟨Γ(Y, ⊤), inferInstance, inferInstance, het, β.hom, ε ⁻¹ᵁ (q ⁻¹ᵁ coordOpen R I κ), ?_,
    (FEt.pullback (ε ∣_ (q ⁻¹ᵁ coordOpen R I κ))).obj V, w', fun x ↦ ?_, fun i ↦ ?_, fun x hx ↦ ?_,
    hw', ⟨e ≪≫ e'⟩⟩
  · have h₁ : ε ⁻¹ᵁ (q ⁻¹ᵁ coordOpen R I κ) = Spec.map φ ⁻¹ᵁ coordOpen R I κ := by
      rw [hφ]
      rfl
    have h₂ : ∏ i : I, modelCoord (κ := κ) R Γ(Y, ⊤) i =
        φ.hom (∏ i : I, MvPolynomial.X (Sum.inl i)) := (map_prod φ.hom _ _).symm
    rw [h₁, h₂]
    rfl
  · have := congr($(hφβ).hom (MvPolynomial.C x))
    exact this.trans (MvPolynomial.eval₂_C _ _ _)
  · have := congr($(hφβ).hom (MvPolynomial.X (Sum.inl i)))
    exact this.trans (MvPolynomial.eval₂_X _ _ _)
  · obtain ⟨y, hy⟩ := hs x hx
    refine ⟨y, ?_⟩
    rw [← hy]
    have h₁ : β = m.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom := by
      apply Spec.map_injective
      rw [hβ, Spec.map_comp, ← Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom]
    rw [h₁]
    rfl

section Descent

variable {R : Type u} [CommRing R]

/-- Base changes of an affine étale morphism in a diagram are affine and étale. -/
lemma isAffineHom_and_etale_snd {J : Type*} [Category J] (E : J ⥤ Scheme.{u}) {j : J}
    {Y : Scheme.{u}} (q : Y ⟶ E.obj j) [IsAffineHom q] [Etale q] (k : Over j) :
    IsAffineHom (pullback.snd q (E.map k.hom)) ∧ Etale (pullback.snd q (E.map k.hom)) :=
  ⟨MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback q (E.map k.hom)) ‹_›, inferInstance⟩

/-- An affine étale `Y` over `Spec R[σ]` comes from some `Spec R_j[σ]`, `R_j ⊆ R` finitely generated
over `ℤ`, together with a given finite set of functions. -/
lemma exists_etale_fg {σ : Type} {Y : Scheme.{u}} [IsAffine Y]
    (q : Y ⟶ Spec (.of (MvPolynomial σ R))) [Etale q] (s : Finset Γ(Y, ⊤)) :
    ∃ (j : (Algebra.FGSubalgebra ℤ R)ᵒᵖ) (Yj : Scheme.{u})
      (qj : Yj ⟶ (Algebra.FGSubalgebra.polynomialSchemeDiagram ℤ R σ).obj j) (e : Y ⟶ Yj),
      IsAffine Yj ∧ Etale qj ∧
        IsPullback e q qj ((Algebra.FGSubalgebra.polynomialSpecCone ℤ R σ).π.app j) ∧
        ∀ y ∈ s, ∃ yj : Γ(Yj, ⊤), e.appTop yj = y := by
  classical
  let E := Algebra.FGSubalgebra.polynomialSchemeDiagram ℤ R σ
  let c := Algebra.FGSubalgebra.polynomialSpecCone ℤ R σ
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitPolynomialSpecCone ℤ R σ
  obtain ⟨j, Yj, qj, e, _, hqj, sq⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_isAffine_of_hasRingHomProperty (P := @Etale)
      (E := E) (c := c) CommRingCat.colimitDescends_etale hc q ‹_›
  have : Etale qj := hqj
  have : IsAffineHom qj := isAffineHom_of_isAffine _
  let cone := Scheme.baseChangeConeOver (E := E) (c := c) sq
  have hcone : IsLimit cone := Scheme.isLimitBaseChangeConeOver (E := E) (c := c) hc sq
  have hsnd (k : Over j) := isAffineHom_and_etale_snd E qj k
  have haff (k : Over j) : IsAffine ((Scheme.baseChangeDiagramOver E qj).obj k) :=
    have : IsAffine (E.obj k.left) := inferInstance
    @isAffine_of_isAffineHom _ _ (pullback.snd qj (E.map k.hom)) (hsnd k).1 this
  obtain ⟨hΓ⟩ := nonempty_isColimit_Γ_mapCocone (Scheme.baseChangeDiagramOver E qj) cone hcone
  have hrep (y : Γ(Y, ⊤)) : ∃ (k : Over j) (yk : Γ((Scheme.baseChangeDiagramOver E qj).obj k, ⊤)),
      (cone.π.app k).appTop yk = y := by
    obtain ⟨k, yk, hyk⟩ := Concrete.isColimit_exists_rep _ hΓ y
    exact ⟨k.unop, yk, hyk⟩
  choose k yk hyk using hrep
  obtain ⟨l, hl⟩ : ∃ l : Over j, ∀ y ∈ s, Nonempty (l ⟶ k y) := by
    obtain ⟨l, hl⟩ := IsCofiltered.inf_objs_exists (s.image k)
    exact ⟨l, fun z hz ↦ hl (Finset.mem_image_of_mem k hz)⟩
  refine ⟨l.left, (Scheme.baseChangeDiagramOver E qj).obj l, pullback.snd qj (E.map l.hom),
    cone.π.app l, haff l, (hsnd l).2, Scheme.isPullback_baseChangeCone sq l, fun y hy ↦ ?_⟩
  obtain ⟨g⟩ := hl y hy
  refine ⟨((Scheme.baseChangeDiagramOver E qj).map g).appTop (yk y), ?_⟩
  have h₁ := congrArg Scheme.Hom.appTop (cone.w g)
  rw [Scheme.Hom.comp_appTop] at h₁
  exact (congr($(h₁).hom (yk y))).trans (hyk y)

/-- The open `D(∏ tᵢ)` is compatible with maps of coefficient rings. -/
lemma preimage_coordOpen {R' R'' : Type u} [CommRing R'] [CommRing R''] (φ : R' →+* R'') :
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I ⊕ κ) φ)) ⁻¹ᵁ coordOpen R' I κ =
      coordOpen R'' I κ := by
  have h : (∏ i : I, MvPolynomial.X (Sum.inl i) : MvPolynomial (I ⊕ κ) R'') =
      MvPolynomial.map φ (∏ i : I, MvPolynomial.X (Sum.inl i)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (MvPolynomial.map_X _ _).symm
  change _ = PrimeSpectrum.basicOpen _
  rw [h]
  rfl

/-- The coordinate morphism is compatible with maps of coefficient rings. -/
lemma coordSpec_comp {R' R'' : Type u} [CommRing R'] [CommRing R''] (φ : R' →+* R'') (ρ : R'' →+* A)
    (a : I → A) (h : κ → A) :
    coordSpec R'' ρ a h ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I ⊕ κ) φ)) =
      coordSpec R' (ρ.comp φ) a h := by
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun x ↦ ?_) fun v ↦ ?_)
  · change MvPolynomial.eval₂Hom ρ _ (MvPolynomial.map φ (MvPolynomial.C x)) = _
    simp
  · change MvPolynomial.eval₂Hom ρ _ (MvPolynomial.map φ (MvPolynomial.X v)) = _
    simp

/-- **Models descend to finitely generated subrings.** -/
theorem HasModel.exists_fg [Finite κ] {ρ : R →+* A} {a : I → A} {U₁ : (Spec (.of A)).Opens}
    {V₁ : FEt (U₁ : Scheme.{u})} {s : Finset A} (H : HasModel κ R ρ a V₁ s) :
    ∃ R₀ : Subalgebra ℤ R, R₀.FG ∧
      HasModel κ R₀ (ρ.comp R₀.val.toRingHom) a V₁ s := by
  classical
  obtain ⟨h, Y, _, q, _, m, V, w, hm, hw, ⟨eV⟩, hs⟩ := H
  choose! y hy using hs
  let σ := I ⊕ κ
  let E := Algebra.FGSubalgebra.polynomialSchemeDiagram ℤ R σ
  let c := Algebra.FGSubalgebra.polynomialSpecCone ℤ R σ
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitPolynomialSpecCone ℤ R σ
  obtain ⟨j, Yj, qj, e, _, _, sq, hsj⟩ := exists_etale_fg (σ := σ) q (s.image y)
  let D (k : (Algebra.FGSubalgebra ℤ R)ᵒᵖ) : (E.obj k).Opens := coordOpen k.unop.1 I κ
  have hDc (k : (Algebra.FGSubalgebra ℤ R)ᵒᵖ) : c.π.app k ⁻¹ᵁ D k = coordOpen R I κ :=
    preimage_coordOpen (I := I) (κ := κ) k.unop.1.val.toRingHom
  have hDE {k k' : (Algebra.FGSubalgebra ℤ R)ᵒᵖ} (g : k ⟶ k') : E.map g ⁻¹ᵁ D k' = D k :=
    preimage_coordOpen (I := I) (κ := κ) (Subalgebra.inclusion (leOfHom g.unop)).toRingHom
  -- the open subset `D(∏ tᵢ)` of `Yj`, and its inverse image in `Y`
  let Uj : Yj.Opens := qj ⁻¹ᵁ D j
  have hU : q ⁻¹ᵁ coordOpen R I κ = e ⁻¹ᵁ Uj := by
    have h₁ : e ⁻¹ᵁ Uj = (e ≫ qj) ⁻¹ᵁ D j := rfl
    rw [h₁, sq.w]
    change q ⁻¹ᵁ _ = q ⁻¹ᵁ (c.π.app j ⁻¹ᵁ D j)
    rw [hDc]
  revert V w
  rw [hU]
  intro V w hw eV
  -- `V` comes from a finite level
  let pj : (Uj : Scheme.{u}) ⟶ E.obj j := Uj.ι ≫ qj
  have : IsAffine (E.obj j) := inferInstance
  have hqjaff : IsAffineHom qj := isAffineHom_of_isAffine _
  have hDaff : IsAffineOpen (D j) := IsAffineOpen.Spec_basicOpen _
  have hUjaff : IsAffineOpen Uj := hDaff.preimage qj
  have : IsAffine (Uj : Scheme.{u}) := hUjaff
  have hpj : IsAffineHom pj := isAffineHom_of_isAffine _
  have hsqU : IsPullback (e ∣_ Uj) ((e ⁻¹ᵁ Uj).ι ≫ q) pj (c.π.app j) :=
    (isPullback_morphismRestrict e Uj).paste_vert sq
  let cone := Scheme.baseChangeConeOver (E := E) (c := c) hsqU
  have hcone : IsLimit cone := Scheme.isLimitBaseChangeConeOver (E := E) (c := c) hc hsqU
  have := Scheme.compactSpace_baseChangeDiagram (E := E) pj
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) pj
  let vh : V.left ⟶ cone.pt := V.hom
  have : IsFinite vh := V.prop.1
  have : Etale vh := V.prop.2
  obtain ⟨k, Vk, qk, ek, _, _, sqk⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_isFinite_of_etale hcone vh
  -- the model over `R_k`
  let Rk := k.left.unop.1
  let Yk : Scheme.{u} := pullback qj (E.map k.hom)
  let q' : Yk ⟶ E.obj k.left := pullback.snd qj (E.map k.hom)
  obtain ⟨haffk, hetk⟩ := isAffineHom_and_etale_snd E qj k
  have : IsAffine (E.obj k.left) := inferInstance
  have hYk : IsAffine Yk := @isAffine_of_isAffineHom _ _ q' haffk this
  let eY : Y ⟶ Yk := (Scheme.baseChangeConeOver (E := E) (c := c) sq).π.app k
  have heY : eY ≫ q' = q ≫ c.π.app k.left := pullback.lift_snd _ _ _
  have heY' : eY ≫ pullback.fst qj (E.map k.hom) = e := pullback.lift_fst _ _ _
  let m' : Spec (.of A) ⟶ Yk := m ≫ eY
  have hm' : m' ≫ q' = coordSpec Rk (ρ.comp Rk.val.toRingHom) a h := by
    rw [Category.assoc, heY, reassoc_of% hm]
    exact coordSpec_comp Rk.val.toRingHom ρ a h
  let Uk : Yk.Opens := q' ⁻¹ᵁ D k.left
  have hUk : Uk = pullback.fst qj (E.map k.hom) ⁻¹ᵁ Uj := by
    have h₁ : pullback.fst qj (E.map k.hom) ⁻¹ᵁ Uj =
        (pullback.fst qj (E.map k.hom) ≫ qj) ⁻¹ᵁ D j := rfl
    rw [h₁, pullback.condition]
    change q' ⁻¹ᵁ _ = q' ⁻¹ᵁ (E.map k.hom ⁻¹ᵁ D j)
    exact congrArg (q' ⁻¹ᵁ ·) (hDE k.hom).symm
  -- `Uk ⟶ Uj ×_{E_j} E_k`
  let Qk : Scheme.{u} := pullback pj (E.map k.hom)
  let τ₁ : (Uk : Scheme.{u}) ⟶ Uj := IsOpenImmersion.lift Uj.ι
    (Uk.ι ≫ pullback.fst qj (E.map k.hom)) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hz : Uk.ι z ∈ pullback.fst qj (E.map k.hom) ⁻¹ᵁ Uj := hUk ▸ z.2
      exact hz)
  have hτ₁ : τ₁ ≫ Uj.ι = Uk.ι ≫ pullback.fst qj (E.map k.hom) := IsOpenImmersion.lift_fac _ _ _
  let τ : (Uk : Scheme.{u}) ⟶ Qk := pullback.lift τ₁ (Uk.ι ≫ q') (by
    rw [← Category.assoc, hτ₁, Category.assoc, Category.assoc, pullback.condition])
  let wk : (U₁ : Scheme.{u}) ⟶ Uk := IsOpenImmersion.lift Uk.ι (U₁.ι ≫ m') (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, hUk]
    change pullback.fst qj (E.map k.hom) ((U₁.ι ≫ m ≫ eY) z) ∈ Uj
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, heY', ← reassoc_of% hw]
    exact (w z).2)
  have hwk : wk ≫ Uk.ι = U₁.ι ≫ m' := IsOpenImmersion.lift_fac _ _ _
  let cw : (e ⁻¹ᵁ Uj : Scheme.{u}) ⟶ Qk := cone.π.app k
  have hcw₁ : cw ≫ pullback.fst pj (E.map k.hom) = e ∣_ Uj := pullback.lift_fst _ _ _
  have hcw₂ : cw ≫ pullback.snd pj (E.map k.hom) = ((e ⁻¹ᵁ Uj).ι ≫ q) ≫ c.π.app k.left :=
    pullback.lift_snd _ _ _
  have hcomp : w ≫ cw = wk ≫ τ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hcw₁, pullback.lift_fst, ← cancel_mono Uj.ι,
        Category.assoc, Category.assoc, hτ₁, morphismRestrict_ι, reassoc_of% hwk, Category.assoc,
        heY', reassoc_of% hw]
    · have h₁ : m' ≫ q' = m ≫ q ≫ c.π.app k.left := by rw [Category.assoc, heY]
      rw [Category.assoc, Category.assoc, hcw₂, pullback.lift_snd, reassoc_of% hwk, h₁,
        Category.assoc, reassoc_of% hw]
  let Vk' : FEt Qk := MorphismProperty.Over.mk ⊤ qk ⟨‹_›, ‹_›⟩
  have eVk : V ≅ (FEt.pullback cw).obj Vk' :=
    MorphismProperty.Over.isoMk sqk.isoPullback sqk.isoPullback_hom_snd
  refine ⟨Rk, k.left.unop.2, h, Yk, hYk, q', hetk, m', (FEt.pullback τ).obj Vk', wk, hm', hwk,
    ⟨eV ≪≫ (FEt.pullback w).mapIso eVk ≪≫ ((MorphismProperty.Over.pullbackComp w cw).app Vk').symm ≪≫
      (MorphismProperty.Over.pullbackCongr hcomp).app Vk' ≪≫
      (MorphismProperty.Over.pullbackComp wk τ).app Vk'⟩, fun x hx ↦ ?_⟩
  obtain ⟨yj, hyj⟩ := hsj (y x) (Finset.mem_image_of_mem y hx)
  refine ⟨(pullback.fst qj (E.map k.hom)).appTop yj, ?_⟩
  have h₁ : m' ≫ pullback.fst qj (E.map k.hom) = m ≫ e := by rw [Category.assoc, heY']
  have h₂ := congrArg Scheme.Hom.appTop h₁
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h₂
  have h₃ := congr($(h₂).hom yj)
  change m'.appTop ((pullback.fst qj (E.map k.hom)).appTop yj) = m.appTop (e.appTop yj) at h₃
  rw [h₃, hyj, hy x hx]

end Descent

end SGA.SGA1.ExposeXIII
