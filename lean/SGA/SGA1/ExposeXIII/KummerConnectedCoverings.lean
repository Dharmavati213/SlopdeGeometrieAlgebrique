/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KummerConnectedFibres

/-!
# SGA 1, Exposé XIII, 5.4 and 5.7: `U₁` and its Kummer coverings have connected geometric fibres

Continues `SGA.SGA1.ExposeXIII.KummerConnectedFibres`, with the same notation.

* `geometricallyConnected_complement`: the geometric fibres of `U₁ ⟶ S₁` are connected.
* `geometricallyConnected_kummer`: so are those of `U'₁ ⟶ S₁`, for `nᵢ > 0` invertible in
  `𝒪^{sh}_{X,x̄}`.

This is the first assertion of XIII 5.7 (for `g̃`, at each finite level of the limit `Ũ`) and the
connectedness in 5.4 (there over the local ring; here over its strict henselization, and after any
base change). `S` is arbitrary.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace TensorProduct

namespace SGA.SGA1.ExposeXIII

/-- Geometric connectedness may be checked over separably closed fields. -/
theorem geometricallyConnected_of_forall_isSepClosed {T B : Scheme.{u}} (q : T ⟶ B)
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ B),
      ConnectedSpace ↥(pullback q t)) : GeometricallyConnected q := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ t ↦ ?_⟩
  let j : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := h (AlgebraicClosure K) (j ≫ t)
  let m : pullback q (j ≫ t) ⟶ pullback q t :=
    pullback.map _ _ _ _ (𝟙 _) j (𝟙 _) (by simp) (by simp)
  have hm : IsPullback m (pullback.snd q (j ≫ t)) (pullback.snd q t) j := by
    refine IsPullback.of_right (h₁₂ := pullback.fst q t) (v₁₃ := q) (h₂₂ := t) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q t)
    have e : m ≫ pullback.fst q t = pullback.fst q (j ≫ t) :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    rw [e]
    exact IsPullback.of_hasPullback q (j ≫ t)
  have : Surjective m := MorphismProperty.of_isPullback hm.flip (inferInstance : Surjective j)
  exact m.surjective.connectedSpace m.continuous

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))

/-- The inverse image `U₁` in `Spec 𝒪^{sh}_{X,x̄}` of the complement `U` of `Supp D`. -/
noncomputable abbrev complementOpens : (Spec ξ.strictLocalization).Opens :=
  ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i)

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (ξ ≫ p).strictLocalization)

omit [IsSepClosed Ω] in
/-- The inverse image of `U₁` in the fibre `Z` is the open subset where no `f i` vanishes. -/
lemma fst_preimage_complementOpens :
    (pullback.fst (p.strictLocalizationMap ξ) t) ⁻¹ᵁ complementOpens ξ f =
      ⨅ i, (milnorFibre (p := p) t).basicOpen (milnorFunction t f i) := by
  apply Opens.ext
  ext z
  simp only [Opens.coe_iInf, Set.mem_iInter, SetLike.mem_coe]
  change ξ.fromSpecStrictLocalization (pullback.fst (p.strictLocalizationMap ξ) t z) ∈
    (⨅ i, X.basicOpen (f i) : X.Opens) ↔ _
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  have h : milnorFunction t f i = (milnorFibreToFibre t ≫ fibreOverFst t).appTop (f i) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [h, milnorFibreToFibre_fibreOverFst, ← Scheme.preimage_basicOpen_top]
  rfl

variable {f} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- XIII 5.7, for `ḡ`: the geometric fibres of `U₁ ⟶ S₁` are connected. -/
theorem geometricallyConnected_complement :
    GeometricallyConnected ((complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ) := by
  refine geometricallyConnected_of_forall_isSepClosed _ fun K _ _ t ↦ ?_
  have h₁ := (isPullback_morphismRestrict (pullback.fst (p.strictLocalizationMap ξ) t)
    (complementOpens ξ f)).paste_vert (IsPullback.of_hasPullback (p.strictLocalizationMap ξ) t)
  have h₂ := connectedSpace_milnorFibre_opens t hf hξ
  rw [← fst_preimage_complementOpens] at h₂
  exact h₁.isoPullback.hom.homeomorph.connectedSpace_iff.1 h₂

section Kummer

/-- Let `Q` be a regular local ring, `q` part of a regular system of parameters, `R` a local ring
weakly étale over `Q` (by a local homomorphism) and `F` its field of fractions. Then
`F[Tᵢ]/(Tᵢ^{nᵢ} - qᵢ)` is a domain. -/
theorem isDomain_kummerAlgebra_of_weaklyEtale {Q R : CommRingCat.{u}} [IsRegularLocalRing Q]
    [IsLocalRing R] (φ : Q ⟶ R) [IsLocalHom φ.hom] [WeaklyEtale (Spec.map φ)] {F : Type u} [Field F]
    [Algebra R F] [IsFractionRing R F] {I : Type} [Finite I] {n : I → ℕ} (hn : ∀ i, 0 < n i)
    {q : I → Q} (hq : IsPartOfRegularSystemOfParameters q) :
    IsDomain (KummerAlgebra n fun i ↦ algebraMap R F (φ (q i))) := by
  let Q' := KummerAlgebra n q
  have : IsRegularLocalRing Q' := KummerAlgebra.isRegularLocalRing hn hq
  let _ : Algebra Q R := φ.hom.toAlgebra
  let R' := KummerAlgebra n fun i ↦ algebraMap Q R (q i)
  have hRmem : ∀ i, algebraMap Q R (q i) ∈ maximalIdeal R := by
    intro i
    obtain ⟨k, g, hmax, -⟩ := hq
    have h₁ : q i ∈ maximalIdeal Q := by
      rw [hmax]
      exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    exact (map_mem_nonunits_iff φ.hom (q i)).2 h₁
  have : IsLocalRing R' := KummerAlgebra.isLocalRing hn hRmem
  have : IsDomain R := isDomain_of_weaklyEtale_SpecMap φ
  -- `R' = R ⊗ Q'` is weakly étale over the regular local ring `Q'`
  let e : R ⊗[Q] Q' ≃ₐ[R] R' := KummerAlgebra.baseChangeEquiv n q R
  let inr : CommRingCat.of Q' ⟶ CommRingCat.of (R ⊗[Q] Q') :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Q' →ₐ[Q] R ⊗[Q] Q').toRingHom
  have hinr : WeaklyEtale (Spec.map inr) := by
    have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct Q R Q')
    exact MorphismProperty.of_isPullback (P := @WeaklyEtale) h ‹WeaklyEtale (Spec.map φ)›
  let c : CommRingCat.of (R ⊗[Q] Q') ≅ CommRingCat.of R' := e.toRingEquiv.toCommRingCatIso
  have hψ : WeaklyEtale (Spec.map (inr ≫ c.hom)) := by
    rw [Spec.map_comp]
    infer_instance
  have hR' : IsDomain R' :=
    isDomain_of_weaklyEtale_SpecMap (Q := .of Q') (R := .of R') (inr ≫ c.hom)
  -- and `F[Tᵢ]` is a localization of it
  let e' : F ⊗[R] R' ≃ₐ[F] KummerAlgebra n fun i ↦ algebraMap R F (algebraMap Q R (q i)) :=
    KummerAlgebra.baseChangeEquiv n (fun i ↦ algebraMap Q R (q i)) F
  have hinj : Function.Injective (algebraMap R R') := KummerAlgebra.injective_algebraMap _ hn
  have hdom : IsDomain (R' ⊗[R] F) := by
    refine IsLocalization.isDomain_of_le_nonZeroDivisors (R' ⊗[R] F)
      (M := Algebra.algebraMapSubmonoid R' (nonZeroDivisors R)) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero hr
      (hinj (h.trans (map_zero _).symm))
  let e'' := (Algebra.TensorProduct.comm R F R').toRingEquiv.symm.trans e'.toRingEquiv
  exact e''.symm.injective.isDomain e''.symm.toRingHom

/-- The spectrum of the Kummer algebra over an `A`-algebra `E` is a fibre product. -/
lemma isPullback_spec_kummerAlgebra {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
    {I : Type} (n : I → ℕ) (a : I → A) :
    ∃ m : Spec (.of (KummerAlgebra n fun i ↦ algebraMap A E (a i))) ⟶
        Spec (.of (KummerAlgebra n a)),
      IsPullback m (Spec.map (CommRingCat.ofHom (algebraMap E _)))
        (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A E))) := by
  let e : E ⊗[A] KummerAlgebra n a ≃ₐ[E] KummerAlgebra n fun i ↦ algebraMap A E (a i) :=
    KummerAlgebra.baseChangeEquiv n a E
  let c : CommRingCat.of (E ⊗[A] KummerAlgebra n a) ≅
      CommRingCat.of (KummerAlgebra n fun i ↦ algebraMap A E (a i)) :=
    e.toRingEquiv.toCommRingCatIso
  let inr : CommRingCat.of (KummerAlgebra n a) ⟶ CommRingCat.of (E ⊗[A] KummerAlgebra n a) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      KummerAlgebra n a →ₐ[A] E ⊗[A] KummerAlgebra n a).toRingHom
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A E (KummerAlgebra n a))).flip
  have hc : CommRingCat.ofHom (algebraMap E (KummerAlgebra n fun i ↦ algebraMap A E (a i))) ≫
      c.inv = CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        E →+* E ⊗[A] KummerAlgebra n a) := by
    ext x
    exact e.symm.commutes x
  refine ⟨Spec.map (inr ≫ c.hom), h.of_iso (Scheme.Spec.mapIso c.symm.op) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)⟩
  · change Spec.map inr ≫ 𝟙 _ = Spec.map c.inv ≫ Spec.map (inr ≫ c.hom)
    rw [← Spec.map_comp, Category.assoc, c.hom_inv_id, Category.comp_id, Category.comp_id]
  · change Spec.map _ ≫ 𝟙 _ = Spec.map c.inv ≫ Spec.map _
    rw [← Spec.map_comp, hc, Category.comp_id]

omit [IsSepClosed Ω] [Finite ι] in
/-- The value of a function at a morphism `Spec F ⟶ Z` through the local ring of a point. -/
lemma ΓSpecIso_hom_comp_fromSpecStalk {Z : Scheme.{u}} {F : CommRingCat.{u}} (z : Z)
    (ρ : Z.presheaf.stalk z ⟶ F) (s : Γ(Z, ⊤)) :
    (Scheme.ΓSpecIso F).hom ((Spec.map ρ ≫ Z.fromSpecStalk z).appTop s) =
      ρ (Z.presheaf.germ ⊤ z trivial s) := by
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  have h₄ := Scheme.ΓSpecIso_naturality ρ
  have h₅ := ConcreteCategory.congr_hom h₄ ((Scheme.ΓSpecIso _).inv
    (Z.presheaf.germ ⊤ z trivial s))
  simp only [CommRingCat.comp_apply] at h₅ ⊢
  have h₆ : (Scheme.ΓSpecIso (Z.presheaf.stalk z)).hom ((Scheme.ΓSpecIso _).inv
      (Z.presheaf.germ ⊤ z trivial s)) = Z.presheaf.germ ⊤ z trivial s := by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  rw [h₆] at h₅
  rw [← h₅]
  congr 2

omit [IsSepClosed Ω] [Finite ι] in
/-- The value of `f i` on a morphism `Spec F ⟶ X₁` which factors through the local ring of a point
of the fibre `Z`. -/
lemma preimage_toStrictLocalizationTop {F : CommRingCat.{u}} (z : milnorFibre (p := p) t)
    (ρ : (milnorFibre (p := p) t).presheaf.stalk z ⟶ F) (γ : ξ.strictLocalization ⟶ F)
    (hγ : Spec.map γ = Spec.map ρ ≫ (milnorFibre (p := p) t).fromSpecStalk z ≫
      pullback.fst (p.strictLocalizationMap ξ) t) (i : ι) :
    γ (toStrictLocalizationTop ξ (f i)) =
      ρ ((milnorFibre (p := p) t).presheaf.germ ⊤ z trivial (milnorFunction t f i)) := by
  have h₁ : γ (toStrictLocalizationTop ξ (f i)) =
      (Scheme.ΓSpecIso F).hom ((Spec.map γ ≫ ξ.fromSpecStrictLocalization).appTop (f i)) := by
    have := Scheme.ΓSpecIso_naturality γ
    rw [Scheme.Hom.comp_appTop]
    exact (ConcreteCategory.congr_hom this (ξ.fromSpecStrictLocalization.appTop (f i))).symm
  have h₂ : Spec.map γ ≫ ξ.fromSpecStrictLocalization =
      (Spec.map ρ ≫ (milnorFibre (p := p) t).fromSpecStalk z) ≫
        milnorFibreToFibre t ≫ fibreOverFst t := by
    rw [hγ, milnorFibreToFibre_fibreOverFst]
    simp only [Category.assoc]
  have h₃ : ((Spec.map ρ ≫ (milnorFibre (p := p) t).fromSpecStalk z) ≫
      milnorFibreToFibre t ≫ fibreOverFst t).appTop (f i) =
      (Spec.map ρ ≫ (milnorFibre (p := p) t).fromSpecStalk z).appTop (milnorFunction t f i) := by
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop (milnorFibreToFibre t)]
    rfl
  rw [h₁, h₂, h₃, ΓSpecIso_hom_comp_fromSpecStalk]

omit [IsSepClosed Ω] [Finite ι] in
/-- `f i` is a unit at the points of `Spec 𝒪^{sh}_{X,x̄}` over `D(f i)`. -/
lemma toStrictLocalizationTop_notMem_iff (y : Spec ξ.strictLocalization) (i : ι) :
    toStrictLocalizationTop ξ (f i) ∉ y.asIdeal ↔
      ξ.fromSpecStrictLocalization y ∈ X.basicOpen (f i) := by
  have h : ξ.fromSpecStrictLocalization ⁻¹ᵁ X.basicOpen (f i) =
      PrimeSpectrum.basicOpen (toStrictLocalizationTop ξ (f i)) := by
    rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
    rfl
  change _ ↔ y ∈ ξ.fromSpecStrictLocalization ⁻¹ᵁ X.basicOpen (f i)
  rw [h]
  exact Iff.rfl

/-- The spectrum of a domain is connected. -/
lemma connectedSpace_spec_of_isDomain (R : CommRingCat.{u}) [IsDomain R] :
    ConnectedSpace (Spec R) := by
  have : IrreducibleSpace (PrimeSpectrum R) := inferInstance
  exact inferInstanceAs (ConnectedSpace (PrimeSpectrum R))

/-- A fibre of `φ` which becomes connected over a field extension is connected. -/
lemma isConnected_preimage_singleton_of_isPullback {P Y T : Scheme.{u}} {F : Type u} [Field F]
    {φ : P ⟶ Y} {τ : Spec (.of F) ⟶ Y} {m : T ⟶ P} {s : T ⟶ Spec (.of F)} (h : IsPullback m s φ τ)
    [ConnectedSpace T] (x : Spec (.of F)) : _root_.IsConnected (φ ⁻¹' {τ x}) := by
  have hr : φ ⁻¹' {τ x} = Set.range m := by
    ext y
    constructor
    · intro hy
      obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback h y x hy
      exact ⟨y', hy'⟩
    · rintro ⟨y', rfl⟩
      change φ (m y') = τ x
      rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
      congr 1
      exact Subsingleton.elim (α := PrimeSpectrum F) _ _
  rw [hr]
  exact isConnected_range m.continuous

include hf hξ in
omit [IsSepClosed Ω] in
/-- At the field of fractions `F` of a local ring of the fibre `Z` at which all the `f i`, `i ∈
I(x)`, vanish, the Kummer algebra `F[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` is a domain. -/
lemma isDomain_kummerAlgebra_fractionField (z : milnorFibre (p := p) t)
    (hz : ∀ i, ξ.imagePoint ∈ X.zeroLocus {f i} →
      milnorFibreToFibre t z ∈ (fibreOver (p := p) t).zeroLocus {fibreFunction t f i})
    {F : Type u} [Field F] [Algebra ((milnorFibre (p := p) t).presheaf.stalk z) F]
    [IsFractionRing ((milnorFibre (p := p) t).presheaf.stalk z) F]
    (γ : ξ.strictLocalization ⟶ .of F)
    (hγ : Spec.map γ = Spec.map (CommRingCat.ofHom
      (algebraMap ((milnorFibre (p := p) t).presheaf.stalk z) F)) ≫
      (milnorFibre (p := p) t).fromSpecStalk z ≫ pullback.fst (p.strictLocalizationMap ξ) t)
    (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn0 : ∀ i, 0 < n i) :
    IsDomain (KummerAlgebra n fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
      γ.hom (toStrictLocalizationTop ξ (f i))) := by
  have hQ := isRegularLocalRing_stalk_fibreOver t hf hξ z
  have hI : {i | milnorFibreToFibre t z ∈
      (fibreOver (p := p) t).zeroLocus {fibreFunction t f i}} =
        {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := by
    refine Set.Subset.antisymm (fun i hi ↦ ?_) fun i hi ↦ hz i hi
    change _ ∈ (fibreOver (p := p) t).zeroLocus {fibreFunction t f i} at hi
    rw [fibreFunction, mem_zeroLocus_appTop_iff, ← Scheme.Hom.comp_apply,
      milnorFibreToFibre_fibreOverFst, Scheme.Hom.comp_apply, Scheme.zeroLocus_singleton] at hi
    change ξ.imagePoint ∈ X.zeroLocus {f i}
    rw [Scheme.zeroLocus_singleton]
    exact fun hx ↦ hi (fromSpecStrictLocalization_mem_opens ξ hx _)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hξ
  have hreg : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
        (fibreOver (p := p) t).presheaf.germ ⊤ (milnorFibreToFibre t z) trivial
          (fibreFunction t f i) := by
    have h := isPartOfRegularSystemOfParameters_fibreFunction t hf z
      (Set.mem_iUnion.2 ⟨i₀, hz i₀ hi₀⟩)
    rw [hI] at h
    exact h
  have hwe := weaklyEtale_SpecMap_stalkMap (milnorFibreToFibre (p := p) t) z
  have h := isDomain_kummerAlgebra_of_weaklyEtale (F := F)
    ((milnorFibreToFibre (p := p) t).stalkMap z) hn0 hreg
  have hval : (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
      γ.hom (toStrictLocalizationTop ξ (f i))) = fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
        algebraMap ((milnorFibre (p := p) t).presheaf.stalk z) F
          ((milnorFibreToFibre (p := p) t).stalkMap z
            ((fibreOver (p := p) t).presheaf.germ ⊤ (milnorFibreToFibre t z) trivial
              (fibreFunction t f i))) := by
    funext i
    have h₁ := preimage_toStrictLocalizationTop ξ p t z
      (CommRingCat.ofHom (algebraMap ((milnorFibre (p := p) t).presheaf.stalk z) F)) γ hγ
      (f := f) i.1
    rw [germ_milnorFunction] at h₁
    exact h₁
  rw [hval]
  exact h

include hf hξ in
/-- XIII 5.7, for the Kummer coverings (and the connectedness in 5.4, after any base change): for
`nᵢ > 0` invertible in `𝒪^{sh}_{X,x̄}`, `i ∈ I(x)`, the geometric fibres over `S₁` of
`U'₁ = U₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` are connected. -/
theorem geometricallyConnected_kummer (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
    (hn0 : ∀ i, 0 < n i) (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    GeometricallyConnected ((Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
      (relativeAbhyankarRing ξ f _ n))) ⁻¹ᵁ complementOpens ξ f).ι ≫
        Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
          (relativeAbhyankarRing ξ f _ n))) ≫ p.strictLocalizationMap ξ) := by
  classical
  refine geometricallyConnected_of_forall_isSepClosed _ fun K _ _ t ↦ ?_
  let A := ξ.strictLocalization
  let I := {i | ξ.imagePoint ∈ X.zeroLocus {f i}}
  let a : I → A := fun i ↦ toStrictLocalizationTop ξ (f i)
  let π : Spec (.of (KummerAlgebra n a)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))
  let U₁ := complementOpens ξ f
  let Z := milnorFibre (p := p) t
  let fstZ : Z ⟶ Spec A := pullback.fst (p.strictLocalizationMap ξ) t
  let V : Z.Opens := fstZ ⁻¹ᵁ U₁
  have hVeq : V = ⨅ i, Z.basicOpen (milnorFunction t f i) := fst_preimage_complementOpens ξ p f t
  have hVconn : ConnectedSpace (V : Scheme.{u}) := hVeq ▸ connectedSpace_milnorFibre_opens t hf hξ
  have hVaff : IsAffineOpen V := by
    have := Fintype.ofFinite ι
    have h : V = Z.basicOpen (∏ i, milnorFunction t f i) := by
      rw [hVeq]
      apply Opens.ext
      ext z
      simp only [Opens.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Scheme.mem_basicOpen_top,
        map_prod, IsUnit.prod_univ_iff]
    rw [h]
    exact (isAffineOpen_top Z).basicOpen _
  -- `V` as the spectrum of a ring `E`
  let E := Γ(Z, V)
  let eV : (V : Scheme.{u}) ≅ Spec E := hVaff.isoSpec
  let e : Spec E ⟶ Spec A := eV.inv ≫ V.ι ≫ fstZ
  obtain ⟨α, hα⟩ : ∃ α : CommRingCat.of A ⟶ E, Spec.map α = e := ⟨_, Spec.map_preimage e⟩
  let _ : Algebra A E := α.hom.toAlgebra
  obtain ⟨m, hm⟩ := isPullback_spec_kummerAlgebra (E := E) n a
  have hm' : IsPullback m (Spec.map (CommRingCat.ofHom (algebraMap E _))) π e := hα ▸ hm
  -- the target is `P = Spec E[Tᵢ]`
  let P := Spec (.of (KummerAlgebra n fun i ↦ algebraMap A E (a i)))
  let φ : P ⟶ Spec E := Spec.map (CommRingCat.ofHom (algebraMap E _))
  suffices hP : ConnectedSpace P by
    have h₁ : IsPullback m (φ ≫ eV.inv) π (V.ι ≫ fstZ) := by
      refine hm'.of_iso (Iso.refl _) (Iso.refl _) eV.symm (Iso.refl _) (by simp) (by simp [φ])
        (by simp) (by simp [e])
    have h₂ : IsPullback (π ∣_ U₁) (π ⁻¹ᵁ U₁).ι U₁.ι π := isPullback_morphismRestrict π U₁
    have h₃ : IsPullback (fstZ ∣_ U₁) V.ι U₁.ι fstZ := isPullback_morphismRestrict fstZ U₁
    -- the part of `P` over `U₁`
    have h₄ : IsPullback (h₂.lift (φ ≫ eV.inv ≫ fstZ ∣_ U₁) m (by
        rw [Category.assoc, Category.assoc, h₃.w, ← h₁.w.symm, Category.assoc])) (φ ≫ eV.inv)
        (π ∣_ U₁) (fstZ ∣_ U₁) := by
      refine IsPullback.of_right ?_ (by rw [h₂.lift_fst, Category.assoc]) h₂.flip
      rw [h₂.lift_snd, h₃.w]
      exact h₁
    have h₅ := h₃.paste_vert (IsPullback.of_hasPullback (p.strictLocalizationMap ξ) t)
    have h₆ := h₄.flip.paste_horiz h₅.flip
    have h₇ : (π ⁻¹ᵁ U₁).ι ≫ π ≫ p.strictLocalizationMap ξ =
        (π ∣_ U₁) ≫ U₁.ι ≫ p.strictLocalizationMap ξ := by
      rw [← Category.assoc, ← h₂.w, Category.assoc]
    have h₈ : IsPullback (pullback.fst ((π ⁻¹ᵁ U₁).ι ≫ π ≫ p.strictLocalizationMap ξ) t)
        (pullback.snd ((π ⁻¹ᵁ U₁).ι ≫ π ≫ p.strictLocalizationMap ξ) t)
        ((π ∣_ U₁) ≫ U₁.ι ≫ p.strictLocalizationMap ξ) t :=
      h₇ ▸ IsPullback.of_hasPullback _ t
    exact (h₆.flip.isoIsPullback _ _ h₈).hom.homeomorph.connectedSpace_iff.1 hP
  -- `P ⟶ Spec E` is finite étale
  have hunit : ∀ i, IsUnit (algebraMap A E (a i)) := by
    intro i
    by_contra hni
    obtain ⟨q, hq, hmem⟩ := exists_max_ideal_of_mem_nonunits hni
    let y : Spec E := ⟨q, hq.isPrime⟩
    have hy : Spec.map α y ∈ U₁ := by
      rw [hα]
      change eV.inv y ∈ (V.ι ⁻¹ᵁ V)
      exact (eV.inv y).2
    have hy' : ξ.fromSpecStrictLocalization (Spec.map α y) ∈ X.basicOpen (f i) :=
      (iInf_le (fun i ↦ X.basicOpen (f i)) i.1) hy
    exact (toStrictLocalizationTop_notMem_iff ξ (Spec.map α y) i.1).2 hy' hmem
  have hunitn : ∀ i, IsUnit (n i : E) := fun i ↦ by
    have := (hn i).map (algebraMap A E)
    rwa [map_natCast] at this
  have hfin : Finite I := inferInstance
  have hetale : Algebra.Etale E (KummerAlgebra n fun i ↦ algebraMap A E (a i)) :=
    KummerAlgebra.etale hunitn hunit
  have hint : Algebra.IsIntegral E (KummerAlgebra n fun i ↦ algebraMap A E (a i)) :=
    KummerAlgebra.isIntegral _ hn0
  have : Etale φ := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hetale)
  have : IsIntegralHom φ := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr hint
  have : ConnectedSpace (Spec E) := eV.hom.homeomorph.connectedSpace_iff.1 hVconn
  -- a point of `Z` where all the `f i`, `i ∈ I`, vanish
  obtain ⟨z, hz⟩ := exists_milnorFibre_forall_mem_zeroLocus t hf hξ
  have := isDomain_stalk_milnorFibre t hf hξ z
  let R := Z.presheaf.stalk z
  let F := FractionRing R
  let ρ : R ⟶ CommRingCat.of F := CommRingCat.ofHom (algebraMap R F)
  have hρ : Function.Injective ρ := IsFractionRing.injective R F
  let τ : Spec (.of F) ⟶ Z := Spec.map ρ ≫ Z.fromSpecStalk z
  have hτ : Set.range τ ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, hVeq]
    rintro _ ⟨y, rfl⟩
    rw [Opens.coe_iInf, Set.mem_iInter]
    intro i
    change y ∈ τ ⁻¹ᵁ Z.basicOpen (milnorFunction t f i)
    rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
    have h₁ : (Scheme.ΓSpecIso (.of F)).hom (τ.appTop (milnorFunction t f i)) ≠ 0 := by
      rw [ΓSpecIso_hom_comp_fromSpecStalk]
      exact fun h ↦ germ_milnorFunction_ne_zero t hf hξ z i (hρ (h.trans (map_zero _).symm))
    intro hmem
    have hy : y.asIdeal = ⊥ := (eq_bot_or_eq_top (α := Ideal F) y.asIdeal).resolve_right y.2.ne_top
    exact h₁ ((Submodule.mem_bot F).1 (hy ▸ hmem))
  let τE : Spec (.of F) ⟶ Spec E := IsOpenImmersion.lift V.ι τ hτ ≫ eV.hom
  obtain ⟨β, hβ⟩ : ∃ β : E ⟶ CommRingCat.of F, Spec.map β = τE := ⟨_, Spec.map_preimage τE⟩
  let _ : Algebra E F := β.hom.toAlgebra
  obtain ⟨m', hmm'⟩ := isPullback_spec_kummerAlgebra (E := F) n fun i ↦ algebraMap A E (a i)
  have hβτ : Spec.map β ≫ eV.inv ≫ V.ι = τ := by
    rw [hβ, Category.assoc, eV.hom_inv_id_assoc]
    exact IsOpenImmersion.lift_fac _ _ _
  have hγ : Spec.map (α ≫ β) = Spec.map ρ ≫ (milnorFibre (p := p) t).fromSpecStalk z ≫
      pullback.fst (p.strictLocalizationMap ξ) t := by
    rw [Spec.map_comp, hα, ← Category.assoc (Spec.map ρ)]
    change Spec.map β ≫ eV.inv ≫ V.ι ≫ fstZ = τ ≫ fstZ
    rw [← hβτ]
    simp only [Category.assoc]
  have hdom : IsDomain (KummerAlgebra n fun i ↦ algebraMap E F (algebraMap A E (a i))) :=
    isDomain_kummerAlgebra_fractionField ξ p t hf hξ z hz (α ≫ β) hγ n hn0
  have : ConnectedSpace (Spec (.of (KummerAlgebra n fun i ↦
    algebraMap E F (algebraMap A E (a i))))) := connectedSpace_spec_of_isDomain _
  have hη := isConnected_preimage_singleton_of_isPullback hmm' (closedPoint F)
  exact ConnectedSpace.of_isOpenMap_of_isClosedMap φ.isOpenMap φ.isClosedMap hη

end Kummer

end SGA.SGA1.ExposeXIII
