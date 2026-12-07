/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.ConnectedAway
import SGA.Foundations.StrictLocalizationFunctorialFlat
import SGA.Foundations.StrictLocalizationWeaklyEtale
import SGA.SGA1.ExposeXIII.NormalCrossingsBaseChange
import SGA.SGA1.ExposeXIII.RelativeAbhyankar
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZero

/-!
# SGA 1, Exposé XIII, 5.7: the geometric fibres of `U₁` and of its Kummer coverings are connected

Let `D = ∑ div fᵢ` have strictly normal crossings relative to `S`, `ξ` a geometric point of `X` over
a point `x` of `Supp D`, `X₁ = Spec 𝒪^{sh}_{X,x̄}`, `S₁ = Spec 𝒪^{sh}_{S,s̄}`, `U₁ ⊂ X₁` the inverse
image of `U = X - Supp D` and `X'₁ = X₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`, `i ∈ I(x)`, for arbitrary integers
`nᵢ > 0`. The fibres of `U₁` and of `U'₁ = U₁ ×_{X₁} X'₁` over every field-valued point of `S₁` are
connected (SGA: "`ḡ` and `g̃` are `0`-acyclic", XIII 5.7, first assertion, at a finite level).
`S` is arbitrary.

SGA deduces this from SGA 4 XV 4.1. Here: the fibre `Z` of `X₁` over `t` is connected (Milnor fibre
of a smooth morphism) and weakly étale over the fibre `X_t`, so its local rings are normal domains;
hence removing the divisor leaves it connected. The fibre of `U'₁` is finite and locally free over
this one, and it is irreducible over the generic point of `Spec 𝒪_{Z,z}`, for a point `z` at which
all `fᵢ`, `i ∈ I(x)`, vanish.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] {ξ : Spec (.of Ω) ⟶ X} {p : X ⟶ S}

section Points

/-- Every point of `Spec 𝒪^{sh}_{X,x̄}` maps to a generization of `x`. -/
lemma fromSpecStrictLocalization_mem_opens (ξ : Spec (.of Ω) ⟶ X) {W : X.Opens}
    (hW : ξ.imagePoint ∈ W) (y : Spec ξ.strictLocalization) :
    ξ.fromSpecStrictLocalization y ∈ W := by
  have h : y ⤳ closedPoint ξ.strictLocalization := IsLocalRing.specializes_closedPoint y
  have h' := h.map ξ.fromSpecStrictLocalization.continuous
  rw [ξ.fromSpecStrictLocalization_closedPoint] at h'
  exact h'.mem_open W.2 hW

end Points

section Fibre

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (ξ ≫ p).strictLocalization)

/-- The fibre `Z = X₁ ×_{S₁} Spec K` of the strict localization. -/
noncomputable abbrev milnorFibre : Scheme.{u} := pullback (p.strictLocalizationMap ξ) t

/-- The fibre `X_K = X ×_S Spec K`. -/
noncomputable abbrev fibreOver : Scheme.{u} :=
  pullback (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t

/-- The projection `X_K ⟶ X`. -/
noncomputable abbrev fibreOverFst : fibreOver (p := p) t ⟶ X :=
  pullback.fst (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t ≫ pullback.fst _ _

lemma isPullback_fibreOver : IsPullback (fibreOverFst (p := p) t)
    (pullback.snd (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t) p
      (t ≫ (ξ ≫ p).fromSpecStrictLocalization) :=
  ((IsPullback.of_hasPullback (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t).paste_horiz
    (IsPullback.of_hasPullback p (ξ ≫ p).fromSpecStrictLocalization))

variable (p ξ) in
/-- The morphism `X₁ ⟶ X ×_S S₁`. -/
noncomputable def strictLocalizationToBaseChange :
    Spec ξ.strictLocalization ⟶ pullback p (ξ ≫ p).fromSpecStrictLocalization :=
  pullback.lift ξ.fromSpecStrictLocalization (p.strictLocalizationMap ξ)
    (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ p).symm

instance : WeaklyEtale (strictLocalizationToBaseChange ξ p) := by
  have h : WeaklyEtale (strictLocalizationToBaseChange ξ p ≫ pullback.fst _ _) := by
    rw [strictLocalizationToBaseChange, pullback.lift_fst]
    infer_instance
  have h' : WeaklyEtale (pullback.fst p (ξ ≫ p).fromSpecStrictLocalization) := inferInstance
  exact WeaklyEtale.of_comp _ (pullback.fst p (ξ ≫ p).fromSpecStrictLocalization)

/-- The morphism `Z ⟶ X_K`. -/
noncomputable def milnorFibreToFibre : milnorFibre (p := p) t ⟶ fibreOver (p := p) t :=
  pullback.map _ _ _ _ (strictLocalizationToBaseChange ξ p) (𝟙 _) (𝟙 _)
    (by rw [strictLocalizationToBaseChange, pullback.lift_snd, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])

lemma milnorFibreToFibre_fst : milnorFibreToFibre (p := p) t ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ strictLocalizationToBaseChange ξ p :=
  pullback.lift_fst _ _ _

lemma milnorFibreToFibre_fibreOverFst : milnorFibreToFibre (p := p) t ≫ fibreOverFst t =
    pullback.fst _ _ ≫ ξ.fromSpecStrictLocalization := by
  rw [fibreOverFst, ← Category.assoc, milnorFibreToFibre_fst, Category.assoc,
    strictLocalizationToBaseChange, pullback.lift_fst]

instance : WeaklyEtale (milnorFibreToFibre (p := p) t) := by
  have hsnd : milnorFibreToFibre (p := p) t ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have h : IsPullback (milnorFibreToFibre (p := p) t)
      (pullback.fst (p.strictLocalizationMap ξ) t) (pullback.fst _ _)
      (strictLocalizationToBaseChange ξ p) := by
    refine IsPullback.of_right ?_ (milnorFibreToFibre_fst t)
      (IsPullback.of_hasPullback (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t).flip
    rw [hsnd, strictLocalizationToBaseChange, pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  exact MorphismProperty.of_isPullback (P := @WeaklyEtale) h.flip inferInstance

end Fibre

section LocalRings

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (ξ ≫ p).strictLocalization)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- The local rings of the fibre `X_K` at the points coming from `Z` are regular. -/
lemma isRegularLocalRing_stalk_fibreOver (z : milnorFibre (p := p) t) :
    IsRegularLocalRing ((fibreOver (p := p) t).presheaf.stalk (milnorFibreToFibre t z)) := by
  obtain ⟨n, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
  have hz : fibreOverFst t (milnorFibreToFibre t z) ∈ W := by
    rw [← Scheme.Hom.comp_apply, milnorFibreToFibre_fibreOverFst, Scheme.Hom.comp_apply]
    exact fromSpecStrictLocalization_mem_opens ξ hW _
  have h : IsSmoothOfRelativeDimensionAt p n (fibreOverFst t (milnorFibreToFibre t z)) :=
    ⟨W, hz, hs⟩
  have hK : ∀ s : Spec (.of K), IsRegularLocalRing ((Spec (.of K)).presheaf.stalk s) := fun s ↦
    SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field K (𝟙 (Spec (.of K))) s
  exact (isRegularLocalRing_stalk_and_ringKrullDim_of_smooth_of_isRegular hK _
    (h.of_isPullback (isPullback_fibreOver t))).1

include hf hξ in
/-- The local rings of the fibre `Z` of `X₁` are domains. -/
lemma isDomain_stalk_milnorFibre (z : milnorFibre (p := p) t) :
    IsDomain ((milnorFibre (p := p) t).presheaf.stalk z) := by
  have := isRegularLocalRing_stalk_fibreOver t hf hξ z
  have := weaklyEtale_SpecMap_stalkMap (milnorFibreToFibre (p := p) t) z
  exact isDomain_of_weaklyEtale_SpecMap ((milnorFibreToFibre (p := p) t).stalkMap z)

variable (f) in
/-- The inverse image of `f i` on the fibre `X_K`. -/
noncomputable def fibreFunction (i : ι) : Γ(fibreOver (p := p) t, ⊤) :=
  (fibreOverFst t).appTop (f i)

variable (f) in
/-- The inverse image of `f i` on the fibre `Z`. -/
noncomputable def milnorFunction (i : ι) : Γ(milnorFibre (p := p) t, ⊤) :=
  (milnorFibreToFibre t).appTop (fibreFunction t f i)

include hf in
/-- The `f i` with `i ∈ I(x)` which vanish at a point of `Z` are part of a regular system of
parameters of the local ring of `X_K` at its image. -/
lemma isPartOfRegularSystemOfParameters_fibreFunction (z : milnorFibre (p := p) t)
    (hz : milnorFibreToFibre t z ∈ ⋃ i, (fibreOver (p := p) t).zeroLocus {fibreFunction t f i}) :
    IsPartOfRegularSystemOfParameters
      fun i : {i | milnorFibreToFibre t z ∈
          (fibreOver (p := p) t).zeroLocus {fibreFunction t f i}} ↦
        (fibreOver (p := p) t).presheaf.germ ⊤ (milnorFibreToFibre t z) trivial
          (fibreFunction t f i) := by
  have hK : ∀ s : Spec (.of K), IsRegularLocalRing ((Spec (.of K)).presheaf.stalk s) := fun s ↦
    SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field K (𝟙 (Spec (.of K))) s
  exact (isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular hK _ _
    (hf.of_isPullback (isPullback_fibreOver t)) (milnorFibreToFibre t z) hz).2

omit [Finite ι] in
lemma germ_milnorFunction (z : milnorFibre (p := p) t) (i : ι) :
    (milnorFibre (p := p) t).presheaf.germ ⊤ z trivial (milnorFunction t f i) =
      (milnorFibreToFibre t).stalkMap z
        ((fibreOver (p := p) t).presheaf.germ ⊤ (milnorFibreToFibre t z) trivial
          (fibreFunction t f i)) :=
  (Scheme.Hom.germ_stalkMap_apply (milnorFibreToFibre t) ⊤ z trivial (fibreFunction t f i)).symm

include hf hξ in
/-- The `f i` do not vanish at any local ring of the fibre `Z`. -/
lemma germ_milnorFunction_ne_zero (z : milnorFibre (p := p) t) (i : ι) :
    (milnorFibre (p := p) t).presheaf.germ ⊤ z trivial (milnorFunction t f i) ≠ 0 := by
  have := isRegularLocalRing_stalk_fibreOver t hf hξ z
  rw [germ_milnorFunction]
  by_cases hi : milnorFibreToFibre t z ∈ (fibreOver (p := p) t).zeroLocus {fibreFunction t f i}
  · have h₁ := (isPartOfRegularSystemOfParameters_fibreFunction t hf z
      (Set.mem_iUnion.2 ⟨i, hi⟩)).ne_zero ⟨i, hi⟩
    let := ((milnorFibreToFibre (p := p) t).stalkMap z).hom.toAlgebra
    have : Module.Flat ((fibreOver (p := p) t).presheaf.stalk (milnorFibreToFibre t z))
        ((milnorFibre (p := p) t).presheaf.stalk z) :=
      Flat.stalkMap (milnorFibreToFibre (p := p) t) z
    have : IsLocalHom (algebraMap ((fibreOver (p := p) t).presheaf.stalk (milnorFibreToFibre t z))
        ((milnorFibre (p := p) t).presheaf.stalk z)) :=
      inferInstanceAs (IsLocalHom ((milnorFibreToFibre (p := p) t).stalkMap z).hom)
    have : Module.FaithfullyFlat ((fibreOver (p := p) t).presheaf.stalk (milnorFibreToFibre t z))
        ((milnorFibre (p := p) t).presheaf.stalk z) := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hinj : Function.Injective ((milnorFibreToFibre (p := p) t).stalkMap z) :=
      FaithfulSMul.algebraMap_injective
        ((fibreOver (p := p) t).presheaf.stalk (milnorFibreToFibre t z))
        ((milnorFibre (p := p) t).presheaf.stalk z)
    exact fun h ↦ h₁ (hinj (h.trans (map_zero _).symm))
  · have hu : IsUnit ((fibreOver (p := p) t).presheaf.germ ⊤ (milnorFibreToFibre t z) trivial
        (fibreFunction t f i)) := by
      rw [Scheme.zeroLocus_singleton] at hi
      exact (Scheme.mem_basicOpen _ _ _ _).1 (not_not.1 hi)
    have := isDomain_stalk_milnorFibre t hf hξ z
    exact (hu.map ((milnorFibreToFibre (p := p) t).stalkMap z).hom).ne_zero

include hf hξ in
/-- The `f i` are nonzerodivisors on the fibre `Z`. -/
lemma milnorFunction_mem_nonZeroDivisors (i : ι) :
    milnorFunction t f i ∈ nonZeroDivisors Γ(milnorFibre (p := p) t, ⊤) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro d hd
  refine TopCat.Presheaf.section_ext (milnorFibre (p := p) t).sheaf ⊤ _ _ fun z _ ↦ ?_
  have := isDomain_stalk_milnorFibre t hf hξ z
  have h := congr_arg ((milnorFibre (p := p) t).presheaf.germ ⊤ z trivial) hd
  rw [map_mul, map_zero] at h
  change (milnorFibre (p := p) t).presheaf.germ ⊤ z trivial d =
    (milnorFibre (p := p) t).presheaf.germ ⊤ z trivial 0
  rw [map_zero]
  exact (mul_eq_zero.1 h).resolve_right (germ_milnorFunction_ne_zero t hf hξ z i)

omit [Finite ι] in
/-- For a smooth `V ⟶ S` which factors through `j : V ⟶ X`, every point of `S₁` is the image of a
point of `X₁` over `j(V)`. -/
lemma exists_strictLocalizationMap_eq_of_smooth {V : Scheme.{u}} (j : V ⟶ X) [Smooth (j ≫ p)]
    (ξ₂ : Spec (.of Ω) ⟶ V) (s : Spec ((ξ₂ ≫ j) ≫ p).strictLocalization) :
    ∃ y : Spec (ξ₂ ≫ j).strictLocalization, p.strictLocalizationMap (ξ₂ ≫ j) y = s ∧
      (ξ₂ ≫ j).fromSpecStrictLocalization y ∈ Set.range j := by
  let c := Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc ξ₂ j p)
  have hcl : (j ≫ p).strictLocalizationMap ξ₂ (closedPoint _) = closedPoint _ := by
    have h₁ := ξ₂.toSpecStrictLocalization_apply (closedPoint Ω)
    have h₂ : (ξ₂.toSpecStrictLocalization ≫ (j ≫ p).strictLocalizationMap ξ₂) (closedPoint Ω) =
        closedPoint _ := by
      rw [Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap]
      exact Scheme.Hom.toSpecStrictLocalization_apply _ _
    exact (congr_arg _ h₁.symm).trans h₂
  have : Surjective ((j ≫ p).strictLocalizationMap ξ₂) :=
    Scheme.Hom.surjective_of_flat_of_apply_closedPoint _ hcl
  obtain ⟨y, hy⟩ := ((j ≫ p).strictLocalizationMap ξ₂).surjective (c.hom s)
  refine ⟨j.strictLocalizationMap ξ₂ y, ?_, ?_⟩
  · apply c.hom.homeomorph.injective
    refine Eq.trans ?_ hy
    rw [Scheme.Hom.strictLocalizationMap_comp]
    rfl
  · rw [← Scheme.Hom.comp_apply, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
    exact ⟨_, rfl⟩

include hf hξ in
/-- There is a point of the fibre `Z` at which all the `f i` with `f i (x) = 0` vanish: the
intersection of the branches of `D` through `x` is smooth over `S`, so its strict localization maps
onto `S₁`. -/
lemma exists_milnorFibre_forall_mem_zeroLocus :
    ∃ z : milnorFibre (p := p) t, ∀ i, ξ.imagePoint ∈ X.zeroLocus {f i} →
      milnorFibreToFibre t z ∈ (fibreOver (p := p) t).zeroLocus {fibreFunction t f i} := by
  obtain ⟨n, m, -, -, v, hv, ⟨V, hvV, hV⟩⟩ := hf ξ.imagePoint hξ
  -- the geometric point lifts to the intersection of the branches
  have hker : (zeroSubscheme f {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι.ker ≤ ξ.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine (Scheme.IdealSheafData.ofIdealTop_span_le_ker_iff ξ _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have h₁ : ξ ⁻¹ᵁ X.basicOpen (f i) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have : y = closedPoint Ω := Subsingleton.elim _ _
      subst this
      have hi' : ξ.imagePoint ∈ X.zeroLocus {f i} := hi
      rw [Scheme.zeroLocus_singleton] at hi'
      exact (hi' hy).elim
    rw [Scheme.preimage_basicOpen_top] at h₁
    exact (basicOpen_eq_bot_iff _).1 h₁
  obtain ⟨ξ₁, hξ₁⟩ : ∃ ξ₁, ξ₁ ≫ (zeroSubscheme f
      {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι = ξ :=
    ⟨IsClosedImmersion.lift _ ξ hker, IsClosedImmersion.lift_fac _ _ _⟩
  have hpt : ξ₁ (closedPoint Ω) = v := by
    apply (zeroSubscheme f
      {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι.isClosedEmbedding.injective
    have h₁ : (ξ₁ ≫ (zeroSubscheme f {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι)
        (closedPoint Ω) = ξ.imagePoint := by
      rw [hξ₁]
      rfl
    exact h₁.trans hv.symm
  obtain ⟨ξ₂, hξ₂⟩ : ∃ ξ₂ : Spec (.of Ω) ⟶ V, ξ₂ ≫ V.ι = ξ₁ :=
    ⟨IsOpenImmersion.lift V.ι ξ₁ (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      have : y = closedPoint Ω := Subsingleton.elim _ _
      subst this
      rw [hpt]
      exact hvV), IsOpenImmersion.lift_fac _ _ _⟩
  -- forget how the intersection was constructed
  obtain ⟨V', j, hj, ξ₃, hξ₃, hjz⟩ : ∃ (V' : Scheme.{u}) (j : V' ⟶ X) (_ : Smooth (j ≫ p))
      (ξ₃ : Spec (.of Ω) ⟶ V'), ξ₃ ≫ j = ξ ∧ ∀ i, ξ.imagePoint ∈ X.zeroLocus {f i} →
        Set.range j ⊆ X.zeroLocus {f i} := by
    refine ⟨V, V.ι ≫ (zeroSubscheme f {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι, ?_, ξ₂,
      by rw [← Category.assoc, hξ₂, hξ₁], fun i hi ↦ ?_⟩
    · rw [Category.assoc]
      exact SmoothOfRelativeDimension.smooth m _
    · rintro _ ⟨y, rfl⟩
      have h₀ : (V.ι ≫ (zeroSubscheme f
          {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι).appTop (f i) = 0 := by
        refine (Scheme.IdealSheafData.ofIdealTop_span_le_ker_iff _
          (f '' {i | ξ.imagePoint ∈ X.zeroLocus {f i}})).1 ?_ (f i) ⟨i, hi, rfl⟩
        refine le_trans (le_of_eq ?_) (Scheme.Hom.le_ker_comp _ _)
        rw [Scheme.IdealSheafData.ker_subschemeι]
        rfl
      rw [← mem_zeroLocus_appTop_iff (h := V.ι ≫ (zeroSubscheme f
        {i | ξ.imagePoint ∈ X.zeroLocus {f i}}).subschemeι) (f i) y, h₀]
      simp
  subst hξ₃
  obtain ⟨y, hy, hyj⟩ := exists_strictLocalizationMap_eq_of_smooth j ξ₃ (t (closedPoint K))
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p.strictLocalizationMap (ξ₃ ≫ j)) (g := t) y (closedPoint K) hy
  refine ⟨z, fun i hi ↦ ?_⟩
  rw [fibreFunction, mem_zeroLocus_appTop_iff, ← Scheme.Hom.comp_apply,
    milnorFibreToFibre_fibreOverFst, Scheme.Hom.comp_apply, hz]
  exact hjz i hi hyj

include hf hξ in
/-- The only idempotents: the open subset of the fibre `Z` where no `f i` vanishes is connected. -/
theorem connectedSpace_milnorFibre_opens [IsSepClosed Ω] [IsSepClosed K] :
    ConnectedSpace ((⨅ i, (milnorFibre (p := p) t).basicOpen (milnorFunction t f i) :
      (milnorFibre (p := p) t).Opens) : Scheme.{u}) := by
  classical
  have := Fintype.ofFinite ι
  let Z := milnorFibre (p := p) t
  have hZ : ConnectedSpace Z := by
    obtain ⟨n, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
    have : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
    exact p.connectedSpace_milnorFibre_of_smooth_opens ξ hW t
  let D := Γ(Z, ⊤)
  let g : D := ∏ i, milnorFunction t f i
  have hg : g ∈ nonZeroDivisors D :=
    Submonoid.prod_mem _ fun i _ ↦ milnorFunction_mem_nonZeroDivisors t hf hξ i
  have hU : (⨅ i, Z.basicOpen (milnorFunction t f i)) = Z.basicOpen g := by
    apply Opens.ext
    ext z
    simp only [Opens.coe_iInf, Set.mem_iInter, SetLike.mem_coe]
    rw [Scheme.mem_basicOpen_top]
    simp only [Scheme.mem_basicOpen_top, g, map_prod, IsUnit.prod_univ_iff]
  rw [hU]
  have hD : ∀ (q : Ideal D) [q.IsPrime], IsDomain (Localization.AtPrime q) := by
    intro q hq
    let x : Spec D := ⟨q, hq⟩
    have h₁ : IsDomain (Z.presheaf.stalk (Z.isoSpec.inv x)) := isDomain_stalk_milnorFibre t hf hξ _
    have e₁ : Z.presheaf.stalk (Z.isoSpec.inv x) ≃+* (Spec D).presheaf.stalk x :=
      (asIso (Z.isoSpec.inv.stalkMap x)).commRingCatIsoToRingEquiv
    have h₂ : IsDomain ((Spec D).presheaf.stalk x) := e₁.symm.injective.isDomain e₁.symm.toRingHom
    let _ : Algebra D ((Spec D).presheaf.stalk x) := (StructureSheaf.toStalk D x).hom.toAlgebra
    have h₃ : IsLocalization.AtPrime ((Spec D).presheaf.stalk x) q :=
      StructureSheaf.IsLocalization.to_stalk D x
    let e₂ := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      ((Spec D).presheaf.stalk x)
    exact e₂.injective.isDomain e₂.toRingEquiv.toRingHom
  have : ConnectedSpace (PrimeSpectrum D) :=
    Z.isoSpec.hom.homeomorph.connectedSpace_iff.1 hZ
  have hbas := isAffineOpen_top Z
  have hloc : IsLocalization.Away g Γ(Z, Z.basicOpen g) := hbas.isLocalization_basicOpen g
  have h := PrimeSpectrum.connectedSpace_of_isLocalization_away hD hg Γ(Z, Z.basicOpen g)
  exact (hbas.basicOpen g).isoSpec.hom.homeomorph.connectedSpace_iff.2 h

end LocalRings

end SGA.SGA1.ExposeXIII
