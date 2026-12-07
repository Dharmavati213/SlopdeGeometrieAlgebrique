/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.HenselizationNoetherian
import SGA.Foundations.SubschemeStalk
import SGA.SGA1.ExposeXIII.RelativeAbhyankarTame

/-!
# SGA 1, Exposé XIII, 5.5 over an algebraically closed field

This file proves XIII.5.5 (existence part, `RelativeAbhyankarStatement`) when the base `S` is
the spectrum of an algebraically closed field `k` (`relativeAbhyankarOver_of_isAlgClosed`). Then
`X` is smooth over `k` near `Y = Supp D`, the local rings `𝒪_{X,x}` at the points of `Y` are
regular and the `fᵢ`, `i ∈ I(x)`, are part of a regular system of parameters; the same holds in
the strict localization `A = 𝒪^{sh}_{X,x̄}`, and XIII.5.5 is the absolute lemma XIII.5.2 for `A`
(`relativeAbhyankar_of_isTamelyRamifiedAlong`, in equal characteristic), once the tameness
hypothesis on the geometric fibre `X₁` over `Spec k` is translated into tameness along the `(fᵢ)`
(`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt`).

* `IsPartOfRegularSystemOfParameters.of_isRegularLocalRing_quotient`: if `A` and
  `A/(x₁, …, x_r)` are regular local and `dim A/(xᵢ) + r = dim A`, the `xᵢ` are part of a
  regular system of parameters (Stacks 00NR, converse direction).
* `IsPartOfRegularSystemOfParameters.map_of_flat`: regular systems of parameters go to regular
  systems of parameters under flat local maps `A → B` with `𝔪_A B = 𝔪_B` (for instance
  `𝒪_{X,x} → 𝒪^{sh}_{X,x̄}`).
* `isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings`: for `D = Σ div fᵢ` with
  strictly normal crossings relative to a field (XIII.5.4), `𝒪_{X,x}` is regular and the germs of
  the `fᵢ`, `i ∈ I(x)`, are part of a regular system of parameters: `𝒪_{X,x}` and
  `𝒪_{X,x}/(fᵢ)_{i ∈ I(x)} = 𝒪_{V(f_I),x}` are regular, of dimensions `n - trdeg κ(x)` and
  `n - |I(x)| - trdeg κ(x)` (II.5.3, II.1.5).
* `RelativeAbhyankarOver S`: XIII.5.5 over a fixed base `S`; `RelativeAbhyankarStatement` is
  `∀ S, RelativeAbhyankarOver S` (`relativeAbhyankarStatement_iff`).
* `relativeAbhyankarOver_of_isAlgClosed`: XIII.5.5 over a base isomorphic to `Spec k`, `k`
  algebraically closed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

-- As in `SGA.SGA1.ExposeXIII.NormalCrossings`: the lemmas on residue fields and stalks of
-- schemes are stated up to instance-transparency defeq.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Ring

/-- Stacks 00NR, converse direction: let `A` be a regular local ring and `x₁, …, x_r` elements
such that `A/(xᵢ)` is a regular local ring of dimension `dim A - r`. Then the `xᵢ` are part of a
regular system of parameters of `A`: lifts of a regular system of parameters of `A/(xᵢ)` complete
them to `dim A` generators of the maximal ideal. -/
theorem IsPartOfRegularSystemOfParameters.of_isRegularLocalRing_quotient {A : Type*}
    [CommRing A] [IsRegularLocalRing A] {ι : Type*} [Finite ι] (x : ι → A)
    [IsRegularLocalRing (A ⧸ Ideal.span (Set.range x))]
    (hdim : ringKrullDim (A ⧸ Ideal.span (Set.range x)) + Nat.card ι = ringKrullDim A) :
    IsPartOfRegularSystemOfParameters x := by
  classical
  set J := Ideal.span (Set.range x)
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (A ⧸ J)))
  let g : Fin s.card → A := fun i ↦
    Function.surjInv Ideal.Quotient.mk_surjective (s.equivFin.symm i : A ⧸ J)
  have hg (i : Fin s.card) : Ideal.Quotient.mk J (g i) = s.equivFin.symm i :=
    Function.surjInv_eq _ _
  have hrange : Set.range (Ideal.Quotient.mk J ∘ g) = s := by
    ext b
    constructor
    · rintro ⟨i, rfl⟩
      rw [Function.comp_apply, hg]
      exact (s.equivFin.symm i).2
    · intro hb
      refine ⟨s.equivFin ⟨b, hb⟩, ?_⟩
      rw [Function.comp_apply, hg, Equiv.symm_apply_apply]
  -- an element whose image is a nonunit is a nonunit
  have hnu (a : A) (ha : Ideal.Quotient.mk J a ∈ maximalIdeal (A ⧸ J)) : a ∈ maximalIdeal A := by
    by_contra h
    exact (mem_maximalIdeal _).mp ha ((notMem_maximalIdeal.mp h).map _)
  refine ⟨s.card, g, le_antisymm (fun a ha ↦ ?_) ?_, ?_⟩
  · have ha' : Ideal.Quotient.mk J a ∈ maximalIdeal (A ⧸ J) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ha
    have hmap : maximalIdeal (A ⧸ J) = (Ideal.span (Set.range g)).map (Ideal.Quotient.mk J) := by
      rw [Ideal.map_span, ← Set.range_comp, hrange, ← hspan]
    rw [hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ha'
    obtain ⟨b, hb, hba⟩ := ha'
    have hab : a - b ∈ J := Ideal.Quotient.eq.mp hba.symm
    rw [Ideal.span_union]
    have : a = (a - b) + b := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hab) (Ideal.mem_sup_right hb)
  · rw [Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine hnu _ ?_
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i) :
        x i ∈ J)]
      exact zero_mem _
    · refine hnu _ ?_
      rw [hg, ← hspan]
      exact Submodule.subset_span (s.equivFin.symm i).2
  · rw [← hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hs, add_comm]
    push_cast
    rfl

/-- Regular systems of parameters are preserved by flat local homomorphisms `A → B` of
noetherian local rings with `𝔪_A B = 𝔪_B` (which then preserve regularity and dimension, I.9.5
and EGA IV 6.5): if `A` is regular and the `xᵢ` are part of a regular system of parameters, `B`
is regular and the images of the `xᵢ` are part of a regular system of parameters. -/
theorem IsPartOfRegularSystemOfParameters.map_of_flat {A B : Type u} [CommRing A] [CommRing B]
    [IsRegularLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
    [IsLocalHom (algebraMap A B)] (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    {ι : Type*} {x : ι → A}
    (hx : IsPartOfRegularSystemOfParameters x) :
    IsRegularLocalRing B ∧ IsPartOfRegularSystemOfParameters (algebraMap A B ∘ x) := by
  have : IsNoetherianRing A := inferInstance
  have hB : IsRegularLocalRing B :=
    (SGA.SGA1.ExposeI.isRegularLocalRing_iff_of_flat (A := A) (B := B) h).mp inferInstance
  refine ⟨hB, ?_⟩
  obtain ⟨k, g, hmax, hdim⟩ := hx
  refine ⟨k, algebraMap A B ∘ g, ?_, ?_⟩
  · rw [← h, hmax, Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  · rw [hdim, SGA.SGA1.ExposeI.ringKrullDim_eq_of_flat_of_map_maximalIdeal h]

/-- A ring receiving a ring homomorphism from a field has the characteristic of the field. -/
lemma ringChar_eq_of_ringHom {K L : Type*} [Field K] [CommRing L] [Nontrivial L] (f : K →+* L) :
    ringChar L = ringChar K :=
  ringChar.eq_iff.mpr ((f.charP_iff_charP _).mp (ringChar.charP K))

end Ring

section Scheme

/-- Smoothness of relative dimension `n` near a point is preserved by composing with an
isomorphism of the base. -/
lemma IsSmoothOfRelativeDimensionAt.comp_isIso {X S S' : Scheme.{u}} {p : X ⟶ S} (e : S ⟶ S')
    [IsIso e] {n : ℕ} {x : X} (h : IsSmoothOfRelativeDimensionAt p n x) :
    IsSmoothOfRelativeDimensionAt (p ≫ e) n x := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨V, hxV, ?_⟩
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := n)
  rw [← Category.assoc]
  exact MorphismProperty.RespectsIso.postcomp (P := @SmoothOfRelativeDimension n) e _ hV

/-- Strictly normal crossings (XIII.5.4) are preserved by composing with an isomorphism of the
base. -/
lemma IsStrictNormalCrossings.comp_isIso {X S S' : Scheme.{u}} {p : X ⟶ S} (e : S ⟶ S')
    [IsIso e] {ι : Type*} [Finite ι] {f : ι → Γ(X, ⊤)} (h : IsStrictNormalCrossings p f) :
    IsStrictNormalCrossings (p ≫ e) f := by
  intro x hx
  obtain ⟨n, m, h₁, h₂, v, hv, h₃⟩ := h x hx
  refine ⟨n, m, h₁.comp_isIso e, h₂, v, hv, ?_⟩
  rw [← Category.assoc]
  exact h₃.comp_isIso e

/-- The local ring at a point of a scheme smooth of relative dimension `n` near that point over a
field is regular, and its dimension is `n - trdeg κ(x)` (II.5.3, II.1.5). -/
lemma isRegularLocalRing_stalk_and_ringKrullDim_of_smooth {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {n : ℕ} {x : X}
    (h : IsSmoothOfRelativeDimensionAt p n x) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧
      ringKrullDim (X.presheaf.stalk x) + (p.residueFieldTrdeg x).toENat = n := by
  obtain ⟨V, hxV, hV⟩ := h
  have : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
  let e : X.presheaf.stalk x ≃+* (V : Scheme.{u}).presheaf.stalk ⟨x, hxV⟩ :=
    (V.stalkIso ⟨x, hxV⟩).symm.commRingCatIsoToRingEquiv
  have hreg := SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field k (V.ι ≫ p) ⟨x, hxV⟩
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
  have hdim := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth
    (V.ι ≫ p) n ⟨x, hxV⟩
  rw [ringKrullDim_stalk_spec_field, zero_add, Scheme.Hom.residueFieldTrdeg_comp,
    Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective V.ι _
      (Scheme.Hom.residueFieldMap_surjective _ _), add_zero,
    ← ringKrullDim_eq_of_ringEquiv e] at hdim
  exact hdim

/-- A ring of Krull dimension `d + t = n` (`t ∈ ℕ∞`) has finite dimension. -/
lemma exists_nat_of_ringKrullDim_add_eq {R : Type*} [CommRing R] [Nontrivial R] {t : ℕ∞}
    {n : ℕ} (h : ringKrullDim R + t = n) :
    ∃ d c : ℕ, ringKrullDim R = d ∧ t = c ∧ d + c = n := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ∞, ringKrullDim R = d :=
    (WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot
      ringKrullDim_nonneg_of_nontrivial)).imp fun _ h ↦ h.symm
  rw [hd] at h
  have h' : d + t = n := by exact_mod_cast h
  have hd' : d ≠ ⊤ := fun h0 ↦ by rw [h0, top_add] at h'; exact ENat.top_ne_natCast n h'
  have ht' : t ≠ ⊤ := fun h0 ↦ by rw [h0, add_top] at h'; exact ENat.top_ne_natCast n h'
  lift d to ℕ using hd'
  lift t to ℕ using ht'
  exact ⟨d, t, hd, rfl, by exact_mod_cast h'⟩

/-- XIII.5.4, over a field: let `Z` be a closed subscheme of `X`, `v` a point of `Z` with image
`x` in `X`, such that `𝒪_{Z,v} = 𝒪_{X,x}/(gᵢ)` for global functions `gᵢ` (`i ∈ κ`). If `X` is
smooth of relative dimension `n` over the field `k` near `x` and `Z` is smooth of relative
dimension `m` near `v`, with `m + |κ| = n`, then `𝒪_{X,x}` is regular and the germs of the `gᵢ`
are part of a regular system of parameters: `𝒪_{X,x}/(gᵢ)` is regular of dimension
`dim 𝒪_{X,x} - |κ|`. -/
theorem isPartOfRegularSystemOfParameters_germ_of_smooth {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {κ : Type*} [Finite κ] (g : κ → Γ(X, ⊤))
    (Z : X.IdealSheafData) (v : Z.subscheme)
    (hker : RingHom.ker (Z.subschemeι.stalkMap v).hom =
      Ideal.span (Set.range fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i)))
    {n m : ℕ} (hX : IsSmoothOfRelativeDimensionAt p n (Z.subschemeι v))
    (hZ : IsSmoothOfRelativeDimensionAt (Z.subschemeι ≫ p) m v) (hnm : m + Nat.card κ = n) :
    IsRegularLocalRing (X.presheaf.stalk (Z.subschemeι v)) ∧
      IsPartOfRegularSystemOfParameters
        fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i) := by
  obtain ⟨hregX, hdimX⟩ := isRegularLocalRing_stalk_and_ringKrullDim_of_smooth p hX
  obtain ⟨hregZ, hdimZ⟩ := isRegularLocalRing_stalk_and_ringKrullDim_of_smooth _ hZ
  rw [Scheme.Hom.residueFieldTrdeg_comp, Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective
    Z.subschemeι _ (Scheme.Hom.residueFieldMap_surjective _ _), add_zero] at hdimZ
  -- `𝒪_{X,x}/(gᵢ) ≅ 𝒪_{Z,v}`
  let e : X.presheaf.stalk (Z.subschemeι v) ⧸
      Ideal.span (Set.range fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i)) ≃+*
        Z.subscheme.presheaf.stalk v :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Z.subschemeι.stalkMap_surjective v))
  have : IsRegularLocalRing (X.presheaf.stalk (Z.subschemeι v) ⧸
      Ideal.span (Set.range fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i))) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  refine ⟨hregX, IsPartOfRegularSystemOfParameters.of_isRegularLocalRing_quotient _ ?_⟩
  obtain ⟨a, c, ha, hc, hac⟩ := exists_nat_of_ringKrullDim_add_eq hdimX
  obtain ⟨b, c', hb, hc', hbc⟩ := exists_nat_of_ringKrullDim_add_eq hdimZ
  have hcc : c = c' := by rw [← ENat.natCast_inj, ← hc, ← hc']
  subst hcc
  rw [ringKrullDim_eq_of_ringEquiv e, hb, ha]
  have : b + Nat.card κ = a := by omega
  rw [← this]
  push_cast
  rfl

/-- XIII.5.4, over a field: if `D = Σ div fᵢ` has strictly normal crossings relative to
`Spec k` (`IsStrictNormalCrossings`), then at every point `x` of `Supp D` the local ring
`𝒪_{X,x}` is regular and the germs of the `fᵢ`, `i ∈ I(x)`, are part of a regular system of
parameters. -/
theorem isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {ι : Type*} [Finite ι] (f : ι → Γ(X, ⊤))
    (hf : IsStrictNormalCrossings p f) (x : X) (hx : x ∈ ⋃ i, X.zeroLocus {f i}) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧
      IsPartOfRegularSystemOfParameters
        fun i : {i | x ∈ X.zeroLocus {f i}} ↦ X.presheaf.germ ⊤ x trivial (f i) := by
  obtain ⟨n, m, hX, hnm, v, hv, hZ⟩ := hf x hx
  have hker : RingHom.ker
      ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι.stalkMap v).hom =
      Ideal.span (Set.range fun i : {i | x ∈ X.zeroLocus {f i}} ↦ X.presheaf.germ ⊤
        ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι v) trivial (f i)) := by
    have := Scheme.IdealSheafData.ker_stalkMap_subschemeι_ofIdealTop
      (Ideal.span (f '' {i | x ∈ X.zeroLocus {f i}})) v
    refine this.trans ?_
    rw [Ideal.map_span, Set.image_image]
    exact congrArg Ideal.span (Set.image_eq_range _ _)
  have hX' : IsSmoothOfRelativeDimensionAt p n
      ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι v) := by
    rw [hv]
    exact hX
  have h := isPartOfRegularSystemOfParameters_germ_of_smooth p
    (fun i : {i | x ∈ X.zeroLocus {f i}} ↦ f i) _ v hker hX' hZ hnm
  rw [hv] at h
  exact h

end Scheme

section GeometricPoint

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The image of a global function in the strict localization is the image of its germ. -/
theorem toStrictLocalizationTop_eq (ξ : Spec (.of Ω) ⟶ X) (g : Γ(X, ⊤)) :
    toStrictLocalizationTop ξ g = algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization
      (X.presheaf.germ ⊤ ξ.imagePoint trivial g) := by
  have h1 (t) : (Scheme.ΓSpecIso ξ.strictLocalization).hom
      ((Spec.map ξ.toStrictLocalization).appTop t) =
        ξ.toStrictLocalization ((Scheme.ΓSpecIso _).hom t) :=
    congr($(Scheme.ΓSpecIso_naturality ξ.toStrictLocalization).hom t)
  have h2 : (X.fromSpecStalk ξ.imagePoint).appTop g =
      (Scheme.ΓSpecIso _).inv (X.presheaf.germ ⊤ ξ.imagePoint trivial g) := by
    rw [Scheme.fromSpecStalk_appTop]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [toStrictLocalizationTop, Scheme.Hom.fromSpecStrictLocalization, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, h2, h1, Iso.inv_hom_id_apply]
  rfl

/-- The strict localization of a scheme at a geometric point is noetherian when the local ring
is. -/
lemma isNoetherianRing_strictLocalization (ξ : Spec (.of Ω) ⟶ X)
    [IsNoetherianRing (X.presheaf.stalk ξ.imagePoint)] : IsNoetherianRing ξ.strictLocalization := by
  let _ := ξ.residueFieldAlgebra
  let _ := ξ.stalkAlgebra
  have := ξ.isScalarTower_stalkAlgebra
  have := isLocalHom_algebraMap_of_isScalarTower (R := X.presheaf.stalk ξ.imagePoint) (K := Ω)
  exact inferInstanceAs (IsNoetherianRing (StrictHenselization (X.presheaf.stalk ξ.imagePoint) Ω))

/-- The maximal ideal of the strict localization is generated by that of the local ring. -/
lemma map_maximalIdeal_strictLocalization (ξ : Spec (.of Ω) ⟶ X) :
    (maximalIdeal (X.presheaf.stalk ξ.imagePoint)).map
      (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization) =
      maximalIdeal ξ.strictLocalization := by
  let _ := ξ.residueFieldAlgebra
  let _ := ξ.stalkAlgebra
  have := ξ.isScalarTower_stalkAlgebra
  have := isLocalHom_algebraMap_of_isScalarTower (R := X.presheaf.stalk ξ.imagePoint) (K := Ω)
  exact StrictHenselization.map_maximalIdeal

end GeometricPoint

section Main

/-- XIII.5.5 (existence part) over a fixed base scheme `S`: `RelativeAbhyankarStatement` with
`S` fixed (`relativeAbhyankarStatement_iff`). -/
def RelativeAbhyankarOver (S : Scheme.{u}) : Prop :=
  ∀ ⦃X : Scheme.{u}⦄ (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤)),
    IsStrictNormalCrossings p f →
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X),
      ξ.imagePoint ∈ (⋃ i, X.zeroLocus {f i}) →
      ∀ V₁ : ExposeV.FEt ((ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) :
          (Spec ξ.strictLocalization).Opens) : Scheme.{u}),
        (∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s : Spec (.of Ω') ⟶ S),
          IsMaximalPointOf Set.univ (s (closedPoint Ω')) →
          haveI : Etale V₁.hom := V₁.prop.2
          IsTamelyRamifiedSheafAt (ξ.fromSpecStrictLocalization ≫ p)
            (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
            (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i))
            ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω' s) →
        ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
          (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
          ∃ E : ExposeV.FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
            Nonempty ((ExposeV.FEt.pullback ((Spec.map (CommRingCat.ofHom (algebraMap
                ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)))) ⁻¹ᵁ
                  (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i))).ι).obj E ≅
              (ExposeV.FEt.pullback (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
                (relativeAbhyankarRing ξ f _ n))) ∣_
                  (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i)))).obj V₁)

/-- `RelativeAbhyankarStatement` is XIII.5.5 over every base `S`. -/
theorem relativeAbhyankarStatement_iff :
    RelativeAbhyankarStatement.{u} ↔ ∀ S : Scheme.{u}, RelativeAbhyankarOver S :=
  ⟨fun h _ _ p ↦ h p, fun h _ S p ↦ h S p⟩

/-- The inverse image in the strict localization of `Y = ⋃ V(fᵢ)` is the complement of the
inverse image of `U = ⋂ D(fᵢ)`. -/
lemma fromSpecStrictLocalization_preimage_iUnion_zeroLocus {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤)) :
    ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i} =
      ((ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) :
        (Spec ξ.strictLocalization).Opens) : Set (Spec ξ.strictLocalization))ᶜ := by
  rw [Scheme.Hom.coe_preimage, ← Set.preimage_compl, TopologicalSpace.Opens.coe_iInf,
    Set.compl_iInter]
  simp only [Scheme.zeroLocus_singleton]

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5 (relative Abhyankar lemma, existence part) when the base `S` is the spectrum of an
algebraically closed field `k` (more precisely: isomorphic to `Spec k`). Then `X₁` is its own
geometric fibre, the tameness hypothesis at `s̄ = Spec k` gives the tameness of `V₁` along the
`(fᵢ)` (`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt`), `A = 𝒪^{sh}_{X,x̄}` is regular with
the `fᵢ` (`i ∈ I(x)`) part of a regular system of parameters
(`isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings`,
`IsPartOfRegularSystemOfParameters.map_of_flat`), `A` contains `k`, and XIII.5.2 in equal
characteristic applies (`relativeAbhyankar_of_isTamelyRamifiedAlong`). -/
theorem relativeAbhyankarOver_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} (s : Spec (.of k) ⟶ S) [IsIso s] : RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ hV
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  -- `𝒪_{X,x}` and `A = 𝒪^{sh}_{X,x̄}` are regular, with the `fᵢ` part of a regular system of
  -- parameters
  obtain ⟨hreg, hrsp⟩ := isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings
    (p ≫ inv s) f (hf.comp_isIso (inv s)) ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  obtain ⟨hregA, hrspA⟩ := hrsp.map_of_flat (map_maximalIdeal_strictLocalization ξ)
  have ha : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i) := by
    convert hrspA using 2 with i
    exact toStrictLocalizationTop_eq ξ (f i)
  -- `A` is a `k`-algebra, so it has the characteristic of its residue field
  let φ : k →+* ξ.strictLocalization :=
    (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization).comp
      ((X.presheaf.germ ⊤ ξ.imagePoint trivial).hom.comp
        ((p ≫ inv s).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hchar : ringChar ξ.strictLocalization = ringChar (ResidueField ξ.strictLocalization) := by
    rw [ringChar_eq_of_ringHom φ, ringChar_eq_of_ringHom ((residue _).comp φ)]
  -- the tameness of `V₁` along the `(fᵢ)`, from the hypothesis at `s̄ = Spec k`
  have hmaxS : IsMaximalPointOf Set.univ (s (closedPoint k)) := by
    refine ⟨trivial, fun z _ _ ↦ ?_⟩
    have hz : z = s (inv s z) := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    rw [hz]
    congr 1
    exact Subsingleton.elim (α := PrimeSpectrum k) _ _
  have hV' := hV k s hmaxS
  rw [fromSpecStrictLocalization_preimage_iUnion_zeroLocus] at hV'
  have hT := isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt ξ.strictLocalization
    (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) ha
    _ (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f)
    (ξ.fromSpecStrictLocalization ≫ p) k s V₁ hV'
  exact relativeAbhyankar_of_isTamelyRamifiedAlong f ξ hchar ha V₁ hT

end Main

end SGA.SGA1.ExposeXIII
