/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.SGA1.ExposeXIII.CurveTameCharZero
import SGA.SGA1.ExposeXIII.CurveTameLiftSections
import SGA.SGA1.ExposeXIII.InertiaKummerSurjective

/-!
# SGA 1, XIII.2.11 for a section of a relative curve

Let `A` be a strictly henselian discrete valuation ring of characteristic `0`, `f : X ⟶ Spec A` smooth of relative dimension `1`, `s` a section, and `U` an open part of `X`
which is, near the closed point of the section, the complement of the section. Let `X'` be a geometric fibre of `f` (over the closed point or over the generic point of `A`).

* `isInertiaSubgroupAt_map_of_section`: the image in `π₁(U)` of an inertia group of the fibre `U'` at the point of the section is an inertia group of `π₁(U)` at the closed point
  of the section.

So inertia groups of the two geometric fibres have the same images in `π₁(U)`, up to conjugation. This is SGA's proof of XIII.2.11, with the local step
`surjective_map_of_uniformizer`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory

namespace SGA.SGA1.ExposeXIII

open ExposeV AffineLineChart LoopInertia

section Uniformizer

/-- `surjective_map_of_uniformizer`, with a variable name for the localization. -/
theorem surjective_map_of_uniformizer_away (A : Type u) [CommRing A] [IsRegularLocalRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] (t : A)
    (ht : IsPartOfRegularSystemOfParameters fun _ : Fin 1 ↦ t) (hchar : CharZero (A ⧸ Ideal.span {t})) {O : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (φ : A →+* O) (hφ : Irreducible (φ t)) {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] (ψ : Localization.Away t →+* K)
    (hψ : ∀ a, ψ (algebraMap A _ a) = algebraMap O K (φ a)) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ Spec (.of K)) :
    Function.Surjective (etaleFundamentalGroup.map Ω (Spec.map (CommRingCat.ofHom ψ) : Spec (.of K) ⟶ Spec (.of (Localization.Away t))) η) := by
  have key : ∀ d, (∏ _i : Fin 1, t) = d → ∀ ψ : Localization.Away d →+* K, (∀ a, ψ (algebraMap A _ a) = algebraMap O K (φ a)) →
      Function.Surjective (etaleFundamentalGroup.map Ω (Spec.map (CommRingCat.ofHom ψ) : Spec (.of K) ⟶ Spec (.of (Localization.Away d))) η) := by
    rintro _ rfl ψ hψ
    exact surjective_map_of_uniformizer A t ht hchar φ hφ ψ hψ η
  exact key t (Fin.prod_univ_one fun _ : Fin 1 ↦ t) ψ hψ

end Uniformizer

section Lift

variable {X X' : Scheme.{u}} (e : X' ⟶ X) {Ω₀ Ω : Type u} [Field Ω₀] [IsSepClosed Ω₀] [Field Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω₀] in
/-- A morphism `e : X' ⟶ X` and a geometric point `x` of `X'`. Let `c` be a geometric point of the strict localization of `X` at `xb`, over the image of `x`. Then `e` lifts to a
map of strict localizations, from the one of `X'` at `x` to the one of `X` at `xb`. -/
theorem exists_hom_strictLocalization (x : Spec (.of Ω) ⟶ X') (xb : Spec (.of Ω₀) ⟶ X) (c : Spec (.of Ω) ⟶ Spec xb.strictLocalization)
    (hc : c ≫ xb.fromSpecStrictLocalization = x ≫ e) :
    ∃ h : Spec x.strictLocalization ⟶ Spec xb.strictLocalization, h ≫ xb.fromSpecStrictLocalization = x.fromSpecStrictLocalization ≫ e := by
  have hw : WeaklyEtale xb.fromSpecStrictLocalization := Scheme.Hom.weaklyEtale_fromSpecStrictLocalization xb
  obtain ⟨h₀, h₁⟩ : ∃ h₀ : Spec (x ≫ e).strictLocalization ⟶ Spec xb.strictLocalization, h₀ ≫ xb.fromSpecStrictLocalization = (x ≫ e).fromSpecStrictLocalization := by
    rw [← hc]
    have hiso := Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale xb.fromSpecStrictLocalization c
    refine ⟨inv (xb.fromSpecStrictLocalization.strictLocalizationMap c) ≫ c.fromSpecStrictLocalization, ?_⟩
    rw [Category.assoc, IsIso.inv_comp_eq]
    exact (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization c xb.fromSpecStrictLocalization).symm
  refine ⟨e.strictLocalizationMap x ≫ h₀, ?_⟩
  rw [Category.assoc, h₁]
  exact Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization x e

omit [IsSepClosed Ω₀] in
/-- A geometric point at the point of a section `x'` of a scheme over a field `K` factors through `x'`. -/
lemma geometricPoint_eq_comp_section {K : Type u} [Field K] (f' : X' ⟶ Spec (.of K)) (x' : Spec (.of K) ⟶ X') (hx' : x' ≫ f' = 𝟙 _) (xb : Spec (.of Ω₀) ⟶ X')
    (hxb : xb.imagePoint = x' (closedPoint K)) : (xb ≫ f') ≫ x' = xb := by
  have h₁ : xb.imagePoint = x'.imagePoint := hxb.trans (x'.apply_eq_imagePoint _)
  obtain ⟨p, hp, ρ, hρ⟩ : ∃ p, p = x'.imagePoint ∧ ∃ ρ : X'.residueField p ⟶ .of Ω₀, Spec.map ρ ≫ X'.fromSpecResidueField p = xb :=
    ⟨_, h₁, xb.residueFieldEmbedding, xb.fromSpecResidueField_eq⟩
  subst hp
  let ρ' := x'.residueFieldEmbedding
  have hρ' : Spec.map ρ' ≫ X'.fromSpecResidueField x'.imagePoint = x' := x'.fromSpecResidueField_eq
  let ω : CommRingCat.of K ⟶ X'.residueField x'.imagePoint := Spec.preimage (X'.fromSpecResidueField x'.imagePoint ≫ f')
  have hω : Spec.map ω = X'.fromSpecResidueField x'.imagePoint ≫ f' := Spec.map_preimage _
  have h₂ : ω ≫ ρ' = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hω, reassoc_of% hρ', hx', Spec.map_id]
  have h₃ : ρ' ≫ ω = 𝟙 _ := by
    ext z
    refine ρ'.hom.injective ?_
    have h₄ := congr($h₂ (ρ' z))
    exact h₄
  have h₅ : Spec.map ω ≫ x' = X'.fromSpecResidueField x'.imagePoint := by
    calc Spec.map ω ≫ x' = Spec.map ω ≫ Spec.map ρ' ≫ X'.fromSpecResidueField x'.imagePoint := by rw [hρ']
      _ = X'.fromSpecResidueField x'.imagePoint := by rw [← Spec.map_comp_assoc, h₃, Spec.map_id, Category.id_comp]
  rw [← hρ, Category.assoc, Category.assoc, ← Category.assoc (X'.fromSpecResidueField _), ← hω, h₅]

end Lift

section Section

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : Spec (.of A) ⟶ X)

/-- The closed point of a section, as a geometric point (the residue field of `A` is separably closed in the applications). -/
noncomputable abbrev sectionClosedPoint [IsLocalRing A] : Spec (.of (ResidueField A)) ⟶ X := Spec.map (CommRingCat.ofHom (residue A)) ≫ s

lemma imagePoint_sectionClosedPoint [IsLocalRing A] : (sectionClosedPoint s).imagePoint = s (closedPoint A) := by
  have h₁ : Spec.map (CommRingCat.ofHom (residue A)) (closedPoint (ResidueField A)) = closedPoint A := IsLocalRing.comap_closedPoint (residue A)
  exact ((sectionClosedPoint s).apply_eq_imagePoint (closedPoint (ResidueField A))).symm.trans ((Scheme.Hom.comp_apply _ s _).trans (congrArg s h₁))

/-- A section over a henselian local ring factors through the strict localization at its closed point. -/
theorem exists_section_strictLocalization [HenselianLocalRing A] :
    ∃ g : Spec (.of A) ⟶ Spec (sectionClosedPoint s).strictLocalization, g ≫ (sectionClosedPoint s).fromSpecStrictLocalization = s := by
  have hloc : IsLocalHom (CommRingCat.ofHom (residue A)).hom := inferInstanceAs (IsLocalHom (residue A))
  have hhens : HenselianLocalRing (CommRingCat.of A) := ‹HenselianLocalRing A›
  obtain ⟨g, ⟨hg, -⟩, -⟩ := Scheme.Hom.existsUnique_lift_strictLocalization (sectionClosedPoint s) (A := .of A) (CommRingCat.ofHom (residue A)) s rfl
    fun z ↦ residue_surjective _
  exact ⟨g, hg⟩

end Section

section Fibre

variable {A : Type u} [CommRing A] [IsLocalRing A] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} {s : Spec (.of A) ⟶ X} (hs : s ≫ f = 𝟙 _) {K : Type u} [Field K]
  {φ : A →+* K} {e : X' ⟶ X} {f' : X' ⟶ Spec (.of K)} (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom φ))) {x' : Spec (.of K) ⟶ X'} (hx' : x' ≫ f' = 𝟙 _)
  (hxe : x' ≫ e = Spec.map (CommRingCat.ofHom φ) ≫ s) {W : X.Opens} (hW : IsAffineOpen W) (hsW : s (closedPoint A) ∈ W) {W' : X'.Opens}
  (hW' : IsAffineOpen W') (hxW' : x' (closedPoint K) ∈ W') (heW : W' ≤ e ⁻¹ᵁ W)

include hs sq hx' hxe hW hW' in
/-- The ideal of a section, on a fibre: it generates the ideal of the point of the fibre. -/
theorem ker_sectionEval_eq_map :
    RingHom.ker (sectionEval x' W' hxW').hom = (RingHom.ker (sectionEval s W hsW).hom).map (e.appLE W W' heW).hom := by
  let α := e.appLE W W' heW
  let σ := sectionEval s W hsW
  let σ' := sectionEval x' W' hxW'
  have hα : Spec.map α ≫ hW.fromSpec = hW'.fromSpec ≫ e := IsAffineOpen.SpecMap_appLE_fromSpec e hW hW' heW
  have hσ : Spec.map σ ≫ hW.fromSpec = s := specMap_sectionEval hsW hW
  have hσ' : Spec.map σ' ≫ hW'.fromSpec = x' := specMap_sectionEval hxW' hW'
  -- the structure maps
  let a : CommRingCat.of A ⟶ Γ(X, W) := Spec.preimage (hW.fromSpec ≫ f)
  have ha : Spec.map a = hW.fromSpec ≫ f := Spec.map_preimage _
  let b : CommRingCat.of K ⟶ Γ(X', W') := Spec.preimage (hW'.fromSpec ≫ f')
  have hb : Spec.map b = hW'.fromSpec ≫ f' := Spec.map_preimage _
  have haσ : a ≫ σ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, reassoc_of% hσ, hs, Spec.map_id]
  have haα : a ≫ α = CommRingCat.ofHom φ ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, reassoc_of% hα, sq.w, Spec.map_comp, hb, Category.assoc]
  have hσα : α ≫ σ' = σ ≫ CommRingCat.ofHom φ := by
    apply Spec.map_injective
    rw [← cancel_mono hW.fromSpec, Spec.map_comp, Category.assoc, hα, reassoc_of% hσ', hxe, Spec.map_comp, Category.assoc, hσ]
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · set I : Ideal Γ(X', W') := (RingHom.ker σ.hom).map α.hom
    let q : Γ(X', W') ⟶ CommRingCat.of (Γ(X', W') ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
    have key : α ≫ q = σ ≫ CommRingCat.ofHom φ ≫ b ≫ q := by
      ext c
      have h₁ : c - a (σ c) ∈ RingHom.ker σ.hom := by
        rw [RingHom.mem_ker]
        change σ (c - a (σ c)) = 0
        have h₂ : σ (a (σ c)) = σ c := congr($haσ (σ c))
        rw [map_sub, h₂, sub_self]
      have h₃ : q (α (c - a (σ c))) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem α.hom h₁)
      rw [map_sub, map_sub, sub_eq_zero] at h₃
      have h₄ : α (a (σ c)) = b (φ (σ c)) := congr($haα (σ c))
      change q (α c) = q (b (φ (σ c)))
      rw [h₃, h₄]
    have h₅ : Spec.map q ≫ hW'.fromSpec = Spec.map (b ≫ q) ≫ x' := by
      apply sq.hom_ext
      · rw [Category.assoc, Category.assoc, ← hα, ← Spec.map_comp_assoc, key, hxe, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hσ]
      · rw [Category.assoc, Category.assoc, hx', Category.comp_id, ← hb, ← Spec.map_comp]
    have h₆ : q = σ' ≫ b ≫ q := by
      apply Spec.map_injective
      rw [← cancel_mono hW'.fromSpec, h₅, Spec.map_comp σ' (b ≫ q), Category.assoc, hσ']
    have h₇ := congr($h₆ z)
    have h₈ : σ' z = 0 := hz
    have h₉ : q z = 0 := by
      rw [h₇]
      change q (b (σ' z)) = 0
      rw [h₈, map_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h₉
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have h₁ := congr($hσα c)
    have h₂ : σ c = 0 := hc
    change σ' (α c) = 0
    refine h₁.trans ?_
    change φ (σ c) = 0
    rw [h₂, map_zero]

include hW' in
omit [IsLocalRing A] in
/-- The prime ideal of a rational point is the kernel of the evaluation. -/
lemma asIdeal_primeIdealOf_section : (hW'.primeIdealOf ⟨x' (closedPoint K), hxW'⟩).asIdeal = RingHom.ker (sectionEval x' W' hxW').hom := by
  have h₁ : hW'.primeIdealOf ⟨x' (closedPoint K), hxW'⟩ = Spec.map (sectionEval x' W' hxW') (closedPoint K) := by
    apply hW'.fromSpec.injective
    rw [hW'.fromSpec_primeIdealOf]
    have h₂ : (Spec.map (sectionEval x' W' hxW') ≫ hW'.fromSpec) (closedPoint K) = x' (closedPoint K) := by rw [specMap_sectionEval hxW' hW']
    exact h₂.symm.trans (Scheme.Hom.comp_apply _ _ _)
  rw [h₁]
  ext z
  change sectionEval x' W' hxW' z ∈ maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  rfl

end Fibre

section Local

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f]
  {s : Spec (.of A) ⟶ X} (hs : s ≫ f = 𝟙 _) {W : X.Opens} (hW : IsAffineOpen W) (hsW : s (closedPoint A) ∈ W) {τ : Γ(X, W)}
  (hτ : RingHom.ker (sectionEval s W hsW).hom = Ideal.span {τ})

include f hs hW hτ in
/-- The strict localization of a smooth relative curve at the closed point of a section: it is regular, the equation of the section is part of a regular system of parameters, and
the quotient has characteristic `0` if `A` has characteristic `0`. -/
theorem isPartOfRegularSystemOfParameters_strictLocalization [CharZero A] {Ω₀ : Type u} [Field Ω₀] (a : Spec (.of Ω₀) ⟶ X) (ha : a.imagePoint = s (closedPoint A))
    (haW : a.imagePoint ∈ W) :
    IsRegularLocalRing a.strictLocalization ∧ IsPartOfRegularSystemOfParameters (fun _ : Fin 1 ↦ toStrictLocalization haW τ) ∧
      CharZero (a.strictLocalization ⧸ Ideal.span {toStrictLocalization haW τ}) := by
  have key : ∀ (y : X) (hy : y = s (closedPoint A)) (hyW : y ∈ W), IsRegularLocalRing (X.presheaf.stalk y) ∧
      IsPartOfRegularSystemOfParameters (fun _ : Fin 1 ↦ X.presheaf.germ W y hyW τ) ∧
      CharZero (X.presheaf.stalk y ⧸ Ideal.span {X.presheaf.germ W y hyW τ}) := by
    rintro _ rfl hyW
    obtain ⟨ε⟩ := nonempty_quotient_germ_ringEquiv f hs hW hsW hτ
    exact ⟨isRegularLocalRing_stalk_relativeCurve f _, isPartOfRegularSystemOfParameters_germ f hs hW hsW hτ,
      charZero_of_injective_ringHom (f := ε.symm.toRingHom) ε.symm.injective⟩
  obtain ⟨h₁, h₂, h₃⟩ := key a.imagePoint ha haW
  let R := X.presheaf.stalk a.imagePoint
  have hn₀ : IsNoetherianRing (X.presheaf.stalk a.imagePoint) := h₁.toIsNoetherian
  have hff : Module.FaithfullyFlat (X.presheaf.stalk a.imagePoint) a.strictLocalization := inferInstance
  have hfl : Module.Flat (X.presheaf.stalk a.imagePoint) a.strictLocalization := hff.toFlat
  have hnoeth : IsNoetherianRing a.strictLocalization := isNoetherianRing_strictLocalization a
  obtain ⟨h₄, h₅⟩ := h₂.map_of_flat (B := a.strictLocalization) (map_maximalIdeal_strictLocalization a)
  refine ⟨h₄, h₅, charZero_of_inj_zero fun n hn ↦ ?_⟩
  have h₆ : (n : a.strictLocalization) ∈ Ideal.span {toStrictLocalization haW τ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hn
  have h₇ : Ideal.span {toStrictLocalization haW τ} = (Ideal.span {X.presheaf.germ W a.imagePoint haW τ}).map (algebraMap R a.strictLocalization) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have h₈ : (n : R) ∈ Ideal.span {X.presheaf.germ W a.imagePoint haW τ} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := a.strictLocalization) (Ideal.span {X.presheaf.germ W a.imagePoint haW τ}), ← h₇, Ideal.mem_comap,
      map_natCast]
    exact h₆
  have h₉ : ((n : ℕ) : R ⧸ Ideal.span {X.presheaf.germ W a.imagePoint haW τ}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h₈
  exact Nat.cast_eq_zero.1 h₉

end Local

section Comp

/-- A composite of maps which are surjective on fundamental groups is surjective on fundamental groups. -/
lemma surjective_map_comp {T S R : Scheme.{u}} (g₁ : T ⟶ S) (g₂ : S ⟶ R) {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ T)
    (h₁ : Function.Surjective (etaleFundamentalGroup.map Ω g₁ y)) (h₂ : Function.Surjective (etaleFundamentalGroup.map Ω g₂ (y ≫ g₁))) :
    Function.Surjective (etaleFundamentalGroup.map Ω (g₁ ≫ g₂) y) := by
  intro σ
  obtain ⟨ρ, hρ⟩ := h₂ (nameChange (Category.assoc y g₁ g₂).symm σ)
  obtain ⟨π, rfl⟩ := h₁ ρ
  refine ⟨π, (nameChange (Category.assoc y g₁ g₂).symm).injective ?_⟩
  exact (FundamentalGroup.map_comp_map g₁ g₂ y π).symm.trans hρ

/-- An isomorphism is surjective on fundamental groups. -/
lemma surjective_map_of_isIso {T S : Scheme.{u}} [ConnectedSpace T] [ConnectedSpace S] (g : T ⟶ S) [IsIso g] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ T) : Function.Surjective (etaleFundamentalGroup.map Ω g y) :=
  ((bijective_etaleFundamentalGroup_map_iff_isEquivalence g Ω y).2 inferInstance).2

end Comp

section Main

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [CharZero A] {X X' : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension 1 f] {s : Spec (.of A) ⟶ X} (hs : s ≫ f = 𝟙 _) {K : Type u} [Field K] [IsAlgClosed K] {φ : A →+* K}
  {e : X' ⟶ X} {f' : X' ⟶ Spec (.of K)} (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom φ))) {x' : Spec (.of K) ⟶ X'} (hx' : x' ≫ f' = 𝟙 _)
  (hxe : x' ≫ e = Spec.map (CommRingCat.ofHom φ) ≫ s) {W : X.Opens} (hW : IsAffineOpen W) (hsW : s (closedPoint A) ∈ W) {τ : Γ(X, W)}
  (hτ : RingHom.ker (sectionEval s W hsW).hom = Ideal.span {τ}) {U : X.Opens} (hUW : U ⊓ W = X.basicOpen τ) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
  {xb : Spec (.of Ω₀) ⟶ X'} (hxb : xb.imagePoint = x' (closedPoint K))

omit [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] [IsSepClosed Ω₀] [IsSepClosed (ResidueField A)] in
include hs sq hx' hxe hW hτ hxb in
/-- On a geometric fibre, the equation of the section is a uniformizer of the strict localization at the point of the section. -/
theorem exists_irreducible_strictLocalization {W' : X'.Opens} (hW' : IsAffineOpen W') (heW : W' ≤ e ⁻¹ᵁ W) (hxW' : xb.imagePoint ∈ W') :
    ∃ (_ : IsDomain (X'.presheaf.stalk xb.imagePoint)) (_ : IsDiscreteValuationRing (X'.presheaf.stalk xb.imagePoint)),
      Irreducible (toStrictLocalization hxW' (e.appLE W W' heW τ)) := by
  have hf' : SmoothOfRelativeDimension 1 f' := ExposeX.smoothOfRelativeDimension_baseChange 1 sq ‹_›
  have hsm : Smooth f' := SmoothOfRelativeDimension.smooth 1 f'
  have hcl : IsClosed ({xb.imagePoint} : Set X') := by
    rw [hxb]
    exact isClosed_of_section f' x' hx'
  obtain ⟨hdom, hdvr⟩ := isDiscreteValuationRing_stalk_of_smooth f' xb.imagePoint hcl
  refine ⟨hdom, hdvr, ?_⟩
  have hOdom := isDomain_strictLocalization_of_isDiscreteValuationRing xb
  have hOdvr := isDiscreteValuationRing_strictLocalization_of_isDiscreteValuationRing xb
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, maximalIdeal_strictLocalization hW' hxW']
  have hxW'' : x' (closedPoint K) ∈ W' := hxb ▸ hxW'
  have h₁ : hW'.primeIdealOf ⟨xb.imagePoint, hxW'⟩ = hW'.primeIdealOf ⟨x' (closedPoint K), hxW''⟩ := by
    congr 1
    exact Subtype.ext hxb
  rw [h₁, asIdeal_primeIdealOf_section hW' hxW'', ker_sectionEval_eq_map hs sq hx' hxe hW hsW hW' hxW'' heW, hτ, Ideal.map_span, Set.image_singleton, Ideal.map_span,
    Set.image_singleton]

include hs sq hx' hxe hW hτ hUW hxb in
/-- **XIII.2.11 for a section of a relative curve.** Let `A` be a strictly henselian discrete valuation ring of characteristic `0`, `f : X ⟶ Spec A` smooth of relative dimension
`1`, `s` a section of `f`, and `U` an open part of `X` which is, on an affine neighbourhood `W` of the closed point of the section, the complement of the section. Let `X'` be a
geometric fibre of `f`, and `U'` the fibre of `U`. The image in `π₁(U)` of an inertia group of `π₁(U')` at the point of the section is an inertia group of `π₁(U)` at the closed
point of the section.

Difference from SGA: SGA has a divisor with normal crossings in any relative dimension, and tame fundamental groups. Here the fundamental groups are not tame; the result is
stronger. -/
theorem isInertiaSubgroupAt_map_of_section {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})}
    {H' : Subgroup (etaleFundamentalGroup Ω ξ')} (hH' : IsInertiaSubgroupAt (e ⁻¹ᵁ U) xb ξ' H') :
    IsInertiaSubgroupAt U (sectionClosedPoint s) (ξ' ≫ e ∣_ U) (H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ')) := by
  let a := sectionClosedPoint s
  have ha : a.imagePoint = s (closedPoint A) := imagePoint_sectionClosedPoint s
  have haW : a.imagePoint ∈ W := ha ▸ hsW
  obtain ⟨hreg, hpar, hchar⟩ := isPartOfRegularSystemOfParameters_strictLocalization f hs hW hsW hτ a ha haW
  -- the fibre
  have hρ : IsAffineHom (Spec.map (CommRingCat.ofHom φ)) := inferInstance
  have hea : IsAffineHom e := MorphismProperty.of_isPullback sq.flip hρ
  let W' : X'.Opens := e ⁻¹ᵁ W
  have hW' : IsAffineOpen W' := hW.preimage e
  have hex : e (x' (closedPoint K)) ∈ W := by
    have h₁ : (x' ≫ e) (closedPoint K) = s (Spec.map (CommRingCat.ofHom φ) (closedPoint K)) := by
      rw [hxe]
      exact Scheme.Hom.comp_apply _ _ _
    have h₂ : e (x' (closedPoint K)) = s (Spec.map (CommRingCat.ofHom φ) (closedPoint K)) := (Scheme.Hom.comp_apply x' e _).symm.trans h₁
    rw [h₂]
    exact top_le_preimage_of_closedPoint_mem s hsW (Set.mem_univ _)
  have hxW' : xb.imagePoint ∈ W' := by
    rw [hxb]
    exact hex
  let τ' : Γ(X', W') := e.appLE W W' le_rfl τ
  have hUW' : e ⁻¹ᵁ U ⊓ W' = X'.basicOpen τ' := by
    change e ⁻¹ᵁ U ⊓ e ⁻¹ᵁ W = X'.basicOpen (e.appLE W (e ⁻¹ᵁ W) le_rfl τ)
    rw [Scheme.Hom.appLE_eq_app, ← Scheme.Hom.preimage_inf, hUW, Scheme.preimage_basicOpen]
  obtain ⟨hdom, hdvr, hirr⟩ := exists_irreducible_strictLocalization hs sq hx' hxe hW hsW hτ hxb hW' le_rfl hxW'
  have hOdom := isDomain_strictLocalization_of_isDiscreteValuationRing xb
  have hOdvr := isDiscreteValuationRing_strictLocalization_of_isDiscreteValuationRing xb
  -- the map of strict localizations
  obtain ⟨g₀, hg₀⟩ := exists_section_strictLocalization s
  have hc : ((xb ≫ f') ≫ Spec.map (CommRingCat.ofHom φ) ≫ g₀) ≫ a.fromSpecStrictLocalization = xb ≫ e := by
    calc ((xb ≫ f') ≫ Spec.map (CommRingCat.ofHom φ) ≫ g₀) ≫ a.fromSpecStrictLocalization
        = ((xb ≫ f') ≫ Spec.map (CommRingCat.ofHom φ)) ≫ g₀ ≫ a.fromSpecStrictLocalization := by simp only [Category.assoc]
      _ = ((xb ≫ f') ≫ Spec.map (CommRingCat.ofHom φ)) ≫ s := congrArg _ hg₀
      _ = (xb ≫ f') ≫ x' ≫ e := by rw [hxe, Category.assoc]
      _ = xb ≫ e := by rw [← Category.assoc, geometricPoint_eq_comp_section f' x' hx' xb hxb]
  obtain ⟨h, hh⟩ := exists_hom_strictLocalization e xb a _ hc
  obtain ⟨φh, rfl⟩ := Spec.map_surjective h
  have hφh (b : Γ(X, W)) : φh (toStrictLocalization haW b) = toStrictLocalization hxW' (e.appLE W W' le_rfl b) := by
    have h₁ : toStrictLocalization haW ≫ φh = e.appLE W W' le_rfl ≫ toStrictLocalization hxW' := by
      apply Spec.map_injective
      rw [← cancel_mono hW.fromSpec, Spec.map_comp, Category.assoc, ← fromSpecStrictLocalization_eq haW hW, hh, fromSpecStrictLocalization_eq hxW' hW', Category.assoc,
        ← IsAffineOpen.SpecMap_appLE_fromSpec e hW hW' le_rfl, ← Spec.map_comp_assoc]
    exact congr($h₁ b)
  have hfrac := isFractionRing_strictLocalizationAway hxW' τ' hirr.ne_zero hirr.not_isUnit
  let K' := StrictLocalizationAway hxW' τ'
  let _ : Field K' := IsFractionRing.toField xb.strictLocalization
  let t := toStrictLocalization haW τ
  have hirr' : Irreducible (φh t) := by
    rw [hφh]
    exact hirr
  have hunit : IsUnit ((algebraMap xb.strictLocalization K').comp φh.hom t) := by
    change IsUnit (algebraMap xb.strictLocalization K' (φh t))
    rw [hφh]
    exact IsLocalization.Away.algebraMap_isUnit (toStrictLocalization hxW' τ')
  let ψ : StrictLocalizationAway haW τ →+* K' := IsLocalization.Away.lift t (g := (algebraMap xb.strictLocalization K').comp φh.hom) hunit
  have hψ (b : a.strictLocalization) : ψ (algebraMap a.strictLocalization (StrictLocalizationAway haW τ) b) = algebraMap xb.strictLocalization K' (φh b) := IsLocalization.Away.lift_eq t hunit b
  -- the map of punctured strict localizations
  let T := pullback U.ι a.fromSpecStrictLocalization
  let T' := pullback (e ⁻¹ᵁ U).ι xb.fromSpecStrictLocalization
  let i : T ≅ Spec (.of (StrictLocalizationAway haW τ)) := pullbackIsoOfInfEq hW haW τ U hUW
  let i' : T' ≅ Spec (.of K') := pullbackIsoOfInfEq hW' hxW' τ' (e ⁻¹ᵁ U) hUW'
  let g : T' ⟶ T := pullback.lift (pullback.fst _ _ ≫ e ∣_ U) (pullback.snd _ _ ≫ Spec.map φh) (by
    rw [Category.assoc, Category.assoc, hh, morphismRestrict_ι, pullback.condition_assoc])
  have hg₁ : g ≫ pullback.fst U.ι a.fromSpecStrictLocalization = pullback.fst _ _ ≫ e ∣_ U := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd U.ι a.fromSpecStrictLocalization = pullback.snd _ _ ≫ Spec.map φh := pullback.lift_snd _ _ _
  have hgi : g = i'.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ i.inv := by
    rw [← Iso.inv_comp_eq, ← cancel_mono (pullback.snd U.ι a.fromSpecStrictLocalization), Category.assoc, Category.assoc, hg₂]
    have h₁ : i.inv ≫ pullback.snd U.ι a.fromSpecStrictLocalization = Spec.map (CommRingCat.ofHom
        (algebraMap a.strictLocalization (StrictLocalizationAway haW τ))) := pullbackIsoOfInfEq_inv_snd hW haW τ U hUW
    have h₂ : i'.inv ≫ pullback.snd (e ⁻¹ᵁ U).ι xb.fromSpecStrictLocalization = Spec.map (CommRingCat.ofHom (algebraMap xb.strictLocalization K')) :=
      pullbackIsoOfInfEq_inv_snd hW' hxW' τ' (e ⁻¹ᵁ U) hUW'
    rw [h₁, reassoc_of% h₂, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext b
    exact (hψ b).symm
  -- it is surjective on fundamental groups
  have hconn' : ConnectedSpace T' := Scheme.connectedSpace_of_iso i'
  have hsepR : IsSepClosed (ResidueField a.strictLocalization) := inferInstance
  have hdomR : IsDomain (StrictLocalizationAway haW τ) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (hpar.ne_zero 0))
  have hconn₁ : ConnectedSpace ↥(Spec (.of (StrictLocalizationAway haW τ))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (StrictLocalizationAway haW τ)))
  have hconn : ConnectedSpace T := Scheme.connectedSpace_of_iso i
  have hconn₂ : ConnectedSpace ↥(Spec (.of K')) := inferInstanceAs (ConnectedSpace (PrimeSpectrum K'))
  obtain ⟨Ω', i₁, i₂, η, γ, rfl⟩ := hH'
  have hsurj : Function.Surjective (etaleFundamentalGroup.map Ω' g η) := by
    rw [hgi]
    refine surjective_map_comp _ _ η (surjective_map_of_isIso i'.hom η) (surjective_map_comp _ _ _ ?_ (surjective_map_of_isIso i.inv _))
    exact surjective_map_of_uniformizer_away a.strictLocalization t hpar hchar φh.hom hirr' ψ hψ (η ≫ i'.hom)
  obtain ⟨γ', hγ'⟩ := exists_map_range_map_comp (pullback.fst (e ⁻¹ᵁ U).ι xb.fromSpecStrictLocalization) (e ∣_ U) η ξ' γ
  rw [hγ']
  clear hγ'
  revert γ'
  rw [← hg₁]
  intro γ'
  obtain ⟨γ'', hγ''⟩ := exists_map_range_map_comp g (pullback.fst U.ι a.fromSpecStrictLocalization) η (η ≫ g) (Iso.refl _)
  refine ⟨Ω', i₁, i₂, η ≫ g, γ''.symm ≪≫ γ', ?_⟩
  have h₁ : ((etaleFundamentalGroup.map Ω' g η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl _)).toMonoidHom) = ⊤ := by
    rw [MonoidHom.range_eq_top.2 hsurj, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' _).surjective
  rw [h₁, ← MonoidHom.range_eq_map] at hγ''
  rw [hγ'', map_continuousMulEquivOfPath_trans, Iso.self_symm_id_assoc]

end Main

end SGA.SGA1.ExposeXIII
