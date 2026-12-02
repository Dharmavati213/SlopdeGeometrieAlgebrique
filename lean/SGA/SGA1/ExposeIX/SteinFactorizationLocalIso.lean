/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.SteinFactorizationCompleteLocal
import SGA.SGA1.ExposeIX.CompleteLocal
import SGA.Foundations.HenselianFinite
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian

/-!
# SGA 1, IX.6.5 and IX.6.6: the Stein factorization of `X' ⟶ S`

Let `f : X ⟶ S` be proper, `S` locally noetherian, `f_* 𝒪_X = 𝒪_S`, and `p : X' ⟶ X` proper. Let
`X' ⟶ S' ⟶ S` be the Stein factorization of `X' ⟶ S` (`(p ≫ f).toNormalization`,
`(p ≫ f).fromNormalization`). Corollary IX.6.6 says when the canonical morphism `X' ⟶ S' ×_S X`
is an isomorphism over an open neighbourhood `U'` of a point `s' ∈ S'`, étale over `S`; SGA
deduces Theorem IX.6.5 from it.

* `steinComparisonOver f p U'`: the canonical morphism `X'|_{U'} ⟶ U' ×_S X`.
* `SteinFactorizationLocalIsoStatement`: IX.6.6 (statement only).
* `exists_opens_isIso_steinComparisonOver_of_completeLocal`: IX.6.6, sufficiency, when `S` is the
  spectrum of a complete noetherian local ring and `s'` lies over its closed point. This is the
  case to which SGA reduces the proof (and where it uses IX.1.10); `S'` is a disjoint union of
  local schemes and the neighbourhood `U'` is the component of `s'`.
* `connectedComponentIn_preimage_eq_preimage_toNormalization`: the connected components of the
  fibre `X'_s` are the fibres of `X' ⟶ S'` at the points of `S'` over `s`.
* `exists_iso_pullback_of_steinFactorizationLocalIsoStatement`: IX.6.6 implies the sufficiency in
  IX.6.5 (`LocalProperDescentStatement`) when `S` is locally noetherian and `f_* 𝒪_X = 𝒪_S`.
* `exists_iso_pullback_of_completeLocal`: the sufficiency in IX.6.5 when `S` is the spectrum of a
  complete noetherian local ring, `s` its closed point and `f_* 𝒪_X = 𝒪_S`.

What is missing for IX.6.6 is the reduction to a complete local base: SGA observes that the
conclusion means that `X' ⟶ S' ×_S X` becomes an isomorphism over `Spec 𝒪̂_{S',s'}` and that
`𝒪̂_{S',s'}` is étale over `𝒪̂_{S,s}`, and that in this form it is invariant under the base change
`Spec 𝒪̂_{S,s} ⟶ S`. Formalizing this needs: the compatibility of the Stein factorization with
this flat base change ([Stacks, Tag 03GY], available as
`Stacks.SteinFactorization.normalizationPullbackIso`), the descent of "étale at a point" and of
"isomorphism over a neighbourhood of a point" along the flat morphism `Spec 𝒪̂_{S,s} ⟶ S`
(faithfully flat descent over `Spec 𝒪_{S,s}`, then spreading out), and the transport of the
hypotheses to the closed fibre. For IX.6.5 there remain, besides IX.6.6: the necessity; the
reduction to `f_* 𝒪_X = 𝒪_S` (Stein factorization `X ⟶ T ⟶ S` of `f`, with `T ⟶ S` finite,
surjective and radicial, and IX.4.10); and the reduction to a noetherian base (EGA IV 8).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty IsLocalRing

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section Statement

variable {X X' S : Scheme.{u}}

/-- The canonical morphism `X'|_{U'} ⟶ U' ×_S X` of IX.6.6, for an open `U'` of the Stein
factorization `X' ⟶ S' ⟶ S` of `X' ⟶ X ⟶ S`: the restriction over `U'` of `X' ⟶ S' ×_S X`. -/
noncomputable def steinComparisonOver (f : X ⟶ S) (p : X' ⟶ X) [QuasiCompact (p ≫ f)]
    [QuasiSeparated (p ≫ f)] (U' : (p ≫ f).normalization.Opens) :
    ((p ≫ f).toNormalization ⁻¹ᵁ U').toScheme ⟶
      pullback (U'.ι ≫ (p ≫ f).fromNormalization) f :=
  pullback.lift ((p ≫ f).toNormalization ∣_ U') (((p ≫ f).toNormalization ⁻¹ᵁ U').ι ≫ p)
    (by rw [morphismRestrict_ι_assoc, Scheme.Hom.toNormalization_fromNormalization,
      Category.assoc])

@[reassoc (attr := simp)]
lemma steinComparisonOver_fst (f : X ⟶ S) (p : X' ⟶ X) [QuasiCompact (p ≫ f)]
    [QuasiSeparated (p ≫ f)] (U' : (p ≫ f).normalization.Opens) :
    steinComparisonOver f p U' ≫ pullback.fst _ _ = (p ≫ f).toNormalization ∣_ U' :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma steinComparisonOver_snd (f : X ⟶ S) (p : X' ⟶ X) [QuasiCompact (p ≫ f)]
    [QuasiSeparated (p ≫ f)] (U' : (p ≫ f).normalization.Opens) :
    steinComparisonOver f p U' ≫ pullback.snd _ _ = ((p ≫ f).toNormalization ⁻¹ᵁ U').ι ≫ p :=
  pullback.lift_snd _ _ _

/-- IX.6.6 (statement only). Let `f : X ⟶ S` be a proper morphism of locally noetherian schemes
with `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, `X' ⟶ S' ⟶ S` the Stein factorization of `X' ⟶ S`,
and `s'` a point of `S'` over `s ∈ S`, corresponding to the connected component `F'₁` of the fibre
`X'_s` (the fibre of `X' ⟶ S'` at `s'`). The morphism `X' ⟶ S' ×_S X` is an isomorphism over an
open neighbourhood `U'` of `s'` étale over `S` if and only if `X'` is étale over `X` at the points
of `F'₁` and `F'₁` is a geometrically trivial covering of the fibre `X_s`.

As in `LocalProperDescentStatement`, the last condition is expressed by an open subscheme `W` of
the fibre `X'_s` with underlying set `F'₁`, finite étale and geometrically trivial over `X_s`. The
Stein factorization is the relative normalization of `S` in `X'` ([Stacks, Tag 03H0]). The case of
a complete local base is `exists_opens_isIso_steinComparisonOver_of_completeLocal`. -/
def SteinFactorizationLocalIsoStatement : Prop :=
  ∀ (X X' S : Scheme.{u}) [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X) [IsProper f]
    [IsProper p], (∀ U : S.Opens, IsIso (f.app U)) → ∀ s' : (p ≫ f).normalization,
    ((∃ U' : (p ≫ f).normalization.Opens, s' ∈ U' ∧
        Etale (U'.ι ≫ (p ≫ f).fromNormalization) ∧ IsIso (steinComparisonOver f p U')) ↔
      ((∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
        ∃ (W : ((p ≫ f).fiber ((p ≫ f).fromNormalization s')).Opens)
          (hW : FEt (W.ι ≫ fiberMap p f ((p ≫ f).fromNormalization s'))),
          (p ≫ f).fiberι ((p ≫ f).fromNormalization s') '' W =
              (p ≫ f).toNormalization ⁻¹' {s'} ∧
          IsGeometricallyTrivial (f.fiberToSpecResidueField ((p ≫ f).fromNormalization s'))
            (MorphismProperty.Over.mk ⊤
              (W.ι ≫ fiberMap p f ((p ≫ f).fromNormalization s')) hW)))

end Statement

section OpenFibre

variable {X X' X'' S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Let `ι : X'' ⟶ X'` be an open immersion and `h : X' ⟶ S`. For `g : T ⟶ S`, the base change
`X'' ×_S T` is the open subscheme of `X' ×_S T` lying over `X''`. -/
lemma exists_iso_pullback_of_isOpenImmersion {T : Scheme.{u}} (h : X' ⟶ S) (ι : X'' ⟶ X')
    [IsOpenImmersion ι] (g : T ⟶ S) (W : (pullback h g).Opens)
    (hW : (W : Set (pullback h g : Scheme.{u})) = pullback.fst h g ⁻¹' Set.range ι) (h₁ : X'' ⟶ S)
    (hh : h₁ = ι ≫ h) :
    ∃ φ : pullback h₁ g ≅ W.toScheme, φ.hom ≫ W.ι ≫ pullback.fst h g = pullback.fst h₁ g ≫ ι ∧
      φ.hom ≫ W.ι ≫ pullback.snd h g = pullback.snd h₁ g := by
  subst hh
  let m : pullback (ι ≫ h) g ⟶ pullback h g :=
    pullback.map (ι ≫ h) g h g ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm₁ : m ≫ pullback.fst h g = pullback.fst (ι ≫ h) g ≫ ι := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd h g = pullback.snd (ι ≫ h) g := by simp [m]
  have hbig : IsPullback (m ≫ pullback.snd h g) (pullback.fst (ι ≫ h) g) g (ι ≫ h) := by
    rw [hm₂]
    exact (IsPullback.of_hasPullback (ι ≫ h) g).flip
  have hpb : IsPullback m (pullback.fst (ι ≫ h) g) (pullback.fst h g) ι :=
    IsPullback.of_right hbig hm₁ (IsPullback.of_hasPullback h g).flip
  have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip
    inferInstance
  have hrange : Set.range m = pullback.fst h g ⁻¹' Set.range ι := by
    have hsurj : Function.Surjective hpb.isoPullback.hom :=
      (Scheme.homeoOfIso hpb.isoPullback).surjective
    rw [← Scheme.Pullback.range_fst, ← hpb.isoPullback_hom_fst, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ]
  let φ : pullback (ι ≫ h) g ≅ W.toScheme :=
    IsOpenImmersion.isoOfRangeEq m W.ι (by rw [hrange, Scheme.Opens.range_ι, hW])
  have hφ : φ.hom ≫ W.ι = m := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  exact ⟨φ, by rw [reassoc_of% hφ, hm₁], by rw [reassoc_of% hφ, hm₂]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `ι : X'' ⟶ X'` be an open immersion. The fibre of `X'' ⟶ S` at `s` is the open subscheme
of the fibre of `X' ⟶ S` lying over `X''`. -/
lemma exists_iso_fiber_of_isOpenImmersion (f : X ⟶ S) (p : X' ⟶ X) (ι : X'' ⟶ X')
    [IsOpenImmersion ι] (q : X'' ⟶ X) (hq : q = ι ≫ p) (s : S) (W : ((p ≫ f).fiber s).Opens)
    (hW : (W : Set ((p ≫ f).fiber s)) = (p ≫ f).fiberι s ⁻¹' Set.range ι) :
    ∃ φ : (q ≫ f).fiber s ≅ W.toScheme, φ.hom ≫ W.ι ≫ fiberMap p f s = fiberMap q f s := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_iso_pullback_of_isOpenImmersion (p ≫ f) ι
    (S.fromSpecResidueField s) W hW (q ≫ f) (by rw [hq, Category.assoc])
  refine ⟨φ, pullback.hom_ext ?_ ?_⟩
  · have h₁ : fiberMap p f s ≫ pullback.fst f (S.fromSpecResidueField s) =
        pullback.fst (p ≫ f) (S.fromSpecResidueField s) ≫ p := pullback.lift_fst _ _ _
    have h₂ : fiberMap q f s ≫ pullback.fst f (S.fromSpecResidueField s) =
        pullback.fst (q ≫ f) (S.fromSpecResidueField s) ≫ q := pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (φ.hom ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (W.ι ≫ ·) h₁))).trans (((Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) ((Category.assoc _ _ _).trans
          hφ₁)).trans (Category.assoc _ _ _)))).trans (by rw [h₂, hq])))
  · have h₁ : fiberMap p f s ≫ pullback.snd f (S.fromSpecResidueField s) =
        pullback.snd (p ≫ f) (S.fromSpecResidueField s) :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have h₂ : fiberMap q f s ≫ pullback.snd f (S.fromSpecResidueField s) =
        pullback.snd (q ≫ f) (S.fromSpecResidueField s) :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).trans ((congrArg (φ.hom ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (W.ι ≫ ·) h₁))).trans (hφ₂.trans h₂.symm))

end OpenFibre

section Normalization

variable {X' S' S : Scheme.{u}}

/-- Let `h' : X' ⟶ S'` satisfy `h'_* 𝒪_{X'} = 𝒪_{S'}`, `U'` an open of `S'` and `y : U' ⟶ S`
integral. Then `h'⁻¹(U') ⟶ U' ⟶ S` is the Stein factorization of `h'⁻¹(U') ⟶ S`. -/
theorem isIso_normalizationDesc_morphismRestrict (h' : X' ⟶ S') (hc : IsIso h'.c)
    (U' : S'.Opens) (y : U'.toScheme ⟶ S) [IsIntegralHom y] (h : (h' ⁻¹ᵁ U').toScheme ⟶ S)
    [QuasiCompact h] [QuasiSeparated h] (H : h = (h' ∣_ U') ≫ y) :
    IsIso (h.normalizationDesc (h' ∣_ U') y H) := by
  subst H
  refine Scheme.Hom.isIso_normalizationDesc_of_bijective (h' ∣_ U') y
    (fun V : S.affineOpens ↦ V.1) (fun V ↦ V.2) (iSup_affineOpens_eq_top S) fun V ↦ ?_
  have h₁ : IsIso (h'.app (U'.ι ''ᵁ (y ⁻¹ᵁ V.1))) := inferInstanceAs (IsIso (h'.c.app _))
  rw [morphismRestrict_app]
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (IsIso.comp_isIso' h₁ (Functor.map_isIso _ _))

end Normalization

section CompleteLocal

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] {X X' : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
  (p : X' ⟶ X) [IsProper p]

set_option backward.isDefEq.respectTransparency false in
/-- **IX.6.6 over a complete local base, sufficiency.** Let `R` be a complete noetherian local
ring, `f : X ⟶ S = Spec R` proper with `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, `X' ⟶ S' ⟶ S` the
Stein factorization of `X' ⟶ S`, and `s'` a point of `S'` over the closed point `s` of `S`. If
`X'` is étale over `X` at the points of the fibre `F'₁` of `X' ⟶ S'` at `s'`, and `F'₁` is a
geometrically trivial covering of `X_s`, then `X' ⟶ S' ×_S X` is an isomorphism over an open
neighbourhood `U'` of `s'` étale over `S`.

This is the sufficiency in `SteinFactorizationLocalIsoStatement` for `S = Spec R` and `s'` over
the closed point, the case to which SGA reduces IX.6.6. -/
theorem exists_opens_isIso_steinComparisonOver_of_completeLocal
    (hf : ∀ U : (Spec (.of R)).Opens, IsIso (f.app U)) (s' : (p ≫ f).normalization)
    (hs' : (p ≫ f).fromNormalization s' = closedPoint R)
    (hp : ∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber (closedPoint R)).Opens)
    (hW : FEt (W.ι ≫ fiberMap p f (closedPoint R)))
    (hWim : (p ≫ f).fiberι (closedPoint R) '' W = (p ≫ f).toNormalization ⁻¹' {s'})
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField (closedPoint R))
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f (closedPoint R)) hW)) :
    ∃ U' : (p ≫ f).normalization.Opens, s' ∈ U' ∧
      Etale (U'.ι ≫ (p ≫ f).fromNormalization) ∧ IsIso (steinComparisonOver f p U') := by
  let h' := (p ≫ f).toNormalization
  let π := (p ≫ f).fromNormalization
  have hh'π : h' ≫ π = p ≫ f := (p ≫ f).toNormalization_fromNormalization
  have : IsFinite π := Stacks.SteinFactorization.isFinite_fromNormalization (p ≫ f)
  have : HenselianLocalRing (CommRingCat.of R) := henselianLocalRing_of_isAdicComplete R
  -- the component `U'` of `s'`
  obtain ⟨U₀, hU₀, hsU₀, hU₀s⟩ := exists_isClopen_of_isFinite π s' hs'
  let U' : (p ≫ f).normalization.Opens := ⟨U₀, hU₀.isOpen⟩
  let ι₁ := (h' ⁻¹ᵁ U').ι
  have : IsClosedImmersion U'.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact hU₀.isClosed)
  have : IsClosedImmersion ι₁ := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact hU₀.isClosed.preimage h'.continuous)
  have hU's : ∀ x : X', (p ≫ f) x = closedPoint R → (h' x ∈ U' ↔ h' x = s') := fun x hx ↦
    ⟨fun hxU ↦ hU₀s _ hxU (by rw [← Scheme.Hom.comp_apply, hh'π, hx]), fun h ↦ h ▸ hsU₀⟩
  -- the hypotheses for `X'|_{U'}`
  have hp₁ : ∀ y : (h' ⁻¹ᵁ U').toScheme, ((ι₁ ≫ p) ≫ f) y = closedPoint R →
      ∃ V : (h' ⁻¹ᵁ U').toScheme.Opens, y ∈ V ∧ Etale (V.ι ≫ ι₁ ≫ p) := by
    intro y hy
    have hy' : (p ≫ f) (ι₁ y) = closedPoint R := by
      rw [← Scheme.Hom.comp_apply, ← Category.assoc]; exact hy
    obtain ⟨V, hyV, hV⟩ := hp (ι₁ y) ((hU's _ hy').mp y.2)
    refine ⟨ι₁ ⁻¹ᵁ V, hyV, ?_⟩
    rw [← morphismRestrict_ι_assoc]
    infer_instance
  have hWset : (W : Set ((p ≫ f).fiber (closedPoint R))) =
      (p ≫ f).fiberι (closedPoint R) ⁻¹' Set.range ι₁ := by
    rw [Scheme.Opens.range_ι]
    ext z
    have hz : (p ≫ f) ((p ≫ f).fiberι (closedPoint R) z) = closedPoint R := by
      have := (p ≫ f).range_fiberι (closedPoint R) ▸ Set.mem_range_self z
      exact this
    have hinj : Function.Injective ((p ≫ f).fiberι (closedPoint R)) :=
      ((p ≫ f).fiberι (closedPoint R)).isEmbedding.injective
    change z ∈ (W : Set _) ↔ h' ((p ≫ f).fiberι (closedPoint R) z) ∈ U'
    rw [hU's _ hz, ← Set.mem_singleton_iff, ← Set.mem_preimage, ← hWim,
      hinj.mem_set_image]
  obtain ⟨φ, hφ⟩ := exists_iso_fiber_of_isOpenImmersion f p ι₁ (ι₁ ≫ p) rfl (closedPoint R) W
    hWset
  have hW₁ : FEt (fiberMap (ι₁ ≫ p) f (closedPoint R)) := by
    rw [← hφ]
    exact (MorphismProperty.cancel_left_of_respectsIso FEt _ _).mpr hW
  have hgt₁ : IsGeometricallyTrivial (f.fiberToSpecResidueField (closedPoint R))
      (MorphismProperty.Over.mk ⊤ (fiberMap (ι₁ ≫ p) f (closedPoint R)) hW₁) :=
    Functor.essImage.ofIso (MorphismProperty.Over.isoMk φ hφ).symm hgt
  obtain ⟨hπ₁, hiso₁⟩ :=
    etale_fromNormalization_and_isIso_steinComparison R f (ι₁ ≫ p) hf hp₁ hW₁ hgt₁
  -- the Stein factorization of `X'|_{U'} ⟶ S` is `U'`
  have hc : IsIso h'.c := Stacks.SteinFactorization.isIso_c_toNormalization (p ≫ f)
  have H : (ι₁ ≫ p) ≫ f = (h' ∣_ U') ≫ U'.ι ≫ π := by
    rw [morphismRestrict_ι_assoc, hh'π, Category.assoc]
  have hd := isIso_normalizationDesc_morphismRestrict h' hc U' (U'.ι ≫ π) ((ι₁ ≫ p) ≫ f) H
  have hdπ : ((ι₁ ≫ p) ≫ f).normalizationDesc (h' ∣_ U') (U'.ι ≫ π) H ≫ U'.ι ≫ π =
      ((ι₁ ≫ p) ≫ f).fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ H
  have hét : FEt (U'.ι ≫ π) := by
    rw [← hdπ] at hπ₁
    exact (MorphismProperty.cancel_left_of_respectsIso FEt _ _).mp hπ₁
  refine ⟨U', hsU₀, hét.2, ?_⟩
  have hc₁ : steinComparison f (ι₁ ≫ p) ≫ pullback.map ((ι₁ ≫ p) ≫ f).fromNormalization f
      (U'.ι ≫ π) f (((ι₁ ≫ p) ≫ f).normalizationDesc (h' ∣_ U') (U'.ι ≫ π) H) (𝟙 X) (𝟙 _)
        (by rw [Category.comp_id, hdπ]) (by rw [Category.comp_id, Category.id_comp]) =
      steinComparisonOver f p U' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, steinComparison_fst_assoc,
        Scheme.Hom.toNormalization_normalizationDesc, steinComparisonOver_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, steinComparison_snd,
        steinComparisonOver_snd]
  rw [← hc₁]
  infer_instance

end CompleteLocal

section LocalProperDescent

variable {X X' S : Scheme.{u}}

/-- IX.6.5–IX.6.6: let `h : X' ⟶ S` be proper, `S` locally noetherian, and `X' ⟶ S' ⟶ S` its
Stein factorization. The connected component of a point `x'` in the fibre `X'_s` is the fibre of
`X' ⟶ S'` at the image `s'` of `x'`: the fibres of `X' ⟶ S'` are connected (Zariski's
connectedness theorem, [Stacks, Tag 03H0]) and the fibre of `S'` at `s` is finite and discrete. -/
theorem connectedComponentIn_preimage_eq_preimage_toNormalization [IsLocallyNoetherian S]
    (h : X' ⟶ S) [IsProper h] (x' : X') :
    connectedComponentIn (h ⁻¹' {h x'}) x' = h.toNormalization ⁻¹' {h.toNormalization x'} := by
  let h' := h.toNormalization
  let π := h.fromNormalization
  have hh'π : h' ≫ π = h := h.toNormalization_fromNormalization
  have : IsFinite π := Stacks.SteinFactorization.isFinite_fromNormalization h
  have : GeometricallyConnected h' :=
    Stacks.SteinFactorization.geometricallyConnected_toNormalization h
  have hsub : h' ⁻¹' {h' x'} ⊆ h ⁻¹' {h x'} := by
    intro z hz
    have hz' : h' z = h' x' := hz
    change h z = h x'
    rw [← hh'π, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz']
  -- the fibre of `h'` is connected
  have hconn : _root_.IsPreconnected (h' ⁻¹' {h' x'}) := by
    have : ConnectedSpace (h'.fiber (h' x')) := inferInstance
    have hr : Set.range (h'.fiberι (h' x')) = h' ⁻¹' {h' x'} := h'.range_fiberι _
    rw [← hr]
    exact isPreconnected_range (h'.fiberι (h' x')).continuous
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    (hconn.subset_connectedComponentIn rfl hsub)
  -- the fibre of `π` is discrete
  have hdisc : DiscreteTopology (π ⁻¹' {h x'}) := by
    have : DiscreteTopology (π.fiber (h x')) := inferInstance
    exact (π.fiberHomeo (h x')).symm.isEmbedding.discreteTopology
  have hC : _root_.IsPreconnected (h' '' connectedComponentIn (h ⁻¹' {h x'}) x') :=
    isPreconnected_connectedComponentIn.image _ h'.continuous.continuousOn
  have hCsub : h' '' connectedComponentIn (h ⁻¹' {h x'}) x' ⊆ π ⁻¹' {h x'} := by
    rintro _ ⟨w, hw, rfl⟩
    have := connectedComponentIn_subset _ _ hw
    change π (h' w) = h x'
    rw [← Scheme.Hom.comp_apply, hh'π]
    exact this
  have hsing : (h' '' connectedComponentIn (h ⁻¹' {h x'}) x').Subsingleton := by
    rw [← Set.inter_eq_left.mpr hCsub, Set.inter_comm, ← Subtype.image_preimage_coe] at hC ⊢
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image.mp hC).subsingleton.image _
  exact hsing ⟨z, hz, rfl⟩ ⟨x', mem_connectedComponentIn rfl, rfl⟩

/-- IX.6.5, sufficiency, from IX.6.6 at the points of `S'` over `s`: let `f : X ⟶ S` and
`p : X' ⟶ X` be proper, `S` locally noetherian, `s ∈ S`, and suppose the sufficiency in IX.6.6
holds at the points `s'` over `s` of the Stein factorization `X' ⟶ S' ⟶ S` (hypothesis `h66`).
Let `F'₁` be the connected component of a point `x'` of the fibre `X'_s`. If `X'` is étale over
`X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering of `X_s`, then there are
an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and an `X`-isomorphism
`X'₁ ≅ S'₁ ×_S X`: `S'₁` is an open of `S'` and `X'₁` its inverse image. -/
theorem exists_iso_pullback_of_forall_exists_opens_isIso_steinComparisonOver
    [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X) [IsProper f] [IsProper p] (s : S)
    (h66 : ∀ s' : (p ≫ f).normalization, (p ≫ f).fromNormalization s' = s →
      (∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) →
      ∀ (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s)),
        (p ≫ f).fiberι s '' W = (p ≫ f).toNormalization ⁻¹' {s'} →
        IsGeometricallyTrivial (f.fiberToSpecResidueField s)
          (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW) →
        ∃ U' : (p ≫ f).normalization.Opens, s' ∈ U' ∧
          Etale (U'.ι ≫ (p ≫ f).fromNormalization) ∧ IsIso (steinComparisonOver f p U'))
    (x' : X') (hx' : (p ≫ f) x' = s)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p := by
  subst hx'
  rw [connectedComponentIn_preimage_eq_preimage_toNormalization (p ≫ f) x'] at hp hWim ⊢
  obtain ⟨U', hsU', hU', hiso⟩ := h66 ((p ≫ f).toNormalization x')
    (by rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization])
    (fun y hy ↦ hp y hy) W hW hWim hgt
  refine ⟨(p ≫ f).toNormalization ⁻¹ᵁ U', U', U'.ι ≫ (p ≫ f).fromNormalization,
    asIso (steinComparisonOver f p U'), fun y hy ↦ ?_, hU', steinComparisonOver_snd f p U'⟩
  have hy' : (p ≫ f).toNormalization y = (p ≫ f).toNormalization x' := hy
  change (p ≫ f).toNormalization y ∈ U'
  rw [hy']
  exact hsU'

/-- **IX.6.6 implies the sufficiency in IX.6.5**, for `S` locally noetherian and
`f_* 𝒪_X = 𝒪_S` (the case to which SGA reduces IX.6.5 by a limit argument and by the Stein
factorization of `f`). Let `f : X ⟶ S` be proper with `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper,
`s ∈ S` and `F'₁` the connected component of a point `x'` of the fibre `X'_s`. If `X'` is étale
over `X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering of `X_s`, then there
are an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and an `X`-isomorphism
`X'₁ ≅ S'₁ ×_S X`. The conclusion and the hypotheses on `F'₁` are those of
`LocalProperDescentStatement`. -/
theorem exists_iso_pullback_of_steinFactorizationLocalIsoStatement
    (h66 : SteinFactorizationLocalIsoStatement.{u}) [IsLocallyNoetherian S] (f : X ⟶ S)
    (p : X' ⟶ X) [IsProper f] [IsProper p] (hf : ∀ U : S.Opens, IsIso (f.app U)) (s : S)
    (x' : X') (hx' : (p ≫ f) x' = s)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p := by
  refine exists_iso_pullback_of_forall_exists_opens_isIso_steinComparisonOver f p s
    (fun s' hs' hp' W' hW' hWim' hgt' ↦ ?_) x' hx' hp W hW hWim hgt
  subst hs'
  exact (h66 X X' S f p hf s').mpr ⟨hp', W', hW', hWim', hgt'⟩

/-- **IX.6.5, sufficiency, over a complete local base** with `f_* 𝒪_X = 𝒪_S`. Let `R` be a
complete noetherian local ring, `s` the closed point of `S = Spec R`, `f : X ⟶ S` proper with
`f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, and `F'₁` the connected component of a point `x'` of the
closed fibre `X'_s`. If `X'` is étale over `X` at the points of `F'₁` and `F'₁` is a geometrically
trivial covering of `X_s`, then there are an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale
`S`-scheme `S'₁` and an `X`-isomorphism `X'₁ ≅ S'₁ ×_S X`.

Compared with `LocalProperDescentStatement` (IX.6.5): `S` is the spectrum of a complete noetherian
local ring and `s` its closed point; `f_* 𝒪_X = 𝒪_S` replaces "`f` surjective with geometrically
connected fibres"; only the sufficiency is proved. -/
theorem exists_iso_pullback_of_completeLocal (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] {X X' : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] (p : X' ⟶ X) [IsProper p]
    (hf : ∀ U : (Spec (.of R)).Opens, IsIso (f.app U)) (x' : X')
    (hx' : (p ≫ f) x' = closedPoint R)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {closedPoint R}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber (closedPoint R)).Opens)
    (hW : FEt (W.ι ≫ fiberMap p f (closedPoint R)))
    (hWim : (p ≫ f).fiberι (closedPoint R) '' W =
      connectedComponentIn ((p ≫ f) ⁻¹' {closedPoint R}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField (closedPoint R))
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f (closedPoint R)) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ Spec (.of R))
      (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {closedPoint R}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p :=
  exists_iso_pullback_of_forall_exists_opens_isIso_steinComparisonOver f p (closedPoint R)
    (fun s' hs' hp' W' hW' hWim' hgt' ↦
      exists_opens_isIso_steinComparisonOver_of_completeLocal R f p hf s' hs' hp' W' hW' hWim'
        hgt') x' hx' hp W hW hWim hgt

end LocalProperDescent

end SGA.SGA1.ExposeIX
