/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.SteinFactorizationCompletion
import SGA.SGA1.ExposeII.SmoothDescent
import SGA.SGA1.ExposeII.QuasiFinite

/-!
# SGA 1, IX.6.6 over a locally noetherian base

Corollary IX.6.6: let `f : X ⟶ S` be a proper morphism with `S` locally noetherian and
`f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, `X' ⟶ S' ⟶ S` the Stein factorization of `X' ⟶ S`, and
`s' ∈ S'` over `s ∈ S`, with fibre `F'₁` in `X'`. Then `X' ⟶ S' ×_S X` is an isomorphism over an
open neighbourhood `U'` of `s'` étale over `S` iff `X'` is étale over `X` at the points of `F'₁`
and `F'₁` is a geometrically trivial covering of `X_s`.

This file proves the sufficiency, following SGA's reduction to the complete local ring
`𝒪̂_{S,s}`, and hence `SteinFactorizationLocalIsoStatement` (`steinFactorizationLocalIsoStatement`).
With `g : Ŝ = Spec 𝒪̂_{S,s} ⟶ S` (flat, with `κ(ŝ) = κ(s)` at the closed point):

* the base change `X̂' ⟶ X̂ ⟶ Ŝ` satisfies the hypotheses at the unique point `s''` of the Stein
  factorization `N ≅ S' ×_S Sc` ([Stacks, Tag 03GY]) over `s'` and `ŝ` (the fibres over `s` and `ŝ`
  agree), so IX.6.6 over a complete local base gives `Û' ∋ s''` étale over `Ŝ` over which
  `X̂' ⟶ N ×_Ŝ X̂` is an isomorphism;
* `π : S' ⟶ S` is smooth at `s'` because `N ⟶ Sc` is (smoothness at a point descends along flat
  base change, II.4.13), hence étale near `s'` (smooth and finite);
* over a neighbourhood `U₁` of `s'` on which `π` is étale and `X' ⟶ X` is étale, the comparison
  morphism `c` is finite étale; it has one geometric point over each point above `s'`, since it
  becomes an isomorphism after the base change to `Û'`; the number of geometric points is locally
  constant, so `c` is an isomorphism over a smaller neighbourhood.

The main result is `exists_opens_isIso_steinComparisonOver`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty IsLocalRing

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section Auxiliary

/-- A finite morphism is étale over every open of its smooth locus. -/
lemma etale_ι_comp_of_le_smoothLocus {S' S : Scheme.{u}} (π : S' ⟶ S) [IsFinite π]
    [LocallyOfFinitePresentation π] (V : S'.Opens) (hV : V ≤ π.smoothLocus) :
    Etale (V.ι ≫ π) := by
  have hs : (V.ι ≫ π).smoothLocus = ⊤ := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    intro x _
    exact hV x.2
  have : Smooth (V.ι ≫ π) := Scheme.Hom.smoothLocus_eq_top_iff.mp hs
  exact (SGA.SGA1.ExposeII.etale_iff_smooth_and_locallyQuasiFinite _).mpr
    ⟨inferInstance, inferInstance⟩

/-- [Stacks, Tag 03GY] for a morphism `k` equal to the base change `pullback.snd h g`. -/
lemma exists_normalizationIso {X' S Sc : Scheme.{u}} (h : X' ⟶ S) [UniversallyClosed h]
    [QuasiSeparated h] (g : Sc ⟶ S) [Flat g] (k : pullback h g ⟶ Sc) [QuasiCompact k]
    [QuasiSeparated k] (hk : k = pullback.snd h g) :
    ∃ ψ : k.normalization ≅ pullback h.fromNormalization g,
      ψ.hom ≫ pullback.snd _ _ = k.fromNormalization ∧
        k.toNormalization ≫ ψ.hom ≫ pullback.fst _ _ = pullback.fst h g ≫ h.toNormalization := by
  subst hk
  exact ⟨asIso (h.normalizationPullback g), Scheme.Hom.normalizationPullback_snd h g,
    Scheme.Hom.toNormalization_normalizationPullback_fst h g⟩

/-- If `c ≫ e` and `e` are étale, so is `c`. -/
lemma etale_of_etale_comp {X Y Z : Scheme.{u}} (c : X ⟶ Y) (e : Y ⟶ Z) (he : Etale e)
    (hce : Etale (c ≫ e)) : Etale c :=
  Etale.of_comp c e

end Auxiliary

section Shrinking

variable {X X' S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X) [IsProper f]
  [IsProper p]

set_option backward.isDefEq.respectTransparency false in
/-- IX.6.6, sufficiency, the last step of the proof. Let `s' ∈ S'` be a point near which
`π : S' ⟶ S` is étale and over whose fibre `X' ⟶ X` is étale. Suppose that over every
neighbourhood of `s'`, every point of `S' ×_S X` above `s'` lies in the image of a base change of
`c : X' ⟶ S' ×_S X` which is an isomorphism. Then `c` is an isomorphism over a neighbourhood of
`s'` étale over `S`: it is finite étale with one geometric point in each fibre. -/
theorem exists_opens_isIso_steinComparisonOver_of_isIso_baseChange (s' : (p ≫ f).normalization)
    (hπ : ∃ U : (p ≫ f).normalization.Opens, s' ∈ U ∧ Etale (U.ι ≫ (p ≫ f).fromNormalization))
    (hp : ∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (hc : ∀ U₀ : (p ≫ f).normalization.Opens, s' ∈ U₀ →
      ∀ z : (pullback (p ≫ f).fromNormalization f : Scheme.{u}),
        pullback.fst (p ≫ f).fromNormalization f z = s' →
        ∃ (A P : Scheme.{u}) (γ : A ⟶ P) (a : A ⟶ X')
          (m : P ⟶ pullback (p ≫ f).fromNormalization f),
          IsIso γ ∧ IsPullback γ a m (steinComparison f p) ∧ z ∈ Set.range m ∧
            ∀ w, pullback.fst (p ≫ f).fromNormalization f (m w) ∈ U₀) :
    ∃ U' : (p ≫ f).normalization.Opens, s' ∈ U' ∧
      Etale (U'.ι ≫ (p ≫ f).fromNormalization) ∧ IsIso (steinComparisonOver f p U') := by
  have : IsFinite (p ≫ f).fromNormalization :=
    Stacks.SteinFactorization.isFinite_fromNormalization (p ≫ f)
  have : IsProper (p ≫ f).toNormalization :=
    Stacks.SteinFactorization.isProper_toNormalization (p ≫ f)
  -- the open `U₁` over which `π` and `X' ⟶ X` are étale
  let E : X'.Opens := ⨆ V : {V : X'.Opens // Etale (V.ι ≫ p)}, V.1
  have hE : ∀ y, (p ≫ f).toNormalization y = s' → y ∈ E := fun y hy ↦ by
    obtain ⟨V, hyV, hV⟩ := hp y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hyV⟩
  have hcl : IsClosed ((p ≫ f).toNormalization '' (E : Set X')ᶜ) :=
    (p ≫ f).toNormalization.isClosedMap _ E.isOpen.isClosed_compl
  obtain ⟨Uπ, hs'Uπ, hUπ⟩ := hπ
  let U₁ : (p ≫ f).normalization.Opens := Uπ ⊓ ⟨_, hcl.isOpen_compl⟩
  have hs'U₁ : s' ∈ U₁ := ⟨hs'Uπ, fun ⟨y, hy, hys⟩ ↦ hy (hE y hys)⟩
  have hU₁E : ∀ x : X', (p ≫ f).toNormalization x ∈ U₁ → x ∈ E := fun x hx ↦ by
    by_contra hxE
    exact hx.2 ⟨x, hxE, rfl⟩
  have hUét : ∀ U ≤ U₁, Etale (U.ι ≫ (p ≫ f).fromNormalization) := fun U hU ↦ by
    rw [← Scheme.homOfLE_ι _ (hU.trans inf_le_left), Category.assoc]
    infer_instance
  have hcét : ∀ U ≤ U₁, Etale (steinComparisonOver f p U) := by
    intro U hU
    have := hUét U hU
    have : Etale (((p ≫ f).toNormalization ⁻¹ᵁ U).ι ≫ p) :=
      etale_ι_comp_of_le_iSup p _ fun x hx ↦ hU₁E x (hU hx)
    have : Etale (steinComparisonOver f p U ≫
        pullback.snd (U.ι ≫ (p ≫ f).fromNormalization) f) := by
      rw [steinComparisonOver_snd]
      infer_instance
    exact Etale.of_comp _ (pullback.snd (U.ι ≫ (p ≫ f).fromNormalization) f)
  -- the comparison morphism `c` is finite étale over `U₁`
  have hcproper : IsProper (steinComparison f p) := by
    have : IsProper (steinComparison f p ≫ pullback.snd (p ≫ f).fromNormalization f) := by
      rw [steinComparison_snd]
      infer_instance
    exact IsProper.of_comp _ (pullback.snd (p ≫ f).fromNormalization f)
  obtain ⟨V₁, hV₁⟩ : ∃ V : (pullback (p ≫ f).fromNormalization f).Opens,
      V = pullback.fst (p ≫ f).fromNormalization f ⁻¹ᵁ U₁ := ⟨_, rfl⟩
  have hV₁mem : ∀ z, z ∈ V₁ ↔ pullback.fst (p ≫ f).fromNormalization f z ∈ U₁ := fun z ↦ by
    rw [hV₁]
    rfl
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = steinComparison f p ∣_ V₁ := ⟨_, rfl⟩
  have : IsProper c₁ := by
    rw [hc₁]
    exact MorphismProperty.of_isPullback (isPullback_morphismRestrict _ V₁).flip hcproper
  have hV₁ét : Etale (V₁.ι ≫ pullback.snd (p ≫ f).fromNormalization f) := by
    subst hV₁
    exact MorphismProperty.of_isPullback
      ((isPullback_morphismRestrict (pullback.fst _ f) U₁).paste_vert
        (IsPullback.of_hasPullback _ f)) (hUét U₁ le_rfl)
  have : Etale c₁ := by
    have : Etale ((steinComparison f p ⁻¹ᵁ V₁).ι ≫ p) :=
      etale_ι_comp_of_le_iSup p _ fun x hx ↦ hU₁E x (by
        have h₁ := (hV₁mem _).mp hx
        rwa [← Scheme.Hom.comp_apply, steinComparison_fst] at h₁)
    have : Etale (c₁ ≫ V₁.ι ≫ pullback.snd (p ≫ f).fromNormalization f) := by
      rw [hc₁, morphismRestrict_ι_assoc, steinComparison_snd]
      infer_instance
    exact etale_of_etale_comp c₁ _ hV₁ét this
  have : IsFinite c₁ := IsFinite.of_isProper_of_locallyQuasiFinite c₁
  have hfin : ∀ z, (c₁ ⁻¹' {z}).Finite := c₁.finite_preimage_singleton
  -- one geometric point over the points above `s'`
  have hcard : ∀ z : V₁.toScheme, pullback.fst _ f (V₁.ι z) = s' →
      c₁.geometricFiberCard z = 1 := by
    intro z hz
    obtain ⟨A, P, γ, a, m, hγ, Hc, ⟨w, hw⟩, hmU⟩ := hc U₁ hs'U₁ (V₁.ι z) hz
    have hmV : Set.range m ⊆ Set.range V₁.ι := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (hV₁mem _).mpr (hmU w)
    obtain ⟨a', -, Hc₁⟩ := exists_isPullback_morphismRestrict Hc V₁
      (IsOpenImmersion.lift V₁.ι m hmV) (IsOpenImmersion.lift_fac _ _ _)
    rw [← hc₁] at Hc₁
    have hmz : IsOpenImmersion.lift V₁.ι m hmV w = z := V₁.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
      exact hw)
    rw [← hmz, ← Scheme.Hom.geometricFiberCard_of_isPullback c₁ hfin Hc₁.flip w]
    exact Scheme.Hom.geometricFiberCard_eq_one_of_isIso _ w
  -- shrink `U₁` to the locus over which `c` has one geometric point in each fibre
  let B : Set V₁.toScheme := {z | c₁.geometricFiberCard z ≠ 1}
  have hB : IsClosed B :=
    ((Scheme.Hom.isLocallyConstant_geometricFiberCard (f := c₁)).isClopen_fiber
      1).isOpen.isClosed_compl
  let K : Set (pullback (p ≫ f).fromNormalization f : Scheme.{u}) := (V₁.ι '' Bᶜ)ᶜ
  have hK : IsClosed K := (V₁.ι.isOpenEmbedding.isOpenMap _ hB.isOpen_compl).isClosed_compl
  have hKB : ∀ b : V₁.toScheme, b ∈ B → V₁.ι b ∈ K := fun b hb ⟨b', hb', hbe⟩ ↦
    hb' (V₁.ι.isOpenEmbedding.injective hbe ▸ hb)
  have hfK : IsClosed (pullback.fst (p ≫ f).fromNormalization f '' K) :=
    (pullback.fst (p ≫ f).fromNormalization f).isClosedMap _ hK
  let U₂ : (p ≫ f).normalization.Opens := U₁ ⊓ ⟨_, hfK.isOpen_compl⟩
  have hU₂ : U₂ ≤ U₁ := inf_le_left
  have hs'U₂ : s' ∈ U₂ := by
    refine ⟨hs'U₁, ?_⟩
    rintro ⟨z, hzK, hz⟩
    obtain ⟨b, rfl⟩ : z ∈ Set.range V₁.ι := by
      rw [Scheme.Opens.range_ι]
      exact (hV₁mem z).mpr (hz ▸ hs'U₁)
    refine hzK ⟨b, fun hb ↦ hb (hcard b hz), rfl⟩
  refine ⟨U₂, hs'U₂, hUét U₂ hU₂, ?_⟩
  have := hcét U₂ hU₂
  have H₂ := isPullback_steinComparisonOver f p U₂
  set m₂ := pullback.lift (pullback.fst (U₂.ι ≫ (p ≫ f).fromNormalization) f ≫ U₂.ι)
    (pullback.snd (U₂.ι ≫ (p ≫ f).fromNormalization) f)
    (by rw [Category.assoc, pullback.condition]) with hm₂
  have hm₂U : ∀ w, pullback.fst (p ≫ f).fromNormalization f (m₂ w) ∈ U₂ := fun w ↦ by
    rw [← Scheme.Hom.comp_apply, hm₂, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact (pullback.fst (U₂.ι ≫ (p ≫ f).fromNormalization) f w).2
  have hm₂V : Set.range m₂ ⊆ Set.range V₁.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hV₁mem _).mpr (hU₂ (hm₂U w))
  obtain ⟨a₂, -, H₂'⟩ := exists_isPullback_morphismRestrict H₂ V₁
    (IsOpenImmersion.lift V₁.ι m₂ hm₂V) (IsOpenImmersion.lift_fac _ _ _)
  rw [← hc₁] at H₂'
  have hfin₂ : ∀ w, (steinComparisonOver f p U₂ ⁻¹' {w}).Finite := fun w ↦
    Scheme.Hom.finite_preimage_of_isPullback c₁ hfin H₂'.flip w
  have hcard₂ : ∀ w, (steinComparisonOver f p U₂).geometricFiberCard w = 1 := fun w ↦ by
    rw [Scheme.Hom.geometricFiberCard_of_isPullback c₁ hfin H₂'.flip w]
    by_contra hne
    have hw := hKB _ hne
    rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac] at hw
    exact (hm₂U w).2 ⟨_, hw, rfl⟩
  exact Scheme.Hom.isIso_of_forall_geometricFiberCard_eq_one _ hfin₂ hcard₂

end Shrinking

section Core

variable {X X' S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X) [IsProper f]
  [IsProper p]

set_option backward.isDefEq.respectTransparency false in
/-- IX.6.6, sufficiency, the reduction to a complete local base. Let `g : Spec R ⟶ S` be flat,
`R` complete noetherian local, inducing an isomorphism of residue fields at the closed point (for
instance `Spec 𝒪̂_{S,s} ⟶ S`). Under the hypotheses of IX.6.6 at a point `s' ∈ S'` over the image
`s` of the closed point, `π : S' ⟶ S` is étale near `s'` (it is smooth at `s'`, II.4.13), and
every point of `S' ×_S X` above `s'` lies in the image of a base change of
`c : X' ⟶ S' ×_S X` which is an isomorphism (the base change to `Spec R`, restricted to a
neighbourhood of the point over `s'`, by IX.6.6 over a complete local base). -/
theorem exists_etale_and_isIso_baseChange_of_completion (R : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (g : Spec (.of R) ⟶ S) [Flat g] [IsIso (g.residueFieldMap (closedPoint R))]
    (hf : ∀ U : S.Opens, IsIso (f.app U)) (s' : (p ≫ f).normalization) (s : S)
    (hgs : g (closedPoint R) = s) (hs' : (p ≫ f).fromNormalization s' = s)
    (hp : ∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = (p ≫ f).toNormalization ⁻¹' {s'})
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    (∃ U : (p ≫ f).normalization.Opens, s' ∈ U ∧ Etale (U.ι ≫ (p ≫ f).fromNormalization)) ∧
      ∀ U₀ : (p ≫ f).normalization.Opens, s' ∈ U₀ →
      ∀ z : (pullback (p ≫ f).fromNormalization f : Scheme.{u}),
        pullback.fst (p ≫ f).fromNormalization f z = s' →
        ∃ (A P : Scheme.{u}) (γ : A ⟶ P) (a : A ⟶ X')
          (m : P ⟶ pullback (p ≫ f).fromNormalization f),
          IsIso γ ∧ IsPullback γ a m (steinComparison f p) ∧ z ∈ Set.range m ∧
            ∀ w, pullback.fst (p ≫ f).fromNormalization f (m w) ∈ U₀ := by
  subst hgs
  have : IsFinite (p ≫ f).fromNormalization :=
    Stacks.SteinFactorization.isFinite_fromNormalization (p ≫ f)
  have : IsProper (p ≫ f).toNormalization :=
    Stacks.SteinFactorization.isProper_toNormalization (p ≫ f)
  -- the base change `X̂' ⟶ X̂ ⟶ Ŝ`
  obtain ⟨pc, hpcf, hpcq⟩ : ∃ pc : pullback (p ≫ f) g ⟶ pullback f g,
      pc ≫ pullback.snd f g = pullback.snd (p ≫ f) g ∧
        pc ≫ pullback.fst f g = pullback.fst (p ≫ f) g ≫ p :=
    ⟨pullback.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition]), pullback.lift_snd _ _ _,
      pullback.lift_fst _ _ _⟩
  have hXp : IsPullback (pullback.fst (p ≫ f) g) (pc ≫ pullback.snd f g) (p ≫ f) g := by
    rw [hpcf]
    exact IsPullback.of_hasPullback _ _
  have hrp : IsPullback (pullback.fst (p ≫ f) g) pc p (pullback.fst f g) :=
    IsPullback.of_bot hXp hpcq.symm (IsPullback.of_hasPullback f g)
  have : IsProper pc := MorphismProperty.of_isPullback hrp ‹IsProper p›
  have hfc : ∀ U : (Spec (.of R)).Opens, IsIso ((pullback.snd f g).app U) := by
    have hc : IsIso f.c := NatIso.isIso_of_isIso_app _
    have hc' : IsIso (pullback.snd f g).c :=
      Stacks.AlgebraicGeometry.isIso_c_of_isPullback_of_flat (IsPullback.of_hasPullback f g) hc
    exact fun U ↦ inferInstanceAs (IsIso ((pullback.snd f g).c.app _))
  -- the Stein factorization of the base change is the base change of `S'` ([Stacks, 03GY])
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_normalizationIso (p ≫ f) g (pc ≫ pullback.snd f g) hpcf
  have hSig₀ : IsPullback ((((pc ≫ pullback.snd f g).toNormalization ≫ ψ.hom) ≫
      pullback.snd (p ≫ f).fromNormalization g)) (pullback.fst (p ≫ f) g) g
      ((p ≫ f).toNormalization ≫ (p ≫ f).fromNormalization) := by
    rw [Category.assoc, hψ₁, Scheme.Hom.toNormalization_fromNormalization,
      Scheme.Hom.toNormalization_fromNormalization, hpcf]
    exact (IsPullback.of_hasPullback (p ≫ f) g).flip
  have hSig : IsPullback ((pc ≫ pullback.snd f g).toNormalization ≫ ψ.hom)
      (pullback.fst (p ≫ f) g) (pullback.fst (p ≫ f).fromNormalization g)
      (p ≫ f).toNormalization :=
    IsPullback.of_right hSig₀ (by rw [Category.assoc, hψ₂])
      (IsPullback.of_hasPullback (p ≫ f).fromNormalization g).flip
  have hψsq : IsPullback ψ.hom (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g)
      (pullback.fst (p ≫ f).fromNormalization g) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have T2 : IsPullback (pc ≫ pullback.snd f g).toNormalization (pullback.fst (p ≫ f) g)
      (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) (p ≫ f).toNormalization :=
    IsPullback.of_right (by rw [Category.comp_id]; exact hSig) (by rw [hψ₂]) hψsq
  -- the point `s''` of `N` over `s'` and `ŝ`
  have hSigSq := IsPullback.of_hasPullback (p ≫ f).fromNormalization g
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_eq_of_isPullback_of_isIso_residueFieldMap hSigSq (closedPoint R)
    s' hs'
  set s'' := ψ.inv σ with hs''def
  have hψσ : ψ.hom s'' = σ := by
    rw [hs''def, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  have hs''π : (pc ≫ pullback.snd f g).fromNormalization s'' = closedPoint R := by
    rw [← hψ₁, Scheme.Hom.comp_apply, hψσ, hσ₁]
  have hs''ν : (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) s'' = s' := by
    rw [Scheme.Hom.comp_apply, hψσ, hσ₂]
  have huniq : ∀ n : (pc ≫ pullback.snd f g).normalization,
      (pc ≫ pullback.snd f g).fromNormalization n = closedPoint R →
        (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) n = s' → n = s'' := by
    intro n hn₁ hn₂
    have h₁ : pullback.snd (p ≫ f).fromNormalization g (ψ.hom n) = closedPoint R := by
      rw [← Scheme.Hom.comp_apply, hψ₁, hn₁]
    have h₂ := eq_of_isPullback_of_isIso_residueFieldMap hSigSq (closedPoint R) h₁ hσ₁
      (by rw [← Scheme.Hom.comp_apply, hn₂, hσ₂])
    rw [hs''def, ← h₂, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  -- the hypotheses over `Ŝ`: étaleness
  have hpc : ∀ y : (pullback (p ≫ f) g : Scheme.{u}),
      (pc ≫ pullback.snd f g).toNormalization y = s'' →
      ∃ V : (pullback (p ≫ f) g).Opens, y ∈ V ∧ Etale (V.ι ≫ pc) := by
    intro y hy
    have hy' : (p ≫ f).toNormalization (pullback.fst (p ≫ f) g y) = s' := by
      rw [← Scheme.Hom.comp_apply, ← T2.w, Scheme.Hom.comp_apply, hy, hs''ν]
    obtain ⟨V, hyV, hV⟩ := hp _ hy'
    refine ⟨pullback.fst (p ≫ f) g ⁻¹ᵁ V, hyV, ?_⟩
    exact MorphismProperty.of_isPullback ((isPullback_morphismRestrict _ V).paste_vert hrp) hV
  -- the hypotheses over `Ŝ`: the closed fibre
  have hX := IsPullback.of_hasPullback f g
  have : IsIso (fiberBaseChange hX (closedPoint R)) := isIso_fiberBaseChange hX _
  have : IsIso (fiberBaseChange hXp (closedPoint R)) := isIso_fiberBaseChange hXp _
  have e₁ : ∀ {A B T : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ T) (t : T),
      fiberMap a b t ≫ b.fiberι t = (a ≫ b).fiberι t ≫ a := fun _ _ _ ↦ pullback.lift_fst _ _ _
  have e₂ : ∀ {A B T : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ T) (t : T),
      fiberMap a b t ≫ b.fiberToSpecResidueField t = (a ≫ b).fiberToSpecResidueField t :=
    fun _ _ _ ↦ (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hcomm : fiberBaseChange hXp (closedPoint R) ≫ fiberMap p f (g (closedPoint R)) =
      fiberMap pc (pullback.snd f g) (closedPoint R) ≫ fiberBaseChange hX (closedPoint R) := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ f.fiberι _ = (_ ≫ _) ≫ f.fiberι _
      rw [Category.assoc, e₁, fiberBaseChange_fiberι_assoc, Category.assoc,
        fiberBaseChange_fiberι, reassoc_of% e₁, hpcq]
    · change (_ ≫ _) ≫ f.fiberToSpecResidueField _ = (_ ≫ _) ≫ f.fiberToSpecResidueField _
      rw [Category.assoc, e₂, fiberBaseChange_fiberToSpecResidueField, Category.assoc,
        fiberBaseChange_fiberToSpecResidueField, reassoc_of% e₂]
  set W' := fiberBaseChange hXp (closedPoint R) ⁻¹ᵁ W with hW'def
  have : IsIso (fiberBaseChange hXp (closedPoint R) ∣_ W) := inferInstance
  have hsqW : IsPullback (fiberBaseChange hXp (closedPoint R) ∣_ W)
      (W'.ι ≫ fiberMap pc (pullback.snd f g) (closedPoint R))
      (W.ι ≫ fiberMap p f (g (closedPoint R))) (fiberBaseChange hX (closedPoint R)) :=
    IsPullback.of_horiz_isIso ⟨by rw [morphismRestrict_ι_assoc, hcomm, Category.assoc]⟩
  have hW' : FEt (W'.ι ≫ fiberMap pc (pullback.snd f g) (closedPoint R)) :=
    MorphismProperty.of_isPullback hsqW hW
  have hgt' : IsGeometricallyTrivial ((pullback.snd f g).fiberToSpecResidueField (closedPoint R))
      (MorphismProperty.Over.mk ⊤ (W'.ι ≫ fiberMap pc (pullback.snd f g) (closedPoint R))
        hW') :=
    isGeometricallyTrivial_of_isPullback (fiberBaseChange_fiberToSpecResidueField hX _) hgt
      (Ŷ := MorphismProperty.Over.mk ⊤ _ hW') hsqW
  have hkey : ∀ z, (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g)
      ((pc ≫ pullback.snd f g).toNormalization ((pc ≫ pullback.snd f g).fiberι _ z)) =
        (p ≫ f).toNormalization ((p ≫ f).fiberι _ (fiberBaseChange hXp (closedPoint R) z)) := by
    intro z
    simp only [← Scheme.Hom.comp_apply, Category.assoc]
    rw [T2.w, fiberBaseChange_fiberι_assoc]
  have hWim' : (pc ≫ pullback.snd f g).fiberι (closedPoint R) '' W' =
      (pc ≫ pullback.snd f g).toNormalization ⁻¹' {s''} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      apply huniq
      · have hz' := Set.mem_range_self (f := (pc ≫ pullback.snd f g).fiberι (closedPoint R)) z
        rw [Scheme.Hom.range_fiberι] at hz'
        rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
        exact hz'
      · rw [hkey]
        have hmem : (p ≫ f).fiberι _ (fiberBaseChange hXp (closedPoint R) z) ∈
            (p ≫ f).fiberι _ '' W := ⟨_, hz, rfl⟩
        rw [hWim] at hmem
        exact hmem
    · intro hy
      have hy' : (pc ≫ pullback.snd f g).toNormalization y = s'' := hy
      have hys : (pc ≫ pullback.snd f g) y = closedPoint R := by
        rw [← Scheme.Hom.toNormalization_fromNormalization (pc ≫ pullback.snd f g),
          Scheme.Hom.comp_apply, hy', hs''π]
      obtain ⟨z, rfl⟩ : y ∈ Set.range ((pc ≫ pullback.snd f g).fiberι (closedPoint R)) := by
        rw [Scheme.Hom.range_fiberι]
        exact hys
      refine ⟨z, ?_, rfl⟩
      have hmem : (p ≫ f).fiberι _ (fiberBaseChange hXp (closedPoint R) z) ∈
          (p ≫ f).toNormalization ⁻¹' {s'} := by
        change (p ≫ f).toNormalization _ = s'
        rw [← hkey, hy', hs''ν]
      rw [← hWim] at hmem
      obtain ⟨w, hw, hwe⟩ := hmem
      have := ((p ≫ f).fiberι (g (closedPoint R))).isEmbedding.injective hwe
      change fiberBaseChange hXp (closedPoint R) z ∈ W
      rw [← this]
      exact hw
  -- IX.6.6 over `Ŝ`
  obtain ⟨Uc, hsUc, hUcét, hĉ⟩ := exists_opens_isIso_steinComparisonOver_of_completeLocal R
    (pullback.snd f g) pc hfc s'' hs''π hpc W' hW' hWim' hgt'
  -- `π` is smooth at `s'` (II.4.13), hence étale near `s'`
  have : IsFinite (pc ≫ pullback.snd f g).fromNormalization :=
    Stacks.SteinFactorization.isFinite_fromNormalization _
  have hsmc : s'' ∈ (pc ≫ pullback.snd f g).fromNormalization.smoothLocus := by
    have htop : (Uc.ι ≫ (pc ≫ pullback.snd f g).fromNormalization).smoothLocus = ⊤ :=
      Scheme.Hom.smoothLocus_eq_top _
    have hmem : (⟨s'', hsUc⟩ : Uc.toScheme) ∈
        Uc.ι ⁻¹ᵁ (pc ≫ pullback.snd f g).fromNormalization.smoothLocus := by
      rw [Scheme.Hom.preimage_smoothLocus_eq, htop]
      trivial
    exact hmem
  have hsmSig : ψ.hom s'' ∈ (pullback.snd (p ≫ f).fromNormalization g).smoothLocus :=
    (SGA.SGA1.ExposeII.mem_smoothLocus_iff_of_isOpenImmersion _ _ ψ.hom (𝟙 _)
      (by rw [Category.comp_id, hψ₁]) s'').mp hsmc
  have hsm : s' ∈ (p ≫ f).fromNormalization.smoothLocus := by
    have := SGA.SGA1.ExposeII.mem_smoothLocus_of_isPullback_of_flat hSigSq.flip hsmSig
    rwa [hψσ, hσ₂] at this
  refine ⟨⟨_, hsm, etale_ι_comp_of_le_smoothLocus _ _ le_rfl⟩, fun U₀ hs'U₀ z hz ↦ ?_⟩
  obtain ⟨Ũ, hŨ⟩ : ∃ U : (pc ≫ pullback.snd f g).normalization.Opens,
      U = Uc ⊓ (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) ⁻¹ᵁ U₀ := ⟨_, rfl⟩
  have hsŨ : s'' ∈ Ũ := by
    rw [hŨ]
    refine ⟨hsUc, ?_⟩
    change (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) s'' ∈ U₀
    rw [hs''ν]
    exact hs'U₀
  have : IsIso (steinComparisonOver (pullback.snd f g) pc Ũ) :=
    isIso_steinComparisonOver_of_le _ _ (hŨ ▸ inf_le_left)
  have hπν : (pc ≫ pullback.snd f g).fromNormalization ≫ g =
      (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) ≫ (p ≫ f).fromNormalization := by
    rw [← hψ₁, Category.assoc, Category.assoc, pullback.condition]
  have hPc : IsPullback (pullback.fst (Ũ.ι ≫ (pc ≫ pullback.snd f g).fromNormalization)
      (pullback.snd f g)) (pullback.snd (Ũ.ι ≫ (pc ≫ pullback.snd f g).fromNormalization)
        (pullback.snd f g) ≫ pullback.fst f g)
      ((Ũ.ι ≫ ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) ≫ (p ≫ f).fromNormalization)
      f := by
    have := (IsPullback.of_hasPullback (Ũ.ι ≫ (pc ≫ pullback.snd f g).fromNormalization)
      (pullback.snd f g)).paste_vert (IsPullback.of_hasPullback f g).flip
    rwa [Category.assoc, hπν, ← Category.assoc] at this
  have hAc : IsPullback ((pc ≫ pullback.snd f g).toNormalization ∣_ Ũ)
      (((pc ≫ pullback.snd f g).toNormalization ⁻¹ᵁ Ũ).ι ≫ pullback.fst (p ≫ f) g)
      (Ũ.ι ≫ ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) (p ≫ f).toNormalization :=
    (isPullback_morphismRestrict _ Ũ).paste_vert T2
  obtain ⟨m, hm₁, Hc, hD⟩ : ∃ m, m ≫ pullback.fst (p ≫ f).fromNormalization f =
      pullback.fst (Ũ.ι ≫ (pc ≫ pullback.snd f g).fromNormalization) (pullback.snd f g) ≫
        Ũ.ι ≫ ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g ∧
      IsPullback (steinComparisonOver (pullback.snd f g) pc Ũ)
        (((pc ≫ pullback.snd f g).toNormalization ⁻¹ᵁ Ũ).ι ≫ pullback.fst (p ≫ f) g) m
        (steinComparison f p) ∧
      IsPullback m (pullback.fst (Ũ.ι ≫ (pc ≫ pullback.snd f g).fromNormalization)
        (pullback.snd f g)) (pullback.fst (p ≫ f).fromNormalization f)
        (Ũ.ι ≫ ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) :=
    ⟨_, pullback.lift_fst _ _ _, isPullback_steinComparison f p _ _ _ hAc _ _ hPc _
      (steinComparisonOver_fst _ _ _)
      (by rw [steinComparisonOver_snd_assoc, hpcq, Category.assoc]),
      isPullback_pullbackLift _ f _ _ _ hPc⟩
  obtain ⟨w, hw₁, -⟩ := Scheme.exists_preimage_of_isPullback hD z ⟨s'', hsŨ⟩
    (by rw [hz]; exact hs''ν.symm)
  refine ⟨_, _, _, _, m, inferInstance, Hc, ⟨w, hw₁⟩, fun w ↦ ?_⟩
  rw [← Scheme.Hom.comp_apply, hm₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  have hle : Ũ ≤ (ψ.hom ≫ pullback.fst (p ≫ f).fromNormalization g) ⁻¹ᵁ U₀ :=
    hŨ ▸ inf_le_right
  exact hle (pullback.fst (Ũ.ι ≫ (pc ≫ pullback.snd f g).fromNormalization)
    (pullback.snd f g) w).2

end Core

section Main

variable {X X' S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S) (p : X' ⟶ X) [IsProper f]
  [IsProper p]

/-- **IX.6.6, sufficiency.** Let `f : X ⟶ S` be proper with `S` locally noetherian and
`f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, `X' ⟶ S' ⟶ S` the Stein factorization of `X' ⟶ S`, and
`s'` a point of `S'` over `s ∈ S`. If `X'` is étale over `X` at the points of the fibre `F'₁` of
`X' ⟶ S'` at `s'`, and `F'₁` is a geometrically trivial covering of `X_s` (given by an open `W` of
the fibre `X'_s`), then `X' ⟶ S' ×_S X` is an isomorphism over an open neighbourhood of `s'` étale
over `S`. -/
theorem exists_opens_isIso_steinComparisonOver (hf : ∀ U : S.Opens, IsIso (f.app U))
    (s' : (p ≫ f).normalization)
    (hp : ∀ y : X', (p ≫ f).toNormalization y = s' → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber ((p ≫ f).fromNormalization s')).Opens)
    (hW : FEt (W.ι ≫ fiberMap p f ((p ≫ f).fromNormalization s')))
    (hWim : (p ≫ f).fiberι ((p ≫ f).fromNormalization s') '' W =
      (p ≫ f).toNormalization ⁻¹' {s'})
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField ((p ≫ f).fromNormalization s'))
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f ((p ≫ f).fromNormalization s')) hW)) :
    ∃ U' : (p ≫ f).normalization.Opens, s' ∈ U' ∧
      Etale (U'.ι ≫ (p ≫ f).fromNormalization) ∧ IsIso (steinComparisonOver f p U') := by
  have := isIso_residueFieldMap_fromSpecCompletedStalk (S := S) ((p ≫ f).fromNormalization s')
  have := (flat_and_surjective_specMap_completion (S := S) ((p ≫ f).fromNormalization s')).1
  have : Flat (fromSpecCompletedStalk S ((p ≫ f).fromNormalization s')) := by
    unfold fromSpecCompletedStalk
    infer_instance
  obtain ⟨hπ, hc⟩ := exists_etale_and_isIso_baseChange_of_completion f p _
    (fromSpecCompletedStalk S ((p ≫ f).fromNormalization s')) hf s' _
    (fromSpecCompletedStalk_closedPoint _) rfl hp W hW hWim hgt
  exact exists_opens_isIso_steinComparisonOver_of_isIso_baseChange f p s' hπ hp hc

/-- **IX.6.6** (`SteinFactorizationLocalIsoStatement`): for `f : X ⟶ S` proper with `S` locally
noetherian and `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper and `s'` a point of the Stein factorization
`S'` of `X' ⟶ S`, `X' ⟶ S' ×_S X` is an isomorphism over an open neighbourhood of `s'` étale over
`S` iff `X'` is étale over `X` along the fibre `F'₁` of `X' ⟶ S'` at `s'` and `F'₁` is a
geometrically trivial covering of `X_s`. -/
theorem steinFactorizationLocalIsoStatement : SteinFactorizationLocalIsoStatement.{u} :=
  steinFactorizationLocalIsoStatement_of_sufficiency
    fun _ _ _ _ f p _ _ hf s' hp W hW hWim hgt ↦
      exists_opens_isIso_steinComparisonOver f p hf s' hp W hW hWim hgt

end Main

end SGA.SGA1.ExposeIX
