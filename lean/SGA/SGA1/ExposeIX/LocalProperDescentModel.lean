/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/Descent/FrobeniusDescentStein.lean
-- They were changed for this repository.
import SGA.SGA1.ExposeIX.LocalProperDescentNoetherian
import SGA.SGA1.ExposeIX.ProperDescentGeneralAct
import SGA.Foundations.Limits.FibrePropertiesDescent

/-!
# SGA 1, IX.6.5: descent from a noetherian model

Let `f : X ⟶ S` be proper with geometrically connected fibres, `p : X' ⟶ X` proper, `s ∈ S`,
`F = (p ≫ f)⁻¹{s}` and `F'₁ ⊆ F` the connected component of a point `x'`. This file proves the
sufficiency in IX.6.5 over an arbitrary base `S`, given a *noetherian model*
(`LocalProperModel`): a locally noetherian `S₂`, `π : S ⟶ S₂`, proper `f₂ : X₂ ⟶ S₂` and
`p₂ : X'₂ ⟶ X₂` with `X = X₂ ×_{S₂} S`, `X' = X'₂ ×_{X₂} X`, and opens `V₂`, `V'₂` of `X'₂` with
`V₂ ⟶ X₂` étale whose inverse images meet `F` in `F'₁` and in `F \ F'₁`
(`LocalProperModel.exists_iso_pullback`). The existence of such a model, by EGA IV 8, is
`SGA.SGA1.ExposeIX.LocalProperDescentLimit`.

The point of `V'₂` is that the image `D` of `F'₁` in the fibre `F₂` of the model at `t₀ = π s`
is then open and closed in `F₂`, hence the connected component of the image of `x'`; a connected
component of `F` need not otherwise stay a component of the model fibre. The proof:

* `W₂ = V₂ ∩ X'₂,t₀` is finite étale over `X₂,t₀` (`LocalProperModel.fEt_fiber`), and
  geometrically trivial by descent along `κ(t₀) ⟶ κ(s)`
  (`LocalProperModel.isGeometricallyTrivial_fiber`, by `mem_essImage_of_isPullback_of_fpqc`);
* with the Stein factorization `X₂ ⟶ T₂ ⟶ S₂`, the base change `T_S = T₂ ×_{S₂} S ⟶ S` is finite,
  surjective and universally injective, because `X ⟶ T_S` is surjective and `f` has geometrically
  connected fibres (`universallyInjective_of_surjective_of_geometricallyConnected`, the argument of
  [Stacks, Tag 0EXH]); so `T₂` has a single point `t` over `t₀`;
* IX.6.6 over `T₂` at `t` (`exists_iso_pullback_toNormalization_of_injective`) gives an open
  `U₂ ⊇ D` and `U₂ ≅ T'₂ ×_{T₂} X₂` with `T'₂` étale over `T₂`; after base change to `S`, IX.4.10
  for `T_S ⟶ S` (`essSurj_pullback_etale_of_isFinite`) brings `T'₂ ×_{T₂} T_S` down to `S`.

No geometric connectedness of the fibres of `f₂` (EGA IV 9.7.7) is needed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section UniversallyInjective

set_option backward.isDefEq.respectTransparency false in
/-- Let `f = f' ≫ π : X ⟶ T ⟶ Y` with `π` finite, `f'` surjective and `f` with geometrically
connected fibres. Then `π` is universally injective: two `K`-points of `T` over the same `K`-point
`c` of `Y` are sections of `T ×_Y Spec K`, a finite `K`-scheme which is connected (the image of the
connected `X ×_Y Spec K`), hence has a single point. This is the argument of [Stacks, Tag 0EXH]
(`AlgebraicGeometry.universallyInjective_fromNormalization`), which does not use noetherianity. -/
theorem universallyInjective_of_surjective_of_geometricallyConnected {X T Y : Scheme.{u}}
    (f' : X ⟶ T) (π : T ⟶ Y) (f : X ⟶ Y) (hff : f' ≫ π = f) [IsFinite π] [Surjective f']
    [GeometricallyConnected f] : UniversallyInjective π := by
  refine ((tfae_universallyInjective π).out 1 2).mpr ?_
  intro K _ a b hab
  let c := a ≫ π
  let Z := pullback π c
  -- `Z = T ×_Y Spec K` is discrete
  have : IsAffine Z := isAffine_of_isAffineHom (pullback.snd π c)
  let φK : K →+* Γ(Z, ⊤) := (pullback.snd π c).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have hφK : φK.Finite := (pullback.snd π c).finite_appTop.comp (RingHom.Finite.of_surjective _
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective)
  let _ : Algebra K Γ(Z, ⊤) := φK.toAlgebra
  have : Module.Finite K Γ(Z, ⊤) := hφK
  have : IsArtinianRing Γ(Z, ⊤) := IsArtinianRing.of_finite K Γ(Z, ⊤)
  have : DiscreteTopology (Spec Γ(Z, ⊤)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum _))
  have : DiscreteTopology Z := Z.isoSpec.hom.homeomorph.symm.discreteTopology
  -- `Z` is connected, the image of the connected `X ×_Y Spec K`
  have : ConnectedSpace ↑(pullback f c : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) c (pullback.fst f c)
      (pullback.snd f c) (IsPullback.of_hasPullback f c)
  let h : pullback f c ⟶ Z := pullback.lift (pullback.fst f c ≫ f') (pullback.snd f c)
    (by rw [Category.assoc, hff, pullback.condition])
  have hsq : IsPullback (pullback.fst f c) h f' (pullback.fst π c) := by
    refine IsPullback.of_bot (h₃₁ := c) (v₂₁ := pullback.snd π c) (v₂₂ := π) ?_ ?_
      (IsPullback.of_hasPullback π c)
    · have e1 : h ≫ pullback.snd π c = pullback.snd f c := pullback.lift_snd _ _ _
      rw [e1, hff]
      exact IsPullback.of_hasPullback f c
    · exact (pullback.lift_fst _ _ _).symm
  have : Surjective h := MorphismProperty.of_isPullback (P := @Surjective) hsq ‹_›
  have : ConnectedSpace Z := h.surjective.connectedSpace h.continuous
  have : Subsingleton Z := Set.subsingleton_univ_iff.mp isPreconnected_univ.subsingleton
  -- the two sections agree
  let σa : Spec (.of K) ⟶ Z := pullback.lift a (𝟙 _) (by simp [c])
  let σb : Spec (.of K) ⟶ Z := pullback.lift b (𝟙 _) (by simp [c, hab])
  have hσ := eq_of_comp_eq_id_of_subsingleton (pullback.snd π c) σa σb
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
  have ha : σa ≫ pullback.fst π c = a := pullback.lift_fst _ _ _
  have hb : σb ≫ pullback.fst π c = b := pullback.lift_fst _ _ _
  rw [← ha, ← hb, hσ]

end UniversallyInjective

section Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- Let `g : α → β` be continuous, `F ⊆ α` with image `F₂`, `C` the connected component of a point
`x` in `F`, and `V`, `V'` open subsets of `β` such that a point `y ∈ F` lies in `C` iff `g y ∈ V`,
and outside `C` iff `g y ∈ V'`. Then `g '' C = V ∩ F₂`, and this is the connected component of
`g x` in `F₂`. -/
lemma image_connectedComponentIn_eq_of_forall_mem_iff {g : α → β} (hg : Continuous g) {F : Set α}
    {F₂ : Set β} (hF : g '' F = F₂) {x : α} (hx : x ∈ F) {V V' : Set β} (hV : IsOpen V)
    (hV' : IsOpen V') (h₁ : ∀ y ∈ F, g y ∈ V ↔ y ∈ connectedComponentIn F x)
    (h₂ : ∀ y ∈ F, g y ∈ V' ↔ y ∉ connectedComponentIn F x) :
    g '' connectedComponentIn F x = V ∩ F₂ ∧ connectedComponentIn F₂ (g x) = V ∩ F₂ := by
  have hCF : connectedComponentIn F x ⊆ F := connectedComponentIn_subset F x
  have himg : g '' connectedComponentIn F x = V ∩ F₂ := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(h₁ y (hCF hy)).mpr hy, hF ▸ Set.mem_image_of_mem g (hCF hy)⟩
    · rintro ⟨hzV, hzF⟩
      rw [← hF] at hzF
      obtain ⟨y, hy, rfl⟩ := hzF
      exact ⟨y, (h₁ y hy).mp hzV, rfl⟩
  have hxF₂ : g x ∈ F₂ := hF ▸ Set.mem_image_of_mem g hx
  refine ⟨himg, subset_antisymm (fun z hz ↦ ?_) ?_⟩
  · have hK : IsPreconnected (connectedComponentIn F₂ (g x)) := isPreconnected_connectedComponentIn
    have hKF : connectedComponentIn F₂ (g x) ⊆ F₂ := connectedComponentIn_subset _ _
    have hcov : connectedComponentIn F₂ (g x) ⊆ V ∪ V' := fun w hw ↦ by
      have hw' := hKF hw
      rw [← hF] at hw'
      obtain ⟨y, hy, rfl⟩ := hw'
      by_cases hyC : y ∈ connectedComponentIn F x
      · exact Or.inl ((h₁ y hy).mpr hyC)
      · exact Or.inr ((h₂ y hy).mpr hyC)
    have hdisj : ¬ (connectedComponentIn F₂ (g x) ∩ V').Nonempty := by
      intro hne
      obtain ⟨w, hwK, hwV, hwV'⟩ := hK V V' hV hV' hcov
        ⟨g x, mem_connectedComponentIn hxF₂, (h₁ x hx).mpr (mem_connectedComponentIn hx)⟩ hne
      have hw' := hKF hwK
      rw [← hF] at hw'
      obtain ⟨y, hy, rfl⟩ := hw'
      exact (h₂ y hy).mp hwV' ((h₁ y hy).mp hwV)
    refine ⟨?_, hKF hz⟩
    rcases hcov hz with h | h
    · exact h
    · exact (hdisj ⟨z, hz, h⟩).elim
  · rw [← himg]
    exact (isPreconnected_connectedComponentIn.image g hg.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem g (mem_connectedComponentIn hx)) (himg ▸ Set.inter_subset_right)

end Topology

section Points

/-- For a cartesian square `P = A ×_Z B`, the image in `A` of the fibre of `P ⟶ B` over `y` is the
fibre of `A ⟶ Z` over the image of `y`. -/
lemma image_preimage_singleton_of_isPullback {P A B Z : Scheme.{u}} {fst : P ⟶ A} {snd : P ⟶ B}
    {a : A ⟶ Z} {b : B ⟶ Z} (h : IsPullback fst snd a b) (y : B) :
    fst '' (snd ⁻¹' {y}) = a ⁻¹' {b y} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change a (fst w) = b y
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
    exact congrArg b hw
  · intro hz
    obtain ⟨w, h₁, h₂⟩ := Scheme.exists_preimage_of_isPullback h z y hz
    exact ⟨w, h₂, h₁⟩

/-- The morphism of fibres `X'_s ⟶ X_s` composed with `X_s ⟶ X` is `X'_s ⟶ X' ⟶ X`. -/
@[reassoc]
lemma fiberMap_comp_fiberι {X' X S : Scheme.{u}} (p : X' ⟶ X) (f : X ⟶ S) (s : S) :
    fiberMap p f s ≫ f.fiberι s = (p ≫ f).fiberι s ≫ p :=
  pullback.lift_fst _ _ _

/-- The morphism of fibres `X'_s ⟶ X_s` lies over `Spec κ(s)`. -/
@[reassoc]
lemma fiberMap_comp_fiberToSpecResidueField {X' X S : Scheme.{u}} (p : X' ⟶ X) (f : X ⟶ S)
    (s : S) : fiberMap p f s ≫ f.fiberToSpecResidueField s = (p ≫ f).fiberToSpecResidueField s :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- For a cartesian square `P = A ×_Z B` and `y ∈ B`, the morphism from the fibre of `P ⟶ B` at
`y` to the fibre of `A ⟶ Z` at the image of `y` (a base change of `Spec κ(y) ⟶ Spec κ(b y)`,
`isPullback_fiberPullbackMap`). -/
noncomputable def fiberPullbackMap {P A B Z : Scheme.{u}} {fst : P ⟶ A} {snd : P ⟶ B}
    {a : A ⟶ Z} {b : B ⟶ Z} (h : IsPullback fst snd a b) (y : B) :
    snd.fiber y ⟶ a.fiber (b y) :=
  pullback.map _ _ _ _ fst (Spec.map (b.residueFieldMap y)) b h.w.symm (by simp)

@[reassoc (attr := simp)]
lemma fiberPullbackMap_fiberι {P A B Z : Scheme.{u}} {fst : P ⟶ A} {snd : P ⟶ B}
    {a : A ⟶ Z} {b : B ⟶ Z} (h : IsPullback fst snd a b) (y : B) :
    fiberPullbackMap h y ≫ a.fiberι (b y) = snd.fiberι y ≫ fst :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberPullbackMap_fiberToSpecResidueField {P A B Z : Scheme.{u}} {fst : P ⟶ A}
    {snd : P ⟶ B} {a : A ⟶ Z} {b : B ⟶ Z} (h : IsPullback fst snd a b) (y : B) :
    fiberPullbackMap h y ≫ a.fiberToSpecResidueField (b y) =
      snd.fiberToSpecResidueField y ≫ Spec.map (b.residueFieldMap y) :=
  pullback.lift_snd _ _ _

/-- The fibre of `P = A ×_Z B ⟶ B` at `y` is the base change of the fibre of `A ⟶ Z` at `b y`
along `Spec κ(y) ⟶ Spec κ(b y)`. -/
lemma isPullback_fiberPullbackMap {P A B Z : Scheme.{u}} {fst : P ⟶ A} {snd : P ⟶ B}
    {a : A ⟶ Z} {b : B ⟶ Z} (h : IsPullback fst snd a b) (y : B) :
    IsPullback (fiberPullbackMap h y) (snd.fiberToSpecResidueField y)
      (a.fiberToSpecResidueField (b y)) (Spec.map (b.residueFieldMap y)) :=
  isPullback_fiberToSpecResidueField_of_isPullback h y

end Points

section Stein

variable {X X' S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- IX.6.6 for the first factor `f' : X ⟶ T` of the Stein factorization `X ⟶ T ⟶ S` of `f`, at a
point `t₀ ∈ T` which is the only point of `T` over its image `s₀ ∈ S`, with the hypotheses of
IX.6.5 at `s₀`: let `S` be locally noetherian, `f` and `p : X' ⟶ X` proper, `x'` a point of `X'`
over `t₀`. If `X'` is étale over `X` at the points of the connected component `F'₁` of `x'` in the
fibre `X'_{s₀}`, and `F'₁` is a geometrically trivial covering of `X_{s₀}`, then there are an open
neighbourhood `X'₁` of `F'₁`, an étale `T`-scheme `T'₁` and an `X`-isomorphism
`X'₁ ≅ T'₁ ×_T X`. (The fibres of `X'` over `s₀` and over `t₀` have the same points; this is the
part of the proof of `exists_iso_pullback_of_universallyInjective_fromNormalization` before
IX.4.10.) -/
theorem exists_iso_pullback_toNormalization_of_injective [IsLocallyNoetherian S] (f : X ⟶ S)
    (p : X' ⟶ X) [IsProper f] [IsProper p] (t₀ : f.normalization)
    (hτ : ∀ t, f.fromNormalization t = f.fromNormalization t₀ → t = t₀) (x' : X')
    (hx' : (p ≫ f.toNormalization) x' = t₀)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {f.fromNormalization t₀}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber (f.fromNormalization t₀)).Opens)
    (hW : FEt (W.ι ≫ fiberMap p f (f.fromNormalization t₀)))
    (hWim : (p ≫ f).fiberι (f.fromNormalization t₀) '' W =
      connectedComponentIn ((p ≫ f) ⁻¹' {f.fromNormalization t₀}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField (f.fromNormalization t₀))
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f (f.fromNormalization t₀)) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ f.normalization)
      (e : (U : Scheme.{u}) ≅ pullback t f.toNormalization),
      connectedComponentIn ((p ≫ f) ⁻¹' {f.fromNormalization t₀}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f.toNormalization = U.ι ≫ p := by
  have hff : f.toNormalization ≫ f.fromNormalization = f :=
    Scheme.Hom.toNormalization_fromNormalization f
  have : IsFinite f.fromNormalization := Stacks.SteinFactorization.isFinite_fromNormalization f
  have : IsProper f.toNormalization := Stacks.SteinFactorization.isProper_toNormalization f
  have : IsLocallyNoetherian f.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization
  have hc : IsIso f.toNormalization.c := Stacks.SteinFactorization.isIso_c_toNormalization f
  have hf' : ∀ U : f.normalization.Opens, IsIso (f.toNormalization.app U) := fun U ↦
    inferInstanceAs (IsIso (f.toNormalization.c.app _))
  -- the fibres of `X'` over `s₀` and over `t₀` have the same points
  have hset : (p ≫ f) ⁻¹' {f.fromNormalization t₀} = (p ≫ f.toNormalization) ⁻¹' {t₀} := by
    ext y
    change (p ≫ f) y = _ ↔ (p ≫ f.toNormalization) y = _
    have h₁ : (p ≫ f) y = f.fromNormalization ((p ≫ f.toNormalization) y) := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply f.toNormalization,
        hff]
    rw [h₁]
    exact ⟨hτ _, fun h ↦ h ▸ rfl⟩
  have hcomp : connectedComponentIn ((p ≫ f) ⁻¹' {f.fromNormalization t₀}) x' =
      connectedComponentIn ((p ≫ f.toNormalization) ⁻¹' {t₀}) x' := by
    rw [hset]
  -- the hypotheses over `T`
  have hsq := isPullback_fiberChange f.toNormalization f.fromNormalization f hff p t₀
  set ψ := fiberChange (p ≫ f.toNormalization) f.fromNormalization (p ≫ f)
    (by rw [Category.assoc, hff]) t₀ with hψ
  set W₀ := ψ ⁻¹ᵁ W with hW₀
  have hsqW : IsPullback (ψ ∣_ W) (W₀.ι ≫ fiberMap p f.toNormalization t₀)
      (W.ι ≫ fiberMap p f (f.fromNormalization t₀)) (fiberChange f.toNormalization
        f.fromNormalization f hff t₀) :=
    (isPullback_morphismRestrict ψ W).paste_vert hsq
  have hW' : FEt (W₀.ι ≫ fiberMap p f.toNormalization t₀) :=
    MorphismProperty.of_isPullback hsqW hW
  have hgt' : IsGeometricallyTrivial (f.toNormalization.fiberToSpecResidueField t₀)
      (MorphismProperty.Over.mk ⊤ (W₀.ι ≫ fiberMap p f.toNormalization t₀) hW') :=
    isGeometricallyTrivial_of_isPullback (fiberChange_fiberToSpecResidueField _ _ _ hff t₀) hgt
      (Ŷ := MorphismProperty.Over.mk ⊤ _ hW') hsqW
  have hWim' : (p ≫ f.toNormalization).fiberι t₀ '' W₀ =
      connectedComponentIn ((p ≫ f.toNormalization) ⁻¹' {t₀}) x' := by
    rw [← hcomp, ← hWim]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨ψ z, hz, by rw [← Scheme.Hom.comp_apply, hψ, fiberChange_fiberι]⟩
    · rintro ⟨w, hw, rfl⟩
      have hy : (p ≫ f.toNormalization) ((p ≫ f).fiberι _ w) = t₀ := by
        have h₁ : (p ≫ f).fiberι _ w ∈ (p ≫ f) ⁻¹' {f.fromNormalization t₀} := by
          rw [← Scheme.Hom.range_fiberι]
          exact ⟨w, rfl⟩
        rw [hset] at h₁
        exact h₁
      obtain ⟨z, hz⟩ : (p ≫ f).fiberι _ w ∈ Set.range ((p ≫ f.toNormalization).fiberι t₀) := by
        rw [Scheme.Hom.range_fiberι]
        exact hy
      refine ⟨z, ?_, hz⟩
      have hzw : ψ z = w := ((p ≫ f).fiberι _).isEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hψ, fiberChange_fiberι, hz])
      change ψ z ∈ W
      rw [hzw]
      exact hw
  have hp' : ∀ y ∈ connectedComponentIn ((p ≫ f.toNormalization) ⁻¹' {t₀}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p) := by
    rw [← hcomp]
    exact hp
  -- IX.6.6 over `T`
  obtain ⟨U, T₁, t₁, e, hU, ht₁, he⟩ := exists_iso_pullback_of_steinFactorizationLocalIsoStatement
    steinFactorizationLocalIsoStatement f.toNormalization p hf' t₀ x' hx' hp' W₀ hW' hWim' hgt'
  exact ⟨U, T₁, t₁, e, hcomp ▸ hU, ht₁, he⟩

end Stein

/-- A noetherian model of `X' ⟶ X ⟶ S` for IX.6.5: a locally noetherian scheme `S₂` with
`π : S ⟶ S₂`, proper morphisms `f₂ : X₂ ⟶ S₂` and `p₂ : X'₂ ⟶ X₂` with `X = X₂ ×_{S₂} S` and
`X' = X'₂ ×_{X₂} X`, and two opens `V`, `V'` of `X'₂` with `V ⟶ X₂` étale. -/
structure LocalProperModel {X X' S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X) where
  /-- The noetherian base `S₂`. -/
  S₂ : Scheme.{u}
  isLocallyNoetherian : IsLocallyNoetherian S₂
  /-- The morphism `S ⟶ S₂`. -/
  π : S ⟶ S₂
  /-- The model `X₂` of `X`. -/
  X₂ : Scheme.{u}
  /-- The model `f₂ : X₂ ⟶ S₂` of `f`. -/
  f₂ : X₂ ⟶ S₂
  isProper_f₂ : IsProper f₂
  /-- The projection `X ⟶ X₂`. -/
  e : X ⟶ X₂
  isPullback : IsPullback e f f₂ π
  /-- The model `X'₂` of `X'`. -/
  X'₂ : Scheme.{u}
  /-- The model `p₂ : X'₂ ⟶ X₂` of `p`. -/
  p₂ : X'₂ ⟶ X₂
  isProper_p₂ : IsProper p₂
  /-- The projection `X' ⟶ X'₂`. -/
  e' : X' ⟶ X'₂
  isPullback' : IsPullback e' p p₂ e
  /-- An open of `X'₂` étale over `X₂` (whose inverse image will contain `F'₁`). -/
  V : X'₂.Opens
  /-- An open of `X'₂` (whose inverse image will contain the rest of the fibre). -/
  V' : X'₂.Opens
  etale : Etale (V.ι ≫ p₂)

attribute [instance] LocalProperModel.isLocallyNoetherian LocalProperModel.isProper_f₂
  LocalProperModel.isProper_p₂ LocalProperModel.etale

namespace LocalProperModel

variable {X X' S : Scheme.{u}} {f : X ⟶ S} {p : X' ⟶ X} (M : LocalProperModel f p)

/-- The square `X' = X'₂ ×_{S₂} S`. -/
lemma isPullback_comp : IsPullback M.e' (p ≫ f) (M.p₂ ≫ M.f₂) M.π :=
  M.isPullback'.paste_vert M.isPullback

/-- The open subscheme `V ∩ X'₂,t₀` of the fibre of `X'₂ ⟶ S₂` at `t₀` is finite étale over the
fibre `X₂,t₀` as soon as it is closed: it is étale as a base change of `V ⟶ X₂`, and proper. -/
lemma fEt_fiber (t₀ : M.S₂)
    (hcl : IsClosed ((M.p₂ ≫ M.f₂).fiberι t₀ ⁻¹' (M.V : Set M.X'₂))) :
    FEt (((M.p₂ ≫ M.f₂).fiberι t₀ ⁻¹ᵁ M.V).ι ≫ fiberMap M.p₂ M.f₂ t₀) := by
  have sq : IsPullback ((M.p₂ ≫ M.f₂).fiberι t₀ ∣_ M.V)
      (((M.p₂ ≫ M.f₂).fiberι t₀ ⁻¹ᵁ M.V).ι ≫ fiberMap M.p₂ M.f₂ t₀) (M.V.ι ≫ M.p₂)
      (M.f₂.fiberι t₀) :=
    (isPullback_morphismRestrict _ M.V).paste_vert (isPullback_fiberι_fiberMap M.f₂ M.p₂ t₀)
  have het : Etale (((M.p₂ ≫ M.f₂).fiberι t₀ ⁻¹ᵁ M.V).ι ≫ fiberMap M.p₂ M.f₂ t₀) :=
    MorphismProperty.of_isPullback sq M.etale
  have : IsClosedImmersion ((M.p₂ ≫ M.f₂).fiberι t₀ ⁻¹ᵁ M.V).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hcl)
  have : IsProper (fiberMap M.p₂ M.f₂ t₀) :=
    MorphismProperty.of_isPullback (isPullback_fiberι_fiberMap M.f₂ M.p₂ t₀) M.isProper_p₂
  have : IsFinite (((M.p₂ ≫ M.f₂).fiberι t₀ ⁻¹ᵁ M.V).ι ≫ fiberMap M.p₂ M.f₂ t₀) :=
    IsFinite.of_isProper_of_locallyQuasiFinite _
  exact ⟨inferInstance, het⟩

set_option backward.isDefEq.respectTransparency false in
/-- The fibres of `X'` and of `X'₂` over `s` and `π s` form a cartesian square over the fibres of
`X` and `X₂`. -/
lemma isPullback_fiberPullbackMap_fiberMap (s : S) :
    IsPullback (fiberPullbackMap M.isPullback_comp s) (fiberMap p f s)
      (fiberMap M.p₂ M.f₂ (M.π s)) (fiberPullbackMap M.isPullback s) := by
  have hcomm : fiberPullbackMap M.isPullback_comp s ≫ fiberMap M.p₂ M.f₂ (M.π s) =
      fiberMap p f s ≫ fiberPullbackMap M.isPullback s := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ M.f₂.fiberι _ = (_ ≫ _) ≫ M.f₂.fiberι _
      rw [Category.assoc, fiberMap_comp_fiberι, fiberPullbackMap_fiberι_assoc, Category.assoc,
        fiberPullbackMap_fiberι, fiberMap_comp_fiberι_assoc, M.isPullback'.w]
    · change (_ ≫ _) ≫ M.f₂.fiberToSpecResidueField _ = (_ ≫ _) ≫ M.f₂.fiberToSpecResidueField _
      rw [Category.assoc, fiberMap_comp_fiberToSpecResidueField,
        fiberPullbackMap_fiberToSpecResidueField, Category.assoc,
        fiberPullbackMap_fiberToSpecResidueField, fiberMap_comp_fiberToSpecResidueField_assoc]
  refine IsPullback.of_bot ?_ hcomm (isPullback_fiberPullbackMap M.isPullback s)
  rw [fiberMap_comp_fiberToSpecResidueField, fiberMap_comp_fiberToSpecResidueField]
  exact isPullback_fiberPullbackMap M.isPullback_comp s

set_option backward.isDefEq.respectTransparency false in
/-- Descent of geometric triviality from `κ(s)` to `κ(π s)`: let `W₂` be an open of the fibre of
`X'₂` at `π s`, finite étale over `X₂,π s`, whose inverse image `W` in the fibre `X'_s` is
geometrically trivial over `X_s`. Then `W₂` is geometrically trivial over `X₂,π s`
(`mem_essImage_of_isPullback_of_fpqc` for the faithfully flat `Spec κ(s) ⟶ Spec κ(π s)`; the fibre
`X₂,π s` is geometrically connected since `X_s` is). -/
lemma isGeometricallyTrivial_fiber [IsProper f] [GeometricallyConnected f] (s : S)
    (W₂ : ((M.p₂ ≫ M.f₂).fiber (M.π s)).Opens) (hW₂ : FEt (W₂.ι ≫ fiberMap M.p₂ M.f₂ (M.π s)))
    (hW : FEt ((fiberPullbackMap M.isPullback_comp s ⁻¹ᵁ W₂).ι ≫ fiberMap p f s))
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s) (MorphismProperty.Over.mk ⊤
      ((fiberPullbackMap M.isPullback_comp s ⁻¹ᵁ W₂).ι ≫ fiberMap p f s) hW)) :
    IsGeometricallyTrivial (M.f₂.fiberToSpecResidueField (M.π s))
      (MorphismProperty.Over.mk ⊤ (W₂.ι ≫ fiberMap M.p₂ M.f₂ (M.π s)) hW₂) := by
  have H := isPullback_fiberPullbackMap M.isPullback s
  have sqW := (isPullback_morphismRestrict (fiberPullbackMap M.isPullback_comp s) W₂).paste_vert
    (M.isPullback_fiberPullbackMap_fiberMap s)
  let e : (pb (fiberPullbackMap M.isPullback s)).obj
      (MorphismProperty.Over.mk ⊤ (W₂.ι ≫ fiberMap M.p₂ M.f₂ (M.π s)) hW₂) ≅
      MorphismProperty.Over.mk ⊤
        ((fiberPullbackMap M.isPullback_comp s ⁻¹ᵁ W₂).ι ≫ fiberMap p f s) hW :=
    MorphismProperty.Over.isoMk sqW.isoPullback.symm (IsPullback.isoPullback_inv_snd sqW)
  have hY := Functor.essImage.ofIso e.symm hgt
  -- the fibres of `f` and `f₂`
  have : IsProper (f.fiberToSpecResidueField s) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsProper (M.f₂.fiberToSpecResidueField (M.π s)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : GeometricallyConnected (f.fiberToSpecResidueField s) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : Surjective (Spec.map (M.π.residueFieldMap s)) :=
    ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have : GeometricallyConnected (M.f₂.fiberToSpecResidueField (M.π s)) :=
    GeometricallyConnected.of_isPullback H
  have : LocallyOfFinitePresentation (M.f₂.fiberToSpecResidueField (M.π s)) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : Flat (Spec.map (M.π.residueFieldMap s)) := inferInstance
  exact mem_essImage_of_isPullback_of_fpqc (M.f₂.fiberToSpecResidueField (M.π s)) _
    (Spec.map (M.π.residueFieldMap s)) H hY

set_option backward.isDefEq.respectTransparency false in
/-- **IX.6.5, sufficiency, given a noetherian model.** Let `f : X ⟶ S` be proper with
geometrically connected fibres, `p : X' ⟶ X` proper, `s ∈ S`, `F'₁` the connected component of a
point `x'` in the fibre `F = (p ≫ f)⁻¹{s}`, given by an open `W` of the fibre `X'_s` which is a
geometrically trivial covering of `X_s`. Let `M` be a noetherian model of `X' ⟶ X ⟶ S` whose
opens `V` and `V'` meet `F` (through `X' ⟶ X'₂`) in `F'₁` and in `F \ F'₁`. Then there are an open
neighbourhood `X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and an `X`-isomorphism
`X'₁ ≅ S'₁ ×_S X`. (`X'` is automatically étale over `X` near `F'₁`, since `V ⟶ X₂` is.) -/
theorem exists_iso_pullback [IsProper f] [GeometricallyConnected f] [IsProper p] (s : S)
    (x' : X') (hx' : (p ≫ f) x' = s)
    (hV : ∀ y ∈ (p ≫ f) ⁻¹' {s}, M.e' y ∈ M.V ↔ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hV' : ∀ y ∈ (p ≫ f) ⁻¹' {s},
      M.e' y ∈ M.V' ↔ y ∉ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p := by
  -- the image of `F'₁` in the fibre of the model is the component of the image of `x'`
  have hxF : x' ∈ (p ≫ f) ⁻¹' {s} := hx'
  have hF := image_preimage_singleton_of_isPullback M.isPullback_comp s
  obtain ⟨himg, hcomp₂⟩ := image_connectedComponentIn_eq_of_forall_mem_iff M.e'.continuous hF hxF
    M.V.isOpen M.V'.isOpen hV hV'
  -- the open `W₂ = V ∩ X'₂,π s` of the fibre of the model
  have hcl : IsClosed ((M.p₂ ≫ M.f₂).fiberι (M.π s) ⁻¹' (M.V : Set M.X'₂)) := by
    have h₁ : (M.p₂ ≫ M.f₂).fiberι (M.π s) ⁻¹' (M.V : Set M.X'₂) =
        ((M.p₂ ≫ M.f₂).fiberι (M.π s) ⁻¹' (M.V' : Set M.X'₂))ᶜ := by
      ext z
      have hz : (M.p₂ ≫ M.f₂).fiberι (M.π s) z ∈ (M.p₂ ≫ M.f₂) ⁻¹' {M.π s} := by
        rw [← Scheme.Hom.range_fiberι]
        exact ⟨z, rfl⟩
      rw [← hF] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, ← hyz]
      rw [hV y hy, hV' y hy, not_not]
    rw [h₁]
    exact (((M.p₂ ≫ M.f₂).fiberι (M.π s)).continuous.isOpen_preimage _ M.V'.isOpen).isClosed_compl
  have hW₂ := M.fEt_fiber (M.π s) hcl
  have hW₂im : (M.p₂ ≫ M.f₂).fiberι (M.π s) '' ((M.p₂ ≫ M.f₂).fiberι (M.π s) ⁻¹ᵁ M.V) =
      connectedComponentIn ((M.p₂ ≫ M.f₂) ⁻¹' {M.π s}) (M.e' x') := by
    rw [hcomp₂, ← Scheme.Hom.range_fiberι]
    exact Set.image_preimage_eq_inter_range
  -- `W` is the inverse image of `W₂`
  have hWW : W = fiberPullbackMap M.isPullback_comp s ⁻¹ᵁ
      ((M.p₂ ≫ M.f₂).fiberι (M.π s) ⁻¹ᵁ M.V) := by
    ext w
    change w ∈ W ↔ (M.p₂ ≫ M.f₂).fiberι (M.π s) (fiberPullbackMap M.isPullback_comp s w) ∈ M.V
    rw [← Scheme.Hom.comp_apply, fiberPullbackMap_fiberι, Scheme.Hom.comp_apply]
    have hwF : (p ≫ f).fiberι s w ∈ (p ≫ f) ⁻¹' {s} := by
      rw [← Scheme.Hom.range_fiberι]
      exact ⟨w, rfl⟩
    rw [hV _ hwF, ← hWim]
    exact ⟨fun h ↦ ⟨w, h, rfl⟩,
      fun ⟨w', hw', he⟩ ↦ ((p ≫ f).fiberι s).isEmbedding.injective he ▸ hw'⟩
  subst hWW
  have hgt₂ := M.isGeometricallyTrivial_fiber s _ hW₂ hW hgt
  -- the Stein factorization `X₂ ⟶ T₂ ⟶ S₂` and its base change `T_S ⟶ S`
  have hff : M.f₂.toNormalization ≫ M.f₂.fromNormalization = M.f₂ :=
    Scheme.Hom.toNormalization_fromNormalization M.f₂
  have : IsFinite M.f₂.fromNormalization :=
    Stacks.SteinFactorization.isFinite_fromNormalization M.f₂
  have : Surjective M.f₂.toNormalization :=
    Stacks.SteinFactorization.surjective_toNormalization M.f₂
  have : LocallyOfFinitePresentation M.f₂.fromNormalization :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let a := pullback.fst M.f₂.fromNormalization M.π
  let b := pullback.snd M.f₂.fromNormalization M.π
  let hX : X ⟶ pullback M.f₂.fromNormalization M.π := pullback.lift (M.e ≫ M.f₂.toNormalization) f
    (by rw [Category.assoc, hff, M.isPullback.w])
  have hXa : hX ≫ a = M.e ≫ M.f₂.toNormalization := pullback.lift_fst _ _ _
  have hXb : hX ≫ b = f := pullback.lift_snd _ _ _
  have sqX : IsPullback M.e hX M.f₂.toNormalization a := by
    refine IsPullback.of_bot ?_ hXa.symm (IsPullback.of_hasPullback _ M.π)
    rw [hXb, hff]
    exact M.isPullback
  have : Surjective hX := MorphismProperty.of_isPullback sqX ‹Surjective M.f₂.toNormalization›
  have : IsFinite b := MorphismProperty.pullback_snd _ _ inferInstance
  have : UniversallyInjective b :=
    universallyInjective_of_surjective_of_geometricallyConnected hX b f hXb
  have : Surjective b := by
    have : Surjective (hX ≫ b) := by
      rw [hXb]
      infer_instance
    exact Surjective.of_comp hX b
  have : LocallyOfFinitePresentation b := MorphismProperty.pullback_snd _ _ inferInstance
  -- the only point `t₀` of `T₂` over `π s`
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, (M.p₂ ≫ M.f₂.toNormalization) (M.e' x') = t₀ := ⟨_, rfl⟩
  have hτt₀ : M.f₂.fromNormalization t₀ = M.π s := by
    rw [← ht₀, ← hx', ← Scheme.Hom.comp_apply, Category.assoc, hff, ← Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply, M.isPullback_comp.w]
  have hτ : ∀ t, M.f₂.fromNormalization t = M.f₂.fromNormalization t₀ → t = t₀ := by
    intro t ht
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := M.f₂.fromNormalization)
      (g := M.π) t s (ht.trans hτt₀)
    obtain ⟨z₀, hz₀₁, hz₀₂⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := M.f₂.fromNormalization) (g := M.π) t₀ s hτt₀
    have : z = z₀ := b.injective (hz₂.trans hz₀₂.symm)
    rw [← hz₁, ← hz₀₁, this]
  -- IX.6.6 over `T₂`
  have key : ∀ s₀ : M.S₂, M.f₂.fromNormalization t₀ = s₀ →
      connectedComponentIn ((M.p₂ ≫ M.f₂) ⁻¹' {s₀}) (M.e' x') ⊆ M.V →
      ∀ (W₂ : ((M.p₂ ≫ M.f₂).fiber s₀).Opens) (hW₂ : FEt (W₂.ι ≫ fiberMap M.p₂ M.f₂ s₀)),
      (M.p₂ ≫ M.f₂).fiberι s₀ '' W₂ = connectedComponentIn ((M.p₂ ≫ M.f₂) ⁻¹' {s₀}) (M.e' x') →
      IsGeometricallyTrivial (M.f₂.fiberToSpecResidueField s₀)
        (MorphismProperty.Over.mk ⊤ (W₂.ι ≫ fiberMap M.p₂ M.f₂ s₀) hW₂) →
      ∃ (U : M.X'₂.Opens) (T : Scheme.{u}) (t : T ⟶ M.f₂.normalization)
        (e : (U : Scheme.{u}) ≅ pullback t M.f₂.toNormalization),
        connectedComponentIn ((M.p₂ ≫ M.f₂) ⁻¹' {s₀}) (M.e' x') ⊆ U ∧ Etale t ∧
          e.hom ≫ pullback.snd t M.f₂.toNormalization = U.ι ≫ M.p₂ := by
    intro s₀ hs₀ hV₀ W₂ hW₂ hW₂im hgt₂
    subst hs₀
    exact exists_iso_pullback_toNormalization_of_injective M.f₂ M.p₂ t₀ hτ (M.e' x') ht₀
      (fun y hy ↦ ⟨M.V, hV₀ hy, M.etale⟩) W₂ hW₂ hW₂im hgt₂
  obtain ⟨U₂, T₁, t₁, e₂, hU₂, ht₁, he₂⟩ := key (M.π s) hτt₀
    (hcomp₂ ▸ Set.inter_subset_left) _ hW₂ hW₂im hgt₂
  -- IX.4.10: `T₁ ×_{T₂} T_S` comes from an étale `S`-scheme
  have := essSurj_pullback_etale_of_isFinite b
  have ht₁a : Etale (pullback.snd t₁ a) := MorphismProperty.pullback_snd _ _ ht₁
  obtain ⟨T₃, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := MorphismProperty.Over.pullback @Etale ⊤ b) (MorphismProperty.Over.mk ⊤ _ ht₁a)
  have hi : i.hom.left ≫ pullback.snd t₁ a = pullback.snd T₃.hom b :=
    MorphismProperty.Over.w i.hom
  have : IsIso i.hom.left :=
    inferInstanceAs (IsIso ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).map i.hom))
  -- the squares
  have sq₀ : IsPullback (M.e' ∣_ U₂) ((M.e' ⁻¹ᵁ U₂).ι ≫ p) (U₂.ι ≫ M.p₂) M.e :=
    (isPullback_morphismRestrict M.e' U₂).paste_vert M.isPullback'
  have sq₁ : IsPullback (e₂.hom ≫ pullback.fst t₁ M.f₂.toNormalization) (U₂.ι ≫ M.p₂) t₁
      M.f₂.toNormalization := by
    have := (IsPullback.of_horiz_isIso (fst := e₂.hom) (snd := U₂.ι ≫ M.p₂)
      (f := pullback.snd t₁ M.f₂.toNormalization) (g := 𝟙 M.X₂)
        ⟨by rw [he₂, Category.comp_id]⟩).paste_horiz
          (IsPullback.of_hasPullback t₁ M.f₂.toNormalization)
    rwa [Category.id_comp] at this
  have sq₀₁ := sq₀.paste_horiz sq₁
  rw [← hXa] at sq₀₁
  have sq₂ := IsPullback.of_right' sq₀₁ (IsPullback.of_hasPullback t₁ a)
  have sq₃ : IsPullback (inv i.hom.left ≫ pullback.fst T₃.hom b) (pullback.snd t₁ a) T₃.hom b := by
    have := (IsPullback.of_horiz_isIso (fst := inv i.hom.left) (snd := pullback.snd t₁ a)
      (f := pullback.snd T₃.hom b) (g := 𝟙 _)
      ⟨by rw [Category.comp_id, IsIso.inv_comp_eq, hi]⟩).paste_horiz
        (IsPullback.of_hasPullback T₃.hom b)
    rwa [Category.id_comp] at this
  have sq := sq₂.paste_horiz sq₃
  rw [hXb] at sq
  refine ⟨M.e' ⁻¹ᵁ U₂, T₃.left, T₃.hom, sq.isoPullback, fun y hy ↦ ?_, T₃.prop,
    sq.isoPullback_hom_snd⟩
  apply hU₂
  rw [hcomp₂, ← himg]
  exact ⟨y, hy, rfl⟩

end LocalProperModel

end SGA.SGA1.ExposeIX
