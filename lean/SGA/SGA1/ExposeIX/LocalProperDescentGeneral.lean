/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.LocalProperDescentLimit

/-!
# SGA 1, IX.6.5 over an arbitrary base

Theorem IX.6.5: let `f : X ⟶ S` be proper, surjective, of finite presentation, with geometrically
connected fibres, `p : X' ⟶ X` proper and of finite presentation, `s ∈ S` and `F'₁` the connected
component of a point `x'` of the fibre `X'_s`. There exist an open neighbourhood `X'₁` of `F'₁`, an
étale `S`-scheme `S'₁` and an `X`-isomorphism `X'₁ ≅ S'₁ ×_S X` if and only if `X'` is étale over
`X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering of `X_s`.

* `exists_iso_pullback_of_locallyOfFinitePresentation`: the sufficiency over an arbitrary base,
  reduced to an affine open neighbourhood `Spec A ⟶ S` of `s` (the hypotheses and the conclusion
  are transported along the open immersion, which does not change the residue field at `s`), where
  it is `exists_iso_pullback_of_spec` (EGA IV 8 and IX.6.6 over a noetherian model, see
  `SGA.SGA1.ExposeIX.LocalProperDescentModel`);
* `localProperDescentStatement`: **IX.6.5**, `LocalProperDescentStatement` (the necessity is
  `localProperDescent_mp`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)

/-- The image of the connected component of `x` in `F` under an embedding `φ` is the connected
component of `φ x` in `φ '' F`. -/
lemma image_connectedComponentIn_of_isEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {φ : α → β} (hφ : Topology.IsEmbedding φ) {F : Set α} {x : α}
    (hx : x ∈ F) : φ '' connectedComponentIn F x = connectedComponentIn (φ '' F) (φ x) := by
  refine subset_antisymm (hφ.continuous.continuousOn.image_connectedComponentIn_subset hx) ?_
  have hKr : connectedComponentIn (φ '' F) (φ x) ⊆ Set.range φ :=
    (connectedComponentIn_subset _ _).trans (Set.image_subset_range _ _)
  have hK : connectedComponentIn (φ '' F) (φ x) =
      φ '' (φ ⁻¹' connectedComponentIn (φ '' F) (φ x)) :=
    (Set.image_preimage_eq_of_subset hKr).symm
  have hpre : IsPreconnected (φ ⁻¹' connectedComponentIn (φ '' F) (φ x)) := by
    rw [← hφ.isInducing.isPreconnected_image, ← hK]
    exact isPreconnected_connectedComponentIn
  have hsub : φ ⁻¹' connectedComponentIn (φ '' F) (φ x) ⊆ connectedComponentIn F x := by
    refine hpre.subset_connectedComponentIn
      (show φ x ∈ _ from mem_connectedComponentIn (Set.mem_image_of_mem φ hx)) fun y hy ↦ ?_
    obtain ⟨y', hy', hyy'⟩ := connectedComponentIn_subset _ _ hy
    exact hφ.injective hyy' ▸ hy'
  rw [hK]
  exact Set.image_mono hsub

section General

variable {X X' S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- **IX.6.5, sufficiency, over an arbitrary base.** Let `f : X ⟶ S` be proper, of finite
presentation, with geometrically connected fibres, `p : X' ⟶ X` proper and of finite
presentation, `s ∈ S` and `F'₁` the connected component of a point `x'` of the fibre `X'_s`. If
`X'` is étale over `X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering of
`X_s`, then there are an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and
an `X`-isomorphism `X'₁ ≅ S'₁ ×_S X`. -/
theorem exists_iso_pullback_of_locallyOfFinitePresentation (f : X ⟶ S) (p : X' ⟶ X) [IsProper f]
    [LocallyOfFinitePresentation f] [GeometricallyConnected f] [IsProper p]
    [LocallyOfFinitePresentation p] (s : S) (x' : X') (hx' : (p ≫ f) x' = s)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p := by
  -- an affine open neighbourhood `g : Spec A ⟶ S` of `s`
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hsU₀, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let g := hU₀.fromSpec
  obtain ⟨s₁, hs₁⟩ : s ∈ Set.range g := by
    rw [hU₀.range_fromSpec]
    exact hsU₀
  subst hs₁
  -- the base change `X'₁ ⟶ X₁ ⟶ Spec A`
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
  have : LocallyOfFinitePresentation pc :=
    MorphismProperty.of_isPullback hrp ‹LocallyOfFinitePresentation p›
  have : GeometricallyConnected (pullback.snd f g) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  let ρ := pullback.fst (p ≫ f) g
  have hρ : Topology.IsEmbedding ρ := ρ.isOpenEmbedding.isEmbedding
  -- the point `x'₁` over `x'` and the components
  obtain ⟨x'₁, hx'₁, hx'₁s⟩ := Scheme.Pullback.exists_preimage_pullback (f := p ≫ f) (g := g) x' s₁
    hx'
  have hx'₁F : x'₁ ∈ (pc ≫ pullback.snd f g) ⁻¹' {s₁} := by
    change (pc ≫ pullback.snd f g) x'₁ = s₁
    rw [hpcf]
    exact hx'₁s
  have hF := image_preimage_singleton_of_isPullback hXp s₁
  have hC : ρ '' connectedComponentIn ((pc ≫ pullback.snd f g) ⁻¹' {s₁}) x'₁ =
      connectedComponentIn ((p ≫ f) ⁻¹' {g s₁}) x' := by
    rw [image_connectedComponentIn_of_isEmbedding hρ hx'₁F, hF]
    exact congrArg _ hx'₁
  have hCiff : ∀ y, ρ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {g s₁}) x' ↔
      y ∈ connectedComponentIn ((pc ≫ pullback.snd f g) ⁻¹' {s₁}) x'₁ := fun y ↦ by
    rw [← hC, hρ.injective.mem_set_image]
  -- the hypotheses over `Spec A`: étaleness
  have hpc : ∀ y ∈ connectedComponentIn ((pc ≫ pullback.snd f g) ⁻¹' {s₁}) x'₁,
      ∃ V : (pullback (p ≫ f) g).Opens, y ∈ V ∧ Etale (V.ι ≫ pc) := by
    intro y hy
    obtain ⟨V, hyV, hV⟩ := hp _ ((hCiff y).mpr hy)
    exact ⟨ρ ⁻¹ᵁ V, hyV,
      MorphismProperty.of_isPullback ((isPullback_morphismRestrict _ V).paste_vert hrp) hV⟩
  -- the hypotheses over `Spec A`: the fibre
  have hX := IsPullback.of_hasPullback f g
  have : IsIso (fiberBaseChange hX s₁) := isIso_fiberBaseChange hX _
  have : IsIso (fiberBaseChange hXp s₁) := isIso_fiberBaseChange hXp _
  have hcomm : fiberBaseChange hXp s₁ ≫ fiberMap p f (g s₁) =
      fiberMap pc (pullback.snd f g) s₁ ≫ fiberBaseChange hX s₁ := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ f.fiberι _ = (_ ≫ _) ≫ f.fiberι _
      rw [Category.assoc, fiberMap_comp_fiberι, fiberBaseChange_fiberι_assoc, Category.assoc,
        fiberBaseChange_fiberι, fiberMap_comp_fiberι_assoc, hpcq]
    · change (_ ≫ _) ≫ f.fiberToSpecResidueField _ = (_ ≫ _) ≫ f.fiberToSpecResidueField _
      rw [Category.assoc, fiberMap_comp_fiberToSpecResidueField,
        fiberBaseChange_fiberToSpecResidueField, Category.assoc,
        fiberBaseChange_fiberToSpecResidueField, fiberMap_comp_fiberToSpecResidueField_assoc]
  set W' := fiberBaseChange hXp s₁ ⁻¹ᵁ W with hW'def
  have hsqW : IsPullback (fiberBaseChange hXp s₁ ∣_ W)
      (W'.ι ≫ fiberMap pc (pullback.snd f g) s₁)
      (W.ι ≫ fiberMap p f (g s₁)) (fiberBaseChange hX s₁) :=
    IsPullback.of_horiz_isIso ⟨by rw [morphismRestrict_ι_assoc, hcomm, Category.assoc]⟩
  have hW' : FEt (W'.ι ≫ fiberMap pc (pullback.snd f g) s₁) :=
    MorphismProperty.of_isPullback hsqW hW
  have hgt' : IsGeometricallyTrivial ((pullback.snd f g).fiberToSpecResidueField s₁)
      (MorphismProperty.Over.mk ⊤ (W'.ι ≫ fiberMap pc (pullback.snd f g) s₁) hW') :=
    isGeometricallyTrivial_of_isPullback (fiberBaseChange_fiberToSpecResidueField hX _) hgt
      (Ŷ := MorphismProperty.Over.mk ⊤ _ hW') hsqW
  have hmemW : ∀ z, z ∈ W' ↔ (pc ≫ pullback.snd f g).fiberι s₁ z ∈
      connectedComponentIn ((pc ≫ pullback.snd f g) ⁻¹' {s₁}) x'₁ := by
    intro z
    rw [← hCiff, ← Scheme.Hom.comp_apply, ← fiberBaseChange_fiberι hXp s₁, Scheme.Hom.comp_apply,
      ← hWim, ((p ≫ f).fiberι (g s₁)).isEmbedding.injective.mem_set_image]
    rfl
  have hWim' : (pc ≫ pullback.snd f g).fiberι s₁ '' W' =
      connectedComponentIn ((pc ≫ pullback.snd f g) ⁻¹' {s₁}) x'₁ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmemW z).mp hz
    · intro hy
      obtain ⟨z, rfl⟩ : y ∈ Set.range ((pc ≫ pullback.snd f g).fiberι s₁) := by
        rw [Scheme.Hom.range_fiberι]
        exact connectedComponentIn_subset _ _ hy
      exact ⟨z, (hmemW z).mpr hy, rfl⟩
  -- IX.6.5 over `Spec A`
  obtain ⟨U₁, T, t, e₁, hU₁, ht, he₁⟩ := exists_iso_pullback_of_spec (pullback.snd f g) pc s₁ x'₁
    hx'₁F hpc W' hW' hWim' hgt'
  -- back to `S`
  have sq₁ : IsPullback (e₁.hom ≫ pullback.fst t (pullback.snd f g)) (U₁.ι ≫ pc) t
      (pullback.snd f g) := by
    have := (IsPullback.of_horiz_isIso (fst := e₁.hom) (snd := U₁.ι ≫ pc)
      (f := pullback.snd t (pullback.snd f g)) (g := 𝟙 _)
        ⟨by rw [he₁, Category.comp_id]⟩).paste_horiz
          (IsPullback.of_hasPullback t (pullback.snd f g))
    rwa [Category.id_comp] at this
  have sq₂ := sq₁.paste_vert (IsPullback.of_hasPullback f g).flip
  have sqU : IsPullback ((ρ.isoImage U₁).inv ≫ e₁.hom ≫ pullback.fst t (pullback.snd f g))
      ((ρ ''ᵁ U₁).ι ≫ p) (t ≫ g) f := by
    refine IsPullback.of_iso sq₂ (ρ.isoImage U₁) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      (by simp) (by simp)
    · simp
    · rw [Iso.refl_hom, Category.comp_id, Category.assoc, hpcq, ← Category.assoc,
        ← Scheme.Hom.isoImage_hom_ι ρ U₁, Category.assoc]
  refine ⟨ρ ''ᵁ U₁, T, t ≫ g, sqU.isoPullback, fun y hy ↦ ?_, inferInstance,
    sqU.isoPullback_hom_snd⟩
  rw [← hC] at hy
  obtain ⟨y₁, hy₁, rfl⟩ := hy
  exact ⟨y₁, hU₁ hy₁, rfl⟩

end General

/-- **IX.6.5** holds (`LocalProperDescentStatement`): for `f : X ⟶ S` proper, surjective, of
finite presentation, with geometrically connected fibres, `p : X' ⟶ X` proper and of finite
presentation, `s ∈ S` and `F'₁` the connected component of a point `x'` of the fibre `X'_s`, there
exist an open neighbourhood `X'₁` of `F'₁`, an étale `S`-scheme `S'₁` and an `X`-isomorphism
`X'₁ ≅ S'₁ ×_S X` iff `X'` is étale over `X` at the points of `F'₁` and `F'₁` is a geometrically
trivial covering of `X_s` (necessity: `localProperDescent_mp`; sufficiency:
`exists_iso_pullback_of_locallyOfFinitePresentation`). -/
theorem localProperDescentStatement : LocalProperDescentStatement.{u} :=
  localProperDescentStatement_of_sufficiency fun _ _ _ f p _ _ _ _ _ _ s x' hx' hp W hW hWim hgt ↦
    exists_iso_pullback_of_locallyOfFinitePresentation f p s x' hx' hp W hW hWim hgt

end SGA.SGA1.ExposeIX
