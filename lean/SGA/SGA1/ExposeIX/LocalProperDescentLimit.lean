/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.LocalProperDescentModel
import SGA.Foundations.Limits.PropertiesLimitProper
import SGA.Foundations.Limits.PropertiesLimitEtale

/-!
# SGA 1, IX.6.5 over an affine base

Let `f : X ⟶ S = Spec A` be proper, surjective, of finite presentation, with geometrically
connected fibres, `p : X' ⟶ X` proper and of finite presentation, `s ∈ S`, and `F'₁` the connected
component of a point `x'` in the fibre `F = (p ≫ f)⁻¹{s}`. This file proves the sufficiency in
IX.6.5 for such `S` (`exists_iso_pullback_of_spec`), by EGA IV 8:

* `exists_localProperModel`: given quasi-compact opens `V`, `V'` of `X'` with `V ⟶ X` étale, there
  is a noetherian model `X'₂ ⟶ X₂ ⟶ Spec B` (`B ⊆ A` finitely generated over `ℤ`) of `X' ⟶ X ⟶ S`
  with opens `V₂`, `V'₂` of `X'₂` pulling back to `V`, `V'`, and `V₂ ⟶ X₂` étale
  (EGA IV 8.8.2, 8.10.5 (xii), 17.7.8, and Stacks 01Z4 for the opens);
* `exists_isCompact_opens_inter_eq`: since `F'₁` is open and closed in `F`, there are
  quasi-compact opens `V` (inside any given open neighbourhood of `F'₁`) and `V'` of `X'` with
  `V ∩ F = F'₁` and `V' ∩ F = F \ F'₁`;
* `LocalProperModel.exists_iso_pullback` (in `SGA.SGA1.ExposeIX.LocalProperDescentModel`) then
  concludes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)

section Model

set_option backward.isDefEq.respectTransparency false in
/-- EGA IV 8.8.2, 8.10.5 (xii), 17.7.8: let `f : X ⟶ Spec A` and `p : X' ⟶ X` be proper and of
finite presentation, and `V`, `V'` quasi-compact opens of `X'` with `V ⟶ X` étale. There is a
noetherian model of `X' ⟶ X ⟶ Spec A` (over `Spec B`, `B ⊆ A` finitely generated over `ℤ`) whose
opens pull back to `V` and `V'`. -/
theorem exists_localProperModel {A : CommRingCat.{u}} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
    (p : X' ⟶ X) [IsProper f] [LocallyOfFinitePresentation f] [IsProper p]
    [LocallyOfFinitePresentation p] (V V' : X'.Opens) (hV : IsCompact (V : Set X'))
    (hV' : IsCompact (V' : Set X')) (hVe : Etale (V.ι ≫ p)) :
    ∃ M : LocalProperModel f p, M.e' ⁻¹ᵁ M.V = V ∧ M.e' ⁻¹ᵁ M.V' = V' := by
  let D := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let cD := Algebra.FGSubalgebra.specCone ℤ A
  have hcD : IsLimit cD := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  let f' : X ⟶ cD.pt := f
  have : IsProper f' := ‹IsProper f›
  have : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  -- the model of `f`, proper at some level (EGA IV 8.8.2 (ii), 8.10.5 (xii))
  obtain ⟨j₀, X₀, f₀, e₀, _, _, _, h₀⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hcD f'
  obtain ⟨j₁, g₁, hp₁⟩ := Scheme.limitDescends_isProper_of_isNoetherian hcD f₀ h₀
  let M₀ : Scheme.LimitModel cD f' j₀ := { obj := X₀, hom := f₀, proj := e₀, isPullback := h₀ }
  let MX := M₀.lower g₁
  have : IsProper MX.hom := hp₁
  -- the diagram `k ↦ X_{j₁} ×_{D j₁} D k` with limit `X`
  let E := Scheme.baseChangeDiagramOver D MX.hom
  let c := Scheme.baseChangeConeOver MX.isPullback
  have hc : IsLimit c := Scheme.isLimitBaseChangeConeOver hcD MX.isPullback
  have (k : Over j₁) : CompactSpace (E.obj k) := Scheme.compactSpace_baseChangeDiagram MX.hom k
  have (k : Over j₁) : QuasiSeparatedSpace (E.obj k) :=
    Scheme.quasiSeparatedSpace_baseChangeDiagram MX.hom k
  let p' : X' ⟶ c.pt := p
  have : IsProper p' := ‹IsProper p›
  have : LocallyOfFinitePresentation p' := ‹LocallyOfFinitePresentation p›
  -- the model of `p`, proper at some level
  obtain ⟨l₀, P₀, p₀, e'₀, _, _, _, h'₀⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc p'
  obtain ⟨l₁, g'₁, hp'₁⟩ := Scheme.properLimitStatement E c hc p₀ e'₀ p' h'₀ inferInstance
  let N₀ : Scheme.LimitModel c p' l₀ := { obj := P₀, hom := p₀, proj := e'₀, isPullback := h'₀ }
  let N₁ := N₀.lower g'₁
  have : IsProper N₁.hom := hp'₁
  -- the open `V` comes from the model (Stacks 01Z4)
  obtain ⟨l₂, g₂, V₂, hV₂c, hV₂⟩ := N₁.exists_preimage_eq hc V hV
  let N₂ := N₁.lower g₂
  have : IsProper N₂.hom := MorphismProperty.pullback_snd _ _ inferInstance
  subst hV₂
  -- `V₂ ⟶ E l₂` is étale at some level (EGA IV 17.7.8)
  have : CompactSpace V₂ := isCompact_iff_compactSpace.mp hV₂c
  have : QuasiCompact (V₂.ι ≫ N₂.hom) := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have sqV : IsPullback (N₂.proj ∣_ V₂) ((N₂.proj ⁻¹ᵁ V₂).ι ≫ p') (V₂.ι ≫ N₂.hom) (c.π.app l₂) :=
    (isPullback_morphismRestrict N₂.proj V₂).paste_vert N₂.isPullback
  obtain ⟨l₃, g₃, hét⟩ :=
    Scheme.limitDescends_etale E c hc (V₂.ι ≫ N₂.hom) (N₂.proj ∣_ V₂) _ sqV hVe
  let N₃ := N₂.lower g₃
  have : IsProper N₃.hom := MorphismProperty.pullback_snd _ _ inferInstance
  let V₃ := N₂.lowerFst g₃ ⁻¹ᵁ V₂
  have hV₃ : N₃.proj ⁻¹ᵁ V₃ = N₂.proj ⁻¹ᵁ V₂ := by
    change N₃.proj ⁻¹ᵁ (N₂.lowerFst g₃ ⁻¹ᵁ V₂) = _
    rw [← Scheme.Hom.comp_preimage, N₂.lower_proj_lowerFst]
  have hV₃e : Etale (V₃.ι ≫ N₃.hom) := by
    have sq : IsPullback (N₂.lowerFst g₃ ∣_ V₂) (V₃.ι ≫ N₃.hom) (V₂.ι ≫ N₂.hom) (E.map g₃) :=
      (isPullback_morphismRestrict (N₂.lowerFst g₃) V₂).paste_vert
        (IsPullback.of_hasPullback N₂.hom (E.map g₃))
    rw [← sq.isoPullback_hom_snd]
    infer_instance
  -- the open `V'` comes from the model
  obtain ⟨l₄, g₄, V'₄, -, hV'₄⟩ := N₃.exists_preimage_eq hc V' hV'
  let N₄ := N₃.lower g₄
  have : IsProper N₄.hom := MorphismProperty.pullback_snd _ _ inferInstance
  let V₄ := N₃.lowerFst g₄ ⁻¹ᵁ V₃
  have hV₄ : N₄.proj ⁻¹ᵁ V₄ = N₂.proj ⁻¹ᵁ V₂ := by
    change N₄.proj ⁻¹ᵁ (N₃.lowerFst g₄ ⁻¹ᵁ V₃) = _
    rw [← Scheme.Hom.comp_preimage, N₃.lower_proj_lowerFst, hV₃]
  have hV₄e : Etale (V₄.ι ≫ N₄.hom) :=
    MorphismProperty.of_isPullback ((isPullback_morphismRestrict (N₃.lowerFst g₄) V₃).paste_vert
      (IsPullback.of_hasPullback N₃.hom (E.map g₄))) hV₃e
  have : IsProper (pullback.snd MX.hom (D.map l₄.hom)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  exact ⟨{ S₂ := D.obj l₄.left
           isLocallyNoetherian := inferInstance
           π := cD.π.app l₄.left
           X₂ := E.obj l₄
           f₂ := pullback.snd MX.hom (D.map l₄.hom)
           isProper_f₂ := inferInstance
           e := c.π.app l₄
           isPullback := Scheme.isPullback_baseChangeCone MX.isPullback l₄
           X'₂ := N₄.obj
           p₂ := N₄.hom
           isProper_p₂ := inferInstance
           e' := N₄.proj
           isPullback' := N₄.isPullback
           V := V₄
           V' := V'₄
           etale := hV₄e }, hV₄, hV'₄⟩

end Model

section Opens

/-- For an inducing map `ι` and an open `O`, the image of `O` does not meet the closure of the
image of its complement. -/
lemma disjoint_image_closure_image_compl {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {ι : Z → Y} (hι : Topology.IsInducing ι) {O : Set Z} (hO : IsOpen O) :
    Disjoint (ι '' O) (closure (ι '' Oᶜ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hcl
  obtain ⟨U, hU, rfl⟩ := hι.isOpen_iff.mp hO
  rw [mem_closure_iff] at hcl
  obtain ⟨_, hzU, ⟨a, ha, rfl⟩⟩ := hcl U hU hw
  exact ha hzU

set_option backward.isDefEq.respectTransparency false in
/-- Let `g : X' ⟶ T` be quasi-compact, `s ∈ T`, and `F'₁` the connected component of a point `x'`
in the fibre `F = g⁻¹{s}`, the image of an open `W` of the fibre `g.fiber s`; let `E` be an open
of `X'` containing `F'₁`. Then `F'₁` is open and closed in `F`, and there are quasi-compact opens
`V ≤ E` and `V'` of `X'` with `V ∩ F = F'₁` and `V' ∩ F = F \ F'₁`. -/
lemma exists_isCompact_opens_inter_eq {X' T : Scheme.{u}} (g : X' ⟶ T) [QuasiCompact g] (s : T)
    (x' : X') (hx' : g x' = s) (W : (g.fiber s).Opens)
    (hWim : g.fiberι s '' W = connectedComponentIn (g ⁻¹' {s}) x') (E : X'.Opens)
    (hE : connectedComponentIn (g ⁻¹' {s}) x' ⊆ E) :
    ∃ V V' : X'.Opens, IsCompact (V : Set X') ∧ IsCompact (V' : Set X') ∧ V ≤ E ∧
      (∀ y ∈ g ⁻¹' {s}, y ∈ V ↔ y ∈ connectedComponentIn (g ⁻¹' {s}) x') ∧
      (∀ y ∈ g ⁻¹' {s}, y ∈ V' ↔ y ∉ connectedComponentIn (g ⁻¹' {s}) x') := by
  have hxF : x' ∈ g ⁻¹' {s} := hx'
  have hι := (g.fiberι s).isEmbedding
  -- `W` is the inverse image of `F'₁`, hence closed
  have hWpre : (W : Set (g.fiber s)) = g.fiberι s ⁻¹' connectedComponentIn (g ⁻¹' {s}) x' := by
    rw [← hWim, hι.injective.preimage_image]
  have hWcl : IsClosed (W : Set (g.fiber s)) := by
    have h₁ : g.fiberι s ⁻¹' connectedComponentIn (g ⁻¹' {s}) x' =
        g.fiberHomeo s ⁻¹' connectedComponent ⟨x', hxF⟩ := by
      ext z
      rw [connectedComponentIn_eq_image hxF]
      simp only [Set.mem_preimage]
      rw [← Scheme.Hom.fiberHomeo_apply, Subtype.val_injective.mem_set_image]
    rw [hWpre, h₁]
    exact isClosed_connectedComponent.preimage (g.fiberHomeo s).continuous
  have : CompactSpace (g.fiber s) :=
    inferInstanceAs (CompactSpace ↑(pullback g (T.fromSpecResidueField s)))
  -- `F'₁` and its complement `G` in `F` are compact
  have hC : g.fiberι s '' W = connectedComponentIn (g ⁻¹' {s}) x' := hWim
  have hG : g.fiberι s '' (W : Set (g.fiber s))ᶜ =
      g ⁻¹' {s} \ connectedComponentIn (g ⁻¹' {s}) x' := by
    rw [← hWim, ← Scheme.Hom.range_fiberι, ← Set.image_univ, ← Set.image_sdiff hι.injective,
      Set.compl_eq_univ_sdiff]
  have hCc : IsCompact (connectedComponentIn (g ⁻¹' {s}) x') :=
    hC ▸ hWcl.isCompact.image (g.fiberι s).continuous
  have hGc : IsCompact (g ⁻¹' {s} \ connectedComponentIn (g ⁻¹' {s}) x') :=
    hG ▸ W.isOpen.isClosed_compl.isCompact.image (g.fiberι s).continuous
  -- they are separated by their closures
  have hd₁ := disjoint_image_closure_image_compl hι.isInducing W.isOpen
  have hd₂ := disjoint_image_closure_image_compl hι.isInducing hWcl.isOpen_compl
  rw [compl_compl, hC, hG] at hd₂
  rw [hC, hG] at hd₁
  -- quasi-compact opens between
  obtain ⟨V, hVc, hVo, hCV, hVV₀⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between hCc
    (E.isOpen.inter isClosed_closure.isOpen_compl)
    (Set.subset_inter hE (Set.subset_compl_iff_disjoint_right.mpr hd₁))
  obtain ⟨V', hV'c, hV'o, hGV', hV'V₀⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between hGc
    isClosed_closure.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hd₂)
  refine ⟨⟨V, hVo⟩, ⟨V', hV'o⟩, hVc, hV'c, fun y hy ↦ (hVV₀ hy).1, fun y hy ↦ ⟨fun hyV ↦ ?_,
    fun hyC ↦ hCV hyC⟩, fun y hy ↦ ⟨fun hyV hyC ↦ hV'V₀ hyV (subset_closure hyC),
    fun hyC ↦ hGV' ⟨hy, hyC⟩⟩⟩
  by_contra hyC
  exact (hVV₀ hyV).2 (subset_closure ⟨hy, hyC⟩)

end Opens

section Affine

/-- **IX.6.5, sufficiency, over an affine base.** Let `f : X ⟶ Spec A` be proper, of finite
presentation, with geometrically connected fibres, `p : X' ⟶ X` proper and of finite presentation,
`s ∈ Spec A` and `F'₁` the connected component of a point `x'` of the fibre `X'_s`. If `X'` is
étale over `X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering of `X_s`,
then there are an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale `Spec A`-scheme `S'₁` and an
`X`-isomorphism `X'₁ ≅ S'₁ ×_S X`. -/
theorem exists_iso_pullback_of_spec {A : CommRingCat.{u}} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
    (p : X' ⟶ X) [IsProper f] [LocallyOfFinitePresentation f] [GeometricallyConnected f]
    [IsProper p] [LocallyOfFinitePresentation p] (s : Spec A) (x' : X') (hx' : (p ≫ f) x' = s)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ Spec A) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p := by
  let E : X'.Opens := ⨆ V : {V : X'.Opens // Etale (V.ι ≫ p)}, V.1
  have hE : connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ E := fun y hy ↦ by
    obtain ⟨V, hyV, hV⟩ := hp y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hyV⟩
  obtain ⟨V, V', hVc, hV'c, hVE, hV, hV'⟩ :=
    exists_isCompact_opens_inter_eq (p ≫ f) s x' hx' W hWim E hE
  have hVe : Etale (V.ι ≫ p) := etale_ι_comp_of_le_iSup p V hVE
  obtain ⟨M, hMV, hMV'⟩ := exists_localProperModel f p V V' hVc hV'c hVe
  refine M.exists_iso_pullback s x' hx' (fun y hy ↦ ?_) (fun y hy ↦ ?_) W hW hWim hgt
  · change y ∈ M.e' ⁻¹ᵁ M.V ↔ _
    rw [hMV]
    exact hV y hy
  · change y ∈ M.e' ⁻¹ᵁ M.V' ↔ _
    rw [hMV']
    exact hV' y hy

end Affine

end SGA.SGA1.ExposeIX
