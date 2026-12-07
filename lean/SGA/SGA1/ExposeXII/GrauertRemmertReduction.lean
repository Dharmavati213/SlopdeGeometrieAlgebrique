/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassTower
import SGA.SGA1.ExposeXII.OpenChart
import SGA.SGA1.ExposeXII.SinCovering

/-!
# SGA 1, XII.5.4: reduction to open subsets of `ℂⁿ`

We prove XII.5.4 (the theorem of Grauert and Remmert) under two conditions. Each condition is stated exactly; both are proved later
(`localParametrizationStatement`, `grauertRemmertHypersurfaceStatement`; see `GrauertRemmertProof`).

* `LocalParametrizationStatement`: near a point, a normal analytic space has a finite map to an open subset of `ℂᵈ`. This map is étale off
  the zeros of a holomorphic function `δ`, and a given closed analytic subset without interior points lies over these zeros.
* `GrauertRemmertHypersurfaceStatement`: XII.5.4 for an open subset of `ℂᵈ`, the zeros of a holomorphic function, and étale coverings.

The theorem is `grauertRemmertStatement_of_parametrization`. SGA uses resolution of singularities instead.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- An open subset of `ℂᵈ`, as an analytic space. -/
abbrev openModel {d : ℕ} (V : Set (Fin d → ℂ)) (hV : IsOpen V) : LocalModelData ℂ (Fin d → ℂ) :=
  (AffineSpace.model d).restrictU V hV

/-- The zeros of a function on an open subset of `ℂᵈ`. -/
def zeros {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V) (δ : (Fin d → ℂ) → ℂ) : Set (openModel V hV).toLocallyRingedSpace :=
  {p : (openModel V hV).zeroSet | δ p.1 = 0}

lemma isAnalyticSubset_zeros {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V) {δ : (Fin d → ℂ) → ℂ}
    (hδ : ∀ z ∈ V, AnalyticAt ℂ δ z) : IsAnalyticSubset (zeros hV δ) := by
  intro x
  let D := openModel V hV
  have hδD : ∀ z ∈ D.U, AnalyticAt ℂ δ z := fun z hz ↦ hδ z hz.2
  refine ⟨⊤, trivial, 1, fun _ ↦ D.globalSection δ hδD, fun y hy ↦ ?_⟩
  have h1 := isUnit_germ_iff (𝟙 D.toLocallyRingedSpace) y ⊤ hy (D.globalSection δ hδD)
  have h2 : D.evalFiber y (((𝟙 D.toLocallyRingedSpace : D.toLocallyRingedSpace ⟶ D.toLocallyRingedSpace).c.app (op ⊤)
      (D.globalSection δ hδD)).1 ⟨y, hy⟩) = δ (y : D.zeroSet).1 :=
    D.evalFiber_classOf y δ (hδD _ (D.mem_U y))
  rw [h2] at h1
  constructor
  · intro hyY _ hu
    exact h1.mp hu hyY
  · intro h
    by_contra hcon
    exact h 0 (h1.mpr hcon)

/-- A local parametrization of `X` near `y`: a finite map from an open subspace of `X` that contains `y` to an open subset of `ℂᵈ`. It is
étale off the zeros of the holomorphic function `δ`. The zeros of `δ` have no interior points, nor has their inverse image, and the part
of `Y` in the open subspace lies over them. -/
structure LocalParametrization {X : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (Y : Set X) (y : X) where
  X₀ : LocallyRingedSpace.{0}
  ω : X₀ ⟶ X
  isOpenImmersion : LocallyRingedSpace.IsOpenImmersion ω
  mem_range : y ∈ Set.range ω.base
  d : ℕ
  V : Set (Fin d → ℂ)
  isOpen_V : IsOpen V
  q : X₀ ⟶ (openModel V isOpen_V).toLocallyRingedSpace
  comp : q ≫ (openModel V isOpen_V).toSpecField = ω ≫ s
  isFiniteMap : IsFiniteMap q
  δ : (Fin d → ℂ) → ℂ
  analyticAt : ∀ z ∈ V, AnalyticAt ℂ δ z
  interior_zeros : interior (zeros isOpen_V δ) = ∅
  interior_preimage : interior (q.base ⁻¹' zeros isOpen_V δ) = ∅
  etale : ∀ x : X₀, q.base x ∉ zeros isOpen_V δ → ∃ (W : Opens X₀) (_ : x ∈ W),
    LocallyRingedSpace.IsOpenImmersion (X₀.ofRestrict W.isOpenEmbedding ≫ q)
  subset : ω.base ⁻¹' Y ⊆ q.base ⁻¹' zeros isOpen_V δ

/-- Local parametrization (proved later: `localParametrizationStatement`): a normal analytic space has local parametrizations that are adapted to a given closed analytic
subset without interior points. (Noether normalization for analytic spaces; Grauert–Remmert, *Coherent analytic sheaves*, 3.3 and 3.4.) -/
def LocalParametrizationStatement : Prop :=
  ∀ (X : LocallyRingedSpace.{0}) (s : X ⟶ specField ℂ), IsAnalyticSpaceOver ℂ X s → T2Space X.toPresheafedSpace →
    IsNormalSpace X → ∀ Y : Set X, IsAnalyticSubset Y → Dense Yᶜ → ∀ y : X, Nonempty (LocalParametrization s Y y)

/-- XII.5.4 for hypersurfaces in open subsets of `ℂᵈ` (proved later: `grauertRemmertHypersurfaceStatement`): let `δ` be a holomorphic function on an open subset `V` of `ℂᵈ`
whose zeros have no interior points. Every finite étale covering of `V ∖ {δ = 0}` extends to a normal finite covering of `V`. -/
def GrauertRemmertHypersurfaceStatement : Prop :=
  ∀ (d : ℕ) (V : Set (Fin d → ℂ)) (hV : IsOpen V) (δ : (Fin d → ℂ) → ℂ) (hδ : ∀ z ∈ V, AnalyticAt ℂ δ z),
    interior (zeros hV δ) = ∅ → ∀ (U' : LocallyRingedSpace.{0})
      (r : U' ⟶ (openModel V hV).toLocallyRingedSpace.restrict
        (partOver (𝟙 (openModel V hV).toLocallyRingedSpace) (isAnalyticSubset_zeros hV hδ).isClosed).isOpenEmbedding),
      T2Space U'.toPresheafedSpace → IsFiniteMap r → IsLocalIsomorphism r →
        Nonempty (NormalExtension (openModel V hV).toSpecField
          (r ≫ partOverι (𝟙 _) (isAnalyticSubset_zeros hV hδ).isClosed) (isAnalyticSubset_zeros hV hδ).isClosed)

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y : Set X}

/-- A finite map to a Hausdorff space that factors through a map with Hausdorff target is finite over that target. -/
lemma isFiniteMap_of_comp {A B C : LocallyRingedSpace.{0}} [hB : T2Space B.toPresheafedSpace] (f : A ⟶ B) (g : B ⟶ C)
    (h : IsFiniteMap (f ≫ g)) : IsFiniteMap f := by
  have hB' : T2Space B.toTopCat := hB
  refine ⟨isProperMap_of_comp_of_t2 f.base.hom.continuous g.base.hom.continuous h.1, fun b ↦ ?_⟩
  refine (h.2 (g.base b)).subset fun a ha ↦ ?_
  have ha' : f.base a = b := ha
  change g.base (f.base a) = g.base b
  rw [ha']

/-- XII.5.4: the local extension, from a local parametrization and the case of hypersurfaces. -/
theorem exists_local_extension_of_parametrization [T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s)
    (hn : IsNormalSpace X) (hH : GrauertRemmertHypersurfaceStatement) (hY : IsAnalyticSubset Y) {U' : LocallyRingedSpace.{0}}
    [T2Space U'.toPresheafedSpace] (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding) (hr₀ : IsFiniteMap r₀)
    (hl : IsLocalIsomorphism r₀) {y : X} (K : LocalParametrization s Y y) :
    ∃ (X₁ U'₁ : LocallyRingedSpace.{0}) (ω : X₁ ⟶ X) (u : U'₁ ⟶ U') (r₁ : U'₁ ⟶ X₁) (hY₁ : IsClosed (ω.base ⁻¹' Y)),
      LocallyRingedSpace.IsOpenImmersion ω ∧ LocallyRingedSpace.IsOpenImmersion u ∧ y ∈ Set.range ω.base ∧
        r₁ ≫ ω = u ≫ r₀ ≫ partOverι (𝟙 X) hY.isClosed ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY.isClosed).base ⁻¹' Set.range ω.base ∧
        Nonempty (NormalExtension (ω ≫ s) r₁ hY₁) := by
  obtain ⟨X₀, ω, hω, hyω, d, V, hV, q, hqs, hqf, δ, hδ, hδint, hqint, hqet, hsub⟩ := K
  have hX₀ : IsAnalyticSpaceOver ℂ X₀ (ω ≫ s) := hX.of_isOpenImmersion ω
  have hX₀n : IsNormalSpace X₀ := hn.of_isOpenImmersion ω
  have hωinj : Function.Injective ω.base := hω.base_open.injective
  have hX₀2 : T2Space X₀.toPresheafedSpace := T2Space.of_injective_continuous hωinj ω.base.hom.continuous
  have hD := isAnalyticSubset_zeros hV hδ
  have hY₁a : IsAnalyticSubset (X := X₀) (ω.base ⁻¹' Y) := isAnalyticSubset_preimage ω hY
  have hY₂a : IsAnalyticSubset (X := X₀) (q.base ⁻¹' zeros hV δ) := isAnalyticSubset_preimage q hD
  -- the part of `U'` over `X₀`
  let ω₀ := partOverι (𝟙 X) hY.isClosed
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY.isClosed (𝟙 X)
  let WU : Opens U' := ⟨(r₀ ≫ ω₀).base ⁻¹' Set.range ω.base, hω.base_open.isOpen_range.preimage (r₀ ≫ ω₀).base.hom.continuous⟩
  let U'₁ := U'.restrict WU.isOpenEmbedding
  let u : U'₁ ⟶ U' := U'.ofRestrict WU.isOpenEmbedding
  have hu : Set.range u.base = (r₀ ≫ ω₀).base ⁻¹' Set.range ω.base := TopologicalSpace.Opens.set_range_inclusion' WU
  have hU'₁2 : T2Space U'₁.toPresheafedSpace := t2Space_restrict WU
  let ω₁ := partOverι (𝟙 X₀) hY₁a.isClosed
  have hω₁ : Set.range ω₁.base = (ω.base ⁻¹' Y)ᶜ := range_partOverι hY₁a.isClosed (𝟙 X₀)
  have hmr : Set.range (ω₁ ≫ ω).base ⊆ Set.range ω₀.base := by
    rw [hω₀]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let μ := LocallyRingedSpace.IsOpenImmersion.lift ω₀ (ω₁ ≫ ω) hmr
  have hμ : μ ≫ ω₀ = ω₁ ≫ ω := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hμo : LocallyRingedSpace.IsOpenImmersion μ := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hur : Set.range u.base = r₀.base ⁻¹' Set.range μ.base := by
    rw [hu]
    ext z
    constructor
    · rintro ⟨x, hx⟩
      have h1 : ω.base x ∉ Y := by
        have h2 : ω.base x = ω₀.base (r₀.base z) := hx
        rw [h2]
        exact (r₀.base z).2
      refine ⟨⟨x, h1⟩, ?_⟩
      have h3 : ω₀.base (μ.base ⟨x, h1⟩) = ω₀.base (r₀.base z) := (base_congr hμ _).trans hx
      exact Subtype.ext h3
    · rintro ⟨x, hx⟩
      refine ⟨ω₁.base x, ?_⟩
      have h1 : ω.base (ω₁.base x) = ω₀.base (μ.base x) := (base_congr hμ x).symm
      change ω.base (ω₁.base x) = ω₀.base (r₀.base z)
      rw [h1, hx]
  have hr₁r : Set.range (u ≫ r₀).base ⊆ Set.range μ.base := by
    rintro _ ⟨t, rfl⟩
    have h1 : u.base t ∈ Set.range u.base := ⟨t, rfl⟩
    rw [hur] at h1
    exact h1
  let ρ := LocallyRingedSpace.IsOpenImmersion.lift μ (u ≫ r₀) hr₁r
  have hρ : ρ ≫ μ = u ≫ r₀ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hρf : IsFiniteMap ρ := isFiniteMap_of_cartesian hr₀ μ u ρ hρ hur
  have hρl : IsLocalIsomorphism ρ := by
    refine isLocalIsomorphism_of_comp ρ μ ?_
    rw [hρ]
    exact (isLocalIsomorphism_of_isOpenImmersion u).comp hl
  have hρω : (ρ ≫ ω₁) ≫ ω = u ≫ r₀ ≫ ω₀ := by
    rw [Category.assoc, ← hμ, ← Category.assoc, hρ, Category.assoc]
  have hρl' : IsLocalIsomorphism (ρ ≫ ω₁) := hρl.comp (isLocalIsomorphism_of_isOpenImmersion ω₁)
  refine ⟨X₀, U'₁, ω, u, ρ ≫ ω₁, hY₁a.isClosed, hω, inferInstance, hyω, hρω, hu, ?_⟩
  -- the part over the complement of the zeros of `δ`
  refine nonempty_normalExtension_of_larger hX₀ hY₁a hY₂a hqint ρ (hX₀.of_isLocalIsomorphism hρl') (hX₀n.of_isLocalIsomorphism hρl')
    ⟨hρf, fun _ _ h ↦ interior_preimage_of_isLocalIsomorphism hρl h⟩ ?_
  obtain ⟨r₂, hr₂, hr₂f, hr₂l⟩ := exists_restrict_etale hY₁a.isClosed hY₂a.isClosed ρ hρf hsub fun z _ ↦ hρl z
  let ι₂ := partOverι (𝟙 X₀) hY₂a.isClosed
  let ιD := partOverι (𝟙 (openModel V hV).toLocallyRingedSpace) hD.isClosed
  have hιD : Set.range ιD.base = (zeros hV δ)ᶜ := range_partOverι hD.isClosed (𝟙 _)
  have hι₂ : Set.range ι₂.base = (q.base ⁻¹' zeros hV δ)ᶜ := range_partOverι hY₂a.isClosed (𝟙 X₀)
  have hqr : Set.range (ι₂ ≫ q).base ⊆ Set.range ιD.base := by
    rw [hιD]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let q₂ := LocallyRingedSpace.IsOpenImmersion.lift ιD (ι₂ ≫ q) hqr
  have hq₂ : q₂ ≫ ιD = ι₂ ≫ q := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hq₂f : IsFiniteMap q₂ := isFiniteMap_of_cartesian hqf ιD ι₂ q₂ hq₂ (by rw [hι₂, hιD]; rfl)
  have hq₂l : IsLocalIsomorphism q₂ := by
    refine isLocalIsomorphism_of_comp q₂ ιD ?_
    rw [hq₂]
    refine (isLocalIsomorphism_iff _).mpr ⟨?_, fun x ↦ ?_⟩
    · refine IsLocalHomeomorph.mk _ fun x ↦ ?_
      obtain ⟨W, hxW, hW⟩ := hqet (ι₂.base x) x.2
      have hjemb : IsOpenEmbedding (X₀.ofRestrict W.isOpenEmbedding ≫ q).base := hW.base_open
      have hWl : IsLocalHomeomorphOn q.base ((X₀.ofRestrict W.isOpenEmbedding).base '' Set.univ) :=
        IsLocalHomeomorphOn.of_comp_right (f := (X₀.ofRestrict W.isOpenEmbedding).base)
          (hjemb.isLocalHomeomorph.isLocalHomeomorphOn) (W.isOpenEmbedding.isLocalHomeomorph.isLocalHomeomorphOn)
      have hιl : IsLocalHomeomorph ι₂.base :=
        (inferInstance : LocallyRingedSpace.IsOpenImmersion ι₂).base_open.isLocalHomeomorph
      obtain ⟨φ, hφ, hφ'⟩ := hWl (ι₂.base x) ⟨⟨ι₂.base x, hxW⟩, trivial, rfl⟩
      obtain ⟨ψ, hψ, hψ'⟩ := hιl x
      refine ⟨ψ.trans φ, ?_, fun z _ ↦ ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        refine ⟨hψ, ?_⟩
        change ψ x ∈ φ.source
        rw [← hψ']
        exact hφ
      · change q.base (ι₂.base z) = φ (ψ z)
        exact (congrFun hφ' (ι₂.base z)).trans (congrArg φ (congrFun hψ' z))
    · obtain ⟨W, hxW, hW⟩ := hqet (ι₂.base x) x.2
      let j := X₀.ofRestrict W.isOpenEmbedding
      let x' : X₀.restrict W.isOpenEmbedding := ⟨ι₂.base x, hxW⟩
      have h1 : IsIso ((j ≫ q).stalkMap x') := inferInstance
      have h2 : (j ≫ q).stalkMap x' = q.stalkMap (j.base x') ≫ j.stalkMap x' := stalkMap_comp _ _ _
      rw [h2] at h1
      have h3 : IsIso (j.stalkMap x') := inferInstance
      have h4 : IsIso (q.stalkMap (j.base x')) :=
        @IsIso.of_isIso_comp_right _ _ _ _ _ (q.stalkMap (j.base x')) (j.stalkMap x') h3 h1
      have h5 : IsIso (q.stalkMap (ι₂.base x)) := h4
      have h6 : IsIso (ι₂.stalkMap x) := inferInstance
      have h7 : (ι₂ ≫ q).stalkMap x = q.stalkMap (ι₂.base x) ≫ ι₂.stalkMap x := stalkMap_comp _ _ _
      rw [h7]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h5 h6
  have hT2 := t2Space_restrict (partOver (ρ ≫ ω₁) hY₂a.isClosed)
  -- the extension over the open subset of `ℂᵈ`
  obtain ⟨E⟩ := hH d V hV δ hδ hδint _ (r₂ ≫ q₂) hT2 (hr₂f.comp hq₂f) (hr₂l.comp hq₂l)
  have hEn := E.isFiniteCovering.interior_preimage _ hD hδint
  let R := partOverι (ρ ≫ ω₁) hY₂a.isClosed ≫ ρ ≫ ω₁
  have hR : R = r₂ ≫ ι₂ := hr₂.symm
  have hRq : R ≫ q = (r₂ ≫ q₂) ≫ ιD := by rw [hR, Category.assoc, Category.assoc, hq₂]
  have hv : (E.e.hom ≫ R) ≫ q = partOverι E.p hD.isClosed ≫ E.p := by
    exact (Category.assoc _ _ _).trans ((congrArg (E.e.hom ≫ ·) hRq).trans E.e_comp)
  have hΔ : IsAnalyticSpaceOver ℂ (openModel V hV).toLocallyRingedSpace (openModel V hV).toSpecField :=
    SinCovering.isAnalyticSpaceOver_localModel _
  have hX₀q : IsAnalyticSpaceOver ℂ X₀ (q ≫ (openModel V hV).toSpecField) := by rw [hqs]; exact hX₀
  obtain ⟨⟨h, hh⟩, hhv⟩ := (bijective_restrict_of_isAnalyticSubset (p₁ := E.p) (p₂ := q) hΔ E.isAnalytic hX₀q hqf E.isNormal hD
    hEn).2 ⟨_, hv⟩
  have hhv' : partOverι E.p hD.isClosed ≫ h = E.e.hom ≫ R := congrArg Subtype.val hhv
  have hhset : h.base ⁻¹' (q.base ⁻¹' zeros hV δ) = E.p.base ⁻¹' zeros hV δ := by
    ext z
    have h1 : q.base (h.base z) = E.p.base z := base_congr hh z
    change q.base (h.base z) ∈ zeros hV δ ↔ E.p.base z ∈ zeros hV δ
    rw [h1]
  obtain ⟨i, hi⟩ := exists_iso_of_range_eq (partOverι h hY₂a.isClosed) (partOverι E.p hD.isClosed) (by
    rw [range_partOverι, range_partOverι, Set.preimage_compl, Set.preimage_compl, hhset])
  have hcomp : (i ≪≫ E.e).hom ≫ R = partOverι h hY₂a.isClosed ≫ h := by
    have h1 : i.hom ≫ partOverι E.p hD.isClosed ≫ h = partOverι h hY₂a.isClosed ≫ h := by rw [reassoc_of% hi]
    exact (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) hhv'.symm).trans h1)
  have hRl : IsLocalIsomorphism R := by
    rw [hR]
    exact hr₂l.comp (isLocalIsomorphism_of_isOpenImmersion ι₂)
  have hhf : IsFiniteMap h := isFiniteMap_of_comp h q (by rw [hh]; exact E.isFiniteCovering.isFiniteMap)
  have hhd : interior (h.base ⁻¹' (q.base ⁻¹' zeros hV δ)) = ∅ := by rw [hhset]; exact hEn
  have hEa : IsAnalyticSpaceOver ℂ E.X' (h ≫ ω ≫ s) := by
    have h1 : h ≫ ω ≫ s = E.p ≫ (openModel V hV).toSpecField := by rw [← hqs, ← Category.assoc, hh]
    rw [h1]
    exact E.isAnalytic
  exact ⟨
    { X' := E.X'
      p := h
      t2 := E.t2
      isAnalytic := hEa
      isNormal := E.isNormal
      isFiniteCovering := isFiniteCovering_of_part hhf hY₂a.isClosed hhd (i ≪≫ E.e) hcomp
        fun _ _ h' ↦ interior_preimage_of_isLocalIsomorphism hRl h'
      e := i ≪≫ E.e
      e_comp := hcomp }⟩

/-- XII.5.4 for étale coverings, from local parametrizations and the case of hypersurfaces in open subsets of `ℂᵈ`. -/
theorem grauertRemmertEtaleStatement_of_parametrization (hP : LocalParametrizationStatement)
    (hH : GrauertRemmertHypersurfaceStatement) : GrauertRemmertEtaleStatement := by
  intro X s hX hT2 hn Y hY hdense U' r₀ hU'T2 hr₀ hl
  have hrl : IsLocalIsomorphism (r₀ ≫ partOverι (𝟙 X) hY.isClosed) := hl.comp (isLocalIsomorphism_of_isOpenImmersion _)
  refine nonempty_normalExtension_of_local hX hY hdense r₀ (hX.of_isLocalIsomorphism hrl) (hn.of_isLocalIsomorphism hrl)
    ⟨hr₀, fun Y₁ _ hY₁ ↦ interior_preimage_of_isLocalIsomorphism hl hY₁⟩ fun y _ ↦ ?_
  obtain ⟨K⟩ := hP X s hX hT2 hn Y hY hdense y
  exact exists_local_extension_of_parametrization hX hn hH hY r₀ hr₀ hl K

/-- **XII.5.4 (the theorem of Grauert and Remmert), under two conditions**: local parametrizations exist, and the theorem holds for étale
coverings of the complement of a hypersurface in an open subset of `ℂᵈ`. Neither condition is proved here. SGA uses resolution of
singularities instead. -/
theorem grauertRemmertStatement_of_parametrization (hP : LocalParametrizationStatement)
    (hH : GrauertRemmertHypersurfaceStatement) : GrauertRemmertStatement :=
  grauertRemmertStatement_of_etale (grauertRemmertEtaleStatement_of_parametrization hP hH)

end SGA.SGA1.ExposeXII
