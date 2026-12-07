/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.LocalCharts

/-!
# SGA 3, Exposé XI, 4.2: the scheme of homomorphisms from a diagonalizable group

Let `G` be a smooth affine group over a noetherian affine scheme `Spec R`, and `M` a finitely generated commutative group.

* `isSheaf_homFunctor`: the functor `Hom(H, G)` is a sheaf for the topology fpqc.
* `isOpenChart_of_centralizersAgreeAt`: how to recognize an open chart of `Hom(H, G)`.
* `smooth_of_universal`, `isSeparated_of_universal`: a scheme locally of finite presentation that represents `Hom(H, G)` is smooth and separated.
* `exists_homScheme_spec`: 4.2 for `H = D(M)`. The functor `Hom(D(M), G)` is represented by a smooth and separated scheme over `Spec R`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXI

section General

variable {S : Scheme.{u}} {H H' G : Grp (Over S)} {T T' : Over S}

/-- Homomorphisms over `T` that agree near every point of `T` are equal. -/
lemma HomSections.ext_opens {φ ψ : HomSections H G T} (h : ∀ t : T.left, ∃ W : T.left.Opens, t ∈ W ∧ φ.res (openIncl W) = ψ.res (openIncl W)) :
    φ = ψ := by
  choose W htW hW using h
  let E : Sieve T :=
    { arrows Z k := φ.res k = ψ.res k
      downward_closed {Z Z'} k hk m := by rw [res_comp, hk, ← res_comp] }
  have hE : E ∈ SGA.SGA1.ExposeXI.fpqc S T := by
    rw [GrothendieckTopology.mem_over_iff]
    let 𝒰 : T.left.OpenCover := Scheme.openCoverOfIsOpenCover T.left W
      (TopologicalSpace.IsOpenCover.mk (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, htW z⟩))
    refine Scheme.zariskiTopology_le_fpqcTopology _ (Scheme.zariskiTopology.superset_covering ?_ 𝒰.mem_grothendieckTopology)
    rintro Z _ ⟨_, c, _, ⟨i⟩, rfl⟩
    rw [Sieve.overEquiv_iff]
    let c' : Over.mk ((c ≫ (W i).ι) ≫ T.hom) ⟶ Over.mk ((W i).ι ≫ T.hom) := Over.homMk c (Category.assoc _ _ _).symm
    have e : (Over.homMk (c ≫ (W i).ι) rfl : Over.mk ((c ≫ (W i).ι) ≫ T.hom) ⟶ T) = c' ≫ openIncl (W i) := rfl
    change φ.res (c' ≫ openIncl (W i)) = ψ.res (c' ≫ openIncl (W i))
    rw [res_comp, hW, ← res_comp]
  exact HomSections.ext_of_sieve E hE fun _ _ hk ↦ hk

/-- The functor `Hom(H, G)` is a sheaf for the topology fpqc. -/
theorem isSheaf_homFunctor : Presieve.IsSheaf (SGA.SGA1.ExposeXI.fpqc S) (homFunctor H G) := by
  intro T R hR x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).mp hx
  obtain ⟨ψ, hψ⟩ := HomSections.exists_glue R hR (fun T' f hf ↦ x f hf) fun T' T'' f hf g ↦ (hx' f g hf).symm
  refine ⟨ψ, fun T' f hf ↦ hψ f hf, fun ψ' hψ' ↦ ?_⟩
  exact HomSections.ext_of_sieve R hR fun T' f hf ↦ (hψ' f hf).trans (hψ f hf).symm

instance small_homFunctor (T : (Over S)ᵒᵖ) : Small.{u} ((homFunctor H G).obj T) := small_homSections (T := T.unop)

/-- Let `Z` represent `Hom(H', G)`, and `X` be an open subscheme of `Z`. Let `v` be a homomorphism `H ⟶ G` over `X`, whose restriction to `H'` is
the universal one. If the condition on centralizers holds for `v` at all points, then `v` is an open chart of `Hom(H, G)`. -/
theorem isOpenChart_of_centralizersAgreeAt (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') [Smooth G.X.hom] [IsSeparated G.X.hom]
    (w : H' ⟶ H) {Z X : Over S} (ζ : HomSections H' G Z) (hζ : ∀ (T : Over S) (φ : HomSections H' G T), ∃! f : T ⟶ Z, ζ.res f = φ)
    (i : X ⟶ Z) [IsOpenImmersion i.left] (v : HomSections H G X) (hv : precompSections w v = ζ.res i) (hcen : ∀ x, CentralizersAgreeAt w v x) :
    IsOpenChart (F := homFunctor H G) v := by
  intro T φ
  change HomSections H G T at φ
  obtain ⟨a, ha, -⟩ := hζ T (precompSections w φ)
  have hmi : Mono i := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i.left))
  -- the part of `T` which maps to `X`
  let O₁ : T.left.Opens := a.left ⁻¹ᵁ i.left.opensRange
  let T₁ : Over S := Over.mk (O₁.ι ≫ T.hom)
  let j₁ : T₁ ⟶ T := openIncl O₁
  have hr₁ : Set.range (O₁.ι ≫ a.left) ⊆ Set.range i.left := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let g₁ : T₁ ⟶ X := Over.homMk (IsOpenImmersion.lift i.left (O₁.ι ≫ a.left) hr₁) (by
    rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w a]
    rfl)
  have hg₁ : g₁ ≫ i = j₁ ≫ a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let v' : HomSections H G T₁ := v.res g₁
  let φ₁ : HomSections H G T₁ := φ.res j₁
  have hvφ : precompSections w v' = precompSections w φ₁ := by
    change (precompSections w v).res g₁ = (precompSections w φ).res j₁
    rw [hv, ← res_comp, hg₁, res_comp, ha]
  -- the part where the two homomorphisms agree
  let 𝒲 : Set T₁.left.Opens := {W | v'.res (openIncl W) = φ₁.res (openIncl W)}
  let O₂ : T₁.left.Opens := sSup 𝒲
  let T₂ : Over S := Over.mk (O₂.ι ≫ T₁.hom)
  have hO₂ : v'.res (openIncl O₂) = φ₁.res (openIncl O₂) := by
    refine HomSections.ext_opens fun t ↦ ?_
    let t₀ : (O₂ : Scheme.{u}) := t
    obtain ⟨(W : T₁.left.Opens), hW, htW⟩ := TopologicalSpace.Opens.mem_sSup.mp (show O₂.ι t₀ ∈ sSup 𝒲 from t₀.2)
    refine ⟨O₂.ι ⁻¹ᵁ W, htW, ?_⟩
    let l : Over.mk ((O₂.ι ⁻¹ᵁ W).ι ≫ T₂.hom) ⟶ Over.mk (W.ι ≫ T₁.hom) := Over.homMk (O₂.ι ∣_ W) (by
      change O₂.ι ∣_ W ≫ W.ι ≫ T₁.hom = (O₂.ι ⁻¹ᵁ W).ι ≫ O₂.ι ≫ T₁.hom
      rw [morphismRestrict_ι_assoc])
    have hl : openIncl (T := T₂) (O₂.ι ⁻¹ᵁ W) ≫ openIncl O₂ = l ≫ openIncl W := Over.OverMorphism.ext (morphismRestrict_ι O₂.ι W).symm
    have hW' : v'.res (openIncl W) = φ₁.res (openIncl W) := hW
    have h1 (χ : HomSections H G T₁) : (χ.res (openIncl O₂)).res (openIncl (T := T₂) (O₂.ι ⁻¹ᵁ W)) = (χ.res (openIncl W)).res l := by
      rw [← res_comp, ← res_comp, hl]
    exact (h1 v').trans ((congrArg (HomSections.res l) hW').trans (h1 φ₁).symm)
  let O : T.left.Opens := O₁.ι ''ᵁ O₂
  have hrl : Set.range O.ι ⊆ Set.range (O₂.ι ≫ O₁.ι) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  let l : Over.mk (O.ι ≫ T.hom) ⟶ T₂ := Over.homMk (IsOpenImmersion.lift (O₂.ι ≫ O₁.ι) O.ι hrl) (by
    have h1 := IsOpenImmersion.lift_fac (O₂.ι ≫ O₁.ι) O.ι hrl
    change IsOpenImmersion.lift (O₂.ι ≫ O₁.ι) O.ι hrl ≫ O₂.ι ≫ O₁.ι ≫ T.hom = O.ι ≫ T.hom
    rw [← Category.assoc O₂.ι, ← Category.assoc, h1])
  have hl : l ≫ openIncl O₂ ≫ j₁ = openIncl O := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨O, l ≫ openIncl O₂ ≫ g₁, ?_, fun T' f g' hfg ↦ ?_⟩
  · change v.res (l ≫ openIncl O₂ ≫ g₁) = φ.res (openIncl O)
    rw [res_comp, res_comp, ← hl, res_comp, res_comp]
    exact congrArg (HomSections.res l) hO₂
  · have hfg' : v.res g' = φ.res f := hfg
    have hga : g' ≫ i = f ≫ a := (hζ T' _).unique (y₁ := g' ≫ i) (y₂ := f ≫ a) (by
      rw [res_comp, ← hv, res_precompSections, hfg']) (by rw [res_comp, ha, res_precompSections])
    have hr : Set.range f.left ⊆ Set.range O₁.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      have h1 := congrArg (fun q : T' ⟶ Z ↦ q.left t) hga
      have h2 : i.left (g'.left t) = a.left (f.left t) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact h1
      exact ⟨g'.left t, h2⟩
    let f₁ : T' ⟶ T₁ := Over.homMk (IsOpenImmersion.lift O₁.ι f.left hr) (by
      change _ ≫ O₁.ι ≫ T.hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Over.w f])
    have hf₁ : f₁ ≫ j₁ = f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hf₁g : f₁ ≫ g₁ = g' := by
      rw [← cancel_mono i, Category.assoc, hg₁, ← Category.assoc, hf₁, hga]
    have hagree : v'.res f₁ = φ₁.res f₁ := by
      change (v.res g₁).res f₁ = (φ.res j₁).res f₁
      rw [← res_comp, ← res_comp, hf₁g, hf₁, hfg']
    have hr₂ : Set.range f₁.left ⊆ Set.range O₂.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      let c : Over.mk (T'.left.fromSpecResidueField t ≫ T'.hom) ⟶ T₁ := residuePoint t ≫ f₁
      have hc : c.left (closedPoint (T'.left.residueField t)) = f₁.left t := by
        change (T'.left.fromSpecResidueField t ≫ f₁.left) _ = _
        rw [Scheme.Hom.comp_apply, T'.left.fromSpecResidueField_apply]
      have h1 : v'.res (residuePoint (f₁.left t)) = φ₁.res (residuePoint (f₁.left t)) :=
        res_residuePoint_eq_of_field (k := T'.left.residueField t) _ c _ hc (by
          change v'.res (residuePoint t ≫ f₁) = φ₁.res (residuePoint t ≫ f₁)
          rw [res_comp, hagree, ← res_comp])
      obtain ⟨W, htW, hW⟩ := exists_res_eq_of_centralizersAgreeAt hH hH' w v' φ₁ (f₁.left t) hvφ h1 ((hcen _).res g₁ rfl)
      exact TopologicalSpace.Opens.mem_sSup.mpr ⟨W, hW, htW⟩
    let f₂ : T' ⟶ T₂ := Over.homMk (IsOpenImmersion.lift O₂.ι f₁.left hr₂) (by
      change _ ≫ O₂.ι ≫ T₁.hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Over.w f₁])
    have hf₂ : f₂ ≫ openIncl O₂ = f₁ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hr₃ : Set.range f.left ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine ⟨f₁.left t, ?_, ?_⟩
      · have := hr₂ ⟨t, rfl⟩
        rwa [Scheme.Opens.range_ι] at this
      · have h5 := congrArg (fun q : T' ⟶ T ↦ q.left t) hf₁
        exact h5
    let f' : T' ⟶ Over.mk (O.ι ≫ T.hom) := Over.homMk (IsOpenImmersion.lift O.ι f.left hr₃) (by
      change _ ≫ O.ι ≫ T.hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Over.w f])
    have hf' : f' ≫ openIncl O = f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    refine ⟨f', hf', ?_⟩
    have hm : Mono j₁ := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono O₁.ι))
    have h1 : f' ≫ l ≫ openIncl O₂ = f₁ := by
      rw [← cancel_mono j₁, Category.assoc, Category.assoc, hl, hf', hf₁]
    rw [← Category.assoc, ← Category.assoc, Category.assoc f', h1, hf₁g]

/-- A scheme `Y`, locally of finite presentation, that represents `Hom(H, G)` is smooth over `S`, if `H` is of multiplicative type and `G` is
smooth. -/
theorem smooth_of_universal (hH : IsMultiplicativeType H) [Smooth G.X.hom] {Y : Over S} [LocallyOfFinitePresentation Y.hom] (y : HomSections H G Y)
    (hy : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ) : Smooth Y.hom := by
  refine (smooth_iff_isFormallySmooth Y.hom).mpr fun A _ J hJ t (x₀ : nilOver t J ⟶ Y) ↦ ?_
  obtain ⟨φ, hφ⟩ := isFormallySmooth_homFunctor (G := G) hH J hJ t (y.res x₀)
  obtain ⟨x, hx, -⟩ := hy (Over.mk t) φ
  refine ⟨x, (hy _ _).unique (y₁ := nilIncl t J ≫ x) (y₂ := x₀) ?_ rfl⟩
  rw [res_comp, hx]
  exact hφ

/-- A scheme `Y` that represents `Hom(H, G)` is separated over `S`, if `H` is of multiplicative type and `G` is separated. -/
theorem isSeparated_of_universal (hH : IsMultiplicativeType H) [IsSeparated G.X.hom] {Y : Over S} (y : HomSections H G Y)
    (hy : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ) : IsSeparated Y.hom := by
  have := hH.isAffineHom
  let r₁ : (Y ⊗ Y) ⊗ H.X ⟶ G.X := y.app (fst _ _ ≫ fst _ _) (snd _ _)
  let r₂ : (Y ⊗ Y) ⊗ H.X ⟶ G.X := y.app (fst _ _ ≫ snd _ _) (snd _ _)
  obtain ⟨E, t, ht, h⟩ := exists_closed_equalizer (X := Y ⊗ Y) hH.isEssentiallyFree.isEssentiallyProjective (Z := G.X) r₁ r₂
  have hr₁ {W : Over S} (x : W ⟶ Y ⊗ Y) : x ▷ H.X ≫ r₁ = (y.res (x ≫ fst _ _)).app (fst _ _) (snd _ _) := by
    rw [HomSections.res_app, ← HomSections.app_comp]
    simp
  have hr₂ {W : Over S} (x : W ⟶ Y ⊗ Y) : x ▷ H.X ≫ r₂ = (y.res (x ≫ snd _ _)).app (fst _ _) (snd _ _) := by
    rw [HomSections.res_app, ← HomSections.app_comp]
    simp
  have hext {W : Over S} {φ ψ : HomSections H G W} (e : φ.app (fst W H.X) (snd _ _) = ψ.app (fst _ _) (snd _ _)) : φ = ψ :=
    HomSections.ext_app fun Z f x ↦ by
      have h1 (χ : HomSections H G W) : χ.app f x = lift f x ≫ χ.app (fst W H.X) (snd W H.X) := by
        rw [← χ.app_comp, lift_fst, lift_snd]
      rw [h1, h1, e]
  have hdiag {W : Over S} (x : W ⟶ Y ⊗ Y) : x ≫ fst _ _ = x ≫ snd _ _ ↔ ∃ x' : W ⟶ E, x' ≫ t = x := by
    rw [← h, hr₁, hr₂]
    constructor
    · intro e
      rw [e]
    · intro e
      exact (hy _ _).unique (y₁ := x ≫ fst _ _) (y₂ := x ≫ snd _ _) (hext e) rfl
  let δ : Y ⟶ Y ⊗ Y := lift (𝟙 Y) (𝟙 Y)
  obtain ⟨e, he⟩ := (hdiag δ).mp (by rw [lift_fst, lift_snd])
  have hm : Mono t := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono t.left))
  have h1 : e ≫ t ≫ fst _ _ = 𝟙 Y := by rw [reassoc_of% he, lift_fst]
  have h2 : (t ≫ fst _ _) ≫ e = 𝟙 E := by
    rw [← cancel_mono t, Category.assoc, he, Category.id_comp]
    have h3 : t ≫ fst _ _ = t ≫ snd _ _ := (hdiag t).mpr ⟨𝟙 E, Category.id_comp _⟩
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, h3]
  have hiso : IsIso e.left := ⟨(t ≫ fst _ _).left, congrArg CommaMorphism.left h1, congrArg CommaMorphism.left h2⟩
  refine ⟨?_⟩
  have e1 : pullback.diagonal Y.hom = e.left ≫ t.left := by
    have h4 : δ.left = e.left ≫ t.left := (congrArg CommaMorphism.left he).symm
    rw [← h4]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.diagonal_fst]
      exact (congrArg CommaMorphism.left (lift_fst (𝟙 Y) (𝟙 Y))).symm
    · rw [pullback.diagonal_snd]
      exact (congrArg CommaMorphism.left (lift_snd (𝟙 Y) (𝟙 Y))).symm
  rw [e1]
  infer_instance

end General

section Family

universe w

variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type w}

/-- An open chart stays one after an isomorphism. -/
lemma IsOpenChart.of_iso {X X' : Over S} {v : F.obj (op X)} (hv : IsOpenChart v) (e : X' ≅ X) : IsOpenChart (F.map e.hom.op v) := by
  intro T φ
  obtain ⟨O, g, hg, hO⟩ := hv φ
  refine ⟨O, g ≫ e.inv, ?_, fun T' f g' h ↦ ?_⟩
  · rw [map_map_op, Category.assoc, e.inv_hom_id, Category.comp_id, hg]
  · rw [map_map_op] at h
    obtain ⟨f', hf', hf''⟩ := hO f (g' ≫ e.hom) h
    refine ⟨f', hf', ?_⟩
    rw [← Category.assoc, hf'', Category.assoc, e.hom_inv_id, Category.comp_id]

variable [∀ T, Small.{u} (F.obj T)]

/-- The index set of the charts which are open subschemes of the schemes `Z n`. -/
abbrev ChartIndex (F : (Over S)ᵒᵖ ⥤ Type w) [∀ T, Small.{u} (F.obj T)] (Z : ℕ → Over S) : Type u :=
  Σ (n : ℕ) (W : (Z n).left.Opens), Shrink.{u} {v : F.obj (op (Over.mk (W.ι ≫ (Z n).hom))) // IsOpenChart v}

/-- Let `F` be a sheaf for the topology fpqc, and `Z n` a sequence of schemes, locally of finite type over `S`. Suppose that every section of `F` over
the residue field of a point comes from an open chart which is an open subscheme of some `Z n`. Then `F` is represented by a scheme, locally of finite
type over `S`. -/
theorem exists_representing_of_family (hF : Presieve.IsSheaf (SGA.SGA1.ExposeXI.fpqc S) F) (Z : ℕ → Over S) (hZ : ∀ n, LocallyOfFiniteType (Z n).hom)
    (hcov : ∀ ⦃T : Over S⦄ (φ : F.obj (op T)) (t : T.left), ∃ (n : ℕ) (X : Over S) (i : X ⟶ Z n) (v : F.obj (op X))
      (g : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ X), IsOpenImmersion i.left ∧ IsOpenChart v ∧
        F.map g.op v = F.map (residuePoint t).op φ) :
    ∃ (Y : Over S) (y : F.obj (op Y)), LocallyOfFiniteType Y.hom ∧ ∀ (T : Over S) (φ : F.obj (op T)), ∃! f : T ⟶ Y, F.map f.op y = φ := by
  let X (j : ChartIndex F Z) : Over S := Over.mk (j.2.1.ι ≫ (Z j.1).hom)
  let v (j : ChartIndex F Z) : F.obj (op (X j)) := ((equivShrink _).symm j.2.2).1
  obtain ⟨Y, y, hy, hopen, hcovY⟩ := exists_representing_of_charts hF X v (fun j ↦ ((equivShrink _).symm j.2.2).2) fun T φ t ↦ by
    obtain ⟨n, X', i, v', g, hi, hv', hg⟩ := hcov φ t
    let W : (Z n).left.Opens := i.left.opensRange
    let e : Over.mk (W.ι ≫ (Z n).hom) ≅ X' := Over.isoMk i.left.isoOpensRange.symm (by
      change i.left.isoOpensRange.inv ≫ X'.hom = W.ι ≫ (Z n).hom
      rw [← Over.w i, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    let j : ChartIndex F Z := ⟨n, W, equivShrink _ ⟨F.map e.hom.op v', hv'.of_iso e⟩⟩
    have hj : v j = F.map e.hom.op v' := congrArg Subtype.val ((equivShrink _).symm_apply_apply _)
    refine ⟨j, g ≫ e.inv, ?_⟩
    rw [hj, map_map_op, Category.assoc, e.inv_hom_id, Category.comp_id, hg]
  refine ⟨Y, y, ?_, fun T φ ↦ ?_⟩
  · choose j g x hx hg using hcovY
    have hgo (z : Y.left) : IsOpenImmersion (g z).left := by
      obtain ⟨g', hg', h'⟩ := hopen (j z)
      have : g z = g' := (hy _).1 ((hg z).trans h'.symm)
      rw [this]
      exact hg'
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFiniteType) (fun z : Y.left ↦ (g z).left.opensRange)
      (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, x z, hx z⟩)).mpr fun z ↦ ?_
    have h1 : (g z).left.opensRange.ι ≫ Y.hom = (g z).left.isoOpensRange.inv ≫ (X (j z)).hom := by
      rw [← Over.w (g z), ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [h1]
    have := hZ (j z).1
    have h2 : LocallyOfFiniteType (X (j z)).hom := inferInstanceAs (LocallyOfFiniteType ((j z).2.1.ι ≫ _))
    infer_instance
  · obtain ⟨f, hf⟩ := (hy T).2 φ
    exact ⟨f, hf, fun g hg ↦ (hy T).1 (hg.trans hf.symm)⟩

end Family

section Spec

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M N : Type u} [CommGroup M] [CommGroup N]

/-- A homomorphism `v` from `D(M)` over an open subscheme `Spec D` of the scheme of homomorphisms `D(N) ⟶ G`, which extends the universal one, is an
open chart near a field-valued point where the condition on centralizers holds. -/
lemma exists_chart_near [Smooth (specGrp R C).X.hom] [Finite N] (q : M →* N) {k : Type u} [Field k] [Algebra R k] {D : Type u} [CommRing D]
    [Algebra R D] (i : specOver R D ⟶ specOver R (HomAlg R C N)) [IsOpenImmersion i.left] (v : DiagHom M C (specOver R D))
    (hv : precompSections (diagMap R q) v = (univHom R C N).res i) (p : specOver R k ⟶ specOver R D)
    (hcen : ∀ ⦃Z : Over (Spec (.of R))⦄ (f : Z ⟶ specOver R k) (g : Z ⟶ (specGrp R C).X),
      Centralizes (precompSections (diagMap R q) (v.res p)) f g → Centralizes (v.res p) f g) :
    ∃ (X : Over (Spec (.of R))) (i' : X ⟶ specOver R (HomAlg R C N)) (v' : DiagHom M C X) (g : specOver R k ⟶ X),
      IsOpenImmersion i'.left ∧ IsOpenChart (F := homFunctor (specGrp R (MonoidAlgebra R M)) (specGrp R C)) v' ∧ v'.res g = v.res p := by
  have hsep : IsSeparated (specGrp R C).X.hom := inferInstanceAs (IsSeparated (Spec.map _))
  let Y : Over (Spec (.of R)) := specOver R D
  let t : Y.left := p.left (closedPoint k)
  have ht : CentralizersAgreeAt (diagMap R q) v t :=
    centralizersAgreeAt_of_field (isMultiplicativeType_specGrp R M) (isMultiplicativeType_specGrp R N) v _ p t rfl hcen
  obtain ⟨W, htW, hW⟩ := ht.exists_opens
  have hWi : IsOpenImmersion (openIncl W ≫ i).left := inferInstanceAs (IsOpenImmersion (W.ι ≫ i.left))
  have hr : Set.range p.left ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have hy : y = closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    rw [hy]
    exact htW
  let g : specOver R k ⟶ Over.mk (W.ι ≫ Y.hom) := Over.homMk (IsOpenImmersion.lift W.ι p.left hr) (by
    change _ ≫ W.ι ≫ Y.hom = _
    rw [IsOpenImmersion.lift_fac_assoc, Over.w p])
  have hg : g ≫ openIncl W = p := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨Over.mk (W.ι ≫ Y.hom), openIncl W ≫ i, v.res (openIncl W), g, hWi, ?_, ?_⟩
  · refine isOpenChart_of_centralizersAgreeAt (isMultiplicativeType_specGrp R M) (isMultiplicativeType_specGrp R N) (diagMap R q) (univHom R C N)
      existsUnique_univHom (openIncl W ≫ i) _ ?_ fun x ↦ ?_
    · exact (congrArg (HomSections.res (openIncl W)) hv).trans (res_comp i (openIncl W) (univHom R C N)).symm
    · exact (hW (W.ι x) x.2).res (openIncl W) rfl
  · rw [← res_comp, hg]

/-- The scheme of homomorphisms from `D(M / M ^ (n + 1))`. -/
noncomputable def torsionScheme (R : Type u) [CommRing R] (C : Type u) [CommRing C] [HopfAlgebra R C] (M : Type u) [CommGroup M] [Group.FG M]
    (n : ℕ) : Over (Spec (.of R)) :=
  have : Finite (PowQuot M (n + 1)) := finite_powQuot n.succ_pos
  specOver R (HomAlg R C (PowQuot M (n + 1)))

lemma locallyOfFiniteType_torsionScheme [Group.FG M] [Algebra.FiniteType R C] (n : ℕ) : LocallyOfFiniteType (torsionScheme R C M n).hom := by
  have : Finite (PowQuot M (n + 1)) := finite_powQuot n.succ_pos
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := R) (B := HomAlg R C (PowQuot M (n + 1)))).mpr inferInstance

/-- Every homomorphism `D(M) ⟶ G` over a field is a point of an open chart, which is an open subscheme of one of the schemes of homomorphisms
from `D(M / M ^ n)`. -/
theorem exists_chart_of_field [IsNoetherianRing R] [Algebra.FiniteType R C] [Smooth (specGrp R C).X.hom] [Group.FG M] {k : Type u} [Field k]
    [Algebra R k] (ξ : DiagHom M C (specOver R k)) : ∃ (n : ℕ) (X : Over (Spec (.of R))) (i : X ⟶ torsionScheme R C M n) (v : DiagHom M C X)
      (g : specOver R k ⟶ X), IsOpenImmersion i.left ∧ IsOpenChart (F := homFunctor (specGrp R (MonoidAlgebra R M)) (specGrp R C)) v ∧ v.res g = ξ := by
  obtain ⟨n, hn, hfin, f, p, v, hv, hv', hcen⟩ := exists_localChart ξ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi : IsOpenImmersion (specHom (IsScalarTower.toAlgHom R (HomAlg R C (PowQuot M (n + 1))) (Localization.Away f))).left :=
    IsOpenImmersion.of_isLocalization f
  obtain ⟨X, i, v', g, h1, h2, h3⟩ := exists_chart_near (powProj M (n + 1)) _ v hv' (specHom p) (by
    rw [hv]
    exact hcen)
  exact ⟨n, X, i, v', g, h1, h2, h3.trans hv⟩

variable (R C M) in
/-- XI 4.2 for `H = D(M)`, over a noetherian affine base: let `R` be noetherian, `G = Spec C` a smooth affine group over `Spec R`, and `M` a finitely
generated commutative group. The functor `Hom(D(M), G)` is represented by a scheme which is smooth and separated over `Spec R`. (SGA: `H` is any group
of multiplicative type and of finite type, over any base.) -/
theorem exists_homScheme_spec [IsNoetherianRing R] [Algebra.FiniteType R C] [Smooth (specGrp R C).X.hom] [Group.FG M] :
    ∃ (Y : Over (Spec (.of R))) (y : DiagHom M C Y), Smooth Y.hom ∧ IsSeparated Y.hom ∧
      ∀ (T : Over (Spec (.of R))) (φ : DiagHom M C T), ∃! f : T ⟶ Y, y.res f = φ := by
  have hsep : IsSeparated (specGrp R C).X.hom := inferInstanceAs (IsSeparated (Spec.map _))
  have hsmall (T : (Over (Spec (.of R)))ᵒᵖ) : Small.{u} ((homFunctor (specGrp R (MonoidAlgebra R M)) (specGrp R C)).obj T) := small_homFunctor T
  obtain ⟨Y, y, hft, hy⟩ := exists_representing_of_family (F := homFunctor (specGrp R (MonoidAlgebra R M)) (specGrp R C)) isSheaf_homFunctor
    (torsionScheme R C M) locallyOfFiniteType_torsionScheme fun T φ t ↦ by
      let ρ : CommRingCat.of R ⟶ T.left.residueField t := Spec.preimage (T.left.fromSpecResidueField t ≫ T.hom)
      let : Algebra R (T.left.residueField t) := ρ.hom.toAlgebra
      have hρ : Spec.map ρ = T.left.fromSpecResidueField t ≫ T.hom := Spec.map_preimage _
      let e : specOver R (T.left.residueField t) ⟶ Over.mk (T.left.fromSpecResidueField t ≫ T.hom) := Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ T.left.fromSpecResidueField t ≫ T.hom = Spec.map ρ
        rw [Category.id_comp, hρ])
      let e' : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ specOver R (T.left.residueField t) := Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ Spec.map ρ = T.left.fromSpecResidueField t ≫ T.hom
        rw [Category.id_comp, hρ])
      have he : e' ≫ e = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
      obtain ⟨n, X, i, v, g, hi, hv, hg⟩ := exists_chart_of_field (R := R) (C := C) (M := M) (k := T.left.residueField t)
        (HomSections.res (e ≫ residuePoint t) φ)
      refine ⟨n, X, i, v, e' ≫ g, hi, hv, ?_⟩
      change v.res (e' ≫ g) = HomSections.res (residuePoint t) φ
      rw [res_comp, hg, ← res_comp, reassoc_of% he]
  have hy' (T : Over (Spec (.of R))) (φ : DiagHom M C T) : ∃! f : T ⟶ Y, HomSections.res f y = φ := hy T φ
  have hfp : LocallyOfFinitePresentation Y.hom := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hft
  exact ⟨Y, y, smooth_of_universal (isMultiplicativeType_specGrp R M) y hy', isSeparated_of_universal (isMultiplicativeType_specGrp R M) y hy', hy'⟩

end Spec

end SGA.SGA3.ExposeXI
