/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.SteinFactorizationLocalIsoProof
import SGA.SGA1.ExposeIX.TopologicalInvariance
import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusDescentStein

/-!
# SGA 1, IX.6.5 over a locally noetherian base

Theorem IX.6.5: let `f : X ⟶ S` be proper, surjective, with geometrically connected fibres,
`p : X' ⟶ X` proper, `s ∈ S` and `F'₁` the connected component of a point `x'` of the fibre
`X'_s`. There exist an open neighbourhood `X'₁` of `F'₁`, an étale `S`-scheme `S'₁` and an
`X`-isomorphism `X'₁ ≅ S'₁ ×_S X` if and only if `X'` is étale over `X` at the points of `F'₁`
and `F'₁` is a geometrically trivial covering of `X_s`.

SGA deduces it from IX.6.6 by the Stein factorization `X ⟶ T ⟶ S` of `f`: `T ⟶ S` is finite,
surjective and radicial (the fibres of `f` are geometrically connected), so the fibres of `X'`
over `s` and over the point `t ∈ T` above `s` have the same underlying set and the hypotheses
pass to `X ⟶ T`, which satisfies `f'_* 𝒪_X = 𝒪_T`; IX.6.6 gives `X'₁ ≅ T'₁ ×_T X` with `T'₁`
étale over `T`, and IX.4.10 (topological invariance of the étale site) gives `T'₁ ≅ S'₁ ×_S T`.

* `exists_iso_pullback_of_universallyInjective_fromNormalization`: the sufficiency, for `S`
  locally noetherian, given that `T ⟶ S` is universally injective;
* `localProperDescent_iff_of_isLocallyNoetherian`: IX.6.5 for `S` locally noetherian (`T ⟶ S` is
  universally injective by [Stacks, Tag 0EXH],
  `AlgebraicGeometry.universallyInjective_fromNormalization`; the necessity is
  `localProperDescent_mp`).

`LocalProperDescentStatement` itself (over an arbitrary base, `f` and `p` of finite presentation)
is proved in `SGA.SGA1.ExposeIX.LocalProperDescentGeneral` (`localProperDescentStatement`), by a
noetherian model and IX.6.6 (`SGA.SGA1.ExposeIX.LocalProperDescentModel`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section Fibre

variable {X X' T S : Scheme.{u}}

/-- The fibre of `X' ⟶ X ⟶ S` at `s` is the inverse image of `X'` on the fibre `X_s`. -/
lemma isPullback_fiberι_fiberMap (f : X ⟶ S) (p : X' ⟶ X) (s : S) :
    IsPullback ((p ≫ f).fiberι s) (fiberMap p f s) p (f.fiberι s) :=
  (IsPullback.of_hasPullback p (f.fiberι s)).of_iso (fiberMapIso f p s) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, fiberMapIso_hom_fiberι])
    (by rw [Iso.refl_hom, Category.comp_id, fiberMapIso_hom_fiberMap]) (by simp) (by simp)

/-- For `b = a ≫ τ`, the morphism from the fibre of `a` at `t` to the fibre of `b` at `τ t`. -/
noncomputable def fiberChange (a : X ⟶ T) (τ : T ⟶ S) (b : X ⟶ S) (hb : a ≫ τ = b) (t : T) :
    a.fiber t ⟶ b.fiber (τ t) :=
  pullback.lift (a.fiberι t) (a.fiberToSpecResidueField t ≫ Spec.map (τ.residueFieldMap t))
    (by rw [← hb, Scheme.Hom.fiber_fac_assoc, Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField])

@[reassoc (attr := simp)]
lemma fiberChange_fiberι (a : X ⟶ T) (τ : T ⟶ S) (b : X ⟶ S) (hb : a ≫ τ = b) (t : T) :
    fiberChange a τ b hb t ≫ b.fiberι (τ t) = a.fiberι t :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberChange_fiberToSpecResidueField (a : X ⟶ T) (τ : T ⟶ S) (b : X ⟶ S) (hb : a ≫ τ = b)
    (t : T) : fiberChange a τ b hb t ≫ b.fiberToSpecResidueField (τ t) =
      a.fiberToSpecResidueField t ≫ Spec.map (τ.residueFieldMap t) :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of `X' ⟶ T` at `t` is the inverse image of the fibre of `X' ⟶ S` at `τ t` on the
fibre `X_t ⟶ X_{τ t}`, for `X ⟶ T ⟶ S`. -/
lemma isPullback_fiberChange (f' : X ⟶ T) (τ : T ⟶ S) (f : X ⟶ S) (hf : f' ≫ τ = f)
    (p : X' ⟶ X) (t : T) :
    IsPullback (fiberChange (p ≫ f') τ (p ≫ f) (by rw [Category.assoc, hf]) t)
      (fiberMap p f' t) (fiberMap p f (τ t)) (fiberChange f' τ f hf t) := by
  have e₁ : ∀ {A B U : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ U) (t : U),
      fiberMap a b t ≫ b.fiberι t = (a ≫ b).fiberι t ≫ a := fun _ _ _ ↦ pullback.lift_fst _ _ _
  have e₂ : ∀ {A B U : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ U) (t : U),
      fiberMap a b t ≫ b.fiberToSpecResidueField t = (a ≫ b).fiberToSpecResidueField t :=
    fun _ _ _ ↦ (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine IsPullback.of_right (h₁₂ := (p ≫ f).fiberι (τ t)) (h₂₂ := f.fiberι (τ t)) ?_ ?_
    (isPullback_fiberι_fiberMap f p (τ t))
  · rw [fiberChange_fiberι, fiberChange_fiberι]
    exact isPullback_fiberι_fiberMap f' p t
  · apply pullback.hom_ext
    · change (_ ≫ _) ≫ f.fiberι _ = (_ ≫ _) ≫ f.fiberι _
      rw [Category.assoc, e₁, fiberChange_fiberι_assoc, Category.assoc, fiberChange_fiberι, e₁]
    · change (_ ≫ _) ≫ f.fiberToSpecResidueField _ = (_ ≫ _) ≫ f.fiberToSpecResidueField _
      rw [Category.assoc, e₂, fiberChange_fiberToSpecResidueField, Category.assoc,
        fiberChange_fiberToSpecResidueField, reassoc_of% e₂]

end Fibre

section Reduction

variable {X X' S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- **IX.6.5, sufficiency, over a locally noetherian base**, given that the second factor
`T ⟶ S` of the Stein factorization of `f` is universally injective (which holds when `f` has
geometrically connected fibres). Let `f : X ⟶ S` be proper and surjective, `p : X' ⟶ X` proper,
`s ∈ S` and `F'₁` the connected component of a point `x'` of the fibre `X'_s`. If `X'` is étale
over `X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering of `X_s`, then there
are an open neighbourhood `X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and an
`X`-isomorphism `X'₁ ≅ S'₁ ×_S X`. -/
theorem exists_iso_pullback_of_universallyInjective_fromNormalization [IsLocallyNoetherian S]
    (f : X ⟶ S) (p : X' ⟶ X) [IsProper f] [Surjective f] [IsProper p]
    [UniversallyInjective f.fromNormalization] (s : S) (x' : X') (hx' : (p ≫ f) x' = s)
    (hp : ∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
      ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s))
    (hWim : (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x')
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField s)
      (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) :
    ∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
      connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
        e.hom ≫ pullback.snd t f = U.ι ≫ p := by
  have hff : f.toNormalization ≫ f.fromNormalization = f :=
    Scheme.Hom.toNormalization_fromNormalization f
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, f.toNormalization (p x') = t₀ := ⟨_, rfl⟩
  have hs : f.fromNormalization t₀ = s := by
    rw [← ht₀, ← Scheme.Hom.comp_apply, hff, ← hx']
    rfl
  subst hs
  have : IsFinite f.fromNormalization := Stacks.SteinFactorization.isFinite_fromNormalization f
  have : IsProper f.toNormalization := Stacks.SteinFactorization.isProper_toNormalization f
  have : IsLocallyNoetherian f.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization
  have : Surjective f.fromNormalization := by
    rw [← hff] at *
    exact Surjective.of_comp f.toNormalization f.fromNormalization
  have hc : IsIso f.toNormalization.c := Stacks.SteinFactorization.isIso_c_toNormalization f
  have hf' : ∀ U : f.normalization.Opens, IsIso (f.toNormalization.app U) := fun U ↦
    inferInstanceAs (IsIso (f.toNormalization.c.app _))
  -- the fibres of `X'` over `s` and over `t₀` have the same points
  have hset : (p ≫ f) ⁻¹' {f.fromNormalization t₀} = (p ≫ f.toNormalization) ⁻¹' {t₀} := by
    ext y
    change (p ≫ f) y = _ ↔ (p ≫ f.toNormalization) y = _
    have h₁ : (p ≫ f) y = f.fromNormalization ((p ≫ f.toNormalization) y) := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply f.toNormalization,
        hff]
    rw [h₁]
    exact f.fromNormalization.injective.eq_iff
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
    steinFactorizationLocalIsoStatement f.toNormalization p hf' t₀ x' ht₀ hp' W₀ hW' hWim' hgt'
  -- IX.4.10: `T₁` comes from an étale `S`-scheme
  have := essSurj_pullback_etale_of_isFinite f.fromNormalization
  obtain ⟨T₂, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := MorphismProperty.Over.pullback @Etale ⊤ f.fromNormalization)
    (MorphismProperty.Over.mk ⊤ t₁ ht₁)
  have hi : i.hom.left ≫ t₁ = pullback.snd T₂.hom f.fromNormalization :=
    MorphismProperty.Over.w i.hom
  have : IsIso i.hom.left :=
    inferInstanceAs (IsIso ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).map i.hom))
  have sq₁ : IsPullback (e.hom ≫ pullback.fst t₁ f.toNormalization) (U.ι ≫ p) t₁
      f.toNormalization := by
    have := (IsPullback.of_horiz_isIso (fst := e.hom) (snd := U.ι ≫ p)
      (f := pullback.snd t₁ f.toNormalization) (g := 𝟙 X)
        ⟨by rw [he, Category.comp_id]⟩).paste_horiz
          (IsPullback.of_hasPullback t₁ f.toNormalization)
    rwa [Category.id_comp] at this
  have sq₂ : IsPullback (inv i.hom.left ≫ pullback.fst T₂.hom f.fromNormalization) t₁ T₂.hom
      f.fromNormalization := by
    have := (IsPullback.of_horiz_isIso (fst := inv i.hom.left) (snd := t₁)
      (f := pullback.snd T₂.hom f.fromNormalization) (g := 𝟙 _)
      ⟨by rw [Category.comp_id, IsIso.inv_comp_eq, hi]⟩).paste_horiz
        (IsPullback.of_hasPullback T₂.hom f.fromNormalization)
    rwa [Category.id_comp] at this
  have sq := sq₁.paste_horiz sq₂
  rw [hff] at sq
  refine ⟨U, T₂.left, T₂.hom, sq.isoPullback, ?_, T₂.prop, sq.isoPullback_hom_snd⟩
  rw [hcomp]
  exact hU

/-- **IX.6.5 over a locally noetherian base.** Let `f : X ⟶ S` be proper and surjective with
geometrically connected fibres, `S` locally noetherian, `p : X' ⟶ X` proper, `s ∈ S` and `F'₁`
the connected component of a point `x'` of the fibre `X'_s`. There exist an open neighbourhood
`X'₁` of `F'₁` in `X'`, an étale `S`-scheme `S'₁` and an `X`-isomorphism `X'₁ ≅ S'₁ ×_S X` if and
only if `X'` is étale over `X` at the points of `F'₁` and `F'₁` is a geometrically trivial covering
of `X_s` (an open `W` of the fibre `X'_s` with underlying set `F'₁`).

This is `LocalProperDescentStatement` for `S` locally noetherian (where finite presentation is
automatic); SGA's statement over an arbitrary base is `localProperDescentStatement`. -/
theorem localProperDescent_iff_of_isLocallyNoetherian [IsLocallyNoetherian S] (f : X ⟶ S)
    (p : X' ⟶ X) [IsProper f] [Surjective f] [GeometricallyConnected f] [IsProper p] (s : S)
    (x' : X') (hx' : (p ≫ f) x' = s) :
    (∃ (U : X'.Opens) (T : Scheme.{u}) (t : T ⟶ S) (e : (U : Scheme.{u}) ≅ pullback t f),
        connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ⊆ U ∧ Etale t ∧
          e.hom ≫ pullback.snd t f = U.ι ≫ p) ↔
      ((∀ y ∈ connectedComponentIn ((p ≫ f) ⁻¹' {s}) x',
          ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
        ∃ (W : ((p ≫ f).fiber s).Opens) (hW : FEt (W.ι ≫ fiberMap p f s)),
          (p ≫ f).fiberι s '' W = connectedComponentIn ((p ≫ f) ⁻¹' {s}) x' ∧
          IsGeometricallyTrivial (f.fiberToSpecResidueField s)
            (MorphismProperty.Over.mk ⊤ (W.ι ≫ fiberMap p f s) hW)) := by
  have : UniversallyInjective f.fromNormalization :=
    AlgebraicGeometry.universallyInjective_fromNormalization f
  exact ⟨localProperDescent_mp f p s x' hx', fun ⟨hp, W, hW, hWim, hgt⟩ ↦
    exists_iso_pullback_of_universallyInjective_fromNormalization f p s x' hx' hp W hW hWim hgt⟩

end Reduction

end SGA.SGA1.ExposeIX
