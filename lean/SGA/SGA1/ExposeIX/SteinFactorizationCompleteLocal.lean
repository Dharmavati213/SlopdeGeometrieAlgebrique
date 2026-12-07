/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ExactSequenceCompleteLocal
import SGA.Foundations.CommAlg.PurityScheme
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.FlatBaseChange

/-!
# SGA 1, IX.6.6 over a complete local base

Corollary IX.6.6: let `f : X ⟶ S` be a proper morphism of locally noetherian schemes with
`f_* 𝒪_X = 𝒪_S`, `X'` proper over `X`, `X' ⟶ S' ⟶ S` the Stein factorization of `X' ⟶ S`, and
`s' ∈ S'` a point over `s ∈ S`, corresponding to a connected component `F'₁` of the fibre `X'_s`.
Then `X' ⟶ X ×_S S'` is an isomorphism over an open neighbourhood of `s'` étale over `S` if and
only if `X'` is étale over `X` at the points of `F'₁` and `F'₁` is a geometrically trivial
covering of `X_s`.

SGA reduces the statement to the case where `S` is the spectrum of a complete noetherian local
ring, `s` its closed point and `X'` is connected, so that `F'₁` is the whole closed fibre of `X'`
and the neighbourhood of `s'` is `S'`. This file proves that case, which is where IX.1.10 is used,
with "`X'` connected" replaced by the hypotheses on the whole closed fibre:

* `etale_of_forall_closedPoint`: over a local base, a morphism from a scheme universally closed
  over the base which is étale at the points of the closed fibre is étale;
* `exists_iso_pullback_of_isGeometricallyTrivial_closedFibre`: if `X'` is proper over `X`, étale
  over `X` at the points of its closed fibre, and this fibre is a geometrically trivial covering
  of the closed fibre of `X`, then `X' ≅ T ×_S X` for an étale covering `T` of `S` (IX.1.10, full
  faithfulness, in the form `mem_essImage_iff_isGeometricallyTrivial_closedFibre`);
* `isIso_normalizationDesc_of_iso_pullback`: if `f_* 𝒪_X = 𝒪_S` and `T` is finite and flat over
  `S`, then `T ×_S X ⟶ T ⟶ S` is the Stein factorization of `T ×_S X ⟶ S` (flat base change,
  [Stacks, Tag 02KH], and the universal property of the relative normalization);
* `etale_fromNormalization_and_isIso_steinComparison_iff`: IX.6.6 in the case above.

The Stein factorization of a proper `h : X' ⟶ S` is `h.toNormalization`, `h.fromNormalization`
(mathlib's relative normalization of `S` in `X'`, which is `Spec_S h_* 𝒪_{X'}` for `h` proper and
`S` locally noetherian: [Stacks, Tag 03H0], `Stacks.SteinFactorization.IsSteinFactorization`).

The general statement is `SGA.SGA1.ExposeIX.SteinFactorizationLocalIsoStatement`
(`SGA.SGA1.ExposeIX.SteinFactorizationLocalIso`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty IsLocalRing

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section Fibre

variable {X X' S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X) (s : S)

/-- The fibre of `X' ⟶ X ⟶ S` at `s` is the inverse image of `X'` on the fibre `X_s`. -/
noncomputable def fiberMapIso : pullback p (f.fiberι s) ≅ (p ≫ f).fiber s :=
  pullbackRightPullbackFstIso f (S.fromSpecResidueField s) p

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma fiberMapIso_hom_fiberMap :
    (fiberMapIso f p s).hom ≫ fiberMap p f s = pullback.snd p (f.fiberι s) := by
  apply pullback.hom_ext
  · simp only [fiberMapIso, fiberMap, Category.assoc, pullback.lift_fst,
      pullbackRightPullbackFstIso_hom_fst_assoc]
    exact pullback.condition
  · simp only [fiberMapIso, fiberMap, Category.assoc, pullback.lift_snd, Category.comp_id,
      pullbackRightPullbackFstIso_hom_snd]
    rfl

@[reassoc]
lemma fiberMapIso_hom_fiberι :
    (fiberMapIso f p s).hom ≫ (p ≫ f).fiberι s = pullback.fst p (f.fiberι s) :=
  pullbackRightPullbackFstIso_hom_fst _ _ _

variable {p} in
/-- The morphism of fibres induced by an étale covering is an étale covering. -/
lemma finiteEtaleHom_fiberMap (hp : FEt p) : FEt (fiberMap p f s) := by
  have h : FEt (pullback.snd p (f.fiberι s)) := MorphismProperty.pullback_snd _ _ hp
  rw [← fiberMapIso_hom_fiberMap] at h
  exact (MorphismProperty.cancel_left_of_respectsIso FEt _ _).mp h

variable {p} in
/-- The covering of the fibre `X_s` induced by an étale covering `X'` of `X`, as the fibre of
`X' ⟶ S` or as the inverse image of `X'` on `X_s`. -/
noncomputable def fiberMapOverIso (hp : FEt p) (hW : FEt (fiberMap p f s)) :
    (pb (f.fiberι s)).obj (MorphismProperty.Over.mk ⊤ p hp) ≅
      MorphismProperty.Over.mk ⊤ (fiberMap p f s) hW :=
  MorphismProperty.Over.isoMk (fiberMapIso f p s) (fiberMapIso_hom_fiberMap f p s)

end Fibre

section Etale

variable {R : Type u} [CommRing R] [IsLocalRing R] {X X' : Scheme.{u}}

/-- IX.6.6, a step of the proof: let `X'` be universally closed (for instance proper) over the
spectrum of a local ring. A morphism `p : X' ⟶ X` which is étale at the points of the closed fibre
of `X'` is étale, since the set of points where `p` is étale is open. -/
theorem etale_of_forall_closedPoint (g : X' ⟶ Spec (.of R)) [UniversallyClosed g] (p : X' ⟶ X)
    (hp : ∀ y : X', g y = closedPoint R → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) :
    Etale p := by
  let E : X'.Opens := ⨆ V : {V : X'.Opens // Etale (V.ι ≫ p)}, V.1
  have hE : (⨆ V : {V : X'.Opens // Etale (V.ι ≫ p)}, V.1) = ⊤ := by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : X', y ∉ E := by
      by_contra h
      exact hne (eq_top_iff.mpr fun y _ ↦ not_not.mp fun hy ↦ h ⟨y, hy⟩)
    have hcl : IsClosed (g '' (E : Set X')ᶜ) := g.isClosedMap _ E.isOpen.isClosed_compl
    have hmem : closedPoint R ∈ g '' (E : Set X')ᶜ :=
      (specializes_closedPoint (g y)).mem_closed hcl ⟨y, hy, rfl⟩
    obtain ⟨y', hy', hgy'⟩ := hmem
    obtain ⟨V, hyV, hV⟩ := hp y' hgy'
    exact hy' (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hyV⟩)
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) _ hE).mpr fun V ↦ V.2

end Etale

section Normalization

variable {S X X' T : Scheme.{u}}

/-- IX.6.6, a step of the proof ("`h_* 𝒪_{X'}` is defined by `B`"): let `f : X ⟶ S` be
quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S`, and `t : T ⟶ S` finite and flat. Then
`T ×_S X ⟶ T ⟶ S` is the Stein factorization of `T ×_S X ⟶ S`: if `h : X' ⟶ S` factors as
`j : X' ⟶ T` followed by `t`, and `j` is the first projection of an isomorphism `X' ≅ T ×_S X`,
then the canonical morphism from the relative normalization of `S` in `X'` to `T` is an
isomorphism. -/
theorem isIso_normalizationDesc_of_iso_pullback (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (hf : ∀ U : S.Opens, IsIso (f.app U)) (t : T ⟶ S) [IsFinite t] [Flat t] (h : X' ⟶ S)
    [QuasiCompact h] [QuasiSeparated h] (j : X' ⟶ T) (e : X' ≅ pullback t f)
    (hj : e.hom ≫ pullback.fst t f = j) (H : h = j ≫ t) :
    IsIso (h.normalizationDesc j t H) := by
  subst H
  have hc : IsIso f.c := NatIso.isIso_of_isIso_app _
  have hc' : IsIso (pullback.fst t f).c :=
    Stacks.AlgebraicGeometry.isIso_c_of_isPullback_of_flat (IsPullback.of_hasPullback t f).flip hc
  refine Scheme.Hom.isIso_normalizationDesc_of_bijective j t (fun V : S.affineOpens ↦ V.1)
    (fun V ↦ V.2) (iSup_affineOpens_eq_top S) fun V ↦ ?_
  subst hj
  have h₁ : IsIso ((pullback.fst t f).app (t ⁻¹ᵁ V.1)) :=
    inferInstanceAs (IsIso ((pullback.fst t f).c.app _))
  have h₂ : IsIso (e.hom.app (pullback.fst t f ⁻¹ᵁ t ⁻¹ᵁ V.1)) := inferInstance
  rw [Scheme.Hom.comp_app]
  exact (ConcreteCategory.isIso_iff_bijective _).mp (IsIso.comp_isIso' h₁ h₂)

end Normalization

section CompleteLocal

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] {X X' : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
  (p : X' ⟶ X) [IsProper p]

/-- IX.6.6 over a complete local base, the main step of the proof: let `R` be a complete
noetherian local ring, `f : X ⟶ Spec R` proper and `p : X' ⟶ X` proper. If `X'` is étale over `X`
at the points of its closed fibre, and this fibre is a geometrically trivial covering of the
closed fibre of `X`, then `X'` is `X`-isomorphic to `T ×_R X` for an étale covering `T` of
`Spec R` (IX.1.10). -/
theorem exists_iso_pullback_of_isGeometricallyTrivial_closedFibre
    (hp : ∀ y : X', (p ≫ f) y = closedPoint R → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (hW : FEt (fiberMap p f (closedPoint R)))
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField (closedPoint R))
      (MorphismProperty.Over.mk ⊤ (fiberMap p f (closedPoint R)) hW)) :
    ∃ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) (e : X' ≅ pullback t f),
      FEt t ∧ e.hom ≫ pullback.snd t f = p := by
  have : Etale p := etale_of_forall_closedPoint (p ≫ f) p hp
  have : IsFinite p := IsFinite.of_isProper_of_locallyQuasiFinite p
  have hp' : FEt p := ⟨‹_›, ‹_›⟩
  obtain ⟨W, ⟨φ⟩⟩ := (mem_essImage_iff_isGeometricallyTrivial_closedFibre R f
    (MorphismProperty.Over.mk ⊤ p hp')).mpr
      (Functor.essImage.ofIso (fiberMapOverIso f (closedPoint R) hp' hW).symm hgt)
  exact ⟨W.left, W.hom, (MorphismProperty.Over.forget _ _ _ ⋙ CategoryTheory.Over.forget _).mapIso
    φ.symm, W.prop, MorphismProperty.Over.w φ.inv⟩

variable (hf : ∀ U : (Spec (.of R)).Opens, IsIso (f.app U))

/-- The canonical morphism `X' ⟶ S' ×_S X` of IX.6.6, for the Stein factorization
`X' ⟶ S' ⟶ S` of `X' ⟶ X ⟶ S`. -/
noncomputable def steinComparison {S X X' : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)
    [QuasiCompact (p ≫ f)] [QuasiSeparated (p ≫ f)] :
    X' ⟶ pullback (p ≫ f).fromNormalization f :=
  pullback.lift (p ≫ f).toNormalization p (p ≫ f).toNormalization_fromNormalization

@[reassoc (attr := simp)]
lemma steinComparison_fst {S X X' : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)
    [QuasiCompact (p ≫ f)] [QuasiSeparated (p ≫ f)] :
    steinComparison f p ≫ pullback.fst _ _ = (p ≫ f).toNormalization :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma steinComparison_snd {S X X' : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)
    [QuasiCompact (p ≫ f)] [QuasiSeparated (p ≫ f)] :
    steinComparison f p ≫ pullback.snd _ _ = p :=
  pullback.lift_snd _ _ _

include hf in
/-- IX.6.6 over a complete local base, sufficiency. Let `R` be a complete noetherian local ring,
`f : X ⟶ S = Spec R` proper with `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper and `X' ⟶ S' ⟶ S` the
Stein factorization of `X' ⟶ S`. If `X'` is étale over `X` at the points of its closed fibre and
this fibre is a geometrically trivial covering of the closed fibre of `X`, then `S'` is finite
étale over `S` and `X' ⟶ S' ×_S X` is an isomorphism. -/
theorem etale_fromNormalization_and_isIso_steinComparison
    (hp : ∀ y : X', (p ≫ f) y = closedPoint R → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p))
    (hW : FEt (fiberMap p f (closedPoint R)))
    (hgt : IsGeometricallyTrivial (f.fiberToSpecResidueField (closedPoint R))
      (MorphismProperty.Over.mk ⊤ (fiberMap p f (closedPoint R)) hW)) :
    FEt (p ≫ f).fromNormalization ∧ IsIso (steinComparison f p) := by
  obtain ⟨T, t, e, ht, he⟩ :=
    exists_iso_pullback_of_isGeometricallyTrivial_closedFibre R f p hp hW hgt
  have : IsFinite t := ht.1
  have : Etale t := ht.2
  have H : p ≫ f = (e.hom ≫ pullback.fst t f) ≫ t := by
    rw [Category.assoc, pullback.condition, reassoc_of% he]
  have hd := isIso_normalizationDesc_of_iso_pullback f hf t (p ≫ f) _ e rfl H
  have hπ : (p ≫ f).normalizationDesc _ t H ≫ t = (p ≫ f).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ H
  refine ⟨hπ ▸ (MorphismProperty.cancel_left_of_respectsIso FEt _ _).mpr ht, ?_⟩
  have hc : steinComparison f p ≫ pullback.map (p ≫ f).fromNormalization f t f
      ((p ≫ f).normalizationDesc _ t H) (𝟙 X) (𝟙 _) (by rw [Category.comp_id, hπ])
        (by rw [Category.comp_id, Category.id_comp]) = e.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, steinComparison_fst_assoc,
        Scheme.Hom.toNormalization_normalizationDesc]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, steinComparison_snd, he]
  exact IsIso.of_isIso_fac_right hc

omit [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [IsProper f] in
/-- IX.6.6, necessity (over any base, for the whole of `S'`): if `S'` is étale over `S` and
`X' ⟶ S' ×_S X` is an isomorphism, then `X'` is an étale covering of `X` which is the inverse
image of the étale covering `S'` of `S`. -/
theorem mem_essImage_of_isIso_steinComparison {S X : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)
    [QuasiCompact (p ≫ f)] [QuasiSeparated (p ≫ f)] (hπ : FEt (p ≫ f).fromNormalization)
    [IsIso (steinComparison f p)] :
    ∃ hp : FEt p, (pb f).essImage (MorphismProperty.Over.mk ⊤ p hp) := by
  have hsnd : FEt (pullback.snd (p ≫ f).fromNormalization f) :=
    MorphismProperty.pullback_snd _ _ hπ
  have hp : FEt p := by
    rw [← steinComparison_snd f p]
    exact (MorphismProperty.cancel_left_of_respectsIso FEt _ _).mpr hsnd
  let e : X' ≅ pullback (p ≫ f).fromNormalization f := asIso (steinComparison f p)
  let φ : MorphismProperty.Over.mk ⊤ p hp ≅
      (pb f).obj (MorphismProperty.Over.mk ⊤ (p ≫ f).fromNormalization hπ) :=
    MorphismProperty.Over.isoMk e (steinComparison_snd f p)
  exact ⟨hp, MorphismProperty.Over.mk ⊤ _ hπ, ⟨φ.symm⟩⟩

include hf in
/-- **IX.6.6 over a complete local base.** Let `R` be a complete noetherian local ring,
`f : X ⟶ S = Spec R` proper with `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, and `X' ⟶ S' ⟶ S` the
Stein factorization of `X' ⟶ S`. Then `S'` is étale over `S` and `X' ⟶ S' ×_S X` is an
isomorphism if and only if `X'` is étale over `X` at the points of its closed fibre `X'_s` and
`X'_s` is a geometrically trivial covering of `X_s`.

This is the case to which SGA reduces IX.6.6 (`S` complete local, `X'` connected, so that `F'₁`
is the closed fibre and the open neighbourhood of `s'` is `S'`), with "`X'` connected" replaced by
the hypotheses on the whole closed fibre. -/
theorem etale_fromNormalization_and_isIso_steinComparison_iff :
    (FEt (p ≫ f).fromNormalization ∧ IsIso (steinComparison f p)) ↔
      (∀ y : X', (p ≫ f) y = closedPoint R → ∃ V : X'.Opens, y ∈ V ∧ Etale (V.ι ≫ p)) ∧
        ∃ hW : FEt (fiberMap p f (closedPoint R)),
          IsGeometricallyTrivial (f.fiberToSpecResidueField (closedPoint R))
            (MorphismProperty.Over.mk ⊤ (fiberMap p f (closedPoint R)) hW) := by
  refine ⟨fun ⟨hπ, hiso⟩ ↦ ?_, fun ⟨hp, hW, hgt⟩ ↦
    etale_fromNormalization_and_isIso_steinComparison R f p hf hp hW hgt⟩
  obtain ⟨hp, hY⟩ := mem_essImage_of_isIso_steinComparison f p hπ
  have : Etale p := hp.2
  refine ⟨fun y _ ↦ ⟨⊤, trivial, inferInstance⟩, finiteEtaleHom_fiberMap f _ hp, ?_⟩
  exact Functor.essImage.ofIso (fiberMapOverIso f (closedPoint R) hp _)
    (isGeometricallyTrivial_of_mem_essImage f (closedPoint R) hY)

end CompleteLocal

end SGA.SGA1.ExposeIX
