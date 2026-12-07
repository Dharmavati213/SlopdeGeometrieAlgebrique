/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXIV.ConstructibleDirectImage
import SGA.SGA4.ExposeXIV.ProperConstantDirectImage
import SGA.SGA1.ExposeXIII.ConstructibleQcqs

/-!
# SGA 4 XIV 1.1 for sheaves of sets, over a quasi-compact quasi-separated base

Let `f : X ⟶ S` be proper and of finite presentation, with `S` quasi-compact and quasi-separated. If `F` is a constructible
sheaf of sets on `X`, then `f_* F` is constructible (`isConstructibleSheaf_etalePushforward_of_isProper`). There is no
noetherian hypothesis. (`isConstructible_directImage` in `ConstructibleDirectImage` asks `S` to be noetherian.)

Over any base `S`: if `F` is constructible on `f⁻¹(V)`, for an affine open subset `V` of `S`, then `f_* F` is constructible
on `V` (`isConstructibleSheaf_etalePullback_etalePushforward_of_isProper`).

How it works. It is the proof of `isConstructible_directImage`, with the qcqs tools of SGA 1 XIII `ConstructibleQcqs`.

* `F` embeds in a finite product of sheaves `τ_* E`, with `τ` finite and of finite presentation and `E` finite and constant
  (IX 2.14 (ii)). Then `F` is the kernel of two maps between such products.
* `f_*` commutes with finite limits, and `f_* τ_* E = (τ ≫ f)_* E` is constructible (`ProperConstantDirectImage`).
* Finite limits of constructible sheaves are constructible (IX 2.6).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etalePushforwardComp etaleBaseChangeMap IsConstructibleSheaf
  isLocallyConstantFiniteSheaf_constantSheaf)
open SGA.SGA1.ExposeXIII (isConstructibleSheaf_limit_of_qcqs isConstructibleSheaf_colimit_of_qcqs
  isConstructibleSheaf_pushforward_of_isFinite exists_mono_pi_pushforward_constant_of_isFinite)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXIV

/-- XIV.1.1 for sheaves of sets: let `f : X ⟶ S` be proper and of finite presentation, with `S` quasi-compact and
quasi-separated. The direct image of a constructible sheaf of sets is constructible.

SGA's base is any scheme. SGA's notion of constructible asks for the condition on each affine open set; the repository's
`IsConstructibleSheaf` asks for it on the whole scheme, so the base is quasi-compact and quasi-separated here. -/
theorem isConstructibleSheaf_etalePushforward_of_isProper {X S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (f : X ⟶ S) [IsProper f] (hf : FinitePresentation f) {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : IsConstructibleSheaf F) : IsConstructibleSheaf ((etalePushforward f).obj F) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparated f := hf.2.2
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : LocallyOfFinitePresentation f := hf.1
  have : (etalePushforward f).IsRightAdjoint := (Scheme.etaleAdjunction f).isRightAdjoint
  have i₁ : HasFiniteProducts (Sheaf X.smallEtaleTopology (Type u)) := hasFiniteProducts_sheafAny (D := Type u) _
  have i₂ : HasPushouts (Sheaf X.smallEtaleTopology (Type u)) := hasPushouts_sheafAny (D := Type u) _
  have i₃ : IsRegularMonoCategory (Sheaf X.smallEtaleTopology (Type u)) :=
    isRegularMonoCategory_sheafAny (D := Type u) _
  refine @of_embedding _ _ _ _ i₁ i₂ i₃ (etalePushforward f) inferInstance (fun G ↦ IsConstructibleSheaf G)
    (fun G ↦ ∃ (T : Scheme.{u}) (τ : T ⟶ X) (_ : IsFinite τ) (_ : FinitePresentation τ) (E : Type u) (_ : Finite E),
      G = (etalePushforward τ).obj ((constantSheaf T.smallEtaleTopology (Type u)).obj E))
    (fun G ↦ IsConstructibleSheaf G) ?_ ?_ ?_ ?_ ?_ F hF
  · intro I _ _ D hD c hc
    exact (isConstructibleSheaf_limit_of_qcqs D hD).of_iso ((limit.isLimit D).conePointUniqueUpToIso hc)
  · intro G P Φ hG hP c hc
    refine (isConstructibleSheaf_colimit_of_qcqs (span Φ Φ) ?_).of_iso
      ((colimit.isColimit _).coconePointUniqueUpToIso hc)
    rintro (_ | _ | _)
    exacts [hG, hP, hP]
  · intro n G hG c hc
    refine (isConstructibleSheaf_limit_of_qcqs (Discrete.functor G) fun k ↦ ?_).of_iso
      ((limit.isLimit _).conePointUniqueUpToIso hc)
    obtain ⟨T, τ, _, hτ, E, _, h⟩ := hG k.as
    change IsConstructibleSheaf (G k.as)
    rw [h]
    exact isConstructibleSheaf_pushforward_of_isFinite τ hτ
      (isLocallyConstantFiniteSheaf_constantSheaf T E).isConstructibleSheaf
  · rintro G ⟨T, τ, _, hτ, E, _, rfl⟩
    have : LocallyOfFinitePresentation τ := hτ.1
    have : QuasiCompact τ := hτ.2.1
    have : QuasiSeparated τ := hτ.2.2
    have hfp : FinitePresentation (τ ≫ f) := ⟨inferInstance, inferInstance, inferInstance⟩
    exact (isConstructibleSheaf_pushforward_constantSheaf (τ ≫ f) hfp E).of_iso ((etalePushforwardComp τ f).app _)
  · intro G hG
    obtain ⟨n, T, τ, hτ, hτ', E, hE, φ, hφ⟩ := exists_mono_pi_pushforward_constant_of_isFinite hG
    refine ⟨n, _, fun k ↦ φ ≫ Pi.π _ k, fun k ↦ ⟨T k, τ k, hτ k, hτ' k, E k, hE k, rfl⟩, fun Q a b h ↦ ?_⟩
    rw [← cancel_mono φ]
    exact Pi.hom_ext _ _ fun k ↦ by simpa using h k

/-- XIV.1.1 for sheaves of sets, over any base `S`: let `f : X ⟶ S` be proper and of finite presentation. Let `V` be an
affine open subset of `S`. If `F` is constructible on `f⁻¹(V)`, then `f_* F` is constructible on `V`.

SGA's hypothesis is that `F` is constructible on each affine open subset of `X` (IX 2.3). Here we ask instead that `F` be
constructible on `f⁻¹(V)`, which is quasi-compact and quasi-separated but in general not affine. -/
theorem isConstructibleSheaf_etalePullback_etalePushforward_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (hf : FinitePresentation f) {F : Sheaf X.smallEtaleTopology (Type u)} {V : S.Opens} (hV : IsAffineOpen V)
    (hF : IsConstructibleSheaf ((etalePullback (f ⁻¹ᵁ V).ι).obj F)) :
    IsConstructibleSheaf ((etalePullback V.ι).obj ((etalePushforward f).obj F)) := by
  have : IsAffine V := hV
  have : LocallyOfFinitePresentation f := hf.1
  have : QuasiSeparated f := hf.2.2
  have hsq := isPullback_morphismRestrict f V
  have : IsProper (f ∣_ V) := MorphismProperty.of_isPullback hsq.flip ‹IsProper f›
  have hfp : FinitePresentation (f ∣_ V) :=
    ⟨MorphismProperty.of_isPullback hsq.flip ‹LocallyOfFinitePresentation f›, inferInstance, inferInstance⟩
  have : IsIso ((etaleBaseChangeMap hsq.flip.w).app F) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq.flip F
  exact (isConstructibleSheaf_etalePushforward_of_isProper (f ∣_ V) hfp hF).of_iso
    (asIso ((etaleBaseChangeMap hsq.flip.w).app F)).symm

end SGA.SGA4.ExposeXIV
