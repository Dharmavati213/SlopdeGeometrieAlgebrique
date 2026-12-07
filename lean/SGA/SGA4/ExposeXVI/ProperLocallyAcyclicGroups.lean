/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral
import SGA.SGA1.ExposeXIII.SpecializationR1OverBase

/-!
# SGA 4 XVI 2.1–2.3 for sheaves of sets and of groups

Let `f : X → Y` be proper.

* If `f` is locally `0`-acyclic and `F` is a locally constant sheaf of sets on `X`, then the specialization maps of `f_* F` are bijective.
* If `f` is locally `0`-acyclic and `F` is a locally constant sheaf of groups, then the specialization maps of `R¹f_* F` are injective.
* If `f` is locally `1`-aspherical for a set `L` of primes and `F` is a locally constant sheaf of ind-`L`-groups, then the specialization
  maps of `R¹f_* F` are bijective.

This is XVI.2.3 for `q = 0` and `q = 1`. It follows from SGA 1 XIII 1.14, since a proper morphism is cohomologically proper (SGA 1 XIII 1.4).
If `f_* F` or `R¹f_* F` is constructible, it is then locally constant: this is XVI.2.1.

Geometric points have values in algebraically closed fields. A specialization is a geometric point of a strict localization.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePushforward IsLocallyConstantSheaf)
open SGA.SGA1.ExposeXIII

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

/-! ### Ind-`L`-groups are ind-finite -/

/-- A locally constant sheaf of ind-`L`-groups is ind-finite: locally, finitely many sections generate a finite group. -/
theorem isIndFiniteGroup_of_isLocallyConstantIndLGroup {X : Scheme.{u}} {L : Set ℕ} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hL : IsLocallyConstantIndLGroup L F) : Scheme.IsIndFiniteGroup F := by
  intro U s hs u
  obtain ⟨V, e, he, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL (U.hom u)
  obtain ⟨w, hwu, hwv⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := e) u v hv.symm
  have hUe : Etale U.hom := U.prop
  let W : V.Etale := Scheme.Etale.mk (pullback.snd U.hom e)
  let b : (Scheme.Etale.map e).obj W ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom e) pullback.condition
  -- near `w` all the sections of `s` are constant
  have key : ∃ (N : V.Etale) (a : N ⟶ W), w ∈ Set.range a.left ∧
      ∀ g ∈ s, ∃ c : C, F.map ((Scheme.Etale.map e).map a).op (F.map b.op g) = γ.γ N c := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨W, 𝟙 W, ⟨w, rfl⟩, fun g hg => absurd hg (Set.notMem_empty g)⟩
    | @insert g s _ _ ih =>
      obtain ⟨N, a, ⟨n, hn⟩, h⟩ := ih
      obtain ⟨N', a', c, ⟨n', hn'⟩, hc⟩ := γ.exists_local N (F.map ((Scheme.Etale.map e).map a).op (F.map b.op g)) n
      have hstep : ∀ g', F.map ((Scheme.Etale.map e).map (a' ≫ a)).op (F.map b.op g') =
          (restrictGroup F e).map a'.op (F.map ((Scheme.Etale.map e).map a).op (F.map b.op g')) := by
        intro g'
        rw [Functor.map_comp, op_comp, Functor.map_comp_apply]
        rfl
      refine ⟨N', a' ≫ a, ⟨n', ?_⟩, ?_⟩
      · exact (Scheme.Hom.comp_apply a'.left a.left n').trans ((congrArg _ hn').trans hn)
      · rintro g' (rfl | hg')
        · exact ⟨c, (hstep _).trans hc⟩
        · obtain ⟨c', hc'⟩ := h g' hg'
          exact ⟨c', (hstep _).trans ((congrArg ((restrictGroup F e).map a'.op) hc').trans (γ.map_γ a' c'))⟩
  obtain ⟨N, a, ⟨n, hn⟩, h⟩ := key
  choose! c hc using h
  refine ⟨(Scheme.Etale.map e).obj N, (Scheme.Etale.map e).map a ≫ b, ⟨n, ?_⟩, ?_⟩
  · have h1 : ((Scheme.Etale.map e).map a ≫ b).left n = (pullback.fst U.hom e) (a.left n) :=
      Scheme.Hom.comp_apply a.left (pullback.fst U.hom e) n
    exact h1.trans ((congrArg _ hn).trans hwu)
  · -- the group is the image of a finite subgroup of `C`
    have hfin : Finite (Subgroup.closure (c '' s)) := (hC (c '' s) (hs.image c)).1
    have himg : (F.map ((Scheme.Etale.map e).map a ≫ b).op : F.obj (op U) → _) '' s = (γ.γ N) '' (c '' s) := by
      rw [← Set.image_comp]
      refine Set.image_congr fun g hg => ?_
      rw [op_comp, Functor.map_comp_apply]
      exact hc g hg
    have hmap : Subgroup.closure ((F.map ((Scheme.Etale.map e).map a ≫ b).op : F.obj (op U) → _) '' s) =
        (Subgroup.closure (c '' s)).map (γ.γ N) := by
      rw [himg]
      exact (MonoidHom.map_closure (γ.γ N) (c '' s)).symm
    rw [hmap]
    have : Function.Surjective ((γ.γ N).subgroupMap (Subgroup.closure (c '' s))) :=
      MonoidHom.subgroupMap_surjective (γ.γ N) (Subgroup.closure (c '' s))
    exact Finite.of_surjective _ this

/-! ### 2.3 and 2.1 -/

section Sets

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [IsProper f] {F : Sheaf X.smallEtaleTopology (Type u)}

/-- XVI.2.3 for `q = 0`: let `f` be proper and locally `0`-acyclic, and `F` a locally constant sheaf of sets on `X`. The specialization maps of
`f_* F` are bijective. -/
theorem isConstantAlongSpecializations_pushforward_of_isProper (hf : f.IsLocallyZeroAcyclic) (hF : IsLocallyConstantSheaf F) :
    IsConstantAlongSpecializations ((etalePushforward f).obj F) :=
  isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF (isCohomologicallyProperLEZero_of_isProper f F) hf

/-- XVI.2.1 for `q = 0`: with the same hypotheses, if `f_* F` is constructible, it is locally constant, with finite values. (SGA: `F` constructible and `f`
of finite presentation; then `f_* F` is constructible by XIV.1.1. Here `f_* F` is constructible locally for the étale topology on `Y`.) -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isProper (hf : f.IsLocallyZeroAcyclic) (hF : IsLocallyConstantSheaf F)
    (hc : IsEtaleLocallyConstructible ((etalePushforward f).obj F)) :
    Scheme.IsLocallyConstantFiniteSheaf ((etalePushforward f).obj F) :=
  isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic hF (isCohomologicallyProperLEZero_of_isProper f F) hf hc

omit [IsProper f] in
/-- XVI.2.2 for `q = 0`: let `f` be proper and smooth, and `F` a locally constant sheaf of sets. The specialization maps of `f_* F` are bijective. -/
theorem isConstantAlongSpecializations_pushforward_of_smooth [IsProper f] [Smooth f] (hF : IsLocallyConstantSheaf F) :
    IsConstantAlongSpecializations ((etalePushforward f).obj F) :=
  isConstantAlongSpecializations_pushforward_of_isProper (isUniversallyLocallyZeroAcyclic_of_smooth f).isLocallyAcyclicFor hF

end Sets

section Groups

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [IsProper f] {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

/-- XVI.2.3 for `q = 1`: let `f` be proper and locally `1`-aspherical for `L`, and `F` a locally constant sheaf of ind-`L`-groups. The specialization maps of
`R¹f_* F` are bijective. -/
theorem isConstantAlongSpecializations_directImageR1_of_isProper {L : Set ℕ} (hf : IsLocallyOneAspherical L f)
    (hL : IsLocallyConstantIndLGroup L F) : IsConstantAlongSpecializations (directImageR1 f hF) :=
  isConstantAlongSpecializations_directImageR1 hL
    (isCohomologicallyProperLEOneGroup_of_isProper (𝟙 Y) f hF (isIndFiniteGroup_of_isLocallyConstantIndLGroup hL)) hf

/-- XVI.2.1 for `q = 1`: with the same hypotheses, if `R¹f_* F` is constructible, it is locally constant, with finite values. (In SGA, `R¹f_* F` is
constructible by XIV.1.1. Here it is constructible locally for the étale topology on `Y`.) -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_isProper {L : Set ℕ} (hf : IsLocallyOneAspherical L f)
    (hL : IsLocallyConstantIndLGroup L F) (hc : IsEtaleLocallyConstructible (directImageR1 f hF)) :
    Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f hF) :=
  isLocallyConstantFiniteSheaf_directImageR1 hL
    (isCohomologicallyProperLEOneGroup_of_isProper (𝟙 Y) f hF (isIndFiniteGroup_of_isLocallyConstantIndLGroup hL)) hf hc

/-- XVI.2.3, the end: let `f` be proper and locally `0`-acyclic, and `F` any locally constant sheaf of groups. The specialization maps of `R¹f_* F` are
injective. -/
theorem injective_specialization_directImageR1_of_isProper (hf : f.IsLocallyZeroAcyclic)
    (hlc : IsLocallyConstantSheaf (groupSheaf hF)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y) {K : Type u} [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec s.strictLocalization)
    (htt : t ≫ (Scheme.Etale.top (Spec s.strictLocalization)).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t) :
    Function.Injective ((sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj (directImageR1 f hF))).app
      (W := Scheme.Etale.top (Spec s.strictLocalization)) (V := Scheme.Etale.top (Spec (.of K))) t htt) :=
  injective_specialization_R1_of_isLocallyZeroAcyclic hlc (isCohomologicallyProperLEZeroGroup_of_isProper (𝟙 Y) f hF) hf
    (isDirectImageR1_directImageR1 f hF) s t htt

end Groups

end SGA.SGA4.ExposeXVI
