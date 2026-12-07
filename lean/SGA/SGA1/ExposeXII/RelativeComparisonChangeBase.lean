/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RelativeComparisonBasic
import SGA.SGA1.ExposeXII.GAGAClosedImmersion
import StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Qcqs

/-!
# SGA 1, XII.4.2: finite morphisms before and after `f`

* `isRelativelyComparable_comp_iff_of_isFinite`: let `j : X' ⟶ X` be finite and `F` quasi-coherent on `X'`. XII.4.2 holds
  for `f j` and `F` if and only if it holds for `f` and `j_* F`.
* `isRelativelyComparable_of_comp_isClosedImmersion`: let `i : Y ⟶ Y'` be a closed immersion. If XII.4.2 holds for `i f`
  and `F`, then it holds for `f` and `F`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry AnalyticGeometry

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

universe u

variable {X Y : LocallyRingedSpace.{u}}

/-- Let `i` be an embedding. If `i_* M = 0` then `M = 0`. -/
lemma isZero_of_isZero_pushforward (i : X ⟶ Y) (hi : IsEmbedding i.base) (M : X.Modules)
    (h : IsZero ((pushforward i).obj M)) : IsZero M := by
  have hep : Epi (0 : M ⟶ M) := by
    refine epi_of_surjective_of_basis _ (𝓑 := Set.univ)
      (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun V _ m ↦ ⟨0, ?_⟩
    obtain ⟨W, hW, hWV⟩ := hi.isOpen_iff.mp V.2
    have hV : V = (Opens.map i.base).obj ⟨W, hW⟩ := Opens.ext hWV.symm
    subst hV
    have h0 : 𝟙 ((pushforward i).obj M) = 0 := h.eq_of_src _ _
    have h1 := congrArg (fun t ↦ t.val.app (op ⟨W, hW⟩) m) h0
    exact h1.symm
  exact IsZero.of_epi_zero M M

/-- Let `i` be a closed embedding. If `i_* u` is an isomorphism, then `u` is an isomorphism. -/
lemma isIso_of_isIso_pushforward_map (i : X ⟶ Y) (hi : IsEmbedding i.base) [(pushforward i).PreservesHomology]
    {M N : X.Modules} (u : M ⟶ N) [IsIso ((pushforward i).map u)] : IsIso u := by
  have hker : IsZero (kernel u) := by
    refine isZero_of_isZero_pushforward i hi _ ?_
    have hm : Mono ((pushforward i).map u) := inferInstance
    have e : (pushforward i).map (kernel.ι u) = 0 := by
      rw [← cancel_mono ((pushforward i).map u), ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
    have : Mono ((pushforward i).map (kernel.ι u)) := inferInstance
    exact IsZero.of_mono_eq_zero _ e
  have hcoker : IsZero (cokernel u) := by
    refine isZero_of_isZero_pushforward i hi _ ?_
    have e : (pushforward i).map (cokernel.π u) = 0 := by
      rw [← cancel_epi ((pushforward i).map u), ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
    have : Epi ((pushforward i).map (cokernel.π u)) := (pushforward i).map_epi (cokernel.π u)
    exact IsZero.of_epi_eq_zero _ e
  have : Mono u := Preadditive.mono_of_kernel_zero (hker.eq_of_src _ _)
  have : Epi u := Preadditive.epi_of_cokernel_zero (hcoker.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi u

/-- The direct image along a closed embedding preserves epimorphisms of modules. -/
theorem preservesEpimorphisms_pushforward_of_isClosedEmbedding (i : X ⟶ Y) (hi : IsClosedEmbedding i.base) :
    (pushforward i).PreservesEpimorphisms where
  preserves {M N} g _ := by
    rw [epi_iff_stalkFunctor_map_epi]
    intro y
    rw [ModuleCat.epi_iff_surjective]
    intro n
    have hg (x : X) : Function.Surjective (stalkMap g x) :=
      (ModuleCat.epi_iff_surjective _).mp ((epi_iff_stalkFunctor_map_epi g).mp inferInstance x)
    suffices ∃ t : ((pushforward i).obj M).presheaf.stalk y, ∀ x : i.base ⁻¹' {y},
        stalkMap g x.1 ((TopCat.Presheaf.stalkPushforwardToPiAb i.base M.presheaf y).hom t x) =
          (TopCat.Presheaf.stalkPushforwardToPiAb i.base N.presheaf y).hom n x by
      obtain ⟨t, ht⟩ := this
      refine ⟨t, TopCat.Presheaf.injective_stalkPushforwardToPiAb i.base N.presheaf y hi.isClosedMap N.isSheaf ?_⟩
      funext x
      exact (stalkPushforwardToPiAb_stalkMap_pushforward i g y t x).trans (ht x)
    by_cases hy : ∃ x, i.base x = y
    · obtain ⟨x, hx⟩ := hy
      let x₀ : i.base ⁻¹' {y} := ⟨x, hx⟩
      obtain ⟨m, hm⟩ := hg x ((TopCat.Presheaf.stalkPushforwardToPiAb i.base N.presheaf y).hom n x₀)
      obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
      obtain ⟨W, hW, hWU⟩ := hi.isOpen_iff.mp U.2
      have hU : U = (Opens.map i.base).obj ⟨W, hW⟩ := Opens.ext hWU.symm
      subst hU
      have hyW : y ∈ (⟨W, hW⟩ : Opens Y) := hx ▸ hxU
      refine ⟨((pushforward i).obj M).presheaf.germ ⟨W, hW⟩ y hyW s, fun x' ↦ ?_⟩
      obtain rfl : x' = x₀ := Subtype.ext (hi.injective (x'.2.trans hx.symm))
      refine Eq.trans ?_ hm
      exact congrArg (stalkMap g x) (TopCat.Presheaf.stalkPushforwardToPiAb_germ i.base M.presheaf y ⟨W, hW⟩ hyW s x₀)
    · exact ⟨0, fun x ↦ (hy ⟨x.1, x.2⟩).elim⟩

/-- The direct image along a closed embedding is exact. -/
theorem preservesFiniteColimits_pushforward_of_isClosedEmbedding (i : X ⟶ Y) (hi : IsClosedEmbedding i.base) :
    PreservesFiniteColimits (pushforward i) := by
  have := preservesEpimorphisms_pushforward_of_isClosedEmbedding i hi
  have : (pushforward i).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules Stacks.Cohomology.RightDerivedDelta

local notation "pf" => LocallyRingedSpace.Modules.pushforward


section Before

variable {X' X Y : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [IsSeparated (X' ↘ Spec (.of ℂ))] [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (π : X' ⟶ X) [π.IsOver (Spec (.of ℂ))] (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]
  (h : X' ⟶ Y) [h.IsOver (Spec (.of ℂ))] (hh : π ≫ f = h)

include hh in
/-- Let `π : X' ⟶ X` be finite and `F` quasi-coherent on `X'`. XII.4.2 holds for `f π` and `F` if and only if it holds for
`f` and `π_* F`. -/
theorem isRelativelyComparable_comp_iff_of_isFinite [IsFinite π] (F : X'.Modules) [F.IsQuasicoherent] :
    IsRelativelyComparable h F ↔ IsRelativelyComparable f ((Scheme.Modules.pushforward π).obj F) :=
  isRelativelyComparable_comp_iff π f h hh F
    (fun q ↦ isZero_rightDerived_pushforward_of_isFinite π F (q + 1) q.succ_pos)
    (fun q ↦ isZero_rightDerived_pushforward_analyticMap π _ (q + 1) q.succ_pos)
    (isIso_baseChangeMap_analyticMap π F)

end Before

section After

variable {X Y Y' : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] [Y'.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y' ↘ Spec (.of ℂ))] [IsSeparated (Y' ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] (i : Y ⟶ Y') [i.IsOver (Spec (.of ℂ))]
  (g : X ⟶ Y') [g.IsOver (Spec (.of ℂ))] (hg : f ≫ i = g)

include hg in
/-- Let `i : Y ⟶ Y'` be a closed immersion and `F` quasi-coherent on `X`. If XII.4.2 holds for `i f` and `F`, then it holds
for `f` and `F`. -/
theorem isRelativelyComparable_of_comp_isClosedImmersion [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsRelativelyComparable g F) : IsRelativelyComparable f F := by
  replace hF := (isRelativelyComparable_iff g F).mp hF
  refine (isRelativelyComparable_iff f F).mpr fun p ↦ ?_
  have hT : T2Space (analyticSpace Y).toPresheafedSpace := t2Space_analyticSpace
  have hK : (pf (analyticMap i)).PreservesHomology :=
    preservesHomology_pushforward _ (isFiniteMap_analyticMap i).1.isClosedMap (isFiniteMap_analyticMap i).2
  have hKc : PreservesFiniteColimits (pf (analyticMap i)) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  have hKi : PreservesFiniteColimits (pf i.toLRSHom) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding _ i.isClosedEmbedding
  let I := injectiveResolution (show X.toLocallyRingedSpace.Modules from F)
  let J := injectiveResolution ((modulesAn X).obj F)
  let c := Functor.whiskerRight (schemePushforwardCompIso f i g hg).hom (modulesAn Y')
  let cAn := (analyticPushforwardCompIso f i g hg).hom
  let β : pf g.toLRSHom ⋙ modulesAn Y' ⟶
      (pf f.toLRSHom ⋙ modulesAn Y) ⋙ pf (analyticMap i) :=
    c ≫ Functor.whiskerLeft (pf f.toLRSHom) (relativeNatTrans i)
  let γ : (pf f.toLRSHom ⋙ modulesAn Y) ⋙ pf (analyticMap i) ⟶
      modulesAn X ⋙ pf (analyticMap f) ⋙ pf (analyticMap i) :=
    Functor.whiskerRight (relativeNatTrans f) (pf (analyticMap i)) ≫ (Functor.associator _ _ _).hom
  have hβγ : relativeNatTrans g ≫ Functor.whiskerLeft (modulesAn X) cAn = β ≫ γ := by
    refine NatTrans.ext (funext fun M ↦ ?_)
    refine (relativeNatTrans_comp f i g hg M).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (β.app M ≫ ·) (Category.comp_id _).symm)
  have e₁ := derivedComparison_rightDerived I (I.isExactUnder (modulesAn X)) (relativeNatTrans g) cAn (𝟙 _) p
  have e₂ := rightDerived_comp_derivedComparison I (I.isExactUnder (modulesAn X)) β γ (𝟙 _) p
  have e₃ : relativeMap g F p ≫ (NatTrans.rightDerived cAn p).app _ =
      (NatTrans.rightDerived β p).app _ ≫ derivedComparison γ I (I.isExactUnder (modulesAn X)) (𝟙 _) p :=
    e₁.trans ((congrArg (fun t ↦ derivedComparison t I (I.isExactUnder (modulesAn X)) (𝟙 _) p) hβγ).trans e₂.symm)
  have hβ : IsIso ((NatTrans.rightDerived β p).app F) := by
    have hqc : IsIso ((relativeNatTrans i).app (((pf f.toLRSHom).rightDerived p).obj F)) := by
      have : (((Scheme.Modules.pushforward f).rightDerived p).obj F).IsQuasicoherent :=
        Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived f F p
      exact isIso_baseChangeMap_analyticMap i (((Scheme.Modules.pushforward f).rightDerived p).obj F)
    have h₁ : IsIso ((NatTrans.rightDerived c p).app F) := isIso_rightDerived_app c p _
    have h₂ : IsIso ((NatTrans.rightDerived (Functor.whiskerLeft (pf f.toLRSHom)
        (relativeNatTrans i)) p).app F) :=
      isIso_rightDerived_whiskerLeft_app (pf i.toLRSHom ⋙ modulesAn Y')
        (modulesAn Y ⋙ pf (analyticMap i)) (relativeNatTrans i) p
    have e : (NatTrans.rightDerived β p).app F = (NatTrans.rightDerived c p).app F ≫
        (NatTrans.rightDerived (Functor.whiskerLeft (pf f.toLRSHom) (relativeNatTrans i)) p).app F :=
      congrArg (fun t ↦ NatTrans.app t F) (NatTrans.rightDerived_comp c (Functor.whiskerLeft (pf f.toLRSHom)
        (relativeNatTrans i)) p)
    rw [e]
    exact IsIso.comp_isIso' h₁ h₂
  have hc : IsIso ((NatTrans.rightDerived cAn p).app ((modulesAn X).obj F)) := isIso_rightDerived_app cAn p _
  have hγ : IsIso (derivedComparison γ I (I.isExactUnder (modulesAn X)) (𝟙 _) p) := by
    have := hF p
    have : IsIso ((NatTrans.rightDerived β p).app _ ≫
        derivedComparison γ I (I.isExactUnder (modulesAn X)) (𝟙 _) p) := by
      rw [← e₃]
      exact IsIso.comp_isIso' (hF p) hc
    exact IsIso.of_isIso_comp_left ((NatTrans.rightDerived β p).app F) _
  have := (isIso_derivedComparison_whiskerRight_iff (pf (analyticMap i)) (relativeNatTrans f) I
    (I.isExactUnder (modulesAn X)) (𝟙 _) J p).mp hγ
  exact isIso_of_isIso_pushforward_map (analyticMap i) (isClosedEmbedding_analyticMap_base i).isEmbedding _

end After

end SGA.SGA1.ExposeXII.AnalyticGluing
