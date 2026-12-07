/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Picard.IntegralSubscheme
import SGA.Foundations.Projective.BertiniDimension
import SGA.SGA1.ExposeX.CurveFiniteSmooth
import SGA.SGA1.ExposeXIII.Desingularization
import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct

/-!
# SGA 1, Exposé XIII, 3.3: a smooth scheme over a scheme which can be desingularized

Let `X` be of finite type over an algebraically closed field `K`.

* `exists_isProper_surjective_smooth`: if the integral schemes of finite type over `K`, of dimension at most `dim X`, can be desingularized, there is a proper
  surjective morphism `Y ⟶ X` with `Y` smooth over `K`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A proper birational morphism to an integral scheme is surjective. -/
lemma surjective_of_isProper_of_isIso_morphismRestrict {Z Z' : Scheme.{u}} [IsIntegral Z] (q : Z' ⟶ Z) [IsProper q] (U : Z.Opens) (hU : (U : Set Z).Nonempty)
    [IsIso (q ∣_ U)] : Surjective q := by
  refine ⟨fun z ↦ ?_⟩
  have hcl : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hsub : (U : Set Z) ⊆ Set.range q := by
    intro u hu
    obtain ⟨v, hv⟩ := (inferInstance : Surjective (q ∣_ U)).surj ⟨u, hu⟩
    refine ⟨(q ⁻¹ᵁ U).ι v, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hv]
    rfl
  have hd : Dense (U : Set Z) := U.isOpen.dense hU
  have h₁ : Set.range q = Set.univ := by
    rw [← hcl.closure_eq]
    exact (hd.mono hsub).closure_eq
  have h₂ : z ∈ Set.range q := by
    rw [h₁]
    trivial
  exact h₂

/-- **The first step of the proof of XIII 3.3**: let `X` be of finite type over an algebraically closed field `K`. If the integral schemes of finite type over `K` of
dimension at most `d` can be desingularized, and `dim X ≤ d`, there is a proper surjective morphism `Y ⟶ X` with `Y` smooth over `K`. -/
theorem exists_isProper_surjective_smooth {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    {d : WithBot ℕ∞} (hd : DesingularizableUpTo K d) (hX : topologicalKrullDim X ≤ d) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ X), IsProper q ∧ Surjective q ∧ Smooth (q ≫ p) := by
  have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hcs : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hn : IsNoetherian X := { }
  have hfin : Finite (irreducibleComponents X) := (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  -- the irreducible components
  let Z (i : irreducibleComponents X) : Closeds X := ⟨i.1, isClosed_of_mem_irreducibleComponents _ i.2⟩
  let C (i : irreducibleComponents X) : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme
  let ι (i : irreducibleComponents X) : C i ⟶ X := (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι
  have hC (i) : IsIntegral (C i) := Scheme.IdealSheafData.isIntegral_vanishingIdeal_subscheme (Z i) i.2.1
  have hι (i) : IsClosedImmersion (ι i) := inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))
  have hdim (i) : topologicalKrullDim (C i) ≤ d := ((ι i).topologicalKrullDim_le_of_isIntegralHom).trans hX
  have hres (i) : IsDesingularizable (C i) := hd (ι i ≫ p) (hdim i)
  choose Y q hq hY hreg U hU hiso using hres
  have hs (i) : Surjective (q i) := by
    have := hq i
    have := hiso i
    exact surjective_of_isProper_of_isIso_morphismRestrict (q i) (U i) (hU i)
  -- their desingularizations
  let f (i : irreducibleComponents X) : Y i ⟶ X := q i ≫ ι i
  have hf (i) : IsProper (f i) := by
    have := hq i
    exact inferInstanceAs (IsProper (q i ≫ ι i))
  have hfs (i) : Smooth (f i ≫ p) := by
    have := hf i
    exact ExposeX.smooth_of_forall_isRegularLocalRing_stalk (f i ≫ p) (hreg i)
  refine ⟨∐ Y, Sigma.desc f, Stacks.Chow.isProper_sigmaDesc_of_locallyFinite Y f (locallyFinite_of_finite _), ⟨fun x ↦ ?_⟩, ?_⟩
  · have h₁ : x ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨T, hT, hxT⟩ := h₁
    have h₂ : x ∈ Set.range (ι ⟨T, hT⟩) := by
      rw [Scheme.IdealSheafData.range_vanishingIdeal_subschemeι]
      exact hxT
    obtain ⟨c, hc⟩ := h₂
    obtain ⟨y, hy⟩ := (hs ⟨T, hT⟩).surj c
    refine ⟨Sigma.ι Y ⟨T, hT⟩ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, Scheme.Hom.comp_apply, hy, hc]
  · refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (Scheme.IsLocallyDirected.openCover (Discrete.functor Y))).2 fun i ↦ ?_
    have h₁ : (Scheme.IsLocallyDirected.openCover (Discrete.functor Y)).f i ≫ Sigma.desc f ≫ p = f i.as ≫ p := by
      rw [← Category.assoc]
      congr 1
      exact Sigma.ι_desc f i.as
    rw [h₁]
    exact hfs i.as

end SGA.SGA1.ExposeXIII
