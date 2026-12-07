/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperFiniteSupport
import SGA.SGA1.ExposeXII.GAGASerreEssSurj

/-!
# SGA 1, Exposé XII, 4.4: analytic sheaves supported at finitely many points

Let `X` be proper over `ℂ`.

* A proper `ℂ`-scheme with finitely many points is projective, so XII.4.4 holds for it
  (`allAlgebraic_of_finite`).
* Let `I` be an ideal sheaf with finite support. A coherent analytic sheaf killed by a power of `I`
  is
  algebraic (`isAlgebraic_of_finite_support`), and `𝓕 / I^n 𝓕` is algebraic for every coherent `𝓕`
  (`exists_quotient_of_finite`).
* A coherent analytic sheaf which is zero on the boundaries of finitely many boxes covering `X^an`
  is
  killed by a power of an ideal sheaf with finite support (`exists_idealSheaf`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

/-- A proper scheme over `ℂ` with finitely many points is H-projective. -/
lemma isHProjective_of_finite {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) [IsProper g] [Finite Z] :
    IsHProjective g := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace g
  have : DiscreteTopology Z := inferInstance
  have : IsAffine Z := inferInstance
  obtain ⟨σ, hσ, i, c, hc, hg⟩ := IndexedProjectiveSpace.exists_isClosedImmersion_basicOpen g
  have hp : IsProper ((c ≫ (IndexedProjectiveSpace.basicOpen (Spec (.of ℂ)) i).ι) ≫
      ℙ(σ; Spec (.of ℂ)) ↘ Spec (.of ℂ)) := by
    rw [Category.assoc, hg]
    infer_instance
  have hp' : IsProper (c ≫ (IndexedProjectiveSpace.basicOpen (Spec (.of ℂ)) i).ι) :=
    IsProper.of_comp _ (ℙ(σ; Spec (.of ℂ)) ↘ Spec (.of ℂ))
  have hi : IsClosedImmersion (c ≫ (IndexedProjectiveSpace.basicOpen (Spec (.of ℂ)) i).ι) :=
    IsClosedImmersion.of_isImmersion_of_universallyClosed _
  exact ⟨σ, hσ, c ≫ (IndexedProjectiveSpace.basicOpen (Spec (.of ℂ)) i).ι, hi, by
    rw [Category.assoc, hg]⟩

/-- **XII.4.4 (essential surjectivity) for a proper `ℂ`-scheme with finitely many points.** -/
theorem allAlgebraic_of_finite (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))]
    [IsProper (Z ↘ Spec (.of ℂ))] [Finite Z] : AllAlgebraic Z := by
  have : IsHProjective (Z ↘ Spec (.of ℂ)) := isHProjective_of_finite _
  exact fun 𝓕 h𝓕 ↦ (projectiveCoherentEquivalenceStatement Z).2.2 𝓕 h𝓕

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

omit [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] in
/-- An ideal sheaf with finite support defines a closed subscheme with finitely many points. -/
lemma finite_subscheme (I : X.IdealSheafData) (hI : (I.support : Set X).Finite) (n : ℕ) (hn : n ≠
    0) :
    Finite (I ^ n).subscheme := by
  have h : (Set.range (I ^ n).subschemeι).Finite := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow _ n hn]
    exact hI
  have := h.to_subtype
  let f : (I ^ n).subscheme → Set.range (I ^ n).subschemeι := fun z ↦ ⟨(I ^ n).subschemeι z, z, rfl⟩
  have hf : Function.Injective f := fun z z' hz ↦ by
    have h' : (f z).1 = (f z').1 := by rw [hz]
    exact (I ^ n).subschemeι.isClosedEmbedding.injective h'
  exact Finite.of_injective f hf

/-- **Finite support**: let `I` be an ideal sheaf with finite support. A coherent analytic sheaf
killed
by a power of `I` is algebraic. -/
theorem isAlgebraic_of_finite_support (I : X.IdealSheafData) (hI : (I.support : Set X).Finite) (n :
    ℕ)
    (hn : n ≠ 0) (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation]
    (h : ∀ (x : analyticSpace X), ∀ a ∈ anIdeal I x ^ n, ∀ t : 𝓕.presheaf.stalk x, a • t = 0) :
    IsAlgebraic 𝓕 := by
  let Z := (I ^ n).subscheme
  let ι : Z ⟶ X := (I ^ n).subschemeι
  let : Z.Over (Spec (.of ℂ)) := .ofHom (ι ≫ X ↘ Spec (.of ℂ))
  have : ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hp : IsProper (Z ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (ι ≫ X ↘ Spec (.of ℂ)))
  have : Finite Z := finite_subscheme I hI n hn
  refine isAlgebraic_of_kills ι (allAlgebraic_of_finite Z) 𝓕 fun V hV a ha x hx t ↦ ?_
  refine h x _ ?_ t
  rw [← anIdeal_pow]
  refine Ideal.subset_span ⟨⟨V, hV⟩, hx, a, ?_, rfl⟩
  rw [← (I ^ n).ker_subschemeι_app ⟨V, hV⟩]
  exact ha

/-- Let `I` be an ideal sheaf with finite support. The quotient `𝓕 / I^n 𝓕` is algebraic. -/
lemma exists_quotient_of_finite (I : X.IdealSheafData) (hI : (I.support : Set X).Finite) (n : ℕ)
    (hn : n ≠ 0) (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] :
    ∃ (R : (analyticSpace X).Modules) (q : 𝓕 ⟶ R), IsAlgebraic R ∧
      ∀ x t, stalkMap q x t = 0 → t ∈ anIdeal I x ^ n •
        (⊤ : Submodule ((analyticSpace X).presheaf.stalk x) (𝓕.presheaf.stalk x)) := by
  let Z := (I ^ n).subscheme
  let ι : Z ⟶ X := (I ^ n).subschemeι
  let : Z.Over (Spec (.of ℂ)) := .ofHom (ι ≫ X ↘ Spec (.of ℂ))
  have : ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hp : IsProper (Z ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (ι ≫ X ↘ Spec (.of ℂ)))
  have : Finite Z := finite_subscheme I hI n hn
  have hker : ι.ker = I ^ n := Scheme.IdealSheafData.ker_subschemeι _
  refine ⟨_, closedUnit (analyticMap ι) 𝓕,
    isAlgebraic_closedRestriction ι (allAlgebraic_of_finite Z) 𝓕, fun x t ht ↦ ?_⟩
  have h := mem_anIdeal_smul ι 𝓕 x t ht
  rwa [hker, anIdeal_pow] at h

/-- A polynomial in generators, up to the ideal generated by the generators minus their values, is
the
constant given by its value. -/
lemma aeval_sub_mem_span {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ} (s : Fin m → R)
    (v : Fin m → ℂ) (p : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.aeval s p - algebraMap ℂ R (MvPolynomial.eval v p) ∈
      Ideal.span (Set.range fun k ↦ s k - algebraMap ℂ R (v k)) := by
  set J := Ideal.span (Set.range fun k ↦ s k - algebraMap ℂ R (v k))
  rw [← Ideal.Quotient.eq]
  have hs : ∀ k, Ideal.Quotient.mk J (s k) = Ideal.Quotient.mk J (algebraMap ℂ R (v k)) := fun k ↦
    Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨k, rfl⟩)
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp,
        hs]

/-- **The ideal of the support**: a coherent analytic sheaf which is zero on the boundaries of
finitely
many boxes covering `X^an` is killed by a power of an ideal sheaf with finite support. -/
theorem exists_idealSheaf {𝓒 : (analyticSpace X).Modules} [𝓒.IsFinitePresentation] {n : ℕ}
    (B : Fin n → Box X) (hB : ∀ i, (B i).Generates) (hcov : ∀ x, ∃ i, x ∈ (B i).disc)
    (h : ∀ i, (B i).ZeroOnBoundary 𝓒) :
    ∃ (I : X.IdealSheafData) (k : ℕ), (I.support : Set X).Finite ∧ k ≠ 0 ∧
      ∀ (x : analyticSpace X), ∀ a ∈ anIdeal I x ^ k, ∀ t : 𝓒.presheaf.stalk x, a • t = 0 := by
  have hfin := finite_support B hB hcov h
  set S := {x | ¬ Subsingleton (𝓒.presheaf.stalk x)} with hS
  let T : Set X := (toScheme X).base '' S
  have hTfin : T.Finite := hfin.image _
  have hTcl : IsClosed T := by
    have hT : T = ⋃ y ∈ T, {y} := by simp
    rw [hT]
    refine hTfin.isClosed_biUnion fun y hy ↦ ?_
    obtain ⟨x, -, rfl⟩ := hy
    have hc : (toScheme X).base x ∈ closedPoints X := by
      rw [← range_toScheme_base]
      exact ⟨x, rfl⟩
    exact (mem_closedPoints_iff).mp hc
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨T, hTcl⟩
  have hI : (I.support : Set X) = T := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  -- at each point of the support, a power of the ideal kills the stalk
  have key : ∀ x ∈ S, ∃ k : ℕ, anIdeal I x ^ k ≤
      Module.annihilator ((analyticSpace X).presheaf.stalk x) (𝓒.presheaf.stalk x) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x
    have hxV : (toScheme X).base x ∈ ((B i).V : X.Opens) :=
      ((mem_discBox (B i).V (B i).s (B i).r x).mp hi).1
    let σ : Fin (B i).m → (analyticSpace X).presheaf.stalk x := fun k ↦
      anGerm ((B i).s k) x hxV - cstGerm (val ((B i).s k) x hxV) x
    let J := Ideal.span (Set.range σ)
    have hJ : J ≤ (Module.annihilator ((analyticSpace X).presheaf.stalk x)
        (𝓒.presheaf.stalk x)).radical := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      obtain ⟨P, -, hP⟩ := exists_pow_smul_eq_zero_of_box (B i) (hB i) (h i) k
      obtain ⟨e, he⟩ := (hP x hi hxV).1
      exact ⟨e, Module.mem_annihilator.mpr he⟩
    have hIJ : anIdeal I x ≤ J := by
      rw [anIdeal_eq I (B i).V x hxV]
      refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      obtain ⟨χ, -, hχ⟩ := exists_val_eq (isAffineOpen (B i).V) x hxV
      -- `a` vanishes at `x`
      have ha0 : val a x hxV = 0 := by
        by_contra hne
        have hb : (pointsHomeomorph X x).pt ∈ X.basicOpen a :=
          SchemePoints.mem_basicOpen_of_value_ne_zero a _ hne
        rw [pt_pointsHomeomorph] at hb
        have hmem : (toScheme X).base x ∈ I.support := by
          have : (toScheme X).base x ∈ (I.support : Set X) := hI ▸ ⟨x, hx, rfl⟩
          exact this
        have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := (B i).V) hxV).mp hmem
        exact (Scheme.mem_zeroLocus_iff _ _ _).mp hz a ha hb
      obtain ⟨p, hp⟩ := hB i a
      let v : Fin (B i).m → ℂ := fun k ↦ val ((B i).s k) x hxV
      have hpv : MvPolynomial.eval v p = 0 := by
        rw [← ha0, hχ, ← hp]
        have e : (χ.comp (MvPolynomial.aeval (B i).s)) = MvPolynomial.aeval v :=
          MvPolynomial.algHom_ext fun k ↦ by
            rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            exact (hχ _).symm
        exact (congrArg (fun q ↦ q p) e).symm
      have hspan := aeval_sub_mem_span (B i).s v p
      rw [hpv, map_zero, sub_zero, hp] at hspan
      have h₁ := Ideal.mem_map_of_mem (anGermHom (B i).V x hxV) hspan
      rw [Ideal.map_span] at h₁
      refine Ideal.mem_comap.mpr (Ideal.span_mono ?_ h₁)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      change anGerm ((B i).s k) x hxV - cstGerm (v k) x = _
      rw [map_sub, ← anGerm_cstOn ((B i).V : X.Opens) (v k) x hxV]
      rfl
    have hfg : (anIdeal I x).FG := by
      have := (isComparison_toScheme (X := X)).isNoetherianRing_stalk x
      exact IsNoetherian.noetherian _
    exact Ideal.exists_pow_le_of_le_radical_of_fg (hIJ.trans hJ) hfg
  choose! k hk using key
  refine ⟨I, 1 + ∑ x ∈ hfin.toFinset, k x, hI ▸ hTfin, by omega, fun x a ha t ↦ ?_⟩
  by_cases hx : x ∈ S
  · refine Module.mem_annihilator.mp (hk x hx (Ideal.pow_le_pow_right ?_ ha)) t
    have := Finset.single_le_sum (f := k) (fun i _ ↦ Nat.zero_le (k i)) (hfin.mem_toFinset.mpr hx)
    omega
  · have : Subsingleton (𝓒.presheaf.stalk x) := not_not.mp hx
    exact Subsingleton.elim _ _

end AnalyticGluing

end SGA.SGA1.ExposeXII
