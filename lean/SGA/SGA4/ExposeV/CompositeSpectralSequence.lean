/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeV.SpectralSequences
import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# SGA 4 V 0.3: when does the spectral sequence of a composite functor exist?

Let `F : A ⥤ B` and `G : B ⥤ D` be left exact additive functors between abelian categories, with enough injective objects in `A` and `B`.

* `isZero_of_exists_spectralSequence`: V 0.3, (i) ⇒ (ii). If each injective object `I` has a spectral sequence
  `R^p G (R^q F (I)) ⇒ R^{p+q} (G ∘ F) (I)`, then `F` sends injective objects to objects which are acyclic for `G`.
* `exists_spectralSequence_iff`: V 0.3 as an equivalence. (i) is: each object has such a spectral sequence. SGA asks also that it is functorial.

Proof of (i) ⇒ (ii). For `I` injective, only the row `q = 0` of the second page is not zero. So all differentials are zero from this page on, and the term
`(p, 0)` of the last page is `R^p G (F I)`. It is a quotient of two subobjects of `R^p (G ∘ F) (I) = 0`.
-/

universe v v' v'' u u' u''

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Row

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- A term which is zero on one page is zero on the later pages. -/
theorem isZero_page_of_le {r₀ : ℤ} (E : CohomologicalSpectralSequence D r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : ℤ × ℤ)
    (hz : IsZero ((E.page r hr).X pq)) (s : ℤ) (hs : r ≤ s) : IsZero ((E.page s (hr.trans hs)).X pq) := by
  induction s, hs using Int.leInduction with
  | base => exact hz
  | succ m hm ih => exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ih) (E.iso m (m + 1) pq rfl (hr.trans hm)).symm

/-- A term of a page of a spectral sequence is zero, if this term is zero on the next page and the terms before and after it are zero. -/
theorem isZero_page_of_isZero_next {r₀ : ℤ} (E : CohomologicalSpectralSequence D r₀) (m : ℤ) (hm : r₀ ≤ m) (pq : ℤ × ℤ)
    (hprev : IsZero ((E.page m hm).X (pq.1 - m, pq.2 - (1 - m)))) (hnext : IsZero ((E.page m hm).X (pq.1 + m, pq.2 + (1 - m))))
    (h : IsZero ((E.page (m + 1) (hm.trans (by omega))).X pq)) : IsZero ((E.page m hm).X pq) := by
  have h₁ : IsZero ((E.page m hm).homology pq) := h.of_iso (E.iso m (m + 1) pq rfl hm)
  have hex : ((E.page m hm).sc pq).Exact := (ShortComplex.exact_iff_isZero_homology _).2 h₁
  refine hex.isZero_of_both_zeros ?_ ?_
  · by_cases hr : (ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).Rel ((ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).prev pq) pq
    · have e : (ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).prev pq = (pq.1 - m, pq.2 - (1 - m)) := eq_sub_of_add_eq hr
      refine IsZero.eq_of_src ?_ _ _
      change IsZero ((E.page m hm).X ((ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).prev pq))
      rw [e]
      exact hprev
    · exact (E.page m hm).shape _ _ hr
  · by_cases hr : (ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).Rel pq ((ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).next pq)
    · have e : (ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).next pq = (pq.1 + m, pq.2 + (1 - m)) := hr.symm
      refine IsZero.eq_of_tgt ?_ _ _
      change IsZero ((E.page m hm).X ((ComplexShape.up' ((m, 1 - m) : ℤ × ℤ)).next pq))
      rw [e]
      exact hnext
    · exact (E.page m hm).shape _ _ hr

/-- If only the row `q = 0` of the second page is not zero, and the spectral sequence abuts to zero in degree `p`, then the term `(p, 0)` of the second page
is zero. -/
theorem isZero_page_two_of_abutsTo {E : CohomologicalSpectralSequence D 0} {H : ℤ → D} (hE : SpectralSequence.AbutsTo E H)
    (hrow : ∀ p q : ℤ, q ≠ 0 → IsZero ((E.page 2 zero_le_two).X (p, q))) (p : ℤ) (hp : IsZero (H p)) :
    IsZero ((E.page 2 zero_le_two).X (p, 0)) := by
  obtain ⟨hinf, F, hF, -, hgr⟩ := hE
  have hpinf := hinf p 0
  -- the last page
  have h₁ : IsZero (E.pageInfinity (p, 0)) := by
    refine IsZero.of_iso ?_ (hgr p 0).some
    have hH : IsZero (H (p + 0)) := by rwa [add_zero]
    have hS : IsZero ((F (p + 0) p : Subobject (H (p + 0))) : D) := hH.of_mono (F (p + 0) p).arrow
    exact hS.of_epi (cokernel.π _)
  -- one page after the other
  have key : ∀ m : ℤ, ∀ hm : 2 ≤ m, IsZero ((E.page m (zero_le_two.trans hm)).X (p, 0)) → IsZero ((E.page 2 zero_le_two).X (p, 0)) := by
    intro m hm
    induction m, hm using Int.leInduction with
    | base => exact id
    | succ m hm ih =>
      intro h
      have hrow' (a b : ℤ) (hb : b ≠ 0) : IsZero ((E.page m (zero_le_two.trans hm)).X (a, b)) :=
        isZero_page_of_le E zero_le_two (a, b) (hrow a b hb) m hm
      exact ih (isZero_page_of_isZero_next E m _ (p, 0) (hrow' _ _ (by dsimp; omega)) (hrow' _ _ (by dsimp; omega)) h)
  have h2 : (2 : ℤ) ≤ max 2 (E.rMin (p, 0)) := le_max_left _ _
  have : E.HasEdgeMonoAtFrom (p, 0) (max 2 (E.rMin (p, 0))) := ⟨(E.rToMin_LE_rMin (p, 0)).trans (le_max_right _ _)⟩
  have : E.HasEdgeEpiAtFrom (p, 0) (max 2 (E.rMin (p, 0))) := ⟨(E.rFromMin_LE_rMin (p, 0)).trans (le_max_right _ _)⟩
  exact key _ h2 (h₁.of_iso (E.pageInfinityIso (p, 0) (max 2 (E.rMin (p, 0)))).symm)

end Row

variable {A : Type u} {B : Type u'} {D : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} D] [Abelian A] [Abelian B] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive] [PreservesFiniteLimits F]

/-- `X` has a spectral sequence `R^p G (R^q F (X)) ⇒ R^{p+q} (G ∘ F) (X)`. -/
def HasCompositeSpectralSequence (X : A) : Prop :=
  ∃ E : CohomologicalSpectralSequence D 0,
    (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅ (G.rightDerivedPlus p).obj ((F.rightDerivedPlus q).obj X))) ∧
      SpectralSequence.AbutsTo E (fun n ↦ ((F ⋙ G).rightDerivedPlus n).obj X)

/-- V.0.3, (i) ⇒ (ii): if the injective object `I` has a spectral sequence `R^p G (R^q F (I)) ⇒ R^{p+q} (G ∘ F) (I)`, then `R^p G (F I) = 0` for `p > 0`. -/
theorem isZero_of_exists_spectralSequence (I : A) [Injective I] (h : HasCompositeSpectralSequence F G I) (p : ℤ) (hp : 0 < p) :
    IsZero ((G.rightDerivedPlus p).obj (F.obj I)) := by
  obtain ⟨E, hE, habuts⟩ := h
  let : G.rightDerivedFunctorPlus.CommShift ℤ := G.commShiftRightDerivedFunctorPlus
  have : G.rightDerivedFunctorPlus.IsTriangulated := G.isTriangulated_rightDerivedFunctorPlus
  have hadd (a : ℤ) : (G.rightDerivedPlus a).Additive := by
    unfold Functor.rightDerivedPlus
    infer_instance
  have hrow (a b : ℤ) (hb : b ≠ 0) : IsZero ((E.page 2 zero_le_two).X (a, b)) :=
    ((G.rightDerivedPlus a).map_isZero (F.isZero_rightDerivedPlus_obj_injective b hb I)).of_iso (hE a b).some
  have h₁ := isZero_page_two_of_abutsTo habuts hrow p ((F ⋙ G).isZero_rightDerivedPlus_obj_injective p hp.ne' I)
  have e : (F.rightDerivedPlus 0).obj I ≅ F.obj I :=
    ((Stacks.DerivedIndexing.rightDerivedIso F 0).app I).symm ≪≫ F.rightDerivedZeroIsoSelf.app I
  exact h₁.of_iso ((hE p 0).some ≪≫ (G.rightDerivedPlus p).mapIso e).symm

/-- V.0.3: the spectral sequence `R^p G (R^q F (X)) ⇒ R^{p+q} (G ∘ F) (X)` exists for every object `X`, if and only if `F` sends injective objects to objects
which are acyclic for `G`. (SGA asks also that the spectral sequence is functorial in `X`.) -/
theorem exists_spectralSequence_iff [PreservesFiniteLimits G] : (∀ X : A, HasCompositeSpectralSequence F G X) ↔
    ∀ (I : A) [Injective I] (p : ℤ), 0 < p → IsZero ((G.rightDerivedPlus p).obj (F.obj I)) := by
  refine ⟨fun h I _ p hp ↦ isZero_of_exists_spectralSequence F G I (h I) p hp, fun h X ↦ ?_⟩
  obtain ⟨K, hrest⟩ := Functor.exists_abutsTo_homology_rightDerivedFunctorPlus_comp F G
    (fun I _ ↦ ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus G (F.obj I)).2 ‹_›).2 fun p hp ↦ h I p hp)
    ((DerivedCategory.Plus.singleFunctor A 0).obj X)
  obtain ⟨E, -, hE, habuts⟩ := hrest _ (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl)
  exact ⟨E, hE, habuts⟩

end SGA.SGA4.ExposeV
