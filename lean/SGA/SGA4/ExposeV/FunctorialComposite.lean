/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.GrothendieckSpectralSequenceFunctorial

/-!
# SGA 4 V 0.3: the spectral sequence of a composite functor, with its functoriality

Let `F : A ⥤ B` and `G : B ⥤ D` be left exact additive functors between abelian categories, with enough injective objects in `A` and `B`.

`nonempty_spectralFunctor_iff`: V 0.3 in full. There is a spectral sequence `R^p G (R^q F (X)) ⇒ R^{p+q} (G ∘ F) (X)`, functorial in `X`, iff `F` sends
injective objects to objects which are acyclic for `G`.

The functorial spectral sequence is the one of the Stacks library (`natAbutment`). For the other direction: if `X` is injective, then only the row `q = 0`
of the second page can be nonzero. So the term `(p, 0)` of this page is also the term of the last page. It is a piece of `R^p (G ∘ F) (X)`, which is zero
for `p > 0`.
-/

universe v v' v'' u u' u''

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Row

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- A term which is zero on one page is zero on the later pages. -/
theorem isZero_natPage_of_le (E : E₂CohomologicalSpectralSequenceNat D) (pq : ℕ × ℕ) (h : IsZero ((E.page 2 le_rfl).X pq)) (m : ℤ) (hm : 2 ≤ m) :
    IsZero ((E.page m hm).X pq) := by
  induction m, hm using Int.leInduction with
  | base => exact h
  | succ m hm ih => exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ih) (E.iso m (m + 1) pq rfl hm).symm

/-- If all rows `q > 0` of a page are zero, then a term of the row `q = 0` is zero if it is zero on the next page. -/
theorem isZero_natPage_of_isZero_next (E : E₂CohomologicalSpectralSequenceNat D) (m : ℤ) (hm : 2 ≤ m) (p : ℕ)
    (hrow : ∀ a b : ℕ, 0 < b → IsZero ((E.page m hm).X (a, b))) (h : IsZero ((E.page (m + 1) (hm.trans (by omega))).X (p, 0))) :
    IsZero ((E.page m hm).X (p, 0)) := by
  have h₁ : IsZero ((E.page m hm).homology (p, 0)) := h.of_iso (E.iso m (m + 1) (p, 0) rfl hm)
  have hex : ((E.page m hm).sc (p, 0)).Exact := (ShortComplex.exact_iff_isZero_homology _).2 h₁
  refine hex.isZero_of_both_zeros ?_ ?_
  · by_cases hr : (ComplexShape.spectralSequenceNat ((m, 1 - m) : ℤ × ℤ)).Rel
        ((ComplexShape.spectralSequenceNat ((m, 1 - m) : ℤ × ℤ)).prev (p, 0)) (p, 0)
    · have h₂ := ((ComplexShape.spectralSequenceNat_rel_iff _ _ _).1 hr).2
      dsimp only at h₂
      have h₃ : 0 < ((ComplexShape.spectralSequenceNat ((m, 1 - m) : ℤ × ℤ)).prev (p, 0)).2 := by
        push_cast at h₂
        omega
      exact IsZero.eq_of_src (hrow _ _ h₃) _ _
    · exact (E.page m hm).shape _ _ hr
  · refine (E.page m hm).shape _ _ fun hr => ?_
    have h₂ := ((ComplexShape.spectralSequenceNat_rel_iff _ _ _).1 hr).2
    dsimp at h₂
    omega

/-- If only the row `q = 0` of the second page is not zero, and the term `(p, 0)` of the last page is zero, then this term is zero on the second page. -/
theorem isZero_natPage_two_of_pageInfinity (E : E₂CohomologicalSpectralSequenceNat D) (p : ℕ)
    (hrow : ∀ a b : ℕ, 0 < b → IsZero ((E.page 2 le_rfl).X (a, b))) (h : IsZero (E.pageInfinity (p, 0))) :
    IsZero ((E.page 2 le_rfl).X (p, 0)) := by
  have key : ∀ m : ℤ, ∀ hm : 2 ≤ m, IsZero ((E.page m hm).X (p, 0)) → IsZero ((E.page 2 le_rfl).X (p, 0)) := by
    intro m hm
    induction m, hm using Int.leInduction with
    | base => exact id
    | succ m hm ih =>
      exact fun h => ih (isZero_natPage_of_isZero_next E m hm p (fun a b hb => isZero_natPage_of_le E (a, b) (hrow a b hb) m hm) h)
  have h2 : (2 : ℤ) ≤ max 2 (E.rMin (p, 0)) := le_max_left _ _
  have : E.HasEdgeMonoAtFrom (p, 0) (max 2 (E.rMin (p, 0))) := ⟨(E.rToMin_LE_rMin (p, 0)).trans (le_max_right _ _)⟩
  have : E.HasEdgeEpiAtFrom (p, 0) (max 2 (E.rMin (p, 0))) := ⟨(E.rFromMin_LE_rMin (p, 0)).trans (le_max_right _ _)⟩
  exact key _ h2 (h.of_iso (E.pageInfinityIso (p, 0) (max 2 (E.rMin (p, 0)))).symm)

/-- The graded pieces of a filtered object are zero if the object is zero. -/
theorem isZero_gr_of_isZero (X : FilteredObject D ℤᵒᵖ) (h : IsZero (FilteredObject.forget.obj X)) (p : ℤ) :
    IsZero ((FilteredObject.gr p).obj X) := by
  have hmono : Mono (X.filtration.ι.app (op p)) := inferInstance
  have h₁ : IsZero (X.filtration.obj (op p)) := IsZero.of_mono (X.filtration.ι.app (op p)) h
  exact h₁.of_epi (FilteredObject.grMapπ (FilteredObject.succHom p) X)

end Row

variable {A : Type u} {B : Type u'} {D : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} D] [Abelian A] [Abelian B] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]

/-- V.0.3 (i): a spectral sequence, functorial in `X`, whose second page is `R^p G (R^q F (X))` and which abuts to `R^{p+q} (G ∘ F) (X)` with a finite
filtration. All isomorphisms are functorial. -/
structure CompositeSpectralFunctor where
  /-- The spectral sequence of each object. -/
  sequence : A ⥤ E₂CohomologicalSpectralSequenceNat D
  /-- The second page. -/
  pageTwoIso (p q : ℕ) : sequence ⋙ SpectralSequence.pageFunctor _ _ 2 2 ⋙ HomologicalComplex.eval _ _ (p, q) ≅ F.rightDerived q ⋙ G.rightDerived p
  /-- The abutment. -/
  abutment : Stacks.Cohomology.Leray.FunctorialFirstQuadrantAbutsTo sequence fun n => (F ⋙ G).rightDerived n

variable {F G} in
/-- V.0.3, (i) ⇒ (ii): if there is a spectral functor, then `R^p G (F I) = 0` for `I` injective and `p > 0`. -/
theorem CompositeSpectralFunctor.isZero [PreservesFiniteLimits F] [PreservesFiniteLimits G] (S : CompositeSpectralFunctor F G) (I : A) [Injective I] (p : ℕ) (hp : 0 < p) :
    IsZero ((G.rightDerived p).obj (F.obj I)) := by
  have hpage (a b : ℕ) : ((S.sequence.obj I).page 2 le_rfl).X (a, b) ≅ (G.rightDerived a).obj ((F.rightDerived b).obj I) :=
    (S.pageTwoIso a b).app I
  have hrow (a b : ℕ) (hb : 0 < b) : IsZero (((S.sequence.obj I).page 2 le_rfl).X (a, b)) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    refine IsZero.of_iso ?_ (hpage a (b + 1))
    have hz : IsZero ((F.rightDerived (b + 1)).obj I) := Functor.isZero_rightDerived_obj_injective_succ F b I
    have hinj : Injective ((F.rightDerived (b + 1)).obj I) := hz.injective
    cases a with
    | zero => exact (G.map_isZero hz).of_iso (G.rightDerivedZeroIsoSelf.app _)
    | succ a => exact Functor.isZero_rightDerived_obj_injective_succ G a _
  have hab : IsZero (FilteredObject.forget.obj ((S.abutment.filtration (p + 0)).obj I)) := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact IsZero.of_iso (Functor.isZero_rightDerived_obj_injective_succ (F ⋙ G) p I) ((S.abutment.abutmentIso (p + 1 + 0)).app I)
  have hinf : IsZero ((S.sequence.obj I).pageInfinity (p, 0)) :=
    IsZero.of_iso (isZero_gr_of_isZero _ hab p) (S.abutment.gradedIso I p 0)
  have h := isZero_natPage_two_of_pageInfinity _ p hrow hinf
  exact (h.of_iso (hpage p 0).symm).of_iso ((G.rightDerived p).mapIso (F.rightDerivedZeroIsoSelf.app I).symm)

/-- V.0.3, (ii) ⇒ (i): if `F` sends injective objects to objects acyclic for `G`, then there is a spectral functor. -/
noncomputable def compositeSpectralFunctor (h : ∀ I : A, Injective I → G.rightAcyclic (F.obj I)) : CompositeSpectralFunctor F G where
  sequence := Stacks.Cohomology.Grothendieck.derivedTruncationSpectralSequenceNatFunctor F G
  pageTwoIso p q := Stacks.Cohomology.Grothendieck.natPageTwoIso F G p q
  abutment := Stacks.Cohomology.Grothendieck.natAbutment F G h

/-- V.0.3: there is a spectral functor `R^p G (R^q F (X)) ⇒ R^{p+q} (G ∘ F) (X)` iff `R^p G (F I) = 0` for all injective objects `I` and `p > 0`. -/
theorem nonempty_spectralFunctor_iff [PreservesFiniteLimits F] [PreservesFiniteLimits G] : Nonempty (CompositeSpectralFunctor F G) ↔
    ∀ (I : A) [Injective I] (p : ℕ), 0 < p → IsZero ((G.rightDerived p).obj (F.obj I)) := by
  refine ⟨fun ⟨S⟩ I _ p hp => S.isZero I p hp, fun h => ⟨compositeSpectralFunctor F G fun I _ => ?_⟩⟩
  refine ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus G (F.obj I)).2 ‹_›).2 fun p hp => ?_
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  exact (h I n (by omega)).of_iso ((Stacks.Cohomology.HigherDirectImagePresheaf.derivedPlusToStandard G n).app (F.obj I))

end SGA.SGA4.ExposeV
