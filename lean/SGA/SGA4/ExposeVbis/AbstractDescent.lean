/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionBoundedBelowSerreEquivalence

/-!
# SGA 4 Vbis 2.2, 2.4: cohomological descent for an exact inverse image

Let `θ` be a flat augmentation of a ringed `D`-topos `(E, A)` to a ringed topos `(S, O_S)`. Definitions
2.2.4–2.2.6 and 2.4.8–2.4.11 and Theorems 2.2.7 and 2.4.12 only use the adjoint functors
`θ̄^* ⊣ θ̄_*` between the abelian categories `Mod(S)` and `Mod(Γ(E))`, the class `G_S` of modules over
`S`, and the class of the sections of `G` that are cocartesian. So here

* `L ⊣ R` are adjoint additive functors between abelian categories with enough injectives, `L` exact;
* `Q` is a class of objects of the first category (`G_S`; the class of all objects in 2.2);
* `P` is a class of objects of the second category (the cocartesian sections of `G`).
-/

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVbis

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (adj : L ⊣ R) (Q : ObjectProperty C) (P : ObjectProperty D)

/-- `D⁺_Q`: the bounded below complexes with cohomology in `Q`. -/
abbrev derivedPlusIn (Q : ObjectProperty C) : ObjectProperty (DerivedCategory.Plus C) :=
  (DerivedCategoryB.derivedCategoryB Q).inverseImage DerivedCategory.Plus.ι

/-- Vbis.2.2.4, 2.2.5, 2.4.8, 2.4.9: cohomological `1`-descent relative to `Q`: the map
`K → Rθ̄_* θ̄^* K` is an isomorphism for each `K` in `D⁺_Q`. SGA defines it by: `θ̄^*` is fully faithful
on `D⁺_Q`; see `IsCohomologicalOneDescent.fullyFaithful` and
`isCohomologicalOneDescent_of_fullyFaithful`. -/
def IsCohomologicalOneDescent : Prop :=
  ∀ K, derivedPlusIn Q K → IsIso (adj.rightDerivedFunctorPlus.unit.app K)

/-- Vbis.2.2.2, 2.4.10: effective descent: `θ̄^*` is an equivalence from `Q` to the cocartesian
sections `P`. -/
structure IsEffectiveDescent (_ : L ⊣ R) (Q : ObjectProperty C) (P : ObjectProperty D) : Prop where
  map : ∀ N, Q N → P (L.obj N)
  isEquivalence : (P.lift (Q.ι ⋙ L) (fun N => map _ N.property)).IsEquivalence

/-- Vbis.2.2.6, 2.4.11: cohomological `2`-descent is `1`-descent and effective descent. -/
structure IsCohomologicalTwoDescent : Prop where
  oneDescent : IsCohomologicalOneDescent adj Q
  effective : IsEffectiveDescent adj Q P

/-- Vbis.2.2.3.1, 2.4.7.1: the functors `θ̄^*` and `Rθ̄_*` on `D⁺` are adjoint. -/
noncomputable def derivedAdjunction :
    L.rightDerivedFunctorPlus ⊣ R.rightDerivedFunctorPlus :=
  adj.rightDerivedFunctorPlus

variable {adj Q P}

/-- Vbis.2.2.5, 2.4.9: `1`-descent makes `θ̄^*` fully faithful on `D⁺_Q`. -/
noncomputable def IsCohomologicalOneDescent.fullyFaithful (h : IsCohomologicalOneDescent adj Q) :
    ((derivedPlusIn Q).ι ⋙ L.rightDerivedFunctorPlus).FullyFaithful :=
  adj.rightDerivedFunctorPlus.fullyFaithfulιCompLeftAdjointOfLE h

/-- Vbis.2.2.5, 2.4.9, conversely: if `θ̄^*` is fully faithful on `D⁺_Q` and `Rθ̄_* θ̄^*` sends `D⁺_Q` to
itself (this is 2.4.6; it is clear when `Q` is the class of all objects), there is `1`-descent. -/
theorem isCohomologicalOneDescent_of_fullyFaithful
    (h : ((derivedPlusIn Q).ι ⋙ L.rightDerivedFunctorPlus).FullyFaithful)
    (hR : ∀ K, derivedPlusIn Q K → derivedPlusIn Q
      (R.rightDerivedFunctorPlus.obj (L.rightDerivedFunctorPlus.obj K))) :
    IsCohomologicalOneDescent adj Q := by
  intro K hK
  let K' : (derivedPlusIn Q).FullSubcategory := ⟨K, hK⟩
  let M' : (derivedPlusIn Q).FullSubcategory := ⟨_, hR K hK⟩
  let η : K' ⟶ M' := ObjectProperty.homMk (adj.rightDerivedFunctorPlus.unit.app K)
  have : IsIso η := by
    rw [isIso_iff_yoneda_map_bijective]
    intro X
    let a : (X ⟶ K') → (X ⟶ M') := fun f => f ≫ η
    let e₁ : (X ⟶ K') ≃ (L.rightDerivedFunctorPlus.obj X.obj ⟶ L.rightDerivedFunctorPlus.obj K) :=
      h.homEquiv
    let e₂ : (X ⟶ M') ≃ (X.obj ⟶ M'.obj) := (derivedPlusIn Q).fullyFaithfulι.homEquiv
    let e₃ : (L.rightDerivedFunctorPlus.obj X.obj ⟶ L.rightDerivedFunctorPlus.obj K) ≃
        (X.obj ⟶ M'.obj) := adj.rightDerivedFunctorPlus.homEquiv _ _
    have ha : a = e₂.symm ∘ e₃ ∘ e₁ := by
      funext f
      apply e₂.injective
      refine Eq.trans ?_ (e₂.apply_symm_apply _).symm
      refine Eq.trans ?_ (adj.rightDerivedFunctorPlus.homEquiv_unit _ _ _).symm
      exact (adj.rightDerivedFunctorPlus.unit.naturality f.hom)
    change Function.Bijective a
    rw [ha]
    exact e₂.symm.bijective.comp (e₃.bijective.comp e₁.bijective)
  exact inferInstanceAs (IsIso ((derivedPlusIn Q).ι.map η))

/-- **Vbis.2.2.7, 2.4.12.** For `2`-descent, `θ̄^*` is an equivalence from `D⁺_Q` to the complexes whose
cohomology is in `P` (the cohomological descent data), and `Rθ̄_*` is its inverse. In particular the
essential image of `θ̄^*` is the class of the cohomological descent data. The extra condition `hQ`: an
object `N` with `θ̄^* N` in `P` is in `Q` (clear in 2.2, where `Q` is the class of all objects). -/
noncomputable def IsCohomologicalTwoDescent.equivalence [Q.IsClosedUnderIsomorphisms]
    [Q.ContainsZero] [P.IsClosedUnderIsomorphisms] (h : IsCohomologicalTwoDescent adj Q P)
    (hQ : ∀ N, P (L.obj N) → Q N) :
    (derivedPlusIn Q).FullSubcategory ≌ (derivedPlusIn P).FullSubcategory :=
  adj.rightDerivedFunctorPlusEquivalenceOfProp Q P h.effective.map hQ h.oneDescent fun M hM => by
    have := h.effective.isEquivalence
    let F := P.lift (Q.ι ⋙ L) (fun N => h.effective.map _ N.property)
    exact ⟨(F.objPreimage ⟨M, hM⟩).obj, (F.objPreimage ⟨M, hM⟩).property,
      ⟨P.ι.mapIso (F.objObjPreimageIso ⟨M, hM⟩)⟩⟩

/-- Vbis.2.2.7, 2.4.12: the essential image of `θ̄^*` on `D⁺_Q` is the class of the complexes whose
cohomology is in `P`. -/
theorem IsCohomologicalTwoDescent.essImage_iff [Q.IsClosedUnderIsomorphisms]
    [Q.ContainsZero] [P.IsClosedUnderIsomorphisms] (h : IsCohomologicalTwoDescent adj Q P)
    (hQ : ∀ N, P (L.obj N) → Q N) (M : DerivedCategory.Plus D) :
    ((derivedPlusIn Q).ι ⋙ L.rightDerivedFunctorPlus).essImage M ↔ derivedPlusIn P M := by
  constructor
  · rintro ⟨K, ⟨e⟩⟩ q
    exact P.prop_of_iso ((DerivedCategory.Plus.homologyFunctor D q).mapIso e)
      (Adjunction.derivedCategoryB_rightDerivedFunctorPlus_obj_of_prop Q P h.effective.map K.obj
        K.property q)
  · intro hM
    let E := h.equivalence hQ
    exact ⟨E.inverse.obj ⟨M, hM⟩, ⟨(derivedPlusIn P).ι.mapIso (E.counitIso.app ⟨M, hM⟩)⟩⟩

end SGA.SGA4.ExposeVbis
