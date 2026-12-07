/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact

/-!
# SGA 1, Exposé XIII, 4.5: the semidirect product

Let `o` be a section of `f : X ⟶ S`, and `a` a geometric point of a fibre `X_s` which lies on the section.

* `exists_section_fundamentalGroup`: the section of `π₁(X) → π₁(S)` given by `o`.
* `exists_semidirectProduct_of_section_fundamentalGroup`: if `1 → π₁^L(X_s) → π'₁(X) → π₁(S) → 1` is exact, then `π'₁(X)` is the semidirect product of the
  image of `π₁(S)` by this section and of `π₁^L(X_s)`.
* `exists_semidirectProduct_of_isLocallyOneAspherical`: this is so under the hypotheses of XIII 4.3.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup etalePushforward etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω] in
/-- Let `x` be a geometric point of `X` on the section `o`. The map `π₁(X) → π₁(S)` has a section `w` with the same image as the map `π₁(S) → π₁(X)` given
by `o`. (The two base points of `X` are equal, but not by definition: so `o` gives a map to the fundamental group at another name of `x`, and
`fiberCongr` is the change of name.) -/
theorem exists_section_fundamentalGroup [ConnectedSpace X] [ConnectedSpace S] (ho : o ≫ f = 𝟙 S) (x : Spec (.of Ω) ⟶ X) (hx : (x ≫ f) ≫ o = x) :
    ∃ w : FundamentalGroup (x ≫ f) →* FundamentalGroup x, (FundamentalGroup.map f x).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω hx).conjAut.toMonoidHom.comp (FundamentalGroup.map o (x ≫ f))).range := by
  let w₀ := (ExposeV.FEt.fiberCongr Ω hx).conjAut.toMonoidHom.comp (FundamentalGroup.map o (x ≫ f))
  have hw : Function.Bijective ((FundamentalGroup.map f x).comp w₀) := by
    obtain ⟨φ, hφ⟩ := ExposeV.etaleFundamentalGroup.exists_map_comp_map_eq_conjAut Ω o f ho (x ≫ f)
    have : (FundamentalGroup.map f x).comp w₀ = (ExposeV.FEt.fiberCongr Ω (congrArg (· ≫ f) hx)).conjAut.toMonoidHom.comp φ.conjAut.toMonoidHom := by
      simp only [w₀]
      rw [← MonoidHom.comp_assoc, FundamentalGroup.map_comp_conjAut_fiberCongr f hx, MonoidHom.comp_assoc]
      exact congrArg _ hφ
    rw [this]
    exact ((ExposeV.FEt.fiberCongr Ω (congrArg (· ≫ f) hx)).conjAut.bijective).comp φ.conjAut.bijective
  let ψ := MulEquiv.ofBijective _ hw
  refine ⟨w₀.comp ψ.symm.toMonoidHom, MonoidHom.ext fun c ↦ ψ.apply_symm_apply c, le_antisymm ?_ ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨ψ.symm c, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨ψ c, congrArg w₀ (ψ.symm_apply_apply c)⟩

/-- **XIII 4.5**: let `o` be a section of `f : X ⟶ S`, and `a` a geometric point of a fibre `X_s` which lies on the section. If
`1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact (XIII 4.3), then `π'₁(X, a)` is a semidirect product: the normal factor is `π₁^L(X_s, a)`, and the
other factor is the image of `π₁(S, a)` by the section (`w` is a section of `π₁(X) → π₁(S)` with the same image as the map given by `o`). -/
theorem exists_semidirectProduct_of_section_fundamentalGroup {L : Set ℕ} [ConnectedSpace X] [ConnectedSpace S] (ho : o ≫ f = 𝟙 S) {Ω₀ : Type u} [Field Ω₀]
    [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) (a : Spec (.of Ω) ⟶ pullback f s)
    (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s))) :
    ∃ w : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* FundamentalGroup (a ≫ pullback.fst f s),
      (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω ha).conjAut.toMonoidHom.comp (FundamentalGroup.map o ((a ≫ pullback.fst f s) ≫ f))).range ∧
      ∃ (φ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* MulAut (ProLQuotient L (FundamentalGroup a)))
        (e : ProLQuotient L (FundamentalGroup a) ⋊[φ] FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) ≃*
          PrimeQuotient L (FundamentalGroup.map f (a ≫ pullback.fst f s))),
        (∀ y, e (SemidirectProduct.inl y) = proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f _)
          (FundamentalGroup.continuous_map _ _) hex.1.1 y) ∧
        ∀ c, e (SemidirectProduct.inr c) = QuotientGroup.mk (w c) := by
  obtain ⟨w, hw, hr⟩ := exists_section_fundamentalGroup ho (a ≫ pullback.fst f s) ha
  exact ⟨w, hw, hr, exists_semidirectProduct_of_isProLShortExact _ _ (FundamentalGroup.continuous_map _ _) hex w hw⟩

/-- **XIII 4.5** under the hypotheses of XIII 4.3 (see `isProLShortExact_of_section` for the differences from SGA). -/
theorem exists_semidirectProduct_of_isLocallyOneAspherical {L : Set ℕ} [ConnectedSpace S] (hf₀ : IsZeroAcyclic f) (hf : IsLocallyOneAspherical L f)
    (ho : o ≫ f = 𝟙 S)
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hR : ∀ (C : Type u) [Group C], IsLGroup L C → IsEtaleLocallyConstructible (directImageR1 f (isSheaf_locConstGroup X C)))
    (hAut : ∀ (C : Type u) [Group C], IsLGroup L C → ∀ (U : S.Etale) (P : R1Torsor f (locConstGroup X C) U),
      IsEtaleLocallyConstructible ((etalePushforward (overBase f U)).obj (Torsor.homSheaf P P)))
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
      IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom f)).obj ((etaleYoneda _).obj (fEtObj E))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] (a : Spec (.of Ω) ⟶ pullback f s)
    (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s) :
    ∃ (w : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* FundamentalGroup (a ≫ pullback.fst f s))
      (hcomp : (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp (FundamentalGroup.map (pullback.fst f s) a) = 1),
      (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω ha).conjAut.toMonoidHom.comp (FundamentalGroup.map o ((a ≫ pullback.fst f s) ≫ f))).range ∧
      ∃ (φ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* MulAut (ProLQuotient L (FundamentalGroup a)))
        (e : ProLQuotient L (FundamentalGroup a) ⋊[φ] FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) ≃*
          PrimeQuotient L (FundamentalGroup.map f (a ≫ pullback.fst f s))),
        (∀ y, e (SemidirectProduct.inl y) = proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f _)
          (FundamentalGroup.continuous_map _ _) hcomp y) ∧
        ∀ c, e (SemidirectProduct.inr c) = QuotientGroup.mk (w c) := by
  have hX : ConnectedSpace X := by
    have : ConnectedSpace (Scheme.Etale.top S).left := ‹ConnectedSpace S›
    have h₁ : ConnectedSpace ↥(pullback (𝟙 S) f) := connectedSpace_pullback_of_isZeroAcyclic hf₀ (Scheme.Etale.top S)
    exact (asIso (pullback.snd (𝟙 S) f)).hom.homeomorph.connectedSpace_iff.1 h₁
  have hex := isProLShortExact_of_section hf₀ hf ho hF hR hAut hE s a
  obtain ⟨w, h₁, h₂, h₃⟩ := exists_semidirectProduct_of_section_fundamentalGroup ho s a ha hex
  exact ⟨w, hex.1.1, h₁, h₂, h₃⟩

end SGA.SGA1.ExposeXIII
