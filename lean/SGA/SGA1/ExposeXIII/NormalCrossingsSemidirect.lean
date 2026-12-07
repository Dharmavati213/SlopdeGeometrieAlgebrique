/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceSemidirect
import SGA.SGA1.ExposeXIII.TameR1Finite

/-!
# SGA 1, Exposé XIII, 4.5 for the complement of a divisor with normal crossings

* `IsSemidirectBySection`: the conclusion of XIII 4.5. The group `π'₁(X)` is the semidirect product of `π₁^L(X_s)` and of the image of `π₁(S)` by a section.
* `isSemidirectBySection_of_isNormalCrossingsSupport`: this holds for the complement of a divisor with normal crossings in a proper scheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {Ω Ω₀ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω₀] [IsSepClosed Ω₀]

/-- The conclusion of XIII 4.5. Let `o` be a section of `f : X ⟶ S`, and `a` a geometric point of the fibre `X_s` which lies on the section. The group `π'₁(X, a)` is a
semidirect product: the normal factor is `π₁^L(X_s, a)`, and the other factor is the image of `π₁(S, a)` by the section (`w` is a section of `π₁(X) → π₁(S)` with the same
image as the map given by `o`). -/
def IsSemidirectBySection (L : Set ℕ) (f : X ⟶ S) (o : S ⟶ X) (s : Spec (.of Ω₀) ⟶ S) (a : Spec (.of Ω) ⟶ pullback f s)
    (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s) : Prop :=
  ∃ (w : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* FundamentalGroup (a ≫ pullback.fst f s))
    (hcomp : (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp (FundamentalGroup.map (pullback.fst f s) a) = 1),
    (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp w = MonoidHom.id _ ∧
    w.range = ((ExposeV.FEt.fiberCongr Ω ha).conjAut.toMonoidHom.comp (FundamentalGroup.map o ((a ≫ pullback.fst f s) ≫ f))).range ∧
    ∃ (φ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* MulAut (ProLQuotient L (FundamentalGroup a)))
      (e : ProLQuotient L (FundamentalGroup a) ⋊[φ] FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) ≃*
        PrimeQuotient L (FundamentalGroup.map f (a ≫ pullback.fst f s))),
      (∀ y, e (SemidirectProduct.inl y) = proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f _)
        (FundamentalGroup.continuous_map _ _) hcomp y) ∧
      ∀ c, e (SemidirectProduct.inr c) = QuotientGroup.mk (w c)

omit [IsSepClosed Ω] [IsSepClosed Ω₀] in
/-- A scheme with connected geometric fibres and a section over a connected base is connected. -/
lemma connectedSpace_of_section (f : X ⟶ S) [GeometricallyConnected f] (o : S ⟶ X) (ho : o ≫ f = 𝟙 S) [ConnectedSpace S] : ConnectedSpace X := by
  have hof (t : S) : f (o t) = t := (Scheme.Hom.comp_apply o f t).symm.trans congr($ho t)
  have hfib (x : X) (U : Set X) (hU : IsClopen U) (hx : o (f x) ∈ U) : x ∈ U := by
    have hc : ConnectedSpace ↥(pullback f (S.fromSpecResidueField (f x))) :=
      GeometricallyConnected.geometrically_connectedSpace (f := f) (S.fromSpecResidueField (f x)) _ _ (IsPullback.of_hasPullback _ _)
    let π := pullback.fst f (S.fromSpecResidueField (f x))
    have hcl : IsClopen (π ⁻¹' U) := hU.preimage π.continuous
    have hrange (y : X) (hy : f y = f x) : ∃ z, π z = y := by
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := S.fromSpecResidueField (f x)) y (IsLocalRing.closedPoint _)
        (hy.trans (Scheme.fromSpecResidueField_apply (f x) _).symm)
      exact ⟨z, hz⟩
    obtain ⟨z₁, hz₁⟩ := hrange (o (f x)) (hof _)
    obtain ⟨z₂, hz₂⟩ := hrange x rfl
    rcases isClopen_iff.1 hcl with h₁ | h₁
    · have h₂ : z₁ ∈ π ⁻¹' U := by
        change π z₁ ∈ U
        rw [hz₁]
        exact hx
      rw [h₁] at h₂
      exact h₂.elim
    · have h₂ : z₂ ∈ π ⁻¹' U := by
        rw [h₁]
        trivial
      have h₃ : π z₂ ∈ U := h₂
      rwa [hz₂] at h₃
  obtain ⟨t⟩ : Nonempty S := ConnectedSpace.toNonempty
  have hpre : PreconnectedSpace X := preconnectedSpace_iff_clopen.2 fun U hU ↦ by
    rcases isClopen_iff.1 (hU.preimage o.continuous) with h₁ | h₁
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
      have h₂ : o (f x) ∈ Uᶜ := fun h ↦ by
        have h₃ : f x ∈ o ⁻¹' U := h
        rw [h₁] at h₃
        exact h₃
      exact hfib x Uᶜ hU.compl h₂ hx
    · refine Or.inr (Set.eq_univ_of_forall fun x ↦ hfib x U hU ?_)
      have h₃ : f x ∈ o ⁻¹' U := by
        rw [h₁]
        trivial
      exact h₃
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨o t⟩ }

/-- If the short exact sequence of XIII 4.3 is exact, then the conclusion of XIII 4.5 holds. -/
theorem isSemidirectBySection_of_isProLShortExact {f : X ⟶ S} {o : S ⟶ X} {L : Set ℕ} [ConnectedSpace X] [ConnectedSpace S] (ho : o ≫ f = 𝟙 S)
    (s : Spec (.of Ω₀) ⟶ S) (a : Spec (.of Ω) ⟶ pullback f s) (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s))) :
    IsSemidirectBySection L f o s a ha := by
  obtain ⟨w, hw, hr, φ, e, he₁, he₂⟩ := exists_semidirectProduct_of_section_fundamentalGroup ho s a ha hex
  exact ⟨w, hex.1.1, hw, hr, φ, e, he₁, he₂⟩

end SGA.SGA1.ExposeXIII

namespace SGA.SGA1.ExposeXIII

variable {Z S : Scheme.{u}} {Ω Ω₀ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω₀] [IsAlgClosed Ω₀]

/-- **XIII 4.5**, for the complement of a divisor with normal crossings: let `p : Z ⟶ S` be proper and flat, with separable connected geometric fibres, `S` connected and
locally noetherian, and `X` the complement of a divisor of `Z` with normal crossings relative to `S`. Suppose that `X` is smooth over `S` and has a section `o`. Let `L` be
the set of the primes which are invertible on `S`. Then `π'₁(X)` is the semidirect product of `π₁^L(X_s)` and of the image of `π₁(S)` by the section. (SGA has no noetherian
hypothesis, and asks that `Z` is of finite presentation.) -/
theorem isSemidirectBySection_of_isNormalCrossingsSupport (p : Z ⟶ S) [IsProper p] [Flat p] [GeometricallyConnected p] [GeometricallyReduced p] [IsLocallyNoetherian S]
    [ConnectedSpace S] (X : Z.Opens) (hY : IsNormalCrossingsSupport p (X : Set Z)ᶜ) (hX : Smooth (X.ι ≫ p)) (o : S ⟶ X) (ho : o ≫ X.ι ≫ p = 𝟙 S)
    (s : Spec (.of Ω₀) ⟶ S) (a : Spec (.of Ω) ⟶ pullback (X.ι ≫ p) s)
    (ha : ((a ≫ pullback.fst (X.ι ≫ p) s) ≫ X.ι ≫ p) ≫ o = a ≫ pullback.fst (X.ι ≫ p) s) :
    IsSemidirectBySection (primesInvertibleOn S) (X.ι ≫ p) o s a ha := by
  have hex := normalCrossingsShortExactSequence p X hY hX o ho Ω₀ s Ω a
  have hs : Smooth p := smooth_of_isNormalCrossingsSupport hY hX
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY (compl_compl (X : Set Z)).symm
  have hXc : ConnectedSpace ↥(X : Scheme.{u}) := connectedSpace_of_section (X.ι ≫ p) o ho
  exact isSemidirectBySection_of_isProLShortExact (f := X.ι ≫ p) ho s a ha hex

end SGA.SGA1.ExposeXIII
