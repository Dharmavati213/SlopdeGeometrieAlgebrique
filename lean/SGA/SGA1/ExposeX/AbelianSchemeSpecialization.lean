/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import SGA.SGA1.ExposeX.CurveCharZero
import SGA.SGA1.ExposeX.EllipticCurveNotSurfaceGroup
import SGA.SGA1.ExposeX.SpecializationProper

/-!
# SGA 1, X.2.5: specialization need not be injective for a smooth morphism

X.2.5 says that the specialization homomorphism of X.2.4 need not be an isomorphism even if `f` is
smooth, when the special point has characteristic `p > 0`. The example of SGA is an abelian scheme.

* `natCard_hom_le_of_charP`: in characteristic `p`, an abelian variety of dimension `d` has at most
  `p ^ d` continuous homomorphisms from `π₁` to the group with `p` elements.
* `natCard_hom_of_ne_zero`: if `p` is not zero in the field, there are at least `p ^ (2 d)` of them.
* `not_injective_specialization_abelianScheme`: let `X ⟶ Y` be an abelian scheme of relative dimension
  `d ≥ 1`. Suppose that `p` is zero at the point `y₀` and not at the point `y₁`. Then no continuous
  surjective homomorphism `π₁(X̄₁) → π₁(X̄₀)` is injective.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXI

section AbelianVariety

variable (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) (hp : p.Prime)
  (A : Over (Spec (.of k))) [GrpObj A] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- The points of order dividing `n`, written multiplicatively and additively. -/
lemma natCard_torsionPoints [IsCommMonObj A] (n : ℕ) : Nat.card (torsionPoints A n) =
    Nat.card (AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)) (n : ℤ)) := by
  refine Nat.card_congr (Additive.ofMul.subtypeEquiv fun x ↦ ?_)
  rw [AddSubgroup.torsionBy.nsmul_iff]
  exact mem_torsionPoints A

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- Homomorphisms from `π₁(A)` and from the Tate module to a finite group are the same. -/
lemma natCard_hom_tateModule [IsCommMonObj A] {B : Type*} [CommGroup B] [TopologicalSpace B]
    (φ : tateModule A ≃ₜ* ExposeV.etaleFundamentalGroup k (unitSection A)) :
    Nat.card {ρ : ExposeV.etaleFundamentalGroup k (unitSection A) →* B // Continuous ρ} =
      Nat.card {ρ : tateModule A →* B // Continuous ρ} :=
  Nat.card_congr
    { toFun ρ := ⟨ρ.1.comp φ.toMulEquiv.toMonoidHom, ρ.2.comp φ.continuous⟩
      invFun ρ := ⟨ρ.1.comp φ.symm.toMulEquiv.toMonoidHom, ρ.2.comp φ.symm.continuous⟩
      left_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (φ.apply_symm_apply x))
      right_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (φ.symm_apply_apply x)) }

include hp in
/-- In characteristic `p`, an abelian variety of dimension `d` has at most `p ^ d` continuous
homomorphisms from `π₁` to the group with `p` elements. -/
theorem natCard_hom_le_of_charP [CharP k p] {B : Type u} [CommGroup B] [TopologicalSpace B]
    (eB : B ≃* Multiplicative (ZMod p)) :
    Finite {ρ : ExposeV.etaleFundamentalGroup k (unitSection A) →* B // Continuous ρ} ∧
    Nat.card {ρ : ExposeV.etaleFundamentalGroup k (unitSection A) →* B // Continuous ρ} ≤
      p ^ Stacks.Groupoids.abelianVarietyDimension A := by
  have hcomm := isCommMonObj_of_smooth A
  have hab : AlgebraicGeometry.IsAbelianVariety k A := isAbelianVariety_of_smooth A
  obtain ⟨φ, -⟩ := abelianVarietyFundamentalGroupStatement k A
  let p' : ℕ+ := ⟨p, hp.pos⟩
  have : Finite (torsionPoints A (p' : ℕ)) := finite_torsionPoints_of_pos A p'.pos
  obtain ⟨hf, hle⟩ := natCard_hom_tateModule_le (G := A) (ℓ := p') eB
  obtain ⟨f, hfd, hf'⟩ := Stacks.Groupoids.exists_torsionBy_char_pow_addEquiv k A p hp.pos
  obtain ⟨e⟩ := hf' 1
  have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
  have hK : Nat.card (torsionPoints A (p' : ℕ)) = p ^ f := by
    have h2 := Nat.card_congr e.toEquiv
    rw [← natCard_torsionPoints, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one] at h2
    exact h2
  have hfin : Finite {ρ : tateModule A →* B // Continuous ρ} :=
    Finite.of_injective _ Subtype.val_injective
  refine ⟨Finite.of_injective (β := tateModule A →* B)
    (fun ρ ↦ ρ.1.comp φ.toMulEquiv.toMonoidHom) fun a b h ↦ Subtype.ext ?_, ?_⟩
  · exact (MonoidHom.cancel_right φ.surjective).1 h
  · rw [natCard_hom_tateModule k A φ]
    calc _ ≤ Nat.card (tateModule A →* B) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ p ^ f := hK ▸ hle
      _ ≤ _ := Nat.pow_le_pow_right hp.pos hfd

include hp in
/-- If `p` is not zero in the field, an abelian variety of dimension `d` has at least `p ^ (2 d)`
continuous homomorphisms from `π₁` to the group with `p` elements. -/
theorem natCard_hom_of_ne_zero (hpk : (p : k) ≠ 0) {B : Type u} [CommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] (eB : B ≃* Multiplicative (ZMod p)) :
    p ^ (2 * Stacks.Groupoids.abelianVarietyDimension A) ≤
      Nat.card {ρ : ExposeV.etaleFundamentalGroup k (unitSection A) →* B // Continuous ρ} := by
  have hcomm := isCommMonObj_of_smooth A
  have hab : AlgebraicGeometry.IsAbelianVariety k A := isAbelianVariety_of_smooth A
  obtain ⟨φ, -⟩ := abelianVarietyFundamentalGroupStatement k A
  have hfin (n : ℕ+) : Finite (torsionPoints A n) := finite_torsionPoints_of_pos A n.pos
  let p' : ℕ+ := ⟨p, hp.pos⟩
  have := hfin p'
  have hev : Function.Surjective (tateModuleEval A p') := fun a ↦
    exists_tateModule_apply_eq hfin
      (fun n hn a ↦ Stacks.Groupoids.exists_pow_eq k A n hn.ne' a) p' a
  have hle := natCard_le_natCard_hom_tateModule (G := A) (ℓ := p') eB hev
  obtain ⟨e⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k A p
    (isUnit_iff_ne_zero.2 hpk)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hK : Nat.card (torsionPoints A (p' : ℕ)) =
      p ^ (2 * Stacks.Groupoids.abelianVarietyDimension A) := by
    have h2 := Nat.card_congr e.toEquiv
    rw [← natCard_torsionPoints, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h2
    exact h2
  rw [natCard_hom_tateModule k A φ, ← hK]
  exact hle

end AbelianVariety

section AbelianScheme

variable {Y : Scheme.{u}} (X : Over Y) [GrpObj X] [IsProper X.hom] [GeometricallyConnected X.hom]
  (d : ℕ) [SmoothOfRelativeDimension d X.hom]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [IsAlgClosed Ω₀] [Field Ω₁] [IsAlgClosed Ω₁]

/-- A geometric fibre of an abelian scheme is an abelian variety of the same dimension. -/
lemma abelianVarietyDimension_geometricFibre (b : Spec (.of Ω₀) ⟶ Y) :
    haveI : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
    IsProper ((Over.pullback b).obj X).hom ∧ Smooth ((Over.pullback b).obj X).hom ∧
      ConnectedSpace ((Over.pullback b).obj X).left ∧
      Stacks.Groupoids.abelianVarietyDimension ((Over.pullback b).obj X) = d := by
  have hsm : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  have h1 : IsProper ((Over.pullback b).obj X).hom :=
    inferInstanceAs (IsProper (pullback.snd X.hom b))
  have h2 : Smooth ((Over.pullback b).obj X).hom :=
    inferInstanceAs (Smooth (pullback.snd X.hom b))
  have h3 : ConnectedSpace ((Over.pullback b).obj X).left :=
    GeometricallyConnected.geometrically_connectedSpace (f := X.hom) b _ _
      (IsPullback.of_hasPullback X.hom b)
  have h4 : SmoothOfRelativeDimension d ((Over.pullback b).obj X).hom :=
    smoothOfRelativeDimension_baseChange d (IsPullback.of_hasPullback X.hom b) inferInstance
  have hab : AlgebraicGeometry.IsAbelianVariety Ω₀ ((Over.pullback b).obj X) :=
    isAbelianVariety_of_smooth _
  have hne : Nonempty ((Over.pullback b).obj X).left := h3.toNonempty
  refine ⟨h1, h2, h3, ?_⟩
  have h5 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d
    ((Over.pullback b).obj X).hom
  rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension] at h5
  exact_mod_cast h5

/-- Two isomorphic topological groups have the same number of homomorphisms to a group. -/
lemma natCard_hom_congr {P Q B : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [CommGroup B] [TopologicalSpace B] (e : P ≃ₜ* Q) :
    Nat.card {ρ : P →* B // Continuous ρ} = Nat.card {ρ : Q →* B // Continuous ρ} :=
  Nat.card_congr
    { toFun ρ := ⟨ρ.1.comp e.symm.toMulEquiv.toMonoidHom, ρ.2.comp e.symm.continuous⟩
      invFun ρ := ⟨ρ.1.comp e.toMulEquiv.toMonoidHom, ρ.2.comp e.continuous⟩
      left_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (e.symm_apply_apply x))
      right_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (e.apply_symm_apply x)) }

/-- **X.2.5, smooth morphisms.** Let `X ⟶ Y` be an abelian scheme of relative dimension `d ≥ 1` (a
proper and smooth group scheme with geometrically connected fibres). Let `b₀`, `b₁` be geometric points
of `Y` such that the prime number `p` is zero at `b₀` and not zero at `b₁`. Then the fundamental groups
of the two geometric fibres are not isomorphic. -/
theorem isEmpty_fundamentalGroup_equiv_abelianScheme (hd : 1 ≤ d) (b₀ : Spec (.of Ω₀) ⟶ Y)
    (b₁ : Spec (.of Ω₁) ⟶ Y) (p : ℕ) (hp : p.Prime) (h₀ : (p : Ω₀) = 0) (h₁ : (p : Ω₁) ≠ 0)
    (a₀ : Spec (.of Ω₀) ⟶ pullback X.hom b₀) (a₁ : Spec (.of Ω₁) ⟶ pullback X.hom b₁) :
    IsEmpty (ExposeV.etaleFundamentalGroup Ω₁ a₁ ≃ₜ* ExposeV.etaleFundamentalGroup Ω₀ a₀) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨_, _, _, hd₀⟩ := abelianVarietyDimension_geometricFibre X d b₀
  obtain ⟨_, _, _, hd₁⟩ := abelianVarietyDimension_geometricFibre X d b₁
  let X₀ := (Over.pullback b₀).obj X
  let X₁ := (Over.pullback b₁).obj X
  have : CharP Ω₀ p := by
    obtain ⟨q, hq⟩ := CharP.exists Ω₀
    have h1 : q ∣ p := (CharP.cast_eq_zero_iff Ω₀ q p).1 h₀
    rcases (Nat.dvd_prime hp).1 h1 with rfl | rfl
    · exact absurd (CharP.cast_eq_zero Ω₀ 1) (by rw [Nat.cast_one]; exact one_ne_zero)
    · exact hq
  have : NeZero p := ⟨hp.ne_zero⟩
  let B := ULift.{u} (Multiplicative (ZMod p))
  let _ : TopologicalSpace B := ⊥
  have hB : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨hf, hle⟩ := natCard_hom_le_of_charP Ω₀ p hp X₀ (B := B) MulEquiv.ulift
  have hge := natCard_hom_of_ne_zero Ω₁ p hp X₁ h₁ (B := B) MulEquiv.ulift
  have hc₀ : ConnectedSpace ↥(pullback X.hom b₀) := ‹ConnectedSpace X₀.left›
  have hc₁ : ConnectedSpace ↥(pullback X.hom b₁) := ‹ConnectedSpace X₁.left›
  obtain ⟨e₀⟩ : Nonempty (ExposeV.etaleFundamentalGroup Ω₀ a₀ ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω₀ (unitSection X₀)) :=
    ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv (S := pullback X.hom b₀) Ω₀ Ω₀ a₀
      (unitSection X₀)
  obtain ⟨e₁⟩ : Nonempty (ExposeV.etaleFundamentalGroup Ω₁ (unitSection X₁) ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω₁ a₁) :=
    ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv (S := pullback X.hom b₁) Ω₁ Ω₁
      (unitSection X₁) a₁
  rw [natCard_hom_congr ((e₁.trans e).trans e₀)] at hge
  have h3 := hge.trans hle
  rw [hd₀, hd₁, Nat.pow_le_pow_iff_right hp.one_lt] at h3
  omega

/-- **X.2.5, smooth morphisms.** Let `X ⟶ Y` be an abelian scheme of relative dimension `d ≥ 1`, and
`b₀`, `b₁` geometric points of `Y` such that the prime number `p` is zero at `b₀` and not zero at `b₁`.
Then no continuous surjective homomorphism `π₁(X̄₁) → π₁(X̄₀)` is injective. This applies to the
specialization homomorphism of X.2.4. -/
theorem not_injective_specialization_abelianScheme (hd : 1 ≤ d) (b₀ : Spec (.of Ω₀) ⟶ Y)
    (b₁ : Spec (.of Ω₁) ⟶ Y) (p : ℕ) (hp : p.Prime) (h₀ : (p : Ω₀) = 0) (h₁ : (p : Ω₁) ≠ 0)
    (a₀ : Spec (.of Ω₀) ⟶ pullback X.hom b₀) (a₁ : Spec (.of Ω₁) ⟶ pullback X.hom b₁)
    (sp : ExposeV.etaleFundamentalGroup Ω₁ a₁ →* ExposeV.etaleFundamentalGroup Ω₀ a₀)
    (hsp : Continuous sp) (hsurj : Function.Surjective sp) : ¬ Function.Injective sp := by
  intro hinj
  let E : ExposeV.etaleFundamentalGroup Ω₁ a₁ ≃* ExposeV.etaleFundamentalGroup Ω₀ a₀ :=
    MulEquiv.ofBijective sp ⟨hinj, hsurj⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hsp
  exact (isEmpty_fundamentalGroup_equiv_abelianScheme X d hd b₀ b₁ p hp h₀ h₁ a₀ a₁).false
    { E with
      continuous_toFun := hsp
      continuous_invFun := H.symm.continuous }

/-- X.2.4 and X.2.5 together: an abelian scheme of relative dimension `d ≥ 1` over a locally noetherian
`Y`, and a specialization `y₁ ⤳ y₀` from a point where `p` is not zero to a point where `p` is zero.
There is a continuous surjective homomorphism `π₁(X̄₁) → π₁(X̄₀)`, and none of them is injective. -/
theorem exists_specialization_not_injective_abelianScheme [IsLocallyNoetherian Y] (hd : 1 ≤ d)
    (b₀ : Spec (.of Ω₀) ⟶ Y) (b₁ : Spec (.of Ω₁) ⟶ Y)
    (hb : b₁ (IsLocalRing.closedPoint Ω₁) ⤳ b₀ (IsLocalRing.closedPoint Ω₀))
    (p : ℕ) (hp : p.Prime) (h₀ : (p : Ω₀) = 0) (h₁ : (p : Ω₁) ≠ 0)
    (a₀ : Spec (.of Ω₀) ⟶ pullback X.hom b₀) (a₁ : Spec (.of Ω₁) ⟶ pullback X.hom b₁) :
    ∃ sp : ExposeV.etaleFundamentalGroup Ω₁ a₁ →* ExposeV.etaleFundamentalGroup Ω₀ a₀,
      Continuous sp ∧ Function.Surjective sp ∧ ¬ Function.Injective sp := by
  have hsm : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  have hsep : IsSeparable X.hom := { }
  obtain ⟨sp, h1, h2⟩ := specializationSurjectiveStatement X.hom Ω₀ Ω₁ b₀ b₁ hb a₀ a₁
  exact ⟨sp, h1, h2,
    not_injective_specialization_abelianScheme X d hd b₀ b₁ p hp h₀ h₁ a₀ a₁ sp h1 h2⟩

end AbelianScheme

end SGA.SGA1.ExposeX
