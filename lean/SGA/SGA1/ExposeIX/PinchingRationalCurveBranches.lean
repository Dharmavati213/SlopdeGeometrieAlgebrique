/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.PinchingRationalCurvePoints
import StacksFrontier.AlgebraicGeometry.Curves.MulticrossSingularityCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationBranches

/-!
# SGA 1, IX.5.5: analytic branches

IX.5.5 counts the generators of `π₁` of a rational curve by the number of analytic branches of the
curve at its singular point. Here we compare this number with the number of points of the fibre of
the normalization.

* `geometricFibreCard_eq_ncard`: for a finite `g` and a point `s` with a separably closed residue
  field, `n(s)` is the number of points of `g⁻¹(s)`.
* `natCast_geometricFibreCard_normalization`: for the normalization of `S`, `n(s)` is the number of
  branches of `S` at `s`: the number of minimal primes of the henselization of `𝒪_{S,s}`.
* `natCast_geometricFibreCard_eq_encard_minimalPrimes`: if `𝒪_{S,s}` has dimension `1`, then `n(s)`
  is the number of minimal primes of the completion of `𝒪_{S,s}`. These are SGA's analytic branches.
* `nonempty_freeProfiniteGroup_equiv_of_rational_curve`: **IX.5.5** in these terms.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt etaleFundamentalGroup)

/-- For a finite `g` and a point `s` whose residue field is separably closed, the number `n(s)` of
geometric points of the fibre is the number of its points. -/
lemma geometricFibreCard_eq_ncard {S S' : Scheme.{u}} (g : S' ⟶ S) [IsFinite g] (s : S)
    (hsep : IsSepClosed (S.residueField s)) : geometricFibreCard g s = (g ⁻¹' {s}).ncard := by
  have hp : centre (ExposeV.geometricPointAt S s) = s := ComponentPoints.centre_geometricPointAt S s
  have hc (x : {x : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S' //
      x ≫ g = ExposeV.geometricPointAt S s}) : g (centre x.1) = s := by
    rw [← centre_comp, x.2, hp]
  rw [Set.ncard_def, Set.encard, ENat.card, geometricFibreCard]
  refine Nat.card_congr (Equiv.ofBijective
    (fun x ↦ (⟨centre x.1, hc x⟩ : (g ⁻¹' {s} : Set S'))) ⟨fun x y h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩)
  · refine Subtype.ext (eq_of_centre_eq g (x.2.trans y.2.symm) (congrArg Subtype.val h) ?_)
    rw [hc]
    exact hsep
  · obtain ⟨x, hx, hxz⟩ := exists_geometricPoint g (ExposeV.geometricPointAt S s) z
      ((show g z = s from hz).trans hp.symm)
    exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩

/-- Composing with an isomorphism does not change the number `n(s)`. -/
lemma geometricFibreCard_iso_comp {S S' S'' : Scheme.{u}} (e : S'' ≅ S') (g : S' ⟶ S) (s : S) :
    geometricFibreCard (e.hom ≫ g) s = geometricFibreCard g s :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.1 ≫ e.hom, by rw [Category.assoc, x.2]⟩
      invFun := fun x ↦ ⟨x.1 ≫ e.inv, by rw [Category.assoc, e.inv_hom_id_assoc, x.2]⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }

section Normalization

variable (S : Scheme.{u})
  (hS : ∀ U : S.Opens, IsCompact (U : Set S) → (irreducibleComponents U).Finite)

/-- For the normalization of `S`, the number `n(s)` is the number of branches of `S` at `s`. -/
theorem natCast_geometricFibreCard_normalization [IsFinite (S.normalization hS)] (s : S)
    (hsep : IsSepClosed (S.residueField s)) :
    (geometricFibreCard (S.normalization hS) s : ℕ∞) = AlgebraicGeometry.numberOfBranches S s := by
  have hfin : ((S.normalization hS) ⁻¹' {s}).Finite :=
    (S.normalization hS).finite_preimage_singleton s
  rw [geometricFibreCard_eq_ncard _ s hsep, hfin.cast_ncard_eq,
    AlgebraicGeometry.numberOfBranches_eq_encard_normalizationFiber S hS s]
  rfl

/-- For the normalization of `S`, if the local ring at `s` has dimension `1`, the number `n(s)` is
the number of analytic branches of `S` at `s`, i.e. the number of minimal primes of the completion
of the local ring. -/
theorem natCast_geometricFibreCard_eq_encard_minimalPrimes [IsFinite (S.normalization hS)]
    [IsLocallyNoetherian S] (s : S) (hsep : IsSepClosed (S.residueField s))
    (hdim : ringKrullDim (S.presheaf.stalk s) = 1) :
    (geometricFibreCard (S.normalization hS) s : ℕ∞) =
      (minimalPrimes (AdicCompletion (IsLocalRing.maximalIdeal (S.presheaf.stalk s))
        (S.presheaf.stalk s))).encard := by
  have : IsSepClosed (IsLocalRing.ResidueField (S.presheaf.stalk s)) := hsep
  rw [natCast_geometricFibreCard_normalization S hS s hsep]
  exact Stacks.Curves.numberOfBranchesOfLocalRing_eq_encard_minimalPrimes_adicCompletion _ hdim

end Normalization

/-- The number of analytic branches of `S` at `s`: the number of minimal primes of the completion of
the local ring at `s` (or `0` if there are infinitely many of them). -/
noncomputable def analyticBranchCard (S : Scheme.{u}) (s : S) : ℕ :=
  (minimalPrimes (AdicCompletion (IsLocalRing.maximalIdeal (S.presheaf.stalk s))
    (S.presheaf.stalk s))).ncard

/-- **IX.5.5**, with the number of analytic branches. Let `S` be a scheme locally of finite type
over an algebraically closed field `k`, whose normalization is `ℙ¹` (a "complete rational curve").
Let `T` be a finite set of closed points of `S` where the local rings have dimension `1`, and suppose that
`S` is unibranch at the other points. Then `π₁(S)` is the free profinite group on `∑ (n(s) - 1)`
generators, where `s` runs over `T` and `n(s)` is the number of analytic branches at `s`.

In SGA, `T` is one point, so that there are `n - 1` generators. -/
theorem nonempty_freeProfiniteGroup_equiv_of_rational_curve {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} (τ : S ⟶ Spec (.of k)) [LocallyOfFiniteType τ]
    (e : ExposeXI.projectiveSpace k 1 ≅ normalizationSchemeOverField k τ) (T : Finset S)
    (hT : ∀ s ∈ T, IsClosed ({s} : Set S))
    (hdim : ∀ s ∈ T, ringKrullDim (S.presheaf.stalk s) = 1)
    (h : ∀ s ∉ T, geometricFibreCard (normalizationOverField k τ) s = 1) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ S) :
    Nonempty (FreeProfiniteGroup (ULift.{u} (Fin (∑ s ∈ T, (analyticBranchCard S s - 1)))) ≃ₜ*
      etaleFundamentalGroup Ω t) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian τ
  have : IsFinite (normalizationOverField k τ) := isFinite_normalizationOverField k τ
  have : Surjective (normalizationOverField k τ) := Scheme.surjective_normalization S _
  have hsep : ∀ s ∈ T, IsSepClosed (S.residueField s) := by
    intro s hs
    have e := (residueFieldIsoBase τ s (hT s hs)).commRingCatIsoToRingEquiv
    have : IsAlgClosed (S.residueField s) := IsAlgClosed.of_ringEquiv k _ e.symm
    infer_instance
  obtain ⟨E⟩ := nonempty_freeProfiniteGroup_equiv_of_projectiveLine_of_finite τ
    (e.hom ≫ normalizationOverField k τ) T hT
    (fun s hs ↦ (geometricFibreCard_iso_comp e _ s).trans (h s hs)) Ω t
  have hsum : ∑ s ∈ T, (geometricFibreCard (e.hom ≫ normalizationOverField k τ) s - 1) =
      ∑ s ∈ T, (analyticBranchCard S s - 1) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have h₁ := natCast_geometricFibreCard_eq_encard_minimalPrimes S _ s (hsep s hs) (hdim s hs)
    rw [geometricFibreCard_iso_comp, analyticBranchCard, Set.ncard_def, ← h₁, ENat.toNat_natCast]
  rw [← hsum]
  exact ⟨E⟩

end SGA.SGA1.ExposeIX
