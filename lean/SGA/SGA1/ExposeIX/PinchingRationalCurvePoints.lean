/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.PinchingRationalCurve

/-!
# SGA 1, IX.5.5: rational curves with several singular points

`PinchingRationalCurve` treats IX.5.5, where the curve has one singular point. Here it may have
several.

* `nonempty_freeProfiniteGroup_equiv_of_isDiscrete`: IX.5.4 for a simply connected `S'` and any
  closed discrete set `T`. The group `π₁(S)` is the free profinite group with `n(s) - 1` generators
  for each point `s` of `T`.
* `nonempty_freeProfiniteGroup_equiv_of_projectiveLine_of_finite`: IX.5.5 for a finite set `T` of
  closed points of a curve `S` with a finite surjective map from `ℙ¹`. The group `π₁(S)` is the free
  profinite group on `∑ (n(s) - 1)` generators, where `s` runs over `T`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt etaleFundamentalGroup)

/-- IX.5.4 for the set `T`: the index set of the generators has `n(s) - 1` elements for each `s`. -/
lemma PinchingData.exists_of_isDiscrete {S S' : Scheme.{u}} (g : S' ⟶ S) [IsFinite g]
    [Surjective g] (T : Set S) (hT : IsClosed T) (hT' : _root_.IsDiscrete T)
    (hsep : ∀ s ∈ T, IsSepClosed (S.residueField s))
    (h : ∀ s ∉ T, geometricFibreCard g s = 1) :
    ∃ D : PinchingData g, Nonempty (D.Gen ≃ Σ s : T, Fin (geometricFibreCard g s - 1)) := by
  classical
  have hx (s : S) : Nonempty {x : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S' //
      x ≫ g = ExposeV.geometricPointAt S s} := by
    obtain ⟨y, hy⟩ := g.surjective s
    obtain ⟨x, hx, -⟩ := exists_geometricPoint g (ExposeV.geometricPointAt S s) y
      (hy.trans (ComponentPoints.centre_geometricPointAt S s).symm)
    exact ⟨⟨x, hx⟩⟩
  let D : PinchingData g :=
    { T := T
      isClosed := hT
      isDiscrete := hT'
      card_eq_one := h
      isSepClosed := hsep
      K := fun s ↦ AlgebraicClosure (S.residueField s.1)
      p := fun s ↦ ExposeV.geometricPointAt S s.1
      centre_p := fun s ↦ ComponentPoints.centre_geometricPointAt S s.1
      base := fun s ↦ (hx s.1).some }
  refine ⟨D, ⟨Equiv.sigmaCongrRight fun s ↦ ?_⟩⟩
  have : Finite (D.Pt s) := D.finite_pt s
  have := Fintype.ofFinite (D.Pt s)
  have hcard : Nat.card {x : D.Pt s // x ≠ D.base s} = geometricFibreCard g s - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    rfl
  exact (Finite.equivFin _).trans (finCongr hcard)

/-- **IX.5.4** for a simply connected `S'`: let `T` be a closed discrete subset of `S` whose points
have separably closed residue fields, and suppose `n(s) = 1` for the other points. Then `π₁(S)` is
the free profinite group with `n(s) - 1` generators for each `s ∈ T`. -/
theorem nonempty_freeProfiniteGroup_equiv_of_isDiscrete {S S' : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [LocallyOfFinitePresentation g] [Surjective g] [ConnectedSpace S']
    (hS' : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ S'),
      Subsingleton (etaleFundamentalGroup Ω a)) (T : Set S) (hT : IsClosed T)
    (hT' : _root_.IsDiscrete T) (hsep : ∀ s ∈ T, IsSepClosed (S.residueField s))
    (h : ∀ s ∉ T, geometricFibreCard g s = 1) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ S) :
    Nonempty (FreeProfiniteGroup (Σ s : T, Fin (geometricFibreCard g s - 1)) ≃ₜ*
      etaleFundamentalGroup Ω t) := by
  have : ConnectedSpace S := g.surjective.connectedSpace g.continuous
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S')
  let x := ExposeV.geometricPointAt S' y₀
  obtain ⟨D, ⟨e⟩⟩ := PinchingData.exists_of_isDiscrete g T hT hT' hsep h
  obtain ⟨γ⟩ := D.nonempty_paths x
  have := hS' _ x
  have e₁ := D.freeProfiniteGroupEquiv γ
  obtain ⟨e₃⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv _ Ω (x ≫ g) t
  exact ⟨((FreeProfiniteGroup.congr e).symm.trans e₁).trans e₃⟩

/-- **IX.5.5**, for several singular points. Let `k` be an algebraically closed field, `S` a scheme
locally of finite type over `k` and `g : ℙ¹ ⟶ S` a finite surjective morphism. Let `T` be a finite
set of closed points of `S`, and suppose that the fibres at the other points have exactly one
geometric point. Then `π₁(S)` is the free profinite group on `∑ (n(s) - 1)` generators, where `s`
runs over `T` and `n(s)` is the number of points of the fibre at `s`.

In SGA, `T` has one point. -/
theorem nonempty_freeProfiniteGroup_equiv_of_projectiveLine_of_finite {k : Type u} [Field k]
    [IsAlgClosed k] {S : Scheme.{u}} (τ : S ⟶ Spec (.of k)) [LocallyOfFiniteType τ]
    (g : ExposeXI.projectiveSpace k 1 ⟶ S) [IsFinite g] [Surjective g] (T : Finset S)
    (hT : ∀ s ∈ T, IsClosed ({s} : Set S)) (h : ∀ s ∉ T, geometricFibreCard g s = 1) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ S) :
    Nonempty (FreeProfiniteGroup (ULift.{u} (Fin (∑ s ∈ T, (geometricFibreCard g s - 1)))) ≃ₜ*
      etaleFundamentalGroup Ω t) := by
  classical
  have hP := ExposeXI.ProjectiveSpace.isSimplyConnected_projectiveSpace k 1
  have := hP.1
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian τ
  have hsep : ∀ s ∈ (T : Set S), IsSepClosed (S.residueField s) := by
    intro s hs
    have e := (residueFieldIsoBase τ s (hT s hs)).commRingCatIsoToRingEquiv
    have : IsAlgClosed (S.residueField s) := IsAlgClosed.of_ringEquiv k _ e.symm
    infer_instance
  have hcl (A : Set S) (hA : A ⊆ T) : IsClosed A := by
    rw [← Set.biUnion_of_singleton A]
    exact (T.finite_toSet.subset hA).isClosed_biUnion fun s hs ↦ hT s (hA hs)
  have hdisc : _root_.IsDiscrete (T : Set S) := by
    rw [isDiscrete_iff_forall_mem_exists_isClosed]
    exact fun A hA ↦ ⟨A, hcl A hA, Set.inter_eq_left.2 hA⟩
  obtain ⟨e⟩ := nonempty_freeProfiniteGroup_equiv_of_isDiscrete g
    (fun Ω _ _ a ↦ (ExposeXI.isSimplyConnected_iff_subsingleton Ω a).mp hP) (T : Set S)
    (hcl _ subset_rfl) hdisc hsep (fun s hs ↦ h s (by simpa using hs)) Ω t
  have hcard : Nat.card (Σ s : (T : Set S), Fin (geometricFibreCard g s - 1)) =
      ∑ s ∈ T, (geometricFibreCard g s - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort T fun s ↦ geometricFibreCard g s - 1
  have e' := (Finite.equivFin (Σ s : (T : Set S), Fin (geometricFibreCard g s - 1))).trans
    ((finCongr hcard).trans Equiv.ulift.symm)
  exact ⟨(FreeProfiniteGroup.congr e').symm.trans e⟩

end SGA.SGA1.ExposeIX
