/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.DescentFinitePresentation
import SGA.SGA1.ExposeIX.PinchingPresentation
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected

/-!
# SGA 1, IX.5.5: rational curves with one singular point

* `PinchingData.freeProfiniteGroupEquiv`: if `S'` is simply connected, the fundamental group of a
  scheme `S` obtained from `S'` by pinching (IX.5.4) is a free profinite group, with one generator
  for every point of the sets `I_s` that is not the chosen one.
* `nonempty_freeProfiniteGroup_equiv_of_projectiveLine` (IX.5.5): let `k` be algebraically closed
  and `g : ℙ¹ ⟶ S` a finite surjective morphism to a scheme locally of finite type over `k`, such
  that every fibre except the one at `s₀` has exactly one geometric point. Then `π₁(S)` is the free
  profinite group on `n - 1` generators, where `n` is the number of points of the fibre at `s₀`.

If `S` is a complete rational curve with one singular point `s₀` and `g` is its normalization, `n`
is SGA's number of analytic branches at `s₀`. For an ordinary double point `n = 2` and
`π₁(S) = ẑ`; for a cusp `n = 1` and `π₁(S) = 1`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt etaleFundamentalGroup)

/-- Subgroups `P i` that are trivial can be left out of a group of Galois type. -/
lemma IsGaloisTypeCompletion.of_subsingleton {I J : Type*} {P : I → Type*} {P' : J → Type*}
    [∀ i, Group (P i)] [∀ i, TopologicalSpace (P i)] [∀ j, Group (P' j)]
    [∀ j, TopologicalSpace (P' j)] {G : Type*} [Group G] {ι : ∀ i, P i →* G}
    {ι' : ∀ j, P' j →* G} {Q : Type*} [Group Q] [TopologicalSpace Q] {η : G →* Q}
    (hη : IsGaloisTypeCompletion ι η) (hP : ∀ i, Subsingleton (P i))
    (hP' : ∀ j, Subsingleton (P' j)) : IsGaloisTypeCompletion ι' η where
  denseRange := hη.denseRange
  continuous_comp j := have := hP' j; continuous_of_discreteTopology
  exists_comap_le hN := hη.exists_comap_le
    { normal := hN.normal
      finiteIndex := hN.finiteIndex
      isOpen_comap := fun i ↦ have := hP i; isOpen_discrete _ }

/-- The free product of a trivial group and of `G` is `G`. -/
def coprodEquivOfSubsingleton (P G : Type*) [Group P] [Group G] [Subsingleton P] :
    Monoid.Coprod P G ≃* G :=
  MonoidHom.toMulEquiv Monoid.Coprod.snd Monoid.Coprod.inr
    (by
      ext x
      · obtain rfl : x = 1 := Subsingleton.elim _ _
        simp
      · simp)
    (by ext x; simp)

namespace PinchingData

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : PinchingData g) {Ω : Type u} [Field Ω]
  {a : Spec (.of Ω) ⟶ S'} (γ : D.Paths a) [IsFinite g] [IsSepClosed Ω]
  [LocallyOfFinitePresentation g] [ConnectedSpace S']

/-- IX.5.4 for a simply connected `S'`: `π₁(S)` is the free profinite group on the `g_i`,
`i ∈ I'`. -/
noncomputable def freeProfiniteGroupEquiv [Subsingleton (etaleFundamentalGroup Ω a)] :
    FreeProfiniteGroup D.Gen ≃ₜ* etaleFundamentalGroup Ω (a ≫ g) :=
  have := D.connectedSpace
  have h := (D.isGaloisTypeCompletion_pinchHom γ).of_mulEquiv
    (coprodEquivOfSubsingleton (etaleFundamentalGroup Ω a) (FreeGroup D.Gen))
    (ι' := fun _ ↦ 1) fun _ x ↦ by
      obtain rfl : x = 1 := Subsingleton.elim _ _
      simp
  have h' : IsGaloisTypeCompletion (freeProfiniteFamily D.Gen) _ :=
    h.of_subsingleton (fun _ ↦ inferInstance) (fun i ↦ i.elim)
  h'.galoisTypeGroupEquiv

omit [IsSepClosed Ω] [LocallyOfFinitePresentation g] [ConnectedSpace S'] in
/-- The sets `I_s` are finite. -/
lemma finite_pt (s : D.T) : Finite (D.Pt s) := by
  have hfin : (g ⁻¹' {(s : S)}).Finite := g.finite_preimage_singleton s
  have := hfin.to_subtype
  have hc (x : D.Pt s) : g (centre x.1) = s := by rw [← centre_comp, x.2, D.centre_p]
  refine Finite.of_injective (fun x : D.Pt s ↦ (⟨centre x.1, hc x⟩ : g ⁻¹' {(s : S)}))
    fun x y h ↦ Subtype.ext ?_
  refine eq_of_centre_eq g (x.2.trans y.2.symm) (congrArg Subtype.val h) ?_
  rw [hc]
  exact D.isSepClosed _ s.2

end PinchingData

/-- IX.5.4 with `T` a single closed point `s₀` with a separably closed residue field. -/
noncomputable def PinchingData.ofPoint {S S' : Scheme.{u}} (g : S' ⟶ S) (s₀ : S)
    (h₀ : IsClosed ({s₀} : Set S)) (hsep : IsSepClosed (S.residueField s₀))
    (h : ∀ s ≠ s₀, geometricFibreCard g s = 1)
    (x₀ : {x : Spec (.of (AlgebraicClosure (S.residueField s₀))) ⟶ S' //
      x ≫ g = ExposeV.geometricPointAt S s₀}) : PinchingData g where
  T := {s₀}
  isClosed := h₀
  isDiscrete := Set.subsingleton_singleton.isDiscrete
  card_eq_one := h
  isSepClosed := by
    rintro _ rfl
    exact hsep
  K s := AlgebraicClosure (S.residueField s.1)
  p s := ExposeV.geometricPointAt S s.1
  centre_p s := ComponentPoints.centre_geometricPointAt S s.1
  base := by
    rintro ⟨s, rfl⟩
    exact x₀

/-- Isomorphic index sets give isomorphic free profinite groups. -/
noncomputable def FreeProfiniteGroup.congr {X Y : Type u} (e : X ≃ Y) :
    FreeProfiniteGroup X ≃ₜ* FreeProfiniteGroup Y :=
  have h := (FreeProfiniteGroup.isGaloisTypeCompletion (X := Y)).of_mulEquiv
    (FreeGroup.freeGroupCongr e.symm) (ι' := freeProfiniteFamily X) fun i ↦ i.elim
  h.galoisTypeGroupEquiv

/-- IX.5.4: the number of generators if `T` has only one point. -/
lemma finite_pinchGen_and_card {T : Type u} {I : T → Type u} [Unique T] (c : ∀ s, I s) (s₀ : T)
    [Finite (I s₀)] :
    Finite (PinchGen I c) ∧ Nat.card (PinchGen I c) = Nat.card (I s₀) - 1 := by
  classical
  obtain rfl : s₀ = default := Subsingleton.elim _ _
  have := Fintype.ofFinite (I default)
  have e : PinchGen I c ≃ {x : I default // x ≠ c default} := Equiv.uniqueSigma _
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- IX.5.4 with one point `s₀`: the number of generators is `n(s₀) - 1`. -/
lemma PinchingData.exists_ofPoint {S S' : Scheme.{u}} (g : S' ⟶ S) [IsFinite g] (s₀ : S)
    (h₀ : IsClosed ({s₀} : Set S)) (hsep : IsSepClosed (S.residueField s₀))
    (h : ∀ s ≠ s₀, geometricFibreCard g s = 1)
    (x₀ : {x : Spec (.of (AlgebraicClosure (S.residueField s₀))) ⟶ S' //
      x ≫ g = ExposeV.geometricPointAt S s₀}) :
    ∃ D : PinchingData g, Finite D.Gen ∧ Nat.card D.Gen = geometricFibreCard g s₀ - 1 := by
  let D := PinchingData.ofPoint g s₀ h₀ hsep h x₀
  have hT : Unique D.T := ⟨⟨⟨s₀, rfl⟩⟩, fun s' ↦ Subtype.ext s'.2⟩
  have hfin : Finite (D.Pt ⟨s₀, rfl⟩) := D.finite_pt _
  exact ⟨D, finite_pinchGen_and_card D.base ⟨s₀, rfl⟩⟩

/-- **IX.5.4** with one point, for a simply connected `S'`: the fundamental group is the free
profinite group on `n(s₀) - 1` generators. -/
theorem nonempty_freeProfiniteGroup_equiv {S S' : Scheme.{u}} (g : S' ⟶ S) [IsFinite g]
    [LocallyOfFinitePresentation g] [Surjective g] [ConnectedSpace S']
    (hS' : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ S'),
      Subsingleton (etaleFundamentalGroup Ω a)) (s₀ : S)
    (h₀ : IsClosed ({s₀} : Set S)) (hsep : IsSepClosed (S.residueField s₀))
    (h : ∀ s ≠ s₀, geometricFibreCard g s = 1) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ S) :
    Nonempty (FreeProfiniteGroup (ULift.{u} (Fin (geometricFibreCard g s₀ - 1))) ≃ₜ*
      etaleFundamentalGroup Ω t) := by
  classical
  have : ConnectedSpace S := g.surjective.connectedSpace g.continuous
  obtain ⟨y, hy⟩ := g.surjective s₀
  obtain ⟨x, hx, -⟩ := exists_geometricPoint g (ExposeV.geometricPointAt S s₀) y
    (hy.trans (ComponentPoints.centre_geometricPointAt S s₀).symm)
  obtain ⟨D, hfin, hcard⟩ := PinchingData.exists_ofPoint g s₀ h₀ hsep h ⟨x, hx⟩
  obtain ⟨γ⟩ := D.nonempty_paths x
  have := hS' _ x
  have e₁ := D.freeProfiniteGroupEquiv γ
  have e₂ : D.Gen ≃ Fin (geometricFibreCard g s₀ - 1) := hcard ▸ Finite.equivFin D.Gen
  obtain ⟨e₃⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv _ Ω (x ≫ g) t
  exact ⟨((FreeProfiniteGroup.congr (e₂.trans Equiv.ulift.symm)).symm.trans e₁).trans e₃⟩

/-- **IX.5.5.** Let `k` be an algebraically closed field, `S` a scheme locally of finite type over
`k` and `g : ℙ¹ ⟶ S` a finite surjective morphism. Suppose that every fibre of `g`, except the one
at a closed point `s₀`, has exactly one geometric point, and let `n` be the number of points of the
fibre at `s₀`. Then `π₁(S)` is the free profinite group on `n - 1` generators.

In SGA, `S` is a complete rational curve with exactly one multiple point `s₀`, `g` is its
normalization, and `n` is the number of analytic branches of `S` at `s₀`. For an ordinary double
point `n = 2`, and `π₁(S)` is `ẑ`. A cusp has `n = 1`, and `π₁(S)` is trivial. -/
theorem nonempty_freeProfiniteGroup_equiv_of_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} (τ : S ⟶ Spec (.of k)) [LocallyOfFiniteType τ]
    (g : ExposeXI.projectiveSpace k 1 ⟶ S) [IsFinite g] [Surjective g] (s₀ : S)
    (h₀ : IsClosed ({s₀} : Set S)) (h : ∀ s ≠ s₀, geometricFibreCard g s = 1) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ S) :
    Nonempty (FreeProfiniteGroup (ULift.{u} (Fin (geometricFibreCard g s₀ - 1))) ≃ₜ*
      etaleFundamentalGroup Ω t) := by
  have hP := ExposeXI.ProjectiveSpace.isSimplyConnected_projectiveSpace k 1
  have := hP.1
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian τ
  have hsep : IsSepClosed (S.residueField s₀) := by
    have e := (residueFieldIsoBase τ s₀ h₀).commRingCatIsoToRingEquiv
    have : IsAlgClosed (S.residueField s₀) := IsAlgClosed.of_ringEquiv k _ e.symm
    infer_instance
  exact nonempty_freeProfiniteGroup_equiv g
    (fun Ω _ _ a ↦ (ExposeXI.isSimplyConnected_iff_subsingleton Ω a).mp hP) s₀ h₀ hsep h Ω t

end SGA.SGA1.ExposeIX
