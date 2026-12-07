/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupSystem
import SGA.SGA1.ExposeXIII.FiniteEtaleQuotientModel
import SGA.SGA1.ExposeXIII.InvariantOpenSubgroups

/-!
# SGA 1, Exposé XIII, 4.5: a profinite group with an action of `π₁(S)` gives a system of group schemes

* `exists_finiteEtaleGroupSystem`: each profinite group with a continuous action of `π₁(S, s)` comes from a strict projective system of finite étale group schemes over `S`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj PreGaloisCategory AlgebraicGeometry Opposite
open SGA.SGA1.ExposeXI

namespace SGA.SGA1.ExposeXIII

attribute [local instance] SGA.SGA1.ExposeXI.instTopologicalSpacePts SGA.SGA1.ExposeXI.instDiscreteTopologyPts

variable {S : Scheme.{u}} [ConnectedSpace S] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- Group schemes over `S` whose points over `s` are the finite quotients of `N`. -/
structure QuotientModel (N : Type v) [Group N] [TopologicalSpace N] [MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) N] where
  /-- The group schemes. -/
  obj : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N → Over S
  grpObj : ∀ W, GrpObj (obj W)
  isFiniteEtale : ∀ W, IsFiniteEtale (obj W)
  /-- The points are the elements of the quotient. -/
  equiv : ∀ W, Pts s (obj W) ≃* N ⧸ W.toSubgroup
  equiv_smul : ∀ W (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s (obj W)), equiv W (σ • p) = σ • equiv W p

namespace QuotientModel

variable {s} {N : Type v} [Group N] [TopologicalSpace N] [MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) N] (D : QuotientModel s N)
  {U V W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N}

instance (W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) : GrpObj (D.obj W) := D.grpObj W

instance (W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) : IsFiniteEtale (D.obj W) := D.isFiniteEtale W

/-- The maps between the groups of points. -/
noncomputable def ptsMap (h : V ≤ W) : Pts s (D.obj W) →* Pts s (D.obj V) :=
  ((D.equiv V).symm.toMonoidHom.comp (InvariantOpenSubgroup.transition h)).comp (D.equiv W).toMonoidHom

omit [ConnectedSpace S] [IsSepClosed Ω] in
lemma equiv_ptsMap (h : V ≤ W) (p : Pts s (D.obj W)) : D.equiv V (D.ptsMap h p) = InvariantOpenSubgroup.transition h (D.equiv W p) :=
  (D.equiv V).apply_symm_apply _

lemma ptsMap_smul (h : V ≤ W) (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s (D.obj W)) : D.ptsMap h (σ • p) = σ • D.ptsMap h p := by
  apply (D.equiv V).injective
  rw [D.equiv_ptsMap, D.equiv_smul, D.equiv_smul, D.equiv_ptsMap, InvariantOpenSubgroup.transition_smul]

/-- The maps between the group schemes. -/
lemma exists_map (h : V ≤ W) : ∃ f : D.obj W ⟶ D.obj V, IsMonHom f ∧ ∀ p : Pts s (D.obj W), p ≫ f = D.ptsMap h p :=
  (existsUnique_isMonHom_of_equivariant (D.ptsMap h) (D.ptsMap_smul h)).exists

/-- The maps between the group schemes. -/
noncomputable def map (h : V ≤ W) : D.obj W ⟶ D.obj V := (D.exists_map h).choose

lemma isMonHom_map (h : V ≤ W) : IsMonHom (D.map h) := (D.exists_map h).choose_spec.1

lemma equiv_map (h : V ≤ W) (p : Pts s (D.obj W)) : D.equiv V (p ≫ D.map h) = InvariantOpenSubgroup.transition h (D.equiv W p) := by
  have h₁ : p ≫ D.map h = D.ptsMap h p := (D.exists_map h).choose_spec.2 p
  rw [h₁, D.equiv_ptsMap]

lemma map_refl (V : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) : D.map (le_refl V) = 𝟙 (D.obj V) := by
  refine hom_ext_of_pts (s := s) fun p ↦ (D.equiv V).injective ?_
  rw [D.equiv_map, Category.comp_id]
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (D.equiv V p)
  rw [← hn, InvariantOpenSubgroup.transition_mk]

lemma map_trans (h : U ≤ V) (h' : V ≤ W) : D.map h' ≫ D.map h = D.map (h.trans h') := by
  refine hom_ext_of_pts (s := s) fun p ↦ (D.equiv U).injective ?_
  rw [← Category.assoc, D.equiv_map, D.equiv_map, D.equiv_map]
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (D.equiv W p)
  rw [← hn, InvariantOpenSubgroup.transition_mk, InvariantOpenSubgroup.transition_mk, InvariantOpenSubgroup.transition_mk]

lemma surjective_map (h : V ≤ W) : Surjective (D.map h).left := by
  refine surjective_left_of_pts s (D.map h) fun p ↦ ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (D.equiv V p)
  refine ⟨(D.equiv W).symm n, (D.equiv V).injective ?_⟩
  rw [D.equiv_map, (D.equiv W).apply_symm_apply, InvariantOpenSubgroup.transition_mk, hn]

/-- The system of the finite quotients of `N`. -/
noncomputable def system : FiniteEtaleGroupSystem S (InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) :=
  { obj := D.obj
    grpObj := D.grpObj
    isFiniteEtale := D.isFiniteEtale
    map := D.map
    isMonHom := D.isMonHom_map
    map_refl := D.map_refl
    map_trans := D.map_trans
    surjective := D.surjective_map }

/-- The element of the limit given by an element of `N`. -/
noncomputable def family (n : N) (W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) : Pts s (D.obj W) := (D.equiv W).symm n

omit [ConnectedSpace S] [IsSepClosed Ω] in
lemma equiv_family (n : N) (W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) : D.equiv W (D.family n W) = n := (D.equiv W).apply_symm_apply _

lemma family_map (n : N) (h : V ≤ W) : D.family n W ≫ D.map h = D.family n V := by
  apply (D.equiv V).injective
  rw [D.equiv_map, D.equiv_family, D.equiv_family, InvariantOpenSubgroup.transition_mk]

lemma family_mul (n n' : N) : D.family (n * n') = D.family n * D.family n' := by
  funext W
  apply (D.equiv W).injective
  rw [D.equiv_family, Pi.mul_apply, map_mul, D.equiv_family, D.equiv_family, QuotientGroup.mk_mul]

lemma family_smul (σ : Aut (ExposeV.FEt.fiber Ω s)) (n : N) (W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) :
    D.family (σ • n) W = σ • D.family n W := by
  apply (D.equiv W).injective
  rw [D.equiv_smul, D.equiv_family, D.equiv_family, InvariantOpenSubgroup.smul_mk]

omit [ConnectedSpace S] [IsSepClosed Ω] in
lemma continuous_family [IsTopologicalGroup N] (W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) : Continuous fun n ↦ D.family n W := by
  have h₁ : Continuous (D.equiv W).symm := continuous_of_discreteTopology
  exact h₁.comp (QuotientGroup.continuous_mk (N := W.toSubgroup))

lemma existsUnique_family [IsTopologicalGroup N] [CompactSpace N] [ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) N]
    (hsep : ∀ n : N, n ≠ 1 → ∃ V : Subgroup N, IsOpen (V : Set N) ∧ n ∉ V) (x : ∀ W, Pts s (D.obj W))
    (hx : ∀ (V W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N) (h : V ≤ W), x W ≫ D.map h = x V) : ∃! n : N, D.family n = x := by
  obtain ⟨n, hn, huniq⟩ := existsUnique_of_compatible (Aut (ExposeV.FEt.fiber Ω s)) hsep (fun W ↦ D.equiv W (x W)) fun V W h ↦ by
    rw [← D.equiv_map, hx]
  refine ⟨n, funext fun W ↦ (D.equiv W).injective ((D.equiv_family n W).trans (hn W)), fun m hm ↦ huniq m fun W ↦ ?_⟩
  rw [← D.equiv_family, hm]

/-- The map from `N` to the limit. -/
noncomputable def toPoints : N →* D.system.points s :=
  MonoidHom.mk' (fun n ↦ ⟨D.family n, fun _ _ h ↦ D.family_map n h⟩) fun n n' ↦ Subtype.ext (D.family_mul n n')

end QuotientModel

/-- **XIII 4.5**: let `N` be a profinite group with a continuous action of `π₁(S, s)`. There is a strict projective system of finite étale group schemes over `S`, such that the limit of
the groups of points over `s` is `N`, with the given action. (The hypothesis `hsep` says that the open subgroups of the compact group `N` have intersection `1`; this means that `N` is
profinite.) -/
theorem exists_finiteEtaleGroupSystem (N : Type v) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (hsep : ∀ n : N, n ≠ 1 → ∃ V : Subgroup N, IsOpen (V : Set N) ∧ n ∉ V) [MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) N]
    [ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) N] :
    ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (T : FiniteEtaleGroupSystem S I) (ε : N ≃* T.points s), IsHomeomorph ε ∧
      ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (n : N), ε (σ • n) = σ • ε n := by
  choose G hG hGf e he using fun W : InvariantOpenSubgroup (Aut (ExposeV.FEt.fiber Ω s)) N ↦ exists_finiteEtaleGroup_pts_of_finite s (N ⧸ W.toSubgroup)
  let D : QuotientModel s N := ⟨G, hG, hGf, e, he⟩
  have hbij : Function.Bijective D.toPoints := by
    refine ⟨fun n n' h ↦ ?_, fun x ↦ ?_⟩
    · exact (D.existsUnique_family hsep (D.family n) fun _ _ h ↦ D.family_map n h).unique rfl (congrArg Subtype.val h).symm
    · obtain ⟨n, hn, -⟩ := D.existsUnique_family hsep x.1 x.2
      exact ⟨n, Subtype.ext hn⟩
  have hcont : Continuous D.toPoints := Continuous.subtype_mk (continuous_pi D.continuous_family) _
  have hT2 : T2Space (D.system.points s) := D.system.t2Space_points
  refine ⟨_, inferInstance, inferInstance, inferInstance, D.system, MulEquiv.ofBijective D.toPoints hbij, ?_, fun σ n ↦ Subtype.ext (funext fun W ↦ D.family_smul σ n W)⟩
  exact isHomeomorph_iff_continuous_bijective.2 ⟨hcont, hbij⟩

end SGA.SGA1.ExposeXIII
