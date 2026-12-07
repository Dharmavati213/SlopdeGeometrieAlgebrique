/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# SGA 1, Exposé XIII, 4.5: a profinite group with a continuous action

Let `Γ` be a compact group which acts continuously on a profinite group `N`. SGA says: `N` is the limit of finite quotients on which `Γ` acts.

* `InvariantOpenSubgroup`: the open normal subgroups of `N` which are stable under `Γ`.
* `exists_invariantOpenSubgroup_le`: every open subgroup contains one of them.
* `existsUnique_of_compatible`: `N` is the limit of the quotients by these subgroups.
-/

namespace SGA.SGA1.ExposeXIII

variable (Γ : Type*) (N : Type*) [Group Γ] [Group N] [TopologicalSpace N] [MulDistribMulAction Γ N]

/-- An open normal subgroup of `N` which is stable under `Γ`. -/
structure InvariantOpenSubgroup where
  /-- The subgroup. -/
  toSubgroup : Subgroup N
  normal : toSubgroup.Normal
  isOpen : IsOpen (toSubgroup : Set N)
  smul_mem : ∀ (γ : Γ) (n : N), n ∈ toSubgroup → γ • n ∈ toSubgroup

namespace InvariantOpenSubgroup

variable {Γ N}

instance (W : InvariantOpenSubgroup Γ N) : W.toSubgroup.Normal := W.normal

/-- The order: smaller subgroups are larger. -/
instance : Preorder (InvariantOpenSubgroup Γ N) where
  le V W := W.toSubgroup ≤ V.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ h h' := le_trans h' h

lemma le_iff (V W : InvariantOpenSubgroup Γ N) : V ≤ W ↔ W.toSubgroup ≤ V.toSubgroup := Iff.rfl

instance : Nonempty (InvariantOpenSubgroup Γ N) := ⟨⟨⊤, inferInstance, isOpen_univ, fun _ _ _ ↦ trivial⟩⟩

instance : IsDirectedOrder (InvariantOpenSubgroup Γ N) where
  directed V W := ⟨⟨V.toSubgroup ⊓ W.toSubgroup, inferInstance, V.isOpen.inter W.isOpen, fun γ n h ↦ ⟨V.smul_mem γ n h.1, W.smul_mem γ n h.2⟩⟩,
    fun _ h ↦ h.1, fun _ h ↦ h.2⟩

/-- The map between two quotients. -/
def transition {V W : InvariantOpenSubgroup Γ N} (h : V ≤ W) : N ⧸ W.toSubgroup →* N ⧸ V.toSubgroup := QuotientGroup.map _ _ (MonoidHom.id N) h

lemma transition_mk {V W : InvariantOpenSubgroup Γ N} (h : V ≤ W) (n : N) : transition h (n : N ⧸ W.toSubgroup) = n := rfl

/-- The action of `Γ` on a quotient. -/
instance (W : InvariantOpenSubgroup Γ N) : MulDistribMulAction Γ (N ⧸ W.toSubgroup) where
  smul γ := QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom N γ) (W.smul_mem γ)
  one_smul q := by
    induction q using QuotientGroup.induction_on with
    | H n => exact congrArg (QuotientGroup.mk (s := W.toSubgroup)) (one_smul Γ n)
  mul_smul γ γ' q := by
    induction q using QuotientGroup.induction_on with
    | H n => exact congrArg (QuotientGroup.mk (s := W.toSubgroup)) (mul_smul γ γ' n)
  smul_mul γ q q' := map_mul (QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom N γ) (W.smul_mem γ)) q q'
  smul_one γ := map_one (QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom N γ) (W.smul_mem γ))

lemma smul_mk (W : InvariantOpenSubgroup Γ N) (γ : Γ) (n : N) : γ • (n : N ⧸ W.toSubgroup) = ((γ • n : N) : N ⧸ W.toSubgroup) := rfl

lemma transition_smul {V W : InvariantOpenSubgroup Γ N} (h : V ≤ W) (γ : Γ) (q : N ⧸ W.toSubgroup) : transition h (γ • q) = γ • transition h q := by
  induction q using QuotientGroup.induction_on with
  | H n => rfl

variable [IsTopologicalGroup N]

instance (W : InvariantOpenSubgroup Γ N) : DiscreteTopology (N ⧸ W.toSubgroup) := QuotientGroup.discreteTopology W.isOpen

instance [CompactSpace N] (W : InvariantOpenSubgroup Γ N) : Finite (N ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen

instance [TopologicalSpace Γ] [ContinuousSMul Γ N] (W : InvariantOpenSubgroup Γ N) : ContinuousSMul Γ (N ⧸ W.toSubgroup) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with
  | H n => exact (QuotientGroup.continuous_mk (N := W.toSubgroup)).comp (continuous_id.smul continuous_const)

end InvariantOpenSubgroup

variable {N} [IsTopologicalGroup N] [CompactSpace N]

/-- **XIII 4.5**: if a compact group acts continuously on a compact group, every open subgroup contains an open normal subgroup which is stable under the action. -/
theorem exists_invariantOpenSubgroup_le [TopologicalSpace Γ] [CompactSpace Γ] [ContinuousSMul Γ N] {V : Subgroup N} (hV : IsOpen (V : Set N)) :
    ∃ W : InvariantOpenSubgroup Γ N, W.toSubgroup ≤ V := by
  have hfin : Finite (N ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hfi : V.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  -- an open normal subgroup
  let V' := V.normalCore
  have hV'c : IsClosed (V' : Set N) := Subgroup.normalCore_isClosed V (Subgroup.isClosed_of_isOpen V hV)
  have hV'o : IsOpen (V' : Set N) := Subgroup.isOpen_of_isClosed_of_finiteIndex V' hV'c
  -- the elements which stay in this subgroup
  let W : Subgroup N :=
    { carrier := {n | ∀ γ : Γ, γ • n ∈ V'}
      mul_mem' := fun ha hb γ ↦ by
        rw [smul_mul']
        exact mul_mem (ha γ) (hb γ)
      one_mem' := fun γ ↦ by
        rw [smul_one]
        exact one_mem _
      inv_mem' := fun ha γ ↦ by
        rw [smul_inv']
        exact inv_mem (ha γ) }
  have hWn : W.Normal := ⟨fun n hn g γ ↦ by
    rw [smul_mul', smul_mul', smul_inv']
    exact (inferInstance : V'.Normal).conj_mem _ (hn γ) _⟩
  have hWo : IsOpen (W : Set N) := by
    have h₁ : (W : Set N)ᶜ = Prod.snd '' {q : Γ × N | q.1 • q.2 ∉ V'} := by
      ext n
      constructor
      · intro hn
        obtain ⟨γ, hγ⟩ := not_forall.1 (show ¬ ∀ γ : Γ, γ • n ∈ V' from hn)
        exact ⟨(γ, n), hγ, rfl⟩
      · rintro ⟨⟨γ, m⟩, hγ, rfl⟩ hm
        exact hγ (hm γ)
    rw [← isClosed_compl_iff, h₁]
    refine isClosedMap_snd_of_compactSpace _ ?_
    exact (hV'o.preimage (continuous_fst.smul continuous_snd)).isClosed_compl
  refine ⟨⟨W, hWn, hWo, fun γ n hn γ' ↦ by rw [← mul_smul]; exact hn (γ' * γ)⟩, fun n hn ↦ ?_⟩
  have h₁ := hn 1
  rw [one_smul] at h₁
  exact V.normalCore_le h₁

/-- **XIII 4.5**: a profinite group with a continuous action of a compact group is the limit of its quotients by the open normal subgroups which are stable under the action. -/
theorem existsUnique_of_compatible [TopologicalSpace Γ] [CompactSpace Γ] [ContinuousSMul Γ N] (hsep : ∀ n : N, n ≠ 1 → ∃ V : Subgroup N, IsOpen (V : Set N) ∧ n ∉ V)
    (x : ∀ W : InvariantOpenSubgroup Γ N, N ⧸ W.toSubgroup) (hx : ∀ (V W : InvariantOpenSubgroup Γ N) (h : V ≤ W), InvariantOpenSubgroup.transition h (x W) = x V) :
    ∃! n : N, ∀ W, (n : N ⧸ W.toSubgroup) = x W := by
  let F (W : InvariantOpenSubgroup Γ N) : Set N := (QuotientGroup.mk : N → N ⧸ W.toSubgroup) ⁻¹' {x W}
  have hF : (⋂ W, F W).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F (fun V W ↦ ?_) (fun W ↦ ?_) (fun W ↦ ?_) fun W ↦ ?_
    · obtain ⟨Z, hVZ, hWZ⟩ := exists_ge_ge V W
      have key {V : InvariantOpenSubgroup Γ N} (h : V ≤ Z) : F Z ⊆ F V := fun n (hn : (n : N ⧸ Z.toSubgroup) = x Z) ↦ by
        change (n : N ⧸ V.toSubgroup) = x V
        rw [← hx V Z h, ← hn]
        rfl
      exact ⟨Z, key hVZ, key hWZ⟩
    · obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (x W)
      exact ⟨n, hn⟩
    · exact ((isClosed_discrete _).preimage (QuotientGroup.continuous_mk (N := W.toSubgroup))).isCompact
    · exact (isClosed_discrete _).preimage (QuotientGroup.continuous_mk (N := W.toSubgroup))
  obtain ⟨n, hn⟩ := hF
  rw [Set.mem_iInter] at hn
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  by_contra hne
  obtain ⟨V, hV, hnV⟩ := hsep (n⁻¹ * m) fun h ↦ hne (inv_mul_eq_one.1 h).symm
  obtain ⟨W, hW⟩ := exists_invariantOpenSubgroup_le Γ hV
  exact hnV (hW (QuotientGroup.eq.1 ((hn W).trans (hm W).symm)))

end SGA.SGA1.ExposeXIII
