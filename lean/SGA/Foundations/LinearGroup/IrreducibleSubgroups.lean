/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import SGA.Foundations.LinearGroup.LieKolchin

/-!
# Irreducible subgroups of finite index

* `exists_irreducible_subgroup_of_noetherianSpace`: a group with a noetherian topology, for which the translations are continuous, has a closed irreducible
  subgroup of finite index.
* `Subgroup.exists_polynomial_of_mem_regularFunctions`: over an algebraically closed field, a regular function on a closed group of matrices is a polynomial
  in the entries of the matrix.
* `Subgroup.exists_irreducible_finiteIndex`: so a closed group of matrices has a closed irreducible subgroup of finite index.
* `IsIrreducibleFor.eq_univ_of_finiteIndex`: an irreducible group has no closed subgroup of finite index except itself.
-/

open MvPolynomial Matrix TopologicalSpace

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The translate of an irreducible component is an irreducible component. -/
lemma image_mul_left_mem_irreducibleComponents (hl : ∀ g : G, Continuous (g * ·)) (g : G) {Z : Set G} (hZ : Z ∈ irreducibleComponents G) :
    (g * ·) '' Z ∈ irreducibleComponents G := by
  refine ⟨hZ.1.image _ (hl g).continuousOn, fun W hW hle ↦ ?_⟩
  have h1 : Z ≤ (g⁻¹ * ·) '' W := by
    intro z hz
    exact ⟨g * z, hle ⟨z, hz, rfl⟩, inv_mul_cancel_left g z⟩
  have h2 := hZ.2 (hW.image _ (hl g⁻¹).continuousOn) h1
  intro w hw
  exact ⟨g⁻¹ * w, h2 ⟨w, hw, rfl⟩, mul_inv_cancel_left g w⟩

/-- A group with a noetherian topology, for which the translations are continuous, is irreducible if it has no closed subgroup of finite index except
itself. -/
lemma irreducibleSpace_of_finiteIndex [NoetherianSpace G] (hl : ∀ g : G, Continuous (g * ·)) (hr : ∀ g : G, Continuous (· * g))
    (h : ∀ N : Subgroup G, N.FiniteIndex → IsClosed (N : Set G) → N = ⊤) : IsIrreducible (Set.univ : Set G) := by
  let Z : Set G := irreducibleComponent 1
  have hZ : Z ∈ irreducibleComponents G := irreducibleComponent_mem_irreducibleComponents 1
  have hZc : IsClosed Z := isClosed_irreducibleComponent
  have hfin : (irreducibleComponents G).Finite := NoetherianSpace.finite_irreducibleComponents
  let f (g : G) : irreducibleComponents G := ⟨(g * ·) '' Z, image_mul_left_mem_irreducibleComponents hl g hZ⟩
  let N : Subgroup G :=
    { carrier := {g | (g * ·) '' Z = Z}
      mul_mem' := fun {a b} ha hb ↦ by
        have h1 : (a * b * ·) '' Z = (a * ·) '' ((b * ·) '' Z) := by
          rw [Set.image_image]
          simp only [mul_assoc]
        change _ = _
        rw [h1, show (b * ·) '' Z = Z from hb]
        exact ha
      one_mem' := by
        change (1 * ·) '' Z = Z
        simp
      inv_mem' := fun {a} ha ↦ by
        change (a⁻¹ * ·) '' Z = Z
        conv_lhs => rw [← show (a * ·) '' Z = Z from ha]
        rw [Set.image_image]
        simp }
  have hN (g : G) : g ∈ N ↔ ∀ z ∈ Z, g * z ∈ Z := by
    constructor
    · intro hg z hz
      have h1 : (g * ·) '' Z = Z := hg
      exact h1 ▸ ⟨z, hz, rfl⟩
    · intro hg
      have h1 : (g * ·) '' Z ≤ Z := by
        rintro _ ⟨z, hz, rfl⟩
        exact hg z hz
      exact le_antisymm h1 ((f g).2.2 hZ.1 h1)
  have hNf : N.FiniteIndex := by
    have : Finite (irreducibleComponents G) := hfin
    have h1 : Finite (G ⧸ N) := by
      refine Finite.of_injective (β := irreducibleComponents G) (Quotient.lift f fun a b hab ↦ ?_) ?_
      · have h1 : (a⁻¹ * b * ·) '' Z = Z := QuotientGroup.leftRel_apply.mp hab
        refine Subtype.ext ?_
        change (a * ·) '' Z = (b * ·) '' Z
        conv_lhs => rw [← h1]
        rw [Set.image_image]
        simp [mul_assoc]
      · rintro ⟨a⟩ ⟨b⟩ hab
        refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
        have h1 : (a * ·) '' Z = (b * ·) '' Z := congrArg Subtype.val hab
        change (a⁻¹ * b * ·) '' Z = Z
        have h2 : (a⁻¹ * b * ·) '' Z = (a⁻¹ * ·) '' ((b * ·) '' Z) := by
          rw [Set.image_image]
          simp only [mul_assoc]
        rw [h2, ← h1, Set.image_image]
        simp
    exact Subgroup.finiteIndex_of_finite_quotient
  have hNc : IsClosed (N : Set G) := by
    have h1 : (N : Set G) = ⋂ z ∈ Z, (· * z) ⁻¹' Z := by
      ext g
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact hN g
    rw [h1]
    exact isClosed_biInter fun z _ ↦ hZc.preimage (hr z)
  have htop := h N hNf hNc
  have huniv : Z = Set.univ := Set.eq_univ_of_forall fun g ↦ by
    have h1 := (hN g).mp (htop ▸ Subgroup.mem_top g) 1 mem_irreducibleComponent
    rwa [mul_one] at h1
  rw [← huniv]
  exact hZ.1

/-- A group with a noetherian topology, for which the translations are continuous, has a closed irreducible subgroup of finite index. -/
theorem exists_irreducible_subgroup_of_noetherianSpace [NoetherianSpace G] (hl : ∀ g : G, Continuous (g * ·)) (hr : ∀ g : G, Continuous (· * g)) :
    ∃ N : Subgroup G, N.FiniteIndex ∧ IsClosed (N : Set G) ∧ IsIrreducible (N : Set G) := by
  let F : Set (Closeds G) := {C | ∃ N : Subgroup G, N.FiniteIndex ∧ (N : Set G) = C}
  obtain ⟨C, ⟨N, hN, hNC⟩, hmin⟩ := (wellFounded_lt (α := Closeds G)).has_min F ⟨⊤, ⊤, inferInstance, rfl⟩
  have hNc : IsClosed (N : Set G) := hNC ▸ C.isClosed
  refine ⟨N, hN, hNc, ?_⟩
  have hNn : NoetherianSpace N := inferInstanceAs (NoetherianSpace (N : Set G))
  have hl' (g : N) : Continuous (g * · : N → N) := (hl g).subtype_map fun x hx ↦ mul_mem g.2 hx
  have hr' (g : N) : Continuous (· * g : N → N) := (hr g).subtype_map fun x hx ↦ mul_mem hx g.2
  have h1 : IsIrreducible (Set.univ : Set N) := irreducibleSpace_of_finiteIndex hl' hr' fun M hM hMc ↦ by
    by_contra hne
    let M' : Subgroup G := M.map N.subtype
    have hM'c : IsClosed (M' : Set G) := by
      have h2 : (M' : Set G) = Subtype.val '' (M : Set N) := rfl
      rw [h2]
      exact hNc.isClosedEmbedding_subtypeVal.isClosedMap _ hMc
    have hM' : M'.FiniteIndex := by
      refine ⟨fun h0 ↦ ?_⟩
      have h2 : M'.relIndex N * N.index = M'.index := Subgroup.relIndex_mul_index (Subgroup.map_subtype_le M)
      rw [h0, Nat.mul_eq_zero] at h2
      rcases h2 with h2 | h2
      · have h3 : M'.subgroupOf N = M := Subgroup.comap_map_eq_self_of_injective N.subtype_injective M
        rw [Subgroup.relIndex, h3] at h2
        exact hM.index_ne_zero h2
      · exact hN.index_ne_zero h2
    refine hmin ⟨M', hM'c⟩ ⟨M', hM', rfl⟩ (lt_of_le_of_ne ?_ fun heq ↦ hne ?_)
    · intro x hx
      change x ∈ (C : Set G)
      rw [← hNC]
      exact Subgroup.map_subtype_le M hx
    · refine eq_top_iff.mpr fun x _ ↦ ?_
      have h2 : (x : G) ∈ (C : Set G) := hNC ▸ x.2
      rw [← heq] at h2
      obtain ⟨y, hy, hyx⟩ := h2
      rwa [← show y = x from Subtype.ext hyx]
  have h2 := h1.image (Subtype.val : N → G) continuous_subtype_val.continuousOn
  rwa [Set.image_univ, Subtype.range_coe] at h2

end Topology

section Regular

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Type*} [Group Γ] (ρ : Γ →* GL n k)

/-- The algebra of the regular functions is of finite type. -/
lemma finiteType_regularFunctions : Algebra.FiniteType k (regularFunctions ρ) := by
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  exact ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩

/-- The point of the spectrum of the algebra of regular functions defined by an element. -/
def regularPoint (g : Γ) : PrimeSpectrum (regularFunctions ρ) :=
  ⟨RingHom.ker ((Pi.evalRingHom (fun _ : Γ ↦ k) g).comp (regularFunctions ρ).val.toRingHom), RingHom.ker_isPrime _⟩

lemma mem_regularPoint {g : Γ} {f : regularFunctions ρ} : f ∈ (regularPoint ρ g).asIdeal ↔ f.1 g = 0 := Iff.rfl

/-- The topology for which the sets of zeros of regular functions are closed. -/
@[reducible] def regularTopology : TopologicalSpace Γ := TopologicalSpace.induced (regularPoint ρ) inferInstance

lemma noetherianSpace_regularTopology : @NoetherianSpace Γ (regularTopology ρ) := by
  let := regularTopology ρ
  have := finiteType_regularFunctions ρ
  have : IsNoetherianRing (regularFunctions ρ) := Algebra.FiniteType.isNoetherianRing k _
  exact Topology.IsInducing.noetherianSpace (i := regularPoint ρ) ⟨rfl⟩

/-- A map is continuous if it sends regular functions to regular functions. -/
lemma continuous_regularTopology {u : Γ → Γ} (hu : ∀ f ∈ regularFunctions ρ, f ∘ u ∈ regularFunctions ρ) :
    @Continuous Γ Γ (regularTopology ρ) (regularTopology ρ) u := by
  let := regularTopology ρ
  let φ : regularFunctions ρ →+* regularFunctions ρ :=
    { toFun f := ⟨f.1 ∘ u, hu f.1 f.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  refine continuous_induced_rng.mpr ?_
  have h1 : regularPoint ρ ∘ u = PrimeSpectrum.comap φ ∘ regularPoint ρ := funext fun g ↦ PrimeSpectrum.ext (Ideal.ext fun f ↦ Iff.rfl)
  rw [h1]
  exact (PrimeSpectrum.continuous_comap φ).comp continuous_induced_dom

lemma isClosed_regularTopology_iff {A : Set Γ} : @IsClosed Γ (regularTopology ρ) A ↔
    ∃ J : Set (Γ → k), J ⊆ regularFunctions ρ ∧ A = {g | ∀ f ∈ J, f g = 0} := by
  let := regularTopology ρ
  refine isClosed_induced_iff.trans ?_
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).mp ht
    refine ⟨Subtype.val '' s, ?_, Set.ext fun g ↦ ?_⟩
    · rintro _ ⟨f, -, rfl⟩
      exact f.2
    · rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.mem_ofPred_eq, Set.forall_mem_image]
      exact Iff.rfl
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨PrimeSpectrum.zeroLocus (Subtype.val ⁻¹' J), PrimeSpectrum.isClosed_zeroLocus _, Set.ext fun g ↦ ?_⟩
    rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus]
    exact ⟨fun h f hf ↦ h (show (⟨f, hJ hf⟩ : regularFunctions ρ) ∈ Subtype.val ⁻¹' J from hf), fun h f hf ↦ h f.1 hf⟩

lemma isIrreducibleFor_of_isIrreducible {A : Set Γ} (h : @IsIrreducible Γ (regularTopology ρ) A) : IsIrreducibleFor ρ A := by
  let := regularTopology ρ
  intro f hf f' hf' x hx y hy hfx hfy
  have key (f : Γ → k) (hf : f ∈ regularFunctions ρ) : IsOpen {g | f g ≠ 0} := by
    have h1 : IsClosed {g | f g = 0} := (isClosed_regularTopology_iff ρ).mpr ⟨{f}, Set.singleton_subset_iff.mpr hf, by simp⟩
    exact h1.isOpen_compl
  obtain ⟨z, hz, hz1, hz2⟩ := h.2 _ _ (key f hf) (key f' hf') ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩
  exact ⟨z, hz, hz1, hz2⟩

/-- Let the group be irreducible. A subgroup of finite index which is the set of zeros of regular functions is the whole group. -/
lemma IsIrreducibleFor.eq_univ_of_finiteIndex {ρ : Γ →* GL n k} (h : IsIrreducibleFor ρ (Set.univ : Set Γ)) {N : Subgroup Γ} [N.FiniteIndex]
    {J : Set (Γ → k)} (hJ : J ⊆ regularFunctions ρ) (hN : ∀ g, g ∈ N ↔ ∀ f ∈ J, f g = 0) : N = ⊤ := by
  classical
  -- the product of functions which vanish on the cosets
  by_contra hne
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  -- `irreducible` excludes finite unions of proper closed sets
  have key (s : Finset (Γ ⧸ N)) : ∀ F : (Γ ⧸ N) → Γ → k, (∀ c ∈ s, F c ∈ regularFunctions ρ ∧ ∃ y, F c y ≠ 0) → ∃ z, ∀ c ∈ s, F c z ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun _ _ ↦ ⟨1, fun c hc ↦ absurd hc (Finset.notMem_empty c)⟩
    | insert c s hc ih =>
      intro F hF
      obtain ⟨z, hz⟩ := ih F fun d hd ↦ hF d (Finset.mem_insert_of_mem hd)
      obtain ⟨hFc, y, hy⟩ := hF c (Finset.mem_insert_self c s)
      obtain ⟨w, -, hw, hw'⟩ := h (F c) hFc (∏ d ∈ s, F d) (prod_mem fun d hd ↦ (hF d (Finset.mem_insert_of_mem hd)).1) y trivial z trivial hy (by
        rw [Finset.prod_apply]
        exact Finset.prod_ne_zero_iff.mpr hz)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at hw'
      refine ⟨w, fun d hd ↦ ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hw
      · exact hw' d hd
  have hf : ∃ f ∈ J, ∃ y, f y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx ((hN x).mpr fun f hf ↦ hall f hf x)
  obtain ⟨f, hfJ, y, hy⟩ := hf
  have := Fintype.ofFinite (Γ ⧸ N)
  obtain ⟨z, hz⟩ := key Finset.univ (fun c g ↦ f (c.out⁻¹ * g)) fun c _ ↦
    ⟨mul_left_mem_regularFunctions (hJ hfJ) _, c.out * y, by rwa [inv_mul_cancel_left]⟩
  refine hz (QuotientGroup.mk z) (Finset.mem_univ _) ((hN _).mp ?_ f hfJ)
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk z : Γ ⧸ N))

end Regular

namespace Subgroup

variable {k : Type*} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

/-- Over an algebraically closed field, the inverse of the determinant is a polynomial in the entries, on a closed group of matrices. -/
lemma exists_polynomial_inv_det {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) :
    ∃ P : MvPolynomial (n × n) k, ∀ g ∈ Γ, eval (g : Matrix n n k).coords P * (g : Matrix n n k).det = 1 := by
  let Z : Set (n × n → k) := {x | ∃ g ∈ Γ, ∀ i j, (g : Matrix n n k) i j = x (i, j)}
  let D : MvPolynomial (n × n) k := Matrix.det (Matrix.of fun i j ↦ X (i, j))
  have hD (g : Matrix n n k) : eval g.coords D = g.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.coords]
  let I := vanishingIdeal k Z ⊔ Ideal.span {D}
  have hI : zeroLocus k I = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h1 (f : MvPolynomial (n × n) k) (hf : f ∈ I) : eval x f = 0 := by
      have h2 := mem_zeroLocus_iff.mp hx f hf
      rwa [aeval_eq_eval] at h2
    obtain ⟨g, hg, hgx⟩ : x ∈ Z := isZariskiClosed_iff.mp hΓ x fun f hf ↦ h1 f (Ideal.mem_sup_left hf)
    have hx' : (g : Matrix n n k).coords = x := funext fun p ↦ hgx p.1 p.2
    have h2 := h1 D (Ideal.mem_sup_right (Ideal.mem_span_singleton_self D))
    rw [← hx', hD] at h2
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero h2
  have h1 := vanishingIdeal_zeroLocus_eq_radical (K := k) I
  rw [hI, vanishingIdeal_empty] at h1
  have h2 : (1 : MvPolynomial (n × n) k) ∈ I := (Ideal.radical_eq_top.mp h1.symm).symm ▸ Submodule.mem_top
  obtain ⟨f, hf, f', hf', hff⟩ := Submodule.mem_sup.mp h2
  obtain ⟨P, rfl⟩ := Ideal.mem_span_singleton'.mp hf'
  refine ⟨P, fun g hg ↦ ?_⟩
  have h3 := congrArg (eval (g : Matrix n n k).coords) hff
  rwa [map_add, map_mul, hD, map_one, mem_vanishingIdeal_iff_eval.mp hf _ ⟨g, hg, fun i j ↦ rfl⟩, zero_add] at h3

/-- Over an algebraically closed field, a regular function on a closed group of matrices is a polynomial in the entries. -/
theorem exists_polynomial_of_mem_regularFunctions {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) {f : Γ → k} (hf : f ∈ regularFunctions Γ.subtype) :
    ∃ P : MvPolynomial (n × n) k, ∀ g : Γ, f g = eval ((g : GL n k) : Matrix n n k).coords P := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_inv_det hΓ
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨X p, fun g ↦ by rw [eval_X]; rfl⟩
    · refine ⟨Q * Matrix.adjugate (Matrix.of fun i j ↦ (X (i, j) : MvPolynomial (n × n) k)) p.1 p.2, fun g ↦ ?_⟩
      have h1 : (((g : GL n k)⁻¹ : GL n k) : Matrix n n k) = eval ((g : GL n k) : Matrix n n k).coords Q • ((g : GL n k) : Matrix n n k).adjugate := by
        have h2 : (eval ((g : GL n k) : Matrix n n k).coords Q • ((g : GL n k) : Matrix n n k).adjugate) * ((g : GL n k) : Matrix n n k) = 1 := by
          rw [smul_mul_assoc, adjugate_mul, smul_smul, hQ _ g.2, one_smul]
        have h3 := congrArg (· * (((g : GL n k)⁻¹ : GL n k) : Matrix n n k)) h2
        simp only [mul_assoc, one_mul] at h3
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h3
        exact h3.symm
      change (((g : GL n k)⁻¹ : GL n k) : Matrix n n k) p.1 p.2 = _
      rw [h1, map_mul]
      refine congrArg (eval ((g : GL n k) : Matrix n n k).coords Q * ·) ?_
      have h4 := RingHom.map_adjugate (eval ((g : GL n k) : Matrix n n k).coords) (Matrix.of fun i j ↦ (X (i, j) : MvPolynomial (n × n) k))
      have h5 : (eval ((g : GL n k) : Matrix n n k).coords).mapMatrix (Matrix.of fun i j ↦ (X (i, j) : MvPolynomial (n × n) k)) =
          ((g : GL n k) : Matrix n n k) := by
        ext i j
        simp [Matrix.coords]
      rw [h5] at h4
      rw [← h4]
      rfl
  | algebraMap c => exact ⟨C c, fun g ↦ by rw [eval_C]; rfl⟩
  | add f h _ _ hf hh =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨P', hP'⟩ := hh
    exact ⟨P + P', fun g ↦ by rw [map_add, ← hP, ← hP', Pi.add_apply]⟩
  | mul f h _ _ hf hh =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨P', hP'⟩ := hh
    exact ⟨P * P', fun g ↦ by rw [map_mul, ← hP, ← hP', Pi.mul_apply]⟩

/-- A group of matrices is irreducible (connected), if the product of two nonzero regular functions on it is not zero. -/
def IsIrreducibleGroup (Γ : Subgroup (GL n k)) : Prop := IsIrreducibleFor Γ.subtype (Set.univ : Set Γ)

/-- A closed group of matrices over an algebraically closed field has a closed irreducible subgroup of finite index. -/
theorem exists_irreducible_finiteIndex {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) :
    ∃ N ≤ Γ, N.IsZariskiClosed ∧ N.IsIrreducibleGroup ∧ N.relIndex Γ ≠ 0 := by
  let := regularTopology Γ.subtype
  have := noetherianSpace_regularTopology Γ.subtype
  obtain ⟨N, hNf, hNc, hNi⟩ := exists_irreducible_subgroup_of_noetherianSpace (G := Γ)
    (fun g ↦ continuous_regularTopology _ fun f hf ↦ mul_left_mem_regularFunctions hf g)
    fun g ↦ continuous_regularTopology _ fun f hf ↦ mul_right_mem_regularFunctions hf g
  have hNsub : (N.map Γ.subtype).subgroupOf Γ = N := Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective N
  refine ⟨N.map Γ.subtype, map_subtype_le N, ?_, ?_, ?_⟩
  · obtain ⟨J, hJ, hNJ⟩ := (isClosed_regularTopology_iff Γ.subtype).mp hNc
    choose P hP using fun f : J ↦ exists_polynomial_of_mem_regularFunctions hΓ (hJ f.2)
    refine hΓ.of_forall P fun g ↦ ?_
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' : g ∈ (N : Set Γ) := hg
      rw [hNJ] at hg'
      exact ⟨g.2, fun f ↦ (hP f g).symm.trans (hg' f.1 f.2)⟩
    · rintro ⟨hg, hgP⟩
      refine ⟨⟨g, hg⟩, ?_, rfl⟩
      rw [hNJ]
      exact fun f hf ↦ (hP ⟨f, hf⟩ ⟨g, hg⟩).trans (hgP ⟨f, hf⟩)
  · -- regular functions on `N` are restrictions of regular functions on `Γ`
    have hirr := isIrreducibleFor_of_isIrreducible Γ.subtype hNi
    have hNΓ (x : N.map Γ.subtype) : (x : GL n k) ∈ Γ := map_subtype_le N x.2
    have hres {f : N.map Γ.subtype → k} (hf : f ∈ regularFunctions (N.map Γ.subtype).subtype) :
        ∃ F ∈ regularFunctions Γ.subtype, ∀ x, f x = F ⟨x, hNΓ x⟩ := by
      induction hf using Algebra.adjoin_induction with
      | mem f hf =>
        rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact ⟨_, entry_mem_regularFunctions p.1 p.2, fun x ↦ rfl⟩
        · exact ⟨_, entry_inv_mem_regularFunctions p.1 p.2, fun x ↦ rfl⟩
      | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, fun x ↦ rfl⟩
      | add f h _ _ hf hh =>
        obtain ⟨F, hF, hfF⟩ := hf
        obtain ⟨F', hF', hfF'⟩ := hh
        exact ⟨F + F', add_mem hF hF', fun x ↦ by rw [Pi.add_apply, Pi.add_apply, hfF, hfF']⟩
      | mul f h _ _ hf hh =>
        obtain ⟨F, hF, hfF⟩ := hf
        obtain ⟨F', hF', hfF'⟩ := hh
        exact ⟨F * F', mul_mem hF hF', fun x ↦ by rw [Pi.mul_apply, Pi.mul_apply, hfF, hfF']⟩
    have hmem (x : N.map Γ.subtype) : (⟨x, hNΓ x⟩ : Γ) ∈ N := by
      obtain ⟨y, hy, hyx⟩ := x.2
      rwa [← show y = ⟨x, hNΓ x⟩ from Subtype.ext hyx]
    intro f hf h hh x _ y _ hfx hhy
    obtain ⟨F, hF, hfF⟩ := hres hf
    obtain ⟨F', hF', hhF⟩ := hres hh
    rw [hfF] at hfx
    rw [hhF] at hhy
    obtain ⟨z, hz, hz1, hz2⟩ := hirr F hF F' hF' _ (hmem x) _ (hmem y) hfx hhy
    refine ⟨⟨z, z, hz, rfl⟩, trivial, ?_, ?_⟩
    · rw [hfF]
      exact hz1
    · rw [hhF]
      exact hz2
  · rw [relIndex, hNsub]
    exact hNf.index_ne_zero

end Subgroup
