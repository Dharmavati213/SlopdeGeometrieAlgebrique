/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfFlat
import SGA.SGA3.ExposeVIIA.HeightOneStructure
import SGA.SGA3.ExposeVIIA.HeightOneHoms

/-!
# SGA 3, Exposé VII_A, 8.1.3: the functor `G_p` is exact

Let `k` be a field of characteristic `p`. The functions on `G_p(L)` are written `Functions P`, where `P` is the structure of Lie `p`-algebra on `L`.

* `functionsMap φ`: the map on functions of a homomorphism `φ : L ⟶ L'` of Lie `p`-algebras. (5.4, functoriality)
* `flat_functionsMap`: if `φ` is surjective, `G_p(φ)` is faithfully flat.
* `surjective_functionsMap`: if `φ` is injective, `G_p(φ)` is a closed immersion.
* `ker_functionsMap`: 8.1.3. If `0 → L₀ → L₁ → L₂ → 0` is exact, then `G_p(L₀)` is the kernel of `G_p(L₁) ⟶ G_p(L₂)`.
-/

set_option backward.isDefEq.respectTransparency.types false

open TensorProduct LieAlgebra LieAlgebra.PBW Coalgebra

namespace SGA.SGA3.ExposeVIIA

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] hopfAlgebra

section Functoriality

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L L' : Type*} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  {P : PStructure R p L} {P' : PStructure R p L'}

/-- VII_A 5.4: the homomorphism of restricted enveloping algebras of a homomorphism of Lie `p`-algebras. -/
noncomputable def envelopingMap (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) : P.RestrictedEnvelopingAlgebra →ₐ[R] P'.RestrictedEnvelopingAlgebra :=
  P.lift (P'.j.comp φ) fun x ↦ by
    change P'.j (φ (P.pow x)) = P'.j (φ x) ^ p
    rw [hφ, P'.j_pow]

lemma envelopingMap_j (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) (x : L) : envelopingMap φ hφ (P.j x) = P'.j (φ x) := P.lift_j _ _ x

/-- A surjective homomorphism gives a surjective homomorphism of restricted enveloping algebras. -/
lemma envelopingMap_surjective (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) (hs : Function.Surjective φ) : Function.Surjective (envelopingMap φ hφ) := by
  have h1 : (AlgHom.range (envelopingMap φ hφ)) = ⊤ := by
    refine top_unique fun u _ ↦ ?_
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    let W : Subalgebra R (UniversalEnvelopingAlgebra R L') := (AlgHom.range (envelopingMap φ hφ)).comap (Ideal.Quotient.mkₐ R P'.ideal)
    refine LieAlgebra.PStructure.mem_of_forall_ι_mem W (fun y ↦ ?_) u
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨P.j x, envelopingMap_j φ hφ x⟩
  exact (AlgHom.range_eq_top _).mp h1

variable [Module.Free R L'] [Module.Finite R L']

/-- The homomorphism of Lie `p`-algebras from `L` to the Lie algebra of `G_p(L')`. -/
noncomputable def toPLieHom (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) : PLieHom P (Functions P') where
  toLieHom :=
    { toFun x := HopfDual.evalMap (R := R) (P'.j (φ x))
      map_add' x y := by rw [map_add, map_add, map_add]
      map_smul' c x := by rw [map_smul, map_smul, map_smul, RingHom.id_apply]
      map_lie' {x y} := by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        exact lieMap_lie P' (φ x) (φ y) }
  mem x := (lieMap P' (φ x)).2
  map_pow x := by
    change HopfDual.evalMap (R := R) (P'.j (φ (P.pow x))) = HopfDual.evalMap (R := R) (P'.j (φ x)) ^ p
    rw [hφ]
    exact lieMap_pow P' (φ x)

variable [Module.Free R L] [Module.Finite R L]

/-- VII_A 5.4: the map on functions of a homomorphism of Lie `p`-algebras. -/
noncomputable def functionsMap (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) : Functions P' →ₐc[R] Functions P := (toPLieHom φ hφ).toBialgHom

/-- The map on functions is the transpose of the map of restricted enveloping algebras. -/
theorem functionsMap_apply (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) (f : Functions P') (u : P.RestrictedEnvelopingAlgebra) :
    (functionsMap φ hφ f) u = f (envelopingMap φ hφ u) := by
  let ev : P'.RestrictedEnvelopingAlgebra →ₐ[R] HopfDual R (Functions P') :=
    AlgHom.ofLinearMap (HopfDual.evalMap (R := R)) (map_one (HopfDual.evalEquiv (R := R) (A := P'.RestrictedEnvelopingAlgebra))) (evalMap_mul P')
  have h1 : (toPLieHom φ hφ).lift = ev.comp (envelopingMap φ hφ) := P.hom_ext fun x ↦ by
    rw [PLieHom.lift_j, AlgHom.comp_apply, envelopingMap_j]
    rfl
  change ((toPLieHom φ hφ).lift u) f = _
  rw [h1]
  rfl

/-- The map on functions of a surjective homomorphism is injective. -/
theorem functionsMap_injective (φ : L →ₗ⁅R⁆ L') (hφ : P.IsHom P' φ) (hs : Function.Surjective φ) : Function.Injective (functionsMap φ hφ) := by
  intro f g hfg
  refine HopfDual.ext fun u ↦ ?_
  obtain ⟨u, rfl⟩ := envelopingMap_surjective φ hφ hs u
  rw [← functionsMap_apply, ← functionsMap_apply, hfg]

end Functoriality

section Field

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime] {L L' : Type*} [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']
  [Module.Finite k L] [Module.Finite k L'] {P : PStructure k p L} {P' : PStructure k p L'}

/-- VII_A 8.1.3, first part: if `φ` is a surjective homomorphism of Lie `p`-algebras, `G_p(φ)` is flat. (It is faithfully flat: both groups have one point.) -/
theorem flat_functionsMap (φ : L →ₗ⁅k⁆ L') (hφ : P.IsHom P' φ) (hs : Function.Surjective φ) : (functionsMap φ hφ : Functions P' →+* Functions P).Flat :=
  HopfFlat.flat_of_injective (functionsMap φ hφ) (functionsMap_injective φ hφ hs)

omit [Module.Finite k L] [Module.Finite k L'] in
/-- The image of a product of basis elements. -/
lemma envelopingMap_mon (φ : L →ₗ⁅k⁆ L') (hφ : P.IsHom P' φ) {I I' : Type*} [LinearOrder I] [LinearOrder I']
    (b : Module.Basis I k L) (b' : Module.Basis I' k L') (e : I → I') (he : ∀ i, φ (b i) = b' (e i)) (w : List I) :
    envelopingMap φ hφ (Ideal.Quotient.mk P.ideal (mon b w)) = Ideal.Quotient.mk P'.ideal (mon b' (w.map e)) := by
  induction w with
  | nil => exact map_one (envelopingMap φ hφ)
  | cons i w ih =>
    rw [mon_cons, List.map_cons, mon_cons, map_mul, map_mul, map_mul, ih, ← LieAlgebra.PStructure.j_apply, ← LieAlgebra.PStructure.j_apply, envelopingMap_j, he]

omit [Module.Finite k L] [Module.Finite k L'] in
/-- The map of restricted enveloping algebras is injective, if a basis of `L` is the first part of a basis of `L'`. -/
lemma envelopingMap_injective_of_basis (φ : L →ₗ⁅k⁆ L') (hφ : P.IsHom P' φ) {I I' : Type*} [LinearOrder I] [LinearOrder I']
    (b : Module.Basis I k L) (b' : Module.Basis I' k L') (e : I → I') (he : ∀ i, φ (b i) = b' (e i)) (hemono : StrictMono e) :
    Function.Injective (envelopingMap φ hφ) := by
  classical
  let E : PStructure.Restricted p I → PStructure.Restricted p I' := fun m ↦ ⟨m.1.map e, fun i' ↦ by
    by_cases h : ∃ i, e i = i'
    · obtain ⟨i, rfl⟩ := h
      rw [Multiset.count_map_eq_count' e _ hemono.injective]
      exact m.2 i
    · rw [Multiset.count_eq_zero_of_notMem fun hm ↦ h (by
        obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hm
        exact ⟨i, hi⟩)]
      exact (Fact.out : p.Prime).pos⟩
  have hE : Function.Injective E := fun m m' h ↦ Subtype.ext (Multiset.map_injective hemono.injective (congrArg Subtype.val h))
  have hbasis (m) : envelopingMap φ hφ (P.restrictedBasis b m) = P'.restrictedBasis b' (E m) := by
    rw [LieAlgebra.PStructure.restrictedBasis_apply, LieAlgebra.PStructure.restrictedBasis_apply, envelopingMap_mon φ hφ b b' e he]
    congr 2
    exact Multiset.map_sort e _ _ _ fun i _ j _ ↦ (hemono.le_iff_le).symm
  have hli' : LinearIndependent k fun m ↦ envelopingMap φ hφ (P.restrictedBasis b m) := by
    have h1 : (fun m ↦ envelopingMap φ hφ (P.restrictedBasis b m)) = P'.restrictedBasis b' ∘ E := funext hbasis
    rw [h1]
    exact (P'.restrictedBasis b').linearIndependent.comp E hE
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h2 : Finsupp.linearCombination k (fun m ↦ envelopingMap φ hφ (P.restrictedBasis b m)) ((P.restrictedBasis b).repr x) = 0 := by
    rw [← hx]
    conv_rhs => rw [← (P.restrictedBasis b).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (map_smul (envelopingMap φ hφ) _ _).symm
  have h3 : (P.restrictedBasis b).repr x = 0 := hli' (h2.trans (map_zero _).symm)
  exact (P.restrictedBasis b).repr.map_eq_zero_iff.mp h3

/-- An injective homomorphism gives an injective homomorphism of restricted enveloping algebras. -/
theorem envelopingMap_injective (φ : L →ₗ⁅k⁆ L') (hφ : P.IsHom P' φ) (hi : Function.Injective φ) : Function.Injective (envelopingMap φ hφ) := by
  -- extend a basis of `L` to a basis of `L'`, with the new elements at the end
  let b := Module.finBasis k L
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (φ : L →ₗ[k] L'))
  let bW := Module.finBasis k W
  let c : Module.Basis (Fin (Module.finrank k L) ⊕ Fin (Module.finrank k W)) k L' :=
    ((b.map (LinearEquiv.ofInjective (φ : L →ₗ[k] L') hi)).prod bW).map (Submodule.prodEquivOfIsCompl _ _ hW)
  have hc (i) : c (Sum.inl i) = φ (b i) := by
    change (Submodule.prodEquivOfIsCompl _ _ hW) (((b.map (LinearEquiv.ofInjective (φ : L →ₗ[k] L') hi)).prod bW) (Sum.inl i)) = _
    have h1 : ((b.map (LinearEquiv.ofInjective (φ : L →ₗ[k] L') hi)).prod bW) (Sum.inl i) = (LinearEquiv.ofInjective (φ : L →ₗ[k] L') hi (b i), 0) :=
      Prod.ext (Module.Basis.prod_apply_inl_fst _ _ i) (Module.Basis.prod_apply_inl_snd _ _ i)
    rw [h1, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    rfl
  refine envelopingMap_injective_of_basis φ hφ b (c.reindex finSumFinEquiv) (Fin.castAdd _) (fun i ↦ ?_) fun i j hij ↦ hij
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, hc]

end Field

section Exact

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime] {L₀ L₁ L₂ : Type*} [LieRing L₀] [LieAlgebra k L₀] [LieRing L₁] [LieAlgebra k L₁]
  [LieRing L₂] [LieAlgebra k L₂] [Module.Finite k L₀] [Module.Finite k L₁] [Module.Finite k L₂] {P₀ : PStructure k p L₀} {P₁ : PStructure k p L₁}
  {P₂ : PStructure k p L₂}

omit [Module.Finite k L₁] [Module.Finite k L₂] in
/-- An injective homomorphism `φ` of Lie `p`-algebras gives a closed immersion: the map on functions is surjective. -/
theorem surjective_functionsMap [Module.Finite k L₁] (φ : L₀ →ₗ⁅k⁆ L₁) (hφ : P₀.IsHom P₁ φ) (hi : Function.Injective φ) : Function.Surjective (functionsMap φ hφ) := by
  intro f
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (envelopingMap φ hφ).toLinearMap (LinearMap.ker_eq_bot.mpr (envelopingMap_injective φ hφ hi))
  refine ⟨HopfDual.toDual.symm (HopfDual.toDual f ∘ₗ g), HopfDual.ext fun u ↦ ?_⟩
  rw [functionsMap_apply]
  change f (g (envelopingMap φ hφ u)) = f u
  rw [show g (envelopingMap φ hφ u) = u from LinearMap.congr_fun hg u]

/-- The number of restricted multisets. -/
lemma card_restricted (p n : ℕ) : Nat.card (PStructure.Restricted p (Fin n)) = p ^ n := by
  let e : PStructure.Restricted p (Fin n) → Fin n → Fin p := fun s i ↦ ⟨s.1.count i, s.2 i⟩
  have he : Function.Bijective e := by
    constructor
    · intro s t h
      exact Subtype.ext (Multiset.ext.mpr fun i ↦ congrArg Fin.val (congrFun h i))
    · intro f
      have hcount (i : Fin n) : (∑ j, Multiset.replicate (f j).val j).count i = f i := by
        rw [Multiset.count_sum', Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [Multiset.count_replicate_self]
        · intro j _ hj
          rw [Multiset.count_replicate, ite_eq_right hj]
      exact ⟨⟨∑ j, Multiset.replicate (f j).val j, fun i ↦ by rw [hcount]; exact (f i).2⟩, funext fun i ↦ Fin.ext (hcount i)⟩
  rw [Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

omit [Module.Finite k L₀] [Module.Finite k L₂] in
/-- VII_A 5.5.3: the dimension of the functions on `G_p(L)` is `p ^ n`, where `n` is the dimension of `L`. -/
theorem finrank_functions : Module.finrank k (Functions P₁) = p ^ Module.finrank k L₁ := by
  classical
  let b := P₁.restrictedBasis (Module.finBasis k L₁)
  have h1 : Module.finrank k (Functions P₁) = Module.finrank k P₁.RestrictedEnvelopingAlgebra :=
    (HopfDual.toDual (R := k) (A := P₁.RestrictedEnvelopingAlgebra)).finrank_eq.trans Subspace.dual_finrank_eq
  have := Fintype.ofFinite (PStructure.Restricted p (Fin (Module.finrank k L₁)))
  rw [h1, Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card, card_restricted]

/-- VII_A 8.1.3: let `0 → L₀ → L₁ → L₂ → 0` be an exact sequence of Lie `p`-algebras of finite dimension over a field. The kernel of `G_p(L₁) ⟶ G_p(L₂)` is
`G_p(L₀)`: the functions on `G_p(L₁)` which are zero on `G_p(L₀)` are generated, as an ideal, by the functions on `G_p(L₂)` which are zero at the unit. With
`flat_functionsMap`: the sequence `1 → G_p(L₀) → G_p(L₁) → G_p(L₂) → 1` is exact. -/
theorem ker_functionsMap (i : L₀ →ₗ⁅k⁆ L₁) (hi : P₀.IsHom P₁ i) (π : L₁ →ₗ⁅k⁆ L₂) (hπ : P₁.IsHom P₂ π) (hinj : Function.Injective i)
    (hsurj : Function.Surjective π) (hex : Function.Exact i π) :
    RingHom.ker (functionsMap i hi) = (augmentation P₂).map (functionsMap π hπ) := by
  classical
  let A₂ := Functions P₂
  let A₁ := Functions P₁
  let f : A₂ →+* A₁ := (functionsMap π hπ : A₂ →+* A₁)
  let J : Ideal A₁ := (augmentation P₂).map (functionsMap π hπ)
  have hle : J ≤ RingHom.ker (functionsMap i hi) := Ideal.map_le_iff_le_comap.mpr fun g hg ↦ by
    change functionsMap i hi (functionsMap π hπ g) = 0
    refine HopfDual.ext fun u ↦ ?_
    rw [functionsMap_apply, functionsMap_apply]
    have h1 : (envelopingMap π hπ).comp (envelopingMap i hi) = (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k P₀.RestrictedEnvelopingAlgebra) :=
      P₀.hom_ext fun x ↦ by
        rw [AlgHom.comp_apply, envelopingMap_j, envelopingMap_j, (hex (i x)).mpr ⟨x, rfl⟩, map_zero, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_j',
          map_zero]
    have h2 : envelopingMap π hπ (envelopingMap i hi u) = algebraMap k _ (Coalgebra.counit (R := k) u) := congrArg (fun F : _ →ₐ[k] _ ↦ F u) h1
    rw [h2, Algebra.algebraMap_eq_smul_one, HopfDual.map_smul, show g 1 = 0 from hg, mul_zero]
    rfl
  refine le_antisymm ?_ hle
  -- `A₁` is free over `A₂`
  let := f.toAlgebra
  have hflat : Module.Flat A₂ A₁ := flat_functionsMap π hπ hsurj
  have htower : IsScalarTower k A₂ A₁ := IsScalarTower.of_algebraMap_eq fun c ↦ ((functionsMap π hπ : A₂ →ₐ[k] A₁).commutes c).symm
  have hfin : Module.Finite A₂ A₁ := Module.Finite.of_restrictScalars_finite k A₂ A₁
  have hloc : IsLocalRing A₂ := by
    have hm : IsNilpotent (RingHom.ker (augHom P₂)) := isNilpotent_augmentation P₂
    have hmax : (RingHom.ker (augHom P₂)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap k A₂ c, AlgHom.commutes _ c⟩
    refine IsLocalRing.of_unique_max_ideal ⟨_, hmax, fun m hm' ↦ ?_⟩
    refine (hmax.eq_of_le hm'.ne_top ?_).symm
    obtain ⟨n, hn⟩ := hm
    have h3 : RingHom.ker (augHom P₂) ^ n ≤ m := by
      rw [hn]
      exact bot_le
    exact hm'.isPrime.le_of_pow_le h3
  have hfree : Module.Free A₂ A₁ := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis A₂ A₁
  -- the dimension of `A₁ / J`
  have hdim : Module.finrank k (A₁ ⧸ J) ≤ Module.finrank A₂ A₁ := by
    have hspan : Submodule.span k (Set.range fun t ↦ Ideal.Quotient.mk J (b t)) = ⊤ := by
      refine top_unique fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← b.sum_repr x, map_sum]
      refine sum_mem fun t _ ↦ ?_
      have h4 : Ideal.Quotient.mk J (b.repr x t • b t) = (b.repr x t) 1 • Ideal.Quotient.mk J (b t) := by
        have h5 : b.repr x t - algebraMap k A₂ ((b.repr x t) 1) ∈ augmentation P₂ := by
          change (b.repr x t - algebraMap k A₂ ((b.repr x t) 1)) 1 = 0
          have h6 : (algebraMap k A₂ ((b.repr x t) 1)) 1 = (b.repr x t) 1 := by
            rw [HopfDual.algebraMap_apply, Bialgebra.counit_one, mul_one]
          have h7 := map_sub (HopfDual.evalAt (R := k) (1 : P₂.RestrictedEnvelopingAlgebra)) (b.repr x t) (algebraMap k A₂ ((b.repr x t) 1))
          refine h7.trans ?_
          rw [HopfDual.evalAt_apply, HopfDual.evalAt_apply, h6, sub_self]
        have h8 : f (b.repr x t - algebraMap k A₂ ((b.repr x t) 1)) * b t ∈ J := Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h5)
        have h9 : f (algebraMap k A₂ ((b.repr x t) 1)) = algebraMap k A₁ ((b.repr x t) 1) := (functionsMap π hπ : A₂ →ₐ[k] A₁).commutes _
        rw [map_sub, h9, sub_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h8
        refine Eq.trans (congrArg _ (Algebra.smul_def _ _)) (h8.trans ?_)
        rw [← Algebra.smul_def]
        rfl
      rw [h4]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have h5 := finrank_range_le_card (R := k) fun t ↦ Ideal.Quotient.mk J (b t)
    rw [Set.finrank, hspan, finrank_top, Fintype.card_fin] at h5
    exact h5
  have hmul := Module.finrank_mul_finrank k A₂ A₁
  have hL : Module.finrank k L₁ = Module.finrank k L₀ + Module.finrank k L₂ := by
    have h6 := LinearMap.finrank_range_add_finrank_ker (π : L₁ →ₗ[k] L₂)
    have h7 : LinearMap.range (π : L₁ →ₗ[k] L₂) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have h8 : LinearMap.ker (π : L₁ →ₗ[k] L₂) = LinearMap.range (i : L₀ →ₗ[k] L₁) := SetLike.ext fun x ↦ hex x
    rw [h7, finrank_top, h8, LinearMap.finrank_range_of_inj (f := (i : L₀ →ₗ[k] L₁)) hinj] at h6
    omega
  have hr : Module.finrank A₂ A₁ = Module.finrank k (Functions P₀) := by
    have h9 : Module.finrank k A₂ = p ^ Module.finrank k L₂ := finrank_functions
    have h10 : Module.finrank k A₁ = p ^ Module.finrank k L₁ := finrank_functions
    rw [h9, h10, hL, pow_add, mul_comm] at hmul
    rw [finrank_functions]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) hmul
  -- `A₁ / J` maps onto the functions on `G_p(L₀)`, and the dimension is not larger
  let q : A₁ ⧸ J →ₐ[k] Functions P₀ := Ideal.Quotient.liftₐ J (functionsMap i hi : A₁ →ₐ[k] Functions P₀) fun a ha ↦ hle ha
  have hq : Function.Surjective q := fun y ↦ by
    obtain ⟨x, hx⟩ := surjective_functionsMap i hi hinj y
    exact ⟨Ideal.Quotient.mk J x, hx⟩
  have hqi : Function.Injective q.toLinearMap := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (hdim.trans hr.le) ?_)).mpr hq
    exact LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap) hq
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hqi ((show q (Ideal.Quotient.mk J x) = 0 from hx).trans (map_zero q).symm))

end Exact

end SGA.SGA3.ExposeVIIA
