/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import SGA.Foundations.CommAlg.GradedTorsorFree
import SGA.Foundations.GroupScheme.DiagonalizableProperties
import SGA.SGA1.ExposeVIII.MorphismDescent
import SGA.SGA3.ExposeVIII.EssentiallyFree

/-!
# SGA 3, Exposé VIII, 5.6, 6.2 a), 6.3 and 6.8

* `flat_of_isEssentiallyProjective`: 6.2 a), an essentially free morphism is flat.
* `isEssentiallyFree_diagonalizableGroup`: 6.3, diagonalizable groups are essentially free.
* `IsQuasiFree`: 6.8, quasi-free modules. Projective modules are quasi-free, and quasi-freeness is stable
  under base change.
* `exists_ideal_of_isQuasiFree`: 6.8.1.
* `surjective_orbitMap`: 5.6, over an affine base and for graded algebras.

The converse in 6.2 a), over an artinian base, is in `ArtinianEssentiallyFree`.

6.3 for groups of multiplicative type is `IsMultiplicativeType.isEssentiallyFree`
(`ExposeIX/RigiditySeparated`).

6.4 for quasi-free modules, which 6.8 deduces from 6.8.1, is
`exists_closed_factors_iff_of_isEssentiallyQuasiFree` (`EssentiallyFree`), through the class
`Module.QuasiFree` (`isQuasiFree_iff`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe w v u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeVIII

section EssentiallyFree

variable {S : Scheme.{u}}

/-- A scheme covered by affine open subsets whose rings are projective is flat. -/
lemma flat_of_isCoveredByProjective {A : CommRingCat.{u}} {Z : Scheme.{u}} {f : Z ⟶ Spec A}
    (h : IsCoveredByProjective f) : Flat f := by
  choose B φ v hv hz hvf hB using h
  let 𝒰 : Z.OpenCover := Scheme.Cover.mkOfCovers Z (fun z ↦ Spec (B z)) v fun z ↦
    ⟨z, (hz z).choose, (hz z).choose_spec⟩
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) 𝒰).mpr fun z ↦ ?_
  change Flat (v z ≫ f)
  rw [hvf, HasRingHomProperty.Spec_iff (P := @Flat)]
  let _ := (φ z).hom.toAlgebra
  have : Module.Projective A (B z) := hB z
  exact (inferInstance : Module.Flat A (B z))

/-- VIII.6.2 a), first half, for "projective": an essentially projective morphism is flat. -/
theorem flat_of_isEssentiallyProjective {Z : Scheme.{u}} {f : Z ⟶ S} (h : IsEssentiallyProjective f) :
    Flat f := by
  choose V hs hV A p hp hps hc using h
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) V
    (top_le_iff.mp fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hs s⟩)]
  intro s
  have : IsAffine (V s).toScheme := hV s
  have := hp s
  have := hps s
  have h1 := flat_of_isCoveredByProjective (hc s)
  have h2 := IsPullback.of_right' (IsPullback.of_hasPullback f (p s ≫ (V s).ι))
    (isPullback_morphismRestrict f (V s)).flip
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) h2.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h1

/-- VIII.6.2 a), first half: an essentially free morphism is flat. -/
theorem flat_of_isEssentiallyFree {Z : Scheme.{u}} {f : Z ⟶ S} (h : IsEssentiallyFree f) : Flat f :=
  flat_of_isEssentiallyProjective h.isEssentiallyProjective

/-- VIII.6.3, for diagonalizable groups: `D_S(M)` is essentially free over `S`. (SGA: for groups of
multiplicative type.) -/
theorem isEssentiallyFree_diagonalizableGroup (M : Type u) [CommGroup M] :
    IsEssentiallyFree (diagonalizableGroup S M).hom := by
  intro s
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  refine ⟨V, hsV, hV, Γ(S, V), (IsAffineOpen.isoSpec hV).inv, inferInstance, inferInstance, fun z ↦ ?_⟩
  let A : CommRingCat.{u} := Γ(S, V)
  let e := pullbackDiagonalizableGroupIsoSpec (M := M) (R := A)
    ((IsAffineOpen.isoSpec hV).inv ≫ Scheme.Opens.ι V)
  have hi : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).inv)
  let φ : A ⟶ CommRingCat.of (MonoidAlgebra A M) := CommRingCat.ofHom (algebraMap A (MonoidAlgebra A M))
  refine ⟨CommRingCat.of (MonoidAlgebra A M), φ, e.inv.left,
    @IsOpenImmersion.of_isIso _ _ e.inv.left hi, ?_, ?_, ?_⟩
  · have hs : Surjective e.inv.left := inferInstance
    exact hs.surj z
  · exact Over.w e.inv
  · have h1 : φ.hom.toAlgebra = (inferInstanceAs (Algebra A (MonoidAlgebra A M))) :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    rw [h1]
    exact (inferInstance : Module.Free A (MonoidAlgebra A M))

end EssentiallyFree

section QuasiFree

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]

/-- VIII.6.8: the module `M` is quasi-free if for all `m₁, …, mₙ` in `M` there are `x₁, …, x_r` in `M` and
linear forms `f₁, …, f_r` on `M` such that `mᵢ = Σ_s f_s(mᵢ) x_s` for all `i`. -/
def IsQuasiFree (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ s : Finset M, ∃ (r : ℕ) (x : Fin r → M) (f : Fin r → M →ₗ[A] A),
    ∀ m ∈ s, m = ∑ i, f i m • x i

/-- `IsQuasiFree` is the class `Module.QuasiFree` of `Foundations/GroupScheme/ClosedCondition`,
which VIII.6.4 for quasi-free modules uses
(`exists_closed_factors_iff_of_isEssentiallyQuasiFree`). -/
theorem isQuasiFree_iff : IsQuasiFree A M ↔ Module.QuasiFree A M :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.1⟩

/-- VIII.6.8: a projective module is quasi-free. -/
theorem isQuasiFree_of_projective [Module.Projective A M] : IsQuasiFree A M := by
  classical
  intro s
  obtain ⟨σ, hσ⟩ := Module.projective_def.mp ‹Module.Projective A M›
  let J : Finset M := s.biUnion fun m ↦ (σ m).support
  refine ⟨J.card, fun i ↦ (J.equivFin.symm i).1, fun i ↦ Finsupp.lapply (J.equivFin.symm i).1 ∘ₗ σ,
    fun m hm ↦ ?_⟩
  have h1 : m = ∑ q ∈ J, σ m q • q := by
    conv_lhs => rw [← hσ m]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset (fun q hq ↦ Finset.mem_biUnion.mpr ⟨m, hm, hq⟩) fun q _ hq ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hq, zero_smul]
  conv_lhs => rw [h1]
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp J.equivFin.symm]
  rfl

/-- VIII.6.8.1: let `M` be a quasi-free `A`-module and `N` a submodule. There is an ideal `K` of `A` such that,
for every `A`-algebra `B`, the map `M ⊗ B → (M/N) ⊗ B` is an isomorphism iff `K` is zero in `B`. The first
condition is stated as: `n ⊗ 1 = 0` in `B ⊗ M` for all `n` in `N`. -/
theorem exists_ideal_of_isQuasiFree (hM : IsQuasiFree A M) (N : Submodule A M) :
    ∃ K : Ideal A, ∀ (B : Type w) [CommRing B] [Algebra A B],
      (∀ n ∈ N, (1 : B) ⊗ₜ[A] n = 0) ↔ ∀ a ∈ K, algebraMap A B a = 0 := by
  let K : Ideal A := Ideal.span {a | ∃ n ∈ N, ∃ f : M →ₗ[A] A, f n = a}
  refine ⟨K, fun B _ _ ↦ ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩⟩
  · have h1 : K ≤ RingHom.ker (algebraMap A B) := by
      rw [Ideal.span_le]
      rintro _ ⟨n, hn, f, rfl⟩
      have h2 := congrArg (f.baseChange B) (h n hn)
      rw [LinearMap.baseChange_tmul, map_zero] at h2
      have h3 := congrArg (TensorProduct.rid A B) h2
      rw [TensorProduct.rid_tmul, map_zero, Algebra.smul_def, mul_one] at h3
      exact h3
    exact fun a ha ↦ h1 ha
  · obtain ⟨r, x, f, hf⟩ := hM {n}
    have h1 := hf n (Finset.mem_singleton_self n)
    rw [h1, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      h _ (Ideal.subset_span ⟨n, hn, f i, rfl⟩), TensorProduct.zero_tmul]

/-- VIII.6.8: quasi-freeness is stable under base change. -/
theorem IsQuasiFree.baseChange (hM : IsQuasiFree A M) (B : Type w) [CommRing B] [Algebra A B] :
    IsQuasiFree B (B ⊗[A] M) := by
  classical
  intro s
  choose! t ht using fun z : B ⊗[A] M ↦ TensorProduct.exists_finset z
  let U : Finset M := s.biUnion fun z ↦ (t z).image Prod.snd
  obtain ⟨r, x, f, hf⟩ := hM U
  refine ⟨r, fun i ↦ 1 ⊗ₜ x i, fun i ↦ (AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ
    (f i).baseChange B, fun z hz ↦ ?_⟩
  have hU : ∀ q ∈ t z, q.2 ∈ U := fun q hq ↦
    Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  have key : ∀ q ∈ t z, q.1 ⊗ₜ[A] q.2 = ∑ i, ((AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ
      (f i).baseChange B) (q.1 ⊗ₜ q.2) • ((1 : B) ⊗ₜ[A] x i) := by
    intro q hq
    conv_lhs => rw [hf q.2 (hU q hq), TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.tmul_smul]
  rw [ht z]
  simp only [map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl key

end QuasiFree

section Orbits

variable {R : Type w} {A : Type u} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DecidableEq ι] [AddCommGroup ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- The map `A → R[ι]`, `Σ aₘ ↦ Σ σ(aₘ) m`, of functions on `P` to functions on `D(ι)`, defined by the section
`σ` of `P`. It corresponds to the orbit map `g ↦ σ g`. -/
noncomputable def orbitMap (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (σ : A →ₐ[R] R) :
    A →ₗ[R] (ι →₀ R) :=
  Finsupp.mapRange.linearMap σ.toLinearMap ∘ₗ GradedTorsor.components 𝒜

/-- VIII.5.6, over an affine base, for graded algebras: if `D(ι)` acts freely on `P`, then the orbit map
`g ↦ σ g` of a section `σ` of `P` is a closed immersion. -/
theorem surjective_orbitMap (h : GradedTorsor.IsFreeAction 𝒜) (σ : A →ₐ[R] R) :
    Function.Surjective (orbitMap 𝒜 σ) := by
  have key : ∀ m : ι, ∀ c ∈ 𝒜 m * 𝒜 (-m), ∃ y ∈ 𝒜 m, σ y = σ c := by
    intro m c hc
    induction hc using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      exact ⟨σ b • a, (𝒜 m).smul_mem _ ha, by rw [map_smul, map_mul, smul_eq_mul, mul_comm]⟩
    | add c _ c' _ ih ih' =>
      obtain ⟨y, hy, e⟩ := ih
      obtain ⟨y', hy', e'⟩ := ih'
      exact ⟨y + y', (𝒜 m).add_mem hy hy', by rw [map_add, map_add, e, e']⟩
  intro t
  induction t using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single m r =>
    obtain ⟨y, hy, e⟩ := key m 1 (GradedTorsor.isFreeAction_iff.mp h m)
    refine ⟨r • y, ?_⟩
    rw [map_smul, orbitMap, LinearMap.comp_apply, GradedTorsor.components_of_mem hy]
    simp [e]

end Orbits

end SGA.SGA3.ExposeVIII
