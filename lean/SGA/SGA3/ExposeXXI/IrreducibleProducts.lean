/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Decomposition
import SGA.SGA3.ExposeXXI.InducedData
import SGA.SGA3.ExposeXXI.Products

/-!
# SGA 3, Exposé XXI, 7.1.6 and 7.1.7: root data as products of irreducible root data

* 6.4.1 for any finite number of factors: `piDatum`.
* 7.1.5: `components`, the set of the irreducible components; `componentDatum`, the adjoint root datum of a component.
* 7.1.6: `componentsEquiv` (adjoint root data) and `coComponentsEquiv` (simply connected root data).
* 7.1.7: `exists_isogeny_to_product`: an isogeny to the product of a trivial root datum and of irreducible simply connected root data.
-/

open Set

namespace SGA.SGA3.ExposeXXI

section Pi

variable {K : Type*} [Fintype K] [DecidableEq K] {ι M N : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, AddCommGroup (N k)]

omit [DecidableEq K] in
/-- The sum of finitely many pairings. -/
def piPairing (f : ∀ k, M k →ₗ[ℤ] N k →ₗ[ℤ] ℤ) : (∀ k, M k) →ₗ[ℤ] (∀ k, N k) →ₗ[ℤ] ℤ :=
  ∑ k, (f k).compl₁₂ (LinearMap.proj k) (LinearMap.proj k)

omit [DecidableEq K] in
lemma piPairing_apply (f : ∀ k, M k →ₗ[ℤ] N k →ₗ[ℤ] ℤ) (x : ∀ k, M k) (y : ∀ k, N k) : piPairing f x y = ∑ k, f k (x k) (y k) := by
  rw [piPairing, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

lemma piPairing_single_left (f : ∀ k, M k →ₗ[ℤ] N k →ₗ[ℤ] ℤ) (k : K) (x : M k) (y : ∀ k, N k) :
    piPairing f (Pi.single k x) y = f k x (y k) := by
  rw [piPairing_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, map_zero, LinearMap.zero_apply]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

lemma piPairing_single_right (f : ∀ k, M k →ₗ[ℤ] N k →ₗ[ℤ] ℤ) (k : K) (x : ∀ k, M k) (y : N k) :
    piPairing f x (Pi.single k y) = f k (x k) y := by
  rw [piPairing_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

private lemma bijective_piPairing {f : ∀ k, M k →ₗ[ℤ] N k →ₗ[ℤ] ℤ} (hf : ∀ k, Function.Bijective (f k)) :
    Function.Bijective (piPairing f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ funext fun k ↦ ?_
    refine (hf k).1 (LinearMap.ext fun n ↦ ?_)
    have h := LinearMap.congr_fun hx (Pi.single k n)
    rw [piPairing_single_right] at h
    rw [Pi.zero_apply, map_zero]
    exact h
  · intro φ
    choose m hm using fun k ↦ (hf k).2 (φ ∘ₗ LinearMap.single ℤ N k)
    refine ⟨m, LinearMap.pi_ext fun k n ↦ ?_⟩
    rw [piPairing_single_right, hm]
    rfl

omit [DecidableEq K] in
private lemma piPairing_flip (f : ∀ k, M k →ₗ[ℤ] N k →ₗ[ℤ] ℤ) : (piPairing f).flip = piPairing fun k ↦ (f k).flip :=
  LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.flip_apply, piPairing_apply, piPairing_apply]
    rfl

omit [Fintype K] in
private lemma single_root_injective {A : K → Type*} [∀ k, AddCommGroup (A k)] (v : ∀ k, ι k ↪ A k) (hv : ∀ k i, v k i ≠ 0) :
    Function.Injective fun x : Σ k, ι k ↦ Pi.single (M := A) x.1 (v x.1 x.2) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ h
  have h' : Pi.single (M := A) k (v k i) = Pi.single l (v l j) := h
  by_cases hkl : k = l
  · subst hkl
    rw [(v k).injective (Pi.single_injective k h')]
  · have h1 := congrFun h' k
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hkl] at h1
    exact absurd h1 (hv k i)

/-- XXI.6.4.1: the product of finitely many root data. -/
def piDatum (P : ∀ k, RootDatum (ι k) (M k) (N k)) : RootDatum (Σ k, ι k) (∀ k, M k) (∀ k, N k) where
  toLinearMap := piPairing fun k ↦ (P k).toLinearMap
  isPerfPair_toLinearMap :=
    { bijective_left := bijective_piPairing fun k ↦ LinearMap.IsPerfPair.bijective_left (P k).toLinearMap
      bijective_right := by
        rw [piPairing_flip]
        exact bijective_piPairing fun k ↦ LinearMap.IsPerfPair.bijective_right (P k).toLinearMap }
  root := ⟨fun x ↦ Pi.single x.1 ((P x.1).root x.2), single_root_injective (fun k ↦ (P k).root) fun k i ↦ (P k).ne_zero i⟩
  coroot := ⟨fun x ↦ Pi.single x.1 ((P x.1).coroot x.2), single_root_injective (fun k ↦ (P k).coroot) fun k i ↦ (P k).ne_zero' i⟩
  root_coroot_two := by
    rintro ⟨k, i⟩
    change piPairing _ (Pi.single k ((P k).root i)) (Pi.single k ((P k).coroot i)) = 2
    rw [piPairing_single_left, Pi.single_eq_same]
    exact (P k).root_coroot_two i
  reflectionPerm x := Equiv.sigmaCongrRight (Pi.mulSingle (M := fun k ↦ Equiv.Perm (ι k)) x.1 ((P x.1).reflectionPerm x.2))
  reflectionPerm_root := by
    rintro ⟨k, i⟩ ⟨l, j⟩
    change Pi.single l ((P l).root j) - piPairing _ (Pi.single l ((P l).root j)) (Pi.single k ((P k).coroot i)) • Pi.single k ((P k).root i) =
      Pi.single l ((P l).root ((Pi.mulSingle (M := fun k ↦ Equiv.Perm (ι k)) k ((P k).reflectionPerm i)) l j))
    rw [piPairing_single_right]
    by_cases hkl : l = k
    · subst hkl
      rw [Pi.single_eq_same, Pi.mulSingle_eq_same, ← (P l).reflectionPerm_root, Pi.single_sub, Pi.single_smul]
    · rw [Pi.single_eq_of_ne (Ne.symm hkl), Pi.mulSingle_eq_of_ne hkl, map_zero, LinearMap.zero_apply, zero_smul, sub_zero]
      rfl
  reflectionPerm_coroot := by
    rintro ⟨k, i⟩ ⟨l, j⟩
    change Pi.single l ((P l).coroot j) - piPairing _ (Pi.single k ((P k).root i)) (Pi.single l ((P l).coroot j)) • Pi.single k ((P k).coroot i) =
      Pi.single l ((P l).coroot ((Pi.mulSingle (M := fun k ↦ Equiv.Perm (ι k)) k ((P k).reflectionPerm i)) l j))
    rw [piPairing_single_left]
    by_cases hkl : l = k
    · subst hkl
      rw [Pi.single_eq_same, Pi.mulSingle_eq_same, ← (P l).reflectionPerm_coroot, Pi.single_sub, Pi.single_smul]
    · rw [Pi.single_eq_of_ne (Ne.symm hkl), Pi.mulSingle_eq_of_ne hkl, map_zero, zero_smul, sub_zero]
      rfl

variable (P : ∀ k, RootDatum (ι k) (M k) (N k))

lemma piDatum_toLinearMap (x : ∀ k, M k) (y : ∀ k, N k) : (piDatum P).toLinearMap x y = ∑ k, (P k).toLinearMap (x k) (y k) :=
  piPairing_apply _ x y

lemma piDatum_root (k : K) (i : ι k) : (piDatum P).root ⟨k, i⟩ = Pi.single k ((P k).root i) := rfl

lemma piDatum_coroot (k : K) (i : ι k) : (piDatum P).coroot ⟨k, i⟩ = Pi.single k ((P k).coroot i) := rfl

/-- XXI.6.4.2: the group generated by the roots of a product is the product of these groups. -/
theorem rootSpan_piDatum : (piDatum P).rootSpan ℤ = Submodule.pi univ fun k ↦ (P k).rootSpan ℤ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k, i⟩, rfl⟩ l -
    rw [piDatum_root]
    by_cases hkl : l = k
    · subst hkl
      rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Pi.single_eq_of_ne hkl]
      exact Submodule.zero_mem _
  · intro x hx
    have h (k : K) : (P k).rootSpan ℤ ≤ ((piDatum P).rootSpan ℤ).comap (LinearMap.single ℤ M k) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨k, i⟩, rfl⟩
    rw [← Finset.univ_sum_single x]
    exact Submodule.sum_mem _ fun k _ ↦ h k (hx k (mem_univ k))

/-- XXI.6.4.3: a product of adjoint root data is adjoint. -/
theorem isAdjoint_piDatum (hP : ∀ k, IsAdjoint (P k)) : IsAdjoint (piDatum P) := by
  rw [IsAdjoint, rootSpan_piDatum]
  refine eq_top_iff.mpr fun x _ k _ ↦ ?_
  have h : (P k).rootSpan ℤ = ⊤ := hP k
  change x k ∈ (P k).rootSpan ℤ
  rw [h]
  trivial

end Pi

section Induced

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M]

omit [Module.Finite ℤ M] in
/-- The group generated by the roots is irreducible as a root datum iff the root datum is irreducible. -/
lemma isSplitting_ad_iff [Module.Finite ℤ M] (s : Set ι) : IsSplitting (ad P) s ↔ IsSplitting P s := by
  have hroot (i j k : ι) : (ad P).root k = (ad P).root i + (ad P).root j ↔ P.root k = P.root i + P.root j := Subtype.ext_iff
  have hc (t : Set ι) : IsClosedSet (ad P) t ↔ IsClosedSet P t := by
    constructor
    · exact fun h i j k hi hj hk ↦ h hi hj ((hroot i j k).mpr hk)
    · exact fun h i j k hi hj hk ↦ h hi hj ((hroot i j k).mp hk)
  exact ⟨fun h ↦ ⟨(hc s).mp h.1, (hc sᶜ).mp h.2, h.3⟩, fun h ↦ ⟨(hc s).mpr h.1, (hc sᶜ).mpr h.2, h.3⟩⟩

/-- XXI.6.5.5: the adjoint root datum of an irreducible root datum is irreducible. -/
lemma isIrreducibleDatum_ad (h : IsIrreducibleDatum P) : IsIrreducibleDatum (ad P) := fun s hs ↦ h s ((isSplitting_ad_iff s).mp hs)

/-- The adjoint root datum of a reduced root datum is reduced. -/
lemma isReduced_ad (h : P.IsReduced) : (ad P).IsReduced where
  eq_or_eq_neg i j hij := by
    have h1 : ¬ LinearIndependent ℤ ![P.root i, P.root j] := fun h2 ↦ hij (by
      rw [LinearIndependent.pair_iff] at h2 ⊢
      exact fun a c hac ↦ h2 a c (congrArg Subtype.val hac))
    rcases h.eq_or_eq_neg i j h1 with h2 | h2
    · exact Or.inl (Subtype.ext h2)
    · exact Or.inr (Subtype.ext h2)

end Induced

section Components

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M']

/-- XXI.7.1.5: the irreducible components of the set of roots. -/
def components (P : RootDatum ι M M') : Set (Set ι) := range (component P)

variable {P : RootDatum ι M M'}

lemma exists_mem_components (i : ι) : ∃ s : components P, i ∈ s.1 := ⟨⟨_, i, rfl⟩, mem_component_self i⟩

variable [Finite ι]

lemma isSplitting_of_components (s : components P) : IsSplitting P s.1 := by
  obtain ⟨_, i, rfl⟩ := s
  exact isSplitting_component i

/-- XXI.7.1.5: two components with a common root are equal. -/
lemma components_eq_of_mem {s t : components P} {i : ι} (hs : i ∈ s.1) (ht : i ∈ t.1) : s = t := by
  have key (j : ι) (h : i ∈ component P j) : component P j = component P i := by
    refine subset_antisymm ?_ ((isSplitting_component j).component_subset h)
    by_contra hne
    have hj : j ∉ component P i := fun hj ↦ hne ((isSplitting_component i).component_subset hj)
    exact (isSplitting_component i).compl.component_subset hj h (mem_component_self i)
  obtain ⟨_, j, rfl⟩ := s
  obtain ⟨_, l, rfl⟩ := t
  exact Subtype.ext ((key j hs).trans (key l ht).symm)

lemma components_pairing_eq_zero {s t : components P} (hst : s ≠ t) {i j : ι} (hi : i ∈ s.1) (hj : j ∈ t.1) : P.pairing i j = 0 :=
  (isSplitting_of_components s).pairing_eq_zero hi fun h ↦ hst (components_eq_of_mem h hj)

/-- The root datum given by the roots of a component, in the same groups `M` and `M^*`. -/
def subComponent (s : components P) : RootDatum s.1 M M' :=
  subDatum s.1 (stable_of_isClosedSet (isSplitting_of_components s).isClosedSet (isSplitting_of_components s).isSymmetricSet)

lemma isIrreducibleDatum_subComponent (s : components P) : IsIrreducibleDatum (subComponent s) := by
  obtain ⟨_, i, rfl⟩ := s
  exact isIrreducibleDatum_component i

omit [Finite ι] in
lemma nonempty_components (s : components P) : Nonempty s.1 := by
  obtain ⟨_, i, rfl⟩ := s
  exact ⟨⟨i, mem_component_self i⟩⟩

variable (P) in
/-- XXI.7.1.6: the indices of the roots are the disjoint union of the components. -/
noncomputable def componentsIndexEquiv : (Σ s : components P, s.1) ≃ ι :=
  Equiv.ofBijective (fun x ↦ x.2.1) ⟨by
    rintro ⟨s, i, hi⟩ ⟨t, j, hj⟩ (h : i = j)
    subst h
    obtain rfl := components_eq_of_mem hi hj
    rfl, fun i ↦ by
    obtain ⟨s, hs⟩ := exists_mem_components (P := P) i
    exact ⟨⟨s, i, hs⟩, rfl⟩⟩

lemma componentsIndexEquiv_apply (s : components P) (i : s.1) : componentsIndexEquiv P ⟨s, i⟩ = i.1 := rfl

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- XXI.7.1.6: the adjoint root datum of a component. Its group `M` is generated by the roots of the component. -/
noncomputable def componentDatum (s : components P) :
    RootDatum s.1 ((subComponent s).rootSpan ℤ) (Module.Dual ℤ ((subComponent s).rootSpan ℤ)) := ad (subComponent s)

lemma isAdjoint_componentDatum (s : components P) : IsAdjoint (componentDatum s) := isAdjoint_ad

lemma isIrreducibleDatum_componentDatum (s : components P) : IsIrreducibleDatum (componentDatum s) :=
  isIrreducibleDatum_ad (isIrreducibleDatum_subComponent s)

lemma isReduced_componentDatum (h : P.IsReduced) (s : components P) : (componentDatum s).IsReduced :=
  isReduced_ad ⟨fun i j hij ↦ h.eq_or_eq_neg i.1 j.1 hij⟩

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Elements generated by the roots of one component are orthogonal to the coroots of the other components. -/
lemma toLinearMap_rootSpan_subComponent {s t : components P} (hst : s ≠ t) (x : (subComponent s).rootSpan ℤ) (j : t.1) :
    P.toLinearMap (x : M) (P.coroot j.1) = 0 := by
  have h : (subComponent s).rootSpan ℤ ≤ LinearMap.ker (P.toLinearMap.flip (P.coroot j.1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact components_pairing_eq_zero hst i.2 j.2
  exact h x.2

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma rootSpan_subComponent_le (s : components P) : (subComponent s).rootSpan ℤ ≤ P.rootSpan ℤ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i.1, rfl⟩

variable (P)
variable [Fintype (components P)] [DecidableEq (components P)]

/-- XXI.7.1.6: the morphism to a root datum from the product of the adjoint root data of its components. On the groups `M` it is the sum. -/
noncomputable def componentsHom : RootPairing.Hom (piDatum fun s : components P ↦ componentDatum s) P where
  weightMap := ∑ s, ((subComponent s).rootSpan ℤ).subtype ∘ₗ LinearMap.proj s
  coweightMap := LinearMap.pi fun s ↦ ((subComponent s).rootSpan ℤ).subtype.dualMap ∘ₗ P.flip.toPerfPair.toLinearMap
  indexEquiv := componentsIndexEquiv P
  weight_coweight_transpose := LinearMap.ext fun n ↦ LinearMap.ext fun x ↦ by
    change P.toLinearMap ((∑ s, ((subComponent s).rootSpan ℤ).subtype ∘ₗ LinearMap.proj s) x) n = (piDatum fun s : components P ↦ componentDatum s).toLinearMap x
      (LinearMap.pi (fun s ↦ ((subComponent s).rootSpan ℤ).subtype.dualMap ∘ₗ P.flip.toPerfPair.toLinearMap) n)
    rw [piDatum_toLinearMap, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    rfl
  root_weightMap := funext fun ⟨s, i⟩ ↦ by
    change (∑ t, ((subComponent t).rootSpan ℤ).subtype ∘ₗ LinearMap.proj t) ((piDatum fun s : components P ↦ componentDatum s).root ⟨s, i⟩) = P.root i.1
    rw [LinearMap.sum_apply, Finset.sum_eq_single s]
    · rw [piDatum_root, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
      rfl
    · intro t _ hts
      rw [piDatum_root, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hts, map_zero]
    · exact fun h ↦ absurd (Finset.mem_univ s) h
  coroot_coweightMap := funext fun i ↦ by
    obtain ⟨⟨s, j⟩, rfl⟩ := (componentsIndexEquiv P).surjective i
    change LinearMap.pi (fun s ↦ ((subComponent s).rootSpan ℤ).subtype.dualMap ∘ₗ P.flip.toPerfPair.toLinearMap) (P.coroot j.1) =
      (piDatum fun s : components P ↦ componentDatum s).coroot ((componentsIndexEquiv P).symm (componentsIndexEquiv P ⟨s, j⟩))
    rw [Equiv.symm_apply_apply, piDatum_coroot]
    funext t
    by_cases hts : t = s
    · subst hts
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hts]
      exact LinearMap.ext fun x ↦ toLinearMap_rootSpan_subComponent hts x j

lemma componentsHom_weightMap (x : ∀ s : components P, (subComponent s).rootSpan ℤ) :
    (componentsHom P).weightMap x = ∑ s, (x s : M) := by
  change (∑ s, ((subComponent s).rootSpan ℤ).subtype ∘ₗ LinearMap.proj s) x = _
  rw [LinearMap.sum_apply]
  rfl

/-- XXI.7.1.6: the groups generated by the roots of the components are independent in `M`. -/
theorem componentsHom_injective : Function.Injective (componentsHom P).weightMap := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ funext fun s ↦ Subtype.ext ?_
  rw [componentsHom_weightMap] at hx
  refine eq_zero_of_mem_coradical_of_mem_rootSpan P (mem_coradical.mpr fun i ↦ ?_) (rootSpan_subComponent_le s (x s).2)
  obtain ⟨t, ht⟩ := exists_mem_components (P := P) i
  by_cases hst : s = t
  · subst hst
    have h1 := congrArg (fun y ↦ P.toLinearMap y (P.coroot i)) hx
    simp only [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at h1
    rwa [Finset.sum_eq_single s (fun t _ hts ↦ toLinearMap_rootSpan_subComponent hts (x t) ⟨i, ht⟩)
      (fun h ↦ absurd (Finset.mem_univ s) h)] at h1
  · exact toLinearMap_rootSpan_subComponent hst (x s) ⟨i, ht⟩

/-- XXI.7.1.6: the image is the group generated by all roots. -/
theorem range_componentsHom : LinearMap.range (componentsHom P).weightMap = P.rootSpan ℤ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [componentsHom_weightMap]
    exact Submodule.sum_mem _ fun s _ ↦ rootSpan_subComponent_le s (x s).2
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (componentsIndexEquiv P).surjective i
    exact ⟨_, RootPairing.Hom.root_weightMap_apply _ _ j (componentsHom P)⟩

variable {P} in
/-- XXI.7.1.6: an adjoint root datum is the product of irreducible adjoint root data, one for each component of the set of roots. See
`isAdjoint_componentDatum`, `isIrreducibleDatum_componentDatum`, `isReduced_componentDatum`. -/
noncomputable def componentsEquiv (hP : IsAdjoint P) : RootPairing.Equiv (piDatum fun s : components P ↦ componentDatum s) P :=
  equivOfBijective (componentsHom P) ⟨componentsHom_injective P, LinearMap.range_eq_top.mp ((range_componentsHom P).trans hP)⟩

end Components

section SimplyConnected

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M') [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- XXI.7.1.6: the simply connected root datum of a component of the coroots. -/
noncomputable def coComponentDatum (s : components P.flip) :
    RootDatum s.1 (Module.Dual ℤ ((subComponent s).rootSpan ℤ)) ((subComponent s).rootSpan ℤ) := (componentDatum s).flip

variable {P}

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma isSimplyConnected_coComponentDatum (s : components P.flip) : IsSimplyConnected (coComponentDatum P s) := isAdjoint_componentDatum s

omit [Module.Finite ℤ M] [Module.Free ℤ M] in
/-- A splitting of the roots is a splitting of the coroots: both are unions of components. -/
lemma isSplitting_flip {N N' : Type*} [AddCommGroup N] [AddCommGroup N'] {κ : Type*} [Finite κ] {Q : RootDatum κ N N'} {s : Set κ}
    (hs : IsSplitting Q s) : IsSplitting Q.flip s := by
  have hort {t : Set κ} (ht : IsSplitting Q t) {i j k : κ} (hi : i ∈ t) (hj : j ∈ t) (hk : Q.coroot k = Q.coroot i + Q.coroot j) : k ∈ t := by
    by_contra hkt
    rcases not_orthogonal_add (P := Q.flip) hk with h | h
    · exact h (ht.pairing_eq_zero hi hkt)
    · exact h (ht.pairing_eq_zero hj hkt)
  exact ⟨fun i j k hi hj hk ↦ hort hs hi hj hk, fun i j k hi hj hk ↦ hort hs.compl hi hj hk, hs.isSymmetricSet⟩

lemma isIrreducibleDatum_flip {N N' : Type*} [AddCommGroup N] [AddCommGroup N'] {κ : Type*} [Finite κ] {Q : RootDatum κ N N'}
    (hQ : IsIrreducibleDatum Q) : IsIrreducibleDatum Q.flip := fun s hs ↦ hQ s (isSplitting_flip hs)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma isIrreducibleDatum_coComponentDatum (s : components P.flip) : IsIrreducibleDatum (coComponentDatum P s) :=
  isIrreducibleDatum_flip (isIrreducibleDatum_componentDatum s)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma isReduced_coComponentDatum (h : P.flip.IsReduced) (s : components P.flip) : (coComponentDatum P s).flip.IsReduced :=
  isReduced_componentDatum h s

variable (P)
variable [Fintype (components P.flip)] [DecidableEq (components P.flip)]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma piDatum_coComponentDatum_toLinearMap (x : ∀ s : components P.flip, Module.Dual ℤ ((subComponent s).rootSpan ℤ))
    (y : ∀ s : components P.flip, (subComponent s).rootSpan ℤ) :
    (piDatum fun s ↦ coComponentDatum P s).toLinearMap x y = (piDatum fun s : components P.flip ↦ componentDatum s).toLinearMap y x := by
  rw [piDatum_toLinearMap, piDatum_toLinearMap]
  rfl

/-- XXI.7.1.7: the morphism from a root datum to the product of the simply connected root data of its components. On the groups `M` it is
the restriction of linear forms on `M^*`. -/
noncomputable def toCoComponentsHom : RootPairing.Hom P (piDatum fun s ↦ coComponentDatum P s) where
  weightMap := (componentsHom P.flip).coweightMap
  coweightMap := (componentsHom P.flip).weightMap
  indexEquiv := (componentsIndexEquiv P.flip).symm
  weight_coweight_transpose := LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ by
    change (piDatum fun s ↦ coComponentDatum P s).toLinearMap ((componentsHom P.flip).coweightMap x) y =
      P.toLinearMap x ((componentsHom P.flip).weightMap y)
    rw [piDatum_coComponentDatum_toLinearMap]
    exact (hom_transpose (componentsHom P.flip) y x).symm
  root_weightMap := (componentsHom P.flip).coroot_coweightMap
  coroot_coweightMap := (componentsHom P.flip).root_weightMap

/-- XXI.7.1.6: a simply connected root datum is the product of irreducible simply connected root data, one for each component. See
`isSimplyConnected_coComponentDatum`, `isIrreducibleDatum_coComponentDatum`, `isReduced_coComponentDatum`. -/
noncomputable def coComponentsEquiv (hP : IsSimplyConnected P) : RootPairing.Equiv P (piDatum fun s ↦ coComponentDatum P s) where
  toHom := toCoComponentsHom P
  bijective_weightMap := (componentsEquiv (P := P.flip) hP).bijective_coweightMap
  bijective_coweightMap := (componentsEquiv (P := P.flip) hP).bijective_weightMap

/-- The trivial root datum (no roots) with a given free group `M`. -/
noncomputable def trivialDatum (A : Type*) [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] :
    RootDatum Empty A (Module.Dual ℤ A) where
  toLinearMap := Module.Dual.eval ℤ A
  isPerfPair_toLinearMap := inferInstance
  root := ⟨Empty.elim, fun x ↦ x.elim⟩
  coroot := ⟨Empty.elim, fun x ↦ x.elim⟩
  root_coroot_two x := x.elim
  reflectionPerm x := x.elim
  reflectionPerm_root x := x.elim
  reflectionPerm_coroot x := x.elim

lemma isTorsionFree_quotient_saturation {A : Type*} [AddCommGroup A] (B : Submodule ℤ A) : Module.IsTorsionFree ℤ (A ⧸ saturation B) := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun n y hy ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [or_iff_not_imp_left]
  intro hn
  obtain ⟨m, hm, hmx⟩ : n • x ∈ saturation B := (Submodule.Quotient.mk_eq_zero _).mp hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m * n, mul_ne_zero hm hn, by rw [mul_smul]; exact hmx⟩

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] [Fintype (components P.flip)]
  [DecidableEq (components P.flip)] in
/-- An injective map between free groups of the same finite rank has a finite cokernel. -/
lemma finite_quotient_of_finrank_eq {A C : Type*} [AddCommGroup A] [AddCommGroup C] [Module.Finite ℤ C] {f : A →ₗ[ℤ] C}
    (hf : Function.Injective f) (h : Module.finrank ℤ A = Module.finrank ℤ C) : Finite (C ⧸ LinearMap.range f) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have h2 := (LinearEquiv.ofInjective f hf).finrank_eq
  have h3 : Module.finrank ℤ (C ⧸ LinearMap.range f) = 0 := by omega
  have h4 : Module.rank ℤ (C ⧸ LinearMap.range f) = 0 := by rw [← Module.finrank_eq_rank, h3, Nat.cast_zero]
  have h5 : IsAddTorsion (C ⧸ LinearMap.range f) := fun x ↦ by
    obtain ⟨a, ha, hx⟩ := rank_eq_zero_iff.mp h4 x
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, ha, hx⟩
  have : AddGroup.FG (C ⧸ LinearMap.range f) := Module.Finite.iff_addGroup_fg.mp inferInstance
  exact AddCommGroup.finite_of_fg_isAddTorsion _ h5

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] [Fintype (components P.flip)] [DecidableEq (components P.flip)] in
lemma finrank_quotient_saturation : Module.finrank ℤ (M ⧸ saturation (P.rootSpan ℤ)) = Module.finrank ℤ (coradical P) := by
  have h1 := (LinearEquiv.ofInjective (coradicalToRadical P) (coradicalToRadical_injective P)).finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (coradicalToRadical P))
  have h3 := finite_coradicalToRadical P
  have h4 : Module.finrank ℤ ((M ⧸ saturation (P.rootSpan ℤ)) ⧸ LinearMap.range (coradicalToRadical P)) = 0 :=
    Module.finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.mpr fun x ↦
      ⟨Nat.card ((M ⧸ saturation (P.rootSpan ℤ)) ⧸ LinearMap.range (coradicalToRadical P)), by exact_mod_cast Nat.card_pos.ne', by
        rw [natCast_zsmul]
        exact card_nsmul_eq_zero'⟩)
  rw [h4, zero_add] at h2
  rw [← h2, ← h1]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma finrank_coComponents : Module.finrank ℤ (∀ s : components P.flip, Module.Dual ℤ ((subComponent s).rootSpan ℤ)) = semisimpleRank P := by
  have h1 := (LinearEquiv.ofInjective _ (componentsHom_injective P.flip)).finrank_eq
  rw [range_componentsHom] at h1
  rw [semisimpleRank_dual, semisimpleRank, ← h1, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  classical
  exact Finset.sum_congr rfl fun s _ ↦ (Module.Free.chooseBasis ℤ ((subComponent s).rootSpan ℤ)).toDualEquiv.finrank_eq.symm

instance moduleFree_quotient_saturation {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (B : Submodule ℤ A) :
    Module.Free ℤ (A ⧸ saturation B) :=
  have := isTorsionFree_quotient_saturation B
  Module.free_of_finite_type_torsion_free'

/-- XXI.7.1.7: every root datum has an isogeny to the product of a trivial root datum (the radical: its group `M` is the quotient of `M` by the
elements with a nonzero multiple generated by the roots) and of irreducible simply connected root data (one for each component of the
roots). -/
theorem exists_isogeny_to_product :
    ∃ f : RootPairing.Hom P (prodDatum (trivialDatum (M ⧸ saturation (P.rootSpan ℤ))) (piDatum fun s ↦ coComponentDatum P s)),
      IsIsogeny f := by
  classical
  let B := saturation (P.rootSpan ℤ)
  let g : Module.Dual ℤ (M ⧸ B) →ₗ[ℤ] M' := P.flip.toPerfPair.symm.toLinearMap ∘ₗ B.mkQ.dualMap
  have hg (x : M) (φ : Module.Dual ℤ (M ⧸ B)) : P.toLinearMap x (g φ) = φ (B.mkQ x) := by
    have h1 : P.flip.toPerfPair (g φ) = B.mkQ.dualMap φ := by
      change P.flip.toPerfPair (P.flip.toPerfPair.symm _) = _
      rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun h1 x
  let f : RootPairing.Hom P (prodDatum (trivialDatum (M ⧸ B)) (piDatum fun s ↦ coComponentDatum P s)) :=
    { weightMap := B.mkQ.prod (toCoComponentsHom P).weightMap
      coweightMap := g.coprod (toCoComponentsHom P).coweightMap
      indexEquiv := (toCoComponentsHom P).indexEquiv.trans (Equiv.emptySum Empty _).symm
      weight_coweight_transpose := LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ by
        change (prodDatum (trivialDatum (M ⧸ B)) (piDatum fun s ↦ coComponentDatum P s)).toLinearMap
          (B.mkQ x, (toCoComponentsHom P).weightMap x) y = P.toLinearMap x (g y.1 + (toCoComponentsHom P).coweightMap y.2)
        rw [prodDatum_toLinearMap, map_add, hg, hom_transpose]
        rfl
      root_weightMap := funext fun i ↦ by
        refine Prod.ext ?_ (RootPairing.Hom.root_weightMap_apply _ _ i (toCoComponentsHom P))
        exact (Submodule.Quotient.mk_eq_zero _).mpr (le_saturation _ (Submodule.subset_span ⟨i, rfl⟩))
      coroot_coweightMap := funext fun x ↦ by
        rcases x with x | x
        · exact x.elim
        · change g 0 + (toCoComponentsHom P).coweightMap ((piDatum fun s ↦ coComponentDatum P s).coroot x) = _
          rw [map_zero, zero_add, RootPairing.Hom.coroot_coweightMap_apply]
          rfl }
  have hinj : Function.Injective f.weightMap := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have h1 : B.mkQ x = 0 := congrArg Prod.fst hx
    have h2 : (toCoComponentsHom P).weightMap x = 0 := congrArg Prod.snd hx
    obtain ⟨n, hn, hnx⟩ : x ∈ saturation (P.rootSpan ℤ) := (Submodule.Quotient.mk_eq_zero _).mp h1
    have h3 : x ∈ coradical P := mem_coradical.mpr fun i ↦ by
      obtain ⟨j, rfl⟩ := (toCoComponentsHom P).indexEquiv.symm.surjective i
      rw [← RootPairing.Hom.coroot_coweightMap_apply, ← hom_transpose, h2, map_zero, LinearMap.zero_apply]
    exact (smul_eq_zero.mp (eq_zero_of_mem_coradical_of_mem_rootSpan P ((coradical P).smul_mem n h3) hnx)).resolve_left hn
  refine ⟨f, hinj, ?_⟩
  refine finite_quotient_of_finrank_eq hinj ?_
  rw [Module.finrank_prod, finrank_quotient_saturation, finrank_coComponents]
  exact (finrank_coradical P).symm

end SimplyConnected

end SGA.SGA3.ExposeXXI
