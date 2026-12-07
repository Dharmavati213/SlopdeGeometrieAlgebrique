/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import SGA.SGA3.ExposeXXI.RankTwo

/-!
# SGA 3, Exposé XXI, 6.1, 6.2, 6.7.1, 6.7.2 and 6.8: morphisms of root data

A morphism of root data is mathlib's `RootPairing.Hom P Q`: two transposed linear maps and a bijection of the indices.

* 6.1.1: `exists_hom`: SGA's definition gives the same morphisms.
* 6.1.2: `hom_injOn_rootSpan`, `map_rootSpan`, `weylGroupEquiv`. 6.1.3: `exists_base_map`, `isPositiveSystem_image_iff`. 6.1.4: `equivOfBijective`.
* 6.2.1–6.2.8: `IsIsogeny`, `isIsogeny_flip`, `semisimpleRank_eq`, `IsAdjoint`, `IsSimplyConnected`, `isIsogeny_of_semisimple`,
  `bijective_of_isAdjoint`, `isPrimitive_of_isAdjoint`.
* 6.7.1: `conj_mem_weylGroup`. 6.7.2: `existsUnique_mul_stabilizer`.
* 6.8.1–6.8.7: `PMorphism`.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M N ι₂ M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂] [AddCommGroup N₂]
  {P : RootDatum ι M N} {Q : RootDatum ι₂ M₂ N₂}

section Transfer

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {v : ι → A} {v₂ : ι₂ → B} (e : ι ≃ ι₂) (φ : A →ₗ[ℤ] B) (h : ∀ i, φ (v i) = v₂ (e i))
  (hφ : ∀ x ∈ Submodule.span ℤ (range v), φ x = 0 → x = 0)

include h hφ

lemma linearIndepOn_iff_of_equiv (s : Set ι) : LinearIndepOn ℤ v₂ (e '' s) ↔ LinearIndepOn ℤ v s := by
  have hcomp : v₂ ∘ e = φ ∘ v := funext fun i ↦ (h i).symm
  rw [← linearIndepOn_equiv, hcomp]
  constructor
  · exact fun hl ↦ LinearIndependent.of_comp φ hl
  · intro hl
    refine LinearIndependent.map hl (f := φ) ?_
    rw [disjoint_iff_inf_le]
    rintro x ⟨hx, hx'⟩
    refine hφ x (Submodule.span_mono ?_ hx) hx'
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩

lemma mem_closure_iff_of_equiv (s : Set ι) {x : A} (hx : x ∈ Submodule.span ℤ (range v)) :
    φ x ∈ AddSubmonoid.closure (v₂ '' (e '' s)) ↔ x ∈ AddSubmonoid.closure (v '' s) := by
  have e' : AddSubmonoid.closure (v₂ '' (e '' s)) = (AddSubmonoid.closure (v '' s)).map φ.toAddMonoidHom := by
    rw [AddMonoidHom.map_mclosure, image_image, image_image]
    congr 1
    exact image_congr fun i _ ↦ (h i).symm
  rw [e']
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hy' : y ∈ Submodule.span ℤ (range v) := by
      have hle : AddSubmonoid.closure (v '' s) ≤ (Submodule.span ℤ (range v)).toAddSubmonoid := by
        rw [AddSubmonoid.closure_le]
        exact (image_subset_range _ _).trans Submodule.subset_span
      exact hle hy
    have e₀ : y - x = 0 := hφ _ (sub_mem hy' hx) (by rw [map_sub, sub_eq_zero]; exact hyx)
    rwa [← sub_eq_zero.mp e₀]
  · exact fun hx ↦ ⟨x, hx, rfl⟩

end Transfer

section Weyl

variable [Finite ι] [Finite ι₂]

omit [Finite ι₂] in
lemma weylGroupToPerm_injective : Function.Injective P.weylGroupToPerm := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ weylGroup_faithful P w fun i ↦ ?_
  rw [P.weylGroup_apply_root, hw]
  rfl

omit [Finite ι] [Finite ι₂] in
lemma map_range_weylGroupToPerm (e : ι ≃ ι₂) (he : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j)) :
    P.weylGroupToPerm.range.map (e.permCongrHom : Equiv.Perm ι →* Equiv.Perm ι₂) = Q.weylGroupToPerm.range := by
  rw [P.range_weylGroupToPerm, Q.range_weylGroupToPerm, MonoidHom.map_closure]
  have h (i : ι) : e.permCongrHom (P.reflectionPerm i) = Q.reflectionPerm (e i) := Equiv.ext fun x ↦ by
    change e (P.reflectionPerm i (e.symm x)) = _
    rw [he, Equiv.apply_symm_apply]
  congr 1
  ext σ
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e i, (h i).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨e.symm j, rfl⟩, by
      refine (h _).trans ?_
      rw [Equiv.apply_symm_apply]⟩

/-- XXI.6.1.2 and 6.8.4: a bijection `e` of the roots with `e(s_α(β)) = s_{e(α)}(e(β))` gives an isomorphism of the Weyl groups. -/
noncomputable def weylGroupEquiv (e : ι ≃ ι₂) (he : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j)) : P.weylGroup ≃* Q.weylGroup :=
  (MonoidHom.ofInjective (weylGroupToPerm_injective (P := P))).trans
    ((e.permCongrHom.subgroupMap P.weylGroupToPerm.range).trans
      ((MulEquiv.subgroupCongr (map_range_weylGroupToPerm e he)).trans (MonoidHom.ofInjective (weylGroupToPerm_injective (P := Q))).symm))

/-- XXI.6.1.2 and 6.8.4: the isomorphism of the Weyl groups is compatible with the actions on the roots. -/
theorem weylGroupEquiv_apply (e : ι ≃ ι₂) (he : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j)) (w : P.weylGroup) (i : ι) :
    (weylGroupEquiv e he w).1.indexEquiv (e i) = e (w.1.indexEquiv i) := by
  have h : Q.weylGroupToPerm (weylGroupEquiv e he w) = e.permCongrHom (P.weylGroupToPerm w) := by
    have h' := (MonoidHom.ofInjective (weylGroupToPerm_injective (P := Q))).apply_symm_apply
      ((MulEquiv.subgroupCongr (map_range_weylGroupToPerm e he)) (e.permCongrHom.subgroupMap P.weylGroupToPerm.range
        (MonoidHom.ofInjective (weylGroupToPerm_injective (P := P)) w)))
    exact congrArg Subtype.val h'
  have h' := Equiv.congr_fun h (e i)
  change (weylGroupEquiv e he w).1.indexEquiv (e i) = e (w.1.indexEquiv (e.symm (e i))) at h'
  rwa [Equiv.symm_apply_apply] at h'

/-- XXI.6.1.2 and 6.8.4: the isomorphism of the Weyl groups maps `s_α` to `s_{e(α)}`. -/
theorem weylGroupEquiv_reflection (e : ι ≃ ι₂) (he : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j)) (i : ι) :
    (weylGroupEquiv e he ⟨_, P.reflection_mem_weylGroup i⟩).1 = RootPairing.Equiv.reflection Q (e i) := by
  refine congrArg Subtype.val (weylGroupToPerm_injective (P := Q) (a₂ := ⟨_, Q.reflection_mem_weylGroup (e i)⟩) (Equiv.ext fun j ↦ ?_))
  obtain ⟨j, rfl⟩ := e.surjective j
  exact (weylGroupEquiv_apply e he _ j).trans (he i j)

end Weyl

section Hom

omit [AddCommGroup N] [AddCommGroup N₂] in
lemma eq_of_toLinearMap_eq {N : Type*} [AddCommGroup N] {P : RootDatum ι M N} {n n' : N} (h : ∀ x, P.toLinearMap x n = P.toLinearMap x n') : n = n' :=
  P.flip.toPerfPair.injective (LinearMap.ext h)

variable (f : RootPairing.Hom P Q)

/-- The two maps of a morphism are transposed. -/
lemma hom_transpose (x : M) (n : N₂) : Q.toLinearMap (f.weightMap x) n = P.toLinearMap x (f.coweightMap n) :=
  LinearMap.congr_fun (LinearMap.congr_fun f.weight_coweight_transpose n) x

lemma hom_reflectionPerm (i j : ι) : f.indexEquiv (P.reflectionPerm i j) = Q.reflectionPerm (f.indexEquiv i) (f.indexEquiv j) := by
  refine Q.root.injective ?_
  rw [← RootPairing.Hom.root_weightMap_apply, P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul, Q.root_reflectionPerm,
    Q.reflection_apply_root, RootPairing.Hom.pairing, RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply]

/-- XXI.6.1.1: the transposed morphism, between the dual root data. -/
def homFlip : RootPairing.Hom Q.flip P.flip where
  weightMap := f.coweightMap
  coweightMap := f.weightMap
  indexEquiv := f.indexEquiv.symm
  weight_coweight_transpose := LinearMap.ext fun x ↦ LinearMap.ext fun n ↦ (hom_transpose f x n).symm
  root_weightMap := f.coroot_coweightMap
  coroot_coweightMap := f.root_weightMap

variable [Finite ι] [Finite ι₂]

omit [Finite ι] [Finite ι₂] in
/-- The map `f` preserves the forms `(p(x), y)`, if its transpose `g` gives a bijection of the coroots. -/
lemma rootForm_eq_of_transpose [Fintype ι] [Fintype ι₂] {f : M →ₗ[ℤ] M₂} {g : N₂ →ₗ[ℤ] N}
    (hfg : ∀ x n, Q.toLinearMap (f x) n = P.toLinearMap x (g n)) {e : ι ≃ ι₂} (he : ∀ i, g (Q.coroot (e i)) = P.coroot i) (x y : M) :
    Q.RootForm (f x) (f y) = P.RootForm x y := by
  rw [Q.rootForm_apply_apply, P.rootForm_apply_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (x : M) : Q.coroot' (e i) (f x) = P.coroot' i x := by
    change Q.toLinearMap (f x) (Q.coroot (e i)) = P.toLinearMap x (P.coroot i)
    rw [hfg, he]
  rw [h, h]

omit [Finite ι] in
/-- The pairing with a coroot, in terms of the form `(p(x), y)`. -/
lemma ell_mul_toLinearMap [Fintype ι] (i : ι) (y : M) :
    P.RootForm (P.root i) (P.root i) * P.toLinearMap y (P.coroot i) = 2 * P.RootForm (P.root i) y := by
  have e := congrArg (P.toLinearMap y) (ell_smul_coroot P i)
  rw [map_smul, map_nsmul, toLinearMap_p] at e
  simpa using e

/-- XXI.6.1.1 and 6.1.2, first part: let `f` be a linear map which gives a bijection of the roots, such that its transpose `g` gives a bijection of the
coroots. Then the transpose maps the coroot of `f(α)` to the coroot of `α`. So `f` is a morphism in the sense of mathlib. -/
theorem exists_hom {f : M →ₗ[ℤ] M₂} {g : N₂ →ₗ[ℤ] N} (hfg : ∀ x n, Q.toLinearMap (f x) n = P.toLinearMap x (g n)) (e e' : ι ≃ ι₂)
    (he : ∀ i, f (P.root i) = Q.root (e i)) (he' : ∀ i, g (Q.coroot (e' i)) = P.coroot i) :
    ∃ φ : RootPairing.Hom P Q, φ.weightMap = f ∧ φ.coweightMap = g ∧ φ.indexEquiv = e := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  have hform := rootForm_eq_of_transpose hfg he'
  have key (i : ι) : g (Q.coroot (e i)) = P.coroot i := by
    refine eq_of_toLinearMap_eq (P := P) fun y ↦ ?_
    have h₁ := ell_mul_toLinearMap (P := P) i y
    have h₂ := ell_mul_toLinearMap (P := Q) (e i) (f y)
    rw [← he, hform, hform, ← h₁, hfg] at h₂
    exact mul_left_cancel₀ (ell_root_pos P i).ne' h₂
  exact ⟨{ weightMap := f, coweightMap := g, indexEquiv := e,
           weight_coweight_transpose := LinearMap.ext fun n ↦ LinearMap.ext fun x ↦ hfg x n,
           root_weightMap := funext he,
           coroot_coweightMap := funext fun j ↦ by
            obtain ⟨i, rfl⟩ := e.surjective j
            change g (Q.coroot (e i)) = P.coroot (e.symm (e i))
            rw [key, Equiv.symm_apply_apply] }, rfl, rfl, rfl⟩

omit [Finite ι] [Finite ι₂] in
lemma hom_rootForm [Fintype ι] [Fintype ι₂] (x y : M) : Q.RootForm (f.weightMap x) (f.weightMap y) = P.RootForm x y :=
  rootForm_eq_of_transpose (hom_transpose f) (e := f.indexEquiv) (fun i ↦ by
    rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]) x y

/-- XXI.6.1.2: a morphism is injective on the group generated by the roots. -/
theorem hom_injOn_rootSpan (x : M) (hx : x ∈ P.rootSpan ℤ) (h : f.weightMap x = 0) : x = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  by_contra hne
  have hpos := rootForm_pos hx hne
  rw [← hom_rootForm f, h, map_zero] at hpos
  exact lt_irrefl _ hpos

omit [Finite ι] [Finite ι₂] in
/-- XXI.6.1.2: a morphism maps the group generated by the roots onto the group generated by the roots. With `hom_injOn_rootSpan` this is the isomorphism
`Γ₀(R') ≅ Γ₀(R)`. -/
theorem map_rootSpan : (P.rootSpan ℤ).map f.weightMap = Q.rootSpan ℤ := by
  rw [RootPairing.rootSpan, Submodule.map_span, ← range_comp, f.root_weightMap, f.indexEquiv.surjective.range_comp, RootPairing.rootSpan]

/-- XXI.6.1.2: the isomorphism `Γ₀(R') ≅ Γ₀(R)`. -/
noncomputable def rootSpanEquiv : P.rootSpan ℤ ≃ₗ[ℤ] Q.rootSpan ℤ :=
  LinearEquiv.ofBijective ((f.weightMap.domRestrict (P.rootSpan ℤ)).codRestrict (Q.rootSpan ℤ) fun x ↦ by
    rw [← map_rootSpan f]
    exact ⟨x.1, x.2, rfl⟩) ⟨by
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (hom_injOn_rootSpan f x.1 x.2 (congrArg Subtype.val hx)), fun y ↦ by
      obtain ⟨x, hx, hxy⟩ : (y : M₂) ∈ (P.rootSpan ℤ).map f.weightMap := (map_rootSpan f).ge y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- XXI.6.1.3: a morphism maps systems of simple roots to systems of simple roots, and every system of simple roots is obtained in this way from a unique
set of roots. -/
theorem exists_base_map (s : Set ι) : (∃ b : P.Base, (b.support : Set ι) = s) ↔ ∃ b : Q.Base, (b.support : Set ι₂) = f.indexEquiv '' s := by
  have hroot := linearIndepOn_iff_of_equiv f.indexEquiv f.weightMap (fun i ↦ RootPairing.Hom.root_weightMap_apply P Q i f) (hom_injOn_rootSpan f)
  have hcoroot := linearIndepOn_iff_of_equiv (homFlip f).indexEquiv (homFlip f).weightMap
    (fun i ↦ RootPairing.Hom.root_weightMap_apply Q.flip P.flip i (homFlip f)) (hom_injOn_rootSpan (homFlip f))
  have hmem := fun (s : Set ι) (x : M) ↦ mem_closure_iff_of_equiv f.indexEquiv f.weightMap (fun i ↦ RootPairing.Hom.root_weightMap_apply P Q i f)
    (hom_injOn_rootSpan f) s (x := x)
  have hcomem := fun (s : Set ι₂) (x : N₂) ↦ mem_closure_iff_of_equiv (homFlip f).indexEquiv (homFlip f).weightMap
    (fun i ↦ RootPairing.Hom.root_weightMap_apply Q.flip P.flip i (homFlip f)) (hom_injOn_rootSpan (homFlip f)) s (x := x)
  have hsymm : (homFlip f).indexEquiv '' (f.indexEquiv '' s) = s := by
    change f.indexEquiv.symm '' _ = s
    rw [← image_comp, Equiv.symm_comp_self, image_id]
  have hr (i : ι) : P.root i ∈ P.rootSpan ℤ := Submodule.subset_span ⟨i, rfl⟩
  have hcr (i : ι₂) : Q.coroot i ∈ Q.flip.rootSpan ℤ := Submodule.subset_span ⟨i, rfl⟩
  have e₁ (i : ι) : (P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' s)) ↔
      (Q.root (f.indexEquiv i) ∈ AddSubmonoid.closure (Q.root '' (f.indexEquiv '' s)) ∨
        -Q.root (f.indexEquiv i) ∈ AddSubmonoid.closure (Q.root '' (f.indexEquiv '' s))) := by
    rw [← hmem s _ (hr i), ← hmem s _ (neg_mem (hr i)), map_neg, RootPairing.Hom.root_weightMap_apply]
  have e₂ (i : ι) : (P.coroot i ∈ AddSubmonoid.closure (P.coroot '' s) ∨ -P.coroot i ∈ AddSubmonoid.closure (P.coroot '' s)) ↔
      (Q.coroot (f.indexEquiv i) ∈ AddSubmonoid.closure (Q.coroot '' (f.indexEquiv '' s)) ∨
        -Q.coroot (f.indexEquiv i) ∈ AddSubmonoid.closure (Q.coroot '' (f.indexEquiv '' s))) := by
    have h₁ := hcomem (f.indexEquiv '' s) _ (hcr (f.indexEquiv i))
    have h₂ := hcomem (f.indexEquiv '' s) _ (neg_mem (hcr (f.indexEquiv i)))
    rw [hsymm] at h₁ h₂
    have h₃ : (homFlip f).weightMap (Q.coroot (f.indexEquiv i)) = P.coroot i := by
      change f.coweightMap _ = _
      rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
    rw [map_neg, h₃] at h₂
    rw [h₃] at h₁
    exact or_congr h₁ h₂
  constructor
  · rintro ⟨b, rfl⟩
    have hfin : (f.indexEquiv '' (b.support : Set ι)).Finite := Set.toFinite _
    refine ⟨⟨hfin.toFinset, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, hfin.coe_toFinset⟩
    · rw [hfin.coe_toFinset]
      exact (hroot _).mpr b.linearIndepOn_root
    · rw [hfin.coe_toFinset]
      refine (hcoroot _).mp ?_
      rw [hsymm]
      exact b.linearIndepOn_coroot
    · obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
      rw [hfin.coe_toFinset]
      exact (e₁ i).mp (b.root_mem_or_neg_mem i)
    · obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
      rw [hfin.coe_toFinset]
      exact (e₂ i).mp (b.coroot_mem_or_neg_mem i)
  · rintro ⟨b, hb⟩
    have hfin : s.Finite := Set.toFinite _
    refine ⟨⟨hfin.toFinset, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, hfin.coe_toFinset⟩
    · rw [hfin.coe_toFinset]
      refine (hroot _).mp ?_
      rw [← hb]
      exact b.linearIndepOn_root
    · rw [hfin.coe_toFinset]
      have := (hcoroot (f.indexEquiv '' s)).mpr (hb ▸ b.linearIndepOn_coroot)
      rwa [hsymm] at this
    · rw [hfin.coe_toFinset]
      refine (e₁ i).mpr ?_
      rw [← hb]
      exact b.root_mem_or_neg_mem _
    · rw [hfin.coe_toFinset]
      refine (e₂ i).mpr ?_
      rw [← hb]
      exact b.coroot_mem_or_neg_mem _

/-- XXI.6.1.3: a morphism gives a bijection of the systems of positive roots. -/
theorem isPositiveSystem_image_iff (s : Set ι) : IsPositiveSystem Q (f.indexEquiv '' s) ↔ IsPositiveSystem P s := by
  have hmem (i : ι) : f.indexEquiv i ∈ f.indexEquiv '' s ↔ i ∈ s := f.indexEquiv.injective.mem_set_image
  have hneg (i : ι) : Q.reflectionPerm (f.indexEquiv i) (f.indexEquiv i) ∈ f.indexEquiv '' s ↔ P.reflectionPerm i i ∈ s := by
    rw [← hom_reflectionPerm, hmem]
  have hadd (i j k : ι) : Q.root (f.indexEquiv k) = Q.root (f.indexEquiv i) + Q.root (f.indexEquiv j) ↔ P.root k = P.root i + P.root j := by
    rw [← RootPairing.Hom.root_weightMap_apply, ← RootPairing.Hom.root_weightMap_apply, ← RootPairing.Hom.root_weightMap_apply, ← map_add]
    refine ⟨fun h ↦ ?_, congrArg _⟩
    refine sub_eq_zero.mp (hom_injOn_rootSpan f _ (sub_mem (Submodule.subset_span ⟨k, rfl⟩)
      (add_mem (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩))) ?_)
    rw [map_sub, h, sub_self]
  constructor
  · intro h
    refine ⟨fun {i} hi hn ↦ h.notMem_neg ((hmem i).mpr hi) ((hneg i).mpr hn), fun i ↦ ?_, fun i j k hi hj hk ↦ ?_⟩
    · exact (h.mem_or_neg_mem (f.indexEquiv i)).imp (hmem i).mp (hneg i).mp
    · exact (hmem k).mp (h.isClosedSet ((hmem i).mpr hi) ((hmem j).mpr hj) ((hadd i j k).mpr hk))
  · intro h
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩ hn
      exact h.notMem_neg hi ((hneg i).mp hn)
    · obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
      exact (h.mem_or_neg_mem i).imp (hmem i).mpr (hneg i).mpr
    · rintro _ _ k ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hk
      obtain ⟨k, rfl⟩ := f.indexEquiv.surjective k
      exact (hmem k).mpr (h.isClosedSet hi hj ((hadd i j k).mp hk))

omit [Finite ι] [Finite ι₂] in
lemma coweightMap_injective (h : Function.Surjective f.weightMap) : Function.Injective f.coweightMap := fun n n' e ↦
  eq_of_toLinearMap_eq (P := Q) fun x ↦ by
    obtain ⟨x, rfl⟩ := h x
    rw [hom_transpose, hom_transpose, e]

omit [Finite ι] [Finite ι₂] in
lemma coweightMap_bijective (h : Function.Bijective f.weightMap) : Function.Bijective f.coweightMap := by
  refine ⟨coweightMap_injective f h.2, fun n ↦ ?_⟩
  let g : M₂ →ₗ[ℤ] ℤ := (P.flip.toPerfPair n).comp (LinearEquiv.ofBijective f.weightMap h).symm.toLinearMap
  refine ⟨Q.flip.toPerfPair.symm g, eq_of_toLinearMap_eq (P := P) fun x ↦ ?_⟩
  rw [← hom_transpose]
  have e : Q.flip.toPerfPair (Q.flip.toPerfPair.symm g) (f.weightMap x) = g (f.weightMap x) := by rw [LinearEquiv.apply_symm_apply]
  refine e.trans ?_
  change P.flip.toPerfPair n ((LinearEquiv.ofBijective f.weightMap h).symm (f.weightMap x)) = _
  rw [show f.weightMap x = LinearEquiv.ofBijective f.weightMap h x from rfl, LinearEquiv.symm_apply_apply]
  rfl

/-- XXI.6.1.4: a morphism which is bijective on `M` is an isomorphism. -/
noncomputable def equivOfBijective (h : Function.Bijective f.weightMap) : RootPairing.Equiv P Q where
  toHom := f
  bijective_weightMap := h
  bijective_coweightMap := coweightMap_bijective f h

end Hom

section Isogeny

variable (f : RootPairing.Hom P Q)

/-- XXI.6.2.1: a morphism is an isogeny if it is injective on `M` and has a finite cokernel. -/
structure IsIsogeny : Prop where
  injective : Function.Injective f.weightMap
  finite : Finite (M₂ ⧸ LinearMap.range f.weightMap)

/-- The cokernel is finite if and only if some positive multiple of every element is in the image. -/
lemma finite_quotient_iff {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (B : Submodule ℤ A) : Finite (A ⧸ B) ↔ ∃ n : ℤ, n ≠ 0 ∧ ∀ x : A, n • x ∈ B := by
  constructor
  · intro h
    refine ⟨Nat.card (A ⧸ B), by exact_mod_cast Nat.card_pos.ne', fun x ↦ ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul]
    exact card_nsmul_eq_zero'
  · rintro ⟨n, hn, h⟩
    have h' : IsAddTorsion (A ⧸ B) := fun y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B y
      rw [isOfFinAddOrder_iff_zsmul_eq_zero]
      exact ⟨n, hn, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact h x⟩
    have : AddGroup.FG (A ⧸ B) := Module.Finite.iff_addGroup_fg.mp inferInstance
    exact AddCommGroup.finite_of_fg_isAddTorsion _ h'

variable [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ M₂] [Module.Finite ℤ N₂]

omit [Module.Finite ℤ M] [Module.Finite ℤ N₂] in
/-- XXI.6.2.1: the transpose of an isogeny is an isogeny. -/
theorem isIsogeny_flip (h : IsIsogeny f) : IsIsogeny (homFlip f) := by
  obtain ⟨n, hn, hn'⟩ := (finite_quotient_iff _).mp h.finite
  have htf (y : M₂) (m : N₂) (k : ℤ) (hk : k ≠ 0) (e : k * Q.toLinearMap y m = 0) : Q.toLinearMap y m = 0 := (mul_eq_zero.mp e).resolve_left hk
  refine ⟨(injective_iff_map_eq_zero _).mpr fun m hm ↦ eq_of_toLinearMap_eq (P := Q) fun y ↦ ?_, (finite_quotient_iff _).mpr ⟨n, hn, fun m ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hn' y
    rw [map_zero]
    refine htf y m n hn ?_
    have e : Q.toLinearMap (n • y) m = 0 := by
      rw [← hx, hom_transpose, show f.coweightMap m = 0 from hm, map_zero]
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  · -- the linear form `y ↦ (f⁻¹(n y), m)`
    choose φ hφ using hn'
    let g : M₂ →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap
      { toFun := fun y ↦ P.toLinearMap (φ y) m
        map_zero' := by
          have : φ 0 = 0 := h.injective (by rw [hφ, smul_zero, map_zero])
          rw [this, map_zero, LinearMap.zero_apply]
        map_add' := fun y z ↦ by
          have : φ (y + z) = φ y + φ z := h.injective (by rw [hφ, map_add, hφ, hφ, smul_add])
          rw [this, map_add, LinearMap.add_apply] }
    refine ⟨Q.flip.toPerfPair.symm g, eq_of_toLinearMap_eq (P := P) fun x ↦ ?_⟩
    change P.toLinearMap x (f.coweightMap _) = _
    rw [← hom_transpose]
    have e : Q.flip.toPerfPair (Q.flip.toPerfPair.symm g) (f.weightMap x) = g (f.weightMap x) := by rw [LinearEquiv.apply_symm_apply]
    refine e.trans ?_
    have hφx : φ (f.weightMap x) = n • x := h.injective (by rw [hφ, map_smul])
    change P.toLinearMap (φ (f.weightMap x)) m = _
    rw [hφx, map_smul, LinearMap.smul_apply, map_smul]

include f in
omit [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ M₂] [Module.Finite ℤ N₂] in
/-- XXI.6.2.4: a morphism preserves the semisimple rank. -/
theorem semisimpleRank_eq [Finite ι] [Finite ι₂] : semisimpleRank P = semisimpleRank Q := (rootSpanEquiv f).finrank_eq

omit [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ N₂] in
/-- XXI.6.2.4: an isogeny preserves the reductive rank. -/
theorem reductiveRank_eq (h : IsIsogeny f) : reductiveRank P = reductiveRank Q := by
  have e : Module.finrank ℤ M = Module.finrank ℤ (LinearMap.range f.weightMap) :=
    (LinearEquiv.ofInjective f.weightMap h.injective).finrank_eq
  have := h.finite
  have e' := Submodule.finrank_quotient_add_finrank (LinearMap.range f.weightMap)
  have h0 : Module.finrank ℤ (M₂ ⧸ LinearMap.range f.weightMap) = 0 := by
    refine Module.finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.mpr fun x ↦ ?_)
    exact ⟨Nat.card (M₂ ⧸ LinearMap.range f.weightMap), by exact_mod_cast Nat.card_pos.ne', by
      rw [natCast_zsmul]
      exact card_nsmul_eq_zero'⟩
  rw [reductiveRank, reductiveRank, e, ← e', h0, zero_add]

variable (P) in
/-- XXI.6.2.6: a root datum is adjoint if `M` is generated by the roots. -/
def IsAdjoint : Prop := P.rootSpan ℤ = ⊤

variable (P) in
/-- XXI.6.2.6: a root datum is simply connected if `M^*` is generated by the coroots. -/
def IsSimplyConnected : Prop := P.corootSpan ℤ = ⊤

variable (P) in
/-- XXI.1.1.6: a root datum is semisimple if the group generated by the roots has finite index in `M`. -/
def IsSemisimple : Prop := ∃ n : ℤ, n ≠ 0 ∧ ∀ x : M, n • x ∈ P.rootSpan ℤ

omit [Module.Finite ℤ M] [Module.Finite ℤ N] in
/-- XXI.6.2.6: a root datum is adjoint if and only if the dual root datum is simply connected. -/
theorem isAdjoint_iff_flip : IsAdjoint P ↔ IsSimplyConnected P.flip := Iff.rfl

omit [Module.Finite ℤ M] [Module.Finite ℤ N] in
/-- XXI.6.2.6: an adjoint root datum is semisimple. -/
theorem IsAdjoint.isSemisimple (h : IsAdjoint P) : IsSemisimple P := ⟨1, one_ne_zero, fun x ↦ by
  rw [show P.rootSpan ℤ = ⊤ from h]
  trivial⟩

omit [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ N₂] in
/-- XXI.6.2.5: a morphism of semisimple root data is an isogeny. -/
theorem isIsogeny_of_semisimple [Finite ι] [Finite ι₂] [Module.IsTorsionFree ℤ M] (hP : IsSemisimple P) (hQ : IsSemisimple Q) : IsIsogeny f := by
  obtain ⟨n, hn, hn'⟩ := hP
  obtain ⟨m, hm, hm'⟩ := hQ
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, (finite_quotient_iff _).mpr ⟨m, hm, fun y ↦ ?_⟩⟩
  · have := hom_injOn_rootSpan f _ (hn' x) (by rw [map_smul, hx, smul_zero])
    exact (smul_eq_zero.mp this).resolve_left hn
  · have := hm' y
    rw [← map_rootSpan f] at this
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx⟩

omit [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ M₂] [Module.Finite ℤ N₂] in
/-- XXI.6.2.7: an isogeny to an adjoint root datum is an isomorphism (the converse uses the root datum induced on `Γ₀(R)`, 6.5). -/
theorem bijective_of_isAdjoint (h : IsIsogeny f) (hQ : IsAdjoint Q) : Function.Bijective f.weightMap := by
  refine ⟨h.injective, fun y ↦ ?_⟩
  have hy : y ∈ Q.rootSpan ℤ := by
    rw [show Q.rootSpan ℤ = ⊤ from hQ]
    trivial
  rw [← map_rootSpan f] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact ⟨x, hx⟩

omit [Module.Finite ℤ M] [Module.Finite ℤ N₂] in
/-- XXI.6.2.7, simply connected case: an isogeny from a simply connected root datum is an isomorphism on the dual groups. -/
theorem bijective_of_isSimplyConnected (h : IsIsogeny f) (hP : IsSimplyConnected P) :
    Function.Bijective f.coweightMap :=
  bijective_of_isAdjoint (homFlip f) (isIsogeny_flip f h) hP

omit [Module.Finite ℤ M] [Module.Finite ℤ N] in
/-- XXI.6.2.8: the roots of a reduced adjoint root datum are indivisible elements of `M`. -/
theorem isPrimitive_of_isAdjoint [Finite ι] [P.IsReduced] (b : P.Base) (hP : IsAdjoint P) (i : ι) {n : ℤ} {x : M} (h : P.root i = n • x) : IsUnit n := by
  obtain ⟨w, -, j, hj, rfl⟩ := exists_mem_support b i
  rw [RootPairing.Equiv.root_indexEquiv_eq_smul] at h
  have h' : P.root j = n • (w⁻¹ • x) := by
    rw [← smul_comm, ← h, inv_smul_smul]
  have hx : w⁻¹ • x ∈ P.rootSpan ℤ := by
    rw [show P.rootSpan ℤ = ⊤ from hP]
    trivial
  have e : P.rootSpanMem ℤ j = n • (⟨_, hx⟩ : P.rootSpan ℤ) := Subtype.ext h'
  have e' := coeff_self b ⟨j, hj⟩
  rw [coeff, e, map_smul, Finsupp.smul_apply, smul_eq_mul] at e'
  exact IsUnit.of_mul_eq_one _ e'

end Isogeny

section Automorphisms

variable [Finite ι] [P.IsReduced] (b : P.Base)

omit [Finite ι] [P.IsReduced] in
/-- XXI.6.7.1: the Weyl group is an invariant subgroup of the group of automorphisms. See also `reflection_indexEquiv`. -/
theorem conj_mem_weylGroup (u : P.Aut) {w : P.Aut} (hw : w ∈ P.weylGroup) : u * w * u⁻¹ ∈ P.weylGroup := by
  have hle : P.weylGroup ≤ P.weylGroup.comap (MulAut.conj u).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    change u * RootPairing.Equiv.reflection P i * u⁻¹ ∈ P.weylGroup
    rw [← reflection_indexEquiv]
    exact P.reflection_mem_weylGroup _
  exact hle hw

/-- XXI.6.7.2: every automorphism of a reduced root datum is, in a unique way, the product of an element of the Weyl group and of an automorphism that
maps `Δ` to `Δ`. Together with 6.7.1 this is the semidirect product of the text. -/
theorem existsUnique_mul_stabilizer (u : P.Aut) : ∃! w : P.Aut, w ∈ P.weylGroup ∧ (b.map (w⁻¹ * u)).support = b.support := by
  have hiff (w : P.Aut) : (b.map (w⁻¹ * u)).support = b.support ↔ (b.map w).support = (b.map u).support := by
    classical
    rw [RootPairing.Base.support_map_eq, RootPairing.Base.support_map_eq, RootPairing.Base.support_map_eq]
    have e : ((w⁻¹ * u).indexEquiv : ι → ι) = w⁻¹.indexEquiv ∘ u.indexEquiv := rfl
    have e₁ : (w⁻¹.indexEquiv : ι → ι) ∘ w.indexEquiv = id := funext fun i ↦ by
      change (w⁻¹ * w).indexEquiv i = i
      rw [inv_mul_cancel]
      rfl
    have e₂ : (w.indexEquiv : ι → ι) ∘ w⁻¹.indexEquiv = id := funext fun i ↦ by
      change (w * w⁻¹).indexEquiv i = i
      rw [mul_inv_cancel]
      rfl
    rw [e, ← Finset.image_image]
    constructor
    · intro h
      conv_lhs => rw [← h]
      rw [Finset.image_image, e₂, Finset.image_id]
    · intro h
      rw [← h, Finset.image_image, e₁, Finset.image_id]
  simp only [hiff]
  exact existsUnique_weylGroup_map_eq b (b.map u)

end Automorphisms

section Simple

variable [Finite ι] [P.IsReduced] (b : P.Base)

/-- A root `α` is simple if and only if its reflection maps the positive roots different from `α` to positive roots. -/
lemma mem_support_iff_reflectionPerm (j : ι) :
    j ∈ b.support ↔ ∀ i ∈ positive b, i ≠ j → P.reflectionPerm j i ∈ positive b := by
  refine ⟨fun h i hi hij ↦ (reflection_mem_positive b hi h hij).1, fun h ↦ ?_⟩
  by_contra hns
  refine reflection_ne_one j (eq_one_of_support_subset b (P.reflection_mem_weylGroup j) fun i hi ↦ ?_)
  exact h i (RootPairing.Base.isPos_of_mem_support hi) fun e ↦ hns (e ▸ hi)

end Simple

section PMorphism

variable (p : ℕ)

variable (P Q) in
/-- XXI.6.8.1: a `p`-morphism from the root datum `P` to the root datum `Q`: a linear map `f`, with its transpose, a bijection `u` from the roots of `Q` to
the roots of `P`, and numbers `q(α) = p^n`, such that `f(u(α)) = q(α) α` and `ᵗf(α^*) = q(α) u(α)^*`. -/
structure PMorphism where
  /-- The linear map `f`. -/
  weightMap : M →ₗ[ℤ] M₂
  /-- The transpose of `f`. -/
  coweightMap : N₂ →ₗ[ℤ] N
  /-- The bijection `u` of the roots. -/
  indexEquiv : ι₂ ≃ ι
  /-- The exponent `n` of the root exponent `q(α) = p^n`. -/
  exponent : ι₂ → ℕ
  transpose (x : M) (n : N₂) : Q.toLinearMap (weightMap x) n = P.toLinearMap x (coweightMap n)
  weightMap_root (i : ι₂) : weightMap (P.root (indexEquiv i)) = p ^ exponent i • Q.root i
  coweightMap_coroot (i : ι₂) : coweightMap (Q.coroot i) = p ^ exponent i • P.coroot (indexEquiv i)

namespace PMorphism

variable {p}

/-- XXI.6.8.5: the root exponents `q(α)`. -/
def q (f : PMorphism P Q p) (i : ι₂) : ℕ := p ^ f.exponent i

lemma q_pos (f : PMorphism P Q p) (hp : 0 < p) (i : ι₂) : 0 < f.q i := pow_pos hp _

/-- XXI.6.8.2: a `1`-morphism is a morphism. -/
def toHom (f : PMorphism P Q 1) : RootPairing.Hom P Q where
  weightMap := f.weightMap
  coweightMap := f.coweightMap
  indexEquiv := f.indexEquiv.symm
  weight_coweight_transpose := LinearMap.ext fun n ↦ LinearMap.ext fun x ↦ f.transpose x n
  root_weightMap := funext fun i ↦ by
    obtain ⟨j, rfl⟩ := f.indexEquiv.surjective i
    change f.weightMap (P.root (f.indexEquiv j)) = Q.root (f.indexEquiv.symm (f.indexEquiv j))
    rw [f.weightMap_root, one_pow, one_smul, Equiv.symm_apply_apply]
  coroot_coweightMap := funext fun i ↦ by
    change f.coweightMap (Q.coroot i) = P.coroot (f.indexEquiv i)
    rw [f.coweightMap_coroot, one_pow, one_smul]

/-- XXI.6.8.2: a morphism is a `p`-morphism for every `p`, with root exponents `1`. -/
def ofHom (f : RootPairing.Hom P Q) (p : ℕ) : PMorphism P Q p where
  weightMap := f.weightMap
  coweightMap := f.coweightMap
  indexEquiv := f.indexEquiv.symm
  exponent _ := 0
  transpose := hom_transpose f
  weightMap_root i := by rw [RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply, pow_zero, one_smul]
  coweightMap_coroot i := by rw [RootPairing.Hom.coroot_coweightMap_apply, pow_zero, one_smul]

/-- XXI.6.8.3: the transpose of a `p`-morphism. -/
def flip (f : PMorphism P Q p) : PMorphism Q.flip P.flip p where
  weightMap := f.coweightMap
  coweightMap := f.weightMap
  indexEquiv := f.indexEquiv.symm
  exponent i := f.exponent (f.indexEquiv.symm i)
  transpose n x := (f.transpose x n).symm
  weightMap_root i := by
    obtain ⟨j, rfl⟩ := f.indexEquiv.surjective i
    rw [Equiv.symm_apply_apply]
    exact f.coweightMap_coroot j
  coweightMap_coroot i := by
    obtain ⟨j, rfl⟩ := f.indexEquiv.surjective i
    rw [Equiv.symm_apply_apply]
    exact f.weightMap_root j

variable (P) in
/-- XXI.6.8.6: multiplication by `p^n` is a `p`-morphism. -/
def powMul (p n : ℕ) : PMorphism P P p where
  weightMap := p ^ n • LinearMap.id
  coweightMap := p ^ n • LinearMap.id
  indexEquiv := Equiv.refl ι
  exponent _ := n
  transpose x m := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, map_nsmul, map_nsmul, LinearMap.smul_apply]
  weightMap_root _ := rfl
  coweightMap_coroot _ := rfl

variable (f : PMorphism P Q p)

/-- XXI.6.8.1, footnote 29: `q(α) (u(α)^*, u(β)) = q(β) (α^*, β)`. -/
theorem q_mul_pairing (i j : ι₂) : f.q i * P.pairing (f.indexEquiv j) (f.indexEquiv i) = f.q j * Q.pairing j i := by
  have h := f.transpose (P.root (f.indexEquiv j)) (Q.coroot i)
  rw [f.weightMap_root, f.coweightMap_coroot, map_nsmul, map_nsmul, LinearMap.smul_apply] at h
  have h' : f.q j • Q.pairing j i = f.q i • P.pairing (f.indexEquiv j) (f.indexEquiv i) := h
  rw [nsmul_eq_mul, nsmul_eq_mul] at h'
  exact h'.symm

omit [AddCommGroup M] [AddCommGroup N] in
/-- Two roots of a reduced root datum with positive multiples which are equal are equal, and so are the factors. -/
lemma eq_of_nsmul_root_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N} [P.IsReduced] {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    {i j : ι} (h : a • P.root i = c • P.root j) : i = j ∧ a = c := by
  have hdep : ¬ LinearIndependent ℤ ![P.root i, P.root j] := by
    rw [LinearIndependent.pair_iff]
    intro hl
    have := (hl a (-c) (by rw [natCast_zsmul, neg_smul, natCast_zsmul, h, add_neg_cancel])).1
    omega
  rcases RootPairing.IsReduced.eq_or_eq_neg i j hdep with e | e
  · refine ⟨P.root.injective e, ?_⟩
    rw [e] at h
    have : ((a : ℤ) - c) • P.root j = 0 := by rw [sub_smul, natCast_zsmul, natCast_zsmul, h, sub_self]
    have := eq_zero_of_zsmul_root j this
    omega
  · rw [e, smul_neg] at h
    have : ((a : ℤ) + c) • P.root j = 0 := by rw [add_smul, natCast_zsmul, natCast_zsmul, ← h, add_neg_cancel]
    have := eq_zero_of_zsmul_root j this
    omega

variable [Q.IsReduced] (hp : 0 < p)

include hp in
/-- XXI.6.8.4: `u(s_α(β)) = s_{u(α)}(u(β))` and `q(s_α(β)) = q(β)`. -/
theorem indexEquiv_reflectionPerm (i j : ι₂) :
    f.indexEquiv (Q.reflectionPerm i j) = P.reflectionPerm (f.indexEquiv i) (f.indexEquiv j) ∧ f.q (Q.reflectionPerm i j) = f.q j := by
  obtain ⟨k, hk⟩ := f.indexEquiv.surjective (P.reflectionPerm (f.indexEquiv i) (f.indexEquiv j))
  have h₁ : f.q k • Q.root k = f.q j • Q.root (Q.reflectionPerm i j) := by
    have e : f.weightMap (P.root (f.indexEquiv k)) = f.weightMap (P.root (P.reflectionPerm (f.indexEquiv i) (f.indexEquiv j))) := by rw [hk]
    rw [f.weightMap_root, P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul, f.weightMap_root, f.weightMap_root] at e
    refine e.trans ?_
    have e' := f.q_mul_pairing i j
    rw [Q.root_reflectionPerm, Q.reflection_apply_root, smul_sub]
    change f.q j • Q.root j - P.pairing (f.indexEquiv j) (f.indexEquiv i) • f.q i • Q.root i = _
    rw [← natCast_zsmul (Q.root i), smul_smul, mul_comm, e', mul_smul, natCast_zsmul]
  obtain ⟨rfl, h₂⟩ := eq_of_nsmul_root_eq (f.q_pos hp _) (f.q_pos hp _) h₁
  exact ⟨hk, h₂⟩

variable [Finite ι] [Finite ι₂]

/-- XXI.6.8.4: a `p`-morphism gives an isomorphism of the Weyl groups, with `s_α ↦ s_{u(α)}`; see `weylGroupEquiv_apply` and
`weylGroupEquiv_reflection`. -/
noncomputable def weylGroupIso : Q.weylGroup ≃* P.weylGroup := weylGroupEquiv f.indexEquiv fun i j ↦ (f.indexEquiv_reflectionPerm hp i j).1

include hp in
omit [Finite ι] [Finite ι₂] in
/-- XXI.6.8.4: the root exponents are constant on the orbits of the Weyl group. -/
theorem q_indexEquiv (w : Q.weylGroup) (i : ι₂) : f.q (w.1.indexEquiv i) = f.q i := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction generalizing i with
  | mem j => exact (f.indexEquiv_reflectionPerm hp j i).2
  | one => rfl
  | mul x y _ _ hx hy => exact (hx (y.indexEquiv i)).trans (hy i)

variable [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]

include hp in
lemma isPositiveSystem_image {s : Set ι₂} (hs : IsPositiveSystem Q s) (b : Q.Base) : IsPositiveSystem P (f.indexEquiv '' s) := by
  obtain ⟨b'⟩ := nonempty_base (P := P)
  have hmem (i : ι₂) : f.indexEquiv i ∈ f.indexEquiv '' s ↔ i ∈ s := f.indexEquiv.injective.mem_set_image
  have hneg (i : ι₂) : P.reflectionPerm (f.indexEquiv i) (f.indexEquiv i) ∈ f.indexEquiv '' s ↔ Q.reflectionPerm i i ∈ s := by
    rw [← (f.indexEquiv_reflectionPerm hp i i).1, hmem]
  obtain ⟨h₁, h₂, h₃⟩ := (isPositiveSystem_iff b s).mp hs
  refine (isPositiveSystem_iff b' _).mpr ⟨?_, fun i ↦ ?_, fun k n hn hk ↦ ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ hn
    exact h₁ i hi ((hneg i).mp hn)
  · obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
    exact (h₂ i).imp (hmem i).mpr (hneg i).mpr
  · obtain ⟨k, rfl⟩ := f.indexEquiv.surjective k
    refine (hmem k).mpr (h₃ k (n * f.q k) (mul_pos hn (f.q_pos hp k)) ?_)
    have hle : AddSubmonoid.closure (P.root '' (f.indexEquiv '' s)) ≤ (AddSubmonoid.closure (Q.root '' s)).comap f.weightMap.toAddMonoidHom := by
      rw [AddSubmonoid.closure_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      change f.weightMap (P.root (f.indexEquiv i)) ∈ AddSubmonoid.closure (Q.root '' s)
      rw [f.weightMap_root]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_image_of_mem Q.root hi)) _
    have := hle hk
    change f.weightMap (n • P.root (f.indexEquiv k)) ∈ AddSubmonoid.closure (Q.root '' s) at this
    rwa [map_nsmul, f.weightMap_root, smul_smul] at this

include hp in
/-- XXI.6.8.7: the bijection `u` maps the positive roots of a system of simple roots to the positive roots of a system of simple roots, and the simple
roots to the simple roots. Every system of simple roots of `P` is obtained, because the transpose is also a `p`-morphism. -/
theorem exists_base_image (b : Q.Base) : ∃ b' : P.Base, positive b' = f.indexEquiv '' positive b ∧ (b'.support : Set ι) = f.indexEquiv '' b.support := by
  obtain ⟨b', hb'⟩ := exists_base_positive_eq (f.isPositiveSystem_image hp (isPositiveSystem_positive b) b)
  refine ⟨b', hb', ?_⟩
  have hpos (i : ι₂) : f.indexEquiv i ∈ positive b' ↔ i ∈ positive b := by
    rw [hb']
    exact f.indexEquiv.injective.mem_set_image
  ext j
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective j
  rw [f.indexEquiv.injective.mem_set_image, Finset.mem_coe, Finset.mem_coe]
  rw [mem_support_iff_reflectionPerm b', mem_support_iff_reflectionPerm b]
  constructor
  · intro h k hk hki
    have := h _ ((hpos k).mpr hk) fun e ↦ hki (f.indexEquiv.injective e)
    rwa [← (f.indexEquiv_reflectionPerm hp i k).1, hpos] at this
  · intro h k hk hki
    obtain ⟨k, rfl⟩ := f.indexEquiv.surjective k
    rw [← (f.indexEquiv_reflectionPerm hp i k).1, hpos]
    exact h k ((hpos k).mp hk) fun e ↦ hki (e ▸ rfl)

end PMorphism

end PMorphism

end SGA.SGA3.ExposeXXI
