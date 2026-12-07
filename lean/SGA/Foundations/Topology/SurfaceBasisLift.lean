/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceNielsen
import SGA.Foundations.Topology.SurfaceSphere

/-!
# Homomorphisms out of a group with a surface basis

Let `ρ : Γ → F` be an injective homomorphism whose image is spanned by a free family `base`, and
let the images of `hs`, `cs` (lists in `Γ`) be a surface basis relative to `base`
(`Nielsen.IsSurfaceBasis`). Then `Γ` is presented by the handles `hs` and the boundary elements `cs`
with the single relation `∏ [aᵢ, bᵢ] ∏ cⱼ = 1`: homomorphisms from `Γ` to a group are the same as
lists in that group satisfying the relation (`Nielsen.IsSurfaceBasis.exists_hom`,
`Nielsen.IsSurfaceBasis.hom_ext`).

Also: the first generators of `⟨x₀, …, xₙ | x₀ ⋯ xₙ⟩` are a free basis
(`FreeGroup.bijective_lift_castSucc`).

## References

* [W. S. Massey, *Algebraic Topology: An Introduction*, Chapter 1][massey1967]
-/

open Function

namespace FreeGroup

/-- The first generators of `⟨x₀, …, xₙ | x₀ ⋯ xₙ⟩` are a free basis. -/
theorem bijective_lift_castSucc {G : Type*} [Group G] {n : ℕ} {τ : Fin (n + 1) → G}
    {h : ∀ r ∈ ({prodRelator (n + 1)} : Set (FreeGroup (Fin (n + 1)))), lift τ r = 1}
    (hb : Bijective (PresentedGroup.toGroup h)) :
    Bijective (lift (fun i : Fin n ↦ τ i.castSucc)) := by
  have hprod : (List.ofFn τ).prod = 1 := by
    rw [← lift_prodRelator]
    exact h _ rfl
  have hlast : τ (Fin.last n) = ((List.ofFn fun i : Fin n ↦ τ i.castSucc).prod)⁻¹ := by
    rw [List.ofFn_succ', List.prod_concat] at hprod
    exact eq_inv_of_mul_eq_one_right hprod
  constructor
  · -- injectivity
    let v : Fin (n + 1) → FreeGroup (Fin n) := Fin.snocProdInv FreeGroup.of
    have hv : ∀ r ∈ ({prodRelator (n + 1)} : Set (FreeGroup (Fin (n + 1)))), lift v r = 1 := by
      rintro r rfl
      rw [lift_prodRelator]
      exact Fin.prod_ofFn_snocProdInv _
    have key : (PresentedGroup.toGroup hv).comp (((MulEquiv.ofBijective _ hb).symm.toMonoidHom).comp
        (lift (fun i : Fin n ↦ τ i.castSucc))) = MonoidHom.id _ := by
      ext i
      have h1 : (MulEquiv.ofBijective _ hb).symm (τ i.castSucc) = PresentedGroup.of i.castSucc := by
        rw [MulEquiv.symm_apply_eq]
        exact (PresentedGroup.toGroup.of h).symm
      simp only [MonoidHom.comp_apply, lift_apply_of, MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
      rw [h1]
      refine (PresentedGroup.toGroup.of hv).trans ?_
      simp [v, Fin.snocProdInv]
    intro a b hab
    have ha := DFunLike.congr_fun key a
    have hb' := DFunLike.congr_fun key b
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at ha hb'
    rw [← ha, ← hb', hab]
  · -- surjectivity
    have hsub : (lift τ).range ≤ (lift (fun i : Fin n ↦ τ i.castSucc)).range := by
      refine range_lift_le ?_
      rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | cast i => exact ⟨of i, lift_apply_of⟩
      | last =>
        rw [SetLike.mem_coe, hlast]
        refine Subgroup.inv_mem _ (Subgroup.list_prod_mem _ fun a ha ↦ ?_)
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact ⟨of i, lift_apply_of⟩
    intro y
    obtain ⟨x, rfl⟩ := hb.2 y
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact hsub ⟨x, rfl⟩

end FreeGroup

namespace Nielsen

variable {Γ F G : Type*} [Group Γ] [Group F] [Group G]

/-- A list that spans `Γ` and is sent to a free list by an injective homomorphism is a free basis:
homomorphisms can be prescribed on it. -/
theorem exists_hom_of_isFreeList {ρ : Γ →* F} (hρ : Injective ρ) {l : List Γ}
    (hl : IsFreeList (l.map ρ)) (hspan : spanOf (l.map ρ) = ρ.range) (l' : List G)
    (hlen : l'.length = l.length) : ∃ f : Γ →* G, l.map f = l' := by
  let e : FreeGroup (Fin l.length) →* Γ := FreeGroup.lift l.get
  have hnd : (l.map ρ).Nodup := hl.1
  let i : Fin l.length → {a | a ∈ l.map ρ} := fun k ↦
    ⟨ρ (l.get k), List.mem_map_of_mem (List.get_mem _ _)⟩
  have hi : Injective i := by
    intro a b hab
    have h1 : ρ (l.get a) = ρ (l.get b) := congrArg Subtype.val hab
    exact List.nodup_iff_injective_get.mp (List.Nodup.of_map _ hnd) (hρ h1)
  have he : Bijective e := by
    constructor
    · have h1 : ρ.comp e = (FreeGroup.lift ((↑) : {a | a ∈ l.map ρ} → F)).comp (FreeGroup.map i) := by
        ext k
        simp [e, i]
      have h2 : Injective (ρ.comp e) := by
        rw [h1]
        exact hl.2.comp (FreeGroup.map_injective hi)
      exact Injective.of_comp h2
    · intro y
      have h1 : spanOf (l.map ρ) ≤ (ρ.comp e).range := by
        rw [spanOf_le]
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
        exact ⟨FreeGroup.of k, by simp [e]⟩
      rw [hspan] at h1
      obtain ⟨x, hx⟩ := h1 ⟨y, rfl⟩
      exact ⟨x, hρ hx⟩
  let E := MulEquiv.ofBijective e he
  refine ⟨(FreeGroup.lift fun k : Fin l.length ↦ l'.get (k.cast hlen.symm)).comp
    E.symm.toMonoidHom, ?_⟩
  refine List.ext_get (by simp [hlen]) fun k hk hk' ↦ ?_
  rw [List.length_map] at hk
  have h1 : E.symm (l.get ⟨k, hk⟩) = FreeGroup.of ⟨k, hk⟩ := by
    rw [MulEquiv.symm_apply_eq]
    exact (FreeGroup.lift_apply_of).symm
  simp only [List.get_eq_getElem, List.getElem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h1' : E.symm l[k] = FreeGroup.of ⟨k, hk⟩ := h1
  rw [h1', FreeGroup.lift_apply_of]
  rfl

lemma map_handleList (f : Γ →* F) (hs : List (Γ × Γ)) :
    (handleList hs).map f = handleList (hs.map (Prod.map f f)) := by
  simp [handleList, List.map_flatMap, List.flatMap_map]

lemma map_handleProd (f : Γ →* F) (hs : List (Γ × Γ)) :
    f (handleProd hs) = handleProd (hs.map (Prod.map f f)) := by
  simp [handleProd, map_list_prod, Function.comp_def]

omit [Group Γ] in
lemma length_handleList (hs : List (Γ × Γ)) : (handleList hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    have : handleList (p :: hs) = p.1 :: p.2 :: handleList hs := rfl
    rw [this]
    simp only [List.length_cons, ih]
    ring

omit [Group Γ] in
lemma handleList_injective : Injective (handleList : List (Γ × Γ) → List Γ) := by
  intro hs
  induction hs with
  | nil =>
    intro hs' h
    cases hs' with
    | nil => rfl
    | cons p hs' => exact absurd h (by simp [handleList])
  | cons p hs ih =>
    intro hs' h
    cases hs' with
    | nil => exact absurd h (by simp [handleList])
    | cons p' hs' =>
      have h' : p.1 :: p.2 :: handleList hs = p'.1 :: p'.2 :: handleList hs' := h
      simp only [List.cons.injEq] at h'
      rw [ih h'.2.2, show p = p' from Prod.ext h'.1 h'.2.1]

section

variable {ρ : Γ →* F} {base : List F} {hs : List (Γ × Γ)} {cs : List Γ}

/-- **Prescribing a homomorphism on a surface basis**: a homomorphism out of `Γ` can be prescribed
on the handles and the boundary elements, provided that the relation holds. -/
theorem IsSurfaceBasis.exists_hom (hρ : Injective ρ) (hbase : IsFreeList base)
    (hspan : spanOf base = ρ.range) (h : IsSurfaceBasis base (hs.map (Prod.map ρ ρ)) (cs.map ρ))
    (hs' : List (G × G)) (cs' : List G) (hhs : hs'.length = hs.length)
    (hcs : cs'.length = cs.length) (hrel : handleProd hs' * cs'.prod = 1) :
    ∃ f : Γ →* G, hs.map (Prod.map f f) = hs' ∧ cs.map f = cs' := by
  obtain ⟨hprod, A₀, c₀, B₀, hcs₀, hint⟩ := h
  obtain ⟨A, l, hA, hA₀, hl⟩ := List.map_eq_append_iff.mp hcs₀
  obtain ⟨c, B, rfl, hc, hB⟩ := List.map_eq_cons_iff.mp hl
  subst hA hA₀ hc hB
  rw [← map_handleList, ← List.map_append, ← List.map_append] at hint
  have hfree : IsFreeList ((handleList hs ++ (A ++ B)).map ρ) := by
    have := hint.2 [] (by simpa using hbase)
    simpa using this
  have hspan' : spanOf ((handleList hs ++ (A ++ B)).map ρ) = ρ.range := hint.1.trans hspan
  -- split `cs'`
  obtain ⟨A', l', rfl, hA'⟩ : ∃ A' l', cs' = A' ++ l' ∧ A'.length = A.length := by
    refine ⟨cs'.take A.length, cs'.drop A.length, (List.take_append_drop _ _).symm, ?_⟩
    rw [List.length_take, hcs, List.length_append]
    simp
  have hl' : l'.length = B.length + 1 := by
    rw [List.length_append, List.length_append, hA', List.length_cons] at hcs
    omega
  obtain ⟨c', B', rfl⟩ := List.exists_cons_of_length_eq_add_one hl'
  have hB' : B'.length = B.length := by simpa using hl'
  obtain ⟨f, hf⟩ := exists_hom_of_isFreeList hρ hfree hspan' (handleList hs' ++ (A' ++ B'))
    (by simp [length_handleList, hhs, hA', hB'])
  rw [List.map_append, List.map_append] at hf
  obtain ⟨hf1, hf2⟩ := List.append_inj hf (by simp [length_handleList, hhs])
  obtain ⟨hf3, hf4⟩ := List.append_inj hf2 (by simp [hA'])
  rw [map_handleList] at hf1
  have hf1' := handleList_injective hf1
  refine ⟨f, hf1', ?_⟩
  -- the relation determines the image of `c`
  have hrelΓ : handleProd hs * (A ++ c :: B).prod = 1 := by
    refine hρ ?_
    rw [map_mul, map_handleProd, map_list_prod, hprod, map_one]
  have hfrel := congrArg f hrelΓ
  rw [map_mul, map_handleProd, hf1', map_list_prod, map_one, List.map_append, List.map_cons, hf3,
    hf4, ← hrel] at hfrel
  have h2 := mul_left_cancel hfrel
  rw [List.prod_append, List.prod_append, List.prod_cons, List.prod_cons] at h2
  have hfc : f c = c' := mul_right_cancel (mul_left_cancel h2)
  rw [List.map_append, List.map_cons, hf3, hf4, hfc]

/-- Homomorphisms that agree on a surface basis are equal. -/
theorem IsSurfaceBasis.hom_ext (hρ : Injective ρ) (hspan : spanOf base = ρ.range)
    (h : IsSurfaceBasis base (hs.map (Prod.map ρ ρ)) (cs.map ρ)) {f f' : Γ →* G}
    (h1 : hs.map (Prod.map f f) = hs.map (Prod.map f' f')) (h2 : cs.map f = cs.map f') : f = f' := by
  obtain ⟨-, A₀, c₀, B₀, hcs₀, hint⟩ := h
  obtain ⟨A, l, hA, hA₀, hl⟩ := List.map_eq_append_iff.mp hcs₀
  obtain ⟨c, B, rfl, hc, hB⟩ := List.map_eq_cons_iff.mp hl
  subst hA hA₀ hc hB
  rw [← map_handleList, ← List.map_append, ← List.map_append] at hint
  have hspan' : spanOf ((handleList hs ++ (A ++ B)).map ρ) = ρ.range := hint.1.trans hspan
  have hagree : ∀ a ∈ handleList hs ++ (A ++ B), f a = f' a := by
    have h3 : (handleList hs ++ (A ++ B)).map f = (handleList hs ++ (A ++ B)).map f' := by
      rw [List.map_append, List.map_append, List.map_append, List.map_append, map_handleList,
        map_handleList, h1]
      rw [List.map_append, List.map_append, List.map_cons, List.map_cons] at h2
      obtain ⟨h4, h5⟩ := List.append_inj h2 (by simp)
      rw [h4, (List.cons.inj h5).2]
    exact fun a ha ↦ List.map_inj_left.mp h3 a ha
  have hle : spanOf ((handleList hs ++ (A ++ B)).map ρ) ≤ (MonoidHom.eqLocus f f').map ρ := by
    rw [spanOf_le]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨b, hagree b hb, rfl⟩
  rw [hspan'] at hle
  ext x
  obtain ⟨y, hy, hyx⟩ := hle ⟨x, rfl⟩
  rw [← hρ hyx]
  exact hy

end

end Nielsen
