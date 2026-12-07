/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FundamentalGroupCovering

/-!
# Functors between Galois categories inducing an isomorphism on quotients of the fundamental groups

Let `H : C ⥤ C'` be a functor between Galois categories, compatible with the fibre functors `F`, `F'`, and
`φ : Aut F' → Aut F` the map of fundamental groups. Let `N ⊆ Aut F` be a closed normal subgroup and
`N' = φ⁻¹(N)`. Suppose that `φ` is surjective modulo `N`. Then `H` is an equivalence between the objects of
`C` on whose fibres `N` acts trivially and the objects of `C'` on whose fibres `N'` acts trivially:

* `exists_map_eq_of_quotient`: every morphism `H X ⟶ H Y` comes from a morphism `X ⟶ Y`;
* `exists_obj_iso_of_quotient`: every such object of `C'` is isomorphic to some `H X`.
-/

universe w

open CategoryTheory PreGaloisCategory

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

variable {C C' : Type*} [Category C] [Category C'] [GaloisCategory C] [GaloisCategory C']
  {F : C ⥤ FintypeCat.{w}} {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor F'] {H : C ⥤ C'}
  (e : H ⋙ F' ≅ F) {N : Subgroup (Aut F)}

omit [GaloisCategory C] [GaloisCategory C'] [FiberFunctor F] [FiberFunctor F'] in
lemma autMap_smul_iso (σ : Aut F') {X : C} (x : F'.obj (H.obj X)) :
    autMap H e σ • e.hom.app X x = e.hom.app X (σ • x) :=
  autMap_hom_app_iso_hom_apply e σ X x

/-- A morphism `H X ⟶ H Y` comes from a morphism `X ⟶ Y` if `Aut F' → Aut F` is surjective modulo a
subgroup acting trivially on the fibres of `X` and `Y`. -/
theorem exists_map_eq_of_quotient (hsurj : ∀ σ : Aut F, ∃ σ' : Aut F', (autMap H e σ')⁻¹ * σ ∈ N)
    {X Y : C} (hX : ∀ σ ∈ N, ∀ x : F.obj X, σ • x = x) (hY : ∀ σ ∈ N, ∀ y : F.obj Y, σ • y = y)
    (g : H.obj X ⟶ H.obj Y) : ∃ h : X ⟶ Y, H.map h = g := by
  let a : F.obj X ⟶ F.obj Y := e.inv.app X ≫ F'.map g ≫ e.hom.app Y
  have key (σ : Aut F) (x : F.obj X) : a (σ • x) = σ • a x := by
    obtain ⟨σ', hσ'⟩ := hsurj σ
    obtain ⟨n, hn, rfl⟩ : ∃ n ∈ N, σ = autMap H e σ' * n := ⟨_, hσ', by group⟩
    obtain ⟨y, rfl⟩ : ∃ y, e.hom.app X y = x := ⟨e.inv.app X x, FintypeCat.inv_hom_id_apply (e.app X) x⟩
    have h₁ (z : F'.obj (H.obj X)) : a (e.hom.app X z) = e.hom.app Y (F'.map g z) := by
      change e.hom.app Y (F'.map g (e.inv.app X (e.hom.app X z))) = _
      exact congrArg _ (congrArg _ (FintypeCat.hom_inv_id_apply (e.app X) z))
    rw [mul_smul, mul_smul, hX n hn, hY n hn, autMap_smul_iso, h₁, h₁, autMap_smul_iso]
    exact congrArg _ (mulAction_naturality _ σ' g y).symm
  let b : (functorToAction F).obj X ⟶ (functorToAction F).obj Y :=
    { hom := a
      comm := fun σ ↦ by
        ext x
        exact key σ x }
  obtain ⟨h, hh⟩ := (functorToAction F).map_surjective b
  have hFh : F.map h = a := congrArg Action.Hom.hom hh
  refine ⟨h, F'.map_injective ?_⟩
  have h₂ : F'.map (H.map h) ≫ e.hom.app Y = e.hom.app X ≫ F.map h := e.hom.naturality h
  rw [← cancel_mono (e.hom.app Y), h₂, hFh]
  change e.hom.app X ≫ e.inv.app X ≫ F'.map g ≫ e.hom.app Y = _
  rw [Iso.hom_inv_id_app_assoc]

section EssSurj

variable [N.Normal] (hN : IsClosed (N : Set (Aut F)))
  (hsurj : ∀ σ : Aut F, ∃ σ' : Aut F', (autMap H e σ')⁻¹ * σ ∈ N)

/-- `Aut F' / φ⁻¹(N) ≅ Aut F / N`, as a map out of `Aut F`. -/
noncomputable def quotientLift {G : Type*} [Group G] (ψ : Aut F' →* G)
    (hψ : ∀ σ, autMap H e σ ∈ N → ψ σ = 1)
    (hsurj : ∀ σ : Aut F, ∃ σ' : Aut F', (autMap H e σ')⁻¹ * σ ∈ N) : Aut F →* G where
  toFun σ := ψ (hsurj σ).choose
  map_one' := hψ _ (by simpa using (hsurj 1).choose_spec)
  map_mul' σ τ := by
    rw [← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine hψ _ ?_
    rw [map_mul, map_inv, map_mul]
    have h₁ := (hsurj (σ * τ)).choose_spec
    have h₂ := (hsurj σ).choose_spec
    have h₃ := (hsurj τ).choose_spec
    rw [← QuotientGroup.eq] at h₁ h₂ h₃
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, h₁,
      h₂, h₃, QuotientGroup.mk_mul, mul_inv_cancel]

omit [GaloisCategory C] [GaloisCategory C'] [FiberFunctor F] [FiberFunctor F'] in
lemma quotientLift_apply {G : Type*} [Group G] (ψ : Aut F' →* G)
    (hψ : ∀ σ, autMap H e σ ∈ N → ψ σ = 1) {σ : Aut F} {σ' : Aut F'}
    (h : (autMap H e σ')⁻¹ * σ ∈ N) : quotientLift e ψ hψ hsurj σ = ψ σ' := by
  change ψ (hsurj σ).choose = ψ σ'
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  refine hψ _ ?_
  have h₁ := (hsurj σ).choose_spec
  rw [← QuotientGroup.eq] at h h₁
  rw [map_mul, map_inv, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h₁, h,
    mul_inv_cancel]

open scoped FintypeCatDiscrete Pointwise

include hN hsurj in
/-- An object of `C'` on whose fibre `φ⁻¹(N)` acts trivially comes from an object of `C` on whose fibre `N`
acts trivially. -/
theorem exists_obj_iso_of_quotient (X' : C')
    (hX' : ∀ σ : Aut F', autMap H e σ ∈ N → ∀ x : F'.obj X', σ • x = x) :
    ∃ X : C, Nonempty (H.obj X ≅ X') ∧ ∀ σ ∈ N, ∀ x : F.obj X, σ • x = x := by
  let ψ' : Aut F' →* Equiv.Perm (F'.obj X') := MulAction.toPermHom (Aut F') (F'.obj X')
  have hψ' (σ : Aut F') (h : autMap H e σ ∈ N) : ψ' σ = 1 := Equiv.ext fun x ↦ hX' σ h x
  let χ : Aut F →* Equiv.Perm (F'.obj X') := quotientLift e ψ' hψ' hsurj
  have hχN (σ : Aut F) (h : σ ∈ N) : χ σ = 1 := by
    rw [← map_one ψ']
    exact quotientLift_apply e hsurj ψ' hψ' (by rwa [map_one, inv_one, one_mul])
  have hχφ (σ : Aut F') : χ (autMap H e σ) = ψ' σ :=
    quotientLift_apply e hsurj ψ' hψ' (by rw [inv_mul_cancel]; exact one_mem _)
  -- the kernel of `χ` is open
  have hker : IsOpen (χ.ker : Set (Aut F)) := by
    have hfin : χ.ker.FiniteIndex := Subgroup.finiteIndex_ker χ
    have hclosed : IsClosed (χ.ker : Set (Aut F)) := by
      have hψc : IsClosed (ψ'.ker : Set (Aut F')) := by
        have : (ψ'.ker : Set (Aut F')) = ⋂ x : F'.obj X', {σ | σ • x = x} := by
          ext σ
          simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_ofPred_eq]
          exact ⟨fun h x ↦ DFunLike.congr_fun h x, fun h ↦ Equiv.ext h⟩
        rw [this]
        exact isClosed_iInter fun x ↦
          (isClosed_discrete {x}).preimage (continuous_id.smul continuous_const)
      have h₁ : (χ.ker : Set (Aut F)) = (autMap H e '' (ψ'.ker : Set (Aut F'))) * (N : Set (Aut F)) := by
        ext σ
        constructor
        · intro hσ
          obtain ⟨σ', hσ'⟩ := hsurj σ
          refine ⟨autMap H e σ', ⟨σ', ?_, rfl⟩, _, hσ', by group⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker] at hσ ⊢
          rw [← hσ]
          exact (quotientLift_apply e hsurj ψ' hψ' hσ').symm
        · rintro ⟨_, ⟨σ', hσ', rfl⟩, n, hn, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker] at hσ' ⊢
          change χ (autMap H e σ' * n) = 1
          rw [map_mul, hχφ, hχN n hn, hσ', one_mul]
      rw [h₁]
      exact ((hψc.isCompact.image (continuous_autMap H e)).mul hN.isCompact).isClosed
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hclosed
  -- the finite set with its action of `Aut F`
  let B : Action FintypeCat (Aut F) :=
    { V := F'.obj X'
      ρ :=
        { toFun := fun σ ↦ FintypeCat.homMk (χ σ)
          map_one' := by
            refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            change χ 1 x = x
            rw [map_one]
            rfl
          map_mul' := fun σ τ ↦ by
            refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            change χ (σ * τ) x = χ σ (χ τ x)
            rw [map_mul]
            rfl } }
  have hχx (x : F'.obj X') : Continuous fun σ ↦ χ σ x := by
    refine ((IsLocallyConstant.iff_exists_open _).mpr fun σ ↦ ?_).continuous
    refine ⟨(fun τ ↦ σ⁻¹ * τ) ⁻¹' (χ.ker : Set (Aut F)), hker.preimage (continuous_const_mul _), ?_,
      fun τ hτ ↦ ?_⟩
    · simp
    · have h₁ : χ (σ⁻¹ * τ) = 1 := hτ
      rw [map_mul, map_inv, inv_mul_eq_one] at h₁
      rw [h₁]
  have hB : B.IsContinuous := by
    refine ⟨?_⟩
    change Continuous fun q : Aut F × F'.obj X' ↦ χ q.1 q.2
    exact continuous_prod_of_discrete_right.mpr hχx
  obtain ⟨X, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := functorToContAction F) ⟨B, hB⟩
  let i' : (functorToAction F).obj X ≅ B := (ObjectProperty.ι _).mapIso i
  let b : F.obj X ≅ F'.obj X' := (Action.forget _ _).mapIso i'
  have hb (σ : Aut F) (x : F.obj X) : b.hom (σ • x) = χ σ (b.hom x) :=
    ConcreteCategory.congr_hom (i'.hom.comm σ) x
  refine ⟨X, ?_, fun σ hσ x ↦ ?_⟩
  · have key (σ : Aut F') (y : F'.obj (H.obj X)) :
        b.hom (e.hom.app X (σ • y)) = σ • b.hom (e.hom.app X y) :=
      (congrArg b.hom (autMap_smul_iso e σ y).symm).trans
        ((hb _ _).trans (DFunLike.congr_fun (hχφ σ) _))
    let a : (functorToAction F').obj (H.obj X) ≅ (functorToAction F').obj X' :=
      Action.mkIso (e.app X ≪≫ b) fun σ ↦ by
        exact ConcreteCategory.hom_ext _ _ fun y ↦ key σ y
    exact ⟨(functorToAction F').preimageIso a⟩
  · have h₁ := hb σ x
    rw [hχN σ hσ] at h₁
    have h₂ := congrArg b.inv h₁
    change b.inv (b.hom (σ • x)) = b.inv (b.hom x) at h₂
    rwa [FintypeCat.hom_inv_id_apply, FintypeCat.hom_inv_id_apply] at h₂

end EssSurj

end SGA.SGA1.ExposeXIII
