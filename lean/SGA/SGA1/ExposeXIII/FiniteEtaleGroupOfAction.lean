/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FiniteEtaleGroupsFunctorial

/-!
# Finite étale group schemes and finite groups with an action of `π₁(S)`

Let `S` be a connected scheme, and `s` a geometric point of `S`. SGA 1 XIII 4.5 uses: a finite étale group scheme over `S` is the same as a finite group with a continuous action of
`π₁(S, s)`.

* `exists_finiteEtale_pts`: a finite set with a continuous action of `π₁(S, s)` is the set of the points over `s` of a finite étale scheme over `S`.
* `exists_finiteEtaleGroup_pts`: the same for groups.
* `existsUnique_isMonHom_of_equivariant`: an equivariant homomorphism of the groups of points comes from exactly one homomorphism of group schemes.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj PreGaloisCategory AlgebraicGeometry
open SGA.SGA1.ExposeXI

namespace SGA.SGA1.ExposeXIII

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] {s : Spec (.of Ω) ⟶ S}

section Construction

variable (X : Over S) [IsFiniteEtale X] {N : Type u} [Group N] [MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) N] (e : Pts s X ≃ N)

/-- The unit, the product and the inverse of a finite étale scheme, when its points over `s` form a group. -/
structure GroupLaw where
  /-- The unit. -/
  one : 𝟙_ (Over S) ⟶ X
  /-- The product. -/
  mul : X ⊗ X ⟶ X
  /-- The inverse. -/
  inv : X ⟶ X
  one_spec (p : Pts s (𝟙_ (Over S))) : e (p ≫ one) = 1
  mul_spec (p : Pts s (X ⊗ X)) : e (p ≫ mul) = e (p ≫ fst X X) * e (p ≫ snd X X)
  inv_spec (p : Pts s X) : e (p ≫ inv) = (e p)⁻¹

variable {X e}

/-- The group law is associative, and so on: the points tell everything. -/
@[instance_reducible]
noncomputable def GroupLaw.grpObj [IsSepClosed Ω] [ConnectedSpace S] (m : GroupLaw X e) : GrpObj X where
  one := m.one
  mul := m.mul
  inv := m.inv
  one_mul := by
    refine hom_ext_of_pts (s := s) fun w ↦ e.injective ?_
    rw [← Category.assoc, m.mul_spec, Category.assoc, whiskerRight_fst, Category.assoc, whiskerRight_snd, ← Category.assoc, m.one_spec, _root_.one_mul, leftUnitor_hom]
  mul_one := by
    refine hom_ext_of_pts (s := s) fun w ↦ e.injective ?_
    rw [← Category.assoc, m.mul_spec, Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc w, m.one_spec, _root_.mul_one, rightUnitor_hom]
  mul_assoc := by
    refine hom_ext_of_pts (s := s) fun w ↦ e.injective ?_
    have h₁ : w ≫ m.mul ▷ X ≫ m.mul = (w ≫ m.mul ▷ X) ≫ m.mul := (Category.assoc _ _ _).symm
    have h₂ : w ≫ (α_ X X X).hom ≫ X ◁ m.mul ≫ m.mul = (w ≫ (α_ X X X).hom ≫ X ◁ m.mul) ≫ m.mul := by simp only [Category.assoc]
    rw [h₁, h₂, m.mul_spec, m.mul_spec]
    have h₃ : (w ≫ m.mul ▷ X) ≫ fst X X = (w ≫ fst _ _) ≫ m.mul := by simp
    have h₄ : (w ≫ (α_ X X X).hom ≫ X ◁ m.mul) ≫ snd X X = (w ≫ (α_ X X X).hom ≫ snd _ _) ≫ m.mul := by simp
    have h₅ : (w ≫ fst (X ⊗ X) X) ≫ fst X X = (w ≫ (α_ X X X).hom ≫ X ◁ m.mul) ≫ fst X X := by simp
    have h₆ : (w ≫ fst (X ⊗ X) X) ≫ snd X X = (w ≫ (α_ X X X).hom ≫ snd X (X ⊗ X)) ≫ fst X X := by simp
    have h₇ : (w ≫ m.mul ▷ X) ≫ snd X X = (w ≫ (α_ X X X).hom ≫ snd X (X ⊗ X)) ≫ snd X X := by simp
    rw [h₃, h₄, m.mul_spec, m.mul_spec, _root_.mul_assoc, h₅, h₆, h₇]
  left_inv := by
    refine hom_ext_of_pts (s := s) fun w ↦ e.injective ?_
    have h₁ : w ≫ toUnit X ≫ m.one = (w ≫ toUnit X) ≫ m.one := (Category.assoc _ _ _).symm
    rw [← Category.assoc, m.mul_spec, Category.assoc, lift_fst, Category.assoc, lift_snd, m.inv_spec, h₁, m.one_spec, Category.comp_id, inv_mul_cancel]
  right_inv := by
    refine hom_ext_of_pts (s := s) fun w ↦ e.injective ?_
    have h₁ : w ≫ toUnit X ≫ m.one = (w ≫ toUnit X) ≫ m.one := (Category.assoc _ _ _).symm
    rw [← Category.assoc, m.mul_spec, Category.assoc, lift_fst, Category.assoc, lift_snd, m.inv_spec, h₁, m.one_spec, Category.comp_id, mul_inv_cancel]

variable (X e) in
/-- A group law exists if `π₁(S)` acts on the group of points by automorphisms. -/
theorem nonempty_groupLaw [IsSepClosed Ω] [ConnectedSpace S] (he : ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s X), e (σ • p) = σ • e p) :
    Nonempty (GroupLaw X e) := by
  have he' (σ : Aut (ExposeV.FEt.fiber Ω s)) (n : N) : e.symm (σ • n) = σ • e.symm n := e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  obtain ⟨one, h₁⟩ := exists_hom_of_pts (s := s) (X := 𝟙_ (Over S)) (Y := X) (fun _ ↦ e.symm 1) fun σ _ ↦ by rw [← he', smul_one]
  obtain ⟨mul, h₂⟩ := exists_hom_of_pts (s := s) (X := X ⊗ X) (Y := X) (fun w ↦ e.symm (e (w ≫ fst X X) * e (w ≫ snd X X))) fun σ w ↦ by
    rw [← smul_comp, ← smul_comp, he, he, ← smul_mul', he']
  obtain ⟨inv, h₃⟩ := exists_hom_of_pts (s := s) (X := X) (Y := X) (fun p ↦ e.symm (e p)⁻¹) fun σ p ↦ by rw [he, ← smul_inv', he']
  exact ⟨⟨one, mul, inv, fun p ↦ by rw [h₁, e.apply_symm_apply], fun p ↦ by rw [h₂, e.apply_symm_apply], fun p ↦ by rw [h₃, e.apply_symm_apply]⟩⟩

end Construction

section Existence

variable [IsSepClosed Ω] [ConnectedSpace S]

open scoped FintypeCatDiscrete in
variable (s) in
/-- **XIII 4.5**: a finite set with a continuous action of `π₁(S, s)` is the set of the points over `s` of a finite étale scheme over `S`. -/
theorem exists_finiteEtale_pts (M : Type u) [Finite M] [MulAction (Aut (ExposeV.FEt.fiber Ω s)) M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) M] :
    ∃ (X : Over S) (_ : IsFiniteEtale X) (e : Pts s X ≃ M), ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s X), e (σ • p) = σ • e p := by
  let F := ExposeV.FEt.fiber Ω s
  let _ : Fintype M := Fintype.ofFinite _
  let T : Action FintypeCat.{u} (Aut F) := Action.FintypeCat.ofMulAction (Aut F) (FintypeCat.of M)
  have hT : T.IsContinuous := by
    rw [ExposeV.isContinuous_iff_isOpen_stabilizer]
    intro (x : M)
    have h₁ : Continuous fun σ : Aut F ↦ σ • x := continuous_id.smul continuous_const
    exact (isOpen_discrete {x}).preimage h₁
  let T' : ContAction FintypeCat.{u} (Aut F) := ⟨T, hT⟩
  let E := (functorToContAction F).objPreimage T'
  let ψ : (functorToAction F).obj E ≅ T := (ObjectProperty.ι _).mapIso ((functorToContAction F).objObjPreimageIso T')
  let d : F.obj E ≃ M := FintypeCat.equivEquivIso.symm ((Action.forget _ _).mapIso ψ)
  have hd (σ : Aut F) (x : F.obj E) : d (σ • x) = σ • d x := ExposeV.Action.hom_smul ψ.hom σ x
  let X : Over S := Over.mk E.hom
  have hX : IsFiniteEtale X := ⟨E.prop⟩
  refine ⟨X, hX, (ptsEquiv (s := s) X hX.out).symm.trans d, fun σ p ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (ptsEquiv (s := s) X hX.out).surjective p
  rw [← ptsEquiv_smul]
  exact (congrArg d ((ptsEquiv (s := s) X hX.out).symm_apply_apply _)).trans ((hd σ x).trans
    (congrArg (fun z ↦ σ • d z) ((ptsEquiv (s := s) X hX.out).symm_apply_apply x).symm))

variable (s) in
/-- **XIII 4.5**: a finite group with a continuous action of `π₁(S, s)` is the group of the points over `s` of a finite étale group scheme over `S`. -/
theorem exists_finiteEtaleGroup_pts (N : Type u) [Group N] [Finite N] [MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) N] [TopologicalSpace N] [DiscreteTopology N]
    [ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) N] :
    ∃ (G : Over S) (_ : GrpObj G) (_ : IsFiniteEtale G) (e : Pts s G ≃* N), ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s G), e (σ • p) = σ • e p := by
  obtain ⟨X, hX, e, he⟩ := exists_finiteEtale_pts s N
  obtain ⟨m⟩ := nonempty_groupLaw X e he
  let _ : GrpObj X := m.grpObj
  let e' : Pts s X ≃* N := ⟨e, fun p q ↦ by
    change e (CartesianMonoidalCategory.lift p q ≫ m.mul) = e p * e q
    rw [m.mul_spec, lift_fst, lift_snd]⟩
  exact ⟨X, m.grpObj, hX, e', he⟩

/-- **XIII 4.5**: an equivariant homomorphism between the groups of points comes from exactly one homomorphism of finite étale group schemes. -/
theorem existsUnique_isMonHom_of_equivariant {G H : Over S} [GrpObj G] [GrpObj H] [IsFiniteEtale G] [IsFiniteEtale H] (φ : Pts s G →* Pts s H)
    (hφ : ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s G), φ (σ • p) = σ • φ p) : ∃! f : G ⟶ H, IsMonHom f ∧ ∀ p : Pts s G, p ≫ f = φ p := by
  obtain ⟨f, hf⟩ := exists_hom_of_pts (s := s) (X := G) (Y := H) φ hφ
  refine ⟨f, ⟨⟨?_, ?_⟩, hf⟩, fun f' hf' ↦ hom_ext_of_pts (s := s) fun p ↦ (hf'.2 p).trans (hf p).symm⟩
  · refine hom_ext_of_pts (s := s) fun w ↦ ?_
    have h₁ : w ≫ η[G] = (1 : Pts s G) := by
      rw [Hom.one_def]
      exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
    have h₂ : w ≫ η[H] = (1 : Pts s H) := by
      rw [Hom.one_def]
      exact congrArg (· ≫ η[H]) (toUnit_unique _ _)
    rw [← Category.assoc, h₁, h₂, hf, map_one]
  · refine hom_ext_of_pts (s := s) fun w ↦ ?_
    have h₁ : w ≫ μ[G] = ((w ≫ fst G G : Pts s G) * (w ≫ snd G G : Pts s G) : Pts s G) := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    have h₂ : w ≫ (f ⊗ₘ f) ≫ μ[H] = ((w ≫ fst G G) ≫ f : Pts s H) * ((w ≫ snd G G) ≫ f : Pts s H) := by
      rw [Hom.mul_def, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp
    rw [← Category.assoc, h₁, h₂, hf, hf, hf, map_mul]

end Existence

end SGA.SGA1.ExposeXIII
