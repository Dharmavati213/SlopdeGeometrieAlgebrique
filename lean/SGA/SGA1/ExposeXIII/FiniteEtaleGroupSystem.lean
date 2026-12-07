/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.CofilteredSystem
import SGA.Foundations.Etale.LocalAcyclicity
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupOfAction

/-!
# SGA 1, Exposé XIII, 4.5: strict projective systems of finite étale group schemes

Let `S` be a connected scheme, and `s` a geometric point of `S`. SGA says: a profinite group with a continuous action of `π₁(S, s)` is the same as a strict projective system of
finite étale group schemes over `S`.

* `FiniteEtaleGroupSystem`: a strict projective system of finite étale group schemes ("strict" means that the maps are surjective).
* `FiniteEtaleGroupSystem.points`: the limit of the groups of points over `s`, a profinite group with a continuous action of `π₁(S, s)`.
* `FiniteEtaleGroupSystem.exists_hom_of_continuous`, `FiniteEtaleGroupSystem.comp_eq_of_points_eq`: homomorphisms from the system to a finite étale group scheme `H` are the same as
  continuous equivariant homomorphisms from the limit to `H(s)`.

That each profinite group with a continuous action comes from a system is in `FiniteEtaleGroupSystemExists`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj PreGaloisCategory AlgebraicGeometry Opposite
open SGA.SGA1.ExposeXI

namespace SGA.SGA1.ExposeXIII

attribute [local instance] SGA.SGA1.ExposeXI.instTopologicalSpacePts SGA.SGA1.ExposeXI.instDiscreteTopologyPts

/-- **XIII 4.5**: a strict projective system of finite étale group schemes over `S`, with indices in an ordered set `I`. -/
structure FiniteEtaleGroupSystem (S : Scheme.{u}) (I : Type v) [Preorder I] where
  /-- The group schemes. -/
  obj : I → Over S
  grpObj : ∀ i, GrpObj (obj i)
  isFiniteEtale : ∀ i, IsFiniteEtale (obj i)
  /-- The maps of the system. -/
  map : ∀ {i j : I}, i ≤ j → (obj j ⟶ obj i)
  isMonHom : ∀ {i j : I} (h : i ≤ j), IsMonHom (map h)
  map_refl : ∀ i, map (le_refl i) = 𝟙 (obj i)
  map_trans : ∀ {i j k : I} (h : i ≤ j) (h' : j ≤ k), map h' ≫ map h = map (h.trans h')
  surjective : ∀ {i j : I} (h : i ≤ j), Surjective (map h).left

namespace FiniteEtaleGroupSystem

variable {S : Scheme.{u}} {I : Type v} [Preorder I] (T : FiniteEtaleGroupSystem S I) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)

instance (i : I) : GrpObj (T.obj i) := T.grpObj i

instance (i : I) : IsFiniteEtale (T.obj i) := T.isFiniteEtale i

instance {i j : I} (h : i ≤ j) : IsMonHom (T.map h) := T.isMonHom h

/-- The limit of the groups of points over `s`. -/
noncomputable def points : Subgroup (∀ i, Pts s (T.obj i)) where
  carrier := {x | ∀ (i j : I) (h : i ≤ j), x j ≫ T.map h = x i}
  mul_mem' {x y} hx hy i j h := by
    have h₁ : (x j * y j) ≫ T.map h = (x j ≫ T.map h) * (y j ≫ T.map h) := map_mul (ptsMonoidHom s (T.map h)) (x j) (y j)
    exact h₁.trans (by rw [hx i j h, hy i j h]; rfl)
  one_mem' i j h := map_one (ptsMonoidHom s (T.map h))
  inv_mem' {x} hx i j h := by
    have h₁ : (x j)⁻¹ ≫ T.map h = (x j ≫ T.map h)⁻¹ := map_inv (ptsMonoidHom s (T.map h)) (x j)
    exact h₁.trans (by rw [hx i j h]; rfl)

variable {s}

/-- The projections from the limit. -/
noncomputable def eval (i : I) : T.points s →* Pts s (T.obj i) := (Pi.evalMonoidHom _ i).comp (T.points s).subtype

lemma eval_map {i j : I} (h : i ≤ j) (x : T.points s) : T.eval j x ≫ T.map h = T.eval i x := x.2 i j h

lemma points_ext {x y : T.points s} (h : ∀ i, T.eval i x = T.eval i y) : x = y := Subtype.ext (funext h)

lemma continuous_eval (i : I) : Continuous (T.eval (s := s) i) := (continuous_apply i).comp continuous_subtype_val

/-- The limit is a profinite group: it is a closed subgroup of a product of finite groups. -/
instance compactSpace_points : CompactSpace (T.points s) := by
  have hcl : IsClosed (T.points s : Set (∀ i, Pts s (T.obj i))) := by
    have h₁ : (T.points s : Set (∀ i, Pts s (T.obj i))) = ⋂ (i) (j) (h : i ≤ j), {x | x j ≫ T.map h = x i} := by
      ext x
      simp only [Set.mem_iInter]
      rfl
    rw [h₁]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦ isClosed_eq ?_ (continuous_apply i)
    exact (continuous_of_discreteTopology (f := fun p : Pts s (T.obj j) ↦ p ≫ T.map h)).comp (continuous_apply j)
  exact isCompact_iff_compactSpace.1 hcl.isCompact

instance t2Space_points : T2Space (T.points s) := inferInstanceAs (T2Space (T.points s : Set (∀ i, Pts s (T.obj i))))

/-- The action of `π₁(S, s)` on the limit. -/
noncomputable instance : MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) (T.points s) where
  smul σ x := ⟨fun i ↦ σ • x.1 i, fun i j h ↦ by rw [← smul_comp, x.2 i j h]⟩
  one_smul x := Subtype.ext (funext fun i ↦ one_smul _ (x.1 i))
  mul_smul σ τ x := Subtype.ext (funext fun i ↦ mul_smul σ τ (x.1 i))
  smul_mul σ x y := Subtype.ext (funext fun i ↦ smul_mul' σ (x.1 i) (y.1 i))
  smul_one σ := Subtype.ext (funext fun i ↦ smul_one σ)

lemma eval_smul (i : I) (σ : Aut (ExposeV.FEt.fiber Ω s)) (x : T.points s) : T.eval i (σ • x) = σ • T.eval i x := rfl

instance continuousSMul_points : ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) (T.points s) := by
  refine ⟨Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _⟩
  exact continuous_fst.smul ((T.continuous_eval i).comp continuous_snd)

variable [IsSepClosed Ω]

/-- A point of a group scheme of the system comes from each larger index. -/
lemma exists_comp_map_eq {i j : I} (h : i ≤ j) (p : Pts s (T.obj i)) : ∃ q : Pts s (T.obj j), q ≫ T.map h = p := by
  have hi := (T.isFiniteEtale i).out
  have hj := (T.isFiniteEtale j).out
  have hie : Etale (T.obj i).hom := hi.2
  have hje : Etale (T.obj j).hom := hj.2
  have hm : (T.map h).left ≫ (T.obj i).hom = (T.obj j).hom := Over.w (T.map h)
  have he : Etale (T.map h).left := by
    have h₁ : Etale ((T.map h).left ≫ (T.obj i).hom) := by rw [hm]; infer_instance
    exact Etale.of_comp (T.map h).left (T.obj i).hom
  obtain ⟨y, hy⟩ := (T.surjective h).surj (p.left (IsLocalRing.closedPoint Ω))
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (T.map h).left p.left y
    (hy.trans (congrArg p.left (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  have hp : p.left ≫ (T.obj i).hom = s := Over.w p
  refine ⟨Over.homMk l (by
    change l ≫ (T.obj j).hom = s
    rw [← hm, reassoc_of% hl, hp]), Over.OverMorphism.ext hl⟩

/-- The projections from the limit are surjective. -/
theorem surjective_eval [IsDirectedOrder I] (i : I) : Function.Surjective (T.eval (s := s) i) := by
  let F : Iᵒᵖ ⥤ Type u :=
    { obj := fun j ↦ Pts s (T.obj j.unop)
      map := fun f ↦ ↾fun p ↦ p ≫ T.map (leOfHom f.unop)
      map_id := fun j ↦ by
        refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        change p ≫ T.map (le_refl _) = p
        rw [T.map_refl, Category.comp_id]
      map_comp := fun {j k l} f g ↦ by
        refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        change p ≫ T.map (leOfHom (f ≫ g).unop) = (p ≫ T.map (leOfHom f.unop)) ≫ T.map (leOfHom g.unop)
        rw [Category.assoc, T.map_trans] }
  have hne (j : Iᵒᵖ) : Nonempty (F.obj j) := ⟨(1 : Pts s (T.obj j.unop))⟩
  have hfin (j : Iᵒᵖ) : Finite (F.obj j) := inferInstanceAs (Finite (Pts s (T.obj j.unop)))
  have hsurj : ∀ ⦃j k : Iᵒᵖ⦄ (f : j ⟶ k), Function.Surjective (F.map f) := fun j k f p ↦ T.exists_comp_map_eq (leOfHom f.unop) p
  intro p
  obtain ⟨y, hy⟩ := F.eval_section_surjective_of_surjective hsurj (op i) p
  refine ⟨⟨fun j ↦ y.1 (op j), fun j k h ↦ ?_⟩, hy⟩
  exact y.2 (homOfLE h).op

omit [IsSepClosed Ω] in
/-- The kernel of a continuous homomorphism from the limit to a discrete group contains the kernel of a projection. -/
lemma exists_ker_eval_le [IsDirectedOrder I] [Nonempty I] {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H] (θ : T.points s →* H)
    (hθ : Continuous θ) : ∃ i, (T.eval (s := s) i).ker ≤ θ.ker := by
  by_contra hcon
  push Not at hcon
  let Z (i : I) : Set (T.points s) := {x | T.eval i x = 1 ∧ θ x ≠ 1}
  have hcl (i : I) : IsClosed (Z i) :=
    ((isClosed_discrete {(1 : Pts s (T.obj i))}).preimage (T.continuous_eval i)).inter ((isClosed_discrete {(1 : H)}ᶜ).preimage hθ)
  have hZ : (⋂ i, Z i).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ (hcl i).isCompact) hcl
    · obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      have key {i : I} (h : i ≤ k) : Z k ⊆ Z i := fun x hx ↦ ⟨by
        rw [← T.eval_map h, hx.1]
        exact map_one (ptsMonoidHom s (T.map h)), hx.2⟩
      exact ⟨k, key hik, key hjk⟩
    · obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 (hcon i)
      exact ⟨x, hx, hx'⟩
  obtain ⟨x, hx⟩ := hZ
  rw [Set.mem_iInter] at hx
  have hx1 : x = 1 := T.points_ext fun i ↦ (hx i).1.trans (map_one _).symm
  exact (hx (Classical.arbitrary I)).2 (by rw [hx1, map_one])

/-- **XIII 4.5**: a homomorphism from the limit to the group of points of a finite étale group scheme `H`, which is continuous and compatible with the action of `π₁(S, s)`, comes from
a homomorphism of group schemes from one member of the system to `H`. -/
theorem exists_hom_of_continuous [ConnectedSpace S] [IsDirectedOrder I] [Nonempty I] {H : Over S} [GrpObj H] [IsFiniteEtale H] (θ : T.points s →* Pts s H) (hθ : Continuous θ)
    (hθs : ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (x : T.points s), θ (σ • x) = σ • θ x) :
    ∃ (i : I) (f : T.obj i ⟶ H), IsMonHom f ∧ ∀ x : T.points s, T.eval i x ≫ f = θ x := by
  obtain ⟨i, hi⟩ := T.exists_ker_eval_le θ hθ
  have hsurj := T.surjective_eval (s := s) i
  let φ : Pts s (T.obj i) →* Pts s H := (T.eval i).liftOfSurjective hsurj ⟨θ, hi⟩
  have hφ (x : T.points s) : φ (T.eval i x) = θ x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  obtain ⟨f, ⟨hf, hfφ⟩, -⟩ := existsUnique_isMonHom_of_equivariant φ fun σ p ↦ by
    obtain ⟨x, rfl⟩ := hsurj p
    rw [← T.eval_smul, hφ, hφ, hθs]
  exact ⟨i, f, hf, fun x ↦ (hfφ _).trans (hφ x)⟩

/-- **XIII 4.5**: two homomorphisms from members of the system to `H` which give the same map on the limit agree on each larger member. -/
theorem comp_eq_of_points_eq [ConnectedSpace S] [IsDirectedOrder I] {H : Over S} [IsFiniteEtale H] {i j k : I} (hi : i ≤ k) (hj : j ≤ k) {f : T.obj i ⟶ H} {g : T.obj j ⟶ H}
    (h : ∀ x : T.points s, T.eval i x ≫ f = T.eval j x ≫ g) : T.map hi ≫ f = T.map hj ≫ g := by
  refine hom_ext_of_pts (s := s) fun p ↦ ?_
  obtain ⟨x, rfl⟩ := T.surjective_eval (s := s) k p
  rw [← Category.assoc, ← Category.assoc, T.eval_map, T.eval_map, h]

end FiniteEtaleGroupSystem

end SGA.SGA1.ExposeXIII
