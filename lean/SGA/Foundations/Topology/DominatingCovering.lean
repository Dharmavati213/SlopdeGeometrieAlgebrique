/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.CoveringOfFunctor
import SGA.Foundations.Topology.CoveringProd
import SGA.Foundations.Topology.LocallyContractible
import Mathlib.GroupTheory.Finiteness

/-!
# A finite covering that dominates all coverings with `m` sheets

Let `F` be a path-connected, strongly locally contractible space whose fundamental group is finitely generated. Two classes of paths
from `x₀` to `x` have the *same lifts* (`SameLifts m`) if they act in the same way in every covering with `m` sheets.

* `SameLifts.finite`: there are finitely many classes of paths from `x₀` to `x`, up to this relation.
* `exists_dominatingCovering`: there is a path-connected finite covering `D` of `F` with a point over `x₀`, in which two paths from this
  point end at the same point exactly if they have the same lifts. So every covering with `m` sheets becomes trivial on `D`.
-/

open CategoryTheory Topology

namespace DominatingCovering

variable {F : Type} [TopologicalSpace F] {x₀ : F}

/-- Two classes of paths act in the same way on the sheets of every covering with `m` sheets. -/
def SameLifts (m : ℕ) {x : F} (α β : Path.Homotopic.Quotient x₀ x) : Prop :=
  ∀ (D : Type) (_ : TopologicalSpace D) (p : D → F) (cov : IsCoveringMap p), Nonempty (Fin m ≃ p ⁻¹' {x₀}) →
    cov.monodromy α = cov.monodromy β

variable {m : ℕ}

lemma SameLifts.refl {x : F} (α : Path.Homotopic.Quotient x₀ x) : SameLifts m α α := fun _ _ _ _ _ ↦ rfl

lemma SameLifts.symm {x : F} {α β : Path.Homotopic.Quotient x₀ x} (h : SameLifts m α β) : SameLifts m β α :=
  fun D t p cov e ↦ (h D t p cov e).symm

lemma SameLifts.trans {x : F} {α β γ : Path.Homotopic.Quotient x₀ x} (h : SameLifts m α β) (h' : SameLifts m β γ) :
    SameLifts m α γ :=
  fun D t p cov e ↦ (h D t p cov e).trans (h' D t p cov e)

lemma SameLifts.comp {x y : F} {α β : Path.Homotopic.Quotient x₀ x} (h : SameLifts m α β) (γ : Path.Homotopic.Quotient x y) :
    SameLifts m (α.trans γ) (β.trans γ) := fun D t p cov e ↦ by
  funext d
  rw [cov.monodromy_trans_apply, cov.monodromy_trans_apply, h D t p cov e]

/-- The relation of having the same lifts. -/
def setoid (m : ℕ) (x₀ x : F) : Setoid (Path.Homotopic.Quotient x₀ x) where
  r := SameLifts m
  iseqv := ⟨SameLifts.refl, SameLifts.symm, SameLifts.trans⟩

/-- A finitely generated group has finitely many homomorphisms to a finite group. -/
lemma finite_monoidHom (G H : Type*) [Group G] [Group H] [Finite H] (hG : Group.FG G) : Finite (G →* H) := by
  obtain ⟨S, hS⟩ := hG.out
  refine Finite.of_injective (fun f : G →* H ↦ fun s : S ↦ f s) fun f g hfg ↦ ?_
  refine MonoidHom.eq_of_eqOn_dense (s := (S : Set G)) hS fun s hs ↦ ?_
  exact congrFun hfg ⟨s, hs⟩

theorem SameLifts.finite [PathConnectedSpace F] (hG : Group.FG (FundamentalGroup F x₀)) (m : ℕ) (x : F) :
    Finite (Quotient (setoid m x₀ x)) := by
  have hfin : Finite (FundamentalGroup F x₀ →* Equiv.Perm (Fin m)) := finite_monoidHom _ _ hG
  let α₀ : Path.Homotopic.Quotient x x₀ := .mk (PathConnectedSpace.somePath x x₀)
  let Φ (α : Path.Homotopic.Quotient x₀ x) (ρ : FundamentalGroup F x₀ →* Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
    ρ (α.trans α₀)
  have key (α β : Path.Homotopic.Quotient x₀ x) (h : Φ α = Φ β) : SameLifts m α β := fun D t p cov ⟨e⟩ ↦ by
    let ρ : FundamentalGroup F x₀ →* Equiv.Perm (Fin m) :=
      (e.symm.permCongrHom : Equiv.Perm (p ⁻¹' {x₀}) ≃* Equiv.Perm (Fin m)).toMonoidHom.comp (cov.monodromyPerm x₀)
    have h1 : ρ (α.trans α₀) = ρ (β.trans α₀) := congrFun h ρ
    have h2 : cov.monodromyPerm x₀ (α.trans α₀) = cov.monodromyPerm x₀ (β.trans α₀) :=
      (e.symm.permCongrHom : Equiv.Perm (p ⁻¹' {x₀}) ≃* Equiv.Perm (Fin m)).injective h1
    funext d
    refine (cov.monodromy_bijective α₀).1 ?_
    rw [← cov.monodromy_trans_apply, ← cov.monodromy_trans_apply, ← cov.coe_monodromyPerm, ← cov.coe_monodromyPerm, h2]
  exact Finite.of_surjective
    (fun f : Set.range Φ ↦ (Quotient.mk (setoid m x₀ x) f.2.choose : Quotient (setoid m x₀ x))) fun q ↦ by
      obtain ⟨α, rfl⟩ := Quotient.exists_rep q
      refine ⟨⟨Φ α, α, rfl⟩, Quotient.sound ?_⟩
      exact key _ _ (Exists.choose_spec (⟨α, rfl⟩ : ∃ y, Φ y = Φ α))

/-- The functor that sends `x` to the classes of paths from `x₀` to `x`, up to having the same lifts. -/
noncomputable def functor (m : ℕ) (x₀ : F) : FundamentalGroupoid F ⥤ Type where
  obj x := Quotient (setoid m x₀ x.as)
  map {x y} f := TypeCat.ofHom (Quotient.map' (s₁ := setoid m x₀ x.as) (s₂ := setoid m x₀ y.as)
    (fun α ↦ Path.Homotopic.Quotient.trans α f) fun _ _ h ↦ h.comp _)
  map_id x := by
    ext q
    obtain ⟨α, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (setoid m x₀ x.as)) (Category.comp_id (X := FundamentalGroupoid.mk x₀) (Y := x) α)
  map_comp {x y z} f g := by
    ext q
    obtain ⟨α, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (setoid m x₀ z.as))
      (Category.assoc (W := FundamentalGroupoid.mk x₀) (X := x) (Y := y) (Z := z) α f g).symm

open FundamentalGroupoid in
/-- A path-connected finite covering in which two paths from the base point end at the same point exactly if they have the same lifts in
every covering with `m` sheets. -/
theorem exists_dominatingCovering [PathConnectedSpace F] [StronglyLocallyContractibleSpace F] (x₀ : F)
    (hG : Group.FG (FundamentalGroup F x₀)) (m : ℕ) :
    ∃ (D : Type) (_ : TopologicalSpace D) (p : D → F) (cov : IsCoveringMap p) (d₀ : p ⁻¹' {x₀}),
      (∀ x, (p ⁻¹' {x}).Finite) ∧ StronglyLocallyContractibleSpace D ∧ PathConnectedSpace D ∧
        ∀ (x : F) (α β : Path.Homotopic.Quotient x₀ x), cov.monodromy α d₀ = cov.monodromy β d₀ ↔ SameLifts m α β := by
  let L := functor m x₀
  let cov : IsCoveringMap (TotalSpace.proj (L := L)) := TotalSpace.isCoveringMap_proj L
  let d₀ : TotalSpace.proj (L := L) ⁻¹' {x₀} :=
    TotalSpace.fiberEquiv L x₀ (Quotient.mk (setoid m x₀ x₀) (.refl x₀))
  have hmon (x : F) (α : Path.Homotopic.Quotient x₀ x) :
      cov.monodromy α d₀ = TotalSpace.fiberEquiv L x (Quotient.mk (setoid m x₀ x) α) := by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective α
    refine (TotalSpace.monodromy_mk γ _).trans (congrArg _ ?_)
    exact congrArg (Quotient.mk (setoid m x₀ x))
      (Category.id_comp (X := FundamentalGroupoid.mk x₀) (Y := FundamentalGroupoid.mk x) (Path.Homotopic.Quotient.mk γ))
  have hfin (x : F) : (TotalSpace.proj (L := L) ⁻¹' {x}).Finite := by
    have := SameLifts.finite hG m x
    have h : Finite (TotalSpace.proj (L := L) ⁻¹' {x}) :=
      Finite.of_equiv (Quotient (setoid m x₀ x)) (TotalSpace.fiberEquiv L x)
    exact Set.toFinite _
  have hjoin (d : TotalSpace L) : Joined (d₀ : TotalSpace L) d := by
    obtain ⟨x, q⟩ := d
    obtain ⟨α, rfl⟩ := Quotient.exists_rep (s := setoid m x₀ x) q
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective α
    have h := hmon x (.mk γ)
    have h' : ((cov.monodromy (.mk γ) d₀ : _) : TotalSpace L) = ⟨x, Quotient.mk (setoid m x₀ x) (.mk γ)⟩ :=
      congrArg Subtype.val h
    rw [← h']
    exact ⟨cov.liftPathPath γ d₀⟩
  refine ⟨TotalSpace L, inferInstance, TotalSpace.proj, cov, d₀, hfin, cov.isLocalHomeomorph.stronglyLocallyContractibleSpace,
    ⟨⟨d₀⟩, fun a b ↦ (hjoin a).symm.trans (hjoin b)⟩, fun x α β ↦ ?_⟩
  rw [hmon, hmon]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (TotalSpace.fiberEquiv L x) (Quotient.sound (s := setoid m x₀ x) h)⟩
  exact Quotient.exact (s := setoid m x₀ x) ((TotalSpace.fiberEquiv L x).injective h)

end DominatingCovering
