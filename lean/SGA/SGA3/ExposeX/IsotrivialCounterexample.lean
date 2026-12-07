/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.DisjointUnion

/-!
# SGA 3, Exposé X, 5.11 and 5.16: "isotrivial" asks for one type

A group `G` over `S` is isotrivial if it becomes isomorphic to `D(M)` over a finite étale covering of `S`,
for *one* group `M`. So `G` has the same type `M` at all points (`IsIsotrivial.exists_hasType`).

X 5.16 says that every group of multiplicative type and of finite type over a locally noetherian
geometrically unibranch scheme is isotrivial. This is false if `S` is not connected. Let `S` be two copies
of `Spec k`, and take `𝔾ₘ` over one copy and the trivial group over the other copy
(`exists_not_isIsotrivial`). In 5.16 one must ask that `S` is connected, or that `G` has a constant type. The
same condition is missing in 5.11, b) and c).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX

namespace SGA.SGA3.ExposeX

/-- X.5.16, remark: an isotrivial group has the same type at all points. -/
theorem IsIsotrivial.exists_hasType {S : Scheme.{u}} {G : Grp (Over S)} (h : IsIsotrivial G) :
    ∃ (M : Type u) (_ : CommGroup M), ∀ s : S, HasType G s M := by
  obtain ⟨S', f, _, _, hf, M, _, ⟨e⟩⟩ := h
  refine ⟨M, inferInstance, fun s ↦ ?_⟩
  obtain ⟨s', rfl⟩ := hf.surj s
  exact IsSplitBy.hasType (f := f) ⟨e⟩ s'

/-- Two copies of `Spec k`. -/
noncomputable abbrev twoPoints (k : Type u) [Field k] : Scheme.{u} :=
  ∐ fun _ : ULift.{u} Bool ↦ Spec (.of k)

/-- X.5.16 is false without "`S` connected": over the sum of two copies of the spectrum of a field there is a
group of multiplicative type and of finite type which is not isotrivial. -/
theorem exists_not_isIsotrivial (k : Type u) [Field k] :
    ∃ G : Grp (Over (twoPoints k)), IsMultiplicativeType G ∧ LocallyOfFiniteType G.X.hom ∧
      ¬ IsIsotrivial G := by
  let W : ULift.{u} Bool → Scheme.{u} := fun _ ↦ Spec (.of k)
  let M : ULift.{u} Bool → CommGrpCat.{u} := fun b ↦
    cond b.down (CommGrpCat.of (Multiplicative (ULift.{u} ℤ))) (CommGrpCat.of PUnit)
  have hfg : ∀ b : ULift.{u} Bool, Group.FG (M b) := by
    rintro ⟨_ | _⟩
    · change Group.FG PUnit
      exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩
    · change Group.FG (Multiplicative (ULift.{u} ℤ))
      refine ⟨⟨{Multiplicative.ofAdd ⟨1⟩}, ?_⟩⟩
      rw [eq_top_iff]
      rintro x -
      have hx : x = (Multiplicative.ofAdd (⟨1⟩ : ULift.{u} ℤ)) ^ (Multiplicative.toAdd x).down := by
        refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
        change _ = (Multiplicative.toAdd x).down * 1
        rw [mul_one]
      rw [hx]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _
  obtain ⟨A, hA⟩ := exists_grp_sigma W fun b ↦ Grp.mk (diagonalizableGroup (W b) (M b))
  have hpt (s : (∐ W : Scheme.{u})) : ∃ (b : ULift.{u} Bool) (x : W b), Sigma.ι W b x = s :=
    ⟨_, _, ((sigmaOpenCover W).covers s).choose_spec⟩
  have htype (b : ULift.{u} Bool) (x : W b) : HasType A (Sigma.ι W b x) (M b) :=
    IsSplitBy.hasType (f := Sigma.ι W b) (hA b) x
  have hmult : IsMultiplicativeType A := by
    intro s
    obtain ⟨b, x, rfl⟩ := hpt s
    refine ⟨(Sigma.ι W b).opensRange, W b, (Sigma.ι W b).isoOpensRange.hom, ⟨x, rfl⟩, inferInstance,
      inferInstance, inferInstance, M b, inferInstance, ?_⟩
    rw [Scheme.Hom.isoOpensRange_hom_ι]
    exact hA b
  refine ⟨A, hmult, ?_, fun h ↦ ?_⟩
  · refine hmult.locallyOfFiniteType_iff.mpr fun s N _ hN ↦ ?_
    obtain ⟨b, x, rfl⟩ := hpt s
    obtain ⟨e⟩ := (htype b x).unique hN
    have := hfg b
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  · obtain ⟨N, _, hN⟩ := IsIsotrivial.exists_hasType h
    let x : Spec (.of k) := (inferInstance : Nonempty (Spec (.of k))).some
    obtain ⟨e₁⟩ := (htype ⟨true⟩ x).unique (hN _)
    obtain ⟨e₂⟩ := (htype ⟨false⟩ x).unique (hN _)
    have hsub : Subsingleton (M ⟨false⟩) := inferInstanceAs (Subsingleton PUnit)
    have hsub' : Subsingleton (Multiplicative (ULift.{u} ℤ)) :=
      (e₁.trans e₂.symm).injective.subsingleton
    have h01 := Subsingleton.elim (Multiplicative.ofAdd (⟨0⟩ : ULift.{u} ℤ)) (Multiplicative.ofAdd ⟨1⟩)
    exact zero_ne_one (congrArg (fun y ↦ (Multiplicative.toAdd y).down) h01)

end SGA.SGA3.ExposeX
