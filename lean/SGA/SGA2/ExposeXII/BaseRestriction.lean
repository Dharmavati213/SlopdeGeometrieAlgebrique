/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.RelativeDepthVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.ReflexiveEquivalence.StalkDescent
import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.FlatLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.EtaleBase

/-!
# Restricting to an open part of the base

Let `f : X → W` be a morphism and `V ⊆ W` open. The conditions of SGA 2 XII on the fibres of `f` (depth, flatness) also
hold for the restriction `f⁻¹(V) → V`.

* `hasRelativeDepthGT_iff`: the depth condition on the fibres, point by point.
* `HasRelativeDepthGT.restrict_base`: the depth condition over `V`.
* `isFlatOver_restrict_base`: flatness over `V`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

section Points

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The condition "`F` has depth `> n` on the fibres, at their closed points", without fibres. -/
theorem hasRelativeDepthGT_iff (F : X.Modules) (n : ℕ) :
    HasRelativeDepthGT f F n ↔ ∀ x : X, (∀ y : X, f y = f x → x ⤳ y → y = x) →
      ((n + 1 : ℕ) : ℕ∞) ≤ sheafFibreDepth f F x := by
  refine ⟨fun h x hx ↦ h.le_sheafFibreDepth_of_forall x hx, fun h s z hz ↦ ?_⟩
  rw [sheafDepthAt_pullback_fiberι]
  have hs : f (f.fiberι s z) = s := by
    have h1 : f.fiberι s z ∈ Set.range (f.fiberι s) := ⟨z, rfl⟩
    rw [Scheme.Hom.range_fiberι] at h1
    exact h1
  rw [isClosed_singleton_fiber_iff] at hz
  refine lt_of_lt_of_le ?_ (h (f.fiberι s z) fun y hy hxy ↦ hz y (hy.trans hs) hxy)
  exact_mod_cast Nat.lt_succ_self n

end Points

section Open

variable {U V X W : Scheme.{u}}

/-- The depth on the fibre does not change if one replaces the base by a larger one. -/
theorem sheafFibreDepth_comp_openImmersion (d : U ⟶ V) (ι : V ⟶ W) [IsOpenImmersion ι] (F : U.Modules) (x : U) :
    sheafFibreDepth (d ≫ ι) F x = sheafFibreDepth d F x := by
  let A := W.presheaf.stalk (ι (d x))
  let A' := V.presheaf.stalk (d x)
  let B := U.presheaf.stalk x
  let α : A →+* A' := (ι.stalkMap (d x)).hom
  have hα : Function.Surjective α := (ConcreteCategory.bijective_of_isIso (ι.stalkMap (d x))).2
  have hαl : IsLocalHom α := inferInstanceAs (IsLocalHom (ι.stalkMap (d x)).hom)
  have hcomp : ((d ≫ ι).stalkMap x).hom = (d.stalkMap x).hom.comp α := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  have hmax : (maximalIdeal A).map α = maximalIdeal A' := by
    refine le_antisymm ?_ fun a ha ↦ ?_
    · exact Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
        rw [Ideal.mem_comap, mem_maximalIdeal]
        exact fun hu ↦ ha (isUnit_of_map_unit α a hu)
    · obtain ⟨b, rfl⟩ := hα a
      refine Ideal.mem_map_of_mem _ ?_
      rw [mem_maximalIdeal]
      exact fun hu ↦ ha (hu.map α)
  have hI : (maximalIdeal A).map ((d ≫ ι).stalkMap x).hom = (maximalIdeal A').map (d.stalkMap x).hom :=
    (congrArg (fun g : A →+* B ↦ (maximalIdeal A).map g) hcomp).trans
      ((Ideal.map_map α (d.stalkMap x).hom).symm.trans (congrArg (Ideal.map (d.stalkMap x).hom) hmax))
  change Module.depth B (maximalIdeal B) (F.presheaf.stalk x ⧸
      ((maximalIdeal A).map ((d ≫ ι).stalkMap x).hom • (⊤ : Submodule B (F.presheaf.stalk x)))) =
    Module.depth B (maximalIdeal B) (F.presheaf.stalk x ⧸
      ((maximalIdeal A').map (d.stalkMap x).hom • (⊤ : Submodule B (F.presheaf.stalk x))))
  rw [hI]

open Stacks.AlgebraicGeometry.ReflexiveEquivalence in
/-- The depth on the fibre does not change if one restricts the module to an open subscheme. -/
theorem sheafFibreDepth_restrict (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ W) (F : X.Modules) (x : U) :
    sheafFibreDepth (j ≫ f) (F.restrict j) x = sheafFibreDepth f F (j x) := by
  let A := W.presheaf.stalk (f (j x))
  let B' := X.presheaf.stalk (j x)
  let B := U.presheaf.stalk x
  let : Algebra A B' := (f.stalkMap (j x)).hom.toAlgebra
  let : Algebra B' B := (j.stalkMap x).hom.toAlgebra
  let : Algebra A B := ((j ≫ f).stalkMap x).hom.toAlgebra
  have : IsScalarTower A B' B := .of_algebraMap_eq' (by
    change ((j ≫ f).stalkMap x).hom = (j.stalkMap x).hom.comp (f.stalkMap (j x)).hom
    rw [Scheme.Hom.stalkMap_comp]
    rfl)
  let M := (F.restrict j).presheaf.stalk x
  let : Module B' M := Module.compHom _ (algebraMap B' B)
  have : IsScalarTower B' B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have inv₁ := RingHomInvPair.of_ringEquiv (openImmersionStalkRingEquiv j x)
  have inv₂ := RingHomInvPair.of_ringEquiv (openImmersionStalkRingEquiv j x).symm
  let e := restrictStalkSemilinearEquiv j F x
  let e' : M ≃ₗ[B'] F.presheaf.stalk (j x) :=
    { e.toAddEquiv with
      map_smul' := fun b m ↦ by
        have h1 := e.map_smulₛₗ ((j.stalkMap x).hom b) m
        have h2 : openImmersionStalkRingEquiv j x ((j.stalkMap x).hom b) = b :=
          (openImmersionStalkRingEquiv j x).apply_symm_apply b
        refine h1.trans ?_
        exact congrArg (fun c : B' ↦ c • (e.toAddEquiv m : F.presheaf.stalk (j x))) h2 }
  have hs : Function.Surjective (algebraMap B' B) := (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).2
  exact (fibreDepth_of_surjective (A := A) (B' := B') (B := B) hs M).symm.trans
    (fibreDepth_congr (A := A) (B := B') e')

variable (j : U ⟶ X) [IsOpenImmersion j] (ι : V ⟶ W) [IsOpenImmersion ι] (d : U ⟶ V) (f : X ⟶ W)
  (hd : d ≫ ι = j ≫ f)

include hd in
/-- If `F` is flat over `W`, its restriction to an open subscheme `U` of `X` is flat over an open subscheme `V` of `W`
that contains the image of `U`. -/
theorem isFlatOver_restrict_base {F : X.Modules} [F.IsQuasicoherent] (hF : IsFlatOver f.toLRSHom.toShHom F) :
    IsFlatOver d.toLRSHom.toShHom (F.restrict j) := by
  have : (F.restrict j).IsQuasicoherent :=
    inferInstanceAs ((Scheme.Modules.restrictFunctor j).obj F).IsQuasicoherent
  refine (isFlatOver_comp_iff_of_etale d ι (F.restrict j)).1 ?_
  rw [hd]
  intro x
  exact (isFlatOverAt_restrict_iff j f F x).2 (hF (j x))

include hd in
/-- If `F` has depth `> n` on the fibres over `W`, the same is true over an open subscheme `V` of `W`. -/
theorem HasRelativeDepthGT.restrict_base (hrange : ∀ x : X, f x ∈ Set.range ι → x ∈ Set.range j)
    {F : X.Modules} {n : ℕ} (hF : HasRelativeDepthGT f F n) : HasRelativeDepthGT d (F.restrict j) n := by
  rw [hasRelativeDepthGT_iff] at hF ⊢
  intro x hx
  have hfj : ∀ y : U, f (j y) = ι (d y) := fun y ↦ by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hd]
  have key : sheafFibreDepth d (F.restrict j) x = sheafFibreDepth f F (j x) := by
    rw [← sheafFibreDepth_comp_openImmersion d ι, hd, sheafFibreDepth_restrict]
  rw [key]
  refine hF (j x) fun y hy hxy ↦ ?_
  obtain ⟨y', rfl⟩ := hrange y ⟨d x, by rw [hy, hfj]⟩
  refine congrArg j (hx y' ?_ (j.isOpenEmbedding.isInducing.specializes_iff.1 hxy))
  refine ι.isOpenEmbedding.injective ?_
  rw [← hfj, ← hfj, hy]

end Open

end SGA.SGA2.ExposeXII
