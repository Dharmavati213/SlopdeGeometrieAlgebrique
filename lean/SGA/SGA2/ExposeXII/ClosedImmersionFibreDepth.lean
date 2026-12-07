/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.NegativeTwists
import SGA.SGA2.ExposeXII.RelativeDepth

/-!
# Depth on the fibres: twists and closed immersions

The fibre depth (`RelativeDepth`) does not change when a module is twisted by an invertible module
(`sheafFibreDepth_twistPow`), and when it is pushed forward along a closed immersion
(`sheafFibreDepth_pushforward`).

The file also has the isomorphism `F ⊗ L^(-b - dq) ≅ (F ⊗ L^(-b)) ⊗ i^*(M^(-q))` for `L^d ≅ i^*M`
(`twistPowSplitIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme sheafDepthAt)

section Algebra

/-- The fibre depth does not depend on the ring: for a surjection `B' → B` of local `A`-algebras and a `B`-module
`M`, it is the same over `B'` and over `B`. -/
theorem fibreDepth_of_surjective {A B' B : Type u} [CommRing A] [CommRing B'] [CommRing B]
    [IsLocalRing A] [IsLocalRing B'] [IsLocalRing B] [Algebra A B'] [Algebra A B] [Algebra B' B]
    [IsScalarTower A B' B] (hs : Function.Surjective (algebraMap B' B)) (M : Type u)
    [AddCommGroup M] [Module B M] [Module B' M] [IsScalarTower B' B M] :
    fibreDepth A B' M = fibreDepth A B M := by
  have hI : (fibreIdeal A B').map (algebraMap B' B) = fibreIdeal A B := by
    rw [fibreIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hsub : (fibreIdeal A B' • (⊤ : Submodule B' M)) =
      (fibreIdeal A B • (⊤ : Submodule B M)).restrictScalars B' := by
    rw [← hI, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  let e : (M ⧸ (fibreIdeal A B' • (⊤ : Submodule B' M))) ≃ₗ[B']
      (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) :=
    (Submodule.quotEquivOfEq _ _ hsub).trans
      (Submodule.Quotient.restrictScalarsEquiv B' (fibreIdeal A B • (⊤ : Submodule B M)))
  rw [fibreDepth, Module.depth_eq_depth_of_linearEquiv _ e, Module.depth_eq_depth_map_algebraMap hs,
    IsLocalRing.map_maximalIdeal_of_surjective _ hs]
  rfl

end Algebra

section Fibre

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A point of the fibre `X_s` is closed if and only if it has no other specialization in the fibre. -/
theorem isClosed_singleton_fiber_iff (s : S) (z : f.fiber s) :
    IsClosed ({z} : Set (f.fiber s)) ↔
      ∀ y : X, f y = s → f.fiberι s z ⤳ y → y = f.fiberι s z := by
  have hemb := (f.fiberι s).isEmbedding
  constructor
  · intro hz y hy hzy
    obtain ⟨w, rfl⟩ : y ∈ Set.range (f.fiberι s) := by
      rw [Scheme.Hom.range_fiberι]
      exact hy
    have hzw : z ⤳ w := hemb.isInducing.specializes_iff.mp hzy
    have hw : w ∈ ({z} : Set (f.fiber s)) := hzw.mem_closed hz rfl
    rw [Set.mem_singleton_iff.mp hw]
  · intro h
    refine isClosed_of_closure_subset fun w hw ↦ ?_
    have hzw : z ⤳ w := specializes_iff_mem_closure.mpr hw
    refine Set.mem_singleton_iff.mpr (hemb.injective (h _ ?_ (hzw.map (f.fiberι s).continuous)))
    have : f.fiberι s w ∈ Set.range (f.fiberι s) := ⟨w, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this

variable {f} in
/-- The bound on the fibre depth at a point `x` of `X` with no other specialization in its fibre. -/
theorem HasRelativeDepthGT.le_sheafFibreDepth_of_forall {F : X.Modules} {n : ℕ}
    (h : HasRelativeDepthGT f F n) (x : X) (hx : ∀ y : X, f y = f x → x ⤳ y → y = x) :
    ((n + 1 : ℕ) : ℕ∞) ≤ sheafFibreDepth f F x := by
  have hz : IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
    rw [isClosed_singleton_fiber_iff, Scheme.Hom.fiberι_asFiber]
    exact hx
  have h1 := h.le_sheafFibreDepth hz
  rwa [Scheme.Hom.fiberι_asFiber] at h1

/-- At a point where the stalk is zero the fibre depth is infinite. -/
theorem sheafFibreDepth_eq_top (F : X.Modules) (x : X) (h : Subsingleton (F.presheaf.stalk x)) :
    sheafFibreDepth f F x = ⊤ := by
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Subsingleton (F.presheaf.stalk x ⧸ (fibreIdeal (S.presheaf.stalk (f x))
    (X.presheaf.stalk x) • (⊤ : Submodule (X.presheaf.stalk x) (F.presheaf.stalk x)))) := inferInstance
  exact Module.depth_eq_top_of_subsingleton _

end Fibre

section Twist

variable {X S : Scheme.{u}} (f : X ⟶ S) (L F : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The stalk of a twist. -/
def twistPowStalkEquiv (m : ℤ) (x : X) :
    ((twistPow L F m).presheaf.stalk x) ≃ₗ[X.presheaf.stalk x] (F.presheaf.stalk x) :=
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (tensorPowScheme X L m) :=
    (Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L m).toAlgebraicGeometry
  Stacks.Divisors.tensorInvertibleStalkEquiv F (tensorPowScheme X L m) x

theorem sheafFibreDepth_twistPow (m : ℤ) (x : X) :
    sheafFibreDepth f (twistPow L F m) x = sheafFibreDepth f F x := by
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  exact fibreDepth_congr (twistPowStalkEquiv L F m x)

variable {F} in
theorem isFlatOver_twistPow (hF : IsFlatOver f.toLRSHom.toShHom F) (m : ℤ) :
    IsFlatOver f.toLRSHom.toShHom (twistPow L F m) := by
  intro x
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let : Module A (F.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  let : Module A ((twistPow L F m).presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (F.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A B ((twistPow L F m).presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A (F.presheaf.stalk x) := hF x
  have key : Module.Flat A ((twistPow L F m).presheaf.stalk x) :=
    Module.Flat.of_linearEquiv ((twistPowStalkEquiv L F m x).restrictScalars A)
  exact key

end Twist

section ClosedImmersion

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i] (F : X.Modules) (x : X)

/-- The stalk of `i_*F` at `i(x)` is the stalk of `F` at `x`, for a closed immersion `i`. -/
def pushforwardStalkAddEquiv :
    ((Scheme.Modules.pushforward i).obj F).presheaf.stalk (i x) ≃+ F.presheaf.stalk x :=
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u}
    (f := i.base) (i.isClosedEmbedding.isInducing) F.presheaf x
  (asIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.base F.presheaf
    x)).addCommGroupIsoToAddEquiv

theorem pushforwardStalkAddEquiv_smul (a : P.presheaf.stalk (i x))
    (m : ((Scheme.Modules.pushforward i).obj F).presheaf.stalk (i x)) :
    pushforwardStalkAddEquiv i F x (a • m) =
      (i.stalkMap x).hom a • pushforwardStalkAddEquiv i F x m := by
  let G : P.Modules := (Scheme.Modules.pushforward i).obj F
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf a
  let W : P.Opens := U ⊓ V
  have hW : i x ∈ W := ⟨hU, hV⟩
  let s' : Γ(G, W) := G.presheaf.map (homOfLE inf_le_left).op s
  let t' : Γ(P, W) := P.presheaf.map (homOfLE inf_le_right).op t
  have hs : G.presheaf.germ U (i x) hU s = G.presheaf.germ W (i x) hW s' :=
    (TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE inf_le_left) (i x) hW s).symm
  have ht : P.presheaf.germ V (i x) hV t = P.presheaf.germ W (i x) hW t' :=
    (TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE inf_le_right) (i x) hW t).symm
  have key (w : Γ(G, W)) : pushforwardStalkAddEquiv i F x (G.presheaf.germ W (i x) hW w) =
      F.presheaf.germ (i ⁻¹ᵁ W) x hW w :=
    TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat.{u} i.base F.presheaf W x hW w
  have h1 : P.presheaf.germ W (i x) hW t' • G.presheaf.germ W (i x) hW s' =
      G.presheaf.germ W (i x) hW (t' • s') :=
    (PresheafOfModules.germ_smul G.val (i x) W hW t' s').symm
  have h2 : (i.stalkMap x).hom (P.presheaf.germ W (i x) hW t') =
      X.presheaf.germ (i ⁻¹ᵁ W) x hW (i.app W t') := Scheme.Hom.germ_stalkMap_apply i W x hW t'
  rw [hs, ht, h1, key, key, h2]
  exact PresheafOfModules.germ_smul F.val x (i ⁻¹ᵁ W) hW (i.app W t') s'

variable {S : Scheme.{u}} (p : P ⟶ S)

/-- The fibre depth of `i_*F` at `i(x)` is that of `F` at `x`, for a closed immersion `i`. -/
theorem sheafFibreDepth_pushforward :
    sheafFibreDepth p ((Scheme.Modules.pushforward i).obj F) (i x) =
      sheafFibreDepth (i ≫ p) F x := by
  let A := S.presheaf.stalk (p (i x))
  let B' := P.presheaf.stalk (i x)
  let B := X.presheaf.stalk x
  let : Algebra A B' := (p.stalkMap (i x)).hom.toAlgebra
  let : Algebra B' B := (i.stalkMap x).hom.toAlgebra
  let : Algebra A B := ((i ≫ p).stalkMap x).hom.toAlgebra
  have : IsScalarTower A B' B := .of_algebraMap_eq' (by
    change ((i ≫ p).stalkMap x).hom = (i.stalkMap x).hom.comp (p.stalkMap (i x)).hom
    rw [Scheme.Hom.stalkMap_comp]
    rfl)
  let : Module B' (F.presheaf.stalk x) := Module.compHom _ (algebraMap B' B)
  have : IsScalarTower B' B (F.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  let e : ((Scheme.Modules.pushforward i).obj F).presheaf.stalk (i x) ≃ₗ[B'] F.presheaf.stalk x :=
    { pushforwardStalkAddEquiv i F x with map_smul' := pushforwardStalkAddEquiv_smul i F x }
  exact (fibreDepth_congr (A := A) (B := B') e).trans
    (fibreDepth_of_surjective (A := A) (B' := B') (B := B) (i.stalkMap_surjective x) _)

/-- The stalk of `i_*F` is zero at the points that are not in the image of the closed immersion `i`. -/
theorem subsingleton_stalk_pushforward_of_notMem_range (y : P) (hy : y ∉ Set.range i) :
    Subsingleton (((Scheme.Modules.pushforward i).obj F).presheaf.stalk y) := by
  let G : P.Modules := (Scheme.Modules.pushforward i).obj F
  refine subsingleton_of_forall_eq 0 fun m ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
  let V : P.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W : P.Opens := U ⊓ V
  have hW : y ∈ W := ⟨hU, hy⟩
  have hbot : i ⁻¹ᵁ W = ⊥ := by
    ext z
    simp only [Opens.map_coe, Set.mem_preimage, Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hz ↦ hz.2 ⟨z, rfl⟩
  have hsub : Subsingleton Γ(G, W) := by
    change Subsingleton Γ(F, i ⁻¹ᵁ W)
    rw [hbot]
    exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_iso (isZero_zero _)
      ((TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf X.ringCatSheaf).obj F)).uniqueUpToIso
        (isZero_zero _).isTerminal))
  rw [← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE inf_le_left : W ⟶ U) y hW s,
    hsub.elim (G.presheaf.map (homOfLE inf_le_left).op s) 0, map_zero]

/-- If the fibre depth of `F` is greater than `n` at the closed points of the fibres, the same is true for
`i_*F`. -/
theorem HasRelativeDepthGT.le_sheafFibreDepth_pushforward {n : ℕ}
    (h : HasRelativeDepthGT (i ≫ p) F n) (s : S) (z : p.fiber s)
    (hz : IsClosed ({z} : Set (p.fiber s))) :
    ((n + 1 : ℕ) : ℕ∞) ≤ sheafFibreDepth p ((Scheme.Modules.pushforward i).obj F) (p.fiberι s z) := by
  rw [isClosed_singleton_fiber_iff] at hz
  have hs : p (p.fiberι s z) = s := by
    have : p.fiberι s z ∈ Set.range (p.fiberι s) := ⟨z, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  by_cases hx : p.fiberι s z ∈ Set.range i
  · obtain ⟨x, hx⟩ := hx
    rw [← hx] at hz hs ⊢
    rw [sheafFibreDepth_pushforward]
    refine h.le_sheafFibreDepth_of_forall x fun y hy hxy ↦ ?_
    exact i.isClosedEmbedding.injective (hz (i y) (hy.trans hs) (hxy.map i.continuous))
  · rw [sheafFibreDepth_eq_top _ _ _ (subsingleton_stalk_pushforward_of_notMem_range i F _ hx)]
    exact le_top

end ClosedImmersion

section Split

open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleZeroIso)
open Stacks.RelativeVeryAmple (tensorModules tensorModulesMapIso tensorPowModuleCongr
  tensorPowModulePowIso)

variable {X P : Scheme.{u}}

/-- `(L^d)^(-q) ≅ L^(-dq)`. -/
def tensorPowNegPowIso (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (d q : ℕ) :
    tensorPowModule X (tensorPowModule X L (d : ℤ)) (-(q : ℤ)) ≅
      tensorPowModule X L (-((d : ℤ) * q)) :=
  Stacks.AlgebraicGeometry.ProjTwistTensorPow.isoOfTensorUnitIso X _ _
    (tensorPowModule X L ((d : ℤ) * q))
    (tensorModulesMapIso X (Iso.refl _) (tensorPowModulePowIso X L (d : ℤ) q).symm ≪≫
      tensorPowModuleAddIso X (tensorPowModule X L (d : ℤ)) (-(q : ℤ)) q ≪≫
      tensorPowModuleCongr X _ (neg_add_cancel _) ≪≫ tensorPowModuleZeroIso X _)
    (tensorPowModuleAddIso X L (-((d : ℤ) * q)) ((d : ℤ) * q) ≪≫
      tensorPowModuleCongr X _ (neg_add_cancel _) ≪≫ tensorPowModuleZeroIso X _)

/-- If `L^d ≅ i^*M`, then `F ⊗ L^(-b - dq) ≅ (F ⊗ L^(-b)) ⊗ i^*(M^(-q))`. -/
def twistPowSplitIso (i : X ⟶ P) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (M : P.Modules) [Stacks.Ample.IsInvertibleModule P M] (d : ℕ)
    (e : tensorPowModule X L (d : ℤ) ≅ (Scheme.Modules.pullback i).obj M) (F : X.Modules) (b q : ℕ) :
    twistPow L F (-(b : ℤ) + -((d : ℤ) * q)) ≅
      tensorModules X (twistPow L F (-(b : ℤ)))
        ((Scheme.Modules.pullback i).obj (tensorPowScheme P M (-(q : ℤ)))) :=
  have : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback i).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback i M
  let e₁ : tensorPowScheme X L (-(b : ℤ) + -((d : ℤ) * q)) ≅
      tensorModules X (tensorPowScheme X L (-(b : ℤ))) (tensorPowScheme X L (-((d : ℤ) * q))) :=
    ((Stacks.SheafOfModules.TensorPower.tensorPowerCoherence X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mulIso _ _).symm
  let e₂ : tensorPowScheme X L (-((d : ℤ) * q)) ≅
      (Scheme.Modules.pullback i).obj (tensorPowScheme P M (-(q : ℤ))) :=
    tensorPowSchemeIso L _ ≪≫ (tensorPowNegPowIso L d q).symm ≪≫
      (tensorPowSchemeIso (tensorPowModule X L (d : ℤ)) _).symm ≪≫
      Stacks.Algebraization.tensorPowSchemeCongr X e _ ≪≫
      (Stacks.Algebraization.pullbackTensorPowSchemeIso i M _).symm
  tensorModulesMapIso X (Iso.refl F) e₁ ≪≫
    (Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) F _ _).symm ≪≫
    tensorModulesMapIso X (Iso.refl _) e₂

end Split

end SGA.SGA2.ExposeXII
