/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import SGA.SGA4.ExposeVII.Cohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TorsionVanishingBound
import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# SGA 4, Exposé IX, 5.5 in the top degree

IX.5.5 says: to show that a half-exact functor `H` on `ℓ`-torsion sheaves vanishes, it is enough to test it on the sheaves
`f_* i_!(ℤ/ℓ)`, with `f : Y → X` finite and `i : U → Y` open. SGA's proof needs a filtration of every constructible sheaf (IX.2.5)
and EGA IV 8.12.6. Neither is in the repository.

This file proves the case that SGA uses in X.5.1: `H = H^N(X, -)`, where `N` is the top degree, that is, `H^{N+1}(X, K) = 0` for every
sheaf `K` killed by `n`. In the top degree, cohomology is right exact. So it is enough to test `H^N` on sheaves that generate. We take
the sheaves `u_!(ℤ/n)`, for `u : U → X` étale with `U` affine (`subsingleton_sheafH_of_shriekZMod`). The file `ExposeX/` that
proves X.5.1 then writes `u_!` as `f_* i_!`, by Zariski's main theorem.

* `epi_sigmaDesc_shriekZModHom`: a sheaf `M` killed by `n` is a quotient of a sum of sheaves `u_!(ℤ/n)`, `U` affine.
* `subsingleton_sheafH_of_epi_sigma`: in the top degree, `H^N(X, F) = 0` if `F` is a quotient of a sum of sheaves `P` killed by `n` with
  `H^N(X, P) = 0`. Here `X` is quasi-compact and quasi-separated, so that cohomology commutes with sums.
* `subsingleton_sheafH_of_shriekZMod`: the form of IX.5.5 in the top degree.
* `subsingleton_sheafH_of_pow`: from sheaves killed by `ℓ` to sheaves killed by a power of `ℓ` (half-exactness).

The sheaves `u_!(ℤ/n)` are sheaves of `ℤ`-modules here (`shriekZMod`). Sheaves of `ℤ`-modules are the same as abelian sheaves
(`etaleModuleUnderlyingAbelian_int_isEquivalence`); we write `E` for this equivalence.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

variable {X : Scheme.{u}} (n : ℕ)

/-- The structure morphism of an object of the small étale site is étale. -/
theorem etale_hom_of_etale (U : X.Etale) : Etale U.hom := U.prop

attribute [local instance] etale_hom_of_etale

theorem zmultiplesHom_natCast_eq_zero {A : Type (u + 1)} [AddCommGroup A] (a : A) (ha : n • a = 0) :
    zmultiplesHom A a n = 0 := by
  simpa [natCast_zsmul] using ha

/-- The `ℤ`-linear map `ℤ/n → A` that sends `1` to `a`, for `n • a = 0`. -/
noncomputable def zmodToLinearMap {A : Type (u + 1)} [AddCommGroup A] [Module ℤ A] (a : A) (ha : n • a = 0) :
    ULift.{u + 1} (ZMod n) →ₗ[ℤ] A where
  toFun x := ZMod.lift n ⟨zmultiplesHom A a, zmultiplesHom_natCast_eq_zero n a ha⟩ x.down
  map_add' x y := map_add _ x.down y.down
  map_smul' c x := by
    obtain rfl : ‹Module ℤ A› = AddCommGroup.toIntModule A := Subsingleton.elim _ _
    exact map_zsmul _ c x.down

theorem zmodToLinearMap_one {A : Type (u + 1)} [AddCommGroup A] [Module ℤ A] (a : A) (ha : n • a = 0) :
    zmodToLinearMap n a ha ⟨1⟩ = a := by
  change ZMod.lift n ⟨zmultiplesHom A a, zmultiplesHom_natCast_eq_zero n a ha⟩ (1 : ZMod n) = a
  rw [← Int.cast_one, ZMod.lift_coe]
  simp

/-- Sheaves of `ℤ`-modules on the small étale site have sums indexed by types of size `u + 1`. -/
theorem hasColimitsOfSize_etaleModulesInt : HasColimitsOfSize.{u + 1, u + 1} (EtaleModules.{u, 0} ℤ X) :=
  Sheaf.instHasColimitsOfSize

attribute [local instance] hasColimitsOfSize_etaleModulesInt

/-- The constant sheaf `ℤ/n` on the small étale site of `Y`, as a sheaf of `ℤ`-modules. -/
noncomputable abbrev constantZModModule (Y : Scheme.{u}) : EtaleModules.{u, 0} ℤ Y :=
  (constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} ℤ)).obj (ModuleCat.of ℤ (ULift.{u + 1} (ZMod n)))

/-- The sheaf `u_!(ℤ/n)` on `X`, for an étale `u : U ⟶ X`. -/
noncomputable abbrev shriekZMod (U : X.Etale) : EtaleModules.{u, 0} ℤ X :=
  (etaleModuleExtensionByZero.{u, 0} ℤ U.hom).obj (constantZModModule n U.left)

/-- `U`, seen in the small étale site of `X` through the small étale site of `U`. -/
noncomputable abbrev selfObj (U : X.Etale) : X.Etale :=
  (Scheme.Etale.smallEtaleCompose U.hom).obj (etaleSiteTerminal U.left)

/-- The map `u_!(ℤ/n) ⟶ M` that sends the unit section to a section `s` of `M` over `U` with `n • s = 0`. -/
noncomputable def shriekZModHom (U : X.Etale) (M : EtaleModules.{u, 0} ℤ X) (s : M.obj.obj (op (selfObj U))) (hs : n • s = 0) :
    shriekZMod n U ⟶ M :=
  ((etaleModuleExtensionByZeroAdj.{u, 0} ℤ U.hom).homEquiv _ _).symm
    (((constantSheafAdj U.left.smallEtaleTopology (ModuleCat.{u + 1} ℤ) (etaleSiteTerminalIsTerminal U.left)).homEquiv _ _).symm
      (ModuleCat.ofHom (zmodToLinearMap n s hs)))

/-- Two maps out of `M` that agree after `u_!(ℤ/n) ⟶ M` agree on the section `s`. -/
theorem app_eq_of_shriekZModHom_comp_eq {M M' : EtaleModules.{u, 0} ℤ X} (g h : M ⟶ M') (U : X.Etale)
    (s : M.obj.obj (op (selfObj U))) (hs : n • s = 0) (e : shriekZModHom n U M s hs ≫ g = shriekZModHom n U M s hs ≫ h) :
    g.hom.app (op (selfObj U)) s = h.hom.app (op (selfObj U)) s := by
  let adj₁ := etaleModuleExtensionByZeroAdj.{u, 0} ℤ U.hom
  let adj₂ := constantSheafAdj U.left.smallEtaleTopology (ModuleCat.{u + 1} ℤ) (etaleSiteTerminalIsTerminal U.left)
  let φ : ModuleCat.of ℤ (ULift.{u + 1} (ZMod n)) ⟶ ((sheafSections U.left.smallEtaleTopology (ModuleCat.{u + 1} ℤ)).obj
      (op (etaleSiteTerminal U.left))).obj ((etaleModuleRestriction.{u, 0} ℤ U.hom).obj M) :=
    ModuleCat.ofHom (zmodToLinearMap n s hs)
  have e₁ : (adj₂.homEquiv _ _).symm φ ≫ (etaleModuleRestriction.{u, 0} ℤ U.hom).map g =
      (adj₂.homEquiv _ _).symm φ ≫ (etaleModuleRestriction.{u, 0} ℤ U.hom).map h := by
    have := congrArg (adj₁.homEquiv _ _) e
    rwa [adj₁.homEquiv_naturality_right, adj₁.homEquiv_naturality_right, shriekZModHom, Equiv.apply_symm_apply] at this
  have e₂ : φ ≫ ((sheafSections _ _).obj (op (etaleSiteTerminal U.left))).map ((etaleModuleRestriction.{u, 0} ℤ U.hom).map g) =
      φ ≫ ((sheafSections _ _).obj (op (etaleSiteTerminal U.left))).map ((etaleModuleRestriction.{u, 0} ℤ U.hom).map h) := by
    have h₀ : (adj₂.homEquiv _ _) ((adj₂.homEquiv _ _).symm φ) = φ := Equiv.apply_symm_apply (adj₂.homEquiv _ _) φ
    have := congrArg (adj₂.homEquiv _ _) e₁
    rw [adj₂.homEquiv_naturality_right, adj₂.homEquiv_naturality_right, h₀] at this
    exact this
  have e₃ := congrArg (fun ψ => ψ.hom (ULift.up (1 : ZMod n))) e₂
  change (((sheafSections _ _).obj (op (etaleSiteTerminal U.left))).map ((etaleModuleRestriction.{u, 0} ℤ U.hom).map g)).hom
      (zmodToLinearMap n s hs ⟨1⟩) = (((sheafSections _ _).obj (op (etaleSiteTerminal U.left))).map
      ((etaleModuleRestriction.{u, 0} ℤ U.hom).map h)).hom (zmodToLinearMap n s hs ⟨1⟩) at e₃
  rw [zmodToLinearMap_one] at e₃
  exact e₃

/-- The pairs `(U, s)`: an affine scheme `U` étale over `X`, and a section `s` of `M` over `U`. -/
def AffineSections (M : EtaleModules.{u, 0} ℤ X) : Type (u + 1) :=
  Σ U : {U : X.Etale // IsAffine U.left}, (M.obj.obj (op (selfObj U.1)) : Type (u + 1))

/-- `selfObj U` is isomorphic to `U`. -/
noncomputable def selfObjIso (U : X.Etale) : selfObj U ≅ U :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by rw [Scheme.Etale.smallEtaleCompose_obj_hom]; rfl)

/-- A sheaf `M` of `ℤ`-modules killed by `n` is a quotient of the sum of the sheaves `u_!(ℤ/n)`, one for each affine `U` étale over
`X` and each section of `M` over `U`. -/
theorem epi_sigmaDesc_shriekZModHom (M : EtaleModules.{u, 0} ℤ X) (hM : ∀ (T : X.Etale) (x : M.obj.obj (op T)), n • x = 0) :
    Epi (Limits.Sigma.desc fun a : AffineSections M => shriekZModHom n a.1.1 M a.2 (hM _ a.2)) := by
  refine ⟨fun {M'} g h e => ?_⟩
  have key : ∀ a : AffineSections M, g.hom.app (op (selfObj a.1.1)) a.2 = h.hom.app (op (selfObj a.1.1)) a.2 := fun a =>
    app_eq_of_shriekZModHom_comp_eq n g h a.1.1 a.2 _ (by simpa using congrArg (Limits.Sigma.ι _ a ≫ ·) e)
  apply ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous (ModuleCat.{u + 1} ℤ) (Scheme.AffineEtale.topology X)
    X.smallEtaleTopology).map_injective
  ext V x
  let W := (Scheme.AffineEtale.Spec X).obj V.unop
  have hW : IsAffine W.left := inferInstanceAs (IsAffine (Scheme.Spec.obj V.unop.left))
  let ε := selfObjIso W
  revert x
  change ∀ x : M.obj.obj (op W), g.hom.app (op W) x = h.hom.app (op W) x
  intro x
  have hx : x = M.obj.map ε.inv.op (M.obj.map ε.hom.op x) := by
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, ε.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  change g.hom.app (op W) x = h.hom.app (op W) x
  rw [hx, NatTrans.naturality_apply g.hom, NatTrans.naturality_apply h.hom]
  exact congrArg _ (key ⟨⟨W, hW⟩, M.obj.map ε.hom.op x⟩)

/-! ### Cohomology in the top degree -/

/-- Abelian sheaves on the small étale site have sums indexed by types of size `u + 1`. -/
theorem hasColimitsOfSize_etaleAb : HasColimitsOfSize.{u + 1, u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  Sheaf.instHasColimitsOfSize

attribute [local instance] hasColimitsOfSize_etaleAb

/-- The vertex of a colimit of zero objects is zero. -/
theorem isZero_pt_of_isColimit {C J : Type*} [Category* C] [Category* J] [HasZeroMorphisms C] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) (h : ∀ j, IsZero (F.obj j)) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  exact hc.hom_ext fun j => (h j).eq_of_src _ _

/-- `H^N(X, ∐ P) = 0` if `H^N(X, P a) = 0` for all `a`, for `X` quasi-compact and quasi-separated: cohomology commutes with sums. -/
theorem subsingleton_sheafH_sigma [CompactSpace X] [QuasiSeparatedSpace X] {A : Type (u + 1)}
    (P : A → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (N : ℕ) (hP : ∀ a, Subsingleton (Sheaf.H.{u + 1} (P a) N)) :
    Subsingleton (Sheaf.H.{u + 1} (∐ P) N) := by
  let H := Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology N
  have hfin : ∀ S : Finset (Discrete A), IsZero (H.obj (∐ fun x : S => (Discrete.functor P).obj x)) := fun S =>
    isZero_pt_of_isColimit (isColimitOfPreserves H (coproductIsCoproduct _)) fun j => by
      exact @AddCommGrpCat.isZero_of_subsingleton (H.obj (P j.as.1.as)) (hP j.as.1.as)
  have := SGA.SGA4.ExposeVII.preservesColimitsOfShape_sheafH X N (Finset (Discrete A))
  have hc := isColimitOfPreserves H (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone P)
  exact AddCommGrpCat.subsingleton_of_isZero (isZero_pt_of_isColimit hc hfin)

/-- IX.5.5 in the top degree, abstract form: let `X` be quasi-compact and quasi-separated, and let `N` be a degree such that
`H^{N+1}(X, K) = 0` for every sheaf `K` killed by `n`. If `F` is a quotient of a sum of sheaves `P a` killed by `n` with
`H^N(X, P a) = 0`, then `H^N(X, F) = 0`. -/
theorem subsingleton_sheafH_of_epi_sigma [CompactSpace X] [QuasiSeparatedSpace X] {N : ℕ}
    (hN : ∀ K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, n • 𝟙 K = 0 → Subsingleton (Sheaf.H.{u + 1} K (N + 1)))
    {A : Type (u + 1)} (P : A → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hPn : ∀ a, n • 𝟙 (P a) = 0)
    (hP : ∀ a, Subsingleton (Sheaf.H.{u + 1} (P a) N)) {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (π : ∐ P ⟶ F) [Epi π] : Subsingleton (Sheaf.H.{u + 1} F N) := by
  have hsum : n • 𝟙 (∐ P) = 0 := Limits.Sigma.hom_ext _ _ fun a => by
    have : n • Limits.Sigma.ι P a = 0 := by
      rw [← Category.id_comp (Limits.Sigma.ι P a), ← Preadditive.nsmul_comp, hPn a, zero_comp]
    rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, this]
  have hK : n • 𝟙 (kernel π) = 0 := by
    rw [← cancel_mono (kernel.ι π), zero_comp, Preadditive.nsmul_comp, Category.id_comp,
      ← Category.comp_id (kernel.ι π), ← Preadditive.comp_nsmul, hsum, comp_zero]
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  have h₂ := subsingleton_sheafH_sigma P N hP
  have h₁ := hN _ hK
  have key : ∀ x : Sheaf.H.{u + 1} F N, x = 0 := fun x => by
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS x rfl (h₁.elim _ _)
    rw [← hx₂, h₂.elim x₂ 0, Abelian.Ext.zero_comp]
  exact ⟨fun x y => by rw [key x, key y]⟩

/-- The functor from sheaves of `ℤ`-modules to abelian sheaves is additive. -/
theorem additive_etaleModuleUnderlyingAbelian : (etaleModuleUnderlyingAbelian X ℤ).Additive :=
  ⟨fun {_ _ _ _} => by
    ext U : 3
    exact (forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}).map_add⟩

attribute [local instance] additive_etaleModuleUnderlyingAbelian

/-- IX.5.5, in the top degree: let `X` be quasi-compact and quasi-separated, `n > 0`, and `N` a degree such that `H^{N+1}(X, K) = 0` for
every abelian sheaf `K` killed by `n`. Suppose that `H^N(X, u_!(ℤ/n)) = 0` for every étale `u : U → X` with `U` affine. Then
`H^N(X, F) = 0` for every abelian sheaf `F` killed by `n`. (SGA: `H` any half-exact functor that commutes with filtered colimits, and the
test sheaves are the `f_* i_!(ℤ/ℓ)`; X.5.1 gets them from the `u_!(ℤ/n)` by Zariski's main theorem.) -/
theorem subsingleton_sheafH_of_shriekZMod [CompactSpace X] [QuasiSeparatedSpace X] {N : ℕ}
    (hN : ∀ K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, n • 𝟙 K = 0 → Subsingleton (Sheaf.H.{u + 1} K (N + 1)))
    (hU : ∀ U : X.Etale, IsAffine U.left →
      Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian X ℤ).obj (shriekZMod n U)) N))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : n • 𝟙 F = 0) :
    Subsingleton (Sheaf.H.{u + 1} F N) := by
  let E := etaleModuleUnderlyingAbelian X ℤ
  let M := E.objPreimage F
  let eM : E.obj M ≅ F := E.objObjPreimageIso F
  have hEM : n • 𝟙 (E.obj M) = 0 := by
    rw [← cancel_mono eM.hom, zero_comp, Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id eM.hom,
      ← Preadditive.comp_nsmul, hF, comp_zero]
  have hM : ∀ (T : X.Etale) (x : M.obj.obj (op T)), n • x = 0 :=
    (Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero (E.obj M)).2 hEM
  have := epi_sigmaDesc_shriekZModHom n M hM
  let P := fun a : AffineSections M => E.obj (shriekZMod n a.1.1)
  let π : ∐ P ⟶ F := (PreservesCoproduct.iso E _).inv ≫
    E.map (Limits.Sigma.desc fun a : AffineSections M => shriekZModHom n a.1.1 M a.2 (hM _ a.2)) ≫ eM.hom
  refine subsingleton_sheafH_of_epi_sigma n hN P (fun a => ?_) (fun a => hU _ a.1.2) π
  have h₀ : n • 𝟙 (ModuleCat.of ℤ (ULift.{u + 1} (ZMod n))) = 0 := by
    ext x
    simp [nsmul_eq_mul]
  exact Scheme.nsmul_id_obj_eq_zero E (Scheme.nsmul_id_obj_eq_zero (etaleModuleExtensionByZero.{u, 0} ℤ a.1.1.hom)
    (Scheme.nsmul_id_obj_eq_zero (constantSheaf a.1.1.left.smallEtaleTopology (ModuleCat.{u + 1} ℤ)) h₀))

/-! ### From `ℓ` to powers of `ℓ`, and the cohomological dimension -/

/-- If `H^N(X, K) = 0` for every sheaf `K` killed by `ℓ`, then `H^N(X, F) = 0` for every sheaf `F` killed by a power of `ℓ`. This uses
only that `H^N` is half-exact. -/
theorem subsingleton_sheafH_of_pow {ℓ N : ℕ}
    (h : ∀ K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, ℓ • 𝟙 K = 0 → Subsingleton (Sheaf.H.{u + 1} K N)) (k : ℕ) :
    ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, ℓ ^ k • 𝟙 F = 0 → Subsingleton (Sheaf.H.{u + 1} F N) := by
  induction k with
  | zero =>
    intro F hF
    rw [pow_zero, one_smul] at hF
    exact Sheaf.subsingleton_H_of_isZero ((IsZero.iff_id_eq_zero F).2 hF) N
  | succ k ih =>
    intro F hF
    let f := ℓ • 𝟙 F
    let S := ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have hK : ℓ • 𝟙 (kernel f) = 0 := by
      rw [← cancel_mono (kernel.ι f), zero_comp, Preadditive.nsmul_comp, Category.id_comp,
        ← Category.comp_id (kernel.ι f), ← Preadditive.comp_nsmul, kernel.condition]
    have hfac : (ℓ ^ k • 𝟙 F) ≫ f = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_succ, hF]
    have hI : ℓ ^ k • 𝟙 (cokernel (kernel.ι f)) = 0 := by
      rw [← cancel_epi (cokernel.π (kernel.ι f)), comp_zero, Preadditive.comp_nsmul, Category.comp_id,
        ← Category.id_comp (cokernel.π (kernel.ι f)), ← Preadditive.nsmul_comp, ← kernel.lift_ι f _ hfac, Category.assoc,
        cokernel.condition, comp_zero]
    have h₁ := h _ hK
    have h₃ := ih _ hI
    have key : ∀ x : Sheaf.H.{u + 1} F N, x = 0 := fun x => by
      obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x (h₃.elim _ _)
      rw [← hx₁, h₁.elim x₁ 0, Abelian.Ext.zero_comp]
    exact ⟨fun x y => by rw [key x, key y]⟩

/-- `cd_ℓ X ≤ d` as soon as `H^q(X, K) = 0` for every `q > d` and every sheaf `K` killed by `ℓ`. -/
theorem etaleCohomologicalDimensionAt_le_of_killed {ℓ d : ℕ}
    (h : ∀ K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, ℓ • 𝟙 K = 0 →
      ∀ q : ℕ, d < q → Subsingleton (Sheaf.H.{u + 1} K q)) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤ d :=
  (Scheme.etaleCohomologicalDimensionAt_le_iff _).2 fun k G hG q hq =>
    subsingleton_sheafH_of_pow (fun K hK => h K hK q (by exact_mod_cast hq)) k G
      ((Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero G).1 hG)

/-- If `cd_ℓ X ≤ D`, then `H^q(X, K) = 0` for every `q > D` and every sheaf `K` killed by `ℓ`. -/
theorem subsingleton_sheafH_of_etaleCohomologicalDimensionAt_le {ℓ D : ℕ}
    (hD : Scheme.etaleCohomologicalDimensionAt ℓ X ≤ D) (K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hK : ℓ • 𝟙 K = 0) (q : ℕ) (hq : D < q) : Subsingleton (Sheaf.H.{u + 1} K q) :=
  ((Scheme.etaleCohomologicalDimensionAt_le_iff _).1 hD 1) K
    ((Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero K).2 (by rwa [pow_one])) q (by exact_mod_cast hq)

/-- Descending induction on the degree, with IX.5.5 in the top degree: let `X` be quasi-compact and quasi-separated, and suppose that
`cd_ℓ X` is finite. If `H^N(X, u_!(ℤ/ℓ)) = 0` for every `N > d` and every étale `u : U → X` with `U` affine, then `cd_ℓ X ≤ d`. -/
theorem etaleCohomologicalDimensionAt_le_of_shriekZMod [CompactSpace X] [QuasiSeparatedSpace X] {ℓ d : ℕ}
    (hfin : Scheme.etaleCohomologicalDimensionAt ℓ X < ⊤)
    (hU : ∀ N : ℕ, d < N → ∀ U : X.Etale, IsAffine U.left →
      Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian X ℤ).obj (shriekZMod ℓ U)) N)) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤ d := by
  obtain ⟨D, hD⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
  let V : ℕ → Prop := fun m => ∀ K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, ℓ • 𝟙 K = 0 →
    ∀ q : ℕ, d + m < q → Subsingleton (Sheaf.H.{u + 1} K q)
  have hstep : ∀ m, V (m + 1) → V m := fun m hm K hK q hq => by
    rcases Nat.lt_or_ge (d + m + 1) q with hq' | hq'
    · exact hm K hK q (by omega)
    · obtain rfl : q = d + m + 1 := by omega
      exact subsingleton_sheafH_of_shriekZMod ℓ (fun K' hK' => hm K' hK' _ (by omega))
        (hU (d + m + 1) (by omega)) K hK
  have hall : ∀ j, V (D - j) := by
    intro j
    induction j with
    | zero => exact fun K hK q hq => subsingleton_sheafH_of_etaleCohomologicalDimensionAt_le hD.symm.le K hK q (by omega)
    | succ j ih =>
      rcases Nat.eq_zero_or_pos (D - j) with h0 | hpos
      · rwa [show D - (j + 1) = D - j by omega]
      · exact hstep _ (by rwa [show D - (j + 1) + 1 = D - j by omega])
  exact etaleCohomologicalDimensionAt_le_of_killed fun K hK q hq => hall D K hK q (by omega)

end SGA.SGA4.ExposeIX
