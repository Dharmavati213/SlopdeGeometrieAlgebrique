/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.GradedExtension
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafKer
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Quasicoherent
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree

/-!
# The obstruction to extending a morphism lives on `Y₀` (III.5.2–III.5.4)

SGA 1 III.5.4: let `gₙ : Yₙ ⟶ Xₙ₊₁` be an `Sₙ₊₁`-morphism, `X` smooth. The obstruction to extending it
to `Yₙ₊₁` is a class in `H¹(Y₀, 𝒢)`, `𝒢 = ℋom(g₀^* Ω_{X₀/S₀}, grⁿ⁺¹(𝒪_Y))`. `ExtensionObstruction.lean`
has the class on `Yₙ₊₁`. Here it is moved to `Y₀`.

* `conormalSheafIsoOnReduction`: the conormal sheaf of `Y` in `Y'` is the direct image of the module
  `conormalOnReduction` on `Y₀` (SGA's `grⁿ⁺¹(𝒪_Y)`), if the ideals of `Y₀` and of `Y` in `Y'` have
  product zero.
* `extensionObstructionOn`, `extensionObstructionOn_eq_zero_iff`: the class on a closed subscheme.
* `reducedExtensionObstruction`, `reducedExtensionObstruction_eq_zero_iff`: III.5.4.
* `pullbackTangentIso`: `g^* 𝔤 ≅ ℋom(g^* Ω, 𝒪)`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-! ### The obstruction to extending a morphism lives on `Y₀` -/

section Conormal

variable {Y₀ Y Y' : Scheme.{u}} (u : Y ⟶ Y') [IsClosedImmersion u] (w : Y₀ ⟶ Y)
  [IsClosedImmersion w]

/-- Sections killed on `Y₀` and on `Y` have product zero, if the product of the ideals is zero. -/
lemma mul_eq_zero_of_ker_mul_ker (h : (w ≫ u).ker * u.ker = ⊥) (U : Y'.Opens) (a x : Γ(Y', U))
    (ha : (w ≫ u).app U a = 0) (hx : u.app U x = 0) : a * x = 0 := by
  refine TopCat.Presheaf.section_ext Y'.sheaf U _ _ fun y hy ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ := Y'.isBasis_affineOpens.exists_subset_of_mem_open hy U.2
  let V' : Y'.affineOpens := ⟨V, hV⟩
  have key : Y'.presheaf.map (homOfLE hVU).op (a * x) = 0 := by
    rw [map_mul]
    have h₁ : Y'.presheaf.map (homOfLE hVU).op a ∈ (w ≫ u).ker.ideal V' := by
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
      have := ConcreteCategory.congr_hom ((w ≫ u).naturality (homOfLE hVU).op) a
      refine this.trans ?_
      change (Y₀.presheaf.map _) ((w ≫ u).app U a) = 0
      rw [ha, map_zero]
    have h₂ : Y'.presheaf.map (homOfLE hVU).op x ∈ u.ker.ideal V' := by
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
      have := ConcreteCategory.congr_hom (u.naturality (homOfLE hVU).op) x
      refine this.trans ?_
      change (Y.presheaf.map _) (u.app U x) = 0
      rw [hx, map_zero]
    have h₃ := Ideal.mul_mem_mul h₁ h₂
    have h₄ : ((w ≫ u).ker * u.ker).ideal V' = ⊥ := by rw [h]; rfl
    exact (Ideal.mem_bot).mp (h₄ ▸ h₃)
  have := congrArg (Y'.presheaf.germ V y hyV) key
  rw [map_zero] at this
  change Y'.presheaf.germ U y hy (a * x) = Y'.presheaf.germ U y hy 0
  rw [map_zero, ← this]
  exact (ConcreteCategory.congr_hom (Y'.presheaf.germ_res (homOfLE hVU) y hyV) (a * x)).symm

/-- The ideal sheaf of `Y` in `Y'` is the direct image of a module on `Y₀`, if the product of the
ideals of `Y₀` and `Y` is zero. -/
lemma isIso_unit_idealSheaf (h : (w ≫ u).ker * u.ker = ⊥) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (w ≫ u)).unit.app
      (Stacks.ClosedImmersion.idealSheaf u.toLRSHom.toShHom)) := by
  refine Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero (w ≫ u) _ fun U a ha m ↦ ?_
  let ι := Stacks.ClosedImmersion.idealSheafι u.toLRSHom.toShHom
  refine Stacks.ClosedImmersion.injective_idealSheafι_val_app u.toLRSHom.toShHom U ?_
  have hm : u.app U (ι.val.app (op U) m) = 0 :=
    (Stacks.ClosedImmersion.mem_range_idealSheafι_val_app_iff u.toLRSHom.toShHom U _).mp ⟨m, rfl⟩
  refine ((ι.val.app (op U)).hom.map_smul a m).trans ?_
  refine (mul_eq_zero_of_ker_mul_ker u w h U a _ ha hm).trans ?_
  exact (map_zero (ι.val.app (op U)).hom).symm

/-- III.5.3: the module `grⁿ⁺¹(𝒪_Y)` on `Y₀`, for the first-order thickening `u : Y ⟶ Y'` and the
closed subscheme `w : Y₀ ⟶ Y` (SGA: `Y = Yₙ`, `Y' = Yₙ₊₁`): the restriction to `Y₀` of the ideal sheaf
of `Y` in `Y'`. -/
noncomputable def conormalOnReduction : Y₀.Modules :=
  (Scheme.Modules.pullback (w ≫ u)).obj (Stacks.ClosedImmersion.idealSheaf u.toLRSHom.toShHom)

/-- III.5.3: the conormal sheaf of `Yₙ` in `Yₙ₊₁` is the direct image of `grⁿ⁺¹(𝒪_Y)` from `Y₀`. The
hypotheses say `(Iⁿ⁺¹)² = 0` and `I · Iⁿ⁺¹ = 0` on `Yₙ₊₁`. -/
noncomputable def conormalSheafIsoOnReduction (hsq : u.ker ^ 2 = ⊥)
    (h : (w ≫ u).ker * u.ker = ⊥) :
    Stacks.Conormal.conormalSheaf u ≅
      (Scheme.Modules.pushforward w).obj (conormalOnReduction u w) :=
  Scheme.Hom.conormalSheafIsoPushforward u hsq w _
    (@asIso _ _ _ _ _ (isIso_unit_idealSheaf u w h))

end Conormal

section Obstruction

variable {S X Z Z' W : Scheme.{u}} (f : X ⟶ S) (u : Z ⟶ Z') [IsClosedImmersion u] (h : Z ⟶ X)
  (ι : W ⟶ Z) (N : W.Modules) [IsClosedImmersion (ι ≫ u)]
  (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)

/-- III.5.4, the comparison of the two groups: if the conormal sheaf of `Z` in `Z'` is the direct
image of a module `N` on the closed subscheme `W` of `Z`, then
`H¹(Z', u_* 𝒢) ≅ H¹(W, ℋom((ι ≫ h)^* Ω_{X/S}, N))`. -/
noncomputable def extensionCohomologyEquiv :
    sheafCohomologyOne.{u, u} Z'.carrier (extensionGroupSheaf f u h) ≃+
      (Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
        ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N).H 1 :=
  (Stacks.Thickenings.sheafCohomologyOneExtEquiv Z'.carrier _).addCommGroupIsoToAddEquiv.trans <|
    (sheafHAddEquiv_extensionGroupSheaf f u h ι N e
      (Stacks.SheafOfModules.canonicalSheafHom _ _) 1).trans
    (Scheme.Modules.H.addEquivSheafH _ 1).symm

variable [Smooth f] (p' : Z' ⟶ S) (hsq : u.ker ^ 2 = ⊥) (hh : h ≫ f = u ≫ p')

/-- III.5.4: the obstruction class to extending `h : Z ⟶ X` to `Z'`, in the cohomology of the closed
subscheme `W` (SGA: `Z = Yₙ`, `Z' = Yₙ₊₁`, `W = Y₀`). -/
noncomputable def extensionObstructionOn :
    (Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N).H 1 :=
  extensionCohomologyEquiv f u h ι N e (extensionObstruction f p' u h hsq hh)

/-- III.5.4: the class `extensionObstructionOn` vanishes if and only if `h` extends. -/
theorem extensionObstructionOn_eq_zero_iff :
    extensionObstructionOn f u h ι N e p' hsq hh = 0 ↔ ∃ g : Z' ⟶ X, g ≫ f = p' ∧ u ≫ g = h := by
  rw [extensionObstructionOn, EmbeddingLike.map_eq_zero_iff]
  exact extensionObstruction_eq_zero_iff f p' u h hsq hh

end Obstruction

section ChangeOfModule

open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules)

variable {X Y : Scheme.{u}}

/-- The cohomology of `ℋom(M, N)` depends on `M` only up to isomorphism. -/
noncomputable def sheafHomModulesHEquivLeft {M M' : X.Modules} (E : M ≅ M') (N : X.Modules)
    (n : ℕ) :
    (sheafHomModules M N).H n ≃+ (sheafHomModules M' N).H n :=
  (Scheme.Modules.H.addEquivSheafH _ n).trans <|
    (Stacks.Thickenings.cohomologyEquivOfIso
      ((SheafOfModules.toSheaf X.ringCatSheaf).mapIso
        (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft E
          (Stacks.SheafOfModules.canonicalSheafHom _ N)
          (Stacks.SheafOfModules.canonicalSheafHom _ N))) n).trans <|
    (Scheme.Modules.H.addEquivSheafH _ n).symm

/-- `g^* 𝔤 ≅ ℋom(g^* Ω, 𝒪)` for `X` smooth over `S`, where `𝔤 = ℋom(Ω, 𝒪)` is the tangent sheaf:
the last formula of III.5.2. -/
noncomputable def pullbackTangentIso {S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (g : Y ⟶ X) :
    (Scheme.Modules.pullback g).obj (sheafHomModules (Scheme.Hom.relativeDifferentials f)
        (SheafOfModules.unit X.ringCatSheaf)) ≅
      sheafHomModules ((Scheme.Modules.pullback g).obj (Scheme.Hom.relativeDifferentials f))
        (SheafOfModules.unit Y.ringCatSheaf) :=
  ((Scheme.Modules.modulePullbackIso g).symm.app _) ≪≫
    (@asIso _ _ _ _ (Stacks.Chow.pullbackDualMap g (Scheme.Hom.relativeDifferentials f))
        (Stacks.Chow.pullbackDualMap_isIso g (Scheme.Hom.relativeDifferentials f)
          (Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f)) :
      (RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom).obj
        (sheafHomModules (Scheme.Hom.relativeDifferentials f)
          (SheafOfModules.unit X.ringCatSheaf)) ≅
      sheafHomModules ((RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom).obj
        (Scheme.Hom.relativeDifferentials f)) (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
    AlgebraicGeometry.SheafHom.objIsoOfIsoLeft ((Scheme.Modules.modulePullbackIso g).app _)
      (Stacks.SheafOfModules.canonicalSheafHom _ (SheafOfModules.unit Y.ringCatSheaf))
      (Stacks.SheafOfModules.canonicalSheafHom _ (SheafOfModules.unit Y.ringCatSheaf))

end ChangeOfModule

section Reduction

open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules)

variable {S' S₀ X' X₀ Y₀ Y Y' : Scheme.{u}} {p' : X' ⟶ S'} [Smooth p'] {s : S₀ ⟶ S'}
  {p₀ : X₀ ⟶ S₀} {jX : X₀ ⟶ X'} (hX : IsPullback jX p₀ p' s)
  (u : Y ⟶ Y') [IsClosedImmersion u] (w : Y₀ ⟶ Y) [IsClosedImmersion w]
  (h : Y ⟶ X') (g₀ : Y₀ ⟶ X₀) (hg₀ : g₀ ≫ jX = w ≫ h)

/-- The inverse images on `Y₀` of `Ω_{X₀/S₀}` and of `Ω_{X'/S'}` agree. -/
noncomputable def pullbackDifferentialsReductionIso :
    (Scheme.Modules.pullback (w ≫ h)).obj (Scheme.Hom.relativeDifferentials p') ≅
      (Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀) :=
  (Scheme.Modules.pullbackCongr hg₀.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp g₀ jX).app _).symm ≪≫
    (Scheme.Modules.pullback g₀).mapIso (pullbackRelativeDifferentialsIsoOfIsPullback hX)

variable (q' : Y' ⟶ S') (hsq : u.ker ^ 2 = ⊥) (hmul : (w ≫ u).ker * u.ker = ⊥)
  (hh : h ≫ p' = u ≫ q')

/-- III.5.4: the obstruction class in `H¹(Y₀, 𝒢)`, `𝒢 = ℋom(g₀^* Ω_{X₀/S₀}, grⁿ⁺¹(𝒪_Y))`, to extending
`h : Y ⟶ X'` to `Y'`. Here `S' = Sₙ₊₁`, `X' = Xₙ₊₁`, `Y = Yₙ`, `Y' = Yₙ₊₁`, `h` is `gₙ`, and
`grⁿ⁺¹(𝒪_Y)` is `conormalOnReduction u w`. -/
noncomputable def reducedExtensionObstruction :
    (sheafHomModules ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀))
      (conormalOnReduction u w)).H 1 :=
  sheafHomModulesHEquivLeft (pullbackDifferentialsReductionIso hX w h g₀ hg₀)
    (conormalOnReduction u w) 1
    (extensionObstructionOn p' u h w (conormalOnReduction u w)
      (conormalSheafIsoOnReduction u w hsq hmul) q' hsq hh)

/-- III.5.4: let `S'` be a scheme, `X'` smooth over `S'`, `S₀ ⟶ S'` a morphism and
`X₀ = X' ×_{S'} S₀`. Let `u : Y ⟶ Y'` be a closed immersion of `S'`-schemes with ideal `J` and `Y₀` a
closed subscheme of `Y` with ideal `I` in `Y'`, such that `J² = 0` and `I J = 0`. Let `h : Y ⟶ X'` be
an `S'`-morphism which induces `g₀ : Y₀ ⟶ X₀`. The class `reducedExtensionObstruction` in
`H¹(Y₀, ℋom(g₀^* Ω_{X₀/S₀}, J))` vanishes if and only if `h` extends to an `S'`-morphism `Y' ⟶ X'`.

SGA's case is `S' = Sₙ₊₁`, `X' = Xₙ₊₁`, `Y = Yₙ`, `Y' = Yₙ₊₁`, where `I` is generated by `𝓘` and
`J = 𝓘ⁿ⁺¹`. Differences from SGA: `X'` is smooth everywhere (SGA: at the points of `g₀(Y₀)`); the
last formula `𝒢 = g₀^* 𝔤 ⊗ grⁿ⁺¹` is proved for `grⁿ⁺¹ = 𝒪` only (`pullbackTangentIso`). The
assertion on all the extensions is `exists_simplyTransitive_addAction_globalRelativeExtensions`. -/
theorem reducedExtensionObstruction_eq_zero_iff :
    reducedExtensionObstruction hX u w h g₀ hg₀ q' hsq hmul hh = 0 ↔
      ∃ g : Y' ⟶ X', g ≫ p' = q' ∧ u ≫ g = h := by
  rw [reducedExtensionObstruction, EmbeddingLike.map_eq_zero_iff]
  exact extensionObstructionOn_eq_zero_iff p' u h w _ _ q' hsq hh

end Reduction

end SGA.SGA1.ExposeIII
