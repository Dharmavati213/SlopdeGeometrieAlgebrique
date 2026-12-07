/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChangeStalk
import SGA.Foundations.Analytic.ModulesPushforwardFinite
import SGA.Foundations.Analytic.ModulesStalkFree
import SGA.Foundations.Analytic.FiberPushout

/-!
# The comparison `φP^* (i_* 𝒪_X) → i'_* 𝒪_{X'}` and a stalkwise criterion for it to be invertible

For a commutative square of locally ringed spaces
```
X' --i'--> P'
|φX        |φP
v          v
X  --i-->  P
```
(`w : i' ≫ φP = φX ≫ i`), the *direct image comparison*
`θ : φP^* (i_* 𝒪_X) ⟶ i'_* 𝒪_{X'}` (`LocallyRingedSpace.Modules.directImageComparison w`) is the
adjoint, for `φP^* ⊣ φP_*`, of `i_* (φX^♯) : i_* 𝒪_X ⟶ i_* φX_* 𝒪_{X'} = φP_* i'_* 𝒪_{X'}`. For a
finite morphism `i = f : X' → X` of `ℂ`-schemes and the comparison morphisms `φ : X^an → X`, this is
the morphism `(f_* 𝒪_{X'})^an → (f^an)_* 𝒪_{X'^an}` of SGA 1 XII.4.

Stalkwise criterion (`LocallyRingedSpace.Modules.isIso_directImageComparison`): suppose `i'` is
closed with finite fibres and `X'` is Hausdorff, so that
`(i'_* 𝒪_{X'})_{x'} = ∏_{i'(y) = x'} 𝒪_{X',y}` (`stalkDirectImageUnitToPi`). If at every `x'`
there is an open `V ∋ φP(x')` with `A = Γ(V, 𝒪_P)`, `B = Γ(i⁻¹ V, 𝒪_X)`, `K = 𝒪_{P',x'}` such
that
* `B → (φP^* i_* 𝒪_X)_{x'}` is a base change along `A → K` (e.g. `i_* 𝒪_X` quasi-coherent and
  `V` affine), and
* the square `A → B → ∏_{i'(y) = x'} 𝒪_{X',y}`, `A → K → ∏_{i'(y) = x'} 𝒪_{X',y}` is a pushout
  (`K ⊗_A B ≅ ∏_{i'(y) = x'} 𝒪_{X',y}`),
then `θ` is an isomorphism. Both base changes of `B` to `K` are then identified by the stalk of `θ`
(`IsBaseChange.bijective_of_comp_eq`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

/-- If `g : B → P` and `ψ : B → L` are both base changes of `B` along `A → K`, a `K`-linear map
`F : P → L` with `F ∘ g = ψ` is bijective. -/
lemma IsBaseChange.bijective_of_comp_eq {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {B P L : Type*} [AddCommGroup B] [Module A B] [AddCommGroup P] [Module A P] [Module K P]
    [IsScalarTower A K P] [AddCommGroup L] [Module A L] [Module K L] [IsScalarTower A K L]
    {g : B →ₗ[A] P} {ψ : B →ₗ[A] L} (hg : IsBaseChange K g) (hψ : IsBaseChange K ψ)
    (F : P →ₗ[K] L) (h : ∀ b, F (g b) = ψ b) : Function.Bijective F := by
  have key : ∀ z, F (hg.equiv z) = hψ.equiv z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul k b => rw [hg.equiv_tmul, hψ.equiv_tmul, map_smul, h]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hF : (F : P → L) = hψ.equiv ∘ hg.equiv.symm := by
    funext p
    simp only [Function.comp_apply, ← key, LinearEquiv.apply_symm_apply]
  rw [hF]
  exact hψ.equiv.bijective.comp hg.equiv.symm.bijective

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

open SheafOfModules

section Comparison

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'} (w : i' ≫ φP = φX ≫ i)

/-- The adjoint `i_* 𝒪_X ⟶ φP_* i'_* 𝒪_{X'}` of the direct image comparison: the direct image along
`i` of `φX^♯ : 𝒪_X ⟶ φX_* 𝒪_{X'}`, followed by `i_* φX_* = (φX ≫ i)_* = (i' ≫ φP)_* = φP_* i'_*`. -/
def directImageComparisonAdjoint :
    (pushforward i).obj (unit X.ringCatSheaf) ⟶
      (pushforward φP).obj ((pushforward i').obj (unit X'.ringCatSheaf)) :=
  (pushforward i).map (unitToPushforwardObjUnit φX.toRingCatSheafHom) ≫
    (pushforwardCongr w.symm).hom.app (unit X'.ringCatSheaf)

/-- The direct image comparison `θ : φP^* (i_* 𝒪_X) ⟶ i'_* 𝒪_{X'}` of a commutative square
`i' ≫ φP = φX ≫ i`: the adjoint of `directImageComparisonAdjoint w`. -/
def directImageComparison :
    (pullback φP).obj ((pushforward i).obj (unit X.ringCatSheaf)) ⟶
      (pushforward i').obj (unit X'.ringCatSheaf) :=
  ((pullbackPushforwardAdjunction φP).homEquiv _ _).symm (directImageComparisonAdjoint w)

lemma unit_comp_pushforward_map_directImageComparison :
    (pullbackPushforwardAdjunction φP).unit.app ((pushforward i).obj (unit X.ringCatSheaf)) ≫
        (pushforward φP).map (directImageComparison w) = directImageComparisonAdjoint w :=
  ((pullbackPushforwardAdjunction φP).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- On sections over `V`, the adjoint of the comparison is `φX^♯`, transported from
`φX⁻¹ (i⁻¹ V)` to `i'⁻¹ (φP⁻¹ V)`. -/
lemma directImageComparisonAdjoint_val_app (V : (Opens P)ᵒᵖ)
    (s : X.presheaf.obj (op ((Opens.map i.base).obj V.unop))) :
    (directImageComparisonAdjoint w).val.app V s =
      X'.presheaf.map (eqToHom (by
        change op ((Opens.map (φX ≫ i).base).obj V.unop) =
          op ((Opens.map (i' ≫ φP).base).obj V.unop)
        rw [w]))
        (φX.c.app (op ((Opens.map i.base).obj V.unop)) s) := by
  have h₁ := pushforwardCongr_hom_app_val_app w.symm (unit X'.ringCatSheaf) V
    (φX.c.app (op ((Opens.map i.base).obj V.unop)) s)
  exact h₁

/-- On the germ at `x'` of the image of a section `s` of `i_* 𝒪_X` under the unit of
`φP^* ⊣ φP_*`, the stalk of the comparison is the germ of `φX^♯ s`. -/
lemma stalkMap_directImageComparison_germ_unit (x' : P') (V : Opens P) (hx' : φP.base x' ∈ V)
    (s : ((pushforward i).obj (unit X.ringCatSheaf)).val.obj (op V)) :
    stalkMap (directImageComparison w) x'
      (((pullback φP).obj ((pushforward i).obj (unit X.ringCatSheaf))).presheaf.germ
        ((Opens.map φP.base).obj V) x' hx'
        (((pullbackPushforwardAdjunction φP).unit.app
          ((pushforward i).obj (unit X.ringCatSheaf))).val.app (op V) s)) =
      ((pushforward i').obj (unit X'.ringCatSheaf)).presheaf.germ ((Opens.map φP.base).obj V) x'
        hx' ((directImageComparisonAdjoint w).val.app (op V) s) := by
  rw [stalkMap_germ]
  exact congrArg _ (congrArg (fun φ ↦ φ.val.app (op V) s)
    (unit_comp_pushforward_map_directImageComparison w))

/-- On sections over `V`, the adjoint of the comparison is the ring homomorphism `φX^♯`
transported from `φX⁻¹ (i⁻¹ V)` to `i'⁻¹ (φP⁻¹ V)`. -/
def directImageComparisonAdjointRingHom (V : Opens P) :
    X.presheaf.obj (op ((Opens.map i.base).obj V)) →+*
      X'.presheaf.obj (op ((Opens.map i'.base).obj ((Opens.map φP.base).obj V))) :=
  (φX.c.app (op ((Opens.map i.base).obj V)) ≫ X'.presheaf.map (eqToHom (by
    change op ((Opens.map (φX ≫ i).base).obj V) = op ((Opens.map (i' ≫ φP).base).obj V)
    rw [w]))).hom

lemma directImageComparisonAdjoint_val_app_eq (V : Opens P)
    (s : X.presheaf.obj (op ((Opens.map i.base).obj V))) :
    (directImageComparisonAdjoint w).val.app (op V) s = directImageComparisonAdjointRingHom w V s :=
  directImageComparisonAdjoint_val_app w (op V) s

lemma injective_directImageComparisonAdjointRingHom (V : Opens P)
    (h : Function.Injective (φX.c.app (op ((Opens.map i.base).obj V)))) :
    Function.Injective (directImageComparisonAdjointRingHom w V) :=
  (ConcreteCategory.bijective_of_isIso (X'.presheaf.map (eqToHom (by
    change op ((Opens.map (φX ≫ i).base).obj V) = op ((Opens.map (i' ≫ φP).base).obj V)
    rw [w])))).1.comp h

end Comparison

section Stalks

variable {X' P' : LocallyRingedSpace.{u}} (i' : X' ⟶ P')

/-- The stalk of `i'_* 𝒪_{X'}` at `x'` maps to the product of the local rings of `X'` at the points
of the fibre `i'⁻¹(x')`; it is bijective for `i'` closed with finite fibres and `X'` Hausdorff
(`bijective_stalkDirectImageUnitToPi`). -/
def stalkDirectImageUnitToPi (x' : P') :
    ((pushforward i').obj (unit X'.ringCatSheaf)).presheaf.stalk x' →+
      ∀ y : i'.base ⁻¹' {x'}, X'.presheaf.stalk y.1 :=
  AddMonoidHom.pi fun y ↦ (stalkUnitLinearEquiv y.1).toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom
      (fun y : i'.base ⁻¹' {x'} ↦ (presheaf (unit X'.ringCatSheaf)).stalk y.1) y).comp
      (TopCat.Presheaf.stalkPushforwardToPiAb i'.base (presheaf (unit X'.ringCatSheaf)) x').hom)

lemma stalkDirectImageUnitToPi_germ (x' : P') (W : Opens P') (hx : x' ∈ W)
    (s : X'.presheaf.obj (op ((Opens.map i'.base).obj W))) (y : i'.base ⁻¹' {x'}) :
    stalkDirectImageUnitToPi i' x'
        (((pushforward i').obj (unit X'.ringCatSheaf)).presheaf.germ W x' hx s) y =
      X'.presheaf.germ ((Opens.map i'.base).obj W) y.1 (mem_map_obj_of_mem_fiber hx y) s := by
  change stalkUnitLinearEquiv y.1 ((TopCat.Presheaf.stalkPushforwardToPiAb i'.base
    (presheaf (unit X'.ringCatSheaf)) x').hom
      ((i'.base _* presheaf (unit X'.ringCatSheaf)).germ W x' hx s) y) = _
  rw [TopCat.Presheaf.stalkPushforwardToPiAb_germ]
  exact stalkUnitLinearEquiv_germ _ _ _ _

lemma stalkDirectImageUnitToPi_smul (x' : P') (a : P'.presheaf.stalk x')
    (t : ((pushforward i').obj (unit X'.ringCatSheaf)).presheaf.stalk x') :
    stalkDirectImageUnitToPi i' x' (a • t) =
      fiberStalkMap i' x' a * stalkDirectImageUnitToPi i' x' t := by
  obtain ⟨W, hW, a, rfl⟩ := P'.presheaf.exists_germ_eq a
  obtain ⟨W', hle, hW', t, rfl⟩ :=
    ((pushforward i').obj (unit X'.ringCatSheaf)).presheaf.exists_le_germ_eq t hW
  rw [← P'.presheaf.germ_res_apply (homOfLE hle) x' hW' a, ← germ_smul]
  funext y
  rw [Pi.mul_apply, stalkDirectImageUnitToPi_germ, stalkDirectImageUnitToPi_germ,
    fiberStalkMap_germ]
  change X'.presheaf.germ _ y.1 _ ((show X'.presheaf.obj (op ((Opens.map i'.base).obj W')) from
    i'.c.app (op W') (P'.presheaf.map (homOfLE hle).op a)) *
    (show X'.presheaf.obj (op ((Opens.map i'.base).obj W')) from t)) = _
  rw [map_mul]

/-- `(i'_* 𝒪_{X'})_{x'} = ∏_{i'(y) = x'} 𝒪_{X',y}` for `i'` closed with finite fibres from a
Hausdorff space. -/
lemma bijective_stalkDirectImageUnitToPi [T2Space X'.toPresheafedSpace]
    (hi' : IsClosedMap i'.base) (x' : P') (hfin : (i'.base ⁻¹' {x'}).Finite) :
    Function.Bijective (stalkDirectImageUnitToPi i' x') := by
  have hb := TopCat.Presheaf.bijective_stalkPushforwardToPiAb i'.base
    (presheaf (unit X'.ringCatSheaf)) x' hi' hfin (unit X'.ringCatSheaf).isSheaf
  refine ⟨fun t t' h ↦ hb.1 (funext fun y ↦ ?_), fun m ↦ ?_⟩
  · exact (stalkUnitLinearEquiv y.1).injective (congrFun h y)
  · obtain ⟨t, ht⟩ := hb.2 fun y ↦ (stalkUnitLinearEquiv y.1).symm (m y)
    refine ⟨t, funext fun y ↦ ?_⟩
    change stalkUnitLinearEquiv y.1 ((TopCat.Presheaf.stalkPushforwardToPiAb i'.base
      (presheaf (unit X'.ringCatSheaf)) x').hom t y) = m y
    rw [ht, LinearEquiv.apply_symm_apply]

end Stalks

section Criterion

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'} (w : i' ≫ φP = φX ≫ i)

/-- The `Γ(V, 𝒪_P)`-algebra structure of `𝒪_{P',x'}`, `φP(x') ∈ V`. -/
abbrev stalkSectionsAlgebra (φP : P' ⟶ P) (x' : P') (V : Opens P) (hV : φP.base x' ∈ V) :
    Algebra (P.presheaf.obj (op V)) (P'.presheaf.stalk x') :=
  (φP.c.app (op V) ≫ P'.presheaf.germ _ x' hV).hom.toAlgebra

/-- The germ at `x'` of the image of a section of `G` under the unit `G → φP_* φP^* G`, a
`Γ(V, 𝒪_P)`-linear map `Γ(V, G) → (φP^* G)_{x'}`. -/
def pullbackUnitGerm (φP : P' ⟶ P) (G : P.Modules) (x' : P') (V : Opens P)
    (hV : φP.base x' ∈ V) :
    letI := stalkSectionsAlgebra φP x' V hV
    letI : Module (P.presheaf.obj (op V)) (((pullback φP).obj G).presheaf.stalk x') :=
      Module.compHom _ (algebraMap (P.presheaf.obj (op V)) (P'.presheaf.stalk x'))
    G.val.obj (op V) →ₗ[P.presheaf.obj (op V)] ((pullback φP).obj G).presheaf.stalk x' :=
  letI := stalkSectionsAlgebra φP x' V hV
  letI : Module (P.presheaf.obj (op V)) (((pullback φP).obj G).presheaf.stalk x') :=
    Module.compHom _ (algebraMap (P.presheaf.obj (op V)) (P'.presheaf.stalk x'))
  { toFun b := ((pullback φP).obj G).presheaf.germ ((Opens.map φP.base).obj V) x' hV
      (((pullbackPushforwardAdjunction φP).unit.app G).val.app (op V) b)
    map_add' b b' := by
      rw [map_add, map_add]
    map_smul' a b := by
      erw [(((pullbackPushforwardAdjunction φP).unit.app G).val.app (op V)).hom.map_smul]
      exact germ_smul _ _ _ _ _ _ }

lemma pullbackUnitGerm_apply (G : P.Modules) (x' : P') (V : Opens P) (hV : φP.base x' ∈ V)
    (b : G.val.obj (op V)) :
    pullbackUnitGerm φP G x' V hV b =
      ((pullback φP).obj G).presheaf.germ ((Opens.map φP.base).obj V) x' hV
        (((pullbackPushforwardAdjunction φP).unit.app G).val.app (op V) b) :=
  rfl

/-- `Γ(V, G) → (φP^* G)_{x'}` is a base change along `Γ(V, 𝒪_P) → 𝒪_{P',x'}`
(for `G` quasi-coherent and `V` affine this is `(φP^* G)_{x'} = 𝒪_{P',x'} ⊗ G_{φP x'}` and
`G_{φP x'} = 𝒪_{P,φP x'} ⊗ Γ(V, G)`). -/
def IsBaseChangePullbackUnitGerm (φP : P' ⟶ P) (G : P.Modules) (x' : P') (V : Opens P)
    (hV : φP.base x' ∈ V) : Prop :=
  letI := stalkSectionsAlgebra φP x' V hV
  letI : Module (P.presheaf.obj (op V)) (((pullback φP).obj G).presheaf.stalk x') :=
    Module.compHom _ (algebraMap (P.presheaf.obj (op V)) (P'.presheaf.stalk x'))
  haveI : IsScalarTower (P.presheaf.obj (op V)) (P'.presheaf.stalk x')
      (((pullback φP).obj G).presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  IsBaseChange (P'.presheaf.stalk x') (pullbackUnitGerm φP G x' V hV)

/-- The germs at the points of `i'⁻¹(x')` of the images under `φX^♯` of the sections of `𝒪_X`
over `i⁻¹ V`, `φP(x') ∈ V`. -/
def fiberSectionGerms (x' : P') (V : Opens P) (hV : φP.base x' ∈ V) :
    X.presheaf.obj (op ((Opens.map i.base).obj V)) ⟶
      CommRingCat.of (∀ y : i'.base ⁻¹' {x'}, X'.presheaf.stalk y.1) :=
  CommRingCat.ofHom (RingHom.pi fun y ↦ (φX.c.app (op ((Opens.map i.base).obj V)) ≫
    X'.presheaf.germ _ y.1 (by
      change i.base (φX.base y.1) ∈ V
      have h := congrArg (fun k : X' ⟶ P ↦ k.base y.1) w
      change φP.base (i'.base y.1) = i.base (φX.base y.1) at h
      rw [← h, Set.mem_singleton_iff.mp y.2]
      exact hV)).hom)

/-- At `x'`, the stalk of the direct image comparison is bijective if, for some open `V ∋ φP(x')`,
`Γ(V, i_* 𝒪_X) → (φP^* i_* 𝒪_X)_{x'}` is a base change along `Γ(V, 𝒪_P) → 𝒪_{P',x'}` and the
square `Γ(V, 𝒪_P) → Γ(i⁻¹ V, 𝒪_X) → ∏_{i'(y) = x'} 𝒪_{X',y}`,
`Γ(V, 𝒪_P) → 𝒪_{P',x'} → ∏_{i'(y) = x'} 𝒪_{X',y}` is a pushout, `i'` being closed with finite
fibres and `X'` Hausdorff. -/
theorem bijective_stalkMap_directImageComparison [T2Space X'.toPresheafedSpace]
    (hi' : IsClosedMap i'.base) (x' : P') (hfin : (i'.base ⁻¹' {x'}).Finite) (V : Opens P)
    (hV : φP.base x' ∈ V)
    (hg : IsBaseChangePullbackUnitGerm φP ((pushforward i).obj (unit X.ringCatSheaf)) x' V hV)
    (hp : IsPushout (i.c.app (op V)) (φP.c.app (op V) ≫ P'.presheaf.germ _ x' hV)
      (fiberSectionGerms w x' V hV) (fiberStalkMap i' x')) :
    Function.Bijective (stalkMap (directImageComparison w) x') := by
  let A := P.presheaf.obj (op V)
  let K := P'.presheaf.stalk x'
  let B := X.presheaf.obj (op ((Opens.map i.base).obj V))
  let L := ∀ y : i'.base ⁻¹' {x'}, X'.presheaf.stalk y.1
  let G := (pushforward i).obj (unit X.ringCatSheaf)
  let Px := ((pullback φP).obj G).presheaf.stalk x'
  let _ : Algebra A K := stalkSectionsAlgebra φP x' V hV
  let _ : Algebra A B := (i.c.app (op V)).hom.toAlgebra
  let _ : Algebra K L := (fiberStalkMap i' x').hom.toAlgebra
  let _ : Algebra B L := (fiberSectionGerms w x' V hV).hom.toAlgebra
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a ↦
    (congrArg (fun φ ↦ φ.hom a) hp.w).symm
  let _ : Module A Px := Module.compHom _ (algebraMap A K)
  have : IsScalarTower A K Px := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hp' : IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A K))
      (CommRingCat.ofHom (algebraMap B L)) (CommRingCat.ofHom (algebraMap K L)) := hp
  have hψ : IsBaseChange K (IsScalarTower.toAlgHom A B L).toLinearMap :=
    (CommRingCat.isPushout_iff_isPushout.mp hp').symm.out
  -- the identity `B ≃ Γ(V, i_* 𝒪_X)`, from the algebra structure to the module structure
  let e : B ≃ₗ[A] G.val.obj (op V) :=
    { toFun b := b
      invFun b := b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  have hg' : IsBaseChange K ((pullbackUnitGerm φP G x' V hV) ∘ₗ e.toLinearMap) :=
    IsBaseChange.comp_equiv e _ hg
  -- the stalk of the comparison, followed by `(i'_* 𝒪_{X'})_{x'} = ∏ 𝒪_{X',y}`
  let F : Px →ₗ[K] L :=
    { toFun p := stalkDirectImageUnitToPi i' x' (stalkMap (directImageComparison w) x' p)
      map_add' p p' := by rw [map_add, map_add]
      map_smul' k p := by
        rw [map_smul, stalkDirectImageUnitToPi_smul]
        rfl }
  have hF : Function.Bijective F := by
    refine IsBaseChange.bijective_of_comp_eq hg' hψ F fun b ↦ ?_
    change stalkDirectImageUnitToPi i' x' (stalkMap (directImageComparison w) x'
      (pullbackUnitGerm φP G x' V hV b)) = fiberSectionGerms w x' V hV b
    rw [pullbackUnitGerm_apply, stalkMap_directImageComparison_germ_unit]
    funext y
    rw [stalkDirectImageUnitToPi_germ, directImageComparisonAdjoint_val_app]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  have he := bijective_stalkDirectImageUnitToPi i' hi' x' hfin
  exact (Function.Bijective.of_comp_iff' he _).mp hF

/-- **Stalkwise criterion for the direct image comparison.** `θ : φP^* (i_* 𝒪_X) ⟶ i'_* 𝒪_{X'}`
is an isomorphism if `i'` is closed with finite fibres, `X'` is Hausdorff, and at every point
`x'` of `P'` the hypotheses of `bijective_stalkMap_directImageComparison` hold for some open
`V ∋ φP(x')`. -/
theorem isIso_directImageComparison [T2Space X'.toPresheafedSpace] (hi' : IsClosedMap i'.base)
    (hfin : ∀ x', (i'.base ⁻¹' {x'}).Finite)
    (H : ∀ x' : P', ∃ (V : Opens P) (hV : φP.base x' ∈ V),
      IsBaseChangePullbackUnitGerm φP ((pushforward i).obj (unit X.ringCatSheaf)) x' V hV ∧
      IsPushout (i.c.app (op V)) (φP.c.app (op V) ≫ P'.presheaf.germ _ x' hV)
        (fiberSectionGerms w x' V hV) (fiberStalkMap i' x')) :
    IsIso (directImageComparison w) := by
  have hbij (x' : P') : Function.Bijective (stalkMap (directImageComparison w) x') := by
    obtain ⟨V, hV, hg, hp⟩ := H x'
    exact bijective_stalkMap_directImageComparison w hi' x' (hfin x') V hV hg hp
  have : Mono (directImageComparison w) := (mono_iff_stalkFunctor_map_mono _).2 fun x' ↦
    (ModuleCat.mono_iff_injective _).2 (hbij x').1
  have : Epi (directImageComparison w) := (epi_iff_stalkFunctor_map_epi _).2 fun x' ↦
    (ModuleCat.epi_iff_surjective _).2 (hbij x').2
  exact isIso_of_mono_of_epi _

end Criterion

section UnitMap

variable {X Y₁ Y₂ : LocallyRingedSpace.{u}} {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X}

/-- The morphism `u^♯ : q₂_* 𝒪_{Y₂} ⟶ q₁_* 𝒪_{Y₁}` of direct images induced by a morphism
`u : Y₁ ⟶ Y₂` over `X`. -/
def directImageUnitMap (u : Y₁ ⟶ Y₂) (e : u ≫ q₂ = q₁) :
    (pushforward q₂).obj (unit Y₂.ringCatSheaf) ⟶ (pushforward q₁).obj (unit Y₁.ringCatSheaf) :=
  (pushforward q₂).map (unitToPushforwardObjUnit u.toRingCatSheafHom) ≫
    (pushforwardCongr e).hom.app (unit Y₁.ringCatSheaf)

/-- On sections over `V`, `u^♯` is `u.c`, transported from `u⁻¹ (q₂⁻¹ V)` to `q₁⁻¹ V`. -/
lemma directImageUnitMap_val_app (u : Y₁ ⟶ Y₂) (e : u ≫ q₂ = q₁) (V : (Opens X)ᵒᵖ)
    (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj V.unop))) :
    (directImageUnitMap u e).val.app V s =
      Y₁.presheaf.map (eqToHom (by
        change op ((Opens.map (u ≫ q₂).base).obj V.unop) = op ((Opens.map q₁.base).obj V.unop)
        rw [e]))
        (u.c.app (op ((Opens.map q₂.base).obj V.unop)) s) := by
  have h₁ := pushforwardCongr_hom_app_val_app e (unit Y₁.ringCatSheaf) V
    (u.c.app (op ((Opens.map q₂.base).obj V.unop)) s)
  exact h₁

/-- On sections over `V`, `u^♯` as a ring homomorphism. -/
def directImageUnitMapRingHom (u : Y₁ ⟶ Y₂) (e : u ≫ q₂ = q₁) (V : Opens X) :
    Y₂.presheaf.obj (op ((Opens.map q₂.base).obj V)) →+*
      Y₁.presheaf.obj (op ((Opens.map q₁.base).obj V)) :=
  (u.c.app (op ((Opens.map q₂.base).obj V)) ≫ Y₁.presheaf.map (eqToHom (by
    change op ((Opens.map (u ≫ q₂).base).obj V) = op ((Opens.map q₁.base).obj V)
    rw [e]))).hom

lemma directImageUnitMap_val_app_eq (u : Y₁ ⟶ Y₂) (e : u ≫ q₂ = q₁) (V : Opens X)
    (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj V))) :
    (directImageUnitMap u e).val.app (op V) s = directImageUnitMapRingHom u e V s :=
  directImageUnitMap_val_app u e (op V) s

end UnitMap

section Naturality

variable {A B C : LocallyRingedSpace.{u}}

/-- Composing two transported sheaf maps `k.c`, `l.c` gives the transported `(k ≫ l).c`. -/
lemma presheaf_map_c_app_presheaf_map_c_app (k : A ⟶ B) (l : B ⟶ C) (W : Opens C)
    {W₁ : Opens B} (e₂ : op ((Opens.map l.base).obj W) ⟶ op W₁) {T : (Opens A)ᵒᵖ}
    (e₁ : op ((Opens.map k.base).obj W₁) ⟶ T) (s : C.presheaf.obj (op W)) :
    A.presheaf.map e₁ (k.c.app (op W₁) (B.presheaf.map e₂ (l.c.app (op W) s))) =
      A.presheaf.map ((Opens.map k.base).op.map e₂ ≫ e₁) ((k ≫ l).c.app (op W) s) := by
  have h := ConcreteCategory.congr_hom (k.c.naturality e₂) (l.c.app (op W) s)
  rw [Functor.map_comp, CommRingCat.comp_apply]
  congr 1

/-- Transported sections `k.c s` only depend on `k`. -/
lemma presheaf_map_c_app_congr {k₁ k₂ : A ⟶ C} (h : k₁ = k₂) (W : Opens C) {T : (Opens A)ᵒᵖ}
    (a₁ : op ((Opens.map k₁.base).obj W) ⟶ T) (a₂ : op ((Opens.map k₂.base).obj W) ⟶ T)
    (s : C.presheaf.obj (op W)) :
    A.presheaf.map a₁ (k₁.c.app (op W) s) = A.presheaf.map a₂ (k₂.c.app (op W) s) := by
  subst h
  rw [Subsingleton.elim a₁ a₂]

variable {P P' X₁ X₂ X₁' X₂' : LocallyRingedSpace.{u}} {i₁ : X₁ ⟶ P} {i₂ : X₂ ⟶ P}
  {i₁' : X₁' ⟶ P'} {i₂' : X₂' ⟶ P'} {φP : P' ⟶ P} {φ₁ : X₁' ⟶ X₁} {φ₂ : X₂' ⟶ X₂}
  (w₁ : i₁' ≫ φP = φ₁ ≫ i₁) (w₂ : i₂' ≫ φP = φ₂ ≫ i₂)

/-- **Naturality of the direct image comparison**: for `u : X₁ ⟶ X₂` over `P`, `u' : X₁' ⟶ X₂'`
over `P'` with `u' ≫ φ₂ = φ₁ ≫ u`, the square formed by `φP^*(u^♯)`, `u'^♯` and the comparisons
`θ₁`, `θ₂` commutes. -/
theorem pullback_map_directImageUnitMap_comp_directImageComparison (u : X₁ ⟶ X₂)
    (eu : u ≫ i₂ = i₁) (u' : X₁' ⟶ X₂') (eu' : u' ≫ i₂' = i₁') (cu : u' ≫ φ₂ = φ₁ ≫ u) :
    (pullback φP).map (directImageUnitMap u eu) ≫ directImageComparison w₁ =
      directImageComparison w₂ ≫ directImageUnitMap u' eu' := by
  apply ((pullbackPushforwardAdjunction φP).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [directImageComparison, Equiv.apply_symm_apply]
  refine hom_ext (PresheafOfModules.hom_ext fun V ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  change (directImageComparisonAdjoint w₁).val.app V ((directImageUnitMap u eu).val.app V s) =
    (directImageUnitMap u' eu').val.app (op ((Opens.map φP.base).obj V.unop))
      ((directImageComparisonAdjoint w₂).val.app V s)
  rw [directImageUnitMap_val_app, directImageComparisonAdjoint_val_app,
    directImageComparisonAdjoint_val_app, directImageUnitMap_val_app]
  erw [presheaf_map_c_app_presheaf_map_c_app φ₁ u, presheaf_map_c_app_presheaf_map_c_app u' φ₂]
  exact presheaf_map_c_app_congr (A := X₁') (C := X₂) (k₁ := φ₁ ≫ u) (k₂ := u' ≫ φ₂) cu.symm
    ((Opens.map i₂.base).obj V.unop) _ _ (show X₂.presheaf.obj (op _) from s)

end Naturality

end AlgebraicGeometry.LocallyRingedSpace.Modules
