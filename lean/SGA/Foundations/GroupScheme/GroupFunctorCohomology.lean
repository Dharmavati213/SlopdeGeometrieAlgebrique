/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Additive
import SGA.Foundations.GroupScheme.GroupCochains
import SGA.Foundations.GroupScheme.GroupFunctorModule

/-!
# Cohomology of group functors

Let `G` be a presheaf of groups, `O` a presheaf of rings on a category `C`, and `M` a
`G`-`O`-module.

* `internalMaps X P`: for a presheaf of sets `X` and an `O`-module `P`, the `O`-module
  `S ↦ Hom_S(X_S, P_S)`.
* `GModule.cochains M`: the standard (Hochschild) complex, a complex of `O`-modules whose `n`-th
  term is `internalMaps (Gⁿ) M`.
* `GModule.coind P`: the coinduced module, with the adjunction `GModule.forgetAdjCoind`.
* `GModule.coindHomotopy`: the contracting homotopy of the complex of a coinduced module.

The cohomology groups are in `SGA.Foundations.GroupScheme.GroupFunctorCohomologyVanishing`.

## References

* SGA 3, Exposé I, 5.1, 5.2.0–5.2.2.
-/

universe t t' w' w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

section InternalMaps

variable (X : Cᵒᵖ ⥤ Type w') (P : PresheafOfModules.{t} O)

/-- The group of maps from `X` to `P` over `S`: the families of maps `X(T) → P(T)`, for all
`T` over `S`, compatible with restriction. -/
def internalMapsSubgroup (S : Cᵒᵖ) :
    AddSubgroup (∀ (T : Cᵒᵖ) (_ : S ⟶ T), X.obj T → P.obj T) where
  carrier := {φ | ∀ ⦃T T' : Cᵒᵖ⦄ (f : S ⟶ T) (h : T ⟶ T') (x : X.obj T),
    P.restrictₛₗ h (φ T f x) = φ T' (f ≫ h) (X.map h x)}
  zero_mem' _ _ _ h _ := map_zero (P.restrictₛₗ h)
  add_mem' hφ hψ _ _ f h x :=
    (map_add (P.restrictₛₗ h) _ _).trans (congrArg₂ _ (hφ f h x) (hψ f h x))
  neg_mem' hφ _ _ f h x := (map_neg (P.restrictₛₗ h) _).trans (congrArg _ (hφ f h x))

variable {X P}

namespace internalMapsSubgroup

variable {S : Cᵒᵖ} (φ : internalMapsSubgroup X P S)

lemma restrict_apply {T T' : Cᵒᵖ} (f : S ⟶ T) (h : T ⟶ T') (x : X.obj T) :
    P.restrictₛₗ h (φ.1 T f x) = φ.1 T' (f ≫ h) (X.map h x) := φ.2 f h x

@[ext]
lemma ext {φ ψ : internalMapsSubgroup X P S} (h : ∀ T (f : S ⟶ T) x, φ.1 T f x = ψ.1 T f x) :
    φ = ψ :=
  Subtype.ext (funext fun T ↦ funext fun f ↦ funext fun x ↦ h T f x)

instance : Module (O.obj S) (internalMapsSubgroup X P S) where
  smul a φ := ⟨fun T f x ↦ (O.map f).hom a • φ.1 T f x, fun T T' f h x ↦ by
    dsimp only
    rw [map_smulₛₗ, internalMapsSubgroup.restrict_apply φ, Functor.map_comp, RingCat.hom_comp,
      RingHom.comp_apply]⟩
  one_smul φ := ext fun T f x ↦ by
    change (O.map f).hom 1 • φ.1 T f x = _
    rw [map_one, one_smul]
  mul_smul a b φ := ext fun T f x ↦ by
    change (O.map f).hom (a * b) • φ.1 T f x = (O.map f).hom a • (O.map f).hom b • φ.1 T f x
    rw [map_mul, mul_smul]
  smul_zero a := ext fun T f x ↦ smul_zero _
  smul_add a φ ψ := ext fun T f x ↦ smul_add _ _ _
  add_smul a b φ := ext fun T f x ↦ by
    change (O.map f).hom (a + b) • φ.1 T f x =
      (O.map f).hom a • φ.1 T f x + (O.map f).hom b • φ.1 T f x
    rw [map_add, add_smul]
  zero_smul φ := ext fun T f x ↦ by
    change (O.map f).hom 0 • φ.1 T f x = 0
    rw [map_zero, zero_smul]

lemma smul_apply (a : O.obj S) {T : Cᵒᵖ} (f : S ⟶ T) (x : X.obj T) :
    (a • φ).1 T f x = (O.map f).hom a • φ.1 T f x := rfl

/-- Restriction along `g`. -/
def restrict {S' : Cᵒᵖ} (g : S ⟶ S') : internalMapsSubgroup X P S →+
    internalMapsSubgroup X P S' where
  toFun φ := ⟨fun T f x ↦ φ.1 T (g ≫ f) x, fun T T' f h x ↦ by
    exact (internalMapsSubgroup.restrict_apply φ (g ≫ f) h x).trans (by rw [Category.assoc])⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma restrict_coe {S' : Cᵒᵖ} (g : S ⟶ S') {T : Cᵒᵖ} (f : S' ⟶ T) (x : X.obj T) :
    (restrict g φ).1 T f x = φ.1 T (g ≫ f) x := rfl

end internalMapsSubgroup

variable (X P)

/-- The `O`-module `S ↦ Hom_S(X_S, P_S)`, for a presheaf of sets `X` and an `O`-module `P`. -/
noncomputable def internalMaps : PresheafOfModules.{max u v w' t} O where
  obj S := ModuleCat.of (O.obj S) (internalMapsSubgroup X P S)
  map {S S'} g := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (O.map g).hom).obj
      (ModuleCat.of (O.obj S') (internalMapsSubgroup X P S')))
    { internalMapsSubgroup.restrict g with
      map_smul' a φ := internalMapsSubgroup.ext fun T f x ↦ by
        change (O.map (g ≫ f)).hom a • _ = (O.map f).hom ((O.map g).hom a) • _
        rw [Functor.map_comp]
        rfl }
  map_id S := by
    ext φ
    refine internalMapsSubgroup.ext fun T f x ↦ ?_
    change φ.1 T (𝟙 S ≫ f) x = φ.1 T f x
    rw [Category.id_comp]
  map_comp g g' := by
    ext φ
    refine internalMapsSubgroup.ext fun T f x ↦ ?_
    change φ.1 T ((g ≫ g') ≫ f) x = φ.1 T (g ≫ g' ≫ f) x
    rw [Category.assoc]

variable {X P} in
/-- `internalMaps X P` is a functor of `P`. -/
noncomputable def internalMapsMap {Q : PresheafOfModules.{t} O} (α : P ⟶ Q) :
    internalMaps X P ⟶ internalMaps X Q where
  app S := ModuleCat.ofHom (X := internalMapsSubgroup X P S) (Y := internalMapsSubgroup X Q S)
    { toFun φ := ⟨fun T f x ↦ (α.app T).hom (φ.1 T f x), fun T T' f h x ↦ by
        dsimp only
        rw [← internalMapsSubgroup.restrict_apply φ f h x]
        exact (PresheafOfModules.naturality_apply α h _).symm⟩
      map_add' φ ψ := internalMapsSubgroup.ext fun T f x ↦ map_add (α.app T).hom _ _
      map_smul' a φ := internalMapsSubgroup.ext fun T f x ↦ map_smul (α.app T).hom _ _ }
  naturality _ := rfl

/-- `internalMaps X P` is a functor of `P`. -/
@[simps]
noncomputable def internalMapsFunctor :
    PresheafOfModules.{t} O ⥤ PresheafOfModules.{max u v w' t} O where
  obj P := internalMaps X P
  map α := internalMapsMap α
  map_id _ := rfl
  map_comp _ _ := rfl

end InternalMaps

variable (G) in
/-- The underlying presheaf of sets of a presheaf of groups. -/
abbrev groupSets : Cᵒᵖ ⥤ Type w := G ⋙ forget GrpCat

variable (G) in
/-- The presheaf of sets `Gⁿ`. -/
abbrev groupPower (n : ℕ) : Cᵒᵖ ⥤ Type w where
  obj U := Fin n → G.obj U
  map f := ↾fun g i ↦ (G.map f).hom (g i)
  map_id U := by
    ext g
    simp
  map_comp f f' := by
    ext g
    simp

namespace GModule

variable (M : GModule.{t} O G)

/-- The differential of the standard complex, on sections. -/
noncomputable def cochainsD (n : ℕ) (S : Cᵒᵖ) :
    internalMapsSubgroup (groupPower G n) M.module S →ₗ[O.obj S]
      internalMapsSubgroup (groupPower G (n + 1)) M.module S where
  toFun φ := ⟨fun T f ↦ GroupCochain.d n (φ.1 T f), fun _ _ f h g ↦
    GroupCochain.map_d_apply (G.map h).hom (M.module.restrictₛₗ h).toAddMonoidHom
      (M.restrict_smul h) (fun g ↦ internalMapsSubgroup.restrict_apply φ f h g) g⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add (GroupCochain.d n) _ _)
  map_smul' a φ := internalMapsSubgroup.ext fun T f g ↦
    GroupCochain.d_map (DistribSMul.toAddMonoidHom (M.module.obj T) ((O.map f).hom a))
      (fun g x ↦ (M.smul_smul_comm g ((O.map f).hom a) x).symm) (φ.1 T f) g

lemma cochainsD_coe (n : ℕ) (S : Cᵒᵖ) (φ : internalMapsSubgroup (groupPower G n) M.module S)
    (T : Cᵒᵖ) (f : S ⟶ T) : (M.cochainsD n S φ).1 T f = GroupCochain.d n (φ.1 T f) := rfl

/-- The differential of the standard complex. -/
noncomputable def cochainsDHom (n : ℕ) :
    internalMaps (groupPower G n) M.module ⟶ internalMaps (groupPower G (n + 1)) M.module where
  app S := ModuleCat.ofHom (M.cochainsD n S)
  naturality _ := rfl

lemma cochainsDHom_comp (n : ℕ) : M.cochainsDHom n ≫ M.cochainsDHom (n + 1) = 0 := by
  ext S φ
  exact Subtype.ext (funext fun T ↦ funext fun f ↦ GroupCochain.d_d n (Subtype.val
    (p := (· ∈ internalMapsSubgroup (groupPower G n) M.module S)) φ T f))

/-- The standard complex of a `G`-`O`-module `M`, as a complex of `O`-modules: its sections of
degree `n` over `S` are the families of maps `G(T)ⁿ → M(T)`, for `T` over `S`, compatible with
restriction (SGA 3 I 5.1). -/
noncomputable def cochains : CochainComplex (PresheafOfModules.{max u v w t} O) ℕ :=
  CochainComplex.of (fun n ↦ internalMaps (groupPower G n) M.module) M.cochainsDHom
    M.cochainsDHom_comp

lemma cochains_X (n : ℕ) : M.cochains.X n = internalMaps (groupPower G n) M.module := rfl

lemma cochains_d (n : ℕ) : M.cochains.d n (n + 1) = M.cochainsDHom n :=
  CochainComplex.of_d (fun n ↦ internalMaps (groupPower G n) M.module) M.cochainsDHom n

section Coind

variable (G) (P : PresheafOfModules.{t} O)

/-- The translate by `g` of a map from `G` to `P` over `S`: `(g • φ)(h) = φ (h * g)`. -/
def coindAct (S : Cᵒᵖ) (g : G.obj S) :
    internalMapsSubgroup (groupSets G) P S →ₗ[O.obj S]
      internalMapsSubgroup (groupSets G) P S where
  toFun φ := ⟨fun T f (h : G.obj T) ↦ φ.1 T f (show G.obj T from h * (G.map f).hom g),
      fun T T' f i (h : G.obj T) ↦ by
    refine (internalMapsSubgroup.restrict_apply φ f i (show G.obj T from h * (G.map f).hom g)).trans
      (congrArg (φ.1 T' (f ≫ i)) ?_)
    change (G.map i).hom (h * _) = (G.map i).hom h * _
    rw [map_mul, Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coinduced `G`-`O`-module `Hom(G, P)` of an `O`-module `P` (SGA 3 I 5.2.0): `g` acts by
`(g • φ)(h) = φ (h * g)`. -/
noncomputable def coind : GModule.{max u v w t} O G where
  module := internalMaps (groupSets G) P
  act S :=
    { toFun g := coindAct G P S g
      map_one' := LinearMap.ext fun φ ↦ internalMapsSubgroup.ext fun T f h ↦
        congrArg (φ.1 T f) (by
          change (h : G.obj T) * _ = h
          rw [map_one, mul_one])
      map_mul' g g' := LinearMap.ext fun φ ↦ internalMapsSubgroup.ext fun T f h ↦
        congrArg (φ.1 T f) (by
          change (h : G.obj T) * _ = h * _ * _
          rw [map_mul, mul_assoc]) }
  restrict_act {S S'} i g φ := internalMapsSubgroup.ext fun T f h ↦
    congrArg (φ.1 T (i ≫ f)) (by
      change (h : G.obj T) * _ = h * _
      rw [Functor.map_comp]
      rfl)

variable {G} {P}

/-- The values of a section of the coinduced module. -/
def coindVal {S : Cᵒᵖ} (φ : (coind G P).module.obj S) {T : Cᵒᵖ} (f : S ⟶ T) (h : G.obj T) :
    P.obj T :=
  Subtype.val (p := (· ∈ internalMapsSubgroup (groupSets G) P S)) φ T f h

lemma coind_ext {S : Cᵒᵖ} {φ ψ : (coind G P).module.obj S}
    (h : ∀ (T : Cᵒᵖ) (f : S ⟶ T) (h : G.obj T), coindVal φ f h = coindVal ψ f h) : φ = ψ :=
  internalMapsSubgroup.ext h

lemma coindVal_smul {S : Cᵒᵖ} (g : G.obj S) (φ : (coind G P).module.obj S) {T : Cᵒᵖ} (f : S ⟶ T)
    (h : G.obj T) : coindVal (g • φ) f h = coindVal φ f (h * (G.map f).hom g) := rfl

lemma coindVal_restrict {S S' : Cᵒᵖ} (i : S ⟶ S') (φ : (coind G P).module.obj S) {T : Cᵒᵖ}
    (f : S' ⟶ T) (h : G.obj T) :
    coindVal ((coind G P).module.restrictₛₗ i φ) f h = coindVal φ (i ≫ f) h := rfl

lemma restrict_coindVal {S : Cᵒᵖ} (φ : (coind G P).module.obj S) {T T' : Cᵒᵖ} (f : S ⟶ T)
    (i : T ⟶ T') (h : G.obj T) :
    P.restrictₛₗ i (coindVal φ f h) = coindVal φ (f ≫ i) ((G.map i).hom h) :=
  internalMapsSubgroup.restrict_apply (X := groupSets G) (P := P) φ f i h

lemma coindVal_add {S : Cᵒᵖ} (φ ψ : (coind G P).module.obj S) {T : Cᵒᵖ} (f : S ⟶ T)
    (h : G.obj T) : coindVal (φ + ψ) f h = coindVal φ f h + coindVal ψ f h := rfl

lemma coindVal_smul' {S : Cᵒᵖ} (a : O.obj S) (φ : (coind G P).module.obj S) {T : Cᵒᵖ}
    (f : S ⟶ T) (h : G.obj T) : coindVal (a • φ) f h = (O.map f).hom a • coindVal φ f h := rfl

/-- Evaluation at a point of `G`, as an additive map on the coinduced module. -/
def coindEval {S T : Cᵒᵖ} (f : S ⟶ T) (h : G.obj T) : (coind G P).module.obj S →+ P.obj T where
  toFun φ := coindVal φ f h
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coindEval_apply {S T : Cᵒᵖ} (f : S ⟶ T) (h : G.obj T) (φ : (coind G P).module.obj S) :
    coindEval f h φ = coindVal φ f h := rfl

variable (P : PresheafOfModules.{max u v w t} O)

variable (G) in
/-- The evaluation at the unit, `Hom(G, P) ⟶ P` (SGA 3 I 5.2.0). -/
noncomputable def coindEvalOne : (coind G P).module ⟶ P where
  app S := ModuleCat.ofHom (X := internalMapsSubgroup (groupSets G) P S)
    { toFun φ := coindVal φ (𝟙 S) 1
      map_add' _ _ := rfl
      map_smul' a φ := by
        refine (coindVal_smul' a φ (𝟙 S) 1).trans ?_
        rw [Functor.map_id]
        rfl }
  naturality {S S'} i := by
    ext φ
    refine ((coindVal_restrict i φ (𝟙 S') 1).trans ?_).trans
      (restrict_coindVal φ (𝟙 S) i (1 : G.obj S)).symm
    rw [Category.comp_id, Category.id_comp, map_one]

variable {P}

lemma coindEvalOne_app (S : Cᵒᵖ) (φ : (coind G P).module.obj S) :
    ((coindEvalOne.{t} G P).app S).hom φ = coindVal φ (𝟙 S) 1 := rfl

/-- The morphism of `G`-`O`-modules `M ⟶ Hom(G, P)` defined by a morphism of `O`-modules
`φ : M ⟶ P`: it sends `m` to `g ↦ φ (g • m)`. -/
noncomputable def coindLift {M : GModule.{t'} O G} {P : PresheafOfModules.{t'} O}
    (φ : M.module ⟶ P) (S : Cᵒᵖ) :
    M.module.obj S →ₗ[O.obj S] internalMapsSubgroup (groupSets G) P S where
  toFun m := ⟨fun T f (g : G.obj T) ↦ (φ.app T).hom (g • M.module.restrictₛₗ f m),
    fun T T' f i g ↦ by
      refine (PresheafOfModules.naturality_apply φ i _).symm.trans
        (congrArg (φ.app T').hom ?_)
      refine (M.restrict_smul i g _).trans (congrArg ((G.map i).hom g • ·) ?_)
      exact (M.module.map_comp_apply f i m).symm⟩
  map_add' m m' := internalMapsSubgroup.ext fun T f (g : G.obj T) ↦ by
    change (φ.app T).hom (g • M.module.restrictₛₗ f (m + m')) = _
    rw [map_add, smul_add, map_add]
    rfl
  map_smul' a m := internalMapsSubgroup.ext fun T f (g : G.obj T) ↦ by
    change (φ.app T).hom (g • M.module.restrictₛₗ f (a • m)) =
      (O.map f).hom a • (φ.app T).hom (g • M.module.restrictₛₗ f m)
    rw [LinearMap.map_smulₛₗ, M.smul_smul_comm, map_smul]

lemma coindVal_coindLift {M : GModule.{t'} O G} {P : PresheafOfModules.{t'} O}
    (φ : M.module ⟶ P) {S T : Cᵒᵖ} (m : M.module.obj S) (f : S ⟶ T) (g : G.obj T) :
    coindVal (coindLift φ S m) f g = (φ.app T).hom (g • M.module.restrictₛₗ f m) := rfl

/-- `coindLift` as a morphism of `G`-`O`-modules. -/
noncomputable def coindLiftHom {M : GModule.{max u v w t} O G}
    {P : PresheafOfModules.{max u v w t} O} (φ : M.module ⟶ P) : M ⟶ coind.{max u v w t} G P where
  hom :=
    { app S := ModuleCat.ofHom (coindLift φ S)
      naturality {S S'} i := by
        ext m
        refine coind_ext.{max u v w t} fun T f g ↦ ?_
        change (φ.app T).hom (g • M.module.restrictₛₗ f (M.module.restrictₛₗ i m)) =
          (φ.app T).hom (g • M.module.restrictₛₗ (i ≫ f) m)
        exact congrArg (fun y ↦ (φ.app T).hom (g • y)) (M.module.map_comp_apply i f m).symm }
  app_smul S g m := coind_ext.{max u v w t} fun T f h ↦ by
    change (φ.app T).hom (h • M.module.restrictₛₗ f (g • m)) =
      (φ.app T).hom ((h * (G.map f).hom g) • M.module.restrictₛₗ f m)
    rw [M.restrict_smul, mul_smul]

/-- Morphisms `M ⟶ Hom(G, P)` of `G`-`O`-modules are morphisms `M ⟶ P` of `O`-modules
(SGA 3 I 5.2.0.2). -/
noncomputable def coindHomEquiv (M : GModule.{max u v w t} O G)
    (P : PresheafOfModules.{max u v w t} O) :
    (M.module ⟶ P) ≃ (M ⟶ coind.{max u v w t} G P) where
  toFun φ := coindLiftHom.{t} φ
  invFun ψ := ψ.hom ≫ coindEvalOne.{t} G P
  left_inv φ := by
    ext S m
    change (φ.app S).hom ((1 : G.obj S) • M.module.restrictₛₗ (𝟙 S) m) = (φ.app S).hom m
    rw [one_smul]
    congr 1
    exact congr(($(M.module.map_id S)).hom m)
  right_inv ψ := by
    refine hom_ext ?_
    ext S m
    refine coind_ext.{max u v w t} fun T f g ↦ ?_
    change coindVal ((ψ.hom.app T).hom (g • M.module.restrictₛₗ f m)) (𝟙 T) 1 =
      coindVal ((ψ.hom.app S).hom m) f g
    rw [app_smul, coindVal_smul, _root_.one_mul, Functor.map_id, GrpCat.hom_id,
      MonoidHom.id_apply]
    have h : (ψ.hom.app T).hom (M.module.restrictₛₗ f m) =
        (coind.{max u v w t} G P).module.restrictₛₗ f ((ψ.hom.app S).hom m) :=
      PresheafOfModules.naturality_apply ψ.hom f m
    rw [h, coindVal_restrict, Category.comp_id]

/-- The coinduced module as a functor (SGA 3 I 5.2.0). -/
noncomputable def coindFunctor :
    PresheafOfModules.{max u v w t} O ⥤ GModule.{max u v w t} O G where
  obj P := coind.{max u v w t} G P
  map α :=
    { hom := internalMapsMap α
      app_smul _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `P ↦ Hom(G, P)` is right adjoint to the forgetful functor from `G`-`O`-modules to
`O`-modules (SGA 3 I 5.2.0.2). -/
noncomputable def forgetAdjCoind :
    forget.{max u v w t} O G ⊣ coindFunctor.{t} (O := O) (G := G) :=
  Adjunction.mkOfHomEquiv
    { homEquiv M P := (coindHomEquiv.{t} M P :)
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

end Coind

section Homotopy

variable {P : PresheafOfModules.{t} O}

/-- The contracting homotopy of the standard complex of a coinduced module (SGA 3 I 5.2.2):
`σ(φ)(g₁, …, gₙ)(x) = φ(x, g₁, …, gₙ)(1)`. -/
noncomputable def coindHomotopy (n : ℕ) (S : Cᵒᵖ) :
    internalMapsSubgroup (groupPower G (n + 1)) (coind G P).module S →ₗ[O.obj S]
      internalMapsSubgroup (groupPower G n) (coind G P).module S where
  toFun φ := ⟨fun T f g ↦ (⟨fun T' f' (x : G.obj T') ↦
      coindVal (φ.1 T' (f ≫ f') (Fin.cons x fun i ↦ (G.map f').hom (g i))) (𝟙 T') 1, by
        intro T₁ T₂ f' h x
        refine (restrict_coindVal _ (𝟙 T₁) h (1 : G.obj T₁)).trans ?_
        have hφ := internalMapsSubgroup.restrict_apply φ (f ≫ f') h
          (Fin.cons x fun i ↦ (G.map f').hom (g i) : Fin (n + 1) → G.obj T₁)
        rw [map_one, Category.id_comp, ← Category.comp_id h, ← coindVal_restrict, hφ]
        rw [Category.comp_id, Category.assoc]
        refine congrArg (fun y ↦ coindVal (φ.1 T₂ (f ≫ f' ≫ h) y) (𝟙 T₂) 1) (funext fun i ↦ ?_)
        refine Fin.cases rfl (fun j ↦ ?_) i
        change (G.map h).hom ((G.map f').hom (g j)) = (G.map (f' ≫ h)).hom (g j)
        rw [Functor.map_comp]
        rfl⟩ : internalMapsSubgroup (groupSets G) P T), by
    intro T₁ T₂ f h g
    refine internalMapsSubgroup.ext fun T' f' (x : G.obj T') ↦ ?_
    change coindVal (φ.1 T' (f ≫ h ≫ f') (Fin.cons x fun i ↦ (G.map (h ≫ f')).hom (g i))) (𝟙 T') 1 =
      coindVal (φ.1 T' ((f ≫ h) ≫ f') (Fin.cons x fun i ↦ (G.map f').hom ((G.map h).hom (g i))))
        (𝟙 T') 1
    rw [Category.assoc, Functor.map_comp]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' a φ := by
    refine internalMapsSubgroup.ext fun T f g ↦ ?_
    refine internalMapsSubgroup.ext fun T' f' (x : G.obj T') ↦ ?_
    change (O.map (𝟙 T')).hom ((O.map (f ≫ f')).hom a) • _ =
      (O.map f').hom ((O.map f).hom a) • _
    rw [Functor.map_id, Functor.map_comp]
    rfl

lemma coindHomotopy_val (n : ℕ) {S : Cᵒᵖ}
    (φ : internalMapsSubgroup (groupPower G (n + 1)) (coind G P).module S) {T T' : Cᵒᵖ}
    (f : S ⟶ T) (g : Fin n → G.obj T) (f' : T ⟶ T') (x : G.obj T') :
    coindVal ((coindHomotopy n S φ).1 T f g) f' x =
      coindVal (φ.1 T' (f ≫ f') (Fin.cons x fun i ↦ (G.map f').hom (g i))) (𝟙 T') 1 := rfl

lemma coindHomotopy_identity (n : ℕ) {S : Cᵒᵖ}
    (φ : internalMapsSubgroup (groupPower G (n + 1)) (coind G P).module S) :
    cochainsD _ n S (coindHomotopy n S φ) + coindHomotopy (n + 1) S (cochainsD _ (n + 1) S φ) =
      φ := by
  refine internalMapsSubgroup.ext fun T f g ↦ coind_ext fun T' f' x ↦ ?_
  let g' : Fin (n + 1) → G.obj T' := fun i ↦ (G.map f').hom (g i)
  let F : (Fin (n + 1) → G.obj T') → P.obj T' := fun h ↦ coindVal (φ.1 T' (f ≫ f') h) (𝟙 T') 1
  have h₁ : coindVal (GroupCochain.d n ((coindHomotopy n S φ).1 T f) g) f' x =
      F (Fin.cons (x * g' 0) (Fin.tail g')) +
        GroupCochain.contractSum (fun h : Fin n → G.obj T' ↦ F (Fin.cons x h)) g' := by
    refine congrArg₂ (· + ·) rfl
      ((GroupCochain.map_contractSum (Γ := G.obj T) (coindEval f' x) _ _).trans ?_)
    simp only [coindEval_apply, coindHomotopy_val, GroupCochain.contractSum, F, g',
      ← GroupCochain.map_contractNth]
  have h₂ : coindVal ((coindHomotopy (n + 1) S (cochainsD _ (n + 1) S φ)).1 T f g) f' x =
      coindVal (φ.1 T f g) f' x +
        GroupCochain.contractSum F (Fin.cons x g' : Fin (n + 2) → G.obj T') := by
    refine congrArg₂ (· + ·) ?_
      (GroupCochain.map_contractSum (Γ := G.obj T') (coindEval (𝟙 T') 1) _ _)
    have hφ := internalMapsSubgroup.restrict_apply φ f f' g
    change coindVal (φ.1 T' (f ≫ f') ((groupPower G (n + 1)).map f' g)) (𝟙 T')
      (1 * (G.map (𝟙 T')).hom x) = _
    rw [← hφ, coindVal_restrict, Category.comp_id, Functor.map_id, _root_.one_mul]
    rfl
  have h₃ := GroupCochain.sum_contractNth_cons F g' x
  change coindVal (GroupCochain.d n ((coindHomotopy n S φ).1 T f) g) f' x +
    coindVal ((coindHomotopy (n + 1) S (cochainsD _ (n + 1) S φ)).1 T f g) f' x = _
  rw [h₁, h₂]
  rw [add_assoc] at h₃
  rw [add_left_comm, add_assoc, h₃, add_zero]

end Homotopy

end GModule

end CategoryTheory
