/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Group functors: subgroup functors, kernels, invariants, normalizers, centralizers

A group functor on a category `C` (a `Ĉ`-group in the language of SGA 3 I §2) is a presheaf of
groups `F : Cᵒᵖ ⥤ GrpCat.{w}`. For `C = Over S` and a group scheme `G`, its functor of points is
mathlib's `yonedaGrpObj G`. The constructions below are objectwise, as in SGA: they need no
internal Hom (which for presheaves on `Over S` with values in `Type u` does not exist).

* `SubgroupFunctor F`: a subgroup `H(U) ≤ F(U)` for every `U`, stable under restriction, with its
  presheaf of groups `toPresheaf` and inclusion `ι`; `IsNormal`; the kernel `ker φ` of a morphism of
  group functors.
* `PresheafAction G E`: an action of a group functor `G` on a presheaf of sets `E` (SGA 3 I 2.3.1);
  the invariants `E^G` (`invariants`, I 2.3.2), and for a subfunctor `F ⊆ E` the normalizer and
  centralizer `Norm_G F`, `Centr_G F` (`normalizer`, `centralizer`, I 2.3.3), defined functorially:
  `g ∈ Norm_G F (U)` when `g` normalizes `F` after every base change `U → U'`.
* `PresheafAction.conj G`: the action of `G` on itself by conjugation, and the normalizer,
  centralizer and centre of a subgroup functor (`SubgroupFunctor.normalizer`, `centralizer`,
  `center`).
* `kerRepresentableBy`: for a homomorphism `u : G ⟶ H` of group objects in a cartesian monoidal
  category, the kernel of `Hom(-, G) → Hom(-, H)` is represented by the fibre product of `u` and
  the unit section of `H` (SGA 3 I 2.3.6.1).

## References

* SGA 3, Exposé I, §2.3.
-/

universe w v u

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A subgroup functor of a group functor `F` (SGA 3 I 2.3): a subgroup of `F(U)` for every `U`,
stable under the restriction maps. -/
structure SubgroupFunctor (F : Cᵒᵖ ⥤ GrpCat.{w}) where
  /-- The subgroup of sections over `U`. -/
  obj (U : Cᵒᵖ) : Subgroup (F.obj U)
  /-- The subgroups are stable under restriction. -/
  map_mem {U V : Cᵒᵖ} (f : U ⟶ V) {x : F.obj U} (hx : x ∈ obj U) : (F.map f).hom x ∈ obj V

namespace SubgroupFunctor

variable {F G : Cᵒᵖ ⥤ GrpCat.{w}}

@[ext]
lemma ext {H K : SubgroupFunctor F} (h : ∀ U, H.obj U = K.obj U) : H = K := by
  cases H; cases K; congr; funext U; exact h U

instance : PartialOrder (SubgroupFunctor F) :=
  PartialOrder.lift obj fun _ _ h ↦ ext fun U ↦ congrFun h U

lemma le_iff {H K : SubgroupFunctor F} : H ≤ K ↔ ∀ U, H.obj U ≤ K.obj U := Iff.rfl

/-- The whole group functor. -/
instance : Top (SubgroupFunctor F) := ⟨{ obj _ := ⊤, map_mem _ _ _ := Subgroup.mem_top _ }⟩

/-- The trivial subgroup functor. -/
instance : Bot (SubgroupFunctor F) :=
  ⟨{ obj _ := ⊥
     map_mem f x hx := by rw [Subgroup.mem_bot] at hx ⊢; rw [hx, map_one] }⟩

@[simp] lemma top_obj (U : Cᵒᵖ) : (⊤ : SubgroupFunctor F).obj U = ⊤ := rfl

@[simp] lemma bot_obj (U : Cᵒᵖ) : (⊥ : SubgroupFunctor F).obj U = ⊥ := rfl

/-- The intersection of two subgroup functors. -/
instance : Min (SubgroupFunctor F) :=
  ⟨fun H K ↦ { obj U := H.obj U ⊓ K.obj U
               map_mem f _ hx := ⟨H.map_mem f hx.1, K.map_mem f hx.2⟩ }⟩

@[simp] lemma inf_obj (H K : SubgroupFunctor F) (U : Cᵒᵖ) : (H ⊓ K).obj U = H.obj U ⊓ K.obj U :=
  rfl

/-- The underlying subfunctor of the presheaf of sets of `F`. -/
def toSubfunctor (H : SubgroupFunctor F) : Subfunctor (F ⋙ forget GrpCat) where
  obj U := (H.obj U : Set (F.obj U))
  map f _ hx := H.map_mem f hx

@[simp] lemma mem_toSubfunctor_obj (H : SubgroupFunctor F) (U : Cᵒᵖ) (x : F.obj U) :
    x ∈ H.toSubfunctor.obj U ↔ x ∈ H.obj U := Iff.rfl

/-- A subgroup functor as a group functor. -/
@[simps obj]
def toPresheaf (H : SubgroupFunctor F) : Cᵒᵖ ⥤ GrpCat.{w} where
  obj U := GrpCat.of (H.obj U)
  map {U V} f := GrpCat.ofHom
    (((F.map f).hom.comp (H.obj U).subtype).codRestrict (H.obj V) fun x ↦ H.map_mem f x.2)
  map_id U := by
    ext x
    exact congr($(F.map_id U).hom x.1)
  map_comp f g := by
    ext x
    exact congr($(F.map_comp f g).hom x.1)

@[simp]
lemma toPresheaf_map_apply (H : SubgroupFunctor F) {U V : Cᵒᵖ} (f : U ⟶ V) (x : H.obj U) :
    ((H.toPresheaf.map f).hom x).1 = (F.map f).hom x.1 := rfl

/-- The inclusion of a subgroup functor. -/
@[simps]
def incl (H : SubgroupFunctor F) : H.toPresheaf ⟶ F where
  app U := GrpCat.ofHom (H.obj U).subtype

instance (H : SubgroupFunctor F) (U : Cᵒᵖ) : Mono (H.incl.app U) :=
  ConcreteCategory.mono_of_injective _ Subtype.val_injective

instance (H : SubgroupFunctor F) : Mono H.incl := NatTrans.mono_of_mono_app _

/-- A subgroup functor is normal (invariant, SGA 3 I 2.3.6) if all its subgroups are normal. -/
def IsNormal (H : SubgroupFunctor F) : Prop := ∀ U, (H.obj U).Normal

/-- The kernel of a morphism of group functors (SGA 3 I 2.3.6.1). -/
def ker (φ : F ⟶ G) : SubgroupFunctor F where
  obj U := (φ.app U).hom.ker
  map_mem {U V} f x hx := by
    rw [MonoidHom.mem_ker] at hx ⊢
    have h := congr($(φ.naturality f).hom x)
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at h
    rw [h, hx, map_one]

@[simp] lemma mem_ker_obj (φ : F ⟶ G) (U : Cᵒᵖ) (x : F.obj U) :
    x ∈ (ker φ).obj U ↔ (φ.app U).hom x = 1 := MonoidHom.mem_ker

lemma ker_isNormal (φ : F ⟶ G) : (ker φ).IsNormal := fun _ ↦ MonoidHom.normal_ker _

lemma ker_eq_bot_iff (φ : F ⟶ G) : ker φ = ⊥ ↔ ∀ U, Function.Injective (φ.app U).hom := by
  refine ⟨fun h U ↦ ?_, fun h ↦ ext fun U ↦ (MonoidHom.ker_eq_bot_iff _).mpr (h U)⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  exact congr($h |>.obj U)

end SubgroupFunctor

/-- An action of a group functor `G` on a presheaf of sets `E` (SGA 3 I 2.3.1): an action of
`G(U)` on `E(U)` for every `U`, compatible with the restriction maps. -/
structure PresheafAction (G : Cᵒᵖ ⥤ GrpCat.{w}) (E : Cᵒᵖ ⥤ Type w) where
  /-- The action of `G(U)` on `E(U)`. -/
  smul (U : Cᵒᵖ) : G.obj U → E.obj U → E.obj U
  one_smul (U : Cᵒᵖ) (x : E.obj U) : smul U 1 x = x
  mul_smul (U : Cᵒᵖ) (g h : G.obj U) (x : E.obj U) : smul U (g * h) x = smul U g (smul U h x)
  map_smul {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : E.obj U) :
    E.map f (smul U g x) = smul V ((G.map f).hom g) (E.map f x)

namespace PresheafAction

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} {E : Cᵒᵖ ⥤ Type w} (a : PresheafAction G E)

lemma inv_smul_smul (U : Cᵒᵖ) (g : G.obj U) (x : E.obj U) : a.smul U g⁻¹ (a.smul U g x) = x := by
  rw [← a.mul_smul, inv_mul_cancel, a.one_smul]

lemma smul_inv_smul (U : Cᵒᵖ) (g : G.obj U) (x : E.obj U) : a.smul U g (a.smul U g⁻¹ x) = x := by
  rw [← a.mul_smul, mul_inv_cancel, a.one_smul]

/-- The invariants `E^G` (SGA 3 I 2.3.2): the sections `x` of `E` over `U` whose restriction to
every `U'` (with a map `U ⟶ U'` in `Cᵒᵖ`) is fixed by `G(U')`. -/
def invariants : Subfunctor E where
  obj U := {x | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj V), a.smul V g (E.map f x) = E.map f x}
  map {U V} i x hx W f g := by
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Functor.map_comp_apply] using
      hx (i ≫ f) g

lemma mem_invariants_obj {U : Cᵒᵖ} (x : E.obj U) :
    x ∈ a.invariants.obj U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj V), a.smul V g (E.map f x) = E.map f x := Iff.rfl

/-- The normalizer `Norm_G F` of a subfunctor `F ⊆ E` (SGA 3 I 2.3.3): the sections `g` of `G`
over `U` such that, after every base change `U ⟶ U'`, `g` maps `F(U')` onto `F(U')`. -/
def normalizer (F : Subfunctor E) : SubgroupFunctor G where
  obj U :=
    { carrier := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : E.obj V),
        a.smul V ((G.map f).hom g) x ∈ F.obj V ↔ x ∈ F.obj V}
      mul_mem' {g h} hg hh V f x := by
        rw [map_mul, a.mul_smul, hg f, hh f]
      one_mem' V f x := by rw [map_one, a.one_smul]
      inv_mem' {g} hg V f x := by
        rw [map_inv, ← hg f, a.smul_inv_smul] }
  map_mem {U V} i g hg W f x := by
    have := hg (i ≫ f) x
    rwa [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at this

lemma mem_normalizer_obj (F : Subfunctor E) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (a.normalizer F).obj U ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : E.obj V),
      a.smul V ((G.map f).hom g) x ∈ F.obj V ↔ x ∈ F.obj V := Iff.rfl

/-- The centralizer `Centr_G F` of a subfunctor `F ⊆ E` (SGA 3 I 2.3.3): the sections `g` of `G`
over `U` which, after every base change `U ⟶ U'`, fix every section of `F` over `U'`. -/
def centralizer (F : Subfunctor E) : SubgroupFunctor G where
  obj U :=
    { carrier := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : E.obj V), x ∈ F.obj V →
        a.smul V ((G.map f).hom g) x = x}
      mul_mem' {g h} hg hh V f x hx := by
        rw [map_mul, a.mul_smul, hh f x hx, hg f x hx]
      one_mem' V f x _ := by rw [map_one, a.one_smul]
      inv_mem' {g} hg V f x hx := by
        conv_lhs => rw [← hg f x hx]
        rw [map_inv, a.inv_smul_smul] }
  map_mem {U V} i g hg W f x hx := by
    have := hg (i ≫ f) x hx
    rwa [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at this

lemma mem_centralizer_obj (F : Subfunctor E) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (a.centralizer F).obj U ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : E.obj V), x ∈ F.obj V →
      a.smul V ((G.map f).hom g) x = x := Iff.rfl

lemma centralizer_le_normalizer (F : Subfunctor E) : a.centralizer F ≤ a.normalizer F := by
  intro U g hg V f x
  refine ⟨fun h ↦ ?_, fun hx ↦ by rwa [hg f x hx]⟩
  have hinv := ((a.centralizer F).obj U).inv_mem hg
  have := hinv f _ h
  rw [map_inv, a.inv_smul_smul] at this
  rwa [← this] at h

variable (G) in
/-- The action of a group functor on itself by conjugation, `g • x = g x g⁻¹`. -/
def conj : PresheafAction G (G ⋙ forget GrpCat) where
  smul U g (x : G.obj U) := g * x * g⁻¹
  one_smul U (x : G.obj U) := by simp
  mul_smul U g h (x : G.obj U) := by simp [_root_.mul_assoc]
  map_smul f g (x : G.obj _) := by simp

@[simp]
lemma conj_smul (U : Cᵒᵖ) (g x : G.obj U) : (conj G).smul U g x = g * x * g⁻¹ := rfl

end PresheafAction

namespace SubgroupFunctor

variable {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- The normalizer of a subgroup functor `H` of `G` (SGA 3 I 2.3.3, for the action of `G` on
itself by conjugation). -/
def normalizer (H : SubgroupFunctor G) : SubgroupFunctor G :=
  (PresheafAction.conj G).normalizer H.toSubfunctor

/-- The centralizer of a subgroup functor `H` of `G` (SGA 3 I 2.3.3, for the action of `G` on
itself by conjugation). -/
def centralizer (H : SubgroupFunctor G) : SubgroupFunctor G :=
  (PresheafAction.conj G).centralizer H.toSubfunctor

/-- The centre of a group functor (SGA 3 I 2.3.6): the centralizer of `G` itself. -/
def center (G : Cᵒᵖ ⥤ GrpCat.{w}) : SubgroupFunctor G := (⊤ : SubgroupFunctor G).centralizer

lemma mem_centralizer_obj (H : SubgroupFunctor G) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ H.centralizer.obj U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V), ∀ x ∈ H.obj V, Commute ((G.map f).hom g) x := by
  refine forall_congr' fun V ↦ forall_congr' fun f ↦ forall_congr' fun x ↦
    imp_congr_right fun _ ↦ ?_
  change _ * x * _ = x ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  rfl

lemma mem_center_obj {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (center G).obj U ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : G.obj V), Commute ((G.map f).hom g) x := by
  rw [center, mem_centralizer_obj]
  simp

lemma mem_normalizer_obj (H : SubgroupFunctor G) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ H.normalizer.obj U ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : G.obj V),
      (G.map f).hom g * x * ((G.map f).hom g)⁻¹ ∈ H.obj V ↔ x ∈ H.obj V := Iff.rfl

lemma le_normalizer (H : SubgroupFunctor G) : H ≤ H.normalizer := fun _ _ hg V f _ ↦
  (H.obj V).mul_mem_cancel_right (inv_mem (H.map_mem f hg)) |>.trans
    ((H.obj V).mul_mem_cancel_left (H.map_mem f hg))

/-- A subgroup functor is normal iff its normalizer is everything. -/
lemma isNormal_iff_normalizer_eq_top (H : SubgroupFunctor G) :
    H.IsNormal ↔ H.normalizer = ⊤ := by
  constructor
  · intro hH
    refine ext fun U ↦ ?_
    rw [top_obj, eq_top_iff]
    intro g _ V f x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (hH V).conj_mem _ hx _⟩
    have := (hH V).conj_mem _ hx ((G.map f).hom g)⁻¹
    simp only [PresheafAction.conj_smul, _root_.mul_assoc, inv_inv, inv_mul_cancel_left,
      inv_mul_cancel, _root_.mul_one] at this
    exact this
  · intro h U
    refine ⟨fun x hx g ↦ ?_⟩
    have hg : g ∈ H.normalizer.obj U := by rw [h]; exact Subgroup.mem_top g
    have := (hg (𝟙 U) x).mpr hx
    simp only [PresheafAction.conj_smul, Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] at this
    exact this

end SubgroupFunctor

section Representable

variable [CartesianMonoidalCategory C] {G H : C} [GrpObj G] [GrpObj H]

/-- The morphism of group functors `Hom(-, G) ⟶ Hom(-, H)` induced by a homomorphism of group
objects. -/
abbrev yonedaGrpObjHom (u : G ⟶ H) [IsMonHom u] : yonedaGrpObj G ⟶ yonedaGrpObj H :=
  yonedaGrp.map (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) u)

@[simp]
lemma yonedaGrpObjHom_app_apply (u : G ⟶ H) [IsMonHom u] (T : Cᵒᵖ) (x : T.unop ⟶ G) :
    ((yonedaGrpObjHom u).app T).hom x = x ≫ u := rfl

/-- The kernel of a homomorphism `u : G ⟶ H` of group objects is represented by the fibre
product `G ×_H 𝟙` of `u` and the unit section `η : 𝟙 ⟶ H` (SGA 3 I 2.3.6.1). -/
noncomputable def kerRepresentableBy (u : G ⟶ H) [IsMonHom u] [HasPullback u η[H]] :
    ((SubgroupFunctor.ker (yonedaGrpObjHom u)).toPresheaf ⋙ forget GrpCat).RepresentableBy
      (pullback u η[H]) where
  homEquiv {X} :=
    { toFun p := ⟨p ≫ pullback.fst u η[H], by
        change (p ≫ pullback.fst u η[H]) ≫ u = 1
        rw [Category.assoc, pullback.condition, Hom.one_def, ← Category.assoc]
        congr 1
        exact toUnit_unique _ _⟩
      invFun x := pullback.lift x.1 (toUnit X) (by rw [← Hom.one_def]; exact x.2)
      left_inv p := by
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · exact toUnit_unique _ _
      right_inv x := Subtype.ext (pullback.lift_fst _ _ _) }
  homEquiv_comp f p := Subtype.ext (Category.assoc f p _)

end Representable

end CategoryTheory
