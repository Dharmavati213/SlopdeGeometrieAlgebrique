/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHom

/-!
# The algebra `p_* p⁻¹ 𝒪_X` of a continuous map into a locally ringed space

Let `X` be a locally ringed space and `p : E → X` a continuous map. The inverse image `p⁻¹ 𝒪_X`
is the sheaf of germ-valued functions on `E` which are locally the germs of a section of `𝒪_X`
(the sheafification of `O ↦ colim_{W ⊇ p(O)} 𝒪_X(W)`); its direct image `p_* p⁻¹ 𝒪_X` is a sheaf
of `𝒪_X`-algebras. For a finite covering `p` this is the coherent `𝒪_X`-algebra of the covering
(SGA 1 XII.4.6, XII.5.1: a finite étale analytic space over `X` is the analytic spectrum of
`p_* 𝒪_E`, and `𝒪_E = p⁻¹ 𝒪_X` for a local isomorphism).

Concretely, for an open `V ⊆ X`:

* `GermFun p V` is the `𝒪_X(V)`-algebra of families `(a(e))_{e ∈ p⁻¹(V)}`, `a(e) ∈ 𝒪_{X,p(e)}`;
* `IsLocallyGerm p a`: every `e` has a neighbourhood `O` on which `a` is the family of germs of a
  single section `f ∈ 𝒪_X(W)`, `p(O) ⊆ W`;
* `coveringSections p V`: the subalgebra of such families (`p` continuous);
* `coveringModule p : X.Modules`, with sections `coveringSections p V` over `V`
  (`coveringModule_sections`; the sheaf condition is `isSheaf_coveringPresheaf`);
* `coveringMul p : coveringModule p ⟶ sheafHom (coveringModule p) (coveringModule p)`, the
  multiplication, and `coveringOne p`, the global section `1`.

References: EGA 0_I 3.7 (inverse images of sheaves); Stacks Project, Tags 008C, 0096.
-/

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace Topology

noncomputable section

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{u}} {E : Type u} [TopologicalSpace E] (p : C(E, X.carrier))

/-- Germ-valued functions on `p⁻¹(V)`: families `(a(e))_{e ∈ p⁻¹(V)}` with `a(e) ∈ 𝒪_{X,p(e)}`. -/
def GermFun (V : Opens X.carrier) : Type u :=
  ∀ e : p ⁻¹' (V : Set X.carrier), X.presheaf.stalk (p e)

namespace GermFun

variable {p}

instance (V : Opens X.carrier) : CommRing (GermFun p V) :=
  inferInstanceAs (CommRing (∀ e : p ⁻¹' (V : Set X.carrier), X.presheaf.stalk (p e)))

@[ext]
lemma ext {V : Opens X.carrier} {a b : GermFun p V} (h : ∀ e, a e = b e) : a = b :=
  funext h

@[simp] lemma add_apply {V : Opens X.carrier} (a b : GermFun p V) (e) : (a + b) e = a e + b e :=
  rfl

@[simp] lemma mul_apply {V : Opens X.carrier} (a b : GermFun p V) (e) : (a * b) e = a e * b e :=
  rfl

@[simp] lemma one_apply {V : Opens X.carrier} (e) : (1 : GermFun p V) e = 1 := rfl

@[simp] lemma zero_apply {V : Opens X.carrier} (e) : (0 : GermFun p V) e = 0 := rfl

variable (p) in
/-- The germs `e ↦ f_{p(e)}` of a section `f ∈ 𝒪_X(V)`, as a ring homomorphism. -/
def ofSection (V : Opens X.carrier) : X.presheaf.obj (op V) →+* GermFun p V :=
  RingHom.pi fun e ↦ (X.presheaf.germ V (p e) e.2).hom

@[simp] lemma ofSection_apply (V : Opens X.carrier) (f : X.presheaf.obj (op V)) (e) :
    ofSection p V f e = X.presheaf.germ V (p e) e.2 f := rfl

instance (V : Opens X.carrier) : Algebra (X.presheaf.obj (op V)) (GermFun p V) :=
  (ofSection p V).toAlgebra

lemma algebraMap_apply (V : Opens X.carrier) (f : X.presheaf.obj (op V)) (e) :
    algebraMap (X.presheaf.obj (op V)) (GermFun p V) f e = X.presheaf.germ V (p e) e.2 f := rfl

lemma smul_apply' (V : Opens X.carrier) (f : X.presheaf.obj (op V)) (a : GermFun p V) (e) :
    (f • a) e = X.presheaf.germ V (p e) e.2 f * a e := rfl

variable (p) in
/-- Restriction of germ-valued functions from `p⁻¹(V)` to `p⁻¹(V')`, `V' ⊆ V`. -/
def res {V V' : Opens X.carrier} (h : V' ≤ V) : GermFun p V →+* GermFun p V' :=
  RingHom.pi fun e ↦ Pi.evalRingHom _ (⟨e.1, h e.2⟩ : p ⁻¹' (V : Set X.carrier))

@[simp] lemma res_apply {V V' : Opens X.carrier} (h : V' ≤ V) (a : GermFun p V) (e) :
    res p h a e = a ⟨e.1, h e.2⟩ := rfl

lemma res_res {V V' V'' : Opens X.carrier} (h : V' ≤ V) (h' : V'' ≤ V') (a : GermFun p V) :
    res p h' (res p h a) = res p (h'.trans h) a := rfl

lemma res_self {V : Opens X.carrier} (a : GermFun p V) : res p le_rfl a = a := rfl

lemma res_smul {V V' : Opens X.carrier} (h : V' ≤ V) (f : X.presheaf.obj (op V))
    (a : GermFun p V) : res p h (f • a) = X.presheaf.map (homOfLE h).op f • res p h a := by
  ext e
  simp only [res_apply, smul_apply']
  rw [TopCat.Presheaf.germ_res_apply]

end GermFun

variable {p} in
/-- Transport of germs along an equality of points. -/
def stalkCast {x y : X.carrier} (h : x = y) : X.presheaf.stalk x ⟶ X.presheaf.stalk y :=
  eqToHom (congrArg X.presheaf.stalk h)

lemma stalkCast_germ {x y : X.carrier} (h : x = y) (W : Opens X.carrier) (hx : x ∈ W)
    (f : X.presheaf.obj (op W)) :
    (stalkCast h).hom (X.presheaf.germ W x hx f) = X.presheaf.germ W y (h ▸ hx) f := by
  subst h
  rfl

@[simp] lemma stalkCast_rfl (x : X.carrier) : stalkCast (rfl : x = x) = 𝟙 _ := rfl

namespace GermFun

variable {p}

/-- A point of the fibre `p⁻¹(x)` lies in `p⁻¹(V)` when `x ∈ V`. -/
lemma mem_preimage_of_mem_fibre {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V)
    (t : p ⁻¹' {x}) : t.1 ∈ p ⁻¹' (V : Set X.carrier) := by
  have h : p t.1 = x := t.2
  change p t.1 ∈ V
  rw [h]
  exact hx

/-- The value at a point `t` of the fibre over `x ∈ V` of a germ-valued function on `p⁻¹(V)`, as
an element of the stalk at `x`. -/
def evalFibre {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V) (t : p ⁻¹' {x}) :
    GermFun p V →+* X.presheaf.stalk x :=
  (stalkCast (show p t.1 = x from t.2)).hom.comp
    (Pi.evalRingHom _ (⟨t.1, mem_preimage_of_mem_fibre hx t⟩ : p ⁻¹' (V : Set X.carrier)))

lemma evalFibre_apply {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V) (t : p ⁻¹' {x})
    (a : GermFun p V) :
    evalFibre hx t a =
      (stalkCast (show p t.1 = x from t.2)).hom (a ⟨t.1, mem_preimage_of_mem_fibre hx t⟩) :=
  rfl

lemma evalFibre_ofSection {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V) (t : p ⁻¹' {x})
    (f : X.presheaf.obj (op V)) : evalFibre hx t (ofSection p V f) = X.presheaf.germ V x hx f := by
  rw [evalFibre_apply, ofSection_apply, stalkCast_germ]

end GermFun

/-- `a` is locally the family of germs of a section of `𝒪_X`: every `e ∈ p⁻¹(V)` has a
neighbourhood `O` in `E` and a section `f ∈ 𝒪_X(W)` with `p(O) ⊆ W` and `a(e') = f_{p(e')}` for
`e' ∈ O ∩ p⁻¹(V)`. -/
def IsLocallyGerm {V : Opens X.carrier} (a : GermFun p V) : Prop :=
  ∀ e : p ⁻¹' (V : Set X.carrier), ∃ (W : Opens X.carrier) (f : X.presheaf.obj (op W)),
    ∃ O ∈ 𝓝 e.1, ∀ e' : p ⁻¹' (V : Set X.carrier), e'.1 ∈ O →
      ∃ h : p e'.1 ∈ W, a e' = X.presheaf.germ W (p e') h f

namespace IsLocallyGerm

variable {p} {V : Opens X.carrier}

lemma ofSection (f : X.presheaf.obj (op V)) : IsLocallyGerm p (GermFun.ofSection p V f) :=
  fun e ↦ ⟨V, f, p ⁻¹' (V : Set X.carrier), (V.isOpen.preimage p.continuous).mem_nhds e.2,
    fun e' _ ↦ ⟨e'.2, rfl⟩⟩

lemma map₂ {a b : GermFun p V} (op' : GermFun p V → GermFun p V → GermFun p V)
    (hop : ∀ (W : Opens X.carrier) (f g : X.presheaf.obj (op W)), ∃ k : X.presheaf.obj (op W),
      ∀ (e' : p ⁻¹' (V : Set X.carrier)) (h : p e'.1 ∈ W) (x y : X.presheaf.stalk (p e')),
        x = X.presheaf.germ W (p e') h f → y = X.presheaf.germ W (p e') h g →
          ∀ c d : GermFun p V, c e' = x → d e' = y → op' c d e' = X.presheaf.germ W (p e') h k)
    (ha : IsLocallyGerm p a) (hb : IsLocallyGerm p b) : IsLocallyGerm p (op' a b) := by
  intro e
  obtain ⟨W₁, f₁, O₁, hO₁, h₁⟩ := ha e
  obtain ⟨W₂, f₂, O₂, hO₂, h₂⟩ := hb e
  obtain ⟨k, hk⟩ := hop (W₁ ⊓ W₂) (X.presheaf.map (homOfLE inf_le_left).op f₁)
    (X.presheaf.map (homOfLE inf_le_right).op f₂)
  refine ⟨W₁ ⊓ W₂, k, O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, fun e' he' ↦ ?_⟩
  obtain ⟨hW₁, ha'⟩ := h₁ e' he'.1
  obtain ⟨hW₂, hb'⟩ := h₂ e' he'.2
  refine ⟨⟨hW₁, hW₂⟩, hk e' ⟨hW₁, hW₂⟩ _ _ ?_ ?_ a b ha' hb'⟩
  · rw [TopCat.Presheaf.germ_res_apply]
  · rw [TopCat.Presheaf.germ_res_apply]

lemma add {a b : GermFun p V} (ha : IsLocallyGerm p a) (hb : IsLocallyGerm p b) :
    IsLocallyGerm p (a + b) :=
  map₂ (· + ·) (fun _ f g ↦ ⟨f + g, fun e' h x y hx hy c d hc hd ↦ by
    simp only [GermFun.add_apply, hc, hd, hx, hy, map_add]⟩) ha hb

lemma mul {a b : GermFun p V} (ha : IsLocallyGerm p a) (hb : IsLocallyGerm p b) :
    IsLocallyGerm p (a * b) :=
  map₂ (· * ·) (fun _ f g ↦ ⟨f * g, fun e' h x y hx hy c d hc hd ↦ by
    simp only [GermFun.mul_apply, hc, hd, hx, hy, map_mul]⟩) ha hb

lemma res {V' : Opens X.carrier} (h : V' ≤ V) {a : GermFun p V} (ha : IsLocallyGerm p a) :
    IsLocallyGerm p (GermFun.res p h a) := by
  intro e
  obtain ⟨W, f, O, hO, hf⟩ := ha ⟨e.1, h e.2⟩
  exact ⟨W, f, O, hO, fun e' he' ↦ hf ⟨e'.1, h e'.2⟩ he'⟩

end IsLocallyGerm

/-- The `𝒪_X(V)`-algebra of sections of `p_* p⁻¹ 𝒪_X` over `V`: germ-valued functions on `p⁻¹(V)`
which are locally germs of sections of `𝒪_X`. -/
def coveringSections (V : Opens X.carrier) :
    Subalgebra (X.presheaf.obj (op V)) (GermFun p V) where
  carrier := {a | IsLocallyGerm p a}
  mul_mem' := IsLocallyGerm.mul
  add_mem' := IsLocallyGerm.add
  algebraMap_mem' f := IsLocallyGerm.ofSection f

lemma mem_coveringSections {V : Opens X.carrier} (a : GermFun p V) :
    a ∈ coveringSections p V ↔ IsLocallyGerm p a := Iff.rfl

/-- Restriction of sections of `p_* p⁻¹ 𝒪_X`, as a ring homomorphism. -/
def coveringRes {V V' : Opens X.carrier} (h : V' ≤ V) :
    coveringSections p V →+* coveringSections p V' where
  toFun a := ⟨GermFun.res p h a.1, IsLocallyGerm.res h a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma coveringRes_apply_coe {V V' : Opens X.carrier} (h : V' ≤ V)
    (a : coveringSections p V) (e) : (coveringRes p h a : GermFun p V') e = a.1 ⟨e.1, h e.2⟩ :=
  rfl

lemma coveringRes_smul {V V' : Opens X.carrier} (h : V' ≤ V) (f : X.presheaf.obj (op V))
    (a : coveringSections p V) :
    coveringRes p h (f • a) = X.presheaf.map (homOfLE h).op f • coveringRes p h a :=
  Subtype.ext (GermFun.res_smul h f a.1)

lemma coveringRes_res {V V' V'' : Opens X.carrier} (h : V' ≤ V) (h' : V'' ≤ V')
    (a : coveringSections p V) : coveringRes p h' (coveringRes p h a) =
      coveringRes p (h'.trans h) a := rfl

/-- The value in `𝒪_{X,x}` of a section over `V ∋ x` at a point `t` of the fibre `p⁻¹(x)`. -/
def coveringEvalFibre {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V) (t : p ⁻¹' {x}) :
    coveringSections p V →+* X.presheaf.stalk x :=
  (GermFun.evalFibre hx t).comp (coveringSections p V).val.toRingHom

lemma coveringEvalFibre_apply {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V)
    (t : p ⁻¹' {x}) (a : coveringSections p V) :
    coveringEvalFibre p hx t a = GermFun.evalFibre hx t a.1 := rfl

lemma coveringEvalFibre_algebraMap {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V)
    (t : p ⁻¹' {x}) (f : X.presheaf.obj (op V)) :
    coveringEvalFibre p hx t (algebraMap _ _ f) = X.presheaf.germ V x hx f :=
  GermFun.evalFibre_ofSection hx t f

instance (V : (Opens X.carrier)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj V) (coveringSections p V.unop) :=
  inferInstanceAs (Module (X.presheaf.obj (op V.unop)) _)

/-- The presheaf of `𝒪_X`-modules `V ↦ coveringSections p V`. -/
def coveringPresheaf : PresheafOfModules X.ringCatSheaf.obj where
  obj V := ModuleCat.of (X.ringCatSheaf.obj.obj V) (coveringSections p V.unop)
  map {_ V'} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V') (coveringSections p V'.unop)))
    { toFun a := coveringRes p i.unop.le a
      map_add' _ _ := map_add _ _ _
      map_smul' f a := coveringRes_smul p i.unop.le f a }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Gluing of compatible germ-valued functions. -/
private lemma existsUnique_gluing {ι : Type u} (U : ι → Opens X.carrier)
    (sf : ∀ i, coveringSections p (U i))
    (hsf : ∀ i j, coveringRes p (inf_le_left : U i ⊓ U j ≤ U i) (sf i) =
      coveringRes p (inf_le_right : U i ⊓ U j ≤ U j) (sf j)) :
    ∃! s : coveringSections p (iSup U), ∀ i, coveringRes p (le_iSup U i) s = sf i := by
  have hmem (e : p ⁻¹' ((iSup U : Opens X.carrier) : Set X.carrier)) :
      ∃ i, p e.1 ∈ U i := by
    have := e.2
    simpa [Opens.mem_iSup] using this
  choose idx hidx using hmem
  have hcompat (i j : ι) (e : E) (hi : p e ∈ U i) (hj : p e ∈ U j) :
      (sf i).1 ⟨e, hi⟩ = (sf j).1 ⟨e, hj⟩ := by
    have := congrArg (fun a : coveringSections p (U i ⊓ U j) ↦ a.1 ⟨e, ⟨hi, hj⟩⟩) (hsf i j)
    exact this
  let s : GermFun p (iSup U) := fun e ↦ (sf (idx e)).1 ⟨e.1, hidx e⟩
  have hs (i : ι) (e : E) (he : p e ∈ U i) (he' : p e ∈ iSup U) :
      s ⟨e, he'⟩ = (sf i).1 ⟨e, he⟩ :=
    hcompat _ _ e _ he
  have hsmem : IsLocallyGerm p s := by
    intro e
    obtain ⟨W, f, O, hO, hf⟩ := (sf (idx e)).2 ⟨e.1, hidx e⟩
    refine ⟨W ⊓ U (idx e), X.presheaf.map (homOfLE inf_le_left).op f,
      O ∩ p ⁻¹' (U (idx e) : Set X.carrier),
      Filter.inter_mem hO (((U (idx e)).isOpen.preimage p.continuous).mem_nhds (hidx e)),
      fun e' he' ↦ ?_⟩
    obtain ⟨hW, hf'⟩ := hf ⟨e'.1, he'.2⟩ he'.1
    refine ⟨⟨hW, he'.2⟩, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply, ← hf']
    exact hs _ _ he'.2 e'.2
  refine ⟨⟨s, hsmem⟩, fun i ↦ Subtype.ext (funext fun e ↦ hs i e.1 e.2 _), fun t ht ↦ ?_⟩
  refine Subtype.ext (funext fun e ↦ ?_)
  have := congrArg (fun a : coveringSections p (U (idx e)) ↦ a.1 ⟨e.1, hidx e⟩) (ht (idx e))
  exact this

/-- `V ↦ coveringSections p V` is a sheaf. -/
lemma isSheaf_coveringPresheaf : TopCat.Presheaf.IsSheaf (coveringPresheaf p).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  exact existsUnique_gluing p U sf hsf

/-- The `𝒪_X`-module `p_* p⁻¹ 𝒪_X`. -/
def coveringModule : X.Modules where
  val := coveringPresheaf p
  isSheaf := isSheaf_coveringPresheaf p

/-- The sections of `p_* p⁻¹ 𝒪_X` over `V` are `coveringSections p V`. -/
def coveringModuleSectionsEquiv (V : Opens X.carrier) :
    (coveringModule p).presheaf.obj (op V) ≃ₗ[X.presheaf.obj (op V)] coveringSections p V :=
  LinearEquiv.refl _ _

lemma coveringModule_map_apply {V V' : Opens X.carrier} (h : V' ≤ V)
    (a : (coveringModule p).presheaf.obj (op V)) :
    coveringModuleSectionsEquiv p V' ((coveringModule p).presheaf.map (homOfLE h).op a) =
      coveringRes p h (coveringModuleSectionsEquiv p V a) := rfl

/-- The unit section `1` of `p_* p⁻¹ 𝒪_X` over `V`. -/
def coveringOne (V : Opens X.carrier) : (coveringModule p).presheaf.obj (op V) :=
  (coveringModuleSectionsEquiv p V).symm 1

/-- Multiplication by a section `a` over `V`, as an `𝒪_V`-linear endomorphism of
`(p_* p⁻¹ 𝒪_X)|_V`. -/
def coveringMulHomOn {V : Opens X.carrier} (a : (coveringModule p).presheaf.obj (op V)) :
    Modules.HomOn (coveringModule p) (coveringModule p) V where
  app W hW :=
    { toFun x := (coveringModuleSectionsEquiv p W).symm
        (coveringRes p hW (coveringModuleSectionsEquiv p V a) * coveringModuleSectionsEquiv p W x)
      map_add' x y := by
        simp only [map_add, mul_add]
      map_smul' f x := by
        simp only [map_smul, RingHom.id_apply]
        exact Algebra.mul_smul_comm (A := coveringSections p W) f _ _ }
  naturality {W W'} hW'W hW x := by
    change coveringRes p (hW'W.trans hW) _ * coveringRes p hW'W _ =
      coveringRes p hW'W (coveringRes p hW _ * _)
    rw [map_mul, coveringRes_res]
    rfl

@[simp] lemma coveringMulHomOn_app {V : Opens X.carrier}
    (a : (coveringModule p).presheaf.obj (op V)) (W : Opens X.carrier) (hW : W ≤ V)
    (x : (coveringModule p).presheaf.obj (op W)) :
    coveringModuleSectionsEquiv p W ((coveringMulHomOn p a).app W hW x) =
      coveringRes p hW (coveringModuleSectionsEquiv p V a) * coveringModuleSectionsEquiv p W x :=
  rfl

/-- The multiplication of `p_* p⁻¹ 𝒪_X`, as a morphism `𝒜 ⟶ ℋom(𝒜, 𝒜)`. -/
def coveringMul : coveringModule p ⟶ Modules.sheafHom (coveringModule p) (coveringModule p) where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun a := coveringMulHomOn p a
          map_zero' := by
            refine Modules.HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
            change coveringRes p hW 0 * _ = 0
            rw [map_zero, zero_mul]
          map_add' a b := by
            refine Modules.HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
            change coveringRes p hW (_ + _) * _ = coveringRes p hW _ * _ + coveringRes p hW _ * _
            rw [map_add, add_mul]
            rfl }
      naturality V V' i := by
        refine AddCommGrpCat.ext fun a ↦ ?_
        refine Modules.HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
        change coveringRes p hW (coveringRes p i.unop.le _) * _ =
          coveringRes p (hW.trans i.unop.le) _ * _
        rw [coveringRes_res]
        rfl }
    fun V f a ↦ by
      refine Modules.HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
      change coveringRes p hW (f • _) * _ = X.presheaf.map (homOfLE hW).op f • (_ * _)
      rw [coveringRes_smul, smul_mul_assoc]
      rfl

lemma coveringMul_app_app {V : Opens X.carrier} (a : (coveringModule p).presheaf.obj (op V))
    (W : Opens X.carrier) (hW : W ≤ V) (x : (coveringModule p).presheaf.obj (op W)) :
    coveringModuleSectionsEquiv p W
      (Modules.HomOn.app ((coveringMul p).val.app (op V) a) W hW x) =
      coveringRes p hW (coveringModuleSectionsEquiv p V a) * coveringModuleSectionsEquiv p W x :=
  rfl

end AlgebraicGeometry.LocallyRingedSpace
