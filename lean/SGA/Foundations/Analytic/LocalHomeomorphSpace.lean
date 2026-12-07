/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoveringModule
import SGA.Foundations.Analytic.Morphisms
import SGA.Foundations.Analytic.OpenSubspace
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The locally ringed space induced by a local homeomorphism

Let `X` be a locally ringed space and `p : E → X` a continuous map. The inverse image `p⁻¹ 𝒪_X`
is the sheaf of rings on `E` whose sections over an open `O` are the germ-valued functions
`(a(e))_{e ∈ O}`, `a(e) ∈ 𝒪_{X,p(e)}`, which are locally the family of germs of a single section
of `𝒪_X` (EGA 0_I 3.7; Stacks Project, Tag 008C). Its stalk at `e` is `𝒪_{X,p(e)}`, so
`(E, p⁻¹ 𝒪_X)` is a locally ringed space, and `p` together with `𝒪_X → p_* p⁻¹ 𝒪_X` is a morphism
of locally ringed spaces inducing isomorphisms on all stalks. When `p` is a local homeomorphism
this morphism is a local isomorphism, and every local isomorphism `Y → X` is of this form (SGA 1
XII.5.1: a finite covering of `X^an` carries a unique structure of analytic space making it étale
over `X^an`).

* `ofLocalHomeomorph p`: the locally ringed space `(E, p⁻¹ 𝒪_X)` (defined for any continuous `p`);
* `toBaseOfLocalHomeomorph p : ofLocalHomeomorph p ⟶ X`, with underlying map `p`;
* `localGermStalkIso p e : 𝒪_{X,p(e)} ≅ (p⁻¹ 𝒪_X)_e`, the stalk map of
  `toBaseOfLocalHomeomorph p` (`isIso_stalkMap_toBaseOfLocalHomeomorph`);
* `isLocalIsomorphism_toBaseOfLocalHomeomorph`: for a local homeomorphism `p` it is a local
  isomorphism;
* `ofLocalHomeomorphIso q : ofLocalHomeomorph q.base.hom ≅ Y` over `X`, for any `q : Y ⟶ X`
  inducing isomorphisms on stalks (uniqueness), and `ofLocalHomeomorphIsoOfIsLocalIsomorphism`
  for local isomorphisms;
* `coveringSectionsEquiv`: the sections of `p_* p⁻¹ 𝒪_X` over `V` are `coveringSections p V`;
* `IsAnalyticSpaceOver.of_isLocalIsomorphism`, `isAnalyticSpaceOver_ofLocalHomeomorph`: analytic
  space structures transfer along local isomorphisms; `isFiniteMap_toBaseOfLocalHomeomorph`.

References: EGA 0_I 3.7; Stacks Project, Tags 008C, 0096.
-/
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace Topology

noncomputable section

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{u}} {E : Type u} [TopologicalSpace E] (p : C(E, X.carrier))

/-- A germ-valued function `(a(e))_{e ∈ O}` on an open `O ⊆ E`, `a(e) ∈ 𝒪_{X,p(e)}`, is locally
the family of germs of a section of `𝒪_X`: every `e ∈ O` has a neighbourhood `N` and a section
`f ∈ 𝒪_X(W)` with `p(N ∩ O) ⊆ W` and `a(e') = f_{p(e')}` for `e' ∈ N ∩ O`. -/
def IsLocallyGermOn {O : Opens E} (a : ∀ e : O, X.presheaf.stalk (p e)) : Prop :=
  ∀ e : O, ∃ (W : Opens X.carrier) (f : X.presheaf.obj (op W)), ∃ N ∈ 𝓝 e.1,
    ∀ e' : O, e'.1 ∈ N → ∃ h : p e'.1 ∈ W, a e' = X.presheaf.germ W (p e') h f

namespace IsLocallyGermOn

variable {p} {O : Opens E}

lemma const (W : Opens X.carrier) (f : X.presheaf.obj (op W)) (hO : ∀ e : O, p e.1 ∈ W) :
    IsLocallyGermOn p (fun e : O ↦ X.presheaf.germ W (p e) (hO e) f) :=
  fun _ ↦ ⟨W, f, Set.univ, Filter.univ_mem, fun e' _ ↦ ⟨hO e', rfl⟩⟩

lemma map₂ {a b : ∀ e : O, X.presheaf.stalk (p e)}
    (op' : ∀ {x : X.carrier}, X.presheaf.stalk x → X.presheaf.stalk x → X.presheaf.stalk x)
    (hop : ∀ (W : Opens X.carrier) (f g : X.presheaf.obj (op W)), ∃ k : X.presheaf.obj (op W),
      ∀ (x : X.carrier) (h : x ∈ W),
        op' (X.presheaf.germ W x h f) (X.presheaf.germ W x h g) = X.presheaf.germ W x h k)
    (ha : IsLocallyGermOn p a) (hb : IsLocallyGermOn p b) :
    IsLocallyGermOn p (fun e ↦ op' (a e) (b e)) := by
  intro e
  obtain ⟨W₁, f₁, N₁, hN₁, h₁⟩ := ha e
  obtain ⟨W₂, f₂, N₂, hN₂, h₂⟩ := hb e
  obtain ⟨k, hk⟩ := hop (W₁ ⊓ W₂) (X.presheaf.map (homOfLE inf_le_left).op f₁)
    (X.presheaf.map (homOfLE inf_le_right).op f₂)
  refine ⟨W₁ ⊓ W₂, k, N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, fun e' he' ↦ ?_⟩
  obtain ⟨hW₁, ha'⟩ := h₁ e' he'.1
  obtain ⟨hW₂, hb'⟩ := h₂ e' he'.2
  refine ⟨⟨hW₁, hW₂⟩, ?_⟩
  change op' (a e') (b e') = _
  rw [← hk, ha', hb', TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]

lemma add {a b : ∀ e : O, X.presheaf.stalk (p e)} (ha : IsLocallyGermOn p a)
    (hb : IsLocallyGermOn p b) : IsLocallyGermOn p (a + b) :=
  map₂ (· + ·) (fun _ f g ↦ ⟨f + g, fun _ _ ↦ (map_add _ _ _).symm⟩) ha hb

lemma mul {a b : ∀ e : O, X.presheaf.stalk (p e)} (ha : IsLocallyGermOn p a)
    (hb : IsLocallyGermOn p b) : IsLocallyGermOn p (a * b) :=
  map₂ (· * ·) (fun _ f g ↦ ⟨f * g, fun _ _ ↦ (map_mul _ _ _).symm⟩) ha hb

lemma neg {a : ∀ e : O, X.presheaf.stalk (p e)} (ha : IsLocallyGermOn p a) :
    IsLocallyGermOn p (-a) :=
  map₂ (fun x _ ↦ -x) (fun _ f _ ↦ ⟨-f, fun _ _ ↦ (map_neg _ _).symm⟩) ha ha

lemma zero : IsLocallyGermOn p (0 : ∀ e : O, X.presheaf.stalk (p e)) :=
  fun _ ↦ ⟨⊤, 0, Set.univ, Filter.univ_mem, fun _ _ ↦ ⟨trivial, (map_zero _).symm⟩⟩

lemma one : IsLocallyGermOn p (1 : ∀ e : O, X.presheaf.stalk (p e)) :=
  fun _ ↦ ⟨⊤, 1, Set.univ, Filter.univ_mem, fun _ _ ↦ ⟨trivial, (map_one _).symm⟩⟩

end IsLocallyGermOn

/-- "Locally the germs of a section of `𝒪_X`", as a local predicate on germ-valued functions on
`E`. -/
def localGermPredicate :
    TopCat.LocalPredicate (fun e : TopCat.of E ↦ (X.presheaf.stalk (p e) : Type u)) where
  pred {O} a := IsLocallyGermOn p (O := O) a
  res {O O'} i a ha e := by
    obtain ⟨W, f, N, hN, hf⟩ := ha ⟨e.1, i.le e.2⟩
    exact ⟨W, f, N, hN, fun e' he' ↦ hf ⟨e'.1, i.le e'.2⟩ he'⟩
  locality {O} a ha e := by
    obtain ⟨V, heV, i, hV⟩ := ha e
    obtain ⟨W, f, N, hN, hf⟩ := hV ⟨e.1, heV⟩
    refine ⟨W, f, N ∩ V, Filter.inter_mem hN (V.isOpen.mem_nhds heV), fun e' he' ↦ ?_⟩
    exact hf ⟨e'.1, he'.2⟩ he'.1

/-- The ring of sections of `p⁻¹ 𝒪_X` over an open `O ⊆ E`. -/
def localGermSubring (O : Opens E) : Subring (∀ e : O, X.presheaf.stalk (p e)) where
  carrier := {a | IsLocallyGermOn p a}
  mul_mem' := IsLocallyGermOn.mul
  one_mem' := IsLocallyGermOn.one
  add_mem' := IsLocallyGermOn.add
  zero_mem' := IsLocallyGermOn.zero
  neg_mem' := IsLocallyGermOn.neg

/-- The inverse image `p⁻¹ 𝒪_X`, as a sheaf of types. -/
def localGermSheafInType : TopCat.Sheaf (Type u) (TopCat.of E) :=
  TopCat.subsheafToTypes (localGermPredicate p)

instance (O : (Opens (TopCat.of E))ᵒᵖ) : CommRing ((localGermSheafInType p).obj.obj O) :=
  (localGermSubring p O.unop).toCommRing

@[simp] lemma localGermSheafInType.add_apply {O : (Opens (TopCat.of E))ᵒᵖ}
    (a b : (localGermSheafInType p).obj.obj O) (e) : (a + b).1 e = a.1 e + b.1 e := rfl

@[simp] lemma localGermSheafInType.mul_apply {O : (Opens (TopCat.of E))ᵒᵖ}
    (a b : (localGermSheafInType p).obj.obj O) (e) : (a * b).1 e = a.1 e * b.1 e := rfl

/-- The inverse image `p⁻¹ 𝒪_X`, as a presheaf of rings. -/
def localGermPresheaf : (TopCat.of E).Presheaf CommRingCat where
  obj O := .of ((localGermSheafInType p).obj.obj O)
  map i := CommRingCat.ofHom
    { toFun := (localGermSheafInType p).obj.map i
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_one' := rfl
      map_zero' := rfl }

/-- The presheaf of rings `p⁻¹ 𝒪_X` has the sheaf of types `localGermSheafInType p` as underlying
presheaf of types. -/
def localGermPresheafCompForget :
    localGermPresheaf p ⋙ forget CommRingCat ≅ (localGermSheafInType p).obj :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

lemma isSheaf_localGermPresheaf : (localGermPresheaf p).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp _ _).mpr
    (TopCat.Presheaf.isSheaf_of_iso (localGermPresheafCompForget p).symm
      (localGermSheafInType p).property)

/-- The value at `e ∈ O` of a section of `p⁻¹ 𝒪_X` over `O`. -/
def localGermEval (O : Opens (TopCat.of E)) (e : E) (he : e ∈ O) :
    (localGermPresheaf p).obj (op O) →+* X.presheaf.stalk (p e) where
  toFun a := a.1 ⟨e, he⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma localGermEval_map {O O' : Opens (TopCat.of E)} (i : O' ⟶ O) (e : E) (he : e ∈ O')
    (a : (localGermPresheaf p).obj (op O)) :
    localGermEval p O' e he ((localGermPresheaf p).map i.op a) = localGermEval p O e (i.le he) a :=
  rfl

/-- The evaluation `(p⁻¹ 𝒪_X)_e → 𝒪_{X,p(e)}` of germs at `e`. -/
def localGermStalkEval (e : E) :
    (localGermPresheaf p).stalk e ⟶ X.presheaf.stalk (p e) :=
  Limits.colimit.desc _
    { pt := X.presheaf.stalk (p e)
      ι :=
        { app U := CommRingCat.ofHom (localGermEval p U.unop.1 e U.unop.2)
          naturality _ _ _ := rfl } }

@[reassoc (attr := simp)]
lemma germ_localGermStalkEval (O : Opens (TopCat.of E)) (e : E) (he : e ∈ O) :
    (localGermPresheaf p).germ O e he ≫ localGermStalkEval p e =
      CommRingCat.ofHom (localGermEval p O e he) :=
  Limits.colimit.ι_desc _ _

lemma localGermStalkEval_germ (O : Opens (TopCat.of E)) (e : E) (he : e ∈ O)
    (a : (localGermPresheaf p).obj (op O)) :
    localGermStalkEval p e ((localGermPresheaf p).germ O e he a) = a.1 ⟨e, he⟩ := by
  rw [← CommRingCat.comp_apply, germ_localGermStalkEval]
  rfl

/-- `p` as a morphism of topological spaces. -/
abbrev localGermBase : TopCat.of E ⟶ X.carrier := TopCat.ofHom p

/-- The germs `e ↦ f_{p(e)}` of a section `f ∈ 𝒪_X(W)`, as a section of `p⁻¹ 𝒪_X` over
`p⁻¹(W)`. -/
def localGermOfSection (W : Opens X.carrier) : X.presheaf.obj (op W) →+*
    (localGermPresheaf p).obj (op ((Opens.map (localGermBase p)).obj W)) where
  toFun f := ⟨fun e ↦ X.presheaf.germ W (p e) e.2 f, IsLocallyGermOn.const W f fun e ↦ e.2⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

lemma localGermOfSection_apply (W : Opens X.carrier) (f : X.presheaf.obj (op W)) (e) :
    (localGermOfSection p W f).1 e = X.presheaf.germ W (p e) e.2 f := rfl

/-- The comorphism `𝒪_X → p_* p⁻¹ 𝒪_X`. -/
def localGermComorphism : X.presheaf ⟶ localGermBase p _* localGermPresheaf p where
  app W := CommRingCat.ofHom (localGermOfSection p W.unop)
  naturality W W' i := by
    ext f
    refine Subtype.ext (funext fun e ↦ ?_)
    exact TopCat.Presheaf.germ_res_apply' _ _ _ _ _

/-- `(E, p⁻¹ 𝒪_X)` as a presheafed space. -/
def localGermPresheafedSpace : PresheafedSpace CommRingCat.{u} :=
  ⟨TopCat.of E, localGermPresheaf p⟩

/-- The morphism of presheafed spaces `(E, p⁻¹ 𝒪_X) → X`. -/
def localGermHom : (localGermPresheafedSpace p).Hom X.toPresheafedSpace :=
  ⟨localGermBase p, localGermComorphism p⟩

@[reassoc (attr := simp)]
lemma stalkMap_localGermHom_localGermStalkEval (e : E) :
    (localGermHom p).stalkMap e ≫ localGermStalkEval p e = 𝟙 _ := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  rw [PresheafedSpace.stalkMap_germ_assoc, Category.comp_id]
  erw [germ_localGermStalkEval]
  rfl

@[reassoc (attr := simp)]
lemma localGermStalkEval_stalkMap_localGermHom (e : E) :
    localGermStalkEval p e ≫ (localGermHom p).stalkMap e = 𝟙 _ := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun O he ↦ ?_
  ext a
  rw [germ_localGermStalkEval_assoc, Category.comp_id]
  obtain ⟨W, f, N, hN, hf⟩ := a.2 ⟨e, he⟩
  obtain ⟨t, htN, ht, het⟩ := mem_nhds_iff.mp hN
  let O' : Opens (TopCat.of E) := O ⊓ ⟨t, ht⟩
  have hO'W : O' ≤ (Opens.map (localGermBase p)).obj W :=
    fun e' he' ↦ (hf ⟨e', he'.1⟩ (htN he'.2)).1
  have hval : a.1 ⟨e, he⟩ = X.presheaf.germ W (p e) (hO'W ⟨he, het⟩) f :=
    (hf ⟨e, he⟩ (htN het)).2
  change (localGermHom p).stalkMap e (a.1 ⟨e, he⟩) = _
  rw [hval]
  erw [PresheafedSpace.stalkMap_germ_apply]
  refine TopCat.Presheaf.germ_ext _ O' ⟨he, het⟩ (homOfLE hO'W) (homOfLE inf_le_left) ?_
  refine Subtype.ext (funext fun e' ↦ ?_)
  exact (hf ⟨e'.1, e'.2.1⟩ (htN e'.2.2)).2.symm

/-- The stalk of `p⁻¹ 𝒪_X` at `e` is `𝒪_{X,p(e)}` (Stacks Project, Tag 0096). -/
@[simps]
def localGermStalkIso (e : E) :
    X.presheaf.stalk (p e) ≅ (localGermPresheaf p).stalk e where
  hom := (localGermHom p).stalkMap e
  inv := localGermStalkEval p e
  hom_inv_id := stalkMap_localGermHom_localGermStalkEval p e
  inv_hom_id := localGermStalkEval_stalkMap_localGermHom p e

instance isIso_stalkMap_localGermHom (e : E) : IsIso ((localGermHom p).stalkMap e) :=
  (localGermStalkIso p e).isIso_hom

instance isIso_localGermStalkEval (e : E) : IsIso (localGermStalkEval p e) :=
  (localGermStalkIso p e).isIso_inv

/-- The locally ringed space `(E, p⁻¹ 𝒪_X)` induced on `E` by a continuous map `p : E → X`; for a
local homeomorphism `p` this is the unique structure of locally ringed space on `E` making `p` a
local isomorphism (EGA 0_I 3.7; SGA 1 XII.5.1). -/
def ofLocalHomeomorph : LocallyRingedSpace.{u} where
  toPresheafedSpace := localGermPresheafedSpace p
  IsSheaf := isSheaf_localGermPresheaf p
  isLocalRing e := (localGermStalkIso p e).commRingCatIsoToRingEquiv.isLocalRing

/-- The morphism `(E, p⁻¹ 𝒪_X) ⟶ X` with underlying map `p`. -/
def toBaseOfLocalHomeomorph : ofLocalHomeomorph p ⟶ X :=
  ⟨localGermHom p, fun e ↦ isLocalHom_of_isIso ((localGermHom p).stalkMap e)⟩

@[simp] lemma toBaseOfLocalHomeomorph_base_apply (e : E) :
    (toBaseOfLocalHomeomorph p).base e = p e := rfl

lemma toBaseOfLocalHomeomorph_c_app (W : Opens X.carrier) (f : X.presheaf.obj (op W)) (e) :
    ((toBaseOfLocalHomeomorph p).c.app (op W) f).1 e = X.presheaf.germ W (p e) e.2 f := rfl

instance isIso_stalkMap_toBaseOfLocalHomeomorph (e : E) :
    IsIso ((toBaseOfLocalHomeomorph p).stalkMap e) :=
  isIso_stalkMap_localGermHom p e

section DirectImage

/-- The sections of the direct image `p_* p⁻¹ 𝒪_X` over `V ⊆ X`, i.e. the sections of
`p⁻¹ 𝒪_X` over `p⁻¹(V)`, are the sections `coveringSections p V` of the `𝒪_X`-algebra
`coveringModule p`. -/
def coveringSectionsEquiv (V : Opens X.carrier) :
    (ofLocalHomeomorph p).presheaf.obj
        (op ((Opens.map (toBaseOfLocalHomeomorph p).base).obj V)) ≃+* coveringSections p V where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma coveringSectionsEquiv_apply_coe (V : Opens X.carrier)
    (a : (ofLocalHomeomorph p).presheaf.obj
      (op ((Opens.map (toBaseOfLocalHomeomorph p).base).obj V))) (e) :
    (coveringSectionsEquiv p V a).1 e = a.1 e := rfl

/-- `coveringSectionsEquiv` sends the pullback `p^♯ f` of a section `f ∈ 𝒪_X(V)` to
`algebraMap f`. -/
lemma coveringSectionsEquiv_c_app (V : Opens X.carrier) (f : X.presheaf.obj (op V)) :
    coveringSectionsEquiv p V ((toBaseOfLocalHomeomorph p).c.app (op V) f) =
      algebraMap (X.presheaf.obj (op V)) (coveringSections p V) f := rfl

/-- `coveringSectionsEquiv` commutes with restrictions. -/
lemma coveringSectionsEquiv_map {V V' : Opens X.carrier} (h : V' ≤ V)
    (a : (ofLocalHomeomorph p).presheaf.obj
      (op ((Opens.map (toBaseOfLocalHomeomorph p).base).obj V))) :
    coveringSectionsEquiv p V' ((ofLocalHomeomorph p).presheaf.map
        ((Opens.map (toBaseOfLocalHomeomorph p).base).map (homOfLE h)).op a) =
      coveringRes p h (coveringSectionsEquiv p V a) := rfl

end DirectImage

section Uniqueness

variable {Y : LocallyRingedSpace.{u}} (q : Y ⟶ X) [∀ y, IsIso (q.stalkMap y)]

/-- For `q : Y ⟶ X` inducing isomorphisms on stalks, the germ-valued function
`y ↦ (q_y)⁻¹(t_y)` attached to a section `t` of `𝒪_Y` is locally the family of germs of a
section of `𝒪_X`. -/
lemma isLocallyGermOn_inv_stalkMap (U : Opens Y.carrier) (t : Y.presheaf.obj (op U)) :
    IsLocallyGermOn q.base.hom (O := U)
      (fun y ↦ inv (q.stalkMap y.1) (Y.presheaf.germ U y.1 y.2 t)) := by
  intro y
  obtain ⟨W, hyW, s, hs⟩ := X.presheaf.exists_germ_eq (inv (q.stalkMap y.1)
    (Y.presheaf.germ U y.1 y.2 t))
  have h₁ : Y.presheaf.germ ((Opens.map q.base).obj W) y.1 hyW (q.c.app (op W) s) =
      Y.presheaf.germ U y.1 y.2 t := by
    rw [← stalkMap_germ_apply, hs]
    exact (CommRingCat.comp_apply _ _ _).symm.trans (by simp)
  obtain ⟨V, hyV, iW, iU, hV⟩ := Y.presheaf.germ_eq y.1 hyW y.2 _ _ h₁
  refine ⟨W, s, V, V.isOpen.mem_nhds hyV, fun y' hy' ↦ ⟨iW.le hy', ?_⟩⟩
  change inv (q.stalkMap y'.1) (Y.presheaf.germ U y'.1 y'.2 t) = _
  rw [← TopCat.Presheaf.germ_res_apply _ iU _ hy', ← hV, TopCat.Presheaf.germ_res_apply,
    ← stalkMap_germ_apply]
  exact (CommRingCat.comp_apply _ _ _).symm.trans (by simp)

/-- The ring homomorphism `t ↦ (y ↦ (q_y)⁻¹(t_y))` from `𝒪_Y(U)` to the sections of
`q⁻¹ 𝒪_X` over `U`. -/
def invStalkMapSection (U : Opens Y.carrier) :
    Y.presheaf.obj (op U) →+* (localGermPresheaf q.base.hom).obj (op U) where
  toFun t := ⟨fun y ↦ inv (q.stalkMap y.1) (Y.presheaf.germ U y.1 y.2 t),
    isLocallyGermOn_inv_stalkMap q U t⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp only [map_one]; rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ by simp only [map_mul]; rfl)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp only [map_zero]; rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp only [map_add]; rfl)

/-- The comparison morphism `(Y, q⁻¹ 𝒪_X) ⟶ Y` (identity on points) for `q : Y ⟶ X` inducing
isomorphisms on stalks, as a morphism of presheafed spaces. -/
def fromOfLocalHomeomorphHom : (localGermPresheafedSpace q.base.hom).Hom Y.toPresheafedSpace :=
  ⟨TopCat.ofHom (ContinuousMap.id Y.carrier),
    { app U := CommRingCat.ofHom (invStalkMapSection q U.unop)
      naturality U U' i := by
        ext t
        refine Subtype.ext (funext fun y ↦ ?_)
        change inv (q.stalkMap y.1) (Y.presheaf.germ U'.unop y.1 y.2 (Y.presheaf.map i t)) =
          inv (q.stalkMap y.1) (Y.presheaf.germ U.unop y.1 (i.unop.le y.2) t)
        rw [TopCat.Presheaf.germ_res_apply'] }⟩

lemma stalkMap_fromOfLocalHomeomorphHom_localGermStalkEval (y : Y) :
    (fromOfLocalHomeomorphHom q).stalkMap y ≫ localGermStalkEval q.base.hom y =
      inv (q.stalkMap y) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  rw [PresheafedSpace.stalkMap_germ_assoc]
  erw [germ_localGermStalkEval]
  ext t
  rfl

instance isIso_stalkMap_fromOfLocalHomeomorphHom (y : Y) :
    IsIso ((fromOfLocalHomeomorphHom q).stalkMap y) := by
  have : IsIso ((fromOfLocalHomeomorphHom q).stalkMap y ≫ localGermStalkEval q.base.hom y) := by
    rw [stalkMap_fromOfLocalHomeomorphHom_localGermStalkEval]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (localGermStalkEval q.base.hom y)

/-- The comparison morphism `(Y, q⁻¹ 𝒪_X) ⟶ Y` (identity on points) for `q : Y ⟶ X` inducing
isomorphisms on stalks. -/
def fromOfLocalHomeomorph : ofLocalHomeomorph q.base.hom ⟶ Y :=
  ⟨fromOfLocalHomeomorphHom q,
    fun y ↦ isLocalHom_of_isIso ((fromOfLocalHomeomorphHom q).stalkMap y)⟩

instance isIso_stalkMap_fromOfLocalHomeomorph (y : Y) :
    IsIso ((fromOfLocalHomeomorph q).stalkMap y) :=
  isIso_stalkMap_fromOfLocalHomeomorphHom q y

instance isIso_fromOfLocalHomeomorph : IsIso (fromOfLocalHomeomorph q) := by
  have : LocallyRingedSpace.IsOpenImmersion (fromOfLocalHomeomorph q) :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ IsOpenEmbedding.id
  have : Epi (fromOfLocalHomeomorph q).base :=
    (TopCat.epi_iff_surjective _).mpr Function.surjective_id
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

@[reassoc (attr := simp)]
lemma fromOfLocalHomeomorph_comp : fromOfLocalHomeomorph q ≫ q =
    toBaseOfLocalHomeomorph q.base.hom := by
  refine LocallyRingedSpace.Hom.ext' (PresheafedSpace.Hom.ext _ _ rfl ?_)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  ext W s
  refine Subtype.ext (funext fun y ↦ ?_)
  change inv (q.stalkMap y.1) (Y.presheaf.germ ((Opens.map q.base).obj W) y.1 y.2
    (q.c.app (op W) s)) = X.presheaf.germ W (q.base y.1) y.2 s
  rw [← stalkMap_germ_apply]
  exact (CommRingCat.comp_apply _ _ _).symm.trans (by simp)

/-- **Uniqueness of the structure induced by a local homeomorphism.** A morphism of locally ringed
spaces `q : Y ⟶ X` inducing isomorphisms on all stalks (e.g. a local isomorphism) is isomorphic over
`X` to `(Y, q⁻¹ 𝒪_X) ⟶ X` (`fromOfLocalHomeomorph_comp`). -/
def ofLocalHomeomorphIso : ofLocalHomeomorph q.base.hom ≅ Y :=
  asIso (fromOfLocalHomeomorph q)

@[simp] lemma ofLocalHomeomorphIso_hom :
    (ofLocalHomeomorphIso q).hom = fromOfLocalHomeomorph q := rfl

@[reassoc (attr := simp)]
lemma ofLocalHomeomorphIso_inv_comp : (ofLocalHomeomorphIso q).inv ≫
    toBaseOfLocalHomeomorph q.base.hom = q := by
  rw [Iso.inv_comp_eq, ofLocalHomeomorphIso_hom, fromOfLocalHomeomorph_comp]

end Uniqueness

section LocalIsomorphism

open AnalyticGeometry

/-- If `p` is a local homeomorphism, then `(E, p⁻¹ 𝒪_X) ⟶ X` is a local isomorphism: on an open
set where `p` is an open embedding it is an open immersion, since it induces isomorphisms on
stalks. -/
theorem isLocalIsomorphism_toBaseOfLocalHomeomorph {X : LocallyRingedSpace.{0}} {E : Type}
    [TopologicalSpace E] {p : C(E, X.carrier)} (hp : IsLocalHomeomorph p) :
    IsLocalIsomorphism (toBaseOfLocalHomeomorph p) := by
  intro e
  obtain ⟨φ, heφ, hφ⟩ := hp e
  let U : Opens (ofLocalHomeomorph p) := ⟨φ.source, φ.open_source⟩
  refine ⟨U, heφ, ?_⟩
  set f := (ofLocalHomeomorph p).ofRestrict U.isOpenEmbedding ≫ toBaseOfLocalHomeomorph p
  have hemb : IsOpenEmbedding f.base := by
    have h : (⇑f.base : U → X.carrier) = φ.source.domRestrict φ := by
      funext x
      exact congrFun hφ x.1
    rw [h]
    exact φ.isOpenEmbedding_restrict
  have (x : U) : IsIso (f.stalkMap x) := by
    rw [stalkMap_comp]
    infer_instance
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso f hemb

/-- A local isomorphism induces isomorphisms on all stalks. -/
lemma isIso_stalkMap_of_isLocalIsomorphism {X Y : LocallyRingedSpace.{0}} {q : Y ⟶ X}
    (hq : IsLocalIsomorphism q) (y : Y) : IsIso (q.stalkMap y) := by
  obtain ⟨U, hyU, hU⟩ := hq y
  have h := LocallyRingedSpace.IsOpenImmersion.stalk_iso
    (Y.ofRestrict U.isOpenEmbedding ≫ q) ⟨y, hyU⟩
  rw [stalkMap_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.stalkMap y)
    ((Y.ofRestrict U.isOpenEmbedding).stalkMap ⟨y, hyU⟩) inferInstance h

/-- The underlying map of a local isomorphism is a local homeomorphism. -/
lemma isLocalHomeomorph_of_isLocalIsomorphism {X Y : LocallyRingedSpace.{0}} {q : Y ⟶ X}
    (hq : IsLocalIsomorphism q) : IsLocalHomeomorph q.base := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro y
  obtain ⟨U, hyU, hU⟩ := hq y
  exact ⟨(U : Set Y), U.isOpen.mem_nhds hyU, hU.base_open⟩

/-- **Uniqueness** (SGA 1 XII.5.1, remark): a local isomorphism `q : Y ⟶ X` is isomorphic over `X`
to the structure `(Y, q⁻¹ 𝒪_X)` induced by its underlying map
(`ofLocalHomeomorphIso_inv_comp`). -/
def ofLocalHomeomorphIsoOfIsLocalIsomorphism {X Y : LocallyRingedSpace.{0}} (q : Y ⟶ X)
    (hq : IsLocalIsomorphism q) : ofLocalHomeomorph q.base.hom ≅ Y :=
  have := isIso_stalkMap_of_isLocalIsomorphism hq
  ofLocalHomeomorphIso q

lemma ofLocalHomeomorphIsoOfIsLocalIsomorphism_inv_comp {X Y : LocallyRingedSpace.{0}}
    (q : Y ⟶ X) (hq : IsLocalIsomorphism q) :
    (ofLocalHomeomorphIsoOfIsLocalIsomorphism q hq).inv ≫ toBaseOfLocalHomeomorph q.base.hom =
      q :=
  have := isIso_stalkMap_of_isLocalIsomorphism hq
  ofLocalHomeomorphIso_inv_comp q

end LocalIsomorphism

end AlgebraicGeometry.LocallyRingedSpace

namespace AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion

/-- The lift of an open immersion `g` through an open immersion `f` with larger image is an open
immersion. -/
theorem isOpenImmersion_lift {X Y Z : LocallyRingedSpace} (f : X ⟶ Z) (g : Y ⟶ Z)
    [hf : LocallyRingedSpace.IsOpenImmersion f] [hg : LocallyRingedSpace.IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) :
    LocallyRingedSpace.IsOpenImmersion (lift f g H) := by
  have hemb : IsOpenEmbedding (lift f g H).base := by
    have : (⇑f.base ∘ ⇑(lift f g H).base) = g.base := by
      rw [← TopCat.coe_comp, ← LocallyRingedSpace.comp_base, lift_fac]
    have h : IsOpenEmbedding g.base := hg.base_open
    rw [← this] at h
    exact (IsOpenEmbedding.of_comp_iff _ hf.base_open).mp h
  have (y : Y) : IsIso ((lift f g H).stalkMap y) := by
    have h : IsIso ((lift f g H ≫ f).stalkMap y) := by
      rw [lift_fac]
      infer_instance
    rw [stalkMap_comp] at h
    exact IsIso.of_isIso_comp_left (f.stalkMap ((lift f g H).base y)) _
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hemb

end AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion

namespace AnalyticGeometry

open AlgebraicGeometry

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The morphism of local models induced by an analytic map is `𝕜`-linear. -/
lemma LocalModelData.AnalyticMap.isKLinear_toHom {E E' : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {D' : LocalModelData 𝕜 E'}
    {D : LocalModelData 𝕜 E} (Φ : LocalModelData.AnalyticMap D' D) :
    LocalModelData.IsKLinear Φ.toHom := fun c ↦ by
  refine Subtype.ext (funext fun y ↦ ?_)
  change Φ.fiberMap y.1 (D.constFiber (Φ.pointMap y.1) c) = D'.constFiber y.1 c
  rw [LocalModelData.constFiber_apply, Φ.fiberMap_classOf]
  rfl

/-- In a `𝕜`-analytic space, every point lies in the image of an open immersion from a local model
compatible with the `𝕜`-structures. -/
lemma IsAnalyticSpaceOver.exists_isOpenImmersion {X : LocallyRingedSpace.{0}}
    {s : X ⟶ specField 𝕜} (h : IsAnalyticSpaceOver 𝕜 X s) (x : X) :
    ∃ (n : ℕ) (D : LocalModelData 𝕜 (Fin n → 𝕜)) (ι : D.toLocallyRingedSpace ⟶ X),
      LocallyRingedSpace.IsOpenImmersion ι ∧ x ∈ Set.range ι.base ∧ ι ≫ s = D.toSpecField := by
  obtain ⟨U, hxU, n, D, e, he⟩ := h x
  refine ⟨n, D, e.inv ≫ X.ofRestrict U.isOpenEmbedding, inferInstance,
    ⟨e.hom.base ⟨x, hxU⟩, ?_⟩, ?_⟩
  · change (X.ofRestrict U.isOpenEmbedding).base (e.inv.base (e.hom.base ⟨x, hxU⟩)) = x
    rw [LocallyRingedSpace.iso_hom_base_inv_base_apply]
    rfl
  · rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]

/-- A locally ringed space in which every point lies in the image of an open immersion from a
local model compatible with the `𝕜`-structures is a `𝕜`-analytic space. -/
lemma isAnalyticSpaceOver_of_forall_exists_isOpenImmersion {X : LocallyRingedSpace.{0}}
    {s : X ⟶ specField 𝕜}
    (h : ∀ x : X, ∃ (n : ℕ) (D : LocalModelData 𝕜 (Fin n → 𝕜)) (ι : D.toLocallyRingedSpace ⟶ X),
      LocallyRingedSpace.IsOpenImmersion ι ∧ x ∈ Set.range ι.base ∧ ι ≫ s = D.toSpecField) :
    IsAnalyticSpaceOver 𝕜 X s := by
  intro x
  obtain ⟨n, D, ι, hι, hx, hs⟩ := h x
  let U : Opens X := ⟨Set.range ι.base, hι.base_open.isOpen_range⟩
  have hU : Set.range (X.ofRestrict U.isOpenEmbedding).base = Set.range ι.base :=
    TopologicalSpace.Opens.set_range_inclusion' U
  let a := LocallyRingedSpace.IsOpenImmersion.lift ι (X.ofRestrict U.isOpenEmbedding) hU.le
  let b := LocallyRingedSpace.IsOpenImmersion.lift (X.ofRestrict U.isOpenEmbedding) ι hU.ge
  have ha : a ≫ ι = X.ofRestrict U.isOpenEmbedding :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ X.ofRestrict U.isOpenEmbedding = ι :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, hx, n, D, ⟨a, b, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (X.ofRestrict U.isOpenEmbedding), Category.assoc, hb, ha,
      Category.id_comp]
  · rw [← cancel_mono ι, Category.assoc, ha, hb, Category.id_comp]
  · change a ≫ D.toSpecField = _
    rw [← hs, ← Category.assoc, ha]

/-- An analytic space structure transfers along local isomorphisms: if `f : Y ⟶ X` is a local
isomorphism and `X` is a `𝕜`-analytic space, then so is `Y`, with the `𝕜`-structure `f ≫ s`. -/
theorem IsAnalyticSpaceOver.of_isLocalIsomorphism {X Y : LocallyRingedSpace.{0}}
    {s : X ⟶ specField 𝕜} (hX : IsAnalyticSpaceOver 𝕜 X s) {f : Y ⟶ X}
    (hf : IsLocalIsomorphism f) : IsAnalyticSpaceOver 𝕜 Y (f ≫ s) := by
  refine isAnalyticSpaceOver_of_forall_exists_isOpenImmersion fun y ↦ ?_
  obtain ⟨U, hyU, hU⟩ := hf y
  set g := Y.ofRestrict U.isOpenEmbedding ≫ f
  obtain ⟨n, D, ι, hι, ⟨d, hd⟩, hs⟩ := hX.exists_isOpenImmersion (f.base y)
  -- the open set of `Z(D)` mapping into the image of `g`, written as `Z(D) ∩ U'`
  have hA : IsOpen (ι.base ⁻¹' Set.range g.base) :=
    hU.base_open.isOpen_range.preimage ι.base.hom.continuous
  obtain ⟨U', hU', hA'⟩ := isOpen_induced_iff.mp hA
  let D' := D.restrictU U' hU'
  let j := (LocalModelData.inclusionMap D U' hU').toHom
  have hj : LocallyRingedSpace.IsOpenImmersion j :=
    LocalModelData.isOpenImmersion_inclusion D U' hU'
  have hjι : Set.range (j ≫ ι).base ⊆ Set.range g.base := by
    rintro _ ⟨z, rfl⟩
    have hz : (z : Fin n → 𝕜) ∈ U' := (LocalModelData.mem_zeroSet_restrictU.mp z.2).2
    have : j.base z ∈ ι.base ⁻¹' Set.range g.base := by
      rw [← hA']
      exact hz
    exact this
  let ι' := LocallyRingedSpace.IsOpenImmersion.lift g (j ≫ ι) hjι
  have hι' : LocallyRingedSpace.IsOpenImmersion ι' :=
    LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hι'g : ι' ≫ g = j ≫ ι := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  refine ⟨n, D', ι' ≫ Y.ofRestrict U.isOpenEmbedding, inferInstance, ?_, ?_⟩
  · -- `y` is in the image
    have hdA : d ∈ ι.base ⁻¹' Set.range g.base := ⟨⟨y, hyU⟩, hd.symm⟩
    rw [← hA'] at hdA
    let d' : D'.zeroSet := ⟨d.1, LocalModelData.mem_zeroSet_restrictU.mpr ⟨d.2, hdA⟩⟩
    refine ⟨d', ?_⟩
    have h₁ : g.base (ι'.base d') = g.base ⟨y, hyU⟩ := by
      change (ι' ≫ g).base d' = f.base y
      rw [hι'g]
      exact hd
    exact congrArg Subtype.val (hU.base_open.injective h₁)
  · rw [Category.assoc, ← Category.assoc _ f, ← Category.assoc, hι'g, Category.assoc, hs]
    exact (LocalModelData.isKLinear_iff_comp_toSpecField j).mp
      (LocalModelData.AnalyticMap.isKLinear_toHom _)

end AnalyticGeometry

namespace AlgebraicGeometry.LocallyRingedSpace

open AnalyticGeometry

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : LocallyRingedSpace.{0}}
  {E : Type} [TopologicalSpace E] {p : C(E, X.carrier)}

/-- SGA 1 XII.5.1 (remark): if `X` is a `𝕜`-analytic space and `p : E → X` a local homeomorphism,
then `(E, p⁻¹ 𝒪_X)` is a `𝕜`-analytic space, étale over `X`
(`isLocalIsomorphism_toBaseOfLocalHomeomorph`). -/
theorem isAnalyticSpaceOver_ofLocalHomeomorph {s : X ⟶ specField 𝕜}
    (hX : IsAnalyticSpaceOver 𝕜 X s) (hp : IsLocalHomeomorph p) :
    IsAnalyticSpaceOver 𝕜 (ofLocalHomeomorph p) (toBaseOfLocalHomeomorph p ≫ s) :=
  hX.of_isLocalIsomorphism (isLocalIsomorphism_toBaseOfLocalHomeomorph hp)

/-- If `p` is proper with finite fibres (e.g. a finite covering), then
`(E, p⁻¹ 𝒪_X) ⟶ X` is a finite morphism. -/
theorem isFiniteMap_toBaseOfLocalHomeomorph (hp : IsProperMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) : IsFiniteMap (toBaseOfLocalHomeomorph p) :=
  ⟨hp, hfin⟩

end AlgebraicGeometry.LocallyRingedSpace
