/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackGerms

/-!
# SGA 1, Exposé XIII, 1.4: the sheaf of classes of decorated objects

Let `x` be an object over an étale `X`-scheme, and `𝓓` a decoration. We consider the decorated objects `(z, d)` with an arrow from `z` to `x`.

* `exists_classSheaf`: there is a sheaf of sets on the étale site of `X` whose sections are, locally, the classes of such objects. Two of them have the same class if
  and only if they are locally isomorphic (`Decoration.Rel`).
-/

universe w₁ v₁ u₁ w u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

open Decoration (exists_etObj_lift)

section Associated

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type w₁) [HasSheafify J (Type w₁)] [J.WEqualsLocallyBijective (Type w₁)]

/-- Two sections of a presheaf with the same image in the associated sheaf are locally equal. -/
lemma equalizerSieve_toSheafify_mem {U : C} (c c' : P.obj (op U))
    (h : (toSheafify J P).app (op U) c = (toSheafify J P).app (op U) c') : Presheaf.equalizerSieve (F := P) (X := op U) c c' ∈ J U := by
  have : Presheaf.IsLocallyInjective J (toSheafify J P) := (J.W_toSheafify P).isLocallyInjective
  exact Presheaf.equalizerSieve_mem J (toSheafify J P) (X := op U) c c' h

omit [J.WEqualsLocallyBijective (Type w₁)] in
/-- A section of the associated sheaf comes locally from the presheaf. -/
lemma imageSieve_toSheafify_mem {U : C} (c : (sheafify J P).obj (op U)) : Presheaf.imageSieve (toSheafify J P) c ∈ J U := by
  let τ := toSheafify J P
  have hR := Presheaf.imageSieve_mem J τ c
  exact hR

end Associated

variable {X : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X}

/-- An étale scheme as an object of the category of `X`-schemes. -/
abbrev overOf (U : X.Etale) : Over X := Over.mk U.hom

/-- A map of étale schemes as a map of `X`-schemes. -/
abbrev overMap {U V : X.Etale} (m : V ⟶ U) : overOf V ⟶ overOf U := Over.homMk m.left (MorphismProperty.Over.w m)

/-- A map of `X`-schemes as a map of étale schemes. -/
abbrev ofOverMap {U V : X.Etale} (m : overOf V ⟶ overOf U) : V ⟶ U := MorphismProperty.Over.homMk m.left (Over.w m)

lemma etale_overOf (U : X.Etale) : Etale (overOf U).hom := U.prop

lemma overMap_id (U : X.Etale) : overMap (𝟙 U) = 𝟙 _ := Over.OverMorphism.ext rfl

lemma overMap_comp {U V W : X.Etale} (m : V ⟶ U) (m' : W ⟶ V) : overMap (m' ≫ m) = overMap m' ≫ overMap m := Over.OverMorphism.ext rfl

/-- The base of an object over an étale `X`-scheme. -/
def EtObj.U (z : EtObj p) : X.Etale := Scheme.Etale.mk (p.obj z.obj).hom

/-- The base of an object, as an `X`-scheme. -/
def EtObj.n (z : EtObj p) : overOf z.U ⟶ p.obj z.obj := 𝟙 (p.obj z.obj)

/-- The map from the base of an object to an étale scheme. -/
def EtObj.toU (z : EtObj p) {U : X.Etale} (m : p.obj z.obj ⟶ overOf U) : z.U ⟶ U := ofOverMap (V := z.U) m

lemma EtObj.overMap_toU (z : EtObj p) {U : X.Etale} (m : p.obj z.obj ⟶ overOf U) : overMap (z.toU m) = z.n ≫ m :=
  (Category.id_comp _).symm

variable (hp : p.IsFiberedInGroupoids) (𝓓 : Decoration p) (x : EtObj p)

namespace ClassSheaf

/-- A map from an étale scheme to the base of `x`, and a decoration of the inverse image of `x`. -/
structure Datum (U : X.Etale) where
  /-- The inverse image of `x`. -/
  z : EtObj p
  a : z.obj ⟶ x.obj
  d : 𝓓.D z
  n : overOf U ⟶ p.obj z.obj

variable {x 𝓓}

/-- Two data are equivalent if they are locally isomorphic. -/
def Datum.Equiv {U : X.Etale} (δ δ' : Datum 𝓓 x U) : Prop := 𝓓.Rel (overOf U) δ.d δ.n δ'.d δ'.n

/-- The restriction of a datum. -/
def Datum.restrict {U V : X.Etale} (m : V ⟶ U) (δ : Datum 𝓓 x U) : Datum 𝓓 x V := ⟨δ.z, δ.a, δ.d, overMap m ≫ δ.n⟩

variable (x 𝓓)

/-- The inverse image of `x` by a map of étale schemes. -/
def chosen {U : X.Etale} (b : overOf U ⟶ p.obj x.obj) : EtObj p := (exists_etObj_lift hp (etale_overOf U) x b).choose

/-- A small set of data: the objects are the chosen inverse images of `x`. -/
def SmallDatum (U : X.Etale) : Type u := Σ b : (overOf U ⟶ p.obj x.obj), 𝓓.D (chosen hp x b)

variable {x 𝓓}

/-- A small datum gives a datum. -/
def SmallDatum.datum {U : X.Etale} (δ : SmallDatum hp 𝓓 x U) : Datum 𝓓 x U :=
  ⟨chosen hp x δ.1, (exists_etObj_lift hp (etale_overOf U) x δ.1).choose_spec.choose_spec.choose, δ.2,
    (exists_etObj_lift hp (etale_overOf U) x δ.1).choose_spec.choose.inv⟩

lemma exists_small {U : X.Etale} (δ : Datum 𝓓 x U) : ∃ δ' : SmallDatum hp 𝓓 x U, (δ'.datum hp).Equiv δ := by
  let b := δ.n ≫ p.map δ.a
  have hb := (exists_etObj_lift hp (etale_overOf U) x b).choose_spec
  obtain ⟨c, ⟨hc, -⟩, -⟩ := hp.unique_lift δ.a hb.choose_spec.choose (hb.choose.hom ≫ δ.n) (by
    rw [Category.assoc]
    exact hb.choose_spec.choose_spec.symm)
  refine ⟨⟨b, 𝓓.pull (z' := chosen hp x b) c δ.d⟩, ?_⟩
  have h := Decoration.Rel.pull hp (etale_overOf U) (z' := chosen hp x b) δ.d c hb.choose.inv
  rw [hc, Iso.inv_hom_id_assoc] at h
  exact h

/-- Equivalent data form an equivalence relation. -/
def setoid (U : X.Etale) : Setoid (SmallDatum hp 𝓓 x U) where
  r δ δ' := (δ.datum hp).Equiv (δ'.datum hp)
  iseqv :=
    { refl _ := Decoration.Rel.refl hp (etale_overOf U) _ _
      symm h := Decoration.Rel.symm h
      trans h h' := Decoration.Rel.trans hp (etale_overOf U) h h' }

/-- The small datum equivalent to a datum. -/
def small {U : X.Etale} (δ : Datum 𝓓 x U) : SmallDatum hp 𝓓 x U := (exists_small hp δ).choose

lemma small_spec {U : X.Etale} (δ : Datum 𝓓 x U) : ((small hp δ).datum hp).Equiv δ := (exists_small hp δ).choose_spec

/-- The class of a datum. -/
def mk {U : X.Etale} (δ : Datum 𝓓 x U) : Quotient (setoid hp (𝓓 := 𝓓) (x := x) U) := Quotient.mk _ (small hp δ)

lemma mk_eq_iff {U : X.Etale} (δ δ' : Datum 𝓓 x U) : mk hp δ = mk hp δ' ↔ δ.Equiv δ' := by
  have hU := etale_overOf U
  refine ⟨fun h ↦ ?_, fun h ↦ Quotient.sound (s := setoid hp U) ?_⟩
  · exact (Decoration.Rel.trans hp hU (Decoration.Rel.symm (small_spec hp δ)) (Quotient.exact (s := setoid hp U) h)).trans hp hU (small_spec hp δ')
  · exact (Decoration.Rel.trans hp hU (small_spec hp δ) h).trans hp hU (Decoration.Rel.symm (small_spec hp δ'))

lemma exists_mk_eq {U : X.Etale} (q : Quotient (setoid hp (𝓓 := 𝓓) (x := x) U)) : ∃ δ : SmallDatum hp 𝓓 x U, mk hp (δ.datum hp) = q := by
  obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
  exact ⟨δ, Quotient.sound (s := setoid hp U) (small_spec hp (δ.datum hp))⟩

include hp in
lemma Datum.Equiv.restrict {U V : X.Etale} (m : V ⟶ U) {δ δ' : Datum 𝓓 x U} (h : δ.Equiv δ') : (δ.restrict m).Equiv (δ'.restrict m) :=
  Decoration.Rel.precomp hp (etale_overOf U) (etale_overOf V) (overMap m) h

/-- The restriction of a class. -/
def restrictClass {U V : X.Etale} (m : V ⟶ U) (q : Quotient (setoid hp (𝓓 := 𝓓) (x := x) U)) : Quotient (setoid hp (𝓓 := 𝓓) (x := x) V) :=
  mk hp (((exists_mk_eq hp q).choose.datum hp).restrict m)

lemma restrictClass_mk {U V : X.Etale} (m : V ⟶ U) (δ : Datum 𝓓 x U) : restrictClass hp m (mk hp δ) = mk hp (δ.restrict m) :=
  (mk_eq_iff hp _ _).2 (((mk_eq_iff hp _ _).1 (exists_mk_eq hp (mk hp δ)).choose_spec).restrict hp m)

variable (𝓓 x) in
/-- The presheaf of classes of data. -/
def presheaf : X.Etaleᵒᵖ ⥤ Type u where
  obj U := Quotient (setoid hp (𝓓 := 𝓓) (x := x) U.unop)
  map m := ↾(restrictClass hp m.unop)
  map_id U := by
    ext q
    obtain ⟨δ, rfl⟩ := exists_mk_eq hp (𝓓 := 𝓓) (x := x) q
    change restrictClass hp (𝟙 U.unop) _ = _
    rw [restrictClass_mk]
    refine (mk_eq_iff hp _ _).2 ?_
    have h := Decoration.Rel.refl hp (etale_overOf U.unop) (δ.datum hp).d (δ.datum hp).n
    have e : (Datum.restrict (𝟙 U.unop) (δ.datum hp)).n = (δ.datum hp).n := by
      change overMap (𝟙 _) ≫ _ = _
      rw [overMap_id, Category.id_comp]
    change 𝓓.Rel _ _ (Datum.restrict (𝟙 U.unop) (δ.datum hp)).n _ _
    rw [e]
    exact h
  map_comp {U V W} m m' := by
    ext q
    obtain ⟨δ, rfl⟩ := exists_mk_eq hp (𝓓 := 𝓓) (x := x) q
    change restrictClass hp (m'.unop ≫ m.unop) _ = restrictClass hp m'.unop (restrictClass hp m.unop _)
    rw [restrictClass_mk, restrictClass_mk, restrictClass_mk]
    refine (mk_eq_iff hp _ _).2 ?_
    have h := Decoration.Rel.refl hp (etale_overOf W.unop) (δ.datum hp).d (overMap m'.unop ≫ overMap m.unop ≫ (δ.datum hp).n)
    have e : (Datum.restrict (m'.unop ≫ m.unop) (δ.datum hp)).n = overMap m'.unop ≫ overMap m.unop ≫ (δ.datum hp).n := by
      change overMap (m'.unop ≫ m.unop) ≫ _ = _
      rw [overMap_comp, Category.assoc]
    change 𝓓.Rel _ _ (Datum.restrict (m'.unop ≫ m.unop) (δ.datum hp)).n _ _
    rw [e]
    exact h

/-- The class of a datum, as a section of the presheaf. -/
def cls {U : X.Etale} (δ : Datum 𝓓 x U) : (presheaf hp 𝓓 x).obj (op U) := mk hp δ

lemma map_cls {U V : X.Etale} (m : V ⟶ U) (δ : Datum 𝓓 x U) : (presheaf hp 𝓓 x).map m.op (cls hp δ) = cls hp (δ.restrict m) := restrictClass_mk hp m δ

variable (𝓓 x)

/-- The sheaf of classes of decorated objects with an arrow to `x`. -/
def sheaf : Sheaf X.smallEtaleTopology (Type u) := (presheafToSheaf X.smallEtaleTopology (Type u)).obj (presheaf hp 𝓓 x)

variable {𝓓 x}

/-- The class of a decorated object with an arrow to `x`. -/
def scls {U : X.Etale} (δ : Datum 𝓓 x U) : (sheaf hp 𝓓 x).obj.obj (op U) := (toSheafify X.smallEtaleTopology (presheaf hp 𝓓 x)).app (op U) (cls hp δ)

lemma map_scls {U V : X.Etale} (m : V ⟶ U) (δ : Datum 𝓓 x U) : (sheaf hp 𝓓 x).obj.map m.op (scls hp δ) = scls hp (δ.restrict m) := by
  refine (NatTrans.naturality_apply (toSheafify X.smallEtaleTopology (presheaf hp 𝓓 x)) m.op (cls hp δ)).symm.trans ?_
  exact congrArg _ (map_cls hp m δ)

/-- Two decorated objects have the same class if and only if they are locally isomorphic. -/
theorem scls_eq_iff {U : X.Etale} (δ δ' : Datum 𝓓 x U) : scls hp δ = scls hp δ' ↔ 𝓓.Rel (overOf U) δ.d δ.n δ'.d δ'.n := by
  refine ⟨fun h ↦ Decoration.Rel.of_local fun y ↦ ?_, fun h ↦
    congrArg (fun c : (presheaf hp 𝓓 x).obj (op U) ↦ (toSheafify X.smallEtaleTopology (presheaf hp 𝓓 x)).app (op U) c) ((mk_eq_iff hp δ δ').2 h)⟩
  have hR := equalizerSieve_toSheafify_mem X.smallEtaleTopology (presheaf hp 𝓓 x) (cls hp δ) (cls hp δ') h
  obtain ⟨V, m, v, hm, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR y
  have h₁ : (presheaf hp 𝓓 x).map m.op (cls hp δ) = (presheaf hp 𝓓 x).map m.op (cls hp δ') := hm
  rw [map_cls, map_cls] at h₁
  exact ⟨overOf V, overMap m, ⟨v, hv⟩, (mk_eq_iff hp _ _).1 h₁⟩

/-- Near each point, every section is the class of a decorated object. -/
theorem exists_scls_eq {U : X.Etale} (e : (sheaf hp 𝓓 x).obj.obj (op U)) (y : U.left) :
    ∃ (z : EtObj p) (a : z.obj ⟶ x.obj) (d : 𝓓.D z) (m : p.obj z.obj ⟶ overOf U),
      y ∈ Set.range m.left ∧ (sheaf hp 𝓓 x).obj.map (z.toU m).op e = scls hp ⟨z, a, d, z.n⟩ := by
  obtain ⟨V, b, v, ⟨q, hq⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
    (imageSieve_toSheafify_mem X.smallEtaleTopology (presheaf hp 𝓓 x) e) y
  obtain ⟨δ, rfl⟩ := exists_mk_eq hp (𝓓 := 𝓓) (x := x) (U := V) q
  let i := (exists_etObj_lift hp (etale_overOf V) x δ.1).choose_spec.choose
  let z := chosen hp x δ.1
  have hm : overMap (z.toU (U := V) i.hom) ≫ i.inv = z.n := by
    rw [EtObj.overMap_toU, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨z, (δ.datum hp).a, δ.2, i.hom ≫ overMap b, ⟨i.inv.left v, ?_⟩, ?_⟩
  · rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact (congrArg b.left (left_hom_inv_apply i v)).trans hv
  · have h₁ : z.toU (i.hom ≫ overMap b) = z.toU (U := V) i.hom ≫ b := MorphismProperty.Over.Hom.ext rfl
    rw [h₁, op_comp, Functor.map_comp_apply]
    have h₂ : (sheaf hp 𝓓 x).obj.map b.op e = scls hp (δ.datum hp) := hq.symm
    rw [h₂, map_scls]
    have h₃ : (δ.datum hp).restrict (z.toU (U := V) i.hom) = ⟨z, (δ.datum hp).a, δ.2, z.n⟩ := congrArg (Datum.mk z (δ.datum hp).a δ.2) hm
    rw [h₃]

end ClassSheaf

end SGA.SGA1.ExposeXIII.BigStack
