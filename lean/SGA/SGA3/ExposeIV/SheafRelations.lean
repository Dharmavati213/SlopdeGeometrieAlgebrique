/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# SGA 3, Exposé IV, 4.4.5–4.4.12 and 5.2.1–5.2.3: equivalence relations in sheaves

Let `F` be a presheaf of sets on a site, with an equivalence relation `R` (`SectionRelation`).

* 4.4.5 (ii): if `F` is separated and `R` is a sheaf, the presheaf `F / R` is separated.
* 4.4.9: there is a quotient sheaf (`exists_isQuotientSheaf`). A quotient sheaf is a morphism `q : F ⟶ Q` to a sheaf that
  is locally surjective, such that `q x = q y` iff `x` and `y` are equivalent (`IsQuotientSheaf`).
* 4.4.10–4.4.12: subsheaves of the quotient, and the saturation of a subsheaf.
* 5.2.1, 5.2.3: the quotient of a sheaf of groups by a subsheaf of groups has an action of the group; it is a sheaf
  of groups if the subgroup is invariant.
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {F Q E : Cᵒᵖ ⥤ Type w}

lemma map_op_comp_apply (F : Cᵒᵖ ⥤ Type w) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : F.obj (op U)) :
    F.map (g ≫ f).op x = F.map g.op (F.map f.op x) := by
  rw [op_comp, F.map_comp]
  rfl

lemma map_op_id_apply (F : Cᵒᵖ ⥤ Type w) {U : C} (x : F.obj (op U)) : F.map (𝟙 U).op x = x := by
  rw [op_id, F.map_id]
  rfl

/-- An equivalence relation in a presheaf `F`. -/
structure SectionRelation (F : Cᵒᵖ ⥤ Type w) where
  /-- the relation on sections -/
  rel : ∀ U : C, Setoid (F.obj (op U))
  map : ∀ ⦃U V : C⦄ (f : V ⟶ U) ⦃x y : F.obj (op U)⦄, rel U x y → rel V (F.map f.op x) (F.map f.op y)

namespace SectionRelation

variable (R : SectionRelation F)

/-- The sieve where two sections are equivalent. -/
def sieve {U : C} (x y : F.obj (op U)) : Sieve U where
  arrows V f := R.rel V (F.map f.op x) (F.map f.op y)
  downward_closed := by
    intro V W f h g
    rw [map_op_comp_apply, map_op_comp_apply]
    exact R.map g h

/-- Sections that are locally equivalent are equivalent. See `isLocal_of_isSheaf_graph`. -/
def IsLocal : Prop := ∀ ⦃U : C⦄ (x y : F.obj (op U)), R.sieve x y ∈ J U → R.rel U x y

/-- The graph of the relation, as a presheaf. -/
def graph : Cᵒᵖ ⥤ Type w where
  obj U := {p : F.obj U × F.obj U // R.rel U.unop p.1 p.2}
  map f := ↾fun p ↦ ⟨(F.map f p.1.1, F.map f p.1.2), R.map f.unop p.2⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Subtype.ext (Prod.ext (map_op_id_apply F p.1.1) (map_op_id_apply F p.1.2))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Subtype.ext (Prod.ext (map_op_comp_apply F f.unop g.unop p.1.1) (map_op_comp_apply F f.unop g.unop p.1.2))

variable {J R}

/-- If `F` is separated and the graph of `R` is a sheaf, then sections that are locally equivalent are equivalent. -/
theorem isLocal_of_isSheaf_graph (hF : Presieve.IsSeparated J F) (hR : Presieve.IsSheaf J R.graph) : R.IsLocal J := by
  intro U x y h
  let t : Presieve.FamilyOfElements R.graph (R.sieve x y).arrows := fun V f hf ↦ ⟨(F.map f.op x, F.map f.op y), hf⟩
  have ht : t.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (map_op_comp_apply F f₁ g₁ x).symm.trans ((congrArg (fun k ↦ F.map (Quiver.Hom.op k) x) e).trans
        (map_op_comp_apply F f₂ g₂ x))
    · exact (map_op_comp_apply F f₁ g₁ y).symm.trans ((congrArg (fun k ↦ F.map (Quiver.Hom.op k) y) e).trans
        (map_op_comp_apply F f₂ g₂ y))
  obtain ⟨p, hp, -⟩ := hR _ h t ht
  have h₁ : p.1.1 = x := (hF _ h).ext fun V f hf ↦ congrArg (fun q ↦ q.1.1) (hp f hf)
  have h₂ : p.1.2 = y := (hF _ h).ext fun V f hf ↦ congrArg (fun q ↦ q.1.2) (hp f hf)
  exact h₁ ▸ h₂ ▸ p.2

/-- If `F` is a sheaf, the graph of a local relation is a sheaf. -/
theorem IsLocal.isSheaf_graph (hF : Presieve.IsSheaf J F) (hR : R.IsLocal J) : Presieve.IsSheaf J R.graph := by
  intro U S hS t ht
  let t₁ : Presieve.FamilyOfElements F S.arrows := fun V f hf ↦ (t f hf).1.1
  let t₂ : Presieve.FamilyOfElements F S.arrows := fun V f hf ↦ (t f hf).1.2
  have h₁ : t₁.Compatible := fun V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e ↦ congrArg (fun q ↦ q.1.1) (ht g₁ g₂ h₁ h₂ e)
  have h₂ : t₂.Compatible := fun V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e ↦ congrArg (fun q ↦ q.1.2) (ht g₁ g₂ h₁ h₂ e)
  obtain ⟨x, hx, hx'⟩ := hF S hS t₁ h₁
  obtain ⟨y, hy, hy'⟩ := hF S hS t₂ h₂
  refine ⟨⟨(x, y), hR x y (J.superset_covering (fun V f hf ↦ ?_) hS)⟩, fun V f hf ↦ ?_, fun p hp ↦ ?_⟩
  · change R.rel V (F.map f.op x) (F.map f.op y)
    rw [hx f hf, hy f hf]
    exact (t f hf).2
  · exact Subtype.ext (Prod.ext (hx f hf) (hy f hf))
  · exact Subtype.ext (Prod.ext (hx' _ fun V f hf ↦ congrArg (fun q ↦ q.1.1) (hp f hf))
      (hy' _ fun V f hf ↦ congrArg (fun q ↦ q.1.2) (hp f hf)))

variable (R)

/-- The presheaf `F / R`. -/
def quotient : Cᵒᵖ ⥤ Type w where
  obj U := Quotient (R.rel U.unop)
  map f := ↾Quotient.map (F.map f) fun _ _ h ↦ R.map f.unop h
  map_id U := by
    ext p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    exact congrArg (Quotient.mk (R.rel U.unop)) (map_op_id_apply F x)
  map_comp {U V W} f g := by
    ext p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    exact congrArg (Quotient.mk (R.rel W.unop)) (map_op_comp_apply F f.unop g.unop x)

/-- The morphism `F ⟶ F / R`. -/
def toQuotient : F ⟶ R.quotient where
  app U := ↾Quotient.mk (R.rel U.unop)
  naturality U V f := by
    ext x
    rfl

lemma toQuotient_eq_iff {U : C} (x y : F.obj (op U)) :
    R.toQuotient.app (op U) x = R.toQuotient.app (op U) y ↔ R.rel U x y :=
  Quotient.eq (r := R.rel U)

lemma toQuotient_surjective {U : C} (z : R.quotient.obj (op U)) : ∃ x, R.toQuotient.app (op U) x = z :=
  Quotient.exists_rep z

variable {R}

/-- IV.4.4.5 (ii): if `F` is separated and the graph of `R` is a sheaf, the presheaf `F / R` is separated. (Only
`R.IsLocal J` is used, see `isLocal_of_isSheaf_graph`.) -/
theorem IsLocal.isSeparated_quotient (hR : R.IsLocal J) : Presieve.IsSeparated J R.quotient := by
  intro U S hS t z₁ z₂ h₁ h₂
  obtain ⟨x, rfl⟩ := R.toQuotient_surjective z₁
  obtain ⟨y, rfl⟩ := R.toQuotient_surjective z₂
  refine (R.toQuotient_eq_iff x y).mpr (hR x y (J.superset_covering (fun V f hf ↦ ?_) hS))
  refine (R.toQuotient_eq_iff _ _).mp ?_
  exact (h₁ f hf).trans (h₂ f hf).symm

variable (J R)

/-- IV.4.4.9: a quotient sheaf of `F` by `R`, as a locally surjective morphism to a sheaf. -/
structure IsQuotientSheaf (q : F ⟶ Q) : Prop where
  isSheaf : Presieve.IsSheaf J Q
  isLocallySurjective : Presheaf.IsLocallySurjective J q
  eq_iff : ∀ ⦃U : C⦄ (x y : F.obj (op U)), q.app (op U) x = q.app (op U) y ↔ R.rel U x y

/-- IV.4.4.9, existence: if sections that are locally equivalent are equivalent (so if `R` is a sheaf), then there is a
quotient sheaf. It is the sheaf associated to the separated presheaf `F / R`. -/
theorem exists_isQuotientSheaf [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] (hR : R.IsLocal J) :
    ∃ (Q : Cᵒᵖ ⥤ Type w) (q : F ⟶ Q), R.IsQuotientSheaf J q := by
  refine ⟨_, R.toQuotient ≫ toSheafify J R.quotient, ?_, ⟨fun {U} s ↦ ?_⟩, fun U x y ↦ ?_⟩
  · exact (isSheaf_iff_isSheaf_of_type _ _).mp ((presheafToSheaf J (Type w)).obj R.quotient).2
  · refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (toSheafify J R.quotient) s)
    rintro V f ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := R.toQuotient_surjective z
    exact ⟨x, hz⟩
  · rw [← R.toQuotient_eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg ((toSheafify J R.quotient).app (op U)) h⟩
    refine (hR.isSeparated_quotient _ (Presheaf.equalizerSieve_mem J (toSheafify J R.quotient) _ _ h)).ext ?_
    intro V f hf
    exact hf

variable {J R}

/-- A morphism that is locally surjective: the equality of two morphisms from its target to a separated presheaf can be
checked on the source. -/
lemma hom_ext_of_isLocallySurjective {q : F ⟶ Q} (hq : Presheaf.IsLocallySurjective J q)
    (hE : Presieve.IsSeparated J E) {a b : Q ⟶ E} (h : q ≫ a = q ≫ b) : a = b := by
  ext U z
  refine (hE (X := U.unop) _ (Presheaf.imageSieve_mem J q z)).ext ?_
  rintro V f ⟨x, hx⟩
  have e : a.app (op V) (q.app (op V) x) = b.app (op V) (q.app (op V) x) :=
    congr(($h).app (op V) x)
  rw [hx] at e
  have n₁ : a.app (op V) (Q.map f.op z) = E.map f.op (a.app U z) := NatTrans.naturality_apply a f.op z
  have n₂ : b.app (op V) (Q.map f.op z) = E.map f.op (b.app U z) := NatTrans.naturality_apply b f.op z
  exact n₁.symm.trans (e.trans n₂)

/-- The universal property of a quotient sheaf: let `q : F ⟶ Q` be locally surjective, and `χ : F ⟶ E` a morphism to a
sheaf that has equal values where `q` has equal values. Then `χ` factors through `q`, in one way. -/
theorem existsUnique_desc {q : F ⟶ Q} (hq : Presheaf.IsLocallySurjective J q) (hE : Presieve.IsSheaf J E) (χ : F ⟶ E)
    (h : ∀ ⦃U : C⦄ (x y : F.obj (op U)), q.app (op U) x = q.app (op U) y → χ.app (op U) x = χ.app (op U) y) :
    ∃! ψ : Q ⟶ E, q ≫ ψ = χ := by
  have nq {U V : C} (f : V ⟶ U) (x : F.obj (op U)) : q.app (op V) (F.map f.op x) = Q.map f.op (q.app (op U) x) :=
    NatTrans.naturality_apply q f.op x
  have nχ {U V : C} (f : V ⟶ U) (x : F.obj (op U)) : χ.app (op V) (F.map f.op x) = E.map f.op (χ.app (op U) x) :=
    NatTrans.naturality_apply χ f.op x
  have hex {U : C} (z : Q.obj (op U)) : ∃ e : E.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (x : F.obj (op V)),
      q.app (op V) x = Q.map f.op z → E.map f.op e = χ.app (op V) x := by
    let S := Presheaf.imageSieve q z
    have hS : S ∈ J U := Presheaf.imageSieve_mem J q z
    let t : Presieve.FamilyOfElements E S.arrows := fun V f hf ↦ χ.app (op V) hf.choose
    have ht : t.Compatible := by
      intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ e
      change E.map g₁.op (χ.app (op V₁) hf₁.choose) = E.map g₂.op (χ.app (op V₂) hf₂.choose)
      rw [← nχ, ← nχ]
      refine h _ _ ?_
      have e₁ : q.app (op V₁) hf₁.choose = Q.map f₁.op z := hf₁.choose_spec
      have e₂ : q.app (op V₂) hf₂.choose = Q.map f₂.op z := hf₂.choose_spec
      rw [nq, nq, e₁, e₂, ← map_op_comp_apply, ← map_op_comp_apply, e]
    obtain ⟨e, he, -⟩ := hE S hS t ht
    refine ⟨e, fun V f x hx ↦ ?_⟩
    have hf : S f := ⟨x, hx⟩
    refine (he f hf).trans (h _ _ ?_)
    exact (show q.app (op V) hf.choose = Q.map f.op z from hf.choose_spec).trans hx.symm
  choose e he using fun (U : C) (z : Q.obj (op U)) ↦ hex z
  have hnat {U V : C} (g : V ⟶ U) (z : Q.obj (op U)) : e V (Q.map g.op z) = E.map g.op (e U z) := by
    refine (hE.isSeparated _ (J.pullback_stable g (Presheaf.imageSieve_mem J q z))).ext ?_
    rintro W f ⟨x, hx⟩
    have hx' : q.app (op W) x = Q.map (f ≫ g).op z := hx
    rw [← map_op_comp_apply, he U z (f ≫ g) x hx', he V _ f x]
    rw [hx', map_op_comp_apply]
  refine ⟨{ app := fun U ↦ ↾(e U.unop), naturality := fun U V g ↦ ?_ }, ?_, fun ψ hψ ↦ ?_⟩
  · ext z
    exact hnat g.unop z
  · ext U x
    have h1 := he U.unop (q.app U x) (𝟙 _) x (map_op_id_apply Q _).symm
    rw [map_op_id_apply] at h1
    exact h1
  · refine hom_ext_of_isLocallySurjective hq hE.isSeparated (hψ.trans ?_)
    ext U x
    have h1 := he U.unop (q.app U x) (𝟙 _) x (map_op_id_apply Q _).symm
    rw [map_op_id_apply] at h1
    exact h1.symm

/-- IV.4.4.9: a quotient sheaf has the universal property of a quotient, for morphisms to sheaves. -/
theorem IsQuotientSheaf.existsUnique_desc {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (hE : Presieve.IsSheaf J E)
    (χ : F ⟶ E) (h : ∀ ⦃U : C⦄ (x y : F.obj (op U)), R.rel U x y → χ.app (op U) x = χ.app (op U) y) :
    ∃! ψ : Q ⟶ E, q ≫ ψ = χ :=
  SectionRelation.existsUnique_desc hq.isLocallySurjective hE χ fun _ x y hxy ↦ h x y ((hq.eq_iff x y).mp hxy)

/-- IV.4.4.9, "universal": local surjectivity does not change under base change. (With the descent property for the new
base this says that the quotient is universal.) -/
theorem IsQuotientSheaf.exists_lift {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (g : E ⟶ Q) {U : C} (e : E.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ x : F.obj (op V), q.app (op V) x = g.app (op V) (E.map f.op e) := by
  have := hq.isLocallySurjective
  refine ⟨_, Presheaf.imageSieve_mem J q (g.app (op U) e), ?_⟩
  rintro V f ⟨x, hx⟩
  refine ⟨x, hx.trans ?_⟩
  exact (NatTrans.naturality_apply g f.op e).symm

section Subsheaves

/-- The relation induced on a subpresheaf. -/
def induced (R : SectionRelation F) (Y : Subfunctor F) : SectionRelation Y.toFunctor where
  rel U := (R.rel U).comap Subtype.val
  map _ _ f _ _ h := R.map f h

/-- IV.4.4.11: a subpresheaf is stable if with a section it contains the equivalent sections. -/
def IsStable (R : SectionRelation F) (Y : Subfunctor F) : Prop :=
  ∀ ⦃U : C⦄ ⦃x y : F.obj (op U)⦄, R.rel U x y → x ∈ Y.obj (op U) → y ∈ Y.obj (op U)

/-- The sections of `Q` that come locally from sections of `Y`: the image sheaf. -/
def imageSheaf (J : GrothendieckTopology C) (q : F ⟶ Q) (Y : Subfunctor F) : Subfunctor Q :=
  (Y.image q).sheafify J

lemma mem_imageSheaf (q : F ⟶ Q) (Y : Subfunctor F) {U : C} (z : Q.obj (op U)) :
    z ∈ (imageSheaf J q Y).obj (op U) ↔ (Y.image q).sieveOfSection z ∈ J U := Iff.rfl

lemma map_mem_imageSheaf (q : F ⟶ Q) (Y : Subfunctor F) {U : C} {x : F.obj (op U)} (hx : x ∈ Y.obj (op U)) :
    q.app (op U) x ∈ (imageSheaf J q Y).obj (op U) :=
  (Y.image q).le_sheafify J (op U) ⟨x, hx, rfl⟩

/-- IV.4.4.10: let `Y` be a subpresheaf of `F`. The morphism from `Y` to its image sheaf in `Q = F / R` is a quotient
sheaf of `Y` by the induced relation. So `Y / R_Y ⟶ F / R` is a monomorphism with this image. -/
theorem IsQuotientSheaf.induced {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (Y : Subfunctor F) :
    (R.induced Y).IsQuotientSheaf J (Q := (imageSheaf J q Y).toFunctor)
      { app := fun U ↦ ↾fun y ↦ ⟨q.app U y.1, map_mem_imageSheaf q Y y.2⟩
        naturality := fun _ _ f ↦ by
          refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
          exact Subtype.ext (show q.app _ (F.map f y.1) = Q.map f (q.app _ y.1) from
            NatTrans.naturality_apply q f y.1) } where
  isSheaf := (Y.image q).sheafify_isSheaf hq.isSheaf
  isLocallySurjective := by
    refine ⟨fun {U} s ↦ ?_⟩
    obtain ⟨z, hz⟩ := s
    refine J.superset_covering ?_ hz
    rintro V f ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  eq_iff U x y := by
    refine ⟨fun h ↦ (hq.eq_iff x.1 y.1).mp (congrArg Subtype.val h), fun h ↦ Subtype.ext ((hq.eq_iff x.1 y.1).mpr h)⟩

/-- A subpresheaf `Y` of a sheaf is a subsheaf iff sections that are locally in `Y` are in `Y`. -/
lemma isSheaf_iff_forall (hF : Presieve.IsSheaf J F) (Y : Subfunctor F) : Presieve.IsSheaf J Y.toFunctor ↔
    ∀ ⦃U : C⦄ (x : F.obj (op U)), Y.sieveOfSection x ∈ J U → x ∈ Y.obj (op U) :=
  ⟨fun h U x hx ↦ (Y.isSheaf_iff hF).mp h (op U) x hx, fun h ↦ (Y.isSheaf_iff hF).mpr fun U x hx ↦ h x hx⟩

/-- IV.4.4.11, the first direction: if `Y'` is a subsheaf of `F / R`, its inverse image is a stable subsheaf. -/
theorem IsQuotientSheaf.preimage {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (hF : Presieve.IsSheaf J F) {Y' : Subfunctor Q}
    (hY' : Presieve.IsSheaf J Y'.toFunctor) :
    Presieve.IsSheaf J (Y'.preimage q).toFunctor ∧ R.IsStable (Y'.preimage q) := by
  refine ⟨(isSheaf_iff_forall hF _).mpr fun U x hx ↦ ?_, fun U x y hxy hx ↦ ?_⟩
  · refine (isSheaf_iff_forall hq.isSheaf _).mp hY' _ (J.superset_covering ?_ hx)
    intro V f hf
    have : q.app (op V) (F.map f.op x) ∈ Y'.obj (op V) := hf
    rw [NatTrans.naturality_apply] at this
    exact this
  · change q.app (op U) y ∈ Y'.obj (op U)
    rw [← (hq.eq_iff x y).mpr hxy]
    exact hx

/-- IV.4.4.11, `Y = Y' ×_{X'} X`: a stable subsheaf is the inverse image of its image. -/
theorem IsQuotientSheaf.preimage_imageSheaf {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (hF : Presieve.IsSheaf J F)
    {Y : Subfunctor F} (hY : Presieve.IsSheaf J Y.toFunctor) (hstab : R.IsStable Y) :
    (imageSheaf J q Y).preimage q = Y := by
  ext U x
  refine ⟨fun hx ↦ ?_, fun hx ↦ map_mem_imageSheaf q Y (U := U.unop) hx⟩
  refine (isSheaf_iff_forall hF _).mp hY (U := U.unop) x (J.superset_covering ?_ hx)
  rintro V f ⟨y, hy, h⟩
  refine hstab ((hq.eq_iff y _).mp (h.trans ?_)) hy
  exact (NatTrans.naturality_apply q f.op x).symm

/-- IV.4.4.11, the footnote: a subsheaf of the quotient is the image of its inverse image. -/
theorem IsQuotientSheaf.imageSheaf_preimage {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) {Y' : Subfunctor Q}
    (hY' : Presieve.IsSheaf J Y'.toFunctor) : imageSheaf J q (Y'.preimage q) = Y' := by
  have := hq.isLocallySurjective
  ext U z
  constructor
  · intro hz
    refine (isSheaf_iff_forall hq.isSheaf _).mp hY' (U := U.unop) z (J.superset_covering ?_ hz)
    rintro V f ⟨y, hy, h⟩
    change Q.map f.op z ∈ Y'.obj (op V)
    rw [← h]
    exact hy
  · intro hz
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J q z)
    rintro V f ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    change q.app (op V) x ∈ Y'.obj (op V)
    rw [hx]
    exact Y'.map f.op hz

/-- IV.4.4.11: the stable subsheaves of `F` are the same as the subsheaves of `F / R`. -/
def IsQuotientSheaf.subsheafCorrespondence {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (hF : Presieve.IsSheaf J F) :
    {Y : Subfunctor F // Presieve.IsSheaf J Y.toFunctor ∧ R.IsStable Y} ≃o
      {Y' : Subfunctor Q // Presieve.IsSheaf J Y'.toFunctor} where
  toFun Y := ⟨imageSheaf J q Y.1, (Y.1.image q).sheafify_isSheaf hq.isSheaf⟩
  invFun Y' := ⟨Y'.1.preimage q, hq.preimage hF Y'.2⟩
  left_inv Y := Subtype.ext (hq.preimage_imageSheaf hF Y.2.1 Y.2.2)
  right_inv Y' := Subtype.ext (hq.imageSheaf_preimage Y'.2)
  map_rel_iff' {Y₁ Y₂} := by
    constructor
    · intro h U x hx
      have h' : imageSheaf J q Y₁.1 ≤ imageSheaf J q Y₂.1 := h
      have : x ∈ ((imageSheaf J q Y₂.1).preimage q).obj U := h' U (map_mem_imageSheaf q Y₁.1 (U := U.unop) hx)
      rwa [hq.preimage_imageSheaf hF Y₂.2.1 Y₂.2.2] at this
    · intro h U z hz
      refine J.superset_covering ?_ hz
      rintro V f ⟨x, hx, e⟩
      exact ⟨x, h _ hx, e⟩

/-- IV.4.4.12: the saturation of a subsheaf `Y` is the inverse image of its image. It is the smallest stable subsheaf that
contains `Y`. -/
theorem IsQuotientSheaf.saturation {q : F ⟶ Q} (hq : R.IsQuotientSheaf J q) (hF : Presieve.IsSheaf J F)
    (Y : Subfunctor F) :
    IsLeast {Z : Subfunctor F | Presieve.IsSheaf J Z.toFunctor ∧ R.IsStable Z ∧ Y ≤ Z}
      ((imageSheaf J q Y).preimage q) := by
  have h := hq.preimage hF ((Y.image q).sheafify_isSheaf hq.isSheaf)
  refine ⟨⟨h.1, h.2, fun U x hx ↦ map_mem_imageSheaf q Y (U := U.unop) hx⟩, ?_⟩
  rintro Z ⟨hZ, hZ', hYZ⟩ U x hx
  rw [← hq.preimage_imageSheaf hF hZ hZ']
  refine J.superset_covering ?_ hx
  rintro V f ⟨y, hy, e⟩
  exact ⟨y, hYZ _ hy, e⟩

end Subsheaves

end SectionRelation

end SGA.SGA3.ExposeIV
