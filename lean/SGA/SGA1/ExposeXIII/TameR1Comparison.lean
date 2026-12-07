/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA1.ExposeXIII.TameDirectImage

/-!
# SGA 1, Exposé XIII, 2.1.2: the sheaf `R¹_tame i_* F` is a subsheaf of `R¹i_* F`

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `i : U ⟶ X` the open complement, and `F` a sheaf of groups on `U`. Let
`A` be the sheaf `R¹i_* F`. The sheaf `R¹_tame i_* F` (`tameR1`) has values in the next universe, so we compare it with the universe lift of `A`.

* `tameR1ToDirectImageR1`: the map from `R¹_tame i_* F` to `R¹i_* F`. It sends the class of a tame torsor to its class.
* `injective_tameR1ToDirectImageR1`: it is injective.
* `mem_range_tameR1ToDirectImageR1_iff`: its image consists of the sections which are locally classes of tame torsors.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor etaleSheafify etaleToSheafify)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Gluing

variable {X : Scheme.{u}} {B C : X.Etaleᵒᵖ ⥤ Type (u + 1)}

/-- Two sections of a sheaf of large sets are equal if they are equal near each point. -/
lemma eq_of_isSheaf_of_forall_exists (hB : Presieve.IsSheaf X.smallEtaleTopology B) {V : X.Etale} {x y : B.obj (op V)}
    (h : ∀ v : V.left, ∃ (V' : X.Etale) (a : V' ⟶ V), v ∈ Set.range a.left ∧ B.map a.op x = B.map a.op y) : x = y := by
  let R : Sieve V := ⟨fun V' a ↦ B.map a.op x = B.map a.op y, fun {V' V''} a ha b ↦ by
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha]⟩
  have hR : R ∈ X.smallEtaleTopology V := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun v ↦ by
    obtain ⟨V', a, ⟨v', hv⟩, ha⟩ := h v
    exact ⟨V', a, v', ha, hv⟩
  exact hB.isSeparated R hR _ x y (fun V' a _ ↦ rfl) fun V' a ha ↦ ha.symm

/-- A section of a sheaf `C` is in the image of an injective map from a sheaf `B`, if it is so near each point. -/
lemma mem_range_of_forall_exists (hB : Presieve.IsSheaf X.smallEtaleTopology B) (hC : Presieve.IsSheaf X.smallEtaleTopology C) (φ : B ⟶ C)
    (hφ : ∀ V : X.Etale, Function.Injective (φ.app (op V))) {V : X.Etale} {z : C.obj (op V)}
    (h : ∀ v : V.left, ∃ (V' : X.Etale) (a : V' ⟶ V), v ∈ Set.range a.left ∧ C.map a.op z ∈ Set.range (φ.app (op V'))) :
    z ∈ Set.range (φ.app (op V)) := by
  let R : Sieve V := ⟨fun V' a ↦ C.map a.op z ∈ Set.range (φ.app (op V')), fun {V' V''} a ha b ↦ by
    obtain ⟨y, hy⟩ := ha
    exact ⟨B.map b.op y, by rw [NatTrans.naturality_apply, hy, op_comp, Functor.map_comp_apply]⟩⟩
  have hR : R ∈ X.smallEtaleTopology V := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun v ↦ by
    obtain ⟨V', a, ⟨v', hv⟩, ha⟩ := h v
    exact ⟨V', a, v', ha, hv⟩
  let y : Presieve.FamilyOfElements B R.arrows := fun V' a ha ↦ Exists.choose ha
  have hy {V' : X.Etale} (a : V' ⟶ V) (ha : R.arrows a) : φ.app (op V') (y a ha) = C.map a.op z := Exists.choose_spec ha
  have hcomp : y.Compatible := by
    intro V₁ V₂ N a₁ a₂ b₁ b₂ h₁ h₂ hab
    refine hφ N ?_
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, hy, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hab]
  obtain ⟨t, ht, -⟩ := hB R hR y hcomp
  refine ⟨t, eq_of_isSheaf_of_forall_exists hC fun v ↦ ?_⟩
  obtain ⟨V', a, ⟨v', hv⟩, ha⟩ := h v
  refine ⟨V', a, ⟨v', hv⟩, ?_⟩
  rw [← NatTrans.naturality_apply, ht a ha, hy a ha]

end Gluing

variable {X S U : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] (hY : IsNormalCrossingsSupport p Y)
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))

omit [IsOpenImmersion i] in
/-- The map between the open subschemes, for a map of schemes étale over `X`. -/
lemma openMap_refl_eq_overMap {V V' : X.Etale} (a : V' ⟶ V) : (TameChange.refl p Y i).openMap a.left (etale_w_id a) = overMap i a := by
  apply pullback.hom_ext
  · exact ((TameChange.refl p Y i).openMap_fst a.left (etale_w_id a)).trans (overMap_base i a).symm
  · refine ((TameChange.refl p Y i).openMap_hom a.left (etale_w_id a)).trans ?_
    exact (Category.comp_id _).trans (overMap_proj i a).symm

omit [IsOpenImmersion i] in
/-- The restriction of a class of tame torsors is the class of the restriction. -/
lemma isTorsorInverseImage_openGroupMap {V V' : X.Etale} {a : V' ⟶ V} {P : R1Torsor i F V} {Q : R1Torsor i F V'} (h : IsRestriction a P Q) :
    SectionMap.IsTorsorInverseImage (G := restrictGroup F (openPart i V).hom) (G' := restrictGroup F (openPart i V').hom)
      ((TameChange.refl p Y i).openGroupMap (SectionMap.id (F ⋙ forget GrpCat)) a.left (etale_w_id a)) P Q := by
  have key {n : (openPart i V').left ⟶ (openPart i V).left} (hn : n ≫ (openPart i V).hom = (openPart i V').hom ≫ 𝟙 U) (e : n = overMap i a) :
      SectionMap.IsTorsorInverseImage (G := restrictGroup F (openPart i V).hom) (G' := restrictGroup F (openPart i V').hom)
        ((SectionMap.id (F ⋙ forget GrpCat)).restrict (openPart i V).hom (openPart i V').hom n hn) P Q := by
    subst e
    exact h
  exact key _ (openMap_refl_eq_overMap a)

include hY hF in
lemma tameH1Restrict_val {V V' : X.Etale} {a : V' ⟶ V} {P : R1Torsor i F V} {Q : R1Torsor i F V'} (h : IsRestriction a P Q)
    (hP : P.class ∈ tameH1 p Y i F V) : (tameH1Restrict hY hF a ⟨P.class, hP⟩).1 = Q.class :=
  SectionMap.classMap_class (isSheaf_restrictGroup hF (openPart i V).hom) (isSheaf_restrictGroup hF (openPart i V').hom)
    ((TameChange.refl p Y i).isInverseImage_openGroupMap SectionMap.isInverseImage_id a.left (etale_w_id a))
    ((TameChange.refl p Y i).isGroupMap_openGroupMap SectionMap.isGroupMap_id a.left (etale_w_id a)) (isTorsorInverseImage_openGroupMap h)

lemma isSheaf_comp_uliftFunctor (A : Sheaf X.smallEtaleTopology (Type u)) :
    Presieve.IsSheaf X.smallEtaleTopology (A.obj ⋙ uliftFunctor.{u + 1}) :=
  (Presieve.isSheaf_comp_uliftFunctor_iff _).2 ((isSheaf_iff_isSheaf_of_type _ _).1 A.property)

variable {A : Sheaf X.smallEtaleTopology (Type u)} {c : ∀ V : X.Etale, R1Torsor i F V → A.obj.obj (op V)} (hA : IsDirectImageR1 i F A c)

/-- The map from classes of tame torsors to sections of `R¹i_* F`. -/
def tameH1ToDirectImageR1 : tameH1Presheaf hY hF (i := i) ⟶ A.obj ⋙ uliftFunctor.{u + 1} where
  app V := ↾(fun x ↦ ULift.up (r1ClassLift hF c (fun _ _ ↦ hA.map_eq) V.unop x.1))
  naturality V V' a := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨P, rfl⟩ := H1.mk_surjective x
    obtain ⟨Q, hQ⟩ := exists_isRestriction hF a.unop P
    have e₁ : (tameH1Restrict hY hF a.unop ⟨P.class, hx⟩).1 = Q.class := tameH1Restrict_val hY hF hQ hx
    refine ULift.ext _ _ ?_
    change r1ClassLift hF c (fun _ _ ↦ hA.map_eq) V'.unop (tameH1Restrict hY hF a.unop ⟨P.class, hx⟩).1 = A.obj.map a (c V.unop P)
    rw [e₁]
    exact (hA.map_eq a.unop P Q hQ).symm

/-- XIII 2.1.2: the map from `R¹_tame i_* F` to `R¹i_* F`. -/
def tameR1ToDirectImageR1 : tameR1 hY hF (i := i) ⟶ A.obj ⋙ uliftFunctor.{u + 1} :=
  sheafifyLift X.smallEtaleTopology (tameH1ToDirectImageR1 hY hF hA) ((isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_comp_uliftFunctor A))

/-- The map from `R¹_tame i_* F` to `R¹i_* F` sends the class of a tame torsor to its class. -/
lemma tameR1ToDirectImageR1_class {V : X.Etale} {P : R1Torsor i F V} (hP : P.class ∈ tameH1 p Y i F V) :
    ((tameR1ToDirectImageR1 hY hF hA).app (op V) (etaleToSheafify (A := tameH1Presheaf hY hF (i := i)) ⟨P.class, hP⟩)).down = c V P := by
  have h₁ : toSheafify X.smallEtaleTopology (tameH1Presheaf hY hF (i := i)) ≫ tameR1ToDirectImageR1 hY hF hA =
    tameH1ToDirectImageR1 hY hF hA := toSheafify_sheafifyLift _ _ _
  exact congrArg (fun φ : tameH1Presheaf hY hF (i := i) ⟶ A.obj ⋙ uliftFunctor.{u + 1} ↦ (φ.app (op V) ⟨P.class, hP⟩).down) h₁

/-- Near each point, a section of `R¹_tame i_* F` is the class of a tame torsor. -/
lemma exists_tame_class (V : X.Etale) (x : (tameR1 hY hF (i := i)).obj (op V)) (v : V.left) :
    ∃ (V' : X.Etale) (a : V' ⟶ V) (P : R1Torsor i F V') (hP : P.class ∈ tameH1 p Y i F V'), v ∈ Set.range a.left ∧
      (tameR1 hY hF (i := i)).map a.op x = etaleToSheafify (A := tameH1Presheaf hY hF (i := i)) ⟨P.class, hP⟩ := by
  obtain ⟨V', a, ⟨y, hy⟩, hv, hx⟩ := Scheme.exists_etaleToSheafify_eq x v
  obtain ⟨P, rfl⟩ := H1.mk_surjective y
  exact ⟨V', a, P, hy, hv, hx⟩

lemma tameR1_map_class {V V' : X.Etale} {a : V' ⟶ V} {P : R1Torsor i F V} {Q : R1Torsor i F V'} (h : IsRestriction a P Q)
    (hP : P.class ∈ tameH1 p Y i F V) : ∃ hQ : Q.class ∈ tameH1 p Y i F V', (tameR1 hY hF (i := i)).map a.op
      (etaleToSheafify (A := tameH1Presheaf hY hF (i := i)) ⟨P.class, hP⟩) =
        etaleToSheafify (A := tameH1Presheaf hY hF (i := i)) ⟨Q.class, hQ⟩ := by
  have e₁ := tameH1Restrict_val hY hF h hP
  have hQ : Q.class ∈ tameH1 p Y i F V' := e₁ ▸ (tameH1Restrict hY hF a ⟨P.class, hP⟩).2
  refine ⟨hQ, (Scheme.map_etaleToSheafify (A := tameH1Presheaf hY hF (i := i)) a _).trans ?_⟩
  exact congrArg (etaleToSheafify (A := tameH1Presheaf hY hF (i := i))) (Subtype.ext e₁)

/-- XIII 2.1.2: the map from `R¹_tame i_* F` to `R¹i_* F` is injective. -/
theorem injective_tameR1ToDirectImageR1 (V : X.Etale) : Function.Injective ((tameR1ToDirectImageR1 hY hF hA).app (op V)) := by
  intro x y hxy
  let T := tameH1Presheaf hY hF (i := i)
  let B := tameR1 hY hF (i := i)
  refine eq_of_isSheaf_of_forall_exists (Scheme.isSheaf_etaleSheafify T) fun v ↦ ?_
  -- near `v`, the two sections are classes of tame torsors
  obtain ⟨V₁, a₁, P₁, hP₁, ⟨v₁, hv₁⟩, hx₁⟩ := exists_tame_class hY hF V x v
  obtain ⟨V₂, a₂, Q, hQ, ⟨v₂, hv₂⟩, hy₂⟩ := exists_tame_class hY hF V₁ (B.map a₁.op y) v₁
  obtain ⟨P, hP⟩ := exists_isRestriction hF a₂ P₁
  obtain ⟨hPt, hPm⟩ := tameR1_map_class hY hF hP hP₁
  have hx : B.map (a₂ ≫ a₁).op x = etaleToSheafify (A := T) ⟨P.class, hPt⟩ := by
    rw [op_comp, Functor.map_comp_apply]
    exact (congrArg (B.map a₂.op) hx₁).trans hPm
  have hy : B.map (a₂ ≫ a₁).op y = etaleToSheafify (A := T) ⟨Q.class, hQ⟩ := by
    rw [op_comp, Functor.map_comp_apply]
    exact hy₂
  have hPQ : c V₂ P = c V₂ Q := by
    rw [← tameR1ToDirectImageR1_class hY hF hA hPt, ← tameR1ToDirectImageR1_class hY hF hA hQ]
    refine congrArg ULift.down ?_
    refine (congrArg ((tameR1ToDirectImageR1 hY hF hA).app (op V₂)) hx).symm.trans
      (Eq.trans ?_ (congrArg ((tameR1ToDirectImageR1 hY hF hA).app (op V₂)) hy))
    have e₁ := NatTrans.naturality_apply (tameR1ToDirectImageR1 hY hF hA) (a₂ ≫ a₁).op x
    have e₂ := NatTrans.naturality_apply (tameR1ToDirectImageR1 hY hF hA) (a₂ ≫ a₁).op y
    exact e₁.trans ((congrArg _ hxy).trans e₂.symm)
  -- so they are isomorphic near `v`
  obtain ⟨V₀, v', _, ⟨v₃, hv₃⟩, ⟨φ⟩⟩ := hA.eq_local V₂ P Q hPQ v₂
  obtain ⟨P₃, hP₃⟩ := exists_isRestriction hF (etaleOverHom V₂ v') P
  obtain ⟨Q₃, hQ₃⟩ := exists_isRestriction hF (etaleOverHom V₂ v') Q
  obtain ⟨ψ⟩ := hP₃.nonempty_iso_of_etaleRestrictTorsor hQ₃ φ
  obtain ⟨hP₃t, hP₃m⟩ := tameR1_map_class hY hF hP₃ hPt
  obtain ⟨hQ₃t, hQ₃m⟩ := tameR1_map_class hY hF hQ₃ hQ
  refine ⟨etaleOver V₂ v', etaleOverHom V₂ v' ≫ a₂ ≫ a₁, ⟨v₃, ?_⟩, ?_⟩
  · have e₁ : (etaleOverHom V₂ v' ≫ a₂ ≫ a₁).left v₃ = (a₂ ≫ a₁).left (v' v₃) := Scheme.Hom.comp_apply _ _ _
    have e₂ : (a₂ ≫ a₁).left v₂ = a₁.left (a₂.left v₂) := Scheme.Hom.comp_apply _ _ _
    rw [e₁, hv₃, e₂, hv₂, hv₁]
  · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    refine (congrArg _ hx).trans (Eq.trans ?_ (congrArg _ hy).symm)
    refine hP₃m.trans (Eq.trans ?_ hQ₃m.symm)
    exact congrArg (etaleToSheafify (A := T)) (Subtype.ext ((Torsor.class_eq_class_iff _ _).2 ⟨ψ⟩))

/-- XIII 2.1.2: a section of `R¹i_* F` comes from `R¹_tame i_* F` if and only if it is, near each point, the class of a tame torsor. -/
theorem mem_range_tameR1ToDirectImageR1_iff (V : X.Etale) (z : A.obj.obj (op V)) :
    ULift.up z ∈ Set.range ((tameR1ToDirectImageR1 hY hF hA).app (op V)) ↔ ∀ v : V.left, ∃ (V' : X.Etale) (a : V' ⟶ V) (P : R1Torsor i F V'),
      v ∈ Set.range a.left ∧ IsTameOn (V'.hom ≫ p) (V'.hom ⁻¹' Y) (pullback.fst V'.hom i) P.toSheaf ∧ A.obj.map a.op z = c V' P := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, hx⟩ v
    obtain ⟨V', a, P, ⟨P', hP', hP't⟩, hv, hxP⟩ := exists_tame_class hY hF V x v
    refine ⟨V', a, P', hv, hP't, ?_⟩
    obtain ⟨j⟩ := (Torsor.class_eq_class_iff _ _).1 hP'
    rw [hA.eq_of_iso (hF := hF) j, ← tameR1ToDirectImageR1_class hY hF hA (P := P) ⟨P', hP', hP't⟩]
    have e₁ := NatTrans.naturality_apply (tameR1ToDirectImageR1 hY hF hA) a.op x
    have e₂ : (tameR1ToDirectImageR1 hY hF hA).app (op V') (etaleToSheafify (A := tameH1Presheaf hY hF (i := i)) ⟨P.class, ⟨P', hP', hP't⟩⟩) =
        ULift.up (A.obj.map a.op z) :=
      (congrArg _ hxP).symm.trans (e₁.trans (congrArg ((A.obj ⋙ uliftFunctor.{u + 1}).map a.op) hx))
    exact (congrArg ULift.down e₂).symm
  · refine mem_range_of_forall_exists (Scheme.isSheaf_etaleSheafify _) (isSheaf_comp_uliftFunctor A) _
      (injective_tameR1ToDirectImageR1 hY hF hA) fun v ↦ ?_
    obtain ⟨V', a, P, hv, hP, hz⟩ := h v
    exact ⟨V', a, hv, _, ULift.ext _ _ ((tameR1ToDirectImageR1_class hY hF hA ⟨P, rfl, hP⟩).trans hz.symm)⟩

end SGA.SGA1.ExposeXIII
