/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.LocallyConstant.Algebra
import SGA.Foundations.Etale.ConstantGroup

/-!
# The constant sheaf of groups as a sheaf of locally constant functions

Let `C` be a group and `X` a scheme.

* `locConstGroup X C`: the sheaf of groups on the étale site of `X` with sections over `V` the locally constant functions `V → C`.
* `locConstConstantGroup`: it is constant with value `C`.
* `ConstantValue`: a sheaf of sets isomorphic to the constant sheaf with value `E`. Its sections are the locally constant functions with
  values in `E` (`ConstantValue.val`).
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (C : Type u) [Group C]

/-- The sheaf of groups of locally constant functions with values in `C`. -/
def locConstGroup : X.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of (LocallyConstant V.unop.left C)
  map a := GrpCat.ofHom
    { toFun f := f.comap ⟨a.unop.left, a.unop.left.continuous⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X C}

lemma locConstGroup_map_apply {V W : X.Etale} (a : W ⟶ V) (f : LocallyConstant V.left C) (w : W.left) :
    (show LocallyConstant W.left C from (locConstGroup X C).map a.op f) w = f (a.left w) := rfl

variable (X C) in
theorem isSheaf_locConstGroup :
    Presieve.IsSheaf X.smallEtaleTopology (locConstGroup X C ⋙ CategoryTheory.forget GrpCat) := by
  intro U R hR fam hfam
  have hcov := (mem_smallEtaleTopology_iff _ _).1 hR
  choose V a v ha hv using hcov
  let g (u : U.left) : LocallyConstant (V u).left C := fam (a u) (ha u)
  -- the values do not depend on the choices
  have hval {W : X.Etale} (b : W ⟶ U) (hb : R b) (w : W.left) (u : U.left) (hu : b.left w = u) :
      (show LocallyConstant W.left C from fam b hb) w = g u (v u) := by
    obtain ⟨Z, p, q, z, hpq, hp, hq⟩ := Etale.exists_fibreProd_of_left_eq b (a u) w (v u) (hu.trans (hv u).symm)
    have h := hfam p q hb (ha u) hpq
    have h₁ : (show LocallyConstant W.left C from fam b hb) (p.left z) = g u (q.left z) :=
      congrArg (fun r : LocallyConstant Z.left C ↦ r z) h
    rwa [hp, hq] at h₁
  let F : U.left → C := fun u ↦ g u (v u)
  have hF {W : X.Etale} (b : W ⟶ U) (hb : R b) (w : W.left) : (show LocallyConstant W.left C from fam b hb) w = F (b.left w) :=
    hval b hb w _ rfl
  have hFl : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro u
    obtain ⟨O, hO, hvO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 (g u).isLocallyConstant (v u)
    have hae : Etale (a u).left := by
      have hU : Etale U.hom := U.prop
      have hV : Etale (V u).hom := (V u).prop
      have h₁ : Etale ((a u).left ≫ U.hom) := by rw [MorphismProperty.Over.w (a u)]; exact hV
      exact Etale.of_comp (a u).left U.hom
    refine ⟨(a u).left '' O, (a u).left.isOpenMap O hO, ⟨v u, hvO, hv u⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← hF (a u) (ha u) w]
    exact hOc w hw
  refine ⟨(⟨F, hFl⟩ : LocallyConstant U.left C), fun W b hb ↦ LocallyConstant.ext fun w ↦ (hF b hb w).symm, fun t ht ↦ ?_⟩
  refine LocallyConstant.ext fun u ↦ ?_
  have h₁ : (show LocallyConstant (V u).left C from (locConstGroup X C).map (a u).op t) (v u) = g u (v u) :=
    congrArg (fun r : LocallyConstant (V u).left C ↦ r (v u)) (ht (a u) (ha u))
  rw [locConstGroup_map_apply (a u) t (v u), hv u] at h₁
  exact h₁

variable (X C) in
/-- The sheaf of locally constant functions is constant. -/
def locConstConstantGroup : ConstantGroup (locConstGroup X C) C where
  γ W :=
    { toFun c := LocallyConstant.const _ c
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_γ _ _ := rfl
  exists_local W g w := by
    let g' : LocallyConstant W.left C := g
    obtain ⟨O, hO, hwO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 g'.isLocallyConstant w
    let O' : W.left.Opens := ⟨O, hO⟩
    have hW : Etale W.hom := W.prop
    let V : X.Etale := Etale.mk (O'.ι ≫ W.hom)
    let a : V ⟶ W := MorphismProperty.Over.homMk O'.ι rfl
    exact ⟨V, a, g' w, ⟨⟨w, hwO⟩, rfl⟩, LocallyConstant.ext fun y : ↥(O' : Scheme.{u}) ↦ hOc _ y.2⟩
  eq_one W w c h := congrArg (fun r : LocallyConstant W.left C ↦ r w) (show LocallyConstant.const W.left c = 1 from h)

section Sets

variable {X : Scheme.{u}} {A : Sheaf X.smallEtaleTopology (Type u)} {E : Type u}

/-- Sections `γ e` of a sheaf, for `e` in a set `E`, that make the sheaf constant with value `E`. -/
structure ConstantValue (A : Sheaf X.smallEtaleTopology (Type u)) (E : Type u) where
  /-- The section defined by an element of `E`. -/
  γ (W : X.Etale) : E → A.obj.obj (op W)
  map_γ {W W' : X.Etale} (a : W' ⟶ W) (e : E) : A.obj.map a.op (γ W e) = γ W' e
  exists_local (W : X.Etale) (x : A.obj.obj (op W)) (w : W.left) :
    ∃ (V : X.Etale) (a : V ⟶ W) (e : E), w ∈ Set.range a.left ∧ A.obj.map a.op x = γ V e
  γ_injective (W : X.Etale) (_ : W.left) : Function.Injective (γ W)

/-- A sheaf isomorphic to the constant sheaf has sections `γ e`. -/
theorem nonempty_constantValue (i : (constantSheaf X.smallEtaleTopology (Type u)).obj E ≅ A) : Nonempty (ConstantValue A E) := by
  let P : X.Etaleᵒᵖ ⥤ Type u := (Functor.const X.Etaleᵒᵖ).obj E
  let τ : P ⟶ A.obj := toSheafify X.smallEtaleTopology P ≫ i.hom.hom
  have hi : Presheaf.IsLocallyInjective X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) := inferInstance
  have hs : Presheaf.IsLocallySurjective X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) := inferInstance
  have hb (U) : Function.Bijective (i.hom.hom.app U) := Torsor.bijective_hom_app_of_isIso i.hom U
  refine ⟨{ γ := fun W e ↦ τ.app (op W) e, map_γ := fun {W W'} a e ↦ ?_, exists_local := fun W x w ↦ ?_, γ_injective := fun W w e e' h ↦ ?_ }⟩
  · exact (NatTrans.naturality_apply τ a.op e).symm
  · obtain ⟨y, rfl⟩ := (hb (op W)).2 x
    obtain ⟨V, a, v, ⟨e, he⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (Presheaf.imageSieve_mem X.smallEtaleTopology
      (toSheafify X.smallEtaleTopology P) y) w
    refine ⟨V, a, e, ⟨v, hv⟩, ?_⟩
    rw [← NatTrans.naturality_apply]
    exact congrArg (i.hom.hom.app (op V)) he.symm
  · have h₁ : (toSheafify X.smallEtaleTopology P).app (op W) e = (toSheafify X.smallEtaleTopology P).app (op W) e' := (hb (op W)).1 h
    obtain ⟨V, a, v, hV, -⟩ := (mem_smallEtaleTopology_iff _ _).1 (Presheaf.equalizerSieve_mem X.smallEtaleTopology
      (toSheafify X.smallEtaleTopology P) (X := op W) e e' h₁) w
    exact hV

namespace ConstantValue

variable (κ : ConstantValue A E)

/-- The value of a section at a point. -/
def val {W : X.Etale} (x : A.obj.obj (op W)) (w : W.left) : E := (κ.exists_local W x w).choose_spec.choose_spec.choose

lemma val_spec {W : X.Etale} (x : A.obj.obj (op W)) (w : W.left) :
    ∃ (V : X.Etale) (a : V ⟶ W), w ∈ Set.range a.left ∧ A.obj.map a.op x = κ.γ V (κ.val x w) :=
  ⟨_, _, (κ.exists_local W x w).choose_spec.choose_spec.choose_spec⟩

lemma val_eq {W : X.Etale} (x : A.obj.obj (op W)) (w : W.left) {V : X.Etale} (a : V ⟶ W) (v : V.left) (hv : a.left v = w) {e : E}
    (h : A.obj.map a.op x = κ.γ V e) : κ.val x w = e := by
  obtain ⟨V', a', ⟨v', hv'⟩, h'⟩ := κ.val_spec x w
  obtain ⟨Z, p, q, z, hpq, -, -⟩ := Etale.exists_fibreProd_of_left_eq a' a v' v (hv'.trans hv.symm)
  refine κ.γ_injective Z z ?_
  have h₁ : A.obj.map (p ≫ a').op x = A.obj.map (q ≫ a).op x := by rw [hpq]
  rwa [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h, h', κ.map_γ, κ.map_γ] at h₁

lemma val_map {W W' : X.Etale} (b : W' ⟶ W) (x : A.obj.obj (op W)) (w' : W'.left) : κ.val (A.obj.map b.op x) w' = κ.val x (b.left w') := by
  obtain ⟨V, a, ⟨v, hv⟩, h⟩ := κ.val_spec (A.obj.map b.op x) w'
  refine (κ.val_eq x _ (a ≫ b) v ((Scheme.Hom.comp_apply a.left b.left v).trans (congrArg _ hv)) ?_).symm
  rw [op_comp, Functor.map_comp_apply, h]

lemma isLocallyConstant_val {W : X.Etale} (x : A.obj.obj (op W)) : IsLocallyConstant (κ.val x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro w
  obtain ⟨V, a, ⟨v, hv⟩, h⟩ := κ.val_spec x w
  have hae : Etale a.left := by
    have hU : Etale W.hom := W.prop
    have hV : Etale V.hom := V.prop
    have h₁ : Etale (a.left ≫ W.hom) := by rw [MorphismProperty.Over.w a]; exact hV
    exact Etale.of_comp a.left W.hom
  refine ⟨Set.range a.left, a.left.isOpenMap.isOpen_range, ⟨v, hv⟩, ?_⟩
  rintro _ ⟨v', rfl⟩
  exact κ.val_eq x _ a v' rfl h

lemma val_γ {W : X.Etale} (e : E) (w : W.left) : κ.val (κ.γ W e) w = e :=
  κ.val_eq _ w (𝟙 W) w rfl (κ.map_γ _ _)

/-- A section is known by its values. -/
lemma ext {W : X.Etale} {x y : A.obj.obj (op W)} (h : ∀ w, κ.val x w = κ.val y w) : x = y := by
  let R : Sieve W :=
    { arrows V a := A.obj.map a.op x = A.obj.map a.op y
      downward_closed := fun {_ _ a} ha b ↦ by rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha] }
  have hR : R ∈ X.smallEtaleTopology W := (mem_smallEtaleTopology_iff _ _).2 fun w ↦ by
    obtain ⟨V, a, ⟨v, hv⟩, hx⟩ := κ.val_spec x w
    obtain ⟨V', a', ⟨v', hv'⟩, hy⟩ := κ.val_spec y w
    obtain ⟨Z, p, q, z, hpq, hp, -⟩ := Etale.exists_fibreProd_of_left_eq a a' v v' (hv.trans hv'.symm)
    refine ⟨Z, p ≫ a, z, ?_, (Scheme.Hom.comp_apply p.left a.left z).trans ((congrArg _ hp).trans hv)⟩
    have e₁ : A.obj.map (p ≫ a).op x = κ.γ Z (κ.val x w) := by rw [op_comp, Functor.map_comp_apply, hx, κ.map_γ]
    have e₂ : A.obj.map (p ≫ a).op y = κ.γ Z (κ.val y w) := by rw [hpq, op_comp, Functor.map_comp_apply, hy, κ.map_γ]
    exact e₁.trans ((congrArg (κ.γ Z) (h w)).trans e₂.symm)
  exact (((isSheaf_iff_isSheaf_of_type _ _).1 A.property) R hR).isSeparatedFor.ext fun V a ha ↦ ha

/-- Every locally constant function is the function of values of a section. -/
theorem exists_val_eq {W : X.Etale} (F : W.left → E) (hF : IsLocallyConstant F) : ∃ x : A.obj.obj (op W), κ.val x = F := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  let R : Sieve W :=
    { arrows V a := ∃ e, ∀ v, F (a.left v) = e
      downward_closed := by
        rintro V V' a ⟨e, he⟩ b
        exact ⟨e, fun v ↦ (congrArg F (Scheme.Hom.comp_apply b.left a.left v)).trans (he _)⟩ }
  have hR : R ∈ X.smallEtaleTopology W := (mem_smallEtaleTopology_iff _ _).2 fun w ↦ by
    obtain ⟨O, hO, hwO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 hF w
    let O' : W.left.Opens := ⟨O, hO⟩
    have hW : Etale W.hom := W.prop
    let V : X.Etale := Etale.mk (O'.ι ≫ W.hom)
    let a : V ⟶ W := MorphismProperty.Over.homMk O'.ι rfl
    exact ⟨V, a, ⟨w, hwO⟩, ⟨F w, fun y : ↥(O' : Scheme.{u}) ↦ hOc _ y.2⟩, rfl⟩
  have hempty {V : X.Etale} (hV : IsEmpty V.left) (x y : A.obj.obj (op V)) : x = y := by
    have hmem : (⊥ : Sieve V) ∈ X.smallEtaleTopology V := (mem_smallEtaleTopology_iff _ _).2 fun d ↦ (hV.false d).elim
    exact (hA ⊥ hmem).isSeparatedFor.ext fun _ _ h ↦ h.elim
  let fam : Presieve.FamilyOfElements A.obj R.arrows := fun V a ha ↦ κ.γ V ha.choose
  have hfam : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    by_cases hZ : Nonempty Z.left
    · obtain ⟨z⟩ := hZ
      simp only [fam]
      rw [κ.map_γ, κ.map_γ]
      refine congrArg (κ.γ Z) ?_
      rw [← h₁.choose_spec (g₁.left z), ← h₂.choose_spec (g₂.left z)]
      have h₃ : g₁.left ≫ f₁.left = g₂.left ≫ f₂.left := congrArg (fun r : Z ⟶ W ↦ r.left) w
      exact congrArg F ((Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₃ z).trans (Scheme.Hom.comp_apply _ _ _)))
    · exact hempty (not_nonempty_iff.1 hZ) _ _
  obtain ⟨x, hx, -⟩ := hA _ hR fam hfam
  refine ⟨x, funext fun w ↦ ?_⟩
  obtain ⟨V, a, v, ha, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 hR w
  rw [κ.val_eq x w a v hv (hx a ha), ← ha.choose_spec v, hv]

end ConstantValue

/-- The sheaf represented by a constant scheme has constant value. -/
def constantSchemeValue (X : Scheme.{u}) (E : Type u) : ConstantValue ((etaleYoneda X).obj (Etale.constant X E)) E where
  γ W e := show W ⟶ Etale.constant X E from MorphismProperty.Over.homMk (W.hom ≫ constantSchemeι X E e) (by
    have h : (W.hom ≫ constantSchemeι X E e) ≫ constantSchemeHom X E = W.hom :=
      (Category.assoc _ _ _).trans ((congrArg (W.hom ≫ ·) (constantSchemeι_hom X E e)).trans (Category.comp_id _))
    exact h)
  map_γ a e := MorphismProperty.Over.Hom.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ constantSchemeι X E e) (MorphismProperty.Over.w a)))
  exists_local W x w := by
    let x' : W ⟶ Etale.constant X E := x
    obtain ⟨e, y, hy⟩ := constantSchemeι_surjective X E (x'.left w)
    have hW : Etale W.hom := W.prop
    obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := x'.left) (g := constantSchemeι X E e) w y hy.symm
    let V : X.Etale := Etale.mk (pullback.fst x'.left (constantSchemeι X E e) ≫ W.hom)
    let a : V ⟶ W := MorphismProperty.Over.homMk (pullback.fst x'.left (constantSchemeι X E e)) rfl
    refine ⟨V, a, e, ⟨z, hz⟩, ?_⟩
    have hx' : x'.left ≫ constantSchemeHom X E = W.hom := MorphismProperty.Over.w x'
    have h₁ : pullback.snd x'.left (constantSchemeι X E e) = V.hom := by
      change _ = pullback.fst x'.left (constantSchemeι X E e) ≫ W.hom
      rw [← hx', pullback.condition_assoc, constantSchemeι_hom, Category.comp_id]
    refine MorphismProperty.Over.Hom.ext ?_
    change pullback.fst x'.left (constantSchemeι X E e) ≫ x'.left = V.hom ≫ constantSchemeι X E e
    rw [pullback.condition, h₁]
  γ_injective W w e e' h := by
    by_contra hne
    have h₁ : W.hom ≫ constantSchemeι X E e = W.hom ≫ constantSchemeι X E e' :=
      congrArg (fun r : W ⟶ Etale.constant X E ↦ r.left) h
    exact (isEmpty_of_comp_constantSchemeι_eq X E W.hom hne h₁).false w

end Sets

end AlgebraicGeometry.Scheme
