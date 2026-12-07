/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.QuotientGroup.Basic
import SGA.SGA1.ExposeXI.MultiplicativeLineBundle

/-!
# SGA 1, Exposé XI.6.11: from torsors to homomorphisms to the Picard functor

Let `D` be a commutative group and `M` a commutative sheaf of groups (`𝔾_m` in the application), on a category `C` with finite
products. Let `G` be the sheaf of homomorphisms from `D` to `M`, i.e. the Cartier dual of `D` if `M = 𝔾_m`.

* `IsMult`, `dualGroup`: the homomorphisms `D_T ⟶ M_T`, and the presheaf of groups that they form.
* `SheafH1 J G X`: the group `H¹(X, G)`.
* `pairClass`: a class in `H¹(X, G)` and a point `X ⟶ D` give a class in `H¹(X, M)`. This is a homomorphism in both variables.
* `RelPic J M S T = H¹(S × T, M) / H¹(T, M)`: the group of points with values in `T` of the Picard functor of `S`, if `M = 𝔾_m`
  and `S` has a rational point.
* `PicHom J M S D`: the homomorphisms from `D` to the Picard functor of `S`.
* `toPicHom`: the map `H¹(S, G) → Hom(D, Pic_S)`. The file `CartierDualPicard` proves that it is bijective.
-/

universe w v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C]

/-- A commutative sheaf of groups. -/
class IsCommSheaf (J : GrothendieckTopology C) (M : Cᵒᵖ ⥤ GrpCat.{w}) : Prop where
  isSheaf : Presieve.IsSheaf J (M ⋙ CategoryTheory.forget GrpCat)
  isCommutative : PresheafOfGroups.IsCommutative M

/-- `H¹(X, M)`: the classes of torsors under `M` on `X`. -/
def SheafH1 (J : GrothendieckTopology C) (M : Cᵒᵖ ⥤ GrpCat.{w}) (X : C) : Type _ :=
  H1 (J.over X) (PresheafOfGroups.over M X)

variable (J : GrothendieckTopology C) (M : Cᵒᵖ ⥤ GrpCat.{w})

/-- The class of a torsor. -/
def OverTorsor.cls {J : GrothendieckTopology C} {M : Cᵒᵖ ⥤ GrpCat.{w}} {X : C} (Q : OverTorsor J M X) : SheafH1 J M X :=
  Q.class

lemma IsCommSheaf.isSheaf_over [IsCommSheaf J M] (X : C) :
    Presieve.IsSheaf (J.over X) (PresheafOfGroups.over M X ⋙ CategoryTheory.forget GrpCat) :=
  H1.isSheaf_over IsCommSheaf.isSheaf X

lemma IsCommSheaf.isCommutative_over [IsCommSheaf J M] (X : C) :
    PresheafOfGroups.IsCommutative (PresheafOfGroups.over M X) :=
  fun U a b ↦ IsCommSheaf.isCommutative J (op U.unop.left) a b

/-- `H¹(X, M)` is a commutative group. -/
noncomputable instance [IsCommSheaf J M] (X : C) : CommGroup (SheafH1 J M X) :=
  H1.commGroup (IsCommSheaf.isCommutative_over J M X) (IsCommSheaf.isSheaf_over J M X)

variable {J M}

lemma OverTorsor.cls_surjective {X : C} (c : SheafH1 J M X) : ∃ Q : OverTorsor J M X, Q.cls = c := H1.mk_surjective c

lemma OverTorsor.mul_cls_eq_iff [IsCommSheaf J M] {X : C} (P Q R : OverTorsor J M X) : P.cls * Q.cls = R.cls ↔
    Nonempty (Torsor.HomOver (PresheafOfGroups.mulHom (IsCommSheaf.isCommutative_over J M X)) (P.prod Q) R) :=
  H1.map_class_eq_class_iff _ _ _ _

lemma OverTorsor.cls_eq_one_iff [IsCommSheaf J M] {X : C} (P : OverTorsor J M X) : P.cls = 1 ↔ Nonempty (P.pt (𝟙 X)) :=
  Torsor.class_eq_trivialClass_iff_of_isTerminal Over.mkIdTerminal (IsCommSheaf.isSheaf_over J M X) P

/-- The pullback of classes is a homomorphism. -/
noncomputable def sheafH1Map [IsCommSheaf J M] {A B : C} (f : B ⟶ A) : SheafH1 J M A →* SheafH1 J M B :=
  MonoidHom.mk' ((H1.presheaf J M).map f.op) fun a b ↦ by
    obtain ⟨P, rfl⟩ := OverTorsor.cls_surjective a
    obtain ⟨Q, rfl⟩ := OverTorsor.cls_surjective b
    obtain ⟨R, hR⟩ := OverTorsor.cls_surjective (P.cls * Q.cls)
    obtain ⟨φ⟩ := (OverTorsor.mul_cls_eq_iff P Q R).1 hR.symm
    rw [← hR]
    refine ((OverTorsor.mul_cls_eq_iff (P.overMap f) (Q.overMap f) (R.overMap f)).2 ⟨?_⟩).symm
    exact
      { hom := Functor.whiskerLeft (Over.map f).op φ.hom
        map_smul U g x := φ.map_smul ((Over.map f).op.obj U) g x }

lemma sheafH1Map_cls [IsCommSheaf J M] {A B : C} (f : B ⟶ A) (Q : OverTorsor J M A) :
    sheafH1Map f Q.cls = OverTorsor.cls (Torsor.overMap f Q) := rfl

lemma sheafH1Map_id [IsCommSheaf J M] {A : C} (c : SheafH1 J M A) : sheafH1Map (𝟙 A) c = c :=
  congrArg (fun f ↦ f c) ((H1.presheaf J M).map_id (op A))

lemma sheafH1Map_map [IsCommSheaf J M] {A B B' : C} (f : B ⟶ A) (g : B' ⟶ B) (c : SheafH1 J M A) :
    sheafH1Map g (sheafH1Map f c) = sheafH1Map (g ≫ f) c :=
  (congrArg (fun h ↦ h c) ((H1.presheaf J M).map_comp f.op g.op)).symm

variable [CartesianMonoidalCategory C] {S D : C} [GrpObj D]

/-- The value of a section of `M` over `T × D` at a point. -/
def ev {T : C} (f : M.obj (op (T ⊗ D))) {T' : C} (t : T' ⟶ T) (d : T' ⟶ D) : M.obj (op T') := M.map (lift t d).op f

omit [GrpObj D] in
lemma map_ev {T : C} (f : M.obj (op (T ⊗ D))) {T' T'' : C} (a : T'' ⟶ T') (t : T' ⟶ T) (d : T' ⟶ D) :
    M.map a.op (ev f t d) = ev f (a ≫ t) (a ≫ d) := by
  rw [ev, ev, ← comp_lift, op_comp, M.map_comp]
  rfl

omit [GrpObj D] in
lemma ev_mul {T : C} (f f' : M.obj (op (T ⊗ D))) {T' : C} (t : T' ⟶ T) (d : T' ⟶ D) :
    ev (f * f') t d = ev f t d * ev f' t d := map_mul _ _ _

omit [GrpObj D] in
lemma ev_inv {T : C} (f : M.obj (op (T ⊗ D))) {T' : C} (t : T' ⟶ T) (d : T' ⟶ D) :
    ev f⁻¹ t d = (ev f t d)⁻¹ := map_inv _ _

omit [GrpObj D] in
lemma ev_one {T T' : C} (t : T' ⟶ T) (d : T' ⟶ D) : ev (1 : M.obj (op (T ⊗ D))) t d = 1 := map_one _

omit [GrpObj D] in
lemma ev_map {T V : C} (a : V ⟶ T) (f : M.obj (op (T ⊗ D))) {T' : C} (t : T' ⟶ V) (d : T' ⟶ D) :
    ev (M.map (a ▷ D).op f) t d = ev f (t ≫ a) d := by
  rw [ev, ev, ← lift_whiskerRight, op_comp, M.map_comp]
  rfl

omit [GrpObj D] in
lemma ext_of_ev {T : C} {f f' : M.obj (op (T ⊗ D))} (h : ev f (fst T D) (snd T D) = ev f' (fst T D) (snd T D)) :
    f = f' := by
  rw [ev, ev, lift_fst_snd, op_id, M.map_id] at h
  exact h

/-- A section of `M` over `T × D` that is a homomorphism `D_T ⟶ M_T`. -/
def IsMult {T : C} (f : M.obj (op (T ⊗ D))) : Prop :=
  ∀ ⦃T' : C⦄ (t : T' ⟶ T) (d d' : T' ⟶ D), ev f t (d * d') = ev f t d * ev f t d'

variable (J M D) in
/-- The group of homomorphisms `D_T ⟶ M_T`. -/
def dualSubgroup [IsCommSheaf J M] (T : C) : Subgroup (M.obj (op (T ⊗ D))) where
  carrier := {f | IsMult f}
  mul_mem' {f f'} hf hf' T' t d d' := by
    have hc := IsCommSheaf.isCommutative J (M := M) (op T')
    rw [ev_mul, ev_mul, ev_mul, hf, hf', _root_.mul_assoc, _root_.mul_assoc, ← _root_.mul_assoc (ev f t d'),
      hc (ev f t d'), _root_.mul_assoc]
  one_mem' T' t d d' := by rw [ev_one, ev_one, ev_one, _root_.mul_one]
  inv_mem' {f} hf T' t d d' := by
    have hc := IsCommSheaf.isCommutative J (M := M) (op T')
    rw [ev_inv, ev_inv, ev_inv, hf, mul_inv_rev, hc]

variable (J M D) in
/-- The presheaf of groups `T ↦ Hom(D_T, M_T)`. -/
def dualGroup [IsCommSheaf J M] : Cᵒᵖ ⥤ GrpCat.{w} where
  obj T := GrpCat.of (dualSubgroup J M D T.unop)
  map {T T'} a := GrpCat.ofHom
    { toFun f := ⟨M.map (a.unop ▷ D).op f.1, fun V t d d' ↦ by rw [ev_map, ev_map, ev_map, f.2]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' f f' := Subtype.ext (map_mul _ _ _) }
  map_id T := by
    ext f
    change M.map (𝟙 T.unop ▷ D).op f.1 = f.1
    rw [id_whiskerRight, op_id, M.map_id]
    rfl
  map_comp a b := by
    ext f
    change M.map ((b.unop ≫ a.unop) ▷ D).op f.1 = M.map (b.unop ▷ D).op (M.map (a.unop ▷ D).op f.1)
    rw [comp_whiskerRight, op_comp, M.map_comp]
    rfl

section Pairing

variable [IsCommSheaf J M] {G : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J G] (θ : G ≅ dualGroup J M D)

/-- The pairing of a point of `G` and a point of `D`. -/
def pair {T : C} (g : G.obj (op T)) (d : T ⟶ D) : M.obj (op T) :=
  ev (show dualSubgroup J M D T from θ.hom.app (op T) g).1 (𝟙 T) d

omit [IsCommSheaf J G] in
lemma ev_hom_app {T T' : C} (g : G.obj (op T)) (t : T' ⟶ T) (d : T' ⟶ D) :
    ev (show dualSubgroup J M D T from θ.hom.app (op T) g).1 t d = pair θ (G.map t.op g) d := by
  have h : θ.hom.app (op T') (G.map t.op g) = (dualGroup J M D).map t.op (θ.hom.app (op T) g) :=
    NatTrans.naturality_apply θ.hom t.op g
  rw [pair, h]
  change _ = ev (M.map (t ▷ D).op _) (𝟙 T') d
  rw [ev_map, Category.id_comp]

omit [IsCommSheaf J G] in
lemma map_pair {T T' : C} (a : T' ⟶ T) (g : G.obj (op T)) (d : T ⟶ D) :
    M.map a.op (pair θ g d) = pair θ (G.map a.op g) (a ≫ d) := by
  rw [pair, map_ev, Category.comp_id, ev_hom_app]

omit [IsCommSheaf J G] in
lemma pair_mul_left {T : C} (g g' : G.obj (op T)) (d : T ⟶ D) : pair θ (g * g') d = pair θ g d * pair θ g' d := by
  rw [pair, map_mul]
  exact ev_mul _ _ _ _

omit [IsCommSheaf J G] in
lemma pair_mul_right {T : C} (g : G.obj (op T)) (d d' : T ⟶ D) : pair θ g (d * d') = pair θ g d * pair θ g d' :=
  (show dualSubgroup J M D T from θ.hom.app (op T) g).2 (𝟙 T) d d'

/-- The homomorphism `g ↦ ⟨g, d⟩` from `G` to `M` over `X`, for a point `d : X ⟶ D`. -/
def pairHom {X : C} (d : X ⟶ D) : PresheafOfGroups.over G X ⟶ PresheafOfGroups.over M X where
  app U := GrpCat.ofHom (MonoidHom.mk' (fun g : G.obj (op U.unop.left) ↦ pair θ g (U.unop.hom ≫ d))
    fun g g' ↦ pair_mul_left θ g g' _)
  naturality U V a := by
    ext g
    have hw : a.unop.left ≫ U.unop.hom = V.unop.hom := Over.w a.unop
    change pair θ (G.map a.unop.left.op g) (V.unop.hom ≫ d) = M.map a.unop.left.op (pair θ g (U.unop.hom ≫ d))
    rw [map_pair, ← Category.assoc, hw]

omit [IsCommSheaf J G] in
lemma overApp_pairHom {X : C} (d : X ⟶ D) {T : C} (p : T ⟶ X) (g : G.obj (op T)) :
    OverTorsor.overApp (pairHom θ d) p g = pair θ g (p ≫ d) := rfl

/-- A class in `H¹(X, G)` and a point `X ⟶ D` give a class in `H¹(X, M)`. -/
noncomputable def pairClass {X : C} (d : X ⟶ D) : SheafH1 J G X →* SheafH1 J M X :=
  H1.mapHom (IsCommSheaf.isSheaf_over J G X) (IsCommSheaf.isSheaf_over J M X) (IsCommSheaf.isCommutative_over J G X)
    (IsCommSheaf.isCommutative_over J M X) (pairHom θ d)

lemma pairClass_cls_eq_iff {X : C} (d : X ⟶ D) (P : OverTorsor J G X) (L : OverTorsor J M X) :
    pairClass θ d P.cls = L.cls ↔ Nonempty (Torsor.HomOver (pairHom θ d) P L) :=
  H1.map_class_eq_class_iff _ _ _ _

lemma pairClass_mul {X : C} (d d' : X ⟶ D) (c : SheafH1 J G X) :
    pairClass θ (d * d') c = pairClass θ d c * pairClass θ d' c := by
  have h : pairHom θ (d * d') =
      PresheafOfGroups.homMul (IsCommSheaf.isCommutative_over J M X) (pairHom θ d) (pairHom θ d') := by
    ext U g
    change pair θ g (U.unop.hom ≫ (d * d')) = pair θ g (U.unop.hom ≫ d) * pair θ g (U.unop.hom ≫ d')
    rw [MonObj.comp_mul, pair_mul_right]
  change H1.map (pairHom θ (d * d')) _ c = _
  rw [h]
  exact H1.map_homMul _ _ _ _ _

lemma sheafH1Map_pairClass {X Y : C} (a : Y ⟶ X) (d : X ⟶ D) (c : SheafH1 J G X) :
    sheafH1Map a (pairClass θ d c) = pairClass θ (a ≫ d) (sheafH1Map a c) := by
  obtain ⟨P, rfl⟩ := OverTorsor.cls_surjective c
  obtain ⟨L, hL⟩ := OverTorsor.cls_surjective (pairClass θ d P.cls)
  obtain ⟨φ⟩ := (pairClass_cls_eq_iff θ d P L).1 hL.symm
  rw [← hL, sheafH1Map_cls, sheafH1Map_cls]
  refine ((pairClass_cls_eq_iff θ (a ≫ d) (P.overMap a) (L.overMap a)).2 ⟨?_⟩).symm
  exact
    { hom := Functor.whiskerLeft (Over.map a).op φ.hom
      map_smul U g x := by
        refine (φ.map_smul ((Over.map a).op.obj U) g x).trans ?_
        change (pair θ g ((U.unop.hom ≫ a) ≫ d) • _ : L.pt _) = (pair θ g (U.unop.hom ≫ a ≫ d) • _ : L.pt _)
        rw [Category.assoc]
        rfl }

end Pairing

section Pic

variable (J M S) [IsCommSheaf J M]

/-- The points with values in `T` of the Picard functor of `S`, if `M = 𝔾_m` and `S` has a rational point:
`H¹(S × T, M) / H¹(T, M)`. -/
abbrev RelPic (T : C) : Type _ := SheafH1 J M (S ⊗ T) ⧸ (sheafH1Map (J := J) (M := M) (snd S T)).range

variable {J M S} in
/-- The restriction of points of the Picard functor. -/
noncomputable def relPicMap {T T' : C} (a : T' ⟶ T) : RelPic J M S T →* RelPic J M S T' :=
  QuotientGroup.map _ _ (sheafH1Map (S ◁ a)) (by
    rintro _ ⟨c, rfl⟩
    refine ⟨sheafH1Map a c, ?_⟩
    rw [sheafH1Map_map, sheafH1Map_map, whiskerLeft_snd])

/-- The homomorphisms from `D` to the Picard functor of `S`. -/
@[ext]
structure PicHom (D : C) [GrpObj D] where
  /-- The homomorphism on points with values in `T`. -/
  app (T : C) : (T ⟶ D) →* RelPic J M S T
  naturality {T T' : C} (a : T' ⟶ T) (d : T ⟶ D) : app T' (a ≫ d) = relPicMap a (app T d)

variable {J M S}

/-- A homomorphism to the Picard functor is determined by its value at the universal point. -/
lemma PicHom.ext_of_id {φ ψ : PicHom J M S D} (h : φ.app D (𝟙 D) = ψ.app D (𝟙 D)) : φ = ψ := by
  ext T d
  rw [← Category.comp_id d, φ.naturality, ψ.naturality, h]

/-- The homomorphisms to the Picard functor form a group. -/
noncomputable instance [BraidedCategory C] [IsCommMonObj D] : CommGroup (PicHom J M S D) where
  mul φ ψ := ⟨fun T ↦ φ.app T * ψ.app T, fun a d ↦ by
    simp only [MonoidHom.mul_apply, φ.naturality, ψ.naturality, map_mul]⟩
  one := ⟨fun T ↦ 1, fun a d ↦ by simp only [MonoidHom.one_apply, map_one]⟩
  inv φ := ⟨fun T ↦ (φ.app T)⁻¹, fun a d ↦ by simp only [MonoidHom.inv_apply, φ.naturality, map_inv]⟩
  mul_assoc φ ψ χ := PicHom.ext (funext fun T ↦ _root_.mul_assoc _ _ _)
  one_mul φ := PicHom.ext (funext fun T ↦ _root_.one_mul _)
  mul_one φ := PicHom.ext (funext fun T ↦ _root_.mul_one _)
  inv_mul_cancel φ := PicHom.ext (funext fun T ↦ inv_mul_cancel _)
  mul_comm φ ψ := PicHom.ext (funext fun T ↦ mul_comm _ _)

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J G] (θ : G ≅ dualGroup J M D)

/-- XI.6.11: the map `H¹(S, G) → Hom(D, Pic_S)`. -/
noncomputable def toPicHom [BraidedCategory C] [IsCommMonObj D] : SheafH1 J G S →* PicHom J M S D where
  toFun c :=
    { app T := MonoidHom.mk' (fun d ↦ QuotientGroup.mk (pairClass θ (snd S T ≫ d) (sheafH1Map (fst S T) c)))
        fun d d' ↦ by rw [MonObj.comp_mul, pairClass_mul]; rfl
      naturality {T T'} a d := by
        change (QuotientGroup.mk _ : RelPic J M S T') = QuotientGroup.mk _
        rw [sheafH1Map_pairClass, sheafH1Map_map, whiskerLeft_fst, ← Category.assoc, ← Category.assoc, whiskerLeft_snd] }
  map_one' := PicHom.ext_of_id (by
    change (QuotientGroup.mk _ : RelPic J M S D) = 1
    rw [map_one, map_one]
    rfl)
  map_mul' c c' := PicHom.ext_of_id (by
    change (QuotientGroup.mk _ : RelPic J M S D) = QuotientGroup.mk _ * QuotientGroup.mk _
    rw [map_mul, map_mul]
    rfl)

lemma toPicHom_app_id [BraidedCategory C] [IsCommMonObj D] (c : SheafH1 J G S) : (toPicHom θ c).app D (𝟙 D) =
    QuotientGroup.mk (pairClass θ (snd S D) (sheafH1Map (fst S D) c)) := by
  change QuotientGroup.mk (pairClass θ (snd S D ≫ 𝟙 D) _) = _
  rw [Category.comp_id]

end Pic

end SGA.SGA1.ExposeXI
