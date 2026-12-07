/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1FiniteFibres
import SGA.SGA1.ExposeXIII.TorsorChartCocycle

/-!
# SGA 1, Exposé XIII, 2.9: finite sets of torsors

Three ways to show that a set of torsors is finite, up to isomorphism.

* `finite_class_of_cover`: the torsors which have sections over the members of a finite étale covering, if the group has finitely many sections over the overlaps.
* `finite_class_of_pushforward`: the torsors on `V` which are trivial locally on `N`, for a map `V ⟶ N`, if there are finitely many torsors on `N` under the direct
  image of the group.
* `finite_H1_of_constantGroup`: the torsors under a constant finite group on a connected scheme which is proper over an algebraically closed field.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (ConstantGroup locConstGroup locConstConstantGroup isSheaf_locConstGroup section_eq_of_local)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Cover

variable {X : Scheme.{u}} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- Two torsors with sections over the same covering are isomorphic, if the differences of their sections over the overlaps agree. -/
lemma nonempty_iso_of_diff_eq {I : Type*} {U : I → X.Etale} (hU : X.smallEtaleTopology.CoversTop U) {P P' : Torsor X.smallEtaleTopology F}
    (e : ∀ i, P.obj.obj (op (U i))) (e' : ∀ i, P'.obj.obj (op (U i)))
    (h : ∀ i j, P.diff (P.obj.map (Scheme.Etale.fibreSnd (U i) (U j)).op (e j)) (P.obj.map (Scheme.Etale.fibreFst (U i) (U j)).op (e i)) =
      P'.diff (P'.obj.map (Scheme.Etale.fibreSnd (U i) (U j)).op (e' j)) (P'.obj.map (Scheme.Etale.fibreFst (U i) (U j)).op (e' i))) :
    Nonempty (P ≅ P') := by
  refine Torsor.nonempty_iso_of_isCohomologous P e hU e' ⟨1, fun i j T a b ↦ ?_⟩
  have key {Q : Torsor X.smallEtaleTopology F} (q : ∀ i, Q.obj.obj (op (U i))) : (Q.cocycle q).ev i j a b =
      F.map (prodHom a b).op (Q.diff (Q.obj.map (Scheme.Etale.fibreSnd (U i) (U j)).op (q j)) (Q.obj.map (Scheme.Etale.fibreFst (U i) (U j)).op (q i))) := by
    rw [Torsor.cocycle_ev, Q.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, prodHom_fst, prodHom_snd]
  have h₁ : (P.cocycle e).ev i j a b = (P'.cocycle e').ev i j a b := by rw [key e, key e', h]
  simp [h₁]

/-- The torsors which have sections over the members of a finite étale covering are finitely many, if the group has finitely many sections over the overlaps. -/
theorem finite_class_of_cover {I : Type*} [Finite I] {U : I → X.Etale} (hU : X.smallEtaleTopology.CoversTop U)
    (hfin : ∀ i j, Finite (F.obj (op (Scheme.Etale.fibreProd (U i) (U j))))) :
    {c : H1 X.smallEtaleTopology F | ∃ P : Torsor X.smallEtaleTopology F, P.class = c ∧ ∀ i, Nonempty (P.obj.obj (op (U i)))}.Finite := by
  let A := {c : H1 X.smallEtaleTopology F | ∃ P : Torsor X.smallEtaleTopology F, P.class = c ∧ ∀ i, Nonempty (P.obj.obj (op (U i)))}
  choose P hP hPU using fun c : A ↦ c.2
  let e (c : A) (i : I) : (P c).obj.obj (op (U i)) := (hPU c i).some
  let δ (c : A) (i j : I) : F.obj (op (Scheme.Etale.fibreProd (U i) (U j))) :=
    (P c).diff ((P c).obj.map (Scheme.Etale.fibreSnd (U i) (U j)).op (e c j)) ((P c).obj.map (Scheme.Etale.fibreFst (U i) (U j)).op (e c i))
  refine @Finite.of_injective A _ (@Pi.finite I _ _ fun i ↦ @Pi.finite I _ _ fun j ↦ hfin i j) δ fun c c' h ↦ ?_
  refine Subtype.ext ?_
  rw [← hP c, ← hP c', Torsor.class_eq_class_iff]
  exact nonempty_iso_of_diff_eq hU (e c) (e c') fun i j ↦ congrFun (congrFun h i) j

end Cover

section Pushforward

variable {V N : Scheme.{u}} (t : V ⟶ N) {G : V.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- The torsor `R` on `V` is trivial locally on `N`. -/
def IsTrivialAlong (R : Torsor V.smallEtaleTopology G) : Prop :=
  ∀ y : N, ∃ (W : N.Etale) (w : W.left), W.hom w = y ∧ Nonempty (R.obj.obj (op ((Scheme.Etale.pullback t).obj W)))

variable {t}

lemma IsTrivialAlong.isLocallyTrivialAlong {R : Torsor V.smallEtaleTopology G} (h : IsTrivialAlong t R) :
    R.IsLocallyTrivialAlong N.smallEtaleTopology (Scheme.Etale.pullback t) := fun T ↦ by
  refine (Scheme.mem_smallEtaleTopology_iff _ _).2 fun y ↦ ?_
  obtain ⟨W, w, hw, ⟨r⟩⟩ := h (T.hom y)
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := T.hom) w y hw
  exact ⟨Scheme.Etale.fibreProd W T, Scheme.Etale.fibreSnd W T, z,
    ⟨R.obj.map ((Scheme.Etale.pullback t).map (Scheme.Etale.fibreFst W T)).op r⟩, hz'⟩

/-- The torsors on `V` which are trivial locally on `N` are finitely many, if the torsors on `N` under the direct image of the group are finitely many. -/
theorem finite_class_of_pushforward (hfin : Finite (H1 N.smallEtaleTopology (pushforwardGroup t G))) :
    {c : H1 V.smallEtaleTopology G | ∃ R : Torsor V.smallEtaleTopology G, R.class = c ∧ IsTrivialAlong t R}.Finite := by
  let A := {c : H1 V.smallEtaleTopology G | ∃ R : Torsor V.smallEtaleTopology G, R.class = c ∧ IsTrivialAlong t R}
  choose R hR hRt using fun c : A ↦ c.2
  let ι : (Scheme.Etale.pullback t).op ⋙ G ≅ pushforwardGroup t G := Iso.refl _
  let Q (c : A) : Torsor N.smallEtaleTopology (pushforwardGroup t G) := (R c).pushforward (Scheme.Etale.pullback t) ι (hRt c).isLocallyTrivialAlong
  refine Finite.of_injective (fun c : A ↦ (Q c).class) fun c c' h ↦ ?_
  obtain ⟨φ⟩ := (Torsor.class_eq_class_iff _ _).1 h
  refine Subtype.ext ?_
  rw [← hR c, ← hR c', Torsor.class_eq_class_iff]
  choose W w hw r using hRt c
  let e (y : N) : (R c).obj.obj (op ((Scheme.Etale.pullback t).obj (W y))) := (r y).some
  let e' (y : N) : (R c').obj.obj (op ((Scheme.Etale.pullback t).obj (W y))) := φ.hom.hom.app (op (W y)) (e y)
  have hW : V.smallEtaleTopology.CoversTop fun y ↦ (Scheme.Etale.pullback t).obj (W y) := by
    refine Scheme.coversTop_etalePullback ((GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Scheme.Etale.isTerminalTop N) _).2
      ((Scheme.mem_smallEtaleTopology_iff _ _).2 fun y ↦ ?_)) t
    have h₁ : ((Scheme.Etale.isTerminalTop N).from (W y)).left = (W y).hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop N).from (W y)))
    exact ⟨W y, (Scheme.Etale.isTerminalTop N).from (W y), w y, ⟨y, ⟨𝟙 _⟩⟩, (congr($h₁ (w y))).trans (hw y)⟩
  refine nonempty_iso_of_diff_eq hW e e' fun y z ↦ ?_
  -- the difference over the inverse image of the overlap
  let O := Scheme.Etale.fibreProd (W y) (W z)
  let p₁ : O ⟶ W y := Scheme.Etale.fibreFst _ _
  let p₂ : O ⟶ W z := Scheme.Etale.fibreSnd _ _
  let Vy := (Scheme.Etale.pullback t).obj (W y)
  let Vz := (Scheme.Etale.pullback t).obj (W z)
  let k₁ : (Scheme.Etale.fibreProd Vy Vz).left ⟶ (W y).left := (Scheme.Etale.fibreFst Vy Vz).left ≫ pullback.fst (W y).hom t
  let k₂ : (Scheme.Etale.fibreProd Vy Vz).left ⟶ (W z).left := (Scheme.Etale.fibreSnd Vy Vz).left ≫ pullback.fst (W z).hom t
  have hk₁ : k₁ ≫ (W y).hom = (Scheme.Etale.fibreProd Vy Vz).hom ≫ t := Scheme.Etale.comp_hom_eq (Scheme.Etale.fibreFst Vy Vz) pullback.condition
  have hk₂ : k₂ ≫ (W z).hom = (Scheme.Etale.fibreProd Vy Vz).hom ≫ t := Scheme.Etale.comp_hom_eq (Scheme.Etale.fibreSnd Vy Vz) pullback.condition
  let l := Scheme.Etale.overProdLift k₁ hk₁ k₂ hk₂
  have hl : l ≫ O.hom = (Scheme.Etale.fibreProd Vy Vz).hom ≫ t := Scheme.Etale.overProdLift_hom k₁ hk₁ k₂ hk₂
  let μ : Scheme.Etale.fibreProd Vy Vz ⟶ (Scheme.Etale.pullback t).obj O := Scheme.Etale.toPullback l hl
  have hμ₁ : μ ≫ (Scheme.Etale.pullback t).map p₁ = Scheme.Etale.fibreFst Vy Vz := Scheme.Etale.toPullback_hom_ext (by
    refine (Category.assoc _ _ _).trans ((congrArg (μ.left ≫ ·) (Scheme.Etale.pullback_map_left_fst t p₁)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₁.left) (Scheme.Etale.toPullback_left_fst l hl)).trans ?_)
    exact Scheme.Etale.overProdLift_fst k₁ hk₁ k₂ hk₂)
  have hμ₂ : μ ≫ (Scheme.Etale.pullback t).map p₂ = Scheme.Etale.fibreSnd Vy Vz := Scheme.Etale.toPullback_hom_ext (by
    refine (Category.assoc _ _ _).trans ((congrArg (μ.left ≫ ·) (Scheme.Etale.pullback_map_left_fst t p₂)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₂.left) (Scheme.Etale.toPullback_left_fst l hl)).trans ?_)
    exact Scheme.Etale.overProdLift_snd k₁ hk₁ k₂ hk₂)
  have key (c₀ : A) (a : ∀ y, (R c₀).obj.obj (op ((Scheme.Etale.pullback t).obj (W y)))) :
      (R c₀).diff ((R c₀).obj.map (Scheme.Etale.fibreSnd Vy Vz).op (a z)) ((R c₀).obj.map (Scheme.Etale.fibreFst Vy Vz).op (a y)) =
        G.map μ.op ((Q c₀).diff ((Q c₀).obj.map p₂.op (a z)) ((Q c₀).obj.map p₁.op (a y))) := by
    have h₁ : (Q c₀).diff ((Q c₀).obj.map p₂.op (a z)) ((Q c₀).obj.map p₁.op (a y)) =
        (R c₀).diff ((R c₀).obj.map ((Scheme.Etale.pullback t).map p₂).op (a z)) ((R c₀).obj.map ((Scheme.Etale.pullback t).map p₁).op (a y)) :=
      Torsor.pushforward_diff _ _
    rw [h₁]
    refine Eq.trans ?_ ((R c₀).map_diff μ.op _ _).symm
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hμ₁, hμ₂]
  refine (key c e).trans (Eq.trans ?_ (key c' e').symm)
  refine congrArg (G.map μ.op) ?_
  have h₂ (a : O ⟶ W y) : (Q c').obj.map a.op (e' y) = φ.hom.hom.app (op O) ((Q c).obj.map a.op (e y)) := (NatTrans.naturality_apply φ.hom.hom a.op (e y)).symm
  have h₃ (a : O ⟶ W z) : (Q c').obj.map a.op (e' z) = φ.hom.hom.app (op O) ((Q c).obj.map a.op (e z)) := (NatTrans.naturality_apply φ.hom.hom a.op (e z)).symm
  rw [h₂, h₃]
  exact (Torsor.diff_hom_app (P := Q c) φ.hom _ _).symm

end Pushforward

section Constant

variable {X : Scheme.{u}} {K K' : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {C : Type u} [Group C] (γ : ConstantGroup K C) (γ' : ConstantGroup K' C)
  (hK : Presieve.IsSheaf X.smallEtaleTopology (K ⋙ forget GrpCat)) (hK' : Presieve.IsSheaf X.smallEtaleTopology (K' ⋙ forget GrpCat))

/-- Two sections of two constant sheaves of groups have the same values. -/
def SameValues {U : X.Etale} (k : K.obj (op U)) (k' : K'.obj (op U)) : Prop :=
  ∀ y : U.left, ∃ (V : X.Etale) (a : V ⟶ U) (c : C), y ∈ Set.range a.left ∧ K.map a.op k = γ.γ V c ∧ K'.map a.op k' = γ'.γ V c

variable {γ γ'}

lemma SameValues.symm {U : X.Etale} {k : K.obj (op U)} {k' : K'.obj (op U)} (h : SameValues γ γ' k k') : SameValues γ' γ k' k := fun y ↦ by
  obtain ⟨V, a, c, hy, h₁, h₂⟩ := h y
  exact ⟨V, a, c, hy, h₂, h₁⟩

lemma SameValues.map {U W : X.Etale} {k : K.obj (op U)} {k' : K'.obj (op U)} (h : SameValues γ γ' k k') (b : W ⟶ U) :
    SameValues γ γ' (K.map b.op k) (K'.map b.op k') := fun y ↦ by
  obtain ⟨V, a, c, ⟨v, hv⟩, h₁, h₂⟩ := h (b.left y)
  obtain ⟨z, -, hz⟩ := Scheme.Etale.exists_over_point (a := a) (b := b) v y hv
  have hc := Scheme.Etale.over_condition a b
  refine ⟨_, Scheme.Etale.overSnd a b, c, ⟨z, hz⟩, ?_, ?_⟩
  · rw [← Functor.map_comp_apply, ← op_comp, ← hc, op_comp, Functor.map_comp_apply, h₁, γ.map_γ]
  · rw [← Functor.map_comp_apply, ← op_comp, ← hc, op_comp, Functor.map_comp_apply, h₂, γ'.map_γ]

lemma SameValues.mul {U : X.Etale} {k l : K.obj (op U)} {k' l' : K'.obj (op U)} (h : SameValues γ γ' k k') (h' : SameValues γ γ' l l') :
    SameValues γ γ' (k * l) (k' * l') := fun y ↦ by
  obtain ⟨V, a, c, ⟨v, hv⟩, h₁, h₂⟩ := h y
  obtain ⟨V', a', c', ⟨v', hv'⟩, h₁', h₂'⟩ := (h'.map a) v
  refine ⟨V', a' ≫ a, c * c', ⟨v', (Scheme.Hom.comp_apply a'.left a.left v').trans ((congrArg a.left hv').trans hv)⟩, ?_, ?_⟩
  · rw [map_mul, map_mul, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₁, h₁', γ.map_γ]
  · rw [map_mul, map_mul, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₂, h₂', γ'.map_γ]

include hK' in
lemma SameValues.unique {U : X.Etale} {k : K.obj (op U)} {k' l' : K'.obj (op U)} (h : SameValues γ γ' k k') (h' : SameValues γ γ' k l') : k' = l' := by
  refine section_eq_of_local (PresheafOfGroups.toSheaf K' hK') fun y ↦ ?_
  obtain ⟨V, a, c, ⟨v, hv⟩, h₁, h₂⟩ := h y
  obtain ⟨V', a', c', ⟨v', hv'⟩, h₁', h₂'⟩ := (h'.map a) v
  have hc : c = c' := γ.γ_injective V' v' (by rw [← h₁', h₁, γ.map_γ])
  refine ⟨V', a' ≫ a, v', (Scheme.Hom.comp_apply a'.left a.left v').trans ((congrArg a.left hv').trans hv), ?_⟩
  change K'.map (a' ≫ a).op k' = K'.map (a' ≫ a).op l'
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₂, h₂', γ'.map_γ, hc]

include hK' in
lemma exists_sameValues {U : X.Etale} (k : K.obj (op U)) : ∃ k' : K'.obj (op U), SameValues γ γ' k k' := by
  let S := PresheafOfGroups.toSheaf K' hK'
  choose V a c hy h₁ using γ.exists_local U k
  choose v hv using hy
  obtain ⟨k', hk', -⟩ := Scheme.existsUnique_section_of_cover S U V a (fun y ↦ ⟨y, v y, hv y⟩) (fun y ↦ γ'.γ (V y) (c y)) fun y z Z p q hpq ↦ by
    change K'.map p.op (γ'.γ (V y) (c y)) = K'.map q.op (γ'.γ (V z) (c z))
    rw [γ'.map_γ, γ'.map_γ]
    rcases isEmpty_or_nonempty Z.left with hZ | ⟨⟨w⟩⟩
    · exact (Scheme.subsingleton_obj_of_isEmpty S (Z := Z)).elim _ _
    · refine congrArg _ (γ.γ_injective Z w ?_)
      rw [← γ.map_γ p, ← γ.map_γ q, ← h₁, ← h₁, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hpq]
  exact ⟨k', fun y ↦ ⟨V y, a y, c y, ⟨v y, hv y⟩, h₁ y, hk' y⟩⟩

variable (γ γ')

/-- The map between two constant sheaves with the same group of values. -/
def constantGroupHom : K ⟶ K' where
  app U := GrpCat.ofHom (MonoidHom.mk' (fun k ↦ (exists_sameValues (γ := γ) (γ' := γ') hK' (U := U.unop) k).choose) fun k l ↦
    SameValues.unique hK' (exists_sameValues (γ := γ) (γ' := γ') hK' (U := U.unop) (k * l)).choose_spec
      ((exists_sameValues hK' (U := U.unop) k).choose_spec.mul (exists_sameValues hK' (U := U.unop) l).choose_spec))
  naturality U V b := by
    refine ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    exact SameValues.unique hK' (exists_sameValues (γ := γ) (γ' := γ') hK' (U := V.unop) (K.map b k)).choose_spec
      ((exists_sameValues hK' (U := U.unop) k).choose_spec.map b.unop)

lemma sameValues_constantGroupHom {U : X.Etale} (k : K.obj (op U)) : SameValues γ γ' k ((constantGroupHom γ γ' hK').app (op U) k) :=
  (exists_sameValues (γ := γ) (γ' := γ') hK' (U := U) k).choose_spec

/-- Two constant sheaves with the same group of values are isomorphic. -/
def constantGroupIso : K ≅ K' where
  hom := constantGroupHom γ γ' hK'
  inv := constantGroupHom γ' γ hK
  hom_inv_id := by
    ext U k
    exact SameValues.unique (γ := γ') (γ' := γ) hK (sameValues_constantGroupHom γ' γ hK (U := U.unop) _) (sameValues_constantGroupHom γ γ' hK' (U := U.unop) k).symm
  inv_hom_id := by
    ext U k
    exact SameValues.unique (γ := γ) (γ' := γ') hK' (sameValues_constantGroupHom γ γ' hK' (U := U.unop) _) (sameValues_constantGroupHom γ' γ hK (U := U.unop) k).symm

/-- The torsors under isomorphic groups: if there are finitely many for one group, there are finitely many for the other. -/
lemma finite_H1_of_iso {G G' : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (i : G ≅ G') (h : Finite (H1 X.smallEtaleTopology G)) : Finite (H1 X.smallEtaleTopology G') := by
  choose P hP using fun c : H1 X.smallEtaleTopology G' ↦ H1.mk_surjective c
  refine Finite.of_injective (fun c ↦ ((P c).ofGroupHom i.hom).class) fun c c' hc ↦ ?_
  obtain ⟨φ⟩ := (Torsor.class_eq_class_iff _ _).1 hc
  rw [← hP c, ← hP c']
  refine (Torsor.class_eq_class_iff _ _).2 ⟨asIso (⟨φ.hom.hom, fun U g x ↦ ?_⟩ : P c ⟶ P c')⟩
  have h₁ : i.hom.app U (i.inv.app U g) = g := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
    rfl
  have h₂ : φ.hom.hom.app U (i.hom.app U (i.inv.app U g) • x) =
      (show (P c').obj.obj U from i.hom.app U (i.inv.app U g) • (show (P c').obj.obj U from φ.hom.hom.app U x)) := φ.hom.map_smul U (i.inv.app U g) x
  rw [h₁] at h₂
  exact h₂

include γ hK in
/-- **X.2.9** for torsors: there are finitely many torsors under a constant sheaf of finite groups, on a connected scheme which is proper over an algebraically closed
field. -/
theorem finite_H1_of_constantGroup [Finite C] [ConnectedSpace X] {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [IsProper f] :
    Finite (H1 X.smallEtaleTopology K) := by
  obtain ⟨y⟩ : Nonempty X := ConnectedSpace.toNonempty
  let a := ExposeV.geometricPointAt X y
  have hfg := ExposeX.isTopologicallyFG_etaleFundamentalGroup_universe k f _ a
  exact finite_H1_of_iso (constantGroupIso (locConstConstantGroup X C) γ (isSheaf_locConstGroup X C) hK) (finite_H1_of_isTopologicallyFG a hfg C)

end Constant

end SGA.SGA1.ExposeXIII
