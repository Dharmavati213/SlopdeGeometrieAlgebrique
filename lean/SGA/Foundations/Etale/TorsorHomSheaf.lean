/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorPullback
import SGA.Foundations.Etale.TorsorPushforward

/-!
# The sheaf of morphisms between two torsors

For two torsors `P`, `Q` under a presheaf of groups `G` on a site `(C, J)`, the morphisms of torsors
`P|T ⟶ Q|T` form a sheaf of sets `Torsor.homSheaf P Q` (values shrunk to the universe of `G`, given
that they are small; this is automatic on the small étale site of a scheme). It is a torsor under
the twisted group `^P G`; SGA 1 XIII writes it `Hom_F(P, Q)`, or `Q ∧ P°`.

* `Torsor.exists_section_map_homSheaf`: let `L` be a functor between categories of sheaves of sets
  which preserves finite limits and epimorphisms (an inverse image). A morphism
  `L(P)|U ⟶ L(Q)|U` of torsors under `L(G)` gives a section over `U` of `L(Hom(P, Q))`.
* `Torsor.homPushforwardIso`: `u_* Hom(R, R') ≅ Hom(u_* R, u_* R')` for torsors locally trivial
  along `u`.
* `Torsor.twistSheafIsoHomSheaf`, `Torsor.homSheafIsoOfIso`: `^P G ≅ Hom(P, P)` as sheaves of sets,
  and `Hom(P, Q)` depends only on the isomorphism classes of `P` and `Q`.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 1.4, 2.3][giraud1971]
* SGA 1 XIII 1.3.1
-/

universe w v u v' u'

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory

-- See the comment in `SGA.Foundations.Etale.TorsorPullback`.
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
  (P Q : Torsor J G)

/-- The restriction to `T'` of a morphism `P|T ⟶ Q|T` of torsors. -/
def homRestrict {T T' : C} (f : T' ⟶ T) (φ : P.over T ⟶ Q.over T) : P.over T' ⟶ Q.over T' :=
  (overMapFunctor J G f).map φ

variable {P Q}

lemma homRestrict_hom_app {T T' : C} (f : T' ⟶ T) (φ : P.over T ⟶ Q.over T) (Y : Over T')
    (x : P.obj.obj (op Y.left)) :
    (homRestrict P Q f φ).hom.app (op Y) x = φ.hom.app (op ((Over.map f).obj Y)) x :=
  rfl

/-- Naturality of the components of a morphism `P|T ⟶ Q|T`. -/
lemma over_hom_app_naturality {T : C} (φ : P.over T ⟶ Q.over T) {Y Y' : Over T} (a : Y' ⟶ Y)
    (x : P.obj.obj (op Y.left)) :
    φ.hom.app (op Y') (P.obj.map a.left.op x) = Q.obj.map a.left.op (φ.hom.app (op Y) x) :=
  NatTrans.naturality_apply φ.hom a.op x

/-- The value at `p ∈ P(T)` of a morphism `P|T ⟶ Q|T`. -/
def homEvalAt {T : C} (φ : P.over T ⟶ Q.over T) (p : P.obj.obj (op T)) : Q.obj.obj (op T) :=
  φ.hom.app (op (Over.mk (𝟙 T))) p

lemma over_hom_app_eq_homEvalAt {T : C} (φ : P.over T ⟶ Q.over T) (p : P.obj.obj (op T))
    (Y : Over T) (x : P.obj.obj (op Y.left)) :
    φ.hom.app (op Y) x =
      P.diff (P.obj.map Y.hom.op p) x • Q.obj.map Y.hom.op (homEvalAt φ p) := by
  have e₁ : φ.hom.app (op Y) (P.obj.map Y.hom.op p) = Q.obj.map Y.hom.op (homEvalAt φ p) :=
    over_hom_app_naturality φ (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 T)) p
  rw [← e₁]
  refine Eq.trans ?_ (Torsor.hom_map_smul φ (U := op Y) _ _)
  exact congr_arg _ (P.diff_smul _ _).symm

lemma over_hom_ext {T : C} {φ ψ : P.over T ⟶ Q.over T} (p : P.obj.obj (op T))
    (h : homEvalAt φ p = homEvalAt ψ p) : φ = ψ := by
  apply Torsor.hom_ext
  apply NatTrans.ext
  funext Y
  ext x
  refine (over_hom_app_eq_homEvalAt φ p Y.unop x).trans ?_
  rw [h]
  exact (over_hom_app_eq_homEvalAt ψ p Y.unop x).symm

/-- The morphism `P|T ⟶ Q|T` which sends `p` to `q`. -/
noncomputable def homOfSections {T : C} (p : P.obj.obj (op T)) (q : Q.obj.obj (op T)) :
    P.over T ⟶ Q.over T where
  hom :=
    { app Y := ↾fun x ↦ P.diff (P.obj.map Y.unop.hom.op p) x • Q.obj.map Y.unop.hom.op q
      naturality Y Y' a := by
        ext (x : P.obj.obj (op Y.unop.left))
        change P.diff (P.obj.map Y'.unop.hom.op p) (P.obj.map a.unop.left.op x) •
            Q.obj.map Y'.unop.hom.op q =
          Q.obj.map a.unop.left.op (P.diff (P.obj.map Y.unop.hom.op p) x •
            Q.obj.map Y.unop.hom.op q)
        have hw : a.unop.left ≫ Y.unop.hom = Y'.unop.hom := Over.w a.unop
        have e₁ : P.obj.map a.unop.left.op (P.obj.map Y.unop.hom.op p) =
            P.obj.map Y'.unop.hom.op p := by
          rw [← Functor.map_comp_apply, ← op_comp, hw]
        have e₂ : Q.obj.map a.unop.left.op (Q.obj.map Y.unop.hom.op q) =
            Q.obj.map Y'.unop.hom.op q := by
          rw [← Functor.map_comp_apply, ← op_comp, hw]
        rw [Q.map_smul', P.map_diff, e₁, e₂] }
  map_smul Y g' x := by
    change P.diff (P.obj.map Y.unop.hom.op p) ((show G.obj (op Y.unop.left) from g') •
        (show P.obj.obj (op Y.unop.left) from x)) • Q.obj.map Y.unop.hom.op q =
      (show G.obj (op Y.unop.left) from g') • (P.diff (P.obj.map Y.unop.hom.op p)
        (show P.obj.obj (op Y.unop.left) from x) • Q.obj.map Y.unop.hom.op q)
    rw [diff_smul_right, ← smul_smul]

@[simp]
lemma homEvalAt_homOfSections {T : C} (p : P.obj.obj (op T)) (q : Q.obj.obj (op T)) :
    homEvalAt (homOfSections p q) p = q := by
  change P.diff (P.obj.map (𝟙 T).op p) p • Q.obj.map (𝟙 T).op q = q
  simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, diff_self,
    _root_.one_smul]

lemma homEvalAt_bijective {T : C} (p : P.obj.obj (op T)) :
    Function.Bijective fun φ : P.over T ⟶ Q.over T ↦ homEvalAt φ p :=
  ⟨fun _ _ h ↦ over_hom_ext p h, fun q ↦ ⟨homOfSections p q, homEvalAt_homOfSections p q⟩⟩

lemma homEvalAt_smul {T : C} (φ : P.over T ⟶ Q.over T) (g : G.obj (op T)) (p : P.obj.obj (op T)) :
    homEvalAt φ (g • p) = g • homEvalAt φ p :=
  φ.map_smul (op (Over.mk (𝟙 T))) g p

lemma homEvalAt_homRestrict {T T' : C} (f : T' ⟶ T) (φ : P.over T ⟶ Q.over T)
    (p : P.obj.obj (op T)) :
    homEvalAt (homRestrict P Q f φ) (P.obj.map f.op p) = Q.obj.map f.op (homEvalAt φ p) := by
  have h := over_hom_app_naturality φ (Over.homMk f : (Over.map f).obj (Over.mk (𝟙 T')) ⟶
    Over.mk (𝟙 T)) p
  exact h

lemma homOfSections_smul {T : C} (g : G.obj (op T)) (p : P.obj.obj (op T))
    (q : Q.obj.obj (op T)) : homOfSections (g • p) (g • q) = homOfSections p q := by
  apply over_hom_ext p
  have h := homEvalAt_smul (homOfSections (g • p) (g • q)) g p
  rw [homEvalAt_homOfSections] at h
  rw [homEvalAt_homOfSections]
  exact (MulAction.injective g h).symm

lemma homRestrict_homOfSections {T T' : C} (f : T' ⟶ T) (p : P.obj.obj (op T))
    (q : Q.obj.obj (op T)) :
    homRestrict P Q f (homOfSections p q) =
      homOfSections (P.obj.map f.op p) (Q.obj.map f.op q) := by
  apply over_hom_ext (P.obj.map f.op p)
  rw [homEvalAt_homRestrict, homEvalAt_homOfSections, homEvalAt_homOfSections]

variable (P Q) in
/-- The large presheaf of morphisms of torsors `T ↦ Hom(P|T, Q|T)`. -/
def homLargePresheaf : Cᵒᵖ ⥤ Type (max u v w) where
  obj T := P.over T.unop ⟶ Q.over T.unop
  map f := ↾homRestrict P Q f.unop
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ Torsor.hom_ext (NatTrans.ext (funext fun Y ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    have h := over_hom_app_naturality φ (Over.homMk (𝟙 _) : (Over.map (𝟙 T.unop)).obj Y.unop ⟶
      Y.unop) x
    have e₁ : P.obj.map (𝟙 Y.unop.left).op x = x := Functor.map_id_apply P.obj _ x
    have e₂ (z : Q.obj.obj (op Y.unop.left)) : Q.obj.map (𝟙 Y.unop.left).op z = z :=
      Functor.map_id_apply Q.obj _ z
    refine Eq.trans ?_ (h.trans (e₂ _))
    exact congr_arg (φ.hom.app (op ((Over.map (𝟙 T.unop)).obj Y.unop))) e₁.symm
  map_comp {T T' T''} f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ Torsor.hom_ext (NatTrans.ext (funext fun Y ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    have h := over_hom_app_naturality φ (Over.homMk (𝟙 _) :
      (Over.map (g.unop ≫ f.unop)).obj Y.unop ⟶
        (Over.map f.unop).obj ((Over.map g.unop).obj Y.unop)) x
    have e₁ : P.obj.map (𝟙 Y.unop.left).op x = x := Functor.map_id_apply P.obj _ x
    have e₂ (z : Q.obj.obj (op Y.unop.left)) : Q.obj.map (𝟙 Y.unop.left).op z = z :=
      Functor.map_id_apply Q.obj _ z
    refine Eq.trans ?_ (h.trans (e₂ _))
    exact congr_arg (φ.hom.app (op ((Over.map (g.unop ≫ f.unop)).obj Y.unop))) e₁.symm

/-- Descent of morphisms: `T ↦ Hom(P|T, Q|T)` is a sheaf. -/
lemma isSheaf_homLargePresheaf : Presieve.IsSheaf J (homLargePresheaf P Q) :=
  Presieve.isSheaf_of_nat_equiv (P₁ := (homSubfunctor P Q).toFunctor)
    (fun T ↦ (homEquiv P Q T).symm) (fun _ _ _ _ ↦ rfl) (isSheaf_homSubfunctor P Q)

section Small

variable (P Q) [∀ T : C, Small.{w} (P.over T ⟶ Q.over T)]

/-- The identification of the shrunk set of morphisms with the set of morphisms. -/
noncomputable abbrev homShrink (T : C) : (P.over T ⟶ Q.over T) ≃
    Shrink.{w} (P.over T ⟶ Q.over T) :=
  equivShrink.{w} _

/-- The presheaf of morphisms of torsors `T ↦ Hom(P|T, Q|T)`, shrunk to the universe of `G`. -/
noncomputable def homPresheaf : Cᵒᵖ ⥤ Type w where
  obj T := Shrink.{w} (P.over T.unop ⟶ Q.over T.unop)
  map {T T'} f := ↾fun φ ↦ homShrink P Q T'.unop
    (homRestrict P Q f.unop ((homShrink P Q T.unop).symm φ))
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    have h : homRestrict P Q (𝟙 T.unop) ((homShrink P Q T.unop).symm φ) =
        (homShrink P Q T.unop).symm φ :=
      Functor.map_id_apply (homLargePresheaf P Q) T ((homShrink P Q T.unop).symm φ)
    change homShrink P Q T.unop (homRestrict P Q (𝟙 T.unop) ((homShrink P Q T.unop).symm φ)) = φ
    rw [h, Equiv.apply_symm_apply]
  map_comp {T T' T''} f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    have h : homRestrict P Q (g.unop ≫ f.unop) ((homShrink P Q T.unop).symm φ) =
        homRestrict P Q g.unop (homRestrict P Q f.unop ((homShrink P Q T.unop).symm φ)) :=
      Functor.map_comp_apply (homLargePresheaf P Q) f g ((homShrink P Q T.unop).symm φ)
    change homShrink P Q T''.unop (homRestrict P Q (g.unop ≫ f.unop)
        ((homShrink P Q T.unop).symm φ)) =
      homShrink P Q T''.unop (homRestrict P Q g.unop ((homShrink P Q T'.unop).symm
        (homShrink P Q T'.unop (homRestrict P Q f.unop ((homShrink P Q T.unop).symm φ)))))
    rw [h, Equiv.symm_apply_apply]

lemma homPresheaf_map {T T' : C} (f : T' ⟶ T) (φ : P.over T ⟶ Q.over T) :
    (homPresheaf P Q).map f.op (homShrink P Q T φ) =
      homShrink P Q T' (homRestrict P Q f φ) := by
  change homShrink P Q T' (homRestrict P Q f ((homShrink P Q T).symm (homShrink P Q T φ))) = _
  rw [Equiv.symm_apply_apply]

lemma isSheaf_homPresheaf : Presieve.IsSheaf J (homPresheaf P Q) :=
  Presieve.isSheaf_of_nat_equiv (P₁ := homLargePresheaf P Q) (homShrink P Q)
    (fun _ _ f φ ↦ (homPresheaf_map P Q f φ).symm) isSheaf_homLargePresheaf

/-- The sheaf of sets `Hom(P, Q)`: its sections over `T` are the morphisms of torsors
`P|T ⟶ Q|T`. -/
noncomputable def homSheaf : Sheaf J (Type w) :=
  ⟨homPresheaf P Q, (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_homPresheaf P Q)⟩

/-- The sections of `Hom(P, Q)` over `T` are the morphisms `P|T ⟶ Q|T`. -/
noncomputable def homSheafEquiv (T : C) :
    (homSheaf P Q).obj.obj (op T) ≃ (P.over T ⟶ Q.over T) :=
  (homShrink P Q T).symm

/-- The morphism `P × Q ⟶ Hom(P, Q)` which sends `(p, q)` to the morphism with `p ↦ q`. -/
noncomputable def toHomSheaf : P.toSheaf ⊗ Q.toSheaf ⟶ homSheaf P Q :=
  ObjectProperty.homMk
    { app U := ↾fun x : P.obj.obj U × Q.obj.obj U ↦
        homShrink P Q U.unop (homOfSections x.1 x.2)
      naturality U V f := by
        ext ⟨p, q⟩
        exact (congr_arg (homShrink P Q V.unop) (homRestrict_homOfSections f.unop p q).symm).trans
          (homPresheaf_map P Q f.unop (homOfSections p q)).symm }

/-- The diagonal action `(g, p, q) ↦ (g p, g q)`. -/
noncomputable def diagAction (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) :
    PresheafOfGroups.toSheaf G hG ⊗ (P.toSheaf ⊗ Q.toSheaf) ⟶ P.toSheaf ⊗ Q.toSheaf :=
  ObjectProperty.homMk
    { app U := ↾fun x : G.obj U × P.obj.obj U × Q.obj.obj U ↦
        ((x.1 • x.2.1, x.1 • x.2.2) : P.obj.obj U × Q.obj.obj U)
      naturality U V f := by
        ext ⟨g, p, q⟩
        exact _root_.Prod.ext (P.map_smul' f g p).symm (Q.map_smul' f g q).symm }

lemma diagAction_toHomSheaf (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) :
    diagAction P Q hG ≫ toHomSheaf P Q =
      snd (PresheafOfGroups.toSheaf G hG) _ ≫ toHomSheaf P Q := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  refine ConcreteCategory.hom_ext _ _ fun ⟨g, p, q⟩ ↦ ?_
  exact congr_arg (homShrink P Q U.unop) (homOfSections_smul g p q)

/-- The evaluation `Hom(P, Q) × P ⟶ Q`. -/
noncomputable def evalHomSheaf : homSheaf P Q ⊗ P.toSheaf ⟶ Q.toSheaf :=
  ObjectProperty.homMk
    { app U := ↾fun x : Shrink.{w} (P.over U.unop ⟶ Q.over U.unop) × P.obj.obj U ↦
        homEvalAt ((homShrink P Q U.unop).symm x.1) x.2
      naturality U V f := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨φ, p⟩ ↦ ?_
        obtain ⟨φ, rfl⟩ := (homShrink P Q U.unop).surjective φ
        have h := homPresheaf_map P Q f.unop φ
        change homEvalAt ((homShrink P Q V.unop).symm ((homPresheaf P Q).map f.unop.op
            (homShrink P Q U.unop φ))) (P.obj.map f p) =
          Q.obj.map f (homEvalAt ((homShrink P Q U.unop).symm (homShrink P Q U.unop φ)) p)
        rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact homEvalAt_homRestrict f.unop φ p }

lemma evalHomSheaf_smul (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) :
    (homSheaf P Q ◁ (P.action hG).smul) ≫ evalHomSheaf P Q =
      lift (snd (homSheaf P Q) (PresheafOfGroups.toSheaf G hG ⊗ P.toSheaf) ≫ fst _ _)
        ((homSheaf P Q ◁ snd _ _) ≫ evalHomSheaf P Q) ≫ (Q.action hG).smul := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  refine ConcreteCategory.hom_ext _ _ fun ⟨φ, g, p⟩ ↦ ?_
  exact homEvalAt_smul ((homShrink P Q U.unop).symm φ) g p

lemma toHomSheaf_hom_app {T : C} (p : P.obj.obj (op T)) (q : Q.obj.obj (op T)) :
    (toHomSheaf P Q).hom.app (op T) (show (P.toSheaf ⊗ Q.toSheaf).obj.obj (op T) from (p, q)) =
      homShrink P Q T (homOfSections p q) :=
  rfl

end Small

section Map

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (L : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteLimits L]
  [L.PreservesEpimorphisms] [HasSheafify J (Type w)] [HasSheafify K (Type w)]
  (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))

omit [L.PreservesEpimorphisms] [HasSheafify J (Type w)] [HasSheafify K (Type w)] in
/-- An element of `L(A × B)` is determined by its projections. -/
lemma map_prod_ext {A B : Sheaf J (Type w)} {V : Dᵒᵖ} {z z' : (L.obj (A ⊗ B)).obj.obj V}
    (h₁ : (L.map (fst A B)).hom.app V z = (L.map (fst A B)).hom.app V z')
    (h₂ : (L.map (snd A B)).hom.app V z = (L.map (snd A B)).hom.app V z') : z = z' := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let m := Functor.LaxMonoidal.μ L A B
  obtain ⟨⟨a, b⟩, rfl⟩ := (bijective_hom_app_of_isIso m V).2 z
  obtain ⟨⟨a', b'⟩, rfl⟩ := (bijective_hom_app_of_isIso m V).2 z'
  have e₁ : m ≫ L.map (fst A B) = fst _ _ := Functor.Monoidal.μ_fst L A B
  have e₂ : m ≫ L.map (snd A B) = snd _ _ := Functor.Monoidal.μ_snd L A B
  have k₁ (c : (L.obj A ⊗ L.obj B).obj.obj V) : (L.map (fst A B)).hom.app V (m.hom.app V c) =
      (fst (L.obj A) (L.obj B)).hom.app V c := Sheaf.hom_app_congr _ e₁ V c
  have k₂ (c : (L.obj A ⊗ L.obj B).obj.obj V) : (L.map (snd A B)).hom.app V (m.hom.app V c) =
      (snd (L.obj A) (L.obj B)).hom.app V c := Sheaf.hom_app_congr _ e₂ V c
  have h₁' : a = a' := (k₁ (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))).symm.trans
    (h₁.trans (k₁ (show (L.obj A ⊗ L.obj B).obj.obj V from (a', b'))))
  have h₂' : b = b' := (k₂ (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))).symm.trans
    (h₂.trans (k₂ (show (L.obj A ⊗ L.obj B).obj.obj V from (a', b'))))
  rw [h₁', h₂']

variable (P Q) [∀ T : C, Small.{w} (P.over T ⟶ Q.over T)]

/-- Let `L` be a functor between categories of sheaves of sets which preserves finite limits and
epimorphisms. A morphism `L(P)|U ⟶ L(Q)|U` of torsors under `L(G)` gives a section over `U` of
`L(Hom(P, Q))`. -/
theorem exists_section_map_homSheaf {U : D}
    (φ : (map L hG P).over U ⟶ (map L hG Q).over U) :
    Nonempty ((L.obj (homSheaf P Q)).obj.obj (op U)) := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let Γ := PresheafOfGroups.toSheaf G hG
  let m {A B : Sheaf J (Type w)} {V : Dᵒᵖ} (a : (L.obj A).obj.obj V) (b : (L.obj B).obj.obj V) :
      (L.obj (A ⊗ B)).obj.obj V := (Functor.LaxMonoidal.μ L A B).hom.app V
        (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))
  have hm₁ {A B : Sheaf J (Type w)} {V : Dᵒᵖ} (a : (L.obj A).obj.obj V)
      (b : (L.obj B).obj.obj V) : (L.map (fst A B)).hom.app V (m a b) = a :=
    Sheaf.hom_app_congr _ (Functor.Monoidal.μ_fst L A B) V
      (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))
  have hm₂ {A B : Sheaf J (Type w)} {V : Dᵒᵖ} (a : (L.obj A).obj.obj V)
      (b : (L.obj B).obj.obj V) : (L.map (snd A B)).hom.app V (m a b) = b :=
    Sheaf.hom_app_congr _ (Functor.Monoidal.μ_snd L A B) V
      (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))
  have hcomp {A B E : Sheaf J (Type w)} (α : A ⟶ B) (β : B ⟶ E) {V : Dᵒᵖ}
      (a : (L.obj A).obj.obj V) : (L.map β).hom.app V ((L.map α).hom.app V a) =
        (L.map (α ≫ β)).hom.app V a :=
    (Sheaf.hom_app_congr _ (L.map_comp α β) V a).symm
  -- the section `(x, y) ↦ (p ↦ q)` of `L(Hom(P, Q))`
  let t : ∀ V : Dᵒᵖ, (map L hG P).obj.obj V → (map L hG Q).obj.obj V →
      (L.obj (homSheaf P Q)).obj.obj V := fun V x y ↦
    (L.map (toHomSheaf P Q)).hom.app V (m x y)
  have hτ : ∀ (V : Dᵒᵖ) (g : (PresheafOfGroups.map L G hG).obj V)
      (x : (map L hG P).obj.obj V) (y : (map L hG Q).obj.obj V),
      t V (g • x) (g • y) = t V x y := by
    intro V g x y
    let g' : (L.obj Γ).obj.obj V := g
    let x' : (L.obj P.toSheaf).obj.obj V := x
    let y' : (L.obj Q.toSheaf).obj.obj V := y
    let z : (L.obj (Γ ⊗ (P.toSheaf ⊗ Q.toSheaf))).obj.obj V := m g' (m x' y')
    have hz₁ : (L.map (fst Γ (P.toSheaf ⊗ Q.toSheaf))).hom.app V z = g' := hm₁ g' (m x' y')
    have hz₂ : (L.map (snd Γ (P.toSheaf ⊗ Q.toSheaf))).hom.app V z = m x' y' :=
      hm₂ g' (m x' y')
    have hP : (L.map (P.action hG).smul).hom.app V (m g' x') = (g • x : (map L hG P).obj.obj V) :=
      rfl
    have hQ : (L.map (Q.action hG).smul).hom.app V (m g' y') = (g • y : (map L hG Q).obj.obj V) :=
      rfl
    have e₁ : diagAction P Q hG ≫ fst _ _ =
        (Γ ◁ fst P.toSheaf Q.toSheaf) ≫ (P.action hG).smul := rfl
    have e₂ : diagAction P Q hG ≫ snd _ _ =
        (Γ ◁ snd P.toSheaf Q.toSheaf) ≫ (Q.action hG).smul := rfl
    have w₁ : (Γ ◁ fst P.toSheaf Q.toSheaf) ≫ fst _ _ = fst Γ _ := rfl
    have w₁' : (Γ ◁ fst P.toSheaf Q.toSheaf) ≫ snd _ _ = snd Γ _ ≫ fst _ _ := rfl
    have w₂ : (Γ ◁ snd P.toSheaf Q.toSheaf) ≫ fst _ _ = fst Γ _ := rfl
    have w₂' : (Γ ◁ snd P.toSheaf Q.toSheaf) ≫ snd _ _ = snd Γ _ ≫ snd _ _ := rfl
    have z₁ : (L.map (Γ ◁ fst P.toSheaf Q.toSheaf)).hom.app V z = m g' x' := by
      apply map_prod_ext L
      · rw [hcomp, hm₁, w₁]; exact hz₁
      · rw [hcomp, hm₂, w₁', ← hcomp]; exact (congr_arg _ hz₂).trans (hm₁ x' y')
    have z₂ : (L.map (Γ ◁ snd P.toSheaf Q.toSheaf)).hom.app V z = m g' y' := by
      apply map_prod_ext L
      · rw [hcomp, hm₁, w₂]; exact hz₁
      · rw [hcomp, hm₂, w₂', ← hcomp]; exact (congr_arg _ hz₂).trans (hm₂ x' y')
    have hz : (L.map (diagAction P Q hG)).hom.app V z =
        m (show (L.obj P.toSheaf).obj.obj V from (g • x : (map L hG P).obj.obj V))
          (show (L.obj Q.toSheaf).obj.obj V from (g • y : (map L hG Q).obj.obj V)) := by
      apply map_prod_ext L
      · rw [hcomp, hm₁, e₁, ← hcomp, z₁, hP]
      · rw [hcomp, hm₂, e₂, ← hcomp, z₂, hQ]
    have h₁ : t V (g • x) (g • y) =
        (L.map (toHomSheaf P Q)).hom.app V ((L.map (diagAction P Q hG)).hom.app V z) :=
      congr_arg _ hz.symm
    rw [h₁, hcomp, diagAction_toHomSheaf, ← hcomp]
    exact congr_arg _ hz₂
  have hnat : ∀ ⦃V V' : Dᵒᵖ⦄ (f : V ⟶ V') (x : (map L hG P).obj.obj V)
      (y : (map L hG Q).obj.obj V), (L.obj (homSheaf P Q)).obj.map f (t V x y) =
        t V' ((map L hG P).obj.map f x) ((map L hG Q).obj.map f y) := by
    intro V V' f x y
    have h₁ := NatTrans.naturality_apply (L.map (toHomSheaf P Q)).hom f (m x y)
    have h₂ := NatTrans.naturality_apply (Functor.LaxMonoidal.μ L P.toSheaf Q.toSheaf).hom f
      (show (L.obj P.toSheaf ⊗ L.obj Q.toSheaf).obj.obj V from (x, y))
    exact h₁.symm.trans (congr_arg _ h₂.symm)
  -- `φ` gives sections wherever `L(P)` has a section; they do not depend on that section
  let r : ∀ W : Over U, (map L hG P).obj.obj (op W.left) →
      (L.obj (homSheaf P Q)).obj.obj (op W.left) := fun W x ↦ t _ x (φ.hom.app (op W) x)
  have hr : ∀ (W : Over U) (x x' : (map L hG P).obj.obj (op W.left)), r W x = r W x' := by
    intro W x x'
    have h : φ.hom.app (op W) ((map L hG P).diff x x' • x) =
        (map L hG P).diff x x' • (show (map L hG Q).obj.obj (op W.left) from
          φ.hom.app (op W) x) :=
      Torsor.hom_map_smul φ (U := op W) ((map L hG P).diff x x') x
    have h' := hτ (op W.left) ((map L hG P).diff x x') x (φ.hom.app (op W) x)
    rw [← h, diff_smul] at h'
    exact h'.symm
  have hrn : ∀ ⦃W W' : Over U⦄ (a : W' ⟶ W) (x : (map L hG P).obj.obj (op W.left)),
      (L.obj (homSheaf P Q)).obj.map a.left.op (r W x) =
        r W' ((map L hG P).obj.map a.left.op x) := by
    intro W W' a x
    refine (hnat a.left.op x (φ.hom.app (op W) x)).trans ?_
    exact congr_arg (t _ ((map L hG P).obj.map a.left.op x)) (over_hom_app_naturality φ a x).symm
  -- glue
  let S := (map L hG P).nonemptySieve U
  let ψ : Presieve.FamilyOfElements (L.obj (homSheaf P Q)).obj S.arrows := fun V f hf ↦
    r (Over.mk f) ((map L hG P).nonempty_of_nonemptySieve hf).some
  have hψ : ψ.Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    refine (hrn (Over.homMk g₁ rfl : Over.mk (g₁ ≫ f₁) ⟶ Over.mk f₁) _).trans ?_
    refine Eq.trans ?_ (hrn (Over.homMk g₂ w.symm : Over.mk (g₁ ≫ f₁) ⟶ Over.mk f₂) _).symm
    exact hr _ _ _
  exact ⟨((isSheaf_iff_isSheaf_of_type _ _).1 (L.obj (homSheaf P Q)).property S
    ((map L hG P).nonemptySieve_mem U)).amalgamate ψ hψ⟩

/-- Let `L` be a functor between categories of sheaves of sets which preserves finite limits and
epimorphisms. A section over `U` of `L(Hom(P, Q))` gives a morphism `L(P)|U ⟶ L(Q)|U` of torsors
under `L(G)`. -/
theorem nonempty_hom_of_section_map_homSheaf {U : D}
    (σ : (L.obj (homSheaf P Q)).obj.obj (op U)) :
    Nonempty ((map L hG P).over U ⟶ (map L hG Q).over U) := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let Γ := PresheafOfGroups.toSheaf G hG
  let H := homSheaf P Q
  let m {A B : Sheaf J (Type w)} {V : Dᵒᵖ} (a : (L.obj A).obj.obj V) (b : (L.obj B).obj.obj V) :
      (L.obj (A ⊗ B)).obj.obj V := (Functor.LaxMonoidal.μ L A B).hom.app V
        (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))
  have hm₁ {A B : Sheaf J (Type w)} {V : Dᵒᵖ} (a : (L.obj A).obj.obj V)
      (b : (L.obj B).obj.obj V) : (L.map (fst A B)).hom.app V (m a b) = a :=
    Sheaf.hom_app_congr _ (Functor.Monoidal.μ_fst L A B) V
      (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))
  have hm₂ {A B : Sheaf J (Type w)} {V : Dᵒᵖ} (a : (L.obj A).obj.obj V)
      (b : (L.obj B).obj.obj V) : (L.map (snd A B)).hom.app V (m a b) = b :=
    Sheaf.hom_app_congr _ (Functor.Monoidal.μ_snd L A B) V
      (show (L.obj A ⊗ L.obj B).obj.obj V from (a, b))
  have hcomp {A B E : Sheaf J (Type w)} (α : A ⟶ B) (β : B ⟶ E) {V : Dᵒᵖ}
      (a : (L.obj A).obj.obj V) : (L.map β).hom.app V ((L.map α).hom.app V a) =
        (L.map (α ≫ β)).hom.app V a :=
    (Sheaf.hom_app_congr _ (L.map_comp α β) V a).symm
  let t : ∀ V : Dᵒᵖ, (L.obj H).obj.obj V → (map L hG P).obj.obj V → (map L hG Q).obj.obj V :=
    fun V s x ↦ (L.map (evalHomSheaf P Q)).hom.app V (m s x)
  have hsmul : ∀ (V : Dᵒᵖ) (s : (L.obj H).obj.obj V) (g : (PresheafOfGroups.map L G hG).obj V)
      (x : (map L hG P).obj.obj V), t V s (g • x) = g • t V s x := by
    intro V s g x
    let g' : (L.obj Γ).obj.obj V := g
    let x' : (L.obj P.toSheaf).obj.obj V := x
    let z : (L.obj (H ⊗ (Γ ⊗ P.toSheaf))).obj.obj V := m s (m g' x')
    have hz₁ : (L.map (fst H (Γ ⊗ P.toSheaf))).hom.app V z = s := hm₁ s (m g' x')
    have hz₂ : (L.map (snd H (Γ ⊗ P.toSheaf))).hom.app V z = m g' x' := hm₂ s (m g' x')
    have hP : (L.map (P.action hG).smul).hom.app V (m g' x') = (g • x : (map L hG P).obj.obj V) :=
      rfl
    have hQ : (L.map (Q.action hG).smul).hom.app V (m g' (t V s x)) =
        (g • t V s x : (map L hG Q).obj.obj V) := rfl
    have w₁ : (H ◁ (P.action hG).smul) ≫ fst _ _ = fst H _ := rfl
    have w₁' : (H ◁ (P.action hG).smul) ≫ snd _ _ = snd H _ ≫ (P.action hG).smul := rfl
    have w₂ : (H ◁ snd Γ P.toSheaf) ≫ fst _ _ = fst H _ := rfl
    have w₂' : (H ◁ snd Γ P.toSheaf) ≫ snd _ _ = snd H _ ≫ snd _ _ := rfl
    have z₁ : (L.map (H ◁ (P.action hG).smul)).hom.app V z =
        m s (show (L.obj P.toSheaf).obj.obj V from (g • x : (map L hG P).obj.obj V)) := by
      apply map_prod_ext L
      · rw [hcomp, hm₁, w₁]; exact hz₁
      · rw [hcomp, hm₂, w₁', ← hcomp]; exact (congr_arg _ hz₂).trans hP
    have z₂ : (L.map (H ◁ snd Γ P.toSheaf)).hom.app V z = m s x' := by
      apply map_prod_ext L
      · rw [hcomp, hm₁, w₂]; exact hz₁
      · rw [hcomp, hm₂, w₂', ← hcomp]; exact (congr_arg _ hz₂).trans (hm₂ g' x')
    let l := lift (snd H (Γ ⊗ P.toSheaf) ≫ fst _ _) ((H ◁ snd Γ P.toSheaf) ≫ evalHomSheaf P Q)
    have l₁ : l ≫ fst _ _ = snd H (Γ ⊗ P.toSheaf) ≫ fst _ _ := rfl
    have l₂ : l ≫ snd _ _ = (H ◁ snd Γ P.toSheaf) ≫ evalHomSheaf P Q := rfl
    have z₃ : (L.map l).hom.app V z = m g' (t V s x) := by
      apply map_prod_ext L
      · rw [hcomp, hm₁, l₁, ← hcomp]; exact (congr_arg _ hz₂).trans (hm₁ g' x')
      · rw [hcomp, hm₂, l₂, ← hcomp, z₂]
    have e₁ : t V s (g • x) =
        (L.map ((H ◁ (P.action hG).smul) ≫ evalHomSheaf P Q)).hom.app V z := by
      rw [← hcomp, z₁]
    have e₂ : (L.map (l ≫ (Q.action hG).smul)).hom.app V z = g • t V s x := by
      rw [← hcomp, z₃, hQ]
    exact e₁.trans ((Sheaf.hom_app_congr _ (congr_arg L.map (evalHomSheaf_smul P Q hG)) V z).trans
      e₂)
  have hnat : ∀ ⦃V V' : Dᵒᵖ⦄ (f : V ⟶ V') (s : (L.obj H).obj.obj V)
      (x : (map L hG P).obj.obj V), (map L hG Q).obj.map f (t V s x) =
        t V' ((L.obj H).obj.map f s) ((map L hG P).obj.map f x) := by
    intro V V' f s x
    have h₁ := NatTrans.naturality_apply (L.map (evalHomSheaf P Q)).hom f (m s x)
    have h₂ := NatTrans.naturality_apply (Functor.LaxMonoidal.μ L H P.toSheaf).hom f
      (show (L.obj H ⊗ L.obj P.toSheaf).obj.obj V from (s, x))
    exact h₁.symm.trans (congr_arg _ h₂.symm)
  exact ⟨
    { hom :=
        { app Y := ↾fun x ↦ t (op Y.unop.left) ((L.obj H).obj.map Y.unop.hom.op σ) x
          naturality Y Y' a := by
            refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            have h := hnat a.unop.left.op ((L.obj H).obj.map Y.unop.hom.op σ) x
            have e : (L.obj H).obj.map a.unop.left.op ((L.obj H).obj.map Y.unop.hom.op σ) =
                (L.obj H).obj.map Y'.unop.hom.op σ := by
              rw [← Functor.map_comp_apply, ← op_comp, Over.w a.unop]
            rw [e] at h
            exact h.symm }
      map_smul Y g x := hsmul (op Y.unop.left) _ g x }⟩

end Map

end CategoryTheory.Torsor
