/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Group.Ext
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Tactic.Group
import SGA.Foundations.GroupScheme.GroupFunctor
import SGA.SGA3.ExposeIV.SheafRelations

/-!
# SGA 3, Exposé IV, 4.4.8.1, 5.2.1, 5.2.3 and 5.2.6: the quotient of a sheaf of groups by a subgroup

Let `G` be a presheaf of groups on a site, and `K` a subgroup functor. Two sections `x`, `y` are equivalent if
`x⁻¹ y` is in `K` (`cosetRelation`). A quotient sheaf `G / K` is a locally surjective morphism `q : G ⟶ Q`
to a sheaf of sets, such that `q x = q y` iff `x` and `y` are equivalent (`SectionRelation.IsQuotientSheaf`).

* 4.4.8.1: if `G` is separated and `K` is a sheaf, the presheaf `G / K` is separated.
* 5.2.1: `G` acts on `G / K`, in exactly one way that is compatible with `q` (`existsUnique_action`).
* 5.2.3: if `K` is invariant, `G / K` has exactly one group structure such that `q` is a homomorphism
  (`existsUnique_group`).
* 5.2.6: if `K` is the kernel of `f : G ⟶ L`, the map `G / K ⟶ L` is a monomorphism
  (`injective_of_ker_eq`).
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}} {Q E : Cᵒᵖ ⥤ Type w}

namespace SectionRelation

/-- The left cosets of a subgroup functor. -/
def cosetRelation (K : SubgroupFunctor G) : SectionRelation (G ⋙ forget GrpCat) where
  rel U := QuotientGroup.leftRel (K.obj (op U))
  map U V f x y h := by
    have h' : (x : G.obj (op U))⁻¹ * (y : G.obj (op U)) ∈ K.obj (op U) := QuotientGroup.leftRel_apply.mp h
    refine QuotientGroup.leftRel_apply.mpr ?_
    have := K.map_mem f.op h'
    rwa [map_mul, map_inv] at this

lemma cosetRelation_rel (K : SubgroupFunctor G) {U : C} (x y : G.obj (op U)) :
    (cosetRelation K).rel U x y ↔ x⁻¹ * y ∈ K.obj (op U) := QuotientGroup.leftRel_apply

/-- IV 4.4.8.1, the main step: if `G` is separated and `K` is a sheaf, the relation is local. So the presheaf `G / K` is
separated, see `IsLocal.isSeparated_quotient`. -/
theorem isLocal_cosetRelation (hG : Presieve.IsSeparated J (G ⋙ forget GrpCat)) (K : SubgroupFunctor G)
    (hK : Presieve.IsSheaf J (K.toPresheaf ⋙ forget GrpCat)) : (cosetRelation K).IsLocal J := by
  intro U x y h
  rw [cosetRelation_rel]
  -- the restrictions of `x⁻¹ y` glue to a section of `K`
  let t : Presieve.FamilyOfElements (K.toPresheaf ⋙ forget GrpCat) ((cosetRelation K).sieve x y).arrows :=
    fun V f hf ↦ ⟨(G.map f.op).hom (x⁻¹ * y), by
      have := (cosetRelation_rel K _ _).mp hf
      rw [map_mul, map_inv]
      exact this⟩
  have ht : t.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
    refine Subtype.ext ?_
    change (G.map g₁.op).hom ((G.map f₁.op).hom (x⁻¹ * y)) = (G.map g₂.op).hom ((G.map f₂.op).hom (x⁻¹ * y))
    exact (map_op_comp_apply (G ⋙ forget GrpCat) f₁ g₁ (x⁻¹ * y)).symm.trans
      ((congrArg (fun k ↦ (G ⋙ forget GrpCat).map (Quiver.Hom.op k) (x⁻¹ * y)) e).trans
        (map_op_comp_apply (G ⋙ forget GrpCat) f₂ g₂ (x⁻¹ * y)))
  obtain ⟨k, hk, -⟩ := hK _ h t ht
  have : k.1 = x⁻¹ * y := (hG _ h).ext fun V f hf ↦ congrArg Subtype.val (hk f hf)
  rw [← this]
  exact k.2

end SectionRelation

open SectionRelation

variable {K : SubgroupFunctor G} {q : G ⋙ forget GrpCat ⟶ Q}

/-- Two sections of a separated presheaf are equal if they are equal wherever a given section of `Q` comes from `G`. -/
lemma eq_of_forall_lift (hq : Presheaf.IsLocallySurjective J q) (hE : Presieve.IsSeparated J E) {U : C}
    (z : Q.obj (op U)) {e e' : E.obj (op U)}
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U) (x : G.obj (op V)), q.app (op V) x = Q.map f.op z → E.map f.op e = E.map f.op e') :
    e = e' := by
  refine (hE _ (Presheaf.imageSieve_mem J q z)).ext ?_
  rintro V f ⟨x, hx⟩
  exact h f x hx

/-- The product of two presheaves of sets. -/
def pairs (E E' : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj U := E.obj U × E'.obj U
  map f := ↾fun p ↦ (E.map f p.1, E'.map f p.2)
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (map_op_id_apply E p.1) (map_op_id_apply E' p.2)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (map_op_comp_apply E f.unop g.unop p.1) (map_op_comp_apply E' f.unop g.unop p.2)

/-- The map on pairs given by two morphisms. -/
def mapPairs {E₁ E₂ E₁' E₂' : Cᵒᵖ ⥤ Type w} (a : E₁ ⟶ E₂) (b : E₁' ⟶ E₂') : pairs E₁ E₁' ⟶ pairs E₂ E₂' where
  app U := ↾fun p ↦ (a.app U p.1, b.app U p.2)
  naturality U V f := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (show a.app V (E₁.map f p.1) = E₂.map f (a.app U p.1) from NatTrans.naturality_apply a f p.1)
      (show b.app V (E₁'.map f p.2) = E₂'.map f (b.app U p.2) from NatTrans.naturality_apply b f p.2)

lemma isLocallySurjective_mapPairs {E₁ E₂ E₁' E₂' : Cᵒᵖ ⥤ Type w} {a : E₁ ⟶ E₂} {b : E₁' ⟶ E₂'}
    (ha : Presheaf.IsLocallySurjective J a) (hb : Presheaf.IsLocallySurjective J b) :
    Presheaf.IsLocallySurjective J (mapPairs a b) := by
  refine ⟨fun {U} s ↦ ?_⟩
  refine J.superset_covering ?_ (J.intersection_covering (Presheaf.imageSieve_mem J a s.1)
    (Presheaf.imageSieve_mem J b s.2))
  rintro V f ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact ⟨(x, y), Prod.ext hx hy⟩

/-- A presheaf of groups multiplies its sections. -/
def mulPairs (G : Cᵒᵖ ⥤ GrpCat.{w}) : pairs (G ⋙ forget GrpCat) (G ⋙ forget GrpCat) ⟶ G ⋙ forget GrpCat where
  app U := ↾fun p ↦ ((p.1 : G.obj U) * (p.2 : G.obj U) : G.obj U)
  naturality U V f := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact ((G.map f).hom.map_mul p.1 p.2).symm

/-- IV 5.2.1: there is exactly one action of `G` on the quotient sheaf `G / K` such that `q` is compatible with the
actions, where `G` acts on itself by left translations. -/
theorem existsUnique_action (hq : (cosetRelation K).IsQuotientSheaf J q) :
    ∃! a : PresheafAction G Q, ∀ (U : Cᵒᵖ) (g x : G.obj U), a.smul U g (q.app U x) = q.app U (g * x : G.obj U) := by
  have hsep := hq.isSheaf.isSeparated
  have hid : Presheaf.IsLocallySurjective J (𝟙 (G ⋙ forget GrpCat)) := inferInstance
  have hloc := isLocallySurjective_mapPairs hid hq.isLocallySurjective
  obtain ⟨ψ, hψ, -⟩ := SectionRelation.existsUnique_desc hloc hq.isSheaf (mulPairs G ≫ q) (by
    rintro U ⟨g, x⟩ ⟨g', x'⟩ h
    have h₁ : g = g' := congrArg Prod.fst h
    have h₂ : q.app (op U) x = q.app (op U) x' := congrArg Prod.snd h
    subst h₁
    refine (hq.eq_iff _ _).mpr ((cosetRelation_rel K _ _).mpr ?_)
    have := (cosetRelation_rel K (U := U) x x').mp ((hq.eq_iff x x').mp h₂)
    change ((g : G.obj (op U)) * (x : G.obj (op U)))⁻¹ * (g * (x' : G.obj (op U))) ∈ K.obj (op U)
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
  have hψ' (U : Cᵒᵖ) (g x : G.obj U) : ψ.app U (g, q.app U x) = q.app U (g * x : G.obj U) := by
    exact congr(($hψ).app U (g, x))
  have hnat {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (z : Q.obj U) :
      Q.map f (ψ.app U (g, z)) = ψ.app V ((G.map f).hom g, Q.map f z) :=
    (NatTrans.naturality_apply ψ f ((g, z) : (pairs (G ⋙ forget GrpCat) Q).obj U)).symm
  refine ⟨⟨fun U g z ↦ ψ.app U (g, z), fun U z ↦ ?_, fun U g h z ↦ ?_, fun f g z ↦ hnat f g z⟩, hψ', ?_⟩
  · refine eq_of_forall_lift (U := U.unop) hq.isLocallySurjective hsep z fun V f x hx ↦ ?_
    rw [hnat, ← hx, map_one, hψ', one_mul]
  · refine eq_of_forall_lift (U := U.unop) hq.isLocallySurjective hsep z fun V f x hx ↦ ?_
    rw [hnat, hnat, hnat, ← hx, map_mul, hψ', hψ', hψ', mul_assoc]
  · rintro ⟨s, h₁, h₂, h₃⟩ hs
    have : s = fun U g z ↦ ψ.app U (g, z) := by
      funext U g z
      refine eq_of_forall_lift (U := U.unop) hq.isLocallySurjective hsep z fun V f x hx ↦ ?_
      rw [h₃, hnat, ← hx, hψ']
      exact hs _ _ _
    subst this
    rfl

/-- IV 5.2.1, functoriality: let `φ : G ⟶ G'` map `K` into `K'`. A morphism `ψ : G / K ⟶ G' / K'` compatible with `φ`
is compatible with the actions. -/
theorem map_smul_of_comp_eq {G' : Cᵒᵖ ⥤ GrpCat.{w}} {Q' : Cᵒᵖ ⥤ Type w} {q' : G' ⋙ forget GrpCat ⟶ Q'}
    {K' : SubgroupFunctor G'} (hq : (cosetRelation K).IsQuotientSheaf J q)
    (hq' : (cosetRelation K').IsQuotientSheaf J q') (a : PresheafAction G Q) (a' : PresheafAction G' Q')
    (ha : ∀ (U : Cᵒᵖ) (g x : G.obj U), a.smul U g (q.app U x) = q.app U (g * x : G.obj U))
    (ha' : ∀ (U : Cᵒᵖ) (g x : G'.obj U), a'.smul U g (q'.app U x) = q'.app U (g * x : G'.obj U))
    (φ : G ⟶ G') (ψ : Q ⟶ Q') (hψ : q ≫ ψ = Functor.whiskerRight φ (forget GrpCat) ≫ q') (U : Cᵒᵖ) (g : G.obj U)
    (z : Q.obj U) : ψ.app U (a.smul U g z) = a'.smul U ((φ.app U).hom g) (ψ.app U z) := by
  have hψ' (U : Cᵒᵖ) (x : G.obj U) : ψ.app U (q.app U x) = q'.app U ((φ.app U).hom x) := congr(($hψ).app U x)
  refine eq_of_forall_lift (U := U.unop) hq.isLocallySurjective hq'.isSheaf.isSeparated z fun V f x hx ↦ ?_
  have n₁ : Q'.map f.op (ψ.app U (a.smul U g z)) = ψ.app (op V) (Q.map f.op (a.smul U g z)) :=
    (NatTrans.naturality_apply ψ f.op _).symm
  have n₂ : Q'.map f.op (ψ.app U z) = ψ.app (op V) (Q.map f.op z) := (NatTrans.naturality_apply ψ f.op _).symm
  have n₃ : (G'.map f.op).hom ((φ.app U).hom g) = (φ.app (op V)).hom ((G.map f.op).hom g) :=
    (NatTrans.naturality_apply φ f.op g).symm
  rw [n₁, a.map_smul, a'.map_smul, n₂, n₃, ← hx, ha, hψ', hψ', ha', map_mul]

/-- A natural group structure on the sections of a presheaf of sets. -/
structure SectionGroups (Q : Cᵒᵖ ⥤ Type w) where
  /-- the groups -/
  group : ∀ U : Cᵒᵖ, Group (Q.obj U)
  map_mul : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (x y : Q.obj U), Q.map f ((group U).mul x y) = (group V).mul (Q.map f x) (Q.map f y)

/-- IV 5.2.3: if `K` is invariant, there is exactly one group structure on the quotient sheaf `G / K` such that `q` is a
homomorphism. -/
theorem existsUnique_group (hK : K.IsNormal) (hq : (cosetRelation K).IsQuotientSheaf J q) :
    ∃! m : SectionGroups Q, ∀ (U : Cᵒᵖ) (x y : G.obj U),
      q.app U (x * y : G.obj U) = (m.group U).mul (q.app U x) (q.app U y) := by
  have hsep := hq.isSheaf.isSeparated
  have hloc := isLocallySurjective_mapPairs hq.isLocallySurjective hq.isLocallySurjective
  obtain ⟨ψ, hψ, -⟩ := SectionRelation.existsUnique_desc hloc hq.isSheaf (mulPairs G ≫ q) (by
    rintro U ⟨x, y⟩ ⟨x', y'⟩ h
    have h₁ := (cosetRelation_rel K (U := U) x x').mp ((hq.eq_iff x x').mp (congrArg Prod.fst h))
    have h₂ := (cosetRelation_rel K (U := U) y y').mp ((hq.eq_iff y y').mp (congrArg Prod.snd h))
    refine (hq.eq_iff _ _).mpr ((cosetRelation_rel K _ _).mpr ?_)
    change ((x : G.obj (op U)) * (y : G.obj (op U)))⁻¹ * ((x' : G.obj (op U)) * (y' : G.obj (op U))) ∈ K.obj (op U)
    have : ((x : G.obj (op U)) * (y : G.obj (op U)))⁻¹ * ((x' : G.obj (op U)) * (y' : G.obj (op U))) =
        ((y : G.obj (op U))⁻¹ * ((x : G.obj (op U))⁻¹ * (x' : G.obj (op U))) * (y : G.obj (op U))) *
          ((y : G.obj (op U))⁻¹ * (y' : G.obj (op U))) := by group
    rw [this]
    refine (K.obj (op U)).mul_mem ?_ h₂
    have := (hK (op U)).conj_mem _ h₁ (y : G.obj (op U))⁻¹
    rwa [inv_inv] at this)
  have hψ' (U : Cᵒᵖ) (x y : G.obj U) : ψ.app U (q.app U x, q.app U y) = q.app U (x * y : G.obj U) := by
    exact congr(($hψ).app U (x, y))
  let invG : G ⋙ forget GrpCat ⟶ G ⋙ forget GrpCat :=
    { app := fun U ↦ ↾fun x ↦ ((x : G.obj U)⁻¹ : G.obj U)
      naturality := fun U V f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        exact ((G.map f).hom.map_inv p).symm }
  obtain ⟨ι, hι, -⟩ := SectionRelation.existsUnique_desc hq.isLocallySurjective hq.isSheaf (invG ≫ q) (by
    intro U x y h
    have h₁ := (cosetRelation_rel K (U := U) x y).mp ((hq.eq_iff x y).mp h)
    refine (hq.eq_iff _ _).mpr ((cosetRelation_rel K _ _).mpr ?_)
    change ((x : G.obj (op U))⁻¹)⁻¹ * (y : G.obj (op U))⁻¹ ∈ K.obj (op U)
    have h₂ := (hK (op U)).conj_mem _ ((K.obj (op U)).inv_mem h₁) (x : G.obj (op U))
    have : (x : G.obj (op U)) * ((x : G.obj (op U))⁻¹ * (y : G.obj (op U)))⁻¹ * (x : G.obj (op U))⁻¹ =
      ((x : G.obj (op U))⁻¹)⁻¹ * (y : G.obj (op U))⁻¹ := by group
    rwa [this] at h₂)
  have hι' (U : Cᵒᵖ) (x : G.obj U) : ι.app U (q.app U x) = q.app U (x⁻¹ : G.obj U) := by
    exact congr(($hι).app U x)
  have nψ {U V : Cᵒᵖ} (f : U ⟶ V) (y z : Q.obj U) : Q.map f (ψ.app U (y, z)) = ψ.app V (Q.map f y, Q.map f z) :=
    (NatTrans.naturality_apply ψ f ((y, z) : (pairs Q Q).obj U)).symm
  have nι {U V : Cᵒᵖ} (f : U ⟶ V) (z : Q.obj U) : Q.map f (ι.app U z) = ι.app V (Q.map f z) :=
    (NatTrans.naturality_apply ι f z).symm
  have n1 {U V : Cᵒᵖ} (f : U ⟶ V) : Q.map f (q.app U (1 : G.obj U)) = q.app V (1 : G.obj V) := by
    have : q.app V ((G ⋙ forget GrpCat).map f (1 : G.obj U)) = Q.map f (q.app U (1 : G.obj U)) :=
      NatTrans.naturality_apply q f _
    rw [← this]
    exact congrArg (q.app V) ((G.map f).hom.map_one)
  have hcomp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : G.obj (op V)) {z : Q.obj (op U)}
      (h : q.app (op V) x = Q.map f.op z) : Q.map (g ≫ f).op z = q.app (op W) ((G.map g.op).hom x) := by
    rw [map_op_comp_apply, ← h]
    exact (NatTrans.naturality_apply q g.op x).symm
  -- to check an equation between three sections, go to a place where all three come from `G`
  have hthree {U : Cᵒᵖ} (z₁ z₂ z₃ : Q.obj U) {e e' : Q.obj U}
      (h : ∀ ⦃V : C⦄ (f : V ⟶ U.unop) (x₁ x₂ x₃ : G.obj (op V)), Q.map f.op z₁ = q.app (op V) x₁ →
        Q.map f.op z₂ = q.app (op V) x₂ → Q.map f.op z₃ = q.app (op V) x₃ → Q.map f.op e = Q.map f.op e') : e = e' := by
    have := hq.isLocallySurjective
    refine (hsep (X := U.unop) _ (J.intersection_covering (Presheaf.imageSieve_mem J q z₁)
      (J.intersection_covering (Presheaf.imageSieve_mem J q z₂) (Presheaf.imageSieve_mem J q z₃)))).ext ?_
    rintro V f ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩⟩
    exact h f x₁ x₂ x₃ h₁.symm h₂.symm h₃.symm
  let grp (U : Cᵒᵖ) : Group (Q.obj U) :=
    { mul := fun y z ↦ ψ.app U (y, z)
      one := q.app U (1 : G.obj U)
      inv := fun z ↦ ι.app U z
      mul_assoc := fun z₁ z₂ z₃ ↦ hthree z₁ z₂ z₃ fun V f x₁ x₂ x₃ h₁ h₂ h₃ ↦ by
        change Q.map f.op (ψ.app U (ψ.app U (z₁, z₂), z₃)) = Q.map f.op (ψ.app U (z₁, ψ.app U (z₂, z₃)))
        rw [nψ, nψ, nψ, nψ, h₁, h₂, h₃, hψ', hψ', hψ', hψ', mul_assoc]
      one_mul := fun z ↦ hthree z z z fun V f x _ _ h _ _ ↦ by
        change Q.map f.op (ψ.app U (q.app U (1 : G.obj U), z)) = Q.map f.op z
        rw [nψ, n1, h, hψ', one_mul]
      mul_one := fun z ↦ hthree z z z fun V f x _ _ h _ _ ↦ by
        change Q.map f.op (ψ.app U (z, q.app U (1 : G.obj U))) = Q.map f.op z
        rw [nψ, n1, h, hψ', mul_one]
      inv_mul_cancel := fun z ↦ hthree z z z fun V f x _ _ h _ _ ↦ by
        change Q.map f.op (ψ.app U (ι.app U z, z)) = Q.map f.op (q.app U (1 : G.obj U))
        rw [nψ, nι, n1, h, hι', hψ', inv_mul_cancel] }
  refine ⟨⟨grp, fun f x y ↦ nψ f x y⟩, fun U x y ↦ (hψ' U x y).symm, ?_⟩
  rintro ⟨grp', hmap⟩ hgrp'
  have : grp' = grp := by
    funext U
    refine Group.ext ?_
    funext z₁ z₂
    refine hthree z₁ z₂ z₂ fun V f x₁ x₂ _ h₁ h₂ _ ↦ ?_
    change Q.map f.op ((grp' U).mul z₁ z₂) = Q.map f.op (ψ.app U (z₁, z₂))
    rw [hmap, nψ, h₁, h₂, hψ']
    exact (hgrp' _ _ _).symm
  subst this
  rfl

/-- IV 5.2.6: let `f : G ⟶ L` be a homomorphism of presheaves of groups whose kernel is exactly
`K`, and `q : G ⟶ G / K` a quotient sheaf. The map `φ : G / K ⟶ L` through which `f` factors is a
monomorphism: it is injective on sections. -/
theorem injective_of_ker_eq {L : Cᵒᵖ ⥤ GrpCat.{w}} (f : G ⟶ L)
    (hK : ∀ ⦃U : C⦄ (x : G.obj (op U)), x ∈ K.obj (op U) ↔ (f.app (op U)).hom x = 1)
    (hq : (cosetRelation K).IsQuotientSheaf J q) (φ : Q ⟶ L ⋙ forget GrpCat)
    (hφ : q ≫ φ = Functor.whiskerRight f (forget GrpCat)) (U : C) :
    Function.Injective (φ.app (op U)) := by
  have hfx : ∀ {V : C} (x : G.obj (op V)), φ.app _ (q.app _ x) = (f.app (op V)).hom x :=
    fun {V} x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op V)) x
  have hφn : ∀ {V W : C} (g : W ⟶ V) (a : Q.obj (op V)),
      φ.app _ (Q.map g.op a) = (L.map g.op).hom (φ.app _ a) :=
    fun g a ↦ ConcreteCategory.congr_hom (φ.naturality g.op) a
  have hqn : ∀ {V W : C} (g : W ⟶ V) (x : G.obj (op V)),
      Q.map g.op (q.app _ x) = q.app _ ((G.map g.op).hom x) :=
    fun g x ↦ (ConcreteCategory.congr_hom (q.naturality g.op) x).symm
  intro a b hab
  refine eq_of_forall_lift hq.isLocallySurjective hq.isSheaf.isSeparated a fun V g x hx ↦ ?_
  refine eq_of_forall_lift hq.isLocallySurjective hq.isSheaf.isSeparated (Q.map g.op b)
    fun W h y hy ↦ ?_
  rw [← hx, ← hy, hqn]
  refine ((hq.eq_iff _ _).2 ((cosetRelation_rel K _ _).2 ((hK _).2 ?_)))
  have e : (f.app (op W)).hom ((G.map h.op).hom x) = (f.app (op W)).hom y := by
    rw [← hfx, ← hfx, ← hqn, hx, hy, hφn, hφn, hφn, hφn, hab]
  rw [map_mul, map_inv, e, inv_mul_cancel]

end SGA.SGA3.ExposeIV
