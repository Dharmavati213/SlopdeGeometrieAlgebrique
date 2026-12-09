/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIV.EffectiveRelations
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# SGA 3, Exposé IV, 3.2.1–3.2.4, 3.3.5: the relations defined by an action and by a subgroup

In a category with finite products, let `u : H ⟶ G` be a homomorphism of groups. `H` acts on `G`
on the right by `g ↦ g u(h)`; the quotient by this relation is `G/H`.

* `subgroupRelation u`: the relation, on points (3.2.1).
* `tfae_subgroupRelation`: **3.2.3**, a homomorphism `f : G ⟶ G'` is compatible with the relations
  defined by `u : H ⟶ G` and `u' : H' ⟶ G'` iff `f(u(H(S))) ⊆ u'(H'(S))` for every `S` iff `u ≫ f`
  factors through `u'`; the factorization is unique and multiplicative (`unique_factorization`,
  `isMonHom_factorization`), and `f` induces a unique map `G/H ⟶ G'/H'` of quotients
  (`existsUnique_quotientMap`).
* `isStable_subgroupRelation_iff`, `comap_subgroupRelation`: **3.2.4**, a subgroup `G'` of `G` is
  stable under the relation of `H` iff `u` factors through `G'`, and then the relation induced on
  `G'` is the one defined by `H ⟶ G'`.

* `actionRelation H X`, `tfae_actionRelation`: **3.2.2**, for an action of `H` on `X` (a
  `ModObj`), a subobject `Y` is stable under the relation iff `Y(S)` is stable under `H(S)` for
  every `S` iff the action restricts to `H × Y ⟶ Y`, which is then unique
  (`unique_action_factorization`).
* `IsEffectiveAction`, `IsUniversalEffectiveAction`: **3.3.5**.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace PointRelation

/-- IV.3.2.1: the relation defined by the right action of `H` on `G` through `u : H ⟶ G`: the points
`x` and `x u(h)` are equivalent. Its quotient is `G/H`. -/
def subgroupRelation {H G : C} [GrpObj H] [GrpObj G] (u : H ⟶ G) [IsMonHom u] :
    PointRelation G where
  rel T :=
    { r := fun x y ↦ ∃ h : T ⟶ H, y = x * (h ≫ u)
      iseqv :=
        { refl := fun x ↦ ⟨1, by rw [MonObj.one_comp, _root_.mul_one]⟩
          symm := by
            rintro x _ ⟨h, rfl⟩
            exact ⟨h⁻¹, by rw [GrpObj.inv_comp]; group⟩
          trans := by
            rintro x _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
            exact ⟨h * h', by rw [MonObj.mul_comp]; group⟩ } }
  map T' T g x y := by
    rintro ⟨h, rfl⟩
    exact ⟨g ≫ h, by rw [MonObj.comp_mul, Category.assoc]⟩

variable {H G H' G' : C} [GrpObj H] [GrpObj G] [GrpObj H'] [GrpObj G'] (u : H ⟶ G) [IsMonHom u]
  (u' : H' ⟶ G') [IsMonHom u'] (f : G ⟶ G') [IsMonHom f]

/-- **IV.3.2.3**: for homomorphisms `u : H ⟶ G`, `u' : H' ⟶ G'` and `f : G ⟶ G'`, the following
are equivalent: (i) `f` is compatible with the relations defined by `H` and `H'`; (ii) for every
`S`, `f(u(H(S))) ⊆ u'(H'(S))`; (iii) `u ≫ f` factors through `u'`. -/
theorem tfae_subgroupRelation :
    List.TFAE [(subgroupRelation u).IsCompatibleWith (subgroupRelation u') f,
      ∀ (T : C) (h : T ⟶ H), ∃ h' : T ⟶ H', h' ≫ u' = h ≫ u ≫ f,
      ∃ g : H ⟶ H', g ≫ u' = u ≫ f] := by
  tfae_have 1 → 2 := by
    intro hf T h
    obtain ⟨h', hh'⟩ := hf (x := 1) (y := h ≫ u) ⟨h, by rw [_root_.one_mul]⟩
    refine ⟨h', ?_⟩
    rw [MonObj.one_comp, _root_.one_mul] at hh'
    rw [← hh', Category.assoc]
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨g, hg⟩ := h H (𝟙 H)
    exact ⟨g, by rw [hg, Category.id_comp]⟩
  tfae_have 3 → 1 := by
    rintro ⟨g, hg⟩ T x _ ⟨h, rfl⟩
    exact ⟨h ≫ g, by rw [MonObj.mul_comp, Category.assoc, Category.assoc, hg]⟩
  tfae_finish

/-- **IV.3.2.3**, uniqueness: the factorization `g` of (iii) is unique, if `u'` is a
monomorphism. -/
lemma unique_factorization [Mono u'] {g g' : H ⟶ H'} (hg : g ≫ u' = u ≫ f)
    (hg' : g' ≫ u' = u ≫ f) : g = g' :=
  (cancel_mono u').mp (hg.trans hg'.symm)

/-- **IV.3.2.3**: the factorization `g` of (iii) is multiplicative, if `u'` is a monomorphism. -/
lemma isMonHom_factorization [Mono u'] {g : H ⟶ H'} (hg : g ≫ u' = u ≫ f) : IsMonHom g where
  one_hom := (cancel_mono u').mp (by
    rw [Category.assoc, hg, IsMonHom.one_hom_assoc, IsMonHom.one_hom, IsMonHom.one_hom])
  mul_hom := (cancel_mono u').mp (by
    rw [Category.assoc, hg, IsMonHom.mul_hom_assoc, IsMonHom.mul_hom, Category.assoc,
      IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hg])

/-- **IV.3.2.3**, last part: under these conditions, `f` induces a unique morphism of the quotients
`G/H ⟶ G'/H'`. -/
theorem existsUnique_quotientMap {Q Q' : C} {p : G ⟶ Q} {p' : G' ⟶ Q'}
    (hp : (subgroupRelation u).IsQuotient p) (hp' : (subgroupRelation u').IsQuotient p')
    {g : H ⟶ H'} (hg : g ≫ u' = u ≫ f) : ∃! v : Q ⟶ Q', p ≫ v = f ≫ p' := by
  have h : (subgroupRelation u).IsCompatibleWith (subgroupRelation u') f := by
    rintro T x _ ⟨k, rfl⟩
    exact ⟨k ≫ g, by rw [MonObj.mul_comp, Category.assoc, Category.assoc, hg]⟩
  exact hp.existsUnique_map hp' h

/-- **IV.3.2.4**: let `u : H ⟶ G` be a homomorphism and `i : G' ⟶ G` a subgroup. The subobject
`G'` is stable under the relation defined by `H` iff `u` factors through `G'`. -/
theorem isStable_subgroupRelation_iff (i : G' ⟶ G) [IsMonHom i] [Mono i] :
    (subgroupRelation u).IsStable i ↔ ∃ v : H ⟶ G', v ≫ i = u := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h (x := 1) (y := u) ⟨𝟙 H, by rw [Category.id_comp, _root_.one_mul]⟩
      ⟨1, MonObj.one_comp i⟩
    exact ⟨b, hb⟩
  · rintro ⟨v, rfl⟩ T x _ ⟨h, rfl⟩ ⟨a, rfl⟩
    exact ⟨a * (h ≫ v), by rw [MonObj.mul_comp, Category.assoc]⟩

/-- **IV.3.2.4**, last part: under these conditions, the relation induced on `G'` is the relation
defined by the homomorphism `v : H ⟶ G'` through which `u` factors. -/
theorem comap_subgroupRelation (i : G' ⟶ G) [IsMonHom i] [Mono i] {v : H ⟶ G'} [IsMonHom v]
    (hv : v ≫ i = u) : (subgroupRelation u).comap i = subgroupRelation v := by
  ext T x y
  rw [comap_rel]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, (cancel_mono i).mp ?_⟩
    rw [hh, MonObj.mul_comp, Category.assoc, hv]
  · rintro ⟨h, rfl⟩
    exact ⟨h, by rw [MonObj.mul_comp, Category.assoc, hv]⟩

/-- IV.3.2.1: the relation defined by an action of a group `H` on `X`: the points `x` and `h x` are
equivalent. -/
def actionRelation (H X : C) [GrpObj H] [ModObj H X] : PointRelation X where
  rel T :=
    { r := fun x y ↦ ∃ h : T ⟶ H, y = h • x
      iseqv :=
        { refl := fun x ↦ ⟨1, (one_smul _ x).symm⟩
          symm := by
            rintro x _ ⟨h, rfl⟩
            exact ⟨h⁻¹, (inv_smul_smul h x).symm⟩
          trans := by
            rintro x _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
            exact ⟨h' * h, (mul_smul h' h x).symm⟩ } }
  map T' T g x y := by
    rintro ⟨h, rfl⟩
    exact ⟨g ≫ h, ModObj.comp_smul g h x⟩

variable {H X Y : C} [GrpObj H] [ModObj H X]

/-- **IV.3.2.2**: let `H` act on `X` and let `i : Y ⟶ X` be a subobject. The following are
equivalent: (i) `Y` is stable under the relation defined by `H`; (ii) for every `S`, `Y(S)` is
stable under `H(S)`; (iii) the action `H × Y ⟶ X` factors through `Y`. -/
theorem tfae_actionRelation (i : Y ⟶ X) :
    List.TFAE [(actionRelation H X).IsStable i,
      ∀ (S : C) (h : S ⟶ H) (a : S ⟶ Y), ∃ b : S ⟶ Y, b ≫ i = h • (a ≫ i),
      ∃ f : H ⊗ Y ⟶ Y, f ≫ i = (H ◁ i) ≫ γ[H, X]] := by
  tfae_have 1 → 2 := fun hs S h a ↦ hs ⟨h, rfl⟩ ⟨a, rfl⟩
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨b, hb⟩ := h (H ⊗ Y) (fst H Y) (snd H Y)
    refine ⟨b, hb.trans ?_⟩
    rw [Hom.smul_def]
    congr 1
    ext <;> simp
  tfae_have 3 → 1 := by
    rintro ⟨f, hf⟩ T x _ ⟨h, rfl⟩ ⟨a, rfl⟩
    refine ⟨lift h a ≫ f, ?_⟩
    rw [Category.assoc, hf, Hom.smul_def, lift_whiskerLeft_assoc]
  tfae_finish

/-- **IV.3.2.2**: the morphism `f` of (iii) is unique, if `i` is a monomorphism. -/
lemma unique_action_factorization (i : Y ⟶ X) [Mono i] {f f' : H ⊗ Y ⟶ Y}
    (hf : f ≫ i = (H ◁ i) ≫ γ[H, X]) (hf' : f' ≫ i = (H ◁ i) ≫ γ[H, X]) : f = f' :=
  (cancel_mono i).mp (hf.trans hf'.symm)

/-- **IV.3.3.5**: an action of `H` on `X` is effective if the relation it defines is effective:
`X ⟶ X / H` exists and the relation is the fibre square of it. -/
def IsEffectiveAction (H X : C) [GrpObj H] [ModObj H X] : Prop :=
  ∃ (Q : C) (p : X ⟶ Q), (actionRelation H X).IsEffective p

/-- **IV.3.3.5**: an action of `H` on `X` is universally effective if the relation it defines is
universally effective. -/
def IsUniversalEffectiveAction (H X : C) [GrpObj H] [ModObj H X] : Prop :=
  ∃ (Q : C) (p : X ⟶ Q), (actionRelation H X).IsUniversalEffective p

end PointRelation

end SGA.SGA3.ExposeIV
