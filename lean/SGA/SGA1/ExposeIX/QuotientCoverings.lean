/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ComponentPoints
import SGA.SGA1.ExposeIX.EffectiveDescentGeneral
import SGA.SGA1.ExposeIX.FiniteEtaleDescentDiagram
import SGA.SGA1.ExposeIX.HenselianFiniteDescent
import SGA.SGA1.ExposeV.QuotientDescent
import SGA.SGA1.ExposeV.QuotientEtale

/-!
# SGA 1, IX.5.8: étale coverings of a quotient by a finite group

Let a finite group `Γ` act on a scheme `S'`, and let `g : S' ⟶ S` be the quotient. IX.5.8 says that
the étale coverings of `S` are the étale coverings `X'` of `S'` with an action of `Γ`, compatible
with the action on `S'`, such that for every point `s'` of `S'` the inertia group of `s'` acts
trivially on the fibre of `X'` at `s'`.

* `EquivariantCovering T`: étale coverings of `S'` with a compatible action of `Γ`.
* `EquivariantCovering.IsInertial`: the condition on the inertia groups. It is written with
  geometric points: if `γ` fixes a geometric point `s'` of `S'`, it fixes the geometric points of
  `X'` over `s'`.
* `isEquivalence_quotientCoverings`: IX.5.8, if `g` is an effective descent morphism for étale
  coverings. `isEquivalence_quotientCoverings_of_isFinite`: this holds if `g` is finite and of
  finite presentation, for instance if `S'` is of finite type over a noetherian base.

The second part of IX.5.8, which computes the fundamental group of `S` from this, is only done for
groups (`GaloisFunctors`); we do not prove that `EquivariantCovering T` is a Galois category.

Proof. An action of `Γ` on `X'` is a family of maps `x ↦ x·γ`. The map `(x, γ) ↦ (x, p(x)·γ)` from
`X' × Γ` to `X' ×_S S'` is finite and surjective, so it is a descent morphism for étale schemes. The
condition on inertia says that `(x, γ) ↦ x·γ` descends to a map `X' ×_S S' ⟶ X'`. This map is a
descent datum, and it is effective. All equalities of maps are checked on geometric points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt IsRightAction SectionsAreInvariant sumCopies sumCopiesToBase)

/-- Two maps to an étale (or unramified) `S`-scheme which agree on geometric points are equal. -/
lemma eq_of_geometricPoints {Y S W : Scheme.{u}} (q : Y ⟶ S) [FormallyUnramified q]
    [LocallyOfFiniteType q] {a b : W ⟶ Y} (h : a ≫ q = b ≫ q)
    (hpt : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ W), w ≫ a = w ≫ b) :
    a = b := by
  apply eq_of_range_lift_subset q h
  rintro _ ⟨t, rfl⟩
  let Ω := AlgebraicClosure (W.residueField t)
  let w : Spec (.of Ω) ⟶ W := ExposeV.geometricPointAt W t
  obtain ⟨z⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  have hz : w z = t := by
    obtain rfl : z = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    exact ComponentPoints.centre_geometricPointAt W t
  have e : w ≫ pullback.lift a b h = (w ≫ a) ≫ pullback.diagonal q := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, hpt Ω w]
  refine ⟨(w ≫ a) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply, hz]

/-- A geometric point of a sum of copies of `Y` lies in one of the copies. -/
lemma exists_comp_sigmaι_eq {Y : Scheme.{u}} {E : Type u} {Ω : Type u} [Field Ω]
    (w : Spec (.of Ω) ⟶ sumCopies Y E) :
    ∃ (e : E) (y : Spec (.of Ω) ⟶ Y), y ≫ Sigma.ι (fun _ : E ↦ Y) e = w := by
  obtain ⟨e, y, hy⟩ := ExposeV.exists_sigmaι_eq (w (IsLocalRing.closedPoint Ω))
  refine ⟨e, IsOpenImmersion.lift (Sigma.ι (fun _ : E ↦ Y) e) w ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t (IsLocalRing.closedPoint Ω), ← hy]
  exact Set.mem_range_self y

variable {S S' : Scheme.{u}} {g : S' ⟶ S} {Γ : Type u} [Group Γ]

/-- IX.5.8: an étale covering of `S'` with an action of `Γ` which is compatible with the action `T`
of `Γ` on `S'`. -/
structure EquivariantCovering (T : Γ → (S' ⟶ S')) where
  /-- The étale covering. -/
  X : FEt S'
  /-- The action. -/
  act : Γ → (X.left ⟶ X.left)
  isRightAction : IsRightAction act
  act_hom (γ : Γ) : act γ ≫ X.hom = X.hom ≫ T γ

namespace EquivariantCovering

variable {T : Γ → (S' ⟶ S')}

/-- The morphisms of étale coverings which commute with the action of `Γ`. -/
@[ext]
structure Hom (E E' : EquivariantCovering T) where
  /-- The underlying morphism. -/
  hom : E.X ⟶ E'.X
  act_comp (γ : Γ) : E.act γ ≫ hom.left = hom.left ≫ E'.act γ

instance : Category (EquivariantCovering T) where
  Hom := Hom
  id E := ⟨𝟙 _, fun γ ↦ by
    change E.act γ ≫ 𝟙 _ = 𝟙 _ ≫ E.act γ
    rw [Category.comp_id, Category.id_comp]⟩
  comp f f' := ⟨f.hom ≫ f'.hom, fun γ ↦ by
    rw [MorphismProperty.Comma.comp_left, ← Category.assoc, f.act_comp, Category.assoc,
      f'.act_comp, Category.assoc]⟩

/-- IX.5.8: the condition on the inertia groups. If `γ` fixes a geometric point `s'` of `S'`, it
fixes the geometric points of the covering over `s'`. -/
def IsInertial (E : EquivariantCovering T) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ E.X.left) (γ : Γ),
    (x ≫ E.X.hom) ≫ T γ = x ≫ E.X.hom → x ≫ E.act γ = x

/-- Morphisms with the same underlying map are equal. -/
lemma hom_ext_left {E E' : EquivariantCovering T} {f f' : E ⟶ E'}
    (h : (Hom.hom f).left = (Hom.hom f').left) : f = f' :=
  Hom.ext (MorphismProperty.Over.Hom.ext h)

/-- An equivariant isomorphism of coverings is an isomorphism of equivariant coverings. -/
def isoMk {E E' : EquivariantCovering T} (e : E.X ≅ E'.X)
    (h : ∀ γ, E.act γ ≫ e.hom.left = e.hom.left ≫ E'.act γ) : E ≅ E' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun γ ↦ by
    have h₁ : e.hom.left ≫ e.inv.left = 𝟙 _ :=
      congrArg (fun k : E.X ⟶ E.X ↦ k.left) e.hom_inv_id
    have h₂ : e.inv.left ≫ e.hom.left = 𝟙 _ :=
      congrArg (fun k : E'.X ⟶ E'.X ↦ k.left) e.inv_hom_id
    calc E'.act γ ≫ e.inv.left
        = (e.inv.left ≫ e.hom.left) ≫ E'.act γ ≫ e.inv.left := by rw [h₂, Category.id_comp]
      _ = e.inv.left ≫ (e.hom.left ≫ E'.act γ) ≫ e.inv.left := by simp only [Category.assoc]
      _ = e.inv.left ≫ E.act γ ≫ e.hom.left ≫ e.inv.left := by
          rw [← h]; simp only [Category.assoc]
      _ = _ := by rw [h₁, Category.comp_id]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

end EquivariantCovering

variable {T : Γ → (S' ⟶ S')} (hT : IsRightAction T) (hTg : ∀ γ, T γ ≫ g = g)

/-- The action of `Γ` on `X ×_S S'` by the second factor. -/
noncomputable def pullbackAct {X : Scheme.{u}} (p : X ⟶ S) (γ : Γ) : pullback p g ⟶ pullback p g :=
  pullback.lift (pullback.fst p g) (pullback.snd p g ≫ T γ)
    (by rw [Category.assoc, hTg, pullback.condition])

omit [Group Γ] in
@[reassoc (attr := simp)]
lemma pullbackAct_fst {X : Scheme.{u}} (p : X ⟶ S) (γ : Γ) :
    pullbackAct hTg p γ ≫ pullback.fst p g = pullback.fst p g :=
  pullback.lift_fst _ _ _

omit [Group Γ] in
@[reassoc (attr := simp)]
lemma pullbackAct_snd {X : Scheme.{u}} (p : X ⟶ S) (γ : Γ) :
    pullbackAct hTg p γ ≫ pullback.snd p g = pullback.snd p g ≫ T γ :=
  pullback.lift_snd _ _ _

include hT in
lemma isRightAction_pullbackAct {X : Scheme.{u}} (p : X ⟶ S) :
    IsRightAction (pullbackAct hTg p) where
  map_one := by apply pullback.hom_ext <;> simp [hT.map_one]
  map_mul γ δ := by apply pullback.hom_ext <;> simp [hT.map_mul]

/-- IX.5.8: the inverse image of an étale covering of `S`, with the action of `Γ` on the second
factor. -/
noncomputable def quotientCoverings : FEt S ⥤ EquivariantCovering T where
  obj X :=
    { X := (FEt.pullback g).obj X
      act := pullbackAct hTg (X.hom : X.left ⟶ S)
      isRightAction := isRightAction_pullbackAct hT hTg _
      act_hom := pullbackAct_snd hTg (X.hom : X.left ⟶ S) }
  map {X Y} f :=
    { hom := (FEt.pullback g).map f
      act_comp γ := by
        let p : X.left ⟶ S := X.hom
        let q : Y.left ⟶ S := Y.hom
        let k : pullback p g ⟶ pullback q g := ((FEt.pullback g).map f).left
        have h₁ : k ≫ pullback.fst q g = pullback.fst p g ≫ f.left :=
          fetPullback_map_left_fetProj g f
        have h₂ : k ≫ pullback.snd q g = pullback.snd p g :=
          MorphismProperty.Over.w ((FEt.pullback g).map f)
        change pullbackAct hTg p γ ≫ k = k ≫ pullbackAct hTg q γ
        apply pullback.hom_ext
        · rw [Category.assoc, h₁, pullbackAct_fst_assoc, Category.assoc, pullbackAct_fst, h₁]
        · rw [Category.assoc, h₂, pullbackAct_snd, Category.assoc, pullbackAct_snd,
            reassoc_of% h₂] }
  map_id X := EquivariantCovering.Hom.ext ((FEt.pullback g).map_id X)
  map_comp f f' := EquivariantCovering.Hom.ext ((FEt.pullback g).map_comp f f')

/-- The inverse image of a covering of `S` satisfies the condition on the inertia groups. -/
lemma isInertial_quotientCoverings (X : FEt S) : ((quotientCoverings hT hTg).obj X).IsInertial := by
  intro Ω _ _ x γ hx
  let p : X.left ⟶ S := X.hom
  let y : Spec (.of Ω) ⟶ pullback p g := x
  have hy : (y ≫ pullback.snd p g) ≫ T γ = y ≫ pullback.snd p g := hx
  change y ≫ pullbackAct hTg p γ = y
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackAct_fst]
  · rw [Category.assoc, pullbackAct_snd, ← Category.assoc, hy]

section Equivalence

/-- The inverse image functor is faithful. -/
lemma faithful_quotientCoverings [Surjective g] : (quotientCoverings hT hTg).Faithful where
  map_injective {X Y} f f' h := by
    let p : X.left ⟶ S := X.hom
    let q : Y.left ⟶ S := Y.hom
    have : Etale q := Y.prop.2
    have h' : ((FEt.pullback g).map f).left = ((FEt.pullback g).map f').left :=
      congrArg (fun k : (quotientCoverings hT hTg).obj X ⟶ (quotientCoverings hT hTg).obj Y ↦
        (EquivariantCovering.Hom.hom k).left) h
    apply MorphismProperty.Over.Hom.ext
    refine hom_ext_of_surjective (pullback.fst p g) q
      ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w f').symm) ?_
    have h₁ := fetPullback_map_left_fetProj g f
    have h₂ := fetPullback_map_left_fetProj g f'
    rw [h'] at h₁
    exact h₁.symm.trans h₂

variable [Finite Γ] [IsAffineHom g] (hsec : ∀ U, SectionsAreInvariant T g hTg U)

include hT hsec in
/-- Two geometric points of `X ×_S S'` with the same image in `X` differ by an element of `Γ`. -/
lemma exists_comp_pullbackAct_eq {X : Scheme.{u}} (p : X ⟶ S) {Ω : Type u} [Field Ω]
    (z₁ z₂ : Spec (.of Ω) ⟶ pullback p g) (hz : z₁ ≫ pullback.fst p g = z₂ ≫ pullback.fst p g) :
    ∃ γ, z₁ ≫ pullbackAct hTg p γ = z₂ := by
  obtain ⟨γ, hγ⟩ := ExposeV.exists_comp_eq_of_comp_eq hT hTg hsec
    (z₁ ≫ pullback.snd p g) (z₂ ≫ pullback.snd p g) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hz])
  refine ⟨γ, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackAct_fst, hz]
  · rw [Category.assoc, pullbackAct_snd, ← Category.assoc, hγ]

include hsec in
/-- The inverse image functor is full. -/
lemma full_quotientCoverings [UniversallySubmersive g] : (quotientCoverings hT hTg).Full where
  map_surjective {X Y} f := by
    let p : X.left ⟶ S := X.hom
    let q : Y.left ⟶ S := Y.hom
    have : Etale q := Y.prop.2
    let k : pullback p g ⟶ pullback q g := (EquivariantCovering.Hom.hom f).left
    have hk : k ≫ pullback.snd q g = pullback.snd p g :=
      MorphismProperty.Over.w (EquivariantCovering.Hom.hom f)
    have hact (γ : Γ) : pullbackAct hTg p γ ≫ k = k ≫ pullbackAct hTg q γ :=
      EquivariantCovering.Hom.act_comp f γ
    have hφ : (k ≫ pullback.fst q g) ≫ q = pullback.fst p g ≫ p := by
      rw [Category.assoc, pullback.condition, reassoc_of% hk, pullback.condition]
    have hker : pullback.fst (pullback.fst p g) (pullback.fst p g) ≫ k ≫ pullback.fst q g =
        pullback.snd (pullback.fst p g) (pullback.fst p g) ≫ k ≫ pullback.fst q g := by
      refine eq_of_geometricPoints q ?_ fun Ω _ _ w ↦ ?_
      · rw [Category.assoc, hφ, Category.assoc, hφ, pullback.condition_assoc]
      · obtain ⟨γ, hγ⟩ := exists_comp_pullbackAct_eq hT hTg hsec p
          (w ≫ pullback.fst (pullback.fst p g) (pullback.fst p g))
          (w ≫ pullback.snd (pullback.fst p g) (pullback.fst p g))
          (by rw [Category.assoc, Category.assoc, pullback.condition])
        rw [← reassoc_of% hγ, reassoc_of% hact γ, pullbackAct_fst]
    obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ := existsUnique_hom_of_universallySubmersive g p q
      (k ≫ pullback.fst q g) hφ hker
    refine ⟨MorphismProperty.Over.homMk φ hφ₁, EquivariantCovering.hom_ext_left ?_⟩
    let k' : pullback p g ⟶ pullback q g :=
      ((FEt.pullback g).map (MorphismProperty.Over.homMk φ hφ₁ : X ⟶ Y)).left
    have h₁ : k' ≫ pullback.fst q g = pullback.fst p g ≫ φ :=
      fetPullback_map_left_fetProj g (MorphismProperty.Over.homMk φ hφ₁ : X ⟶ Y)
    have h₂ : k' ≫ pullback.snd q g = pullback.snd p g :=
      MorphismProperty.Over.w ((FEt.pullback g).map (MorphismProperty.Over.homMk φ hφ₁ : X ⟶ Y))
    change k' = k
    apply pullback.hom_ext
    · rw [h₁, hφ₂]
    · rw [h₂, hk]

section Descent

variable {Y : Scheme.{u}} (a : Y ⟶ S') {t : Γ → (Y ⟶ Y)} (ha : ∀ γ, t γ ≫ a = a ≫ T γ)

/-- The map `(y, γ) ↦ (y, a(y)·γ)` from `Y × Γ` to `Y ×_S S'`. -/
noncomputable def orbitMap : sumCopies Y Γ ⟶ pullback (a ≫ g) g :=
  Sigma.desc fun γ ↦ pullback.lift (𝟙 Y) (a ≫ T γ) (by rw [Category.id_comp, Category.assoc, hTg])

omit [Finite Γ] [IsAffineHom g] [Group Γ] in
@[reassoc (attr := simp)]
lemma ι_orbitMap (γ : Γ) : Sigma.ι (fun _ : Γ ↦ Y) γ ≫ orbitMap hTg a =
    pullback.lift (𝟙 Y) (a ≫ T γ) (by rw [Category.id_comp, Category.assoc, hTg]) :=
  Sigma.ι_desc _ _

omit [Finite Γ] [IsAffineHom g] [Group Γ] in
lemma comp_ι_orbitMap {W : Scheme.{u}} (y : W ⟶ Y) (γ : Γ) :
    y ≫ Sigma.ι (fun _ : Γ ↦ Y) γ ≫ orbitMap hTg a =
      pullback.lift y (y ≫ a ≫ T γ)
        (by rw [Category.assoc, Category.assoc, hTg]) := by
  rw [ι_orbitMap]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

include hT hsec in
/-- Every geometric point of `Y ×_S S'` is of the form `(y, a(y)·γ)`. -/
lemma exists_lift_eq {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ pullback (a ≫ g) g) :
    ∃ γ : Γ, (z ≫ pullback.fst (a ≫ g) g) ≫ a ≫ T γ = z ≫ pullback.snd (a ≫ g) g := by
  obtain ⟨γ, hγ⟩ := ExposeV.exists_comp_eq_of_comp_eq hT hTg hsec
    ((z ≫ pullback.fst (a ≫ g) g) ≫ a) (z ≫ pullback.snd (a ≫ g) g) (by
      simp only [Category.assoc, pullback.condition])
  exact ⟨γ, by rw [← hγ]; simp only [Category.assoc]⟩

instance universallyClosed_orbitMap : UniversallyClosed (orbitMap hTg a) := by
  have h : orbitMap hTg a ≫ pullback.fst (a ≫ g) g = sumCopiesToBase Y Γ :=
    Sigma.hom_ext _ _ fun γ ↦ by
      rw [ι_orbitMap_assoc, pullback.lift_fst]
      simp
  have : UniversallyClosed (orbitMap hTg a ≫ pullback.fst (a ≫ g) g) := by
    rw [h]
    infer_instance
  exact .of_comp_of_isSeparated _ (pullback.fst (a ≫ g) g)

include hT hsec in
lemma surjective_orbitMap : Surjective (orbitMap hTg a) := by
  refine ⟨fun x ↦ ?_⟩
  let Ω := AlgebraicClosure ((pullback (a ≫ g) g).residueField x)
  let z : Spec (.of Ω) ⟶ pullback (a ≫ g) g := ExposeV.geometricPointAt _ x
  obtain ⟨γ, hγ⟩ := exists_lift_eq hT hTg hsec a z
  have hz : (z ≫ pullback.fst (a ≫ g) g) ≫ Sigma.ι (fun _ : Γ ↦ Y) γ ≫ orbitMap hTg a = z := by
    rw [comp_ι_orbitMap]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd, hγ]
  obtain ⟨w⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  have hw : z w = x := by
    obtain rfl : w = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    exact ComponentPoints.centre_geometricPointAt _ x
  refine ⟨((z ≫ pullback.fst (a ≫ g) g) ≫ Sigma.ι (fun _ : Γ ↦ Y) γ) w, ?_⟩
  rw [← Scheme.Hom.comp_apply, Category.assoc, hz, hw]

variable (ht : IsRightAction t)
  (hin : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Y) (γ : Γ),
    (x ≫ a) ≫ T γ = x ≫ a → x ≫ t γ = x)

include hT hsec ha ht hin in
/-- The main step: an action with trivial inertia groups gives a map `Y ×_S S' ⟶ Y` which sends
`(y, a(y)·γ)` to `y·γ`. -/
lemma exists_groupoidAct [Etale a] : ∃ φ : pullback (a ≫ g) g ⟶ Y,
    φ ≫ a = pullback.snd (a ≫ g) g ∧
      ∀ {W : Scheme.{u}} (y : W ⟶ Y) (γ : Γ),
        pullback.lift y (y ≫ a ≫ T γ) (by rw [Category.assoc, Category.assoc, hTg]) ≫ φ =
          y ≫ t γ := by
  have := surjective_orbitMap hT hTg hsec a
  let c := orbitMap hTg a
  let φ' : sumCopies Y Γ ⟶ Y := Sigma.desc t
  have hφ' : φ' ≫ a = c ≫ pullback.snd (a ≫ g) g :=
    Sigma.hom_ext _ _ fun γ ↦ by
      change Sigma.ι _ γ ≫ Sigma.desc t ≫ a = Sigma.ι _ γ ≫ orbitMap hTg a ≫ pullback.snd _ _
      rw [← Category.assoc, Sigma.ι_desc, ι_orbitMap_assoc, pullback.lift_snd, ha]
  have hker : pullback.fst c c ≫ φ' = pullback.snd c c ≫ φ' := by
    refine eq_of_geometricPoints a ?_ fun Ω _ _ w ↦ ?_
    · rw [Category.assoc, Category.assoc, hφ', pullback.condition_assoc]
    · obtain ⟨γ₁, y₁, h₁⟩ := exists_comp_sigmaι_eq (w ≫ pullback.fst c c)
      obtain ⟨γ₂, y₂, h₂⟩ := exists_comp_sigmaι_eq (w ≫ pullback.snd c c)
      have hc : y₁ ≫ Sigma.ι (fun _ : Γ ↦ Y) γ₁ ≫ c = y₂ ≫ Sigma.ι (fun _ : Γ ↦ Y) γ₂ ≫ c := by
        rw [reassoc_of% h₁, reassoc_of% h₂, pullback.condition]
      rw [comp_ι_orbitMap, comp_ι_orbitMap] at hc
      have hy : y₁ = y₂ := by
        have := congrArg (· ≫ pullback.fst (a ≫ g) g) hc
        simpa only [pullback.lift_fst] using this
      have hs : y₁ ≫ a ≫ T γ₁ = y₂ ≫ a ≫ T γ₂ := by
        have := congrArg (· ≫ pullback.snd (a ≫ g) g) hc
        simpa only [pullback.lift_snd] using this
      subst hy
      have hfix : (y₁ ≫ a) ≫ T (γ₁ * γ₂⁻¹) = y₁ ≫ a := by
        rw [hT.map_mul, ← Category.assoc, Category.assoc y₁, hs, Category.assoc, Category.assoc,
          hT.comp_inv, Category.comp_id]
      have hfix' := hin Ω y₁ _ hfix
      have key : y₁ ≫ t γ₁ = y₁ ≫ t γ₂ := by
        conv_rhs => rw [← hfix', Category.assoc, ← ht.map_mul, inv_mul_cancel_right]
      rw [← reassoc_of% h₁, ← reassoc_of% h₂]
      simpa [φ'] using key
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ := existsUnique_hom_of_kernelPair c (pullback.snd (a ≫ g) g) a φ' hφ'
    hker
  refine ⟨φ, hφ₁, fun {W} y γ ↦ ?_⟩
  rw [← comp_ι_orbitMap, Category.assoc, Category.assoc]
  change y ≫ _ ≫ c ≫ φ = _
  rw [hφ₂]
  simp [φ']

include hT hsec ha ht hin in
/-- An action with trivial inertia groups gives a descent datum. -/
lemma exists_descentDatum [Etale a] : ∃ D : DescentDatum g a,
    ∀ {W : Scheme.{u}} (y : W ⟶ Y) (γ : Γ),
      pullback.lift y (y ≫ a ≫ T γ) (by rw [Category.assoc, Category.assoc, hTg]) ≫ D.act =
        y ≫ t γ := by
  obtain ⟨φ, hφ, hφt⟩ := exists_groupoidAct hT hTg hsec a ha ht hin
  have hev {W : Scheme.{u}} (y : W ⟶ Y) (s : W ⟶ S') (h : y ≫ a ≫ g = s ≫ g) (γ : Γ)
      (hs : y ≫ a ≫ T γ = s) : pullback.lift (f := a ≫ g) (g := g) y s h ≫ φ = y ≫ t γ := by
    subst hs
    exact hφt y γ
  refine ⟨{ act := φ, act_comp := hφ, unit := ?_, assoc := ?_ }, hφt⟩
  · rw [hev (𝟙 Y) a (by simp) 1 (by rw [hT.map_one]; simp), ht.map_one, Category.comp_id]
  · refine eq_of_geometricPoints a ?_ fun Ω _ _ w ↦ ?_
    · simp only [Category.assoc, hφ, pullback.lift_snd]
    · obtain ⟨z, hz⟩ : ∃ z, z = w ≫ pullback.fst (pullback.snd (a ≫ g) g ≫ g) g := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, s = w ≫ pullback.snd (pullback.snd (a ≫ g) g ≫ g) g := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = z ≫ pullback.fst (a ≫ g) g := ⟨_, rfl⟩
      have hzs : z ≫ pullback.snd (a ≫ g) g ≫ g = s ≫ g := by
        rw [hz, hs, Category.assoc, Category.assoc, pullback.condition]
      obtain ⟨γ₁, hγ₁⟩ := exists_lift_eq hT hTg hsec a z
      rw [← hy] at hγ₁
      have hz' : z = pullback.lift y (y ≫ a ≫ T γ₁)
          (by rw [Category.assoc, Category.assoc, hTg]) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, hy]
        · rw [pullback.lift_snd, hγ₁]
      have hzφ : z ≫ φ = y ≫ t γ₁ := by
        rw [hz']
        exact hφt y γ₁
      obtain ⟨γ₂, hγ₂⟩ := ExposeV.exists_comp_eq_of_comp_eq hT hTg hsec (y ≫ a ≫ T γ₁) s (by
        rw [hγ₁, Category.assoc, hzs])
      have e₁ : w ≫ pullback.lift (f := a ≫ g) (g := g)
          (pullback.fst (pullback.snd (a ≫ g) g ≫ g) g ≫ φ)
          (pullback.snd (pullback.snd (a ≫ g) g ≫ g) g)
          (by rw [Category.assoc, reassoc_of% hφ, pullback.condition]) =
          pullback.lift (f := a ≫ g) (g := g) (y ≫ t γ₁) s
            (by rw [Category.assoc, reassoc_of% ha, hTg, ← hzs, ← reassoc_of% hγ₁, hTg]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← hzφ, hz, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hs]
      have e₂ : w ≫ pullback.lift (f := a ≫ g) (g := g)
          (pullback.fst (pullback.snd (a ≫ g) g ≫ g) g ≫ pullback.fst (a ≫ g) g)
          (pullback.snd (pullback.snd (a ≫ g) g ≫ g) g)
          (by simp only [Category.assoc, pullback.condition]) =
          pullback.lift (f := a ≫ g) (g := g) y s
            (by rw [← hzs, ← reassoc_of% hγ₁, hTg]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hy, hz, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hs]
      have E₁ := hev (y ≫ t γ₁) s (by
        rw [Category.assoc, reassoc_of% ha, hTg, ← hzs, ← reassoc_of% hγ₁, hTg]) γ₂ (by
          rw [← hγ₂, Category.assoc, reassoc_of% ha]; simp only [Category.assoc])
      have E₂ := hev y s (by rw [← hzs, ← reassoc_of% hγ₁, hTg]) (γ₁ * γ₂)
        (by rw [← hγ₂, hT.map_mul]; simp only [Category.assoc])
      rw [← e₁, Category.assoc, Category.assoc y] at E₁
      rw [← e₂, Category.assoc, ht.map_mul] at E₂
      exact E₁.trans E₂.symm

end Descent

include hsec in
/-- **IX.5.8**, first part. Let a finite group `Γ` act on `S'`, and let `g : S' ⟶ S` be the quotient
as in V.1.3: `g` is affine, invariant, and `𝒪_S` is the sheaf of invariants of `g_* 𝒪_{S'}`. Suppose
that `g` is an effective descent morphism for étale coverings (see IX.4.7, IX.4.9, IX.4.12). Then
the inverse image is an equivalence from the étale coverings of `S` to those of `S'` with
an action of `Γ`, compatible with the action on `S'`, whose inertia groups act trivially on the
fibres.

SGA says "étale coverings of `S'`" for the first category; this is a misprint for `S`. -/
theorem isEquivalence_quotientCoverings [UniversallySubmersive g]
    (hg : IsEffectiveDescentMorphism g etaleCovering) :
    (ObjectProperty.lift (EquivariantCovering.IsInertial (T := T)) (quotientCoverings hT hTg)
      (isInertial_quotientCoverings hT hTg)).IsEquivalence := by
  have := faithful_quotientCoverings hT hTg
  have := full_quotientCoverings hT hTg hsec
  have h₃ : (ObjectProperty.lift (EquivariantCovering.IsInertial (T := T))
      (quotientCoverings hT hTg) (isInertial_quotientCoverings hT hTg)).EssSurj := by
    refine ⟨fun ⟨E, hE⟩ ↦ ?_⟩
    let a : E.X.left ⟶ S' := E.X.hom
    have : Etale a := E.X.prop.2
    obtain ⟨D, hD⟩ := exists_descentDatum hT hTg hsec a E.act_hom E.isRightAction hE
    obtain ⟨X, b, v, hb, hv, hact⟩ := hg.2 a D E.X.prop
    let Xo : FEt S := MorphismProperty.Over.mk ⊤ b hb
    let e : (FEt.pullback g).obj Xo ≅ E.X :=
      MorphismProperty.Over.isoMk hv.isoPullback.symm hv.isoPullback_inv_snd
    have he₁ : hv.isoPullback.inv ≫ v = pullback.fst b g := hv.isoPullback_inv_fst
    have he₂ : hv.isoPullback.inv ≫ a = pullback.snd b g := hv.isoPullback_inv_snd
    have hv' (γ : Γ) : E.act γ ≫ v = v := by
      have h : E.act γ ≫ v = (𝟙 _ ≫ E.act γ) ≫ v := by rw [Category.id_comp]
      rw [h, ← hD (𝟙 _) γ, Category.assoc _ D.act v, hact, pullback.lift_fst_assoc,
        Category.id_comp]
    have hcomm (γ : Γ) : pullbackAct hTg b γ ≫ hv.isoPullback.inv =
        hv.isoPullback.inv ≫ E.act γ := by
      refine hv.hom_ext ?_ ?_
      · rw [Category.assoc, he₁, pullbackAct_fst, Category.assoc, hv', he₁]
      · rw [Category.assoc, he₂, pullbackAct_snd, Category.assoc,
          show E.act γ ≫ a = a ≫ T γ from E.act_hom γ, reassoc_of% he₂]
    exact ⟨Xo, ⟨ObjectProperty.isoMk _ (EquivariantCovering.isoMk e hcomm)⟩⟩
  exact { }

end Equivalence

/-- **IX.5.8**, first part, when the quotient map `g` is finite and of finite presentation, for
instance when `S'` is of finite type over a noetherian scheme on which `Γ` acts trivially
(V.1.5). -/
theorem isEquivalence_quotientCoverings_of_isFinite [Finite Γ] [IsFinite g] [Surjective g]
    [LocallyOfFinitePresentation g] (hsec : ∀ U, SectionsAreInvariant T g hTg U) :
    (ObjectProperty.lift (EquivariantCovering.IsInertial (T := T)) (quotientCoverings hT hTg)
      (isInertial_quotientCoverings hT hTg)).IsEquivalence :=
  isEquivalence_quotientCoverings hT hTg hsec
    (isEffectiveDescentMorphism_of_isProper_of_locallyOfFinitePresentation g)

end SGA.SGA1.ExposeIX
