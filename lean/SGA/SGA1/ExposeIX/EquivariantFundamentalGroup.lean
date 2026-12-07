/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EquivariantCoveringGalois
import SGA.SGA1.ExposeIX.FundamentalGroupMap
import SGA.SGA1.ExposeV.FundamentalGroupCovering
import SGA.SGA1.ExposeV.GaloisCategories
import SGA.SGA1.ExposeV.QuotientDescent

/-!
# SGA 1, IX.5.8: the exact sequence `e → π₁(S', a') → π₁(S', Γ; a') → Γ → e`

Let a finite group `Γ` act on a connected scheme `S'`, and let `a'` be a geometric point of `S'`.
The group `G = π₁(S', Γ; a')` is the group of automorphisms of the fibre functor `X' ↦ X'_{a'}` on
the Galois category of étale coverings of `S'` with a compatible action of `Γ`.

* `EquivariantCovering.induced`: the covering `X × Γ` induced by an étale covering `X` of `S'`; this
  is the left adjoint of the functor which forgets the action (`EquivariantCovering.adjunction`);
* `equivariantFundamentalGroup`: the group `G`;
* `toGroup`: the homomorphism `G → Γ`; `continuous_toGroup`, `surjective_toGroup`;
* `ofFundamentalGroup`: the homomorphism `π₁(S', a') → G`; `injective_ofFundamentalGroup`;
* `range_ofFundamentalGroup`: its image is the kernel of `G → Γ`.

SGA deduces the sequence from V.6.13 with the covering `S' × Γ` of `S'`. This is also what we do:
`π₁(S', a')` is the stabilizer in `G` of a point of the fibre of `S' × Γ`, and `G` acts on this
fibre through `Γ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV

variable {S' : Scheme.{u}} {Γ : Type u} [Group Γ] {T : Γ → (S' ⟶ S')}

namespace EquivariantCovering

section Induced

variable [Finite Γ] (hT : IsRightAction T)

include hT in
lemma finiteEtaleHom_inducedDesc (X : FEt S') :
    finiteEtaleHom (Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ : sumCopies X.left Γ ⟶ S') := by
  have h (γ : Γ) : finiteEtaleHom (X.toBase ≫ T γ) := (twist hT γ X).prop
  exact ⟨isFinite_sigmaDesc _ fun γ ↦ (h γ).1, IsZariskiLocalAtSource.sigmaDesc fun γ ↦ (h γ).2⟩

/-- IX.5.8: the equivariant covering `X × Γ` induced by an étale covering `X`. The structure map is
`(x, γ) ↦ x γ`, and `Γ` acts by right translations on the second factor. -/
noncomputable def induced (X : FEt S') : EquivariantCovering T where
  X := MorphismProperty.Over.mk ⊤ (Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ : sumCopies X.left Γ ⟶ S')
    (finiteEtaleHom_inducedDesc hT X)
  act := sumCopiesRightAction X.left Γ
  isRightAction := isRightAction_sumCopiesRightAction X.left Γ
  act_hom γ := by
    change sumCopiesRightAction X.left Γ γ ≫ (Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ) =
      (Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ) ≫ T γ
    refine Sigma.hom_ext _ _ fun e ↦ ?_
    rw [ι_sumCopiesRightAction_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc, hT.map_mul, Category.assoc]

/-- The inclusion of the component of `1`. -/
noncomputable def inducedUnit (X : FEt S') : X ⟶ (induced hT X).X :=
  MorphismProperty.Over.homMk (Sigma.ι (fun _ : Γ ↦ X.left) 1) (by
    change Sigma.ι (fun _ : Γ ↦ X.left) 1 ≫ (Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ) = X.toBase
    rw [Sigma.ι_desc, hT.map_one]
    exact Category.comp_id _)

/-- The map `X × Γ ⟶ E`, `(x, γ) ↦ f(x) γ`, given by a map `f : X ⟶ E`. -/
noncomputable def inducedDesc {X : FEt S'} {E : EquivariantCovering T} (f : X ⟶ E.X) :
    induced hT X ⟶ E :=
  ⟨MorphismProperty.Over.homMk (Sigma.desc fun γ : Γ ↦ f.left ≫ E.act γ) (by
      change (Sigma.desc fun γ : Γ ↦ f.left ≫ E.act γ) ≫ E.X.toBase =
        Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ
      refine Sigma.hom_ext _ _ fun γ ↦ ?_
      have h : E.act γ ≫ E.X.toBase = E.X.toBase ≫ T γ := E.act_hom γ
      have h' : f.left ≫ E.X.toBase = X.toBase := MorphismProperty.Over.w f
      rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Category.assoc, h, ← Category.assoc, h']),
    fun δ ↦ by
      change sumCopiesRightAction X.left Γ δ ≫ (Sigma.desc fun γ : Γ ↦ f.left ≫ E.act γ) =
        (Sigma.desc fun γ : Γ ↦ f.left ≫ E.act γ) ≫ E.act δ
      refine Sigma.hom_ext _ _ fun γ ↦ ?_
      rw [ι_sumCopiesRightAction_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc,
        E.isRightAction.map_mul, Category.assoc]⟩

lemma inducedUnit_inducedDesc {X : FEt S'} {E : EquivariantCovering T} (f : X ⟶ E.X) :
    inducedUnit hT X ≫ Hom.hom (inducedDesc hT f) = f := by
  apply MorphismProperty.Over.Hom.ext
  change Sigma.ι (fun _ : Γ ↦ X.left) 1 ≫ (Sigma.desc fun γ : Γ ↦ f.left ≫ E.act γ) = f.left
  rw [Sigma.ι_desc, E.isRightAction.map_one]
  exact Category.comp_id _

/-- The underlying morphism of a map `X × Γ ⟶ E`, as a map from a sum of copies of `X`. -/
noncomputable def inducedBase {X : FEt S'} {E : EquivariantCovering T} (k : induced hT X ⟶ E) :
    sumCopies X.left Γ ⟶ E.X.left := base k

lemma ι_inducedBase {X : FEt S'} {E : EquivariantCovering T} (k : induced hT X ⟶ E) (γ : Γ) :
    Sigma.ι (fun _ : Γ ↦ X.left) γ ≫ inducedBase hT k =
      (Sigma.ι (fun _ : Γ ↦ X.left) 1 ≫ inducedBase hT k) ≫ E.act γ := by
  have h3 : sumCopiesRightAction X.left Γ γ ≫ inducedBase hT k = inducedBase hT k ≫ E.act γ :=
    act_base k γ
  rw [Category.assoc, ← h3, ι_sumCopiesRightAction_assoc, one_mul]

lemma inducedDesc_ext {X : FEt S'} {E : EquivariantCovering T} {f f' : induced hT X ⟶ E}
    (h : inducedUnit hT X ≫ Hom.hom f = inducedUnit hT X ≫ Hom.hom f') : f = f' := by
  apply hom_ext_left
  change inducedBase hT f = inducedBase hT f'
  have h1 : Sigma.ι (fun _ : Γ ↦ X.left) 1 ≫ inducedBase hT f =
      Sigma.ι (fun _ : Γ ↦ X.left) 1 ≫ inducedBase hT f' := congrArg (fun k ↦ k.left) h
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  rw [ι_inducedBase hT f γ, ι_inducedBase hT f' γ, h1]

/-- The functor `X ↦ X × Γ`. -/
noncomputable def inducedFunctor : FEt S' ⥤ EquivariantCovering T where
  obj := induced hT
  map f := inducedDesc hT (f ≫ inducedUnit hT _)
  map_id X := inducedDesc_ext hT (by
    rw [inducedUnit_inducedDesc, Category.id_comp]
    exact (Category.comp_id _).symm)
  map_comp {X Y Z} f g := inducedDesc_ext hT (by
    have h : Hom.hom (inducedDesc hT (f ≫ inducedUnit hT Y) ≫
      inducedDesc hT (g ≫ inducedUnit hT Z)) = Hom.hom (inducedDesc hT (f ≫ inducedUnit hT Y)) ≫
        Hom.hom (inducedDesc hT (g ≫ inducedUnit hT Z)) := rfl
    rw [inducedUnit_inducedDesc, h, ← Category.assoc, inducedUnit_inducedDesc, Category.assoc,
      Category.assoc, inducedUnit_inducedDesc])

/-- The maps `X × Γ ⟶ E` are the maps `X ⟶ E`. -/
noncomputable def inducedHomEquiv (X : FEt S') (E : EquivariantCovering T) :
    (induced hT X ⟶ E) ≃ (X ⟶ E.X) where
  toFun f := inducedUnit hT X ≫ Hom.hom f
  invFun f := inducedDesc hT f
  left_inv _ := inducedDesc_ext hT (inducedUnit_inducedDesc hT _)
  right_inv f := inducedUnit_inducedDesc hT f

lemma inducedDesc_comp_left {X Y : FEt S'} {E : EquivariantCovering T} (f : X ⟶ Y)
    (g : Y ⟶ E.X) : inducedDesc hT (f ≫ g) =
      (inducedFunctor hT).map f ≫ inducedDesc hT g := by
  refine inducedDesc_ext hT ?_
  have h : Hom.hom ((inducedFunctor hT).map f ≫ inducedDesc hT g) =
    Hom.hom (inducedDesc hT (f ≫ inducedUnit hT Y)) ≫ Hom.hom (inducedDesc hT g) := rfl
  rw [inducedUnit_inducedDesc, h, ← Category.assoc, inducedUnit_inducedDesc, Category.assoc,
    inducedUnit_inducedDesc]

/-- IX.5.8: the functor `X ↦ X × Γ` is left adjoint to the functor which forgets the action. -/
noncomputable def adjunction : inducedFunctor hT ⊣ forget T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X E ↦ inducedHomEquiv hT X E
      homEquiv_naturality_left_symm := fun f g ↦ inducedDesc_comp_left hT f g
      homEquiv_naturality_right := fun {X _ _} f g ↦
        (Category.assoc (inducedUnit hT X) (Hom.hom f) (Hom.hom g)).symm }

lemma adjunction_unit_app (X : FEt S') : (adjunction hT).unit.app X = inducedUnit hT X :=
  Category.comp_id (inducedUnit hT X)

end Induced

end EquivariantCovering

section FundamentalGroup

open EquivariantCovering

variable [Finite Γ] (hT : IsRightAction T) [ConnectedSpace S'] (Ω : Type u) [Field Ω]
  [IsAlgClosed Ω] (a : Spec (.of Ω) ⟶ S')

variable (T) in
/-- IX.5.8: the group `π₁(S', Γ; a')` of automorphisms of the functor `X' ↦ X'_{a'}` on the étale
coverings of `S'` with a compatible action of `Γ`, with its usual topology. -/
abbrev equivariantFundamentalGroup : Type _ := Aut (fiber T Ω a)

variable (T) in
/-- IX.5.8: the homomorphism `π₁(S', a') → π₁(S', Γ; a')`. -/
noncomputable def ofFundamentalGroup :
    etaleFundamentalGroup Ω a →* equivariantFundamentalGroup T Ω a :=
  ExposeV.autMap (forget T) (Iso.refl _)

/-- The covering `S'` of `S'`. -/
noncomputable abbrev trivialCovering (S' : Scheme.{u}) : FEt S' :=
  MorphismProperty.Over.mk ⊤ (𝟙 S') ⟨inferInstance, inferInstance⟩

/-- The point `a'` of the fibre of the covering `S'`. -/
noncomputable def trivialPoint : (FEt.fiber Ω a).obj (trivialCovering S') :=
  fiberMk (trivialCovering S') a (Category.comp_id a)

/-- The point `(a', 1)` of the fibre of `S' × Γ`. -/
noncomputable def inducedPoint : (FEt.fiber Ω a).obj (induced hT (trivialCovering S')).X :=
  (FEt.fiber Ω a).map (inducedUnit hT (trivialCovering S')) (trivialPoint Ω a)

lemma eq_of_comp_sigmaι_eq {Y : Scheme.{u}} {E : Type u} {Ω : Type u} [Field Ω] {e e' : E}
    {y y' : Spec (.of Ω) ⟶ Y}
    (h : y ≫ Sigma.ι (fun _ : E ↦ Y) e = y' ≫ Sigma.ι (fun _ : E ↦ Y) e') : e = e' := by
  obtain ⟨t⟩ : Nonempty (Spec (CommRingCat.of Ω)) := inferInstance
  exact eq_of_sigmaι_apply_eq (Y := Y) (y := y t) (y' := y' t) (congrArg (fun f ↦ f t) h)

omit [Group Γ] [Finite Γ] [ConnectedSpace S'] [IsAlgClosed Ω] in
/-- A point of `X × Γ` over `a'` is `(x, γ)` with `x γ = a'`. -/
lemma exists_eq_comp_sigmaι {X : FEt S'} (w : Spec (.of Ω) ⟶ sumCopies X.left Γ)
    (hw : w ≫ (Sigma.desc fun γ : Γ ↦ X.toBase ≫ T γ) = a) :
    ∃ (γ : Γ) (x : Spec (.of Ω) ⟶ X.left), w = x ≫ Sigma.ι (fun _ : Γ ↦ X.left) γ ∧
      (x ≫ X.toBase) ≫ T γ = a := by
  obtain ⟨γ, x, hx⟩ := exists_comp_sigmaι_eq w
  refine ⟨γ, x, hx.symm, ?_⟩
  rw [← hw, ← hx, Category.assoc, Category.assoc, Sigma.ι_desc]

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma fiberPoint_trivialPoint : FEt.fiberPoint Ω (trivialPoint Ω a) = a :=
  fiberPoint_fiberMk _ _ _

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma eq_trivialPoint (x : (FEt.fiber Ω a).obj (trivialCovering S')) : x = trivialPoint Ω a := by
  apply FEt.fiber_ext_point
  rw [fiberPoint_trivialPoint]
  have h := FEt.fiberPoint_comp Ω x
  generalize FEt.fiberPoint Ω x = y at h ⊢
  exact (Category.comp_id y).symm.trans h

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma fiberPoint_map_inducedUnit (X : FEt S') (x : (FEt.fiber Ω a).obj X) :
    FEt.fiberPoint Ω ((FEt.fiber Ω a).map (inducedUnit hT X) x) =
      FEt.fiberPoint Ω x ≫ Sigma.ι (fun _ : Γ ↦ X.left) 1 :=
  FEt.fiberPoint_map Ω (inducedUnit hT X) x

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma fiberPoint_inducedPoint :
    FEt.fiberPoint Ω (inducedPoint hT Ω a) = a ≫ Sigma.ι (fun _ : Γ ↦ S') 1 := by
  rw [inducedPoint, fiberPoint_map_inducedUnit, fiberPoint_trivialPoint]
  rfl

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
/-- A point of the fibre of `X × Γ` is `(x, γ)` with `x γ = a'`. -/
lemma exists_fiberPoint_induced {X : FEt S'} (z : (FEt.fiber Ω a).obj (induced hT X).X) :
    ∃ (γ : Γ) (x : Spec (.of Ω) ⟶ X.left), FEt.fiberPoint Ω z =
      x ≫ Sigma.ι (fun _ : Γ ↦ X.left) γ ∧ (x ≫ X.toBase) ≫ T γ = a := by
  have h := FEt.fiberPoint_comp Ω z
  generalize FEt.fiberPoint Ω z = w at h ⊢
  exact exists_eq_comp_sigmaι Ω a w h

/-- The map `X × Γ ⟶ S' × Γ`. -/
noncomputable def inducedToTrivial (X : FEt S') : induced hT X ⟶ induced hT (trivialCovering S') :=
  (inducedFunctor hT).map (MorphismProperty.Over.homMk X.toBase (Category.comp_id X.toBase))

/-- The underlying morphism of `X × Γ ⟶ S' × Γ`. -/
noncomputable def inducedToTrivialBase (X : FEt S') : sumCopies X.left Γ ⟶ sumCopies S' Γ :=
  Sigma.desc fun γ : Γ ↦
    (X.toBase ≫ Sigma.ι (fun _ : Γ ↦ S') 1) ≫ sumCopiesRightAction S' Γ γ

omit [Finite Γ] [ConnectedSpace S'] in
lemma ι_inducedToTrivialBase (X : FEt S') (γ : Γ) :
    Sigma.ι (fun _ : Γ ↦ X.left) γ ≫ inducedToTrivialBase X =
      X.toBase ≫ Sigma.ι (fun _ : Γ ↦ S') γ := by
  rw [inducedToTrivialBase, Sigma.ι_desc, Category.assoc, ι_sumCopiesRightAction, one_mul]

omit [Finite Γ] [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma comp_ι_inducedToTrivialBase (X : FEt S') (γ : Γ) (y : Spec (.of Ω) ⟶ X.left) :
    (y ≫ Sigma.ι (fun _ : Γ ↦ X.left) γ) ≫ inducedToTrivialBase X =
      (y ≫ X.toBase) ≫ Sigma.ι (fun _ : Γ ↦ S') γ := by
  rw [Category.assoc, ι_inducedToTrivialBase, Category.assoc]

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma fiberPoint_map_inducedToTrivial (X : FEt S') (z : (FEt.fiber Ω a).obj (induced hT X).X) :
    FEt.fiberPoint Ω ((FEt.fiber Ω a).map (Hom.hom (inducedToTrivial hT X)) z) =
      FEt.fiberPoint Ω z ≫ inducedToTrivialBase X :=
  FEt.fiberPoint_map Ω (Hom.hom (inducedToTrivial hT X)) z

/-- The inclusion of the fibre of `X` in the fibre of `X × Γ`, as the component of `1`. -/
noncomputable def fiberInclusion : FEt.fiber Ω a ⟶ inducedFunctor hT ⋙ fiber T Ω a where
  app X := (FEt.fiber Ω a).map (inducedUnit hT X)
  naturality X Y f := by
    have h : f ≫ inducedUnit hT Y =
        inducedUnit hT X ≫ Hom.hom (inducedDesc hT (f ≫ inducedUnit hT Y)) :=
      (inducedUnit_inducedDesc hT (f ≫ inducedUnit hT Y)).symm
    have h' := congrArg (FEt.fiber Ω a).map h
    rw [Functor.map_comp] at h'
    exact h'.trans ((FEt.fiber Ω a).map_comp _ _)

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma counit_fiberInclusion (E : EquivariantCovering T) (x : (FEt.fiber Ω a).obj E.X) :
    x = (FEt.fiber Ω a).map (show (induced hT E.X).X ⟶ E.X from
      Hom.hom ((adjunction hT).counit.app E)) ((FEt.fiber Ω a).map (inducedUnit hT E.X) x) := by
  obtain ⟨c, hc⟩ : ∃ c : (induced hT E.X).X ⟶ E.X,
    c = Hom.hom ((adjunction hT).counit.app E) := ⟨_, rfl⟩
  have h : inducedUnit hT E.X ≫ c = 𝟙 E.X := by
    rw [hc, ← adjunction_unit_app]
    exact (adjunction hT).right_triangle_components E
  have h2 : (FEt.fiber Ω a).map c ((FEt.fiber Ω a).map (inducedUnit hT E.X) x) = x := by
    rw [← FintypeCat.comp_apply, ← Functor.map_comp, h, CategoryTheory.Functor.map_id,
      FintypeCat.id_apply]
  rw [hc] at h2
  exact h2.symm

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma injective_fiberInclusion (X : FEt S') :
    Function.Injective ((FEt.fiber Ω a).map (inducedUnit hT X)) := by
  intro x y hxy
  apply FEt.fiber_ext_point
  have h1 := congrArg (FEt.fiberPoint Ω) hxy
  rw [fiberPoint_map_inducedUnit, fiberPoint_map_inducedUnit] at h1
  exact (cancel_mono (Sigma.ι (fun _ : Γ ↦ X.left) 1)).1 h1

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma map_inducedToTrivial_fiberInclusion (X : FEt S') (x : (FEt.fiber Ω a).obj X) :
    (FEt.fiber Ω a).map (Hom.hom (inducedToTrivial hT X))
      ((FEt.fiber Ω a).map (inducedUnit hT X) x) = inducedPoint hT Ω a := by
  apply FEt.fiber_ext_point
  have h := FEt.fiberPoint_comp Ω x
  rw [fiberPoint_inducedPoint, fiberPoint_map_inducedToTrivial, fiberPoint_map_inducedUnit]
  generalize FEt.fiberPoint Ω x = y at h ⊢
  have h' : y ≫ X.toBase = a := h
  exact (comp_ι_inducedToTrivialBase Ω X 1 y).trans (by rw [h'])

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma exists_fiberInclusion_eq (X : FEt S') (z : (FEt.fiber Ω a).obj (induced hT X).X)
    (hz : (FEt.fiber Ω a).map (Hom.hom (inducedToTrivial hT X)) z = inducedPoint hT Ω a) :
    ∃ x, (FEt.fiber Ω a).map (inducedUnit hT X) x = z := by
  obtain ⟨γ, x, hx, hxa⟩ := exists_fiberPoint_induced hT Ω a z
  have h1 := congrArg (FEt.fiberPoint Ω) hz
  rw [fiberPoint_inducedPoint, fiberPoint_map_inducedToTrivial, hx] at h1
  obtain rfl : γ = 1 :=
    eq_of_comp_sigmaι_eq ((comp_ι_inducedToTrivialBase Ω X γ x).symm.trans h1)
  rw [hT.map_one] at hxa
  refine ⟨fiberMk X x ((Category.comp_id _).symm.trans hxa), ?_⟩
  apply FEt.fiber_ext_point
  rw [fiberPoint_map_inducedUnit, fiberPoint_fiberMk, hx]

/-- The point `(a', 1)` of the fibre of the equivariant covering `S' × Γ`. -/
noncomputable abbrev trivialFiberPoint :
    ((fiber T Ω a).obj (induced hT (trivialCovering S'))).obj :=
  inducedPoint hT Ω a

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
include hT in
/-- **IX.5.8**: `π₁(S', a') → π₁(S', Γ; a')` is injective, and its image is the stabilizer of the
point `(a', 1)` of the fibre of `S' × Γ`. -/
theorem injective_and_range_ofFundamentalGroup :
    Function.Injective (ofFundamentalGroup T Ω a) ∧
      (ofFundamentalGroup T Ω a).range =
        MulAction.stabilizer (equivariantFundamentalGroup T Ω a) (trivialFiberPoint hT Ω a) := by
  have he : ∀ (E : EquivariantCovering T) (x : (FEt.fiber Ω a).obj ((forget T).obj E)),
      (Iso.refl (fiber T Ω a)).hom.app E x = (fiber T Ω a).map ((adjunction hT).counit.app E)
        ((fiberInclusion hT Ω a).app ((forget T).obj E) x) := fun E x ↦
    counit_fiberInclusion hT Ω a E x
  have hi : ∀ X, Function.Injective ((fiberInclusion hT Ω a).app X) := fun X ↦
    injective_fiberInclusion hT Ω a X
  have hq : ∀ (X : FEt S') (x : (FEt.fiber Ω a).obj X), (fiber T Ω a).map (inducedToTrivial hT X)
      ((fiberInclusion hT Ω a).app X x) = trivialFiberPoint hT Ω a := fun X x ↦
    map_inducedToTrivial_fiberInclusion hT Ω a X x
  have hf : ∀ (X : FEt S') (z : (fiber T Ω a).obj ((inducedFunctor hT).obj X)),
      (fiber T Ω a).map (inducedToTrivial hT X) z = trivialFiberPoint hT Ω a →
        ∃ x, (fiberInclusion hT Ω a).app X x = z := fun X z hz ↦
    exists_fiberInclusion_eq hT Ω a X z hz
  have hs : Subsingleton ((FEt.fiber Ω a).obj (trivialCovering S')) :=
    ⟨fun x y ↦ (eq_trivialPoint Ω a x).trans (eq_trivialPoint Ω a y).symm⟩
  have key := injective_autMap_and_range_eq_stabilizer (adjunction hT) (fiberInclusion hT Ω a)
    (Iso.refl (fiber T Ω a)) he hi (trivialFiberPoint hT Ω a) (inducedToTrivial hT) hq hf
    (trivialCovering S') (trivialPoint Ω a)
  exact key

section Principal

/-- The automorphism `(s, γ) ↦ (s δ, δ⁻¹ γ)` of `S' × Γ`, as a morphism of schemes. -/
noncomputable def principalBase (T : Γ → (S' ⟶ S')) (δ : Γ) : sumCopies S' Γ ⟶ sumCopies S' Γ :=
  Sigma.desc fun γ : Γ ↦ T δ ≫ Sigma.ι (fun _ : Γ ↦ S') (δ⁻¹ * γ)

omit [Finite Γ] [ConnectedSpace S'] in
@[reassoc]
lemma ι_principalBase (δ γ : Γ) : Sigma.ι (fun _ : Γ ↦ S') γ ≫ principalBase T δ =
    T δ ≫ Sigma.ι (fun _ : Γ ↦ S') (δ⁻¹ * γ) :=
  Sigma.ι_desc _ _

include hT in
omit [Finite Γ] [ConnectedSpace S'] in
lemma principalBase_desc (δ : Γ) :
    principalBase T δ ≫ (Sigma.desc fun γ : Γ ↦ 𝟙 S' ≫ T γ) =
      Sigma.desc fun γ : Γ ↦ 𝟙 S' ≫ T γ := by
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  rw [ι_principalBase_assoc, Sigma.ι_desc, Sigma.ι_desc, Category.id_comp, Category.id_comp,
    ← hT.map_mul, mul_inv_cancel_left]

omit [Finite Γ] [ConnectedSpace S'] in
lemma principalBase_rightAction (δ ε : Γ) :
    sumCopiesRightAction S' Γ ε ≫ principalBase T δ =
      principalBase T δ ≫ sumCopiesRightAction S' Γ ε := by
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  rw [ι_sumCopiesRightAction_assoc, ι_principalBase, ι_principalBase_assoc,
    ι_sumCopiesRightAction, mul_assoc]

include hT in
omit [Finite Γ] [ConnectedSpace S'] in
lemma principalBase_one : principalBase T 1 = 𝟙 (sumCopies S' Γ) := by
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  rw [ι_principalBase, hT.map_one, Category.id_comp, inv_one, one_mul, Category.comp_id]

include hT in
omit [Finite Γ] [ConnectedSpace S'] in
lemma principalBase_mul (δ ε : Γ) :
    principalBase T (δ * ε) = principalBase T δ ≫ principalBase T ε := by
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  rw [ι_principalBase, ι_principalBase_assoc, ι_principalBase, hT.map_mul, Category.assoc,
    mul_inv_rev, mul_assoc]

/-- The automorphism `(s, γ) ↦ (s δ, δ⁻¹ γ)` of the equivariant covering `S' × Γ`. -/
noncomputable def principalHom (δ : Γ) :
    induced hT (trivialCovering S') ⟶ induced hT (trivialCovering S') :=
  ⟨MorphismProperty.Over.homMk (principalBase T δ) (principalBase_desc hT δ),
    fun ε ↦ principalBase_rightAction δ ε⟩

omit [ConnectedSpace S'] in
lemma principalHom_one : principalHom hT 1 = 𝟙 (induced hT (trivialCovering S')) :=
  hom_ext_left (principalBase_one hT)

omit [ConnectedSpace S'] in
lemma principalHom_mul (δ ε : Γ) :
    principalHom hT (δ * ε) = principalHom hT δ ≫ principalHom hT ε :=
  hom_ext_left (principalBase_mul hT δ ε)

/-- IX.5.8: the right action of `Γ` on the equivariant covering `S' × Γ`. -/
noncomputable def principalAction : Γ →* (Aut (induced hT (trivialCovering S')))ᵐᵒᵖ where
  toFun δ := MulOpposite.op
    { hom := principalHom hT δ
      inv := principalHom hT δ⁻¹
      hom_inv_id := by rw [← principalHom_mul, mul_inv_cancel, principalHom_one]
      inv_hom_id := by rw [← principalHom_mul, inv_mul_cancel, principalHom_one] }
  map_one' := congrArg MulOpposite.op (Iso.ext (principalHom_one hT))
  map_mul' δ ε := congrArg MulOpposite.op (Iso.ext (principalHom_mul hT δ ε))

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma fiberPoint_map_principalHom (δ : Γ)
    (z : (FEt.fiber Ω a).obj (induced hT (trivialCovering S')).X) :
    FEt.fiberPoint Ω ((FEt.fiber Ω a).map (Hom.hom (principalHom hT δ)) z) =
      FEt.fiberPoint Ω z ≫ principalBase T δ :=
  FEt.fiberPoint_map Ω (Hom.hom (principalHom hT δ)) z

omit [Finite Γ] [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma comp_ι_principalBase (δ γ : Γ) (x : Spec (.of Ω) ⟶ S') :
    (x ≫ Sigma.ι (fun _ : Γ ↦ S') γ) ≫ principalBase T δ =
      (x ≫ T δ) ≫ Sigma.ι (fun _ : Γ ↦ S') (δ⁻¹ * γ) := by
  rw [Category.assoc, ι_principalBase, Category.assoc]

include hT in
omit [Finite Γ] [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma eq_comp_inv {γ : Γ} {x : Spec (.of Ω) ⟶ S'} (h : x ≫ T γ = a) : x = a ≫ T γ⁻¹ := by
  rw [← h, Category.assoc, ← hT.map_mul, mul_inv_cancel, hT.map_one, Category.comp_id]

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
/-- A point of the fibre of `S' × Γ` is `(a' γ⁻¹, γ)`. -/
lemma exists_fiberPoint_trivial (z : (FEt.fiber Ω a).obj (induced hT (trivialCovering S')).X) :
    ∃ γ : Γ, FEt.fiberPoint Ω z = (a ≫ T γ⁻¹) ≫ Sigma.ι (fun _ : Γ ↦ S') γ := by
  obtain ⟨γ, x, hx, hxa⟩ := exists_fiberPoint_induced hT Ω a z
  have h1 : (show Spec (.of Ω) ⟶ S' from x) ≫ T γ = a :=
    (congrArg (· ≫ T γ) (Category.comp_id x).symm).trans hxa
  exact ⟨γ, hx.trans (congrArg (· ≫ Sigma.ι (fun _ : Γ ↦ S') γ) (eq_comp_inv hT Ω a h1))⟩

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma fiberPoint_map_principalHom_eq (δ γ : Γ)
    (z : (FEt.fiber Ω a).obj (induced hT (trivialCovering S')).X)
    (hz : FEt.fiberPoint Ω z = (a ≫ T γ⁻¹) ≫ Sigma.ι (fun _ : Γ ↦ S') γ) :
    FEt.fiberPoint Ω ((FEt.fiber Ω a).map (Hom.hom (principalHom hT δ)) z) =
      (a ≫ T (δ⁻¹ * γ)⁻¹) ≫ Sigma.ι (fun _ : Γ ↦ S') (δ⁻¹ * γ) := by
  rw [fiberPoint_map_principalHom, hz]
  have h : (a ≫ T γ⁻¹) ≫ T δ = a ≫ T (δ⁻¹ * γ)⁻¹ := by
    rw [Category.assoc, ← hT.map_mul, mul_inv_rev, inv_inv]
  exact (comp_ι_principalBase Ω δ γ (a ≫ T γ⁻¹)).trans
    (congrArg (· ≫ Sigma.ι (fun _ : Γ ↦ S') (δ⁻¹ * γ)) h)

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
/-- `Γ` acts simply transitively on the fibre of `S' × Γ`. -/
lemma isPrincipalHomogeneous_principalAction :
    IsPrincipalHomogeneous (fiber T Ω a) (principalAction hT) := by
  intro z z'
  obtain ⟨γ, hγ⟩ := exists_fiberPoint_trivial hT Ω a z
  obtain ⟨γ', hγ'⟩ := exists_fiberPoint_trivial hT Ω a z'
  have hz (δ : Γ) := fiberPoint_map_principalHom_eq hT Ω a δ γ z hγ
  refine ⟨γ * γ'⁻¹, ?_, fun δ hδ ↦ ?_⟩
  · refine FEt.fiber_ext_point (X := (induced hT (trivialCovering S')).X) Ω ((hz _).trans ?_)
    have h : (γ * γ'⁻¹)⁻¹ * γ = γ' := by rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    rw [hγ', h]
  · have h1 := (hz δ).symm.trans ((congrArg (FEt.fiberPoint Ω
      (X := (induced hT (trivialCovering S')).X)) hδ).trans hγ')
    have h2 : δ⁻¹ * γ = γ' := eq_of_comp_sigmaι_eq h1
    rw [← h2, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- **IX.5.8**: the canonical homomorphism `π₁(S', Γ; a') → Γ`: `σ` is sent to the element `γ` such
that `σ (a', 1) = (a', 1) γ`, for the action of `Γ` on the fibre of `S' × Γ`. -/
noncomputable def toGroup : equivariantFundamentalGroup T Ω a →* Γ :=
  torsorHom (isPrincipalHomogeneous_principalAction hT Ω a) (trivialFiberPoint hT Ω a)

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
lemma continuous_toGroup [TopologicalSpace Γ] [DiscreteTopology Γ] :
    Continuous (toGroup hT Ω a) :=
  continuous_torsorHom _ _

omit [ConnectedSpace S'] [IsAlgClosed Ω] in
/-- **IX.5.8**: exactness at `π₁(S', Γ; a')`: the image of `π₁(S', a')` is the kernel of the
homomorphism `π₁(S', Γ; a') → Γ`. -/
theorem range_ofFundamentalGroup :
    (ofFundamentalGroup T Ω a).range = (toGroup hT Ω a).ker := by
  rw [(injective_and_range_ofFundamentalGroup hT Ω a).2]
  ext σ
  rw [MulAction.mem_stabilizer_iff, MonoidHom.mem_ker, toGroup, torsorHom_eq_iff, map_one]
  have h : (fiber T Ω a).map (1 : (Aut (induced hT (trivialCovering S')))ᵐᵒᵖ).unop.hom
      (trivialFiberPoint hT Ω a) = trivialFiberPoint hT Ω a := by
    change (fiber T Ω a).map (𝟙 _) _ = _
    rw [CategoryTheory.Functor.map_id, FintypeCat.id_apply]
  exact ⟨fun h1 ↦ h.trans h1.symm, fun h1 ↦ (h.symm.trans h1).symm⟩

end Principal

end FundamentalGroup

end SGA.SGA1.ExposeIX
