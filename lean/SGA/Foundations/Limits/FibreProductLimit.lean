/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Fibre products of limits of schemes

Let `F` and `G` be two diagrams of schemes over a fixed scheme `S`, with the same index category. The fibre
products `F i ×_S G i` form a diagram (`Scheme.fibreProductDiagram`). If the index category is nonempty,
its limit is the fibre product over `S` of the limits of `F` and `G` (`Scheme.isLimitFibreProductCone`).

We also show that the transition maps of this diagram are affine if those of `F` and `G` are, and
that its members are quasi-compact and quasi-separated if `S` is affine and the members of `F` and `G` are.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {J : Type u} [Category.{u} J] {S : Scheme.{u}} {F G : J ⥤ Scheme.{u}}
  {f : ∀ i, F.obj i ⟶ S} {g : ∀ i, G.obj i ⟶ S}

/-- The diagram of the fibre products `F i ×_S G i`. -/
noncomputable def fibreProductDiagram (hf : ∀ {i j : J} (k : i ⟶ j), F.map k ≫ f j = f i)
    (hg : ∀ {i j : J} (k : i ⟶ j), G.map k ≫ g j = g i) : J ⥤ Scheme.{u} where
  obj i := pullback (f i) (g i)
  map {i j} k := pullback.lift (pullback.fst (f i) (g i) ≫ F.map k) (pullback.snd (f i) (g i) ≫ G.map k)
    (by rw [Category.assoc, Category.assoc, hf, hg, pullback.condition])
  map_id i := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (by rw [F.map_id, Category.comp_id, Category.id_comp])
    · exact (pullback.lift_snd _ _ _).trans (by rw [G.map_id, Category.comp_id, Category.id_comp])
  map_comp k k' := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      rw [Category.assoc, pullback.lift_fst _ _ _, pullback.lift_fst_assoc _ _ _, F.map_comp,
        Category.assoc]
    · refine (pullback.lift_snd _ _ _).trans ?_
      rw [Category.assoc, pullback.lift_snd _ _ _, pullback.lift_snd_assoc _ _ _, G.map_comp,
        Category.assoc]

variable (hf : ∀ {i j : J} (k : i ⟶ j), F.map k ≫ f j = f i)
  (hg : ∀ {i j : J} (k : i ⟶ j), G.map k ≫ g j = g i)

/-- The first projection `F i ×_S G i ⟶ F i`. -/
noncomputable def fibreProductFst (i : J) : (fibreProductDiagram hf hg).obj i ⟶ F.obj i :=
  pullback.fst (f i) (g i)

/-- The second projection `F i ×_S G i ⟶ G i`. -/
noncomputable def fibreProductSnd (i : J) : (fibreProductDiagram hf hg).obj i ⟶ G.obj i :=
  pullback.snd (f i) (g i)

variable {hf hg} in
lemma fibreProductDiagram_hom_ext {i : J} {T : Scheme.{u}}
    {a b : T ⟶ (fibreProductDiagram hf hg).obj i}
    (h₁ : a ≫ fibreProductFst hf hg i = b ≫ fibreProductFst hf hg i)
    (h₂ : a ≫ fibreProductSnd hf hg i = b ≫ fibreProductSnd hf hg i) : a = b :=
  pullback.hom_ext h₁ h₂

/-- A morphism to `F i ×_S G i`, from its two components. -/
noncomputable def fibreProductLift {i : J} {T : Scheme.{u}} (x : T ⟶ F.obj i) (y : T ⟶ G.obj i)
    (h : x ≫ f i = y ≫ g i) : T ⟶ (fibreProductDiagram hf hg).obj i :=
  pullback.lift x y h

@[reassoc (attr := simp)]
lemma fibreProductLift_fst {i : J} {T : Scheme.{u}} (x : T ⟶ F.obj i) (y : T ⟶ G.obj i)
    (h : x ≫ f i = y ≫ g i) : fibreProductLift hf hg x y h ≫ fibreProductFst hf hg i = x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fibreProductLift_snd {i : J} {T : Scheme.{u}} (x : T ⟶ F.obj i) (y : T ⟶ G.obj i)
    (h : x ≫ f i = y ≫ g i) : fibreProductLift hf hg x y h ≫ fibreProductSnd hf hg i = y :=
  pullback.lift_snd _ _ _

@[reassoc]
lemma fibreProduct_condition (i : J) :
    fibreProductFst hf hg i ≫ f i = fibreProductSnd hf hg i ≫ g i :=
  pullback.condition

@[reassoc (attr := simp)]
lemma fibreProductDiagram_map_fst {i j : J} (k : i ⟶ j) :
    (fibreProductDiagram hf hg).map k ≫ fibreProductFst hf hg j =
      fibreProductFst hf hg i ≫ F.map k :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fibreProductDiagram_map_snd {i j : J} (k : i ⟶ j) :
    (fibreProductDiagram hf hg).map k ≫ fibreProductSnd hf hg j =
      fibreProductSnd hf hg i ≫ G.map k :=
  pullback.lift_snd _ _ _

section Cone

variable (cF : Cone F) (cG : Cone G) {p : cF.pt ⟶ S} {q : cG.pt ⟶ S}
  (hp : ∀ i, cF.π.app i ≫ f i = p) (hq : ∀ i, cG.π.app i ≫ g i = q)

/-- The projection from the fibre product of two cones. -/
noncomputable def fibreProductπ (i : J) : pullback p q ⟶ (fibreProductDiagram hf hg).obj i :=
  pullback.lift (pullback.fst p q ≫ cF.π.app i) (pullback.snd p q ≫ cG.π.app i)
    (by rw [Category.assoc, Category.assoc, hp, hq, pullback.condition])

@[reassoc (attr := simp)]
lemma fibreProductπ_fst (i : J) :
    fibreProductπ hf hg cF cG hp hq i ≫ fibreProductFst hf hg i = pullback.fst p q ≫ cF.π.app i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fibreProductπ_snd (i : J) :
    fibreProductπ hf hg cF cG hp hq i ≫ fibreProductSnd hf hg i = pullback.snd p q ≫ cG.π.app i :=
  pullback.lift_snd _ _ _

/-- The fibre product of two cones, as a cone over the diagram of fibre products. -/
noncomputable abbrev fibreProductCone : Cone (fibreProductDiagram hf hg) where
  pt := pullback p q
  π :=
    { app := fibreProductπ hf hg cF cG hp hq
      naturality := fun i j k ↦ by
        refine (Category.id_comp _).trans (fibreProductDiagram_hom_ext ?_ ?_)
        · rw [Category.assoc, fibreProductDiagram_map_fst, fibreProductπ_fst,
            fibreProductπ_fst_assoc, cF.w]
        · rw [Category.assoc, fibreProductDiagram_map_snd, fibreProductπ_snd,
            fibreProductπ_snd_assoc, cG.w] }

/-- The first projections of a cone over a diagram of fibre products. -/
noncomputable abbrev fstCone (s : Cone (fibreProductDiagram hf hg)) : Cone F where
  pt := s.pt
  π :=
    { app := fun i ↦ s.π.app i ≫ fibreProductFst hf hg i
      naturality := fun i j k ↦ by
        refine (Category.id_comp _).trans ?_
        rw [Category.assoc, ← fibreProductDiagram_map_fst, ← Category.assoc, s.w k] }

/-- The second projections of a cone over a diagram of fibre products. -/
noncomputable abbrev sndCone (s : Cone (fibreProductDiagram hf hg)) : Cone G where
  pt := s.pt
  π :=
    { app := fun i ↦ s.π.app i ≫ fibreProductSnd hf hg i
      naturality := fun i j k ↦ by
        refine (Category.id_comp _).trans ?_
        rw [Category.assoc, ← fibreProductDiagram_map_snd, ← Category.assoc, s.w k] }

variable {cF cG} in
/-- The fibre product over `S` of the limits of `F` and `G` is the limit of the fibre products. -/
noncomputable def isLimitFibreProductCone [Nonempty J] (hF : IsLimit cF) (hG : IsLimit cG) :
    IsLimit (fibreProductCone hf hg cF cG hp hq) where
  lift s := pullback.lift (hF.lift (fstCone hf hg s)) (hG.lift (sndCone hf hg s)) (by
    let i : J := Classical.arbitrary J
    have e₁ : hF.lift (fstCone hf hg s) ≫ p = s.π.app i ≫ fibreProductFst hf hg i ≫ f i := by
      rw [← hp i, ← Category.assoc, hF.fac]
      exact Category.assoc _ _ _
    have e₂ : hG.lift (sndCone hf hg s) ≫ q = s.π.app i ≫ fibreProductSnd hf hg i ≫ g i := by
      rw [← hq i, ← Category.assoc, hG.fac]
      exact Category.assoc _ _ _
    refine e₁.trans (Eq.trans (congrArg (s.π.app i ≫ ·) ?_) e₂.symm)
    exact pullback.condition)
  fac s i := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg _ (fibreProductπ_fst hf hg cF cG hp hq i)).trans ?_)
      rw [pullback.lift_fst_assoc _ _ _]
      exact hF.fac _ i
    · refine (Category.assoc _ _ _).trans ((congrArg _ (fibreProductπ_snd hf hg cF cG hp hq i)).trans ?_)
      rw [pullback.lift_snd_assoc _ _ _]
      exact hG.fac _ i
  uniq s m hm := by
    apply pullback.hom_ext
    · refine hF.hom_ext fun i ↦ ?_
      rw [pullback.lift_fst _ _ _, hF.fac]
      refine Eq.trans ?_ (congrArg (· ≫ fibreProductFst hf hg i) (hm i))
      exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (fibreProductπ_fst hf hg cF cG hp hq i).symm).trans
        (Category.assoc _ _ _).symm)
    · refine hG.hom_ext fun i ↦ ?_
      rw [pullback.lift_snd _ _ _, hG.fac]
      refine Eq.trans ?_ (congrArg (· ≫ fibreProductSnd hf hg i) (hm i))
      exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (fibreProductπ_snd hf hg cF cG hp hq i).symm).trans
        (Category.assoc _ _ _).symm)

end Cone

set_option backward.isDefEq.respectTransparency false in
/-- The transition maps of the diagram of fibre products are affine if those of `F` and `G` are. -/
theorem isAffineHom_fibreProductDiagram_map [∀ {i j : J} (k : i ⟶ j), IsAffineHom (F.map k)]
    [∀ {i j : J} (k : i ⟶ j), IsAffineHom (G.map k)] {i j : J} (k : i ⟶ j) :
    IsAffineHom ((fibreProductDiagram hf hg).map k) := by
  have : (fibreProductDiagram hf hg).map k = pullback.map (f i) (g i) (f j) (g j) (F.map k) (G.map k) (𝟙 S)
      ((Category.comp_id _).trans (hf k).symm) ((Category.comp_id _).trans (hg k).symm) :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  rw [this]
  exact MorphismProperty.pullbackMap (P := (@IsAffineHom : MorphismProperty Scheme.{u})) inferInstance
    inferInstance (hf k).symm (hg k).symm

/-- The members of the diagram of fibre products are quasi-compact if those of `F` and `G` are. -/
theorem compactSpace_fibreProductDiagram_obj [IsAffine S] [∀ i, CompactSpace (F.obj i)]
    [∀ i, CompactSpace (G.obj i)] (i : J) :
    CompactSpace ((fibreProductDiagram hf hg).obj i) := by
  have : QuasiCompact (f i) := inferInstance
  have h : CompactSpace ↥(pullback (f i) (g i)) := inferInstance
  exact h

/-- The members of the diagram of fibre products are quasi-separated if those of `F` and `G` are. -/
theorem quasiSeparatedSpace_fibreProductDiagram_obj [IsAffine S]
    [∀ i, QuasiSeparatedSpace (F.obj i)] [∀ i, QuasiSeparatedSpace (G.obj i)] (i : J) :
    QuasiSeparatedSpace ((fibreProductDiagram hf hg).obj i) := by
  have : QuasiSeparated (f i) := inferInstance
  have h : QuasiSeparatedSpace ↥(pullback (f i) (g i)) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (f i) (g i))
  exact h

end AlgebraicGeometry.Scheme
