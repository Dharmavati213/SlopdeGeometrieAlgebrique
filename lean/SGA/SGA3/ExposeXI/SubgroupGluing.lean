/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupSheaf

/-!
# SGA 3, Exposé XI, 4.1: subgroups of multiplicative type can be glued

Let `G` be an affine group scheme over `S`, of finite type.

* `IsFpqcLocalCondition.isClosedOn_of_sieve`: a condition that defines closed subschemes on the members of an fpqc covering defines a closed
  subscheme.
* `nonempty_iso_of_image_eq`: two subgroups of `G_T` with the same points are isomorphic.
* `isMultSubgroup_of_sieve`: a subgroup functor of `G_T` which is local for the topology fpqc, and locally of multiplicative type, is of multiplicative
  type.
* `isSheaf_multSubgroupFunctor`: the functor of the subgroups of multiplicative type is a sheaf for the topology fpqc (4.1, condition a), first part).
* `small_multSubgroupFunctor`: its sets of sections are small.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

section Condition

variable {B : Scheme.{u}} {P : ∀ ⦃Z : Scheme.{u}⦄, (Z ⟶ B) → Prop}

/-- An fpqc local condition stays local after a base change. -/
lemma IsFpqcLocalCondition.baseChange (hP : IsFpqcLocalCondition P) {B' : Scheme.{u}} (g : B' ⟶ B) :
    IsFpqcLocalCondition (B := B') fun _ p ↦ P (p ≫ g) where
  comp _ _ k p h := by
    rw [Category.assoc]
    exact hP.comp k _ h
  of_mem _ p R hR h := hP.of_mem _ R hR fun Z' k hk ↦ by
    have h1 := h k hk
    rwa [Category.assoc] at h1

/-- If the condition defines closed subschemes of the members of a disjoint union, it defines a closed subscheme of the disjoint union. -/
lemma IsFpqcLocalCondition.isClosedOn_sigma (hP : IsFpqcLocalCondition P) {J : Type u} {X : J → Scheme.{u}} (g : ∀ j, X j ⟶ B)
    (h : ∀ j, IsClosedOn P (g j)) : IsClosedOn P (Sigma.desc g) := by
  have h1 := (hP.baseChange (Sigma.desc g)).isClosedOn fun x ↦ by
    obtain ⟨y, hy⟩ := (sigmaOpenCover X).covers x
    let j : J := (sigmaOpenCover X).idx x
    refine ⟨(Sigma.ι X j).opensRange, X j, (Sigma.ι X j).isoOpensRange.hom, ⟨y, hy⟩, inferInstance, inferInstance, inferInstance, ?_⟩
    obtain ⟨C, c, hc, hC⟩ := h j
    refine ⟨C, c, hc, fun Z p ↦ ?_⟩
    rw [← hC p]
    have e : (p ≫ (Sigma.ι X j).isoOpensRange.hom ≫ (Sigma.ι X j).opensRange.ι) ≫ Sigma.desc g = p ≫ g j := by
      rw [Scheme.Hom.isoOpensRange_hom_ι, Category.assoc, Sigma.ι_desc]
    exact iff_of_eq (congrArg (fun q ↦ P q) e)
  obtain ⟨C, c, hc, hC⟩ := h1
  refine ⟨C, c, hc, fun Z p ↦ ?_⟩
  rw [← hC p, Category.comp_id]

/-- An fpqc local condition that defines closed subschemes on the members of an fpqc covering defines a closed subscheme. -/
theorem IsFpqcLocalCondition.isClosedOn_of_sieve (hP : IsFpqcLocalCondition P) {R : Sieve B} (hR : R ∈ Scheme.fpqcTopology B)
    (h : ∀ ⦃Z : Scheme.{u}⦄ (k : Z ⟶ B), R k → IsClosedOn P k) : IsClosedOn P (𝟙 B) := by
  refine hP.isClosedOn fun b ↦ ?_
  obtain ⟨U, J, _, V, v, hb, -, hv, h1, h2, h3⟩ := exists_fpqc_of_mem hR b
  refine ⟨U, ∐ V, Sigma.desc v, hb, h1, h2, h3, ?_⟩
  have e : Sigma.desc v ≫ U.ι = Sigma.desc fun j ↦ v j ≫ U.ι := Sigma.hom_ext _ _ fun j ↦ by
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
  rw [e]
  exact hP.isClosedOn_sigma _ fun j ↦ h _ (hv j)

end Condition

section Gluing

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

/-- A subgroup of `G_T` factors through another one that contains its points. -/
lemma exists_hom_of_image_le {H H' : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (h' : H' ⟶ (GroupScheme.baseChange T.hom).obj G) [Mono h'.hom.hom] (hle : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ G.X),
      x ∈ (SubgroupSections.image h).carrier f → x ∈ (SubgroupSections.image h').carrier f) : ∃ k : H ⟶ H', k ≫ h' = h := by
  let f : (Over.map T.hom).obj H.X ⟶ T := mapHom H.X
  let x : (Over.map T.hom).obj H.X ⟶ G.X := GroupScheme.pointsMulEquiv T.hom G.X H.X h.hom.hom
  have hlp : leftPoints G f x = h.hom.hom := by
    refine (GroupScheme.pointsMulEquiv T.hom G.X H.X).injective ((MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X H.X) _).trans ?_)
    refine Over.OverMorphism.ext ?_
    change 𝟙 _ ≫ x.left = _
    rw [Category.id_comp]
  obtain ⟨y, hy⟩ := hle f x ⟨𝟙 H.X, (Category.id_comp _).trans hlp.symm⟩
  have hk : (show H.X ⟶ H'.X from y) ≫ h'.hom.hom = h.hom.hom := hy.trans hlp
  have : IsMonHom (show H.X ⟶ H'.X from y) :=
    { one_hom := by
        rw [← cancel_mono h'.hom.hom, Category.assoc, hk, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        rw [← cancel_mono h'.hom.hom, Category.assoc, hk, Category.assoc, IsMonHom.mul_hom, IsMonHom.mul_hom, ← hk, tensorHom_comp_tensorHom_assoc] }
  exact ⟨Grp.homMk (A := H) (B := H') (show H.X ⟶ H'.X from y), Grp.hom_ext _ _ hk⟩

/-- Two subgroups of `G_T` with the same points are isomorphic. -/
lemma nonempty_iso_of_image_eq {H H' : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (h' : H' ⟶ (GroupScheme.baseChange T.hom).obj G) [Mono h.hom.hom] [Mono h'.hom.hom]
    (he : SubgroupSections.image h = SubgroupSections.image h') : ∃ e : H ≅ H', e.hom ≫ h' = h := by
  obtain ⟨k, hk⟩ := exists_hom_of_image_le h h' fun Z f x hx ↦ he ▸ hx
  obtain ⟨k', hk'⟩ := exists_hom_of_image_le h' h fun Z f x hx ↦ he ▸ hx
  have hm : Mono h := ⟨fun a b hab ↦ Grp.hom_ext _ _ ((cancel_mono h.hom.hom).mp congr(($hab).hom.hom))⟩
  have hm' : Mono h' := ⟨fun a b hab ↦ Grp.hom_ext _ _ ((cancel_mono h'.hom.hom).mp congr(($hab).hom.hom))⟩
  exact ⟨⟨k, k', by rw [← cancel_mono h, Category.assoc, hk', hk, Category.id_comp],
    by rw [← cancel_mono h', Category.assoc, hk, hk', Category.id_comp]⟩, hk⟩

/-- A subgroup functor of `G_T` which can be checked on fpqc coverings. -/
def SubgroupSections.IsLocal (K : SubgroupSections G T) : Prop :=
  ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ G.X) (R : Sieve Z), R ∈ fpqc S Z →
    (∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R k → k ≫ x ∈ K.carrier (k ≫ f)) → x ∈ K.carrier f

/-- The condition on maps to `T × G` which says that the point lies in the subgroup functor `K`. -/
def pointCondition (K : SubgroupSections G T) ⦃Z : Scheme.{u}⦄ (p : Z ⟶ (T ⊗ G.X).left) : Prop :=
  let p' : Over.mk (p ≫ (T ⊗ G.X).hom) ⟶ T ⊗ G.X := Over.homMk p rfl
  p' ≫ snd T G.X ∈ K.carrier (p' ≫ fst T G.X)

lemma pointCondition_iff (K : SubgroupSections G T) {Z : Over S} (p : Z ⟶ T ⊗ G.X) :
    pointCondition K p.left ↔ p ≫ snd T G.X ∈ K.carrier (p ≫ fst T G.X) := by
  let p' : Over.mk (p.left ≫ (T ⊗ G.X).hom) ⟶ T ⊗ G.X := Over.homMk p.left rfl
  let e : Over.mk (p.left ≫ (T ⊗ G.X).hom) ⟶ Z := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w p).symm)
  let e' : Z ⟶ Over.mk (p.left ≫ (T ⊗ G.X).hom) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w p))
  have h1 : p' = e ≫ p := Over.OverMorphism.ext (Category.id_comp _).symm
  have h2 : p = e' ≫ p' := Over.OverMorphism.ext (Category.id_comp _).symm
  change p' ≫ snd T G.X ∈ K.carrier (p' ≫ fst T G.X) ↔ _
  constructor
  · intro h
    rw [h2, Category.assoc, Category.assoc]
    exact K.comp_mem _ e' _ h
  · intro h
    rw [h1, Category.assoc, Category.assoc]
    exact K.comp_mem _ e _ h

lemma isFpqcLocalCondition_pointCondition {K : SubgroupSections G T} (hK : K.IsLocal) : IsFpqcLocalCondition (pointCondition K) where
  comp Z Z' k p h := by
    let p' : Over.mk (p ≫ (T ⊗ G.X).hom) ⟶ T ⊗ G.X := Over.homMk p rfl
    let k' : Over.mk (k ≫ p ≫ (T ⊗ G.X).hom) ⟶ Over.mk (p ≫ (T ⊗ G.X).hom) := Over.homMk k rfl
    refine (pointCondition_iff K (k' ≫ p')).mpr ?_
    rw [Category.assoc, Category.assoc]
    exact K.comp_mem _ k' _ h
  of_mem Z p R hR h := by
    let p' : Over.mk (p ≫ (T ⊗ G.X).hom) ⟶ T ⊗ G.X := Over.homMk p rfl
    refine hK (p' ≫ fst T G.X) (p' ≫ snd T G.X) ((Sieve.overEquiv _).symm R) (GrothendieckTopology.overEquiv_symm_mem_over _ _ _ hR) fun Z' k hk ↦ ?_
    have h1 := (pointCondition_iff K (k ≫ p')).mp (h k.left ((Sieve.overEquiv_symm_iff _ _).mp hk))
    rwa [Category.assoc, Category.assoc] at h1

/-- A subgroup functor of `G_T` which can be checked on fpqc coverings, and which is of multiplicative type on an fpqc covering of `T`, is of
multiplicative type. -/
theorem isMultSubgroup_of_sieve [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {K : SubgroupSections G T} (hK : K.IsLocal) {R : Sieve T}
    (hR : R ∈ fpqc S T) (h : ∀ ⦃T' : Over S⦄ (g : T' ⟶ T), R g → IsMultSubgroup (K.res g)) : IsMultSubgroup K := by
  have hR₀ : Sieve.overEquiv T R ∈ Scheme.fpqcTopology T.left := (GrothendieckTopology.mem_over_iff _ _).mp hR
  -- the points of `K` are the points of a closed subscheme of `T × G`
  obtain ⟨C, c, hc, hC⟩ : IsClosedOn (pointCondition K) (𝟙 (T ⊗ G.X).left) := by
    refine (isFpqcLocalCondition_pointCondition hK).isClosedOn_of_sieve
      (GrothendieckTopology.pullback_stable _ (fst T G.X).left hR₀) fun Z k hk ↦ ?_
    let k' : Over.mk (k ≫ (T ⊗ G.X).hom) ⟶ T ⊗ G.X := Over.homMk k rfl
    let T' : Over S := Over.mk ((k ≫ (fst T G.X).left) ≫ T.hom)
    let g : T' ⟶ T := Over.homMk (k ≫ (fst T G.X).left) rfl
    have hg : R g := (Sieve.overEquiv_iff _ _).mp hk
    obtain ⟨D, d, -, hd, hmem⟩ := (h g hg).exists_mono
    have := hd inferInstance
    let i : Over.mk (k ≫ (T ⊗ G.X).hom) ⟶ T' := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ (k ≫ (fst T G.X).left) ≫ T.hom = k ≫ (T ⊗ G.X).hom
      rw [Category.id_comp, Category.assoc, Over.w])
    have hig : i ≫ g = k' ≫ fst T G.X := Over.OverMorphism.ext (Category.id_comp _)
    let r : Over.mk (k ≫ (T ⊗ G.X).hom) ⟶ T' ⊗ G.X := lift i (k' ≫ snd T G.X)
    refine ⟨pullback d.left r.left, pullback.snd d.left r.left, inferInstance, fun W p ↦ ?_⟩
    let p' : Over.mk (p ≫ k ≫ (T ⊗ G.X).hom) ⟶ Over.mk (k ≫ (T ⊗ G.X).hom) := Over.homMk p rfl
    have h1 : pointCondition K (p ≫ k) ↔ p' ≫ k' ≫ snd T G.X ∈ (K.res g).carrier (p' ≫ i) := by
      have h2 := pointCondition_iff K (p' ≫ k')
      rw [SubgroupSections.mem_res, Category.assoc, hig]
      rw [Category.assoc, Category.assoc] at h2
      exact h2
    rw [h1, hmem]
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨pullback.lift l.left p ?_, pullback.lift_snd _ _ _⟩
      have h2 : l ≫ d = p' ≫ r := by rw [hl, comp_lift]
      exact congrArg CommaMorphism.left h2
    · rintro ⟨l, hl⟩
      have h2 : (l ≫ pullback.fst d.left r.left) ≫ d.left = p ≫ r.left := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hl]
      refine ⟨Over.homMk (l ≫ pullback.fst d.left r.left) ?_, ?_⟩
      · change (l ≫ pullback.fst d.left r.left) ≫ D.hom = p ≫ k ≫ (T ⊗ G.X).hom
        rw [← Over.w d, ← Category.assoc, h2, Category.assoc, Over.w r]
        rfl
      · rw [← comp_lift]
        exact Over.OverMorphism.ext h2
  have hCK {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) : x ∈ K.carrier f ↔ ∃ l : Z.left ⟶ C, l ≫ c = (lift f x).left := by
    have h1 := pointCondition_iff K (lift f x)
    rw [lift_fst, lift_snd] at h1
    rw [← h1, ← hC, Category.comp_id]
  -- the closed subgroup of the base change of `G`
  let GT := (GroupScheme.baseChange T.hom).obj G
  let s : GT.X.left ⟶ (T ⊗ G.X).left := (pullbackSymmetry G.X.hom T.hom).hom
  have hs : IsIso s := inferInstanceAs (IsIso (pullbackSymmetry G.X.hom T.hom).hom)
  let C₁ : Over T.left := Over.mk (pullback.snd c s ≫ GT.X.hom)
  let c₁ : C₁ ⟶ GT.X := Over.homMk (pullback.snd c s) rfl
  have hc₁ : IsClosedImmersion c₁.left := inferInstanceAs (IsClosedImmersion (pullback.snd c s))
  let K₁ : SubgroupFunctor (yonedaGrpObj GT.X) :=
    { obj W := (K.carrier (mapHom W.unop)).comap (GroupScheme.pointsMulEquiv T.hom G.X W.unop).toMonoidHom
      map_mem {W W'} f y hy := by
        have h1 := K.comp_mem _ ((Over.map T.hom).map f.unop) _ hy
        have h2 : (Over.map T.hom).map f.unop ≫ mapHom W.unop = mapHom W'.unop := Over.OverMorphism.ext (Over.w f.unop)
        rw [h2] at h1
        have h3 := GroupScheme.pointsMulEquiv_comp T.hom G.X f.unop y
        change GroupScheme.pointsMulEquiv T.hom G.X W'.unop (f.unop ≫ y) ∈ K.carrier (mapHom W'.unop)
        rw [h3]
        exact h1 }
  have hmem₁ ⦃W : Over T.left⦄ (y : W ⟶ GT.X) : y ∈ K₁.obj (op W) ↔ ∃ l : W ⟶ C₁, l ≫ c₁ = y := by
    have h1 : y ∈ K₁.obj (op W) ↔ GroupScheme.pointsMulEquiv T.hom G.X W y ∈ K.carrier (mapHom W) := Iff.rfl
    have h2 : (lift (mapHom W) (GroupScheme.pointsMulEquiv T.hom G.X W y)).left = y.left ≫ s := by
      refine pullback.hom_ext ?_ ?_
      · have e1 := congrArg CommaMorphism.left (lift_fst (mapHom W) (GroupScheme.pointsMulEquiv T.hom G.X W y))
        refine Eq.trans e1 ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans (Over.w y).symm (congrArg (y.left ≫ ·) ?_)
        exact (pullbackSymmetry_hom_comp_fst G.X.hom T.hom).symm
      · have e1 := congrArg CommaMorphism.left (lift_snd (mapHom W) (GroupScheme.pointsMulEquiv T.hom G.X W y))
        refine Eq.trans e1 ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact congrArg (y.left ≫ ·) (pullbackSymmetry_hom_comp_snd G.X.hom T.hom).symm
    rw [h1, hCK, h2]
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨Over.homMk (pullback.lift l y.left hl) ?_, Over.OverMorphism.ext (pullback.lift_snd _ _ _)⟩
      change pullback.lift l y.left hl ≫ pullback.snd c s ≫ GT.X.hom = W.hom
      rw [pullback.lift_snd_assoc, Over.w]
    · rintro ⟨l, rfl⟩
      refine ⟨l.left ≫ pullback.fst c s, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      rfl
  obtain ⟨grp, hmon, hrange⟩ := exists_closedSubgroup_of_mem_iff K₁ c₁ hmem₁
  let HC : Grp (Over T.left) := Grp.mk C₁
  let hC' : HC ⟶ GT := Grp.homMk (A := HC) (B := GT) c₁
  have hm₀ : Mono c₁ := (Over.forget T.left).mono_of_mono_map (inferInstanceAs (Mono c₁.left))
  have hm : Mono hC'.hom.hom := hm₀
  have himg : SubgroupSections.image hC' = K := SubgroupSections.ext_mem fun Z f x ↦ by
    rw [SubgroupSections.mem_image]
    refine (hmem₁ (leftPoints G f x)).symm.trans ?_
    change GroupScheme.pointsMulEquiv T.hom G.X (overLeft f) (leftPoints G f x) ∈ K.carrier (mapHom (overLeft f)) ↔ _
    rw [pointsMulEquiv_leftPoints]
    have e1 : mapHom (overLeft f) = (overLeftIso f).hom ≫ f := Over.OverMorphism.ext (Category.id_comp _).symm
    rw [e1]
    refine ⟨fun hx ↦ ?_, fun hx ↦ K.comp_mem f _ x hx⟩
    have hx' := K.comp_mem _ (overLeftIso f).inv _ hx
    rwa [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hx'
  have hft : LocallyOfFiniteType HC.X.hom := by
    have h1 : LocallyOfFiniteType GT.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom T.hom))
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd c s ≫ GT.X.hom))
  refine ⟨HC, hC', ?_, hft, hm, himg⟩
  -- it is of multiplicative type
  refine isMultiplicativeType_of_fpqc_local fun t ↦ ?_
  obtain ⟨U, J, _, V, v, ht, -, hv, h1, h2, h3⟩ := exists_fpqc_of_mem hR₀ t
  refine ⟨U, ∐ V, Sigma.desc v, ht, h1, h2, h3, isMultiplicativeType_of_local fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := (sigmaOpenCover V).covers x
  let j : J := (sigmaOpenCover V).idx x
  let a : V j ⟶ T.left := v j ≫ U.ι
  have hj : IsMultiplicativeType ((GroupScheme.baseChange a).obj HC) := by
    have hg : R (Over.homMk a rfl : Over.mk (a ≫ T.hom) ⟶ T) := (Sieve.overEquiv_iff _ _).mp (hv j)
    obtain ⟨H₁, h₁, hH₁, -, hm₁, hi₁⟩ := h _ hg
    have hm₂ : Mono (pullHom a hC').hom.hom := mono_pullHom a hC'
    obtain ⟨e, -⟩ := nonempty_iso_of_image_eq (T := Over.mk (a ≫ T.hom)) (pullHom a hC') h₁ (by rw [hi₁, image_pullHom, himg])
    exact hH₁.of_iso e
  refine ⟨(Sigma.ι V j).opensRange, ⟨y, hy⟩, ?_⟩
  refine IsMultiplicativeType.baseChange_of_eq (k := (Sigma.ι V j).isoOpensRange.inv ≫ a)
    (IsMultiplicativeType.of_comp' (hj.baseChange (Sigma.ι V j).isoOpensRange.inv) rfl) ?_
  rw [← Scheme.Hom.isoOpensRange_inv_comp (Sigma.ι V j), Category.assoc, Sigma.ι_desc_assoc]

/-- Subgroups of multiplicative type on the members of a covering, which agree on intersections, come from a subgroup functor of `G_T`. -/
noncomputable def gluedSubgroup (R : Sieve T) (K : ∀ ⦃T' : Over S⦄ (m : T' ⟶ T), R m → SubgroupSections G T') : SubgroupSections G T where
  carrier Z f :=
    { carrier := {x | ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (m : Z' ⟶ T) (hm : R m), k ≫ f = m → k ≫ x ∈ (K m hm).carrier (𝟙 Z')}
      mul_mem' := fun {a b} ha hb Z' k m hm e ↦ by
        rw [MonObj.comp_mul]
        exact mul_mem (ha k m hm e) (hb k m hm e)
      one_mem' := fun Z' k m hm e ↦ by
        rw [MonObj.comp_one]
        exact one_mem _
      inv_mem' := fun {a} ha Z' k m hm e ↦ by
        rw [GrpObj.comp_inv]
        exact inv_mem (ha k m hm e) }
  comp_mem Z Z' f h x hx Z'' k m hm e := by
    rw [← Category.assoc]
    exact hx (k ≫ h) m hm (by rw [Category.assoc, e])

/-- XI 4.1, condition a), first part: if `G` is affine and of finite type over `S`, the functor of the subgroups of multiplicative type of `G` is a
sheaf for the topology fpqc. -/
theorem isSheaf_multSubgroupFunctor [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    Presieve.IsSheaf (fpqc S) (multSubgroupFunctor G) := by
  intro T R hR x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).mp hx
  let K ⦃T' : Over S⦄ (m : T' ⟶ T) (hm : R m) : SubgroupSections G T' := (x m hm).1
  have hKm ⦃T' : Over S⦄ (m : T' ⟶ T) (hm : R m) : IsMultSubgroup (K m hm) := (x m hm).2
  have hKres ⦃T' T'' : Over S⦄ (m : T' ⟶ T) (hm : R m) (g : T'' ⟶ T') : K (g ≫ m) (R.downward_closed hm g) = (K m hm).res g :=
    congrArg Subtype.val (hx' m g hm)
  have hcongr {T' : Over S} {m m' : T' ⟶ T} (e : m = m') (hm : R m) (hm' : R m') : K m hm = K m' hm' := by
    subst e
    rfl
  let L : SubgroupSections G T := gluedSubgroup R K
  have hL : L.IsLocal := by
    intro Z f y R' hR' hy Z' k m hm e
    refine (hKm m hm).mem_of_sieve (𝟙 Z') (k ≫ y) (GrothendieckTopology.pullback_stable _ k hR') fun Z'' l hl ↦ ?_
    have h1 := hy (l ≫ k) hl (𝟙 Z'') (l ≫ m) (R.downward_closed hm l) (by rw [Category.id_comp, Category.assoc, e])
    rw [hKres m hm l, SubgroupSections.mem_res] at h1
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h1
  have hLres ⦃T' : Over S⦄ (m : T' ⟶ T) (hm : R m) : L.res m = K m hm := SubgroupSections.ext_mem fun Z f y ↦ by
    rw [SubgroupSections.mem_res]
    constructor
    · intro hy
      have h1 := hy (𝟙 Z) (f ≫ m) (R.downward_closed hm f) (Category.id_comp _)
      rw [hKres m hm f, SubgroupSections.mem_res] at h1
      simpa only [Category.id_comp] using h1
    · intro hy Z' k m' hm' e
      rw [hcongr (e.symm.trans (Category.assoc k f m).symm) hm' (R.downward_closed hm (k ≫ f)), hKres m hm (k ≫ f), SubgroupSections.mem_res, Category.id_comp]
      exact (K m hm).comp_mem f k y hy
  have hLm : IsMultSubgroup L := isMultSubgroup_of_sieve hL hR fun T' m hm ↦ by
    rw [hLres m hm]
    exact hKm m hm
  refine ⟨⟨L, hLm⟩, fun T' m hm ↦ Subtype.ext (hLres m hm), fun ⟨L', hL'⟩ h' ↦ Subtype.ext ?_⟩
  refine hL'.eq_of_sieve hLm hR fun T' m hm ↦ ?_
  rw [hLres m hm]
  exact congrArg Subtype.val (h' m hm)

/-- If `G` is affine over `S`, the sets of subgroups of multiplicative type are small. -/
instance small_multSubgroupFunctor [IsAffineHom G.X.hom] (T : (Over S)ᵒᵖ) : Small.{u} ((multSubgroupFunctor G).obj T) := by
  have h (K : {K : SubgroupSections G T.unop // IsMultSubgroup K}) : ∃ I : (T.unop ⊗ G.X).left.IdealSheafData, ∀ ⦃Z : Over S⦄ (f : Z ⟶ T.unop) (x : Z ⟶ G.X),
      x ∈ K.1.carrier f ↔ I ≤ (lift f x).left.ker := by
    obtain ⟨C, c, hc, hcl, hmem⟩ := K.2.exists_mono
    have := hcl inferInstance
    refine ⟨c.left.ker, fun Z f x ↦ (hmem f x).trans ⟨?_, fun hle ↦ ?_⟩⟩
    · rintro ⟨l, hl⟩
      have h1 : l.left ≫ c.left = (lift f x).left := congrArg CommaMorphism.left hl
      rw [← h1]
      exact Scheme.Hom.le_ker_comp _ _
    · refine ⟨Over.homMk (IsClosedImmersion.lift c.left (lift f x).left hle) ?_, Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _)⟩
      rw [← Over.w c, IsClosedImmersion.lift_fac_assoc, Over.w]
  choose I hI using h
  refine small_of_injective (β := (T.unop ⊗ G.X).left.IdealSheafData) (f := I) fun K K' e ↦ Subtype.ext (SubgroupSections.ext_mem fun Z f x ↦ ?_)
  rw [hI K, hI K', e]

end Gluing

end SGA.SGA3.ExposeXI
