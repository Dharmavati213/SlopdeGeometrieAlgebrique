/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomSchemeAnyBase
import SGA.SGA3.ExposeXI.SubgroupSchemeSpec

/-!
# SGA 3, Exposé XI, 4.1: change of the base

Let `q : S' ⟶ S` be a morphism, `G` an affine group of finite type over `S`, and `G'` its base change to `S'`.

* `pullSubgroup`, `pushSubgroup`: subgroup functors of `G'` over an `S'`-scheme are the same as subgroup functors of `G` over this scheme, regarded as an
  `S`-scheme. Multiplicative type is preserved (`IsMultSubgroup.pull`, `IsMultSubgroup.push`).
* `bijective_pushSubgroup`: if a scheme represents the functor of subgroups of multiplicative type of `G`, its base change represents the functor for `G'`.
* `isOpenChart_pullSubgroup`: if `q` is an open immersion and `Y` represents the functor for `G'`, then `Y` is an open chart of the functor for `G`.
* `bijective_transSubgroup`: the functors of isomorphic groups are represented by the same scheme.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

section Local

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}

lemma IsMultSubgroup.isLocal {K : SubgroupSections G T} (hK : IsMultSubgroup K) : K.IsLocal := fun _ f x _ hR h ↦ hK.mem_of_sieve f x hR h

/-- A subgroup functor which can be checked on fpqc coverings is of multiplicative type if it is so near every point, after a flat base change. -/
lemma isMultSubgroup_of_flat [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {K : SubgroupSections G T} (hK : K.IsLocal)
    (h : ∀ t : T.left, ∃ (V : Over S) (f : V ⟶ T) (v : V.left), f.left v = t ∧ Flat f.left ∧ LocallyOfFinitePresentation f.left ∧
      IsMultSubgroup (K.res f)) : IsMultSubgroup K := by
  let R : Sieve T :=
    { arrows Z g := IsMultSubgroup (K.res g)
      downward_closed {Z Z'} g hg k := by
        rw [SubgroupSections.res_comp]
        exact hg.res k }
  exact isMultSubgroup_of_sieve (R := R) hK (mem_fpqc_of_flat R h) fun T' g hg ↦ hg

end Local

section Transfer

variable {S S' : Scheme.{u}} (q : S' ⟶ S) {G : Grp (Over S)} {T T' : Over S'}

/-- The points of `G` with values in an `S`-scheme over an `S'`-scheme are points of the base change of `G`. -/
noncomputable def upPoints {Z : Over S} (f : Z ⟶ (Over.map q).obj T) : (Z ⟶ G.X) ≃* (upOver q f ⟶ ((GroupScheme.baseChange q).obj G).X) :=
  (precompMulEquiv (upIso q f) G.X).trans (GroupScheme.pointsMulEquiv q G.X (upOver q f)).symm

lemma pointsMulEquiv_upPoints {Z : Over S} (f : Z ⟶ (Over.map q).obj T) (x : Z ⟶ G.X) :
    GroupScheme.pointsMulEquiv q G.X (upOver q f) (upPoints q f x) = (upIso q f).hom ≫ x := MulEquiv.apply_symm_apply _ _

lemma upPoints_comp {Z Z' : Over S} (f : Z ⟶ (Over.map q).obj T) (h : Z' ⟶ Z) (x : Z ⟶ G.X) :
    upPoints q (h ≫ f) (h ≫ x) = upMap q f h ≫ upPoints q f x := by
  refine (GroupScheme.pointsMulEquiv q G.X (upOver q (h ≫ f))).injective ?_
  rw [pointsMulEquiv_upPoints]
  refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp q G.X (upMap q f h) (upPoints q f x)).symm
  rw [pointsMulEquiv_upPoints, ← Category.assoc, ← Category.assoc, map_upMap]

/-- A subgroup functor of the base change of `G`, as a subgroup functor of `G`. -/
noncomputable def pullSubgroup (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) : SubgroupSections G ((Over.map q).obj T) where
  carrier Z f := (K.carrier (upHom q f)).comap (upPoints q f).toMonoidHom
  comp_mem Z Z' f h x hx := by
    change upPoints q (h ≫ f) (h ≫ x) ∈ K.carrier (upHom q (h ≫ f))
    rw [upPoints_comp]
    exact K.comp_mem (upHom q f) (upMap q f h) _ hx

lemma mem_pullSubgroup (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) {Z : Over S} (f : Z ⟶ (Over.map q).obj T) (x : Z ⟶ G.X) :
    x ∈ (pullSubgroup q K).carrier f ↔ upPoints q f x ∈ K.carrier (upHom q f) := Iff.rfl

/-- A subgroup functor of `G` over `T₀`, as a subgroup functor of the base change of `G` over an `S'`-scheme over `T₀`. -/
noncomputable def pushSubgroup {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (K : SubgroupSections G T₀) :
    SubgroupSections ((GroupScheme.baseChange q).obj G) T where
  carrier Z t := (K.carrier ((Over.map q).map t ≫ d)).comap (GroupScheme.pointsMulEquiv q G.X Z).toMonoidHom
  comp_mem Z Z' t h x hx := by
    have h1 : GroupScheme.pointsMulEquiv q G.X Z' (h ≫ x) = (Over.map q).map h ≫ GroupScheme.pointsMulEquiv q G.X Z x :=
      GroupScheme.pointsMulEquiv_comp q G.X h x
    change GroupScheme.pointsMulEquiv q G.X Z' (h ≫ x) ∈ K.carrier ((Over.map q).map (h ≫ t) ≫ d)
    rw [h1, Functor.map_comp, Category.assoc]
    exact K.comp_mem _ ((Over.map q).map h) _ hx

lemma mem_pushSubgroup {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (K : SubgroupSections G T₀) {Z : Over S'} (t : Z ⟶ T)
    (x : Z ⟶ ((GroupScheme.baseChange q).obj G).X) : x ∈ (pushSubgroup q d K).carrier t ↔
      GroupScheme.pointsMulEquiv q G.X Z x ∈ K.carrier ((Over.map q).map t ≫ d) := Iff.rfl

lemma pushSubgroup_res {T₀ T₁ : Over S} (d : (Over.map q).obj T ⟶ T₁) (g : T₁ ⟶ T₀) (K : SubgroupSections G T₀) :
    pushSubgroup q d (K.res g) = pushSubgroup q (d ≫ g) K := SubgroupSections.ext_mem fun Z t x ↦ by
  rw [mem_pushSubgroup, mem_pushSubgroup, SubgroupSections.mem_res, Category.assoc]

lemma res_pushSubgroup {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (K : SubgroupSections G T₀) (h : T' ⟶ T) :
    (pushSubgroup q d K).res h = pushSubgroup q ((Over.map q).map h ≫ d) K := SubgroupSections.ext_mem fun Z t x ↦ by
  rw [SubgroupSections.mem_res, mem_pushSubgroup, mem_pushSubgroup, Functor.map_comp, Category.assoc]

/-- A point is in a subgroup functor if its composite with an isomorphism is. -/
lemma mem_carrier_iso {T₀ : Over S} (K : SubgroupSections G T₀) {Z Z' : Over S} (e : Z ≅ Z') (f : Z' ⟶ T₀) (x : Z' ⟶ G.X) :
    e.hom ≫ x ∈ K.carrier (e.hom ≫ f) ↔ x ∈ K.carrier f := by
  refine ⟨fun h ↦ ?_, fun h ↦ K.comp_mem f e.hom x h⟩
  have h1 := K.comp_mem _ e.inv _ h
  rwa [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h1

lemma pullSubgroup_pushSubgroup {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (K : SubgroupSections G T₀) :
    pullSubgroup q (pushSubgroup q d K) = K.res d := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_pullSubgroup, mem_pushSubgroup, pointsMulEquiv_upPoints, map_upHom, Category.assoc, mem_carrier_iso, SubgroupSections.mem_res]

/-- A point of the base change lies in a subgroup functor if and only if the point of `G` does. -/
lemma mem_pullSubgroup_map (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) {Z : Over S'} (t : Z ⟶ T)
    (x : Z ⟶ ((GroupScheme.baseChange q).obj G).X) :
    GroupScheme.pointsMulEquiv q G.X Z x ∈ (pullSubgroup q K).carrier ((Over.map q).map t) ↔ x ∈ K.carrier t := by
  let a : Z ⟶ upOver q ((Over.map q).map t) := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ t.left ≫ T.hom = Z.hom
    rw [Category.id_comp, Over.w t])
  let b : upOver q ((Over.map q).map t) ⟶ Z := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Z.hom = t.left ≫ T.hom
    rw [Category.id_comp, Over.w t])
  let e : upOver q ((Over.map q).map t) ≅ Z := ⟨b, a, Over.OverMorphism.ext (Category.id_comp _), Over.OverMorphism.ext (Category.id_comp _)⟩
  have h1 : upPoints q ((Over.map q).map t) (GroupScheme.pointsMulEquiv q G.X Z x) = e.hom ≫ x := by
    refine (GroupScheme.pointsMulEquiv q G.X _).injective ?_
    rw [pointsMulEquiv_upPoints]
    refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp q G.X e.hom x).symm
    exact congrArg (· ≫ GroupScheme.pointsMulEquiv q G.X Z x) (Over.OverMorphism.ext rfl)
  have h2 : upHom q ((Over.map q).map t) = e.hom ≫ t := Over.OverMorphism.ext (Category.id_comp _).symm
  rw [mem_pullSubgroup, h1, h2, mem_carrier_iso]

lemma pullSubgroup_injective {K K' : SubgroupSections ((GroupScheme.baseChange q).obj G) T} (h : pullSubgroup q K = pullSubgroup q K') : K = K' :=
  SubgroupSections.ext_mem fun Z t x ↦ by rw [← mem_pullSubgroup_map, h, mem_pullSubgroup_map]

lemma pushSubgroup_pullSubgroup (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) :
    pushSubgroup q (𝟙 _) (pullSubgroup q K) = K := SubgroupSections.ext_mem fun Z t x ↦ by
  rw [mem_pushSubgroup, Category.comp_id, mem_pullSubgroup_map]

lemma res_pullSubgroup (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) (h : T' ⟶ T) :
    (pullSubgroup q K).res ((Over.map q).map h) = pullSubgroup q (K.res h) := by
  conv_rhs => rw [← pushSubgroup_pullSubgroup q K]
  rw [res_pushSubgroup, pullSubgroup_pushSubgroup, Category.comp_id]

variable {H : Grp (Over S)}

lemma pushSubgroup_imageSections {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (φ : HomSections H G T₀) :
    pushSubgroup q d (imageSections φ) = imageSections (pushSections q d φ) := SubgroupSections.ext_mem fun Z t x ↦ by
  rw [mem_pushSubgroup, mem_imageSections, mem_imageSections]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(GroupScheme.pointsMulEquiv q H.X Z).symm y, (GroupScheme.pointsMulEquiv q G.X Z).injective ?_⟩
    refine (MulEquiv.apply_symm_apply _ _).trans ((congrArg (φ.app _) (MulEquiv.apply_symm_apply _ _)).trans hy)
  · rintro ⟨y, rfl⟩
    exact ⟨GroupScheme.pointsMulEquiv q H.X Z y, (MulEquiv.apply_symm_apply _ _).symm⟩

lemma IsMonoSections.push {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) {φ : HomSections H G T₀} (hφ : IsMonoSections φ) :
    IsMonoSections (pushSections q d φ) := fun Z _ _ _ hxy ↦
  (GroupScheme.pointsMulEquiv q H.X Z).injective (hφ _ ((GroupScheme.pointsMulEquiv q G.X Z).symm.injective hxy))

lemma pullSubgroup_imageSections (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T) :
    pullSubgroup q (imageSections φ) = imageSections (pullSections q φ) := by
  have h1 : φ = pushSections q (𝟙 _) (pullSections q φ) := pullSections_injective q (by
    rw [pullSections_pushSections, res_id])
  conv_lhs => rw [h1]
  rw [← pushSubgroup_imageSections, pullSubgroup_pushSubgroup, SubgroupSections.res_id]

lemma IsMonoSections.pull {φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T} (hφ : IsMonoSections φ) :
    IsMonoSections (pullSections q φ) := fun Z f x y hxy ↦ by
  have h1 : pullVal q φ f x = pullVal q φ f y := by
    rw [pullSections_app, pullSections_app] at hxy
    exact (cancel_epi (upIso q f).inv).mp hxy
  have h2 := hφ _ ((GroupScheme.pointsMulEquiv q G.X (upOver q f)).injective h1)
  exact (cancel_epi (upIso q f).hom).mp ((GroupScheme.pointsMulEquiv q H.X (upOver q f)).symm.injective h2)

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The inverse image of a subgroup of multiplicative type is of multiplicative type. -/
theorem IsMultSubgroup.push {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) {K : SubgroupSections G T₀} (hK : IsMultSubgroup K) :
    IsMultSubgroup (pushSubgroup q d K) := by
  have i1 : IsAffineHom ((GroupScheme.baseChange q).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : LocallyOfFiniteType ((GroupScheme.baseChange q).obj G).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  refine isMultSubgroup_of_flat (fun Z t x R hR hx ↦ ?_) fun t ↦ ?_
  · -- it can be checked on coverings
    rw [mem_pushSubgroup]
    refine hK.mem_of_sieve _ _ (R := (Sieve.overEquiv _).symm (Sieve.overEquiv Z R))
      (GrothendieckTopology.overEquiv_symm_mem_over _ _ _ ((GrothendieckTopology.mem_over_iff _ _).mp hR)) fun W k hk ↦ ?_
    let W' : Over S' := Over.mk (k.left ≫ Z.hom)
    let k' : W' ⟶ Z := Over.homMk k.left rfl
    have hk' : R k' := (Sieve.overEquiv_iff _ _).mp ((Sieve.overEquiv_symm_iff _ _).mp hk)
    let e : (Over.map q).obj W' ≅ W := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (by
      rw [← Over.w k]
      exact (Category.assoc _ _ _).symm))
    have he : (Over.map q).map k' = e.hom ≫ k := Over.OverMorphism.ext (Category.id_comp _).symm
    have h1 := hx k' hk'
    rw [mem_pushSubgroup] at h1
    have h2 : GroupScheme.pointsMulEquiv q G.X W' (k' ≫ x) = (Over.map q).map k' ≫ GroupScheme.pointsMulEquiv q G.X Z x :=
      GroupScheme.pointsMulEquiv_comp q G.X k' x
    have h3 : (Over.map q).map k' ≫ GroupScheme.pointsMulEquiv q G.X Z x ∈ K.carrier ((Over.map q).map (k' ≫ t) ≫ d) := h2 ▸ h1
    rw [Functor.map_comp, he, Category.assoc, Category.assoc, Category.assoc] at h3
    exact (mem_carrier_iso K e _ _).mp h3
  · -- over an étale neighbourhood, it is the image of a homomorphism
    obtain ⟨V₀, f, v, M, _, _, φ, hf, hv, hφ, hKφ⟩ := hK.exists_etale (d.left t)
    let V : Over S' := Over.mk (pullback.fst d.left f.left ≫ T.hom)
    let g : V ⟶ T := Over.homMk (pullback.fst d.left f.left) rfl
    let dV : (Over.map q).obj V ⟶ V₀ := Over.homMk (pullback.snd d.left f.left) (by
      change pullback.snd d.left f.left ≫ V₀.hom = (pullback.fst d.left f.left ≫ T.hom) ≫ q
      rw [← Over.w f, ← pullback.condition_assoc, Over.w d, Category.assoc]
      rfl)
    have hdV : dV ≫ f = (Over.map q).map g ≫ d := Over.OverMorphism.ext pullback.condition.symm
    obtain ⟨x, hx, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := d.left) (g := f.left) t v hv.symm
    refine ⟨V, g, x, hx, inferInstanceAs (Flat (pullback.fst d.left f.left)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst d.left f.left)), ?_⟩
    rw [res_pushSubgroup, ← hdV, ← pushSubgroup_res, hKφ, pushSubgroup_imageSections]
    have i3 : LocallyOfFiniteType ((GroupScheme.baseChange q).obj (Grp.mk (diagonalizableGroup S M))).X.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd (diagonalizableGroup S M).hom q))
    exact isMultSubgroup_imageSections ((isMultiplicativeType_diagonalizableGroup S M).baseChange q) (hφ.push q dV)

/-- A subgroup of multiplicative type of the base change of `G` is of multiplicative type as a subgroup of `G`. -/
theorem IsMultSubgroup.pull {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T} (hK : IsMultSubgroup K) :
    IsMultSubgroup (pullSubgroup q K) := by
  refine isMultSubgroup_of_flat (fun Z f x R hR hx ↦ ?_) fun t ↦ ?_
  · rw [mem_pullSubgroup]
    refine hK.mem_of_sieve _ _ (R := (Sieve.overEquiv _).symm (Sieve.overEquiv Z R))
      (GrothendieckTopology.overEquiv_symm_mem_over _ _ _ ((GrothendieckTopology.mem_over_iff _ _).mp hR)) fun W k hk ↦ ?_
    let W' : Over S := Over.mk (k.left ≫ Z.hom)
    let k' : W' ⟶ Z := Over.homMk k.left rfl
    have hk' : R k' := (Sieve.overEquiv_iff _ _).mp ((Sieve.overEquiv_symm_iff _ _).mp hk)
    have h1 := hx k' hk'
    rw [mem_pullSubgroup, upPoints_comp] at h1
    let e : W ≅ upOver q (k' ≫ f) := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (by
      have h2 := Over.w k
      change (k.left ≫ f.left) ≫ T.hom = W.hom
      rw [Category.assoc]
      exact h2))
    have he : e.hom ≫ upMap q f k' = k := Over.OverMorphism.ext (Category.id_comp _)
    have h3 := K.comp_mem _ e.hom _ h1
    rw [← Category.assoc, he] at h3
    have h4 : e.hom ≫ upHom q (k' ≫ f) = k ≫ upHom q f := Over.OverMorphism.ext (Category.id_comp _)
    rwa [h4] at h3
  · obtain ⟨V, f, v, M, _, _, φ, hf, hv, hφ, hKφ⟩ := hK.exists_etale t
    let e : (GroupScheme.baseChange q).obj (Grp.mk (diagonalizableGroup S M)) ≅ Grp.mk (diagonalizableGroup S' M) := baseChangeDiagonalizableGroupIso q
    have hme : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
    refine ⟨(Over.map q).obj V, (Over.map q).map f, v, hv, inferInstanceAs (Flat f.left), inferInstanceAs (LocallyOfFinitePresentation f.left), ?_⟩
    rw [res_pullSubgroup, hKφ, ← imageSections_precomp_iso φ e, pullSubgroup_imageSections]
    have i3 : LocallyOfFiniteType (Grp.mk (diagonalizableGroup S M)).X.hom := inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S M).hom)
    exact isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup S M) ((hφ.precomp e.hom).pull q)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
lemma pullSubgroup_pushSubgroup_map {Y : Over S} (K : SubgroupSections G Y) (f : T ⟶ (Over.pullback q).obj Y) :
    pullSubgroup q ((pushSubgroup q (counitMap q Y) K).res f) = K.res ((Over.map q).map f ≫ counitMap q Y) := by
  rw [res_pushSubgroup, pullSubgroup_pushSubgroup]

/-- If `Y` represents the functor of subgroups of multiplicative type of `G`, its base change represents the functor for the base change of `G`. -/
theorem bijective_pushSubgroup {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
    (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y) :
    ∃ y' : (multSubgroupFunctor ((GroupScheme.baseChange q).obj G)).obj (op ((Over.pullback q).obj Y)), ∀ T : Over S',
      Function.Bijective fun f : T ⟶ (Over.pullback q).obj Y ↦ (multSubgroupFunctor ((GroupScheme.baseChange q).obj G)).map f.op y' := by
  refine ⟨⟨pushSubgroup q (counitMap q Y) y.1, y.2.push q _⟩, fun T ↦ ⟨fun f g h ↦ ?_, fun K ↦ ?_⟩⟩
  · have h1 : (pushSubgroup q (counitMap q Y) y.1).res f = (pushSubgroup q (counitMap q Y) y.1).res g := congrArg Subtype.val h
    have h2 := congrArg (pullSubgroup q) h1
    rw [pullSubgroup_pushSubgroup_map, pullSubgroup_pushSubgroup_map] at h2
    have h3 : (Over.map q).map f ≫ counitMap q Y = (Over.map q).map g ≫ counitMap q Y := (hy _).1 (Subtype.ext h2)
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · exact congrArg CommaMorphism.left h3
    · exact (Over.w f).trans (Over.w g).symm
  · obtain ⟨f₀, hf₀⟩ := (hy ((Over.map q).obj T)).2 ⟨pullSubgroup q K.1, K.2.pull q⟩
    have hf₀' : y.1.res f₀ = pullSubgroup q K.1 := congrArg Subtype.val hf₀
    let f : T ⟶ (Over.pullback q).obj Y := Over.homMk (pullback.lift f₀.left T.hom (Over.w f₀)) (pullback.lift_snd _ _ _)
    have hf : (Over.map q).map f ≫ counitMap q Y = f₀ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    refine ⟨f, Subtype.ext (pullSubgroup_injective q ?_)⟩
    change pullSubgroup q ((pushSubgroup q (counitMap q Y) y.1).res f) = _
    rw [pullSubgroup_pushSubgroup_map, hf, hf₀']

/-- Let `q : S' ⟶ S` be an open immersion. If `Y` represents the functor of subgroups of multiplicative type of the base change of `G`, then `Y` is an
open chart of the functor for `G`. -/
theorem isOpenChart_pullSubgroup [IsOpenImmersion q] {Y : Over S'} (y : (multSubgroupFunctor ((GroupScheme.baseChange q).obj G)).obj (op Y))
    (hy : ∀ T : Over S', Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor ((GroupScheme.baseChange q).obj G)).map f.op y) :
    IsOpenChart (F := multSubgroupFunctor G) (X := (Over.map q).obj Y) ⟨pullSubgroup q y.1, y.2.pull q⟩ := by
  -- a map of `S`-schemes to an `S'`-scheme
  have hfac {T : Over S} (g : T ⟶ (Over.map q).obj Y) (T₁ : Over S') (e : (Over.map q).obj T₁ ⟶ T) : ∃ g₁ : T₁ ⟶ Y, (Over.map q).map g₁ = e ≫ g := by
    refine ⟨Over.homMk (e.left ≫ g.left) ?_, Over.OverMorphism.ext rfl⟩
    rw [← cancel_mono q]
    have h1 : g.left ≫ Y.hom ≫ q = T.hom := Over.w g
    have h2 : e.left ≫ T.hom = T₁.hom ≫ q := Over.w e
    simp only [Category.assoc]
    rw [h1, h2]
  refine isOpenChart_of_local isSheaf_multSubgroupFunctor _ (fun T g g' h ↦ ?_) fun T T' K f g' h t' ↦ ?_
  · have h' : (pullSubgroup q y.1).res g = (pullSubgroup q y.1).res g' := congrArg Subtype.val h
    let T₁ : Over S' := Over.mk (g.left ≫ Y.hom)
    let e : (Over.map q).obj T₁ ≅ T := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (by
      rw [← Over.w g]
      exact (Category.assoc _ _ _).symm))
    obtain ⟨g₁, hg₁⟩ := hfac g T₁ e.hom
    obtain ⟨g₁', hg₁'⟩ := hfac g' T₁ e.hom
    have h1 : g₁ = g₁' := (hy T₁).1 (Subtype.ext (pullSubgroup_injective q (by
      change pullSubgroup q (y.1.res g₁) = pullSubgroup q (y.1.res g₁')
      rw [← res_pullSubgroup, ← res_pullSubgroup, hg₁, hg₁', SubgroupSections.res_comp, SubgroupSections.res_comp, h'])))
    rw [← cancel_epi e.hom, ← hg₁, ← hg₁', h1]
  · let O : T.left.Opens := T.hom ⁻¹ᵁ q.opensRange
    have hO : Set.range (O.ι ≫ T.hom) ⊆ Set.range q := by
      rintro _ ⟨t, rfl⟩
      exact t.2
    let T₁ : Over S' := Over.mk (IsOpenImmersion.lift q (O.ι ≫ T.hom) hO)
    have hT₁ : T₁.hom ≫ q = O.ι ≫ T.hom := IsOpenImmersion.lift_fac _ _ _
    let d : (Over.map q).obj T₁ ⟶ T := Over.homMk O.ι hT₁.symm
    obtain ⟨g, hg⟩ := (hy T₁).2 ⟨pushSubgroup q d K.1, K.2.push q d⟩
    have hg' : y.1.res g = pushSubgroup q d K.1 := congrArg Subtype.val hg
    have ht : f.left t' ∈ O := by
      have h1 : T.hom (f.left t') = q (Y.hom (g'.left t')) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact congrArg (fun k : T'.left ⟶ S ↦ k t') ((Over.w f).trans (Over.w g').symm)
      exact ⟨_, h1.symm⟩
    refine ⟨(Over.map q).obj T₁, d, ⟨f.left t', ht⟩, (Over.map q).map g, rfl, inferInstanceAs (Flat O.ι),
      inferInstanceAs (LocallyOfFinitePresentation O.ι), Subtype.ext ?_⟩
    change (pullSubgroup q y.1).res ((Over.map q).map g) = K.1.res d
    rw [res_pullSubgroup, hg', pullSubgroup_pushSubgroup]

end Transfer

section Transport

variable {S : Scheme.{u}} {H G G₁ : Grp (Over S)} {T T' : Over S}

/-- A subgroup functor, transported along an isomorphism of groups. -/
noncomputable def transSubgroup (e : G ≅ G₁) (K : SubgroupSections G T) : SubgroupSections G₁ T where
  carrier Z f := (K.carrier f).comap (postcompMulEquiv e.symm Z).toMonoidHom
  comp_mem Z Z' f h x hx := by
    change (h ≫ x) ≫ e.inv.hom.hom ∈ K.carrier (h ≫ f)
    rw [Category.assoc]
    exact K.comp_mem f h _ hx

lemma mem_transSubgroup (e : G ≅ G₁) (K : SubgroupSections G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G₁.X) :
    x ∈ (transSubgroup e K).carrier f ↔ x ≫ e.inv.hom.hom ∈ K.carrier f := Iff.rfl

lemma res_transSubgroup (e : G ≅ G₁) (K : SubgroupSections G T) (f : T' ⟶ T) : (transSubgroup e K).res f = transSubgroup e (K.res f) := rfl

lemma transSubgroup_symm (e : G ≅ G₁) (K : SubgroupSections G T) : transSubgroup e.symm (transSubgroup e K) = K :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
    rw [mem_transSubgroup, mem_transSubgroup]
    change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom ∈ K.carrier f ↔ _
    rw [Category.assoc, h, Category.comp_id]

lemma transSubgroup_imageSections (e : G ≅ G₁) (φ : HomSections H G T) :
    transSubgroup e (imageSections φ) = imageSections (postcompSections e.hom φ) := SubgroupSections.ext_mem fun Z f x ↦ by
  have h1 : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  have h2 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
  rw [mem_transSubgroup, mem_imageSections, mem_imageSections]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [postcompSections_app, hy, Category.assoc, h2, Category.comp_id]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [postcompSections_app, Category.assoc, h1, Category.comp_id]

/-- The transport of a subgroup of multiplicative type is of multiplicative type. -/
theorem IsMultSubgroup.trans [IsAffineHom G₁.X.hom] [LocallyOfFiniteType G₁.X.hom] (e : G ≅ G₁) {K : SubgroupSections G T} (hK : IsMultSubgroup K) :
    IsMultSubgroup (transSubgroup e K) := by
  refine isMultSubgroup_of_flat (fun Z f x R hR hx ↦ ?_) fun t ↦ ?_
  · rw [mem_transSubgroup]
    refine hK.mem_of_sieve f _ hR fun Z' k hk ↦ ?_
    have h1 := hx k hk
    rwa [mem_transSubgroup, Category.assoc] at h1
  · obtain ⟨V, f, v, M, _, _, φ, hf, hv, hφ, hKφ⟩ := hK.exists_etale t
    refine ⟨V, f, v, hv, inferInstance, inferInstance, ?_⟩
    rw [res_transSubgroup, hKφ, transSubgroup_imageSections]
    have i3 : LocallyOfFiniteType (Grp.mk (diagonalizableGroup S M)).X.hom := inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S M).hom)
    refine isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup S M) fun Z g x y hxy ↦ hφ g ?_
    have hm : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
    exact (cancel_mono e.hom.hom.hom).mp hxy

/-- The functors of subgroups of multiplicative type of isomorphic groups are represented by the same scheme. -/
theorem bijective_transSubgroup [IsAffineHom G₁.X.hom] [LocallyOfFiniteType G₁.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (e : G ≅ G₁)
    {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y)) (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y) :
    ∃ y' : (multSubgroupFunctor G₁).obj (op Y), ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G₁).map f.op y' := by
  refine ⟨⟨transSubgroup e y.1, y.2.trans e⟩, fun T ↦ ⟨fun f g h ↦ (hy T).1 (Subtype.ext ?_), fun K ↦ ?_⟩⟩
  · have h1 : transSubgroup e (y.1.res f) = transSubgroup e (y.1.res g) := congrArg Subtype.val h
    have h2 := congrArg (transSubgroup e.symm) h1
    rwa [transSubgroup_symm, transSubgroup_symm] at h2
  · obtain ⟨f, hf⟩ := (hy T).2 ⟨transSubgroup e.symm K.1, K.2.trans e.symm⟩
    have hf' : y.1.res f = transSubgroup e.symm K.1 := congrArg Subtype.val hf
    refine ⟨f, Subtype.ext ?_⟩
    change transSubgroup e (y.1.res f) = K.1
    rw [hf']
    exact transSubgroup_symm e.symm K.1

end Transport

end SGA.SGA3.ExposeXI
