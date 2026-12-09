/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupSchemeBase

/-!
# SGA 3, Exposé XI, 2.3 bis: conjugates of subgroups of multiplicative type

* `conjSubgroup g K`: the conjugate `int(g)(K)` of a subgroup functor of `G_T`, for a point `g` of `G` with values in `T`.
* `innerMap g`: the inner automorphism `y ↦ g y g⁻¹` of `G_T`; `IsMultSubgroup.conj`: the conjugate
  of a subgroup of multiplicative type is of multiplicative type, for any `G`.
* `exists_conjSubgroup_lift`: 2.3 bis. Let `G` be smooth, and `J` a nilpotent ideal of `A`. If two subgroups of multiplicative type of `G`
  over `Spec A` are conjugate over `Spec (A / J)` by a point `g₀`, then `g₀` lifts to a point that conjugates the two subgroups.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

section Conj

variable {S : Scheme.{u}} {H G : Grp (Over S)} {T T' : Over S}

/-- The conjugate `int(g)(K)` of a subgroup functor `K` of `G_T`. -/
noncomputable def conjSubgroup (g : T ⟶ G.X) (K : SubgroupSections G T) : SubgroupSections G T where
  carrier Z f := (K.carrier f).comap (MulAut.conj ((f ≫ g)⁻¹ : Z ⟶ G.X)).toMonoidHom
  comp_mem Z Z' f h x hx := by
    have hx' : (f ≫ g)⁻¹ * x * ((f ≫ g)⁻¹)⁻¹ ∈ K.carrier f := hx
    have h1 := K.comp_mem f h _ hx'
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, GrpObj.comp_inv, ← Category.assoc] at h1
    exact h1

lemma mem_conjSubgroup (g : T ⟶ G.X) (K : SubgroupSections G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) :
    x ∈ (conjSubgroup g K).carrier f ↔ (f ≫ g)⁻¹ * x * (f ≫ g) ∈ K.carrier f := by
  change (f ≫ g)⁻¹ * x * ((f ≫ g)⁻¹)⁻¹ ∈ K.carrier f ↔ _
  rw [inv_inv]

lemma res_conjSubgroup (g : T ⟶ G.X) (K : SubgroupSections G T) (h : T' ⟶ T) :
    (conjSubgroup g K).res h = conjSubgroup (h ≫ g) (K.res h) := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [SubgroupSections.mem_res, mem_conjSubgroup, mem_conjSubgroup, SubgroupSections.mem_res, Category.assoc]

lemma conjSubgroup_mul (g g' : T ⟶ G.X) (K : SubgroupSections G T) : conjSubgroup (g * g') K = conjSubgroup g (conjSubgroup g' K) :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    rw [mem_conjSubgroup, mem_conjSubgroup, mem_conjSubgroup, MonObj.comp_mul]
    simp only [mul_inv_rev, _root_.mul_assoc]

lemma conjSubgroup_one (K : SubgroupSections G T) : conjSubgroup 1 K = K := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_conjSubgroup, MonObj.comp_one, inv_one, _root_.one_mul, _root_.mul_one]

lemma conjSubgroup_imageSections (g : T ⟶ G.X) (φ : HomSections H G T) : conjSubgroup g (imageSections φ) = imageSections (conjSections g φ) :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    rw [mem_conjSubgroup, mem_imageSections, mem_imageSections]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [conjSections_app, hy]
      group
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      rw [conjSections_app]
      group

lemma IsMonoSections.conj {φ : HomSections H G T} (hφ : IsMonoSections φ) (g : T ⟶ G.X) : IsMonoSections (conjSections g φ) := fun Z f x y hxy ↦ by
  rw [conjSections_app, conjSections_app] at hxy
  exact hφ f (mul_left_cancel (mul_right_cancel hxy))

/-- The map from a scheme over `T.left` to the terminal object `Over.mk (𝟙 T.left)`. -/
noncomputable abbrev toLeftUnit (W : Over T.left) : W ⟶ overLeft (𝟙 T) := Over.homMk W.hom (by
  change W.hom ≫ 𝟙 T.left = W.hom
  exact Category.comp_id _)

lemma toLeftUnit_unique {W : Over T.left} (a : W ⟶ overLeft (𝟙 T)) : a = toLeftUnit W := by
  ext
  have := Over.w a
  change a.left ≫ 𝟙 T.left = W.hom at this
  simpa using this

/-- The inner automorphism `y ↦ g y g⁻¹` of `G_T` defined by a point `g` of `G` over `T`, as a
morphism of schemes over `T.left`. -/
noncomputable def innerMap (g : T ⟶ G.X) :
    (Over.pullback T.hom).obj G.X ⟶ (Over.pullback T.hom).obj G.X :=
  (toLeftUnit _ ≫ leftPoints G (𝟙 T) g) * 𝟙 _ * (toLeftUnit _ ≫ leftPoints G (𝟙 T) g)⁻¹

lemma comp_innerMap (g : T ⟶ G.X) {W : Over T.left} (y : W ⟶ (Over.pullback T.hom).obj G.X) :
    y ≫ innerMap g = (toLeftUnit W ≫ leftPoints G (𝟙 T) g) * y *
      (toLeftUnit W ≫ leftPoints G (𝟙 T) g)⁻¹ := by
  unfold innerMap
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc,
    toLeftUnit_unique (y ≫ toLeftUnit _)]

instance isMonHom_innerMap (g : T ⟶ G.X) : IsMonHom (innerMap g) where
  one_hom := by
    have h1 : η[(Over.pullback T.hom).obj G.X] = (1 : 𝟙_ (Over T.left) ⟶ _) := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [comp_innerMap, h1]
    group
  mul_hom := by
    have h1 : μ[(Over.pullback T.hom).obj G.X] = fst _ _ * snd _ _ := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [comp_innerMap, h1, MonObj.comp_mul, tensorHom_fst, tensorHom_snd, comp_innerMap,
      comp_innerMap]
    group

lemma leftPoints_comp_self (g : T ⟶ G.X) {Z : Over S} (f : Z ⟶ T) :
    leftPoints G f (f ≫ g) = toLeftUnit (overLeft f) ≫ leftPoints G (𝟙 T) g := by
  refine (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective ?_
  refine (MulEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (MulEquiv.apply_symm_apply _ _)).symm
  ext1
  change 𝟙 _ ≫ f.left ≫ g.left = f.left ≫ 𝟙 _ ≫ g.left
  rw [Category.id_comp, Category.id_comp]

lemma mono_innerMap (g : T ⟶ G.X) : Mono (innerMap g) := ⟨fun a b hab ↦ by
  rw [comp_innerMap, comp_innerMap] at hab
  exact mul_left_cancel (mul_right_cancel hab)⟩

/-- The conjugate of a subgroup of multiplicative type is of multiplicative type: it is the image
of `H ⟶ G_T` composed with the inner automorphism `innerMap g`. No hypothesis on `G`. -/
theorem IsMultSubgroup.conj {K : SubgroupSections G T} (hK : IsMultSubgroup K) (g : T ⟶ G.X) :
    IsMultSubgroup (conjSubgroup g K) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  have := mono_innerMap g
  let c : (GroupScheme.baseChange T.hom).obj G ⟶ (GroupScheme.baseChange T.hom).obj G :=
    @Grp.homMk _ _ _ ((GroupScheme.baseChange T.hom).obj G) ((GroupScheme.baseChange T.hom).obj G)
      (innerMap g) (isMonHom_innerMap g)
  refine ⟨H, h ≫ c, hH, hft, ?_, SubgroupSections.ext_mem fun Z f x ↦ ?_⟩
  · exact mono_comp' hm this
  · rw [SubgroupSections.mem_image, mem_conjSubgroup, SubgroupSections.mem_image, map_mul, map_mul,
      map_inv, leftPoints_comp_self]
    refine exists_congr fun y ↦ ?_
    change y ≫ h.hom.hom ≫ innerMap g = _ ↔ _
    rw [← Category.assoc]
    erw [comp_innerMap]
    constructor <;> intro e
    · rw [← e]
      group
    · rw [e]
      group

end Conj

section Push

variable {S S' : Scheme.{u}} (q : S' ⟶ S) {G : Grp (Over S)} {T : Over S'}

lemma pushSubgroup_conjSubgroup {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (g : T₀ ⟶ G.X) (K : SubgroupSections G T₀) :
    pushSubgroup q d (conjSubgroup g K) =
      conjSubgroup (G := (GroupScheme.baseChange q).obj G) ((GroupScheme.pointsMulEquiv q G.X T).symm (d ≫ g)) (pushSubgroup q d K) :=
  SubgroupSections.ext_mem fun Z t x ↦ by
    let e := GroupScheme.pointsMulEquiv q G.X Z
    let a : T ⟶ ((GroupScheme.baseChange q).obj G).X := (GroupScheme.pointsMulEquiv q G.X T).symm (d ≫ g)
    have h1 : e (t ≫ a) = ((Over.map q).map t ≫ d) ≫ g := by
      refine (GroupScheme.pointsMulEquiv_comp q G.X t _).trans ?_
      rw [Category.assoc]
      exact congrArg ((Over.map q).map t ≫ ·) (MulEquiv.apply_symm_apply _ _)
    have h2 : e ((t ≫ a)⁻¹ * x * (t ≫ a)) = (((Over.map q).map t ≫ d) ≫ g)⁻¹ * e x * (((Over.map q).map t ≫ d) ≫ g) := by
      refine (map_mul e _ _).trans ?_
      rw [← h1]
      exact congrArg (· * e (t ≫ a)) ((map_mul e _ _).trans (congrArg (· * e x) (map_inv e _)))
    rw [mem_pushSubgroup, mem_conjSubgroup, mem_conjSubgroup, mem_pushSubgroup]
    exact iff_of_eq (congrArg (· ∈ K.carrier ((Over.map q).map t ≫ d)) h2.symm)

/-- The terminal scheme over the base of an `S`-scheme `T`, as a scheme over `T`. -/
noncomputable abbrev unitToOver {S : Scheme.{u}} (T : Over S) : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ T.hom = 𝟙 _ ≫ T.hom
    rfl)

/-- The subgroup functor defined by a homomorphism to the base change of `G`, as a subgroup functor of this base change. -/
lemma pushSubgroup_image {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S} {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    pushSubgroup T.hom (unitToOver T).hom (SubgroupSections.image h) = imageSections (constSections h (Over.mk (𝟙 T.left))) :=
  SubgroupSections.ext_mem fun Z t x ↦ by
    let f : (Over.map T.hom).obj Z ⟶ T := (Over.map T.hom).map t ≫ (unitToOver T).hom
    have hf : f.left = Z.hom := by
      have h1 : t.left ≫ 𝟙 T.left = Z.hom := Over.w t
      change t.left ≫ 𝟙 T.left = Z.hom
      exact h1
    let e : Z ≅ overLeft f := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hf)
    have h1 : leftPoints G f (GroupScheme.pointsMulEquiv T.hom G.X Z x) = e.inv ≫ x := by
      refine (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective ?_
      refine (pointsMulEquiv_leftPoints f _).trans (Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp T.hom G.X e.inv x).symm)
      exact congrArg (· ≫ GroupScheme.pointsMulEquiv T.hom G.X Z x) (Over.OverMorphism.ext rfl)
    rw [mem_pushSubgroup, SubgroupSections.mem_image, mem_imageSections]
    change (∃ y : overLeft f ⟶ H.X, y ≫ h.hom.hom = leftPoints G f (GroupScheme.pointsMulEquiv T.hom G.X Z x)) ↔ ∃ y : Z ⟶ H.X, y ≫ h.hom.hom = x
    rw [h1]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.hom ≫ y, (Category.assoc _ _ _).trans ?_⟩
      rw [hy]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) e.hom_inv_id).trans (Category.id_comp x))
    · rintro ⟨y, rfl⟩
      exact ⟨e.inv ≫ y, Category.assoc _ _ _⟩

end Push

section Lifting

variable {S : Scheme.{u}} {H₁ H₂ G : Grp (Over S)} {A : Type u} [CommRing A] {J : Ideal A} (t : Spec (.of A) ⟶ S)

/-- 2.3 bis for the images of monomorphisms from groups of multiplicative type over the base. -/
lemma exists_conj_imageSections_lift (h₁ : IsMultiplicativeType H₁) (h₂ : IsMultiplicativeType H₂) [Smooth G.X.hom] (hJ : IsNilpotent J)
    (u₁ : HomSections H₁ G (Over.mk t)) (u₂ : HomSections H₂ G (Over.mk t)) (hu₁ : IsMonoSections u₁) (hu₂ : IsMonoSections u₂)
    (g₀ : nilOver t J ⟶ G.X) (h : (imageSections u₁).res (nilIncl t J) = conjSubgroup g₀ ((imageSections u₂).res (nilIncl t J))) :
    ∃ g : Over.mk t ⟶ G.X, nilIncl t J ≫ g = g₀ ∧ imageSections u₁ = conjSubgroup g (imageSections u₂) := by
  rw [res_imageSections, res_imageSections, conjSubgroup_imageSections] at h
  have hm₁ := hu₁.res (nilIncl t J)
  have hm₂ := (hu₂.res (nilIncl t J)).conj g₀
  obtain ⟨θ₀, hθ₀⟩ := exists_factor_sections hm₁ (conjSections g₀ (u₂.res (nilIncl t J))) fun Z f y ↦ by
    rw [h]
    exact ⟨y, rfl⟩
  obtain ⟨θ₀', hθ₀'⟩ := exists_factor_sections hm₂ (u₁.res (nilIncl t J)) fun Z f y ↦ by
    rw [← h]
    exact ⟨y, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_homSections_lift_of_isMultiplicativeType t h₂ h₁ hJ θ₀
  obtain ⟨θ', hθ'⟩ := exists_homSections_lift_of_isMultiplicativeType t h₁ h₂ hJ θ₀'
  obtain ⟨g, hg, hgu⟩ := exists_conjSections_lift t h₂ hJ u₂ (compSections u₁ θ) g₀ (by rw [res_compSections, hθ, hθ₀])
  refine ⟨g, hg, ?_⟩
  -- `θ ∘ θ'` is the identity, since it is so modulo the ideal
  have hone : compSections θ θ' = constSections (𝟙 H₁) (Over.mk t) := by
    have := surjective_specBase hJ
    have hj : IsUniversalHomeomorph (nilIncl t J).left := isUniversalHomeomorph_of_isClosedImmersion (specBase A (A ⧸ J))
    refine (bijective_res_of_isUniversalHomeomorph (nilIncl t J) hj h₁ h₁).1 ?_
    rw [res_compSections, hθ, hθ', res_constSections]
    refine compSections_injective hm₁ (HomSections.ext_app fun Z f y ↦ ?_)
    have e1 := congrArg (fun χ : HomSections H₂ G (nilOver t J) ↦ χ.app f (θ₀'.app f y)) hθ₀
    have e2 := congrArg (fun χ : HomSections H₁ G (nilOver t J) ↦ χ.app f y) hθ₀'
    refine e1.trans (e2.trans ?_)
    change _ = (u₁.res (nilIncl t J)).app f (y ≫ 𝟙 _)
    rw [Category.comp_id]
  rw [conjSubgroup_imageSections, ← hgu]
  refine SubgroupSections.ext_mem fun Z f x ↦ ?_
  rw [mem_imageSections, mem_imageSections]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨θ'.app f y, ?_⟩
    have e1 := congrArg (fun χ : HomSections H₁ H₁ (Over.mk t) ↦ χ.app f y) hone
    have e2 : θ.app f (θ'.app f y) = y := e1.trans (Category.comp_id y)
    rw [compSections_app, e2]
  · rintro ⟨y, rfl⟩
    exact ⟨θ.app f y, rfl⟩

/-- XI 2.3 bis: let `G` be smooth over `S`, and `K₁, K₂` two subgroups of multiplicative type of `G` over `Spec A`. If `K₁ = int(g₀)(K₂)` over
`Spec (A / J)`, with `J` nilpotent, then `g₀` comes from a point `g` of `G` with values in `Spec A` such that `K₁ = int(g)(K₂)`. -/
theorem exists_conjSubgroup_lift [Smooth G.X.hom] (hJ : IsNilpotent J) {K₁ K₂ : SubgroupSections G (Over.mk t)}
    (h₁ : IsMultSubgroup K₁) (h₂ : IsMultSubgroup K₂) (g₀ : nilOver t J ⟶ G.X)
    (h : K₁.res (nilIncl t J) = conjSubgroup g₀ (K₂.res (nilIncl t J))) :
    ∃ g : Over.mk t ⟶ G.X, nilIncl t J ≫ g = g₀ ∧ K₁ = conjSubgroup g K₂ := by
  obtain ⟨H₁, k₁, hH₁, hf₁, hm₁, rfl⟩ := h₁
  obtain ⟨H₂, k₂, hH₂, hf₂, hm₂, rfl⟩ := h₂
  let T : Over S := Over.mk t
  let G' : Grp (Over (Spec (.of A))) := (GroupScheme.baseChange t).obj G
  have hG' : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom t))
  let τ : Spec (.of A) ⟶ Spec (.of A) := 𝟙 _
  let d : (Over.map t).obj (Over.mk τ) ≅ T := unitToOver T
  let u₁ : HomSections H₁ G' (Over.mk τ) := constSections k₁ (Over.mk τ)
  let u₂ : HomSections H₂ G' (Over.mk τ) := constSections k₂ (Over.mk τ)
  have hu₁ : IsMonoSections u₁ := fun Z f x y hxy ↦ (cancel_mono k₁.hom.hom).mp hxy
  have hu₂ : IsMonoSections u₂ := fun Z f x y hxy ↦ (cancel_mono k₂.hom.hom).mp hxy
  have hK₁ : pushSubgroup t d.hom (SubgroupSections.image (T := T) k₁) = imageSections u₁ := pushSubgroup_image (T := T) k₁
  have hK₂ : pushSubgroup t d.hom (SubgroupSections.image (T := T) k₂) = imageSections u₂ := pushSubgroup_image (T := T) k₂
  let c : (Over.map t).obj (nilOver τ J) ⟶ nilOver t J := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map _ ≫ t = (Spec.map _ ≫ 𝟙 _) ≫ t
    rw [Category.id_comp, Category.comp_id])
  have hc : (Over.map t).map (nilIncl τ J) ≫ d.hom = c ≫ nilIncl t J := Over.OverMorphism.ext (by
    change Spec.map _ ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map _
    rw [Category.id_comp, Category.comp_id])
  let g₁ : nilOver τ J ⟶ G'.X := (GroupScheme.pointsMulEquiv t G.X (nilOver τ J)).symm (c ≫ g₀)
  obtain ⟨g, hg, hgK⟩ := exists_conj_imageSections_lift (G := G') τ hH₁ hH₂ hJ u₁ u₂ hu₁ hu₂ g₁ (by
    rw [← hK₁, ← hK₂, res_pushSubgroup, res_pushSubgroup, hc, ← pushSubgroup_res, ← pushSubgroup_res, h, pushSubgroup_conjSubgroup])
  let g₂ : T ⟶ G.X := d.inv ≫ GroupScheme.pointsMulEquiv t G.X (Over.mk τ) g
  have hg₂ : (GroupScheme.pointsMulEquiv t G.X (Over.mk τ)).symm (d.hom ≫ g₂) = g := by
    refine (GroupScheme.pointsMulEquiv t G.X (Over.mk τ)).injective ((MulEquiv.apply_symm_apply _ _).trans ?_)
    rw [Iso.hom_inv_id_assoc]
  refine ⟨g₂, ?_, ?_⟩
  · have h1 : GroupScheme.pointsMulEquiv t G.X (nilOver τ J) (nilIncl τ J ≫ g) = c ≫ g₀ :=
      (congrArg (GroupScheme.pointsMulEquiv t G.X (nilOver τ J)) hg).trans (MulEquiv.apply_symm_apply _ _)
    have h2 := (GroupScheme.pointsMulEquiv_comp t G.X (nilIncl τ J) g).symm.trans h1
    have h3 : c ≫ nilIncl t J ≫ g₂ = c ≫ g₀ := by
      rw [← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id_assoc]
      exact h2
    have h4 : c.left ≫ (nilIncl t J ≫ g₂).left = c.left ≫ g₀.left := congrArg CommaMorphism.left h3
    refine Over.OverMorphism.ext ?_
    have h5 : c.left = 𝟙 _ := rfl
    rw [h5, Category.id_comp, Category.id_comp] at h4
    exact h4
  · have h1 : pushSubgroup t d.hom (SubgroupSections.image (T := T) k₁) = pushSubgroup t d.hom (conjSubgroup g₂ (SubgroupSections.image (T := T) k₂)) := by
      rw [pushSubgroup_conjSubgroup, hK₁, hK₂, hg₂, hgK]
    have h2 := congrArg (pullSubgroup t) h1
    rw [pullSubgroup_pushSubgroup, pullSubgroup_pushSubgroup] at h2
    have h3 := congrArg (SubgroupSections.res d.inv) h2
    rwa [← SubgroupSections.res_comp, ← SubgroupSections.res_comp, Iso.inv_hom_id, SubgroupSections.res_id, SubgroupSections.res_id] at h3

end Lifting

end SGA.SGA3.ExposeXI
