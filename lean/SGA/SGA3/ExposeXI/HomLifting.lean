/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.SmoothLifting
import SGA.SGA3.ExposeXI.FormallySmooth

/-!
# SGA 3, Exposé XI, 2.1–2.5: homomorphisms from a group of multiplicative type to a smooth group

Let `S` be a scheme, `H` a group of multiplicative type over `S`, and `G` a smooth group scheme over `S`.

* `homFunctor H G`: the functor `M_H = Hom(H, G)`, which sends `T` to the set of homomorphisms `H_T ⟶ G_T`.
* `isFormallySmooth_homFunctor`: 2.1. The functor `M_H` is formally smooth.
* `isFormallySmoothHom_precomp`: 2.2. For `w : H₁ ⟶ H₂`, the morphism `M_{H₂} ⟶ M_{H₁}` is formally smooth.
* `isFormallySmoothHom_conjGraph`: 2.3. The morphism `G ×_S M ⟶ M ×_S M` with values `(int(g) ∘ v, v)` is formally smooth.
* `isFormallySmooth_transporter`, `isFormallySmooth_centralizer`: 2.4. The transporter `Transp(v₁, v₂)` and the centralizer `Centr(v)` are formally
  smooth.
* `isFormallySmooth_subgroupTransporter`: 2.5. The transporter of a homomorphism to a subgroup is formally smooth.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)}

section Points

variable {T Z : Over S}

lemma pointsMulEquiv_leftPoints (f : Z ⟶ T) (x : Z ⟶ H.X) :
    GroupScheme.pointsMulEquiv T.hom H.X (overLeft f) (leftPoints H f x) = (overLeftIso f).hom ≫ x :=
  MulEquiv.apply_symm_apply _ _

/-- The value of a homomorphism over `T` at a point, in terms of the homomorphism of the base changes to `T`. -/
lemma leftPoints_app (φ : HomSections H G T) (f : Z ⟶ T) (x : Z ⟶ H.X) :
    leftPoints H f x ≫ (homOfSectionsOver φ).hom.hom = leftPoints G f (φ.app f x) := by
  refine (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective ?_
  refine (comp_homOfSectionsOver φ (leftPoints H f x)).trans ?_
  have h1 : (mapHom (overLeft f) : (Over.map T.hom).obj (overLeft f) ⟶ T) = (overLeftIso f).hom ≫ f :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  rw [pointsMulEquiv_leftPoints, h1, φ.app_comp]
  exact (pointsMulEquiv_leftPoints (H := G) f (φ.app f x)).symm

/-- The conjugate of a homomorphism over `T` by a point of `G` with values in `T`. -/
noncomputable def conjSections (g : T ⟶ G.X) (φ : HomSections H G T) : HomSections H G T :=
  HomSections.mk' (fun _ f x ↦ (f ≫ g) * φ.app f x * (f ≫ g)⁻¹)
    (fun _ f x y ↦ by
      rw [φ.app_mul]
      group)
    fun _ _ f h x ↦ by
      rw [φ.app_comp, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

@[simp]
lemma conjSections_app (g : T ⟶ G.X) (φ : HomSections H G T) (f : Z ⟶ T) (x : Z ⟶ H.X) :
    (conjSections g φ).app f x = (f ≫ g) * φ.app f x * (f ≫ g)⁻¹ := rfl

lemma conjSections_mul (g g' : T ⟶ G.X) (φ : HomSections H G T) : conjSections (g * g') φ = conjSections g (conjSections g' φ) :=
  HomSections.ext_app fun _ f x ↦ by
    rw [conjSections_app, conjSections_app, conjSections_app, MonObj.comp_mul]
    group

lemma conjSections_one (φ : HomSections H G T) : conjSections 1 φ = φ :=
  HomSections.ext_app fun _ f x ↦ by
    rw [conjSections_app, MonObj.comp_one]
    group

lemma res_conjSections {T' : Over S} (a : T' ⟶ T) (g : T ⟶ G.X) (φ : HomSections H G T) :
    (conjSections g φ).res a = conjSections (a ≫ g) (φ.res a) :=
  HomSections.ext_app fun _ f x ↦ by
    rw [HomSections.res_app, conjSections_app, conjSections_app, HomSections.res_app, Category.assoc]

/-- The composite of a homomorphism over `T` with a homomorphism over `S`. -/
noncomputable def precompSections {H' : Grp (Over S)} (w : H' ⟶ H) (φ : HomSections H G T) : HomSections H' G T :=
  HomSections.mk' (fun _ f x ↦ φ.app f (x ≫ w.hom.hom))
    (fun _ f x y ↦ by rw [MonObj.mul_comp, φ.app_mul])
    fun _ _ f h x ↦ by rw [Category.assoc, φ.app_comp]

@[simp]
lemma precompSections_app {H' : Grp (Over S)} (w : H' ⟶ H) (φ : HomSections H G T) (f : Z ⟶ T) (x : Z ⟶ H'.X) :
    (precompSections w φ).app f x = φ.app f (x ≫ w.hom.hom) := rfl

lemma res_precompSections {H' : Grp (Over S)} {T' : Over S} (a : T' ⟶ T) (w : H' ⟶ H) (φ : HomSections H G T) :
    (precompSections w φ).res a = precompSections w (φ.res a) := rfl

lemma precompSections_conjSections {H' : Grp (Over S)} (w : H' ⟶ H) (g : T ⟶ G.X) (φ : HomSections H G T) :
    precompSections w (conjSections g φ) = conjSections g (precompSections w φ) := rfl

end Points

lemma comp_conjHom {Z : Over S} (g : 𝟙_ (Over S) ⟶ G.X) (u : H ⟶ G) (y : Z ⟶ H.X) :
    y ≫ conjHom g u = (toUnit Z ≫ g) * (y ≫ u.hom.hom) * (toUnit Z ≫ g)⁻¹ := by
  rw [conjHom, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit]

section Lifting

variable {A : Type u} [CommRing A] {J : Ideal A} (t : Spec (.of A) ⟶ S)

/-- The closed subscheme `Spec (A / J)`, as a scheme over `S`. -/
noncomputable def closedOverMap (J : Ideal A) : (Over.map t).obj (closedOver J) ⟶ nilOver t J :=
  Over.homMk (𝟙 _) (Category.id_comp _)

/-- If homomorphisms of the base changes to `Spec A` can be lifted from `Spec (A / J)` to `Spec A`, so can homomorphisms over `Spec A`. -/
lemma exists_homSections_lift_of (h : ∀ u₀ : (GroupScheme.baseChange (specBase A (A ⧸ J))).obj ((GroupScheme.baseChange t).obj H) ⟶
      (GroupScheme.baseChange (specBase A (A ⧸ J))).obj ((GroupScheme.baseChange t).obj G),
    ∃ u : (GroupScheme.baseChange t).obj H ⟶ (GroupScheme.baseChange t).obj G, (GroupScheme.baseChange (specBase A (A ⧸ J))).map u = u₀)
    (φ₀ : HomSections H G (nilOver t J)) : ∃ φ : HomSections H G (Over.mk t), φ.res (nilIncl t J) = φ₀ := by
  let d := closedOverMap t J
  let φ₁ := pushSections t d φ₀
  obtain ⟨u, hu⟩ := h (homOfSectionsOver (T := closedOver J) φ₁)
  refine ⟨sectionsOfHom (T := Over.mk t) u, HomSections.ext_app fun Z f x ↦ ?_⟩
  let a : Z ⟶ Over.mk t := f ≫ nilIncl t J
  change (leftPoints G a).symm (leftPoints H a x ≫ u.hom.hom) = φ₀.app f x
  let f₁ : overLeft a ⟶ closedOver J := Over.homMk f.left rfl
  have h1 := comp_eq_app_of_baseChange (T := closedOver J) hu f₁ (leftPoints H a x)
  refine (leftPoints G a).injective ?_
  refine (MulEquiv.apply_symm_apply (leftPoints G a) _).trans (h1.trans ?_)
  have h2 : GroupScheme.pointsMulEquiv t H.X (overLeft a) (leftPoints H a x) = (overLeftIso a).hom ≫ x :=
    pointsMulEquiv_leftPoints a x
  have h3 : (Over.map t).map f₁ ≫ d = (overLeftIso a).hom ≫ f := by
    ext1
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    rw [Category.id_comp, Category.comp_id]
  change (GroupScheme.pointsMulEquiv t G.X (overLeft a)).symm (φ₀.app ((Over.map t).map f₁ ≫ d)
    (GroupScheme.pointsMulEquiv t H.X (overLeft a) (leftPoints H a x))) = _
  rw [h2, h3, HomSections.app_comp]
  rfl

/-- IX 3.6: a homomorphism over `Spec (A / J)`, with `J` nilpotent, from a group of multiplicative type to a smooth group comes from a
homomorphism over `Spec A`. (Here `H` and `G` are group schemes over `S`, and `Spec A` is a scheme over `S`.) -/
theorem exists_homSections_lift (hH : IsMultiplicativeType H) [Smooth G.X.hom] (hJ : IsNilpotent J)
    (φ₀ : HomSections H G (nilOver t J)) : ∃ φ : HomSections H G (Over.mk t), φ.res (nilIncl t J) = φ₀ := by
  have hG : Smooth ((GroupScheme.baseChange t).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom t))
  exact exists_homSections_lift_of t (exists_hom_of_smooth (hH.baseChange t) hJ) φ₀

/-- X 2.1: a homomorphism over `Spec (A / J)`, with `J` nilpotent, between groups of multiplicative type comes from a homomorphism over
`Spec A`. -/
theorem exists_homSections_lift_of_isMultiplicativeType (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G) (hJ : IsNilpotent J)
    (φ₀ : HomSections H G (nilOver t J)) : ∃ φ : HomSections H G (Over.mk t), φ.res (nilIncl t J) = φ₀ := by
  have := surjective_specBase hJ
  exact exists_homSections_lift_of t
    (bijective_baseChange_map (isUniversalHomeomorph_of_isClosedImmersion (specBase A (A ⧸ J))) (hH.baseChange t) (hG.baseChange t)).2 φ₀

/-- IX 3.3: let `φ, ψ` be homomorphisms over `Spec A` from a group of multiplicative type to a smooth group, and `J` a nilpotent ideal. If
`ψ = int(g₀) ∘ φ` over `Spec (A / J)`, then `g₀` comes from a point `g` of `G` with values in `Spec A` such that `ψ = int(g) ∘ φ`. -/
theorem exists_conjSections_lift (hH : IsMultiplicativeType H) [Smooth G.X.hom] (hJ : IsNilpotent J)
    (φ ψ : HomSections H G (Over.mk t)) (g₀ : nilOver t J ⟶ G.X)
    (h : ψ.res (nilIncl t J) = conjSections g₀ (φ.res (nilIncl t J))) :
    ∃ g : Over.mk t ⟶ G.X, nilIncl t J ≫ g = g₀ ∧ ψ = conjSections g φ := by
  let d := closedOverMap t J
  have hG : Smooth ((GroupScheme.baseChange t).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom t))
  let T : Over S := Over.mk t
  let HA := (GroupScheme.baseChange t).obj H
  let GA := (GroupScheme.baseChange t).obj G
  let u : HA ⟶ GA := homOfSectionsOver (T := T) φ
  let v : HA ⟶ GA := homOfSectionsOver (T := T) ψ
  let g₁ : closedOver J ⟶ GA.X := (GroupScheme.pointsMulEquiv t G.X (closedOver J)).symm (d ≫ g₀)
  obtain ⟨g, hg, hgv⟩ := exists_conj_of_smooth (hH.baseChange t) hJ u v g₁ (by
    let P : Over (Spec (.of A)) := closedPart J HA
    refine (GroupScheme.pointsMulEquiv t G.X P).injective ?_
    refine (comp_homOfSectionsOver (T := T) ψ (X := P) (closedPartι J HA)).trans ?_
    let y : (Over.map t).obj P ⟶ H.X := GroupScheme.pointsMulEquiv t H.X P (closedPartι J HA)
    let c : (Over.map t).obj P ⟶ nilOver t J := (Over.map t).map (closedPartHom J HA) ≫ d
    have hc : (mapHom (T := T) P : (Over.map t).obj P ⟶ T) = c ≫ nilIncl t J := by
      ext1
      change _ = (_ ≫ 𝟙 _) ≫ _
      rw [Category.comp_id]
      rfl
    have h1 : ψ.app (c ≫ nilIncl t J) y = (c ≫ g₀) * φ.app (c ≫ nilIncl t J) y * (c ≫ g₀)⁻¹ :=
      congrArg (fun θ : HomSections H G (nilOver t J) ↦ θ.app c y) h
    have h2 := comp_homOfSectionsOver (T := T) φ (X := P) (closedPartι J HA)
    have h3 : GroupScheme.pointsMulEquiv t G.X P (closedPartHom J HA ≫ g₁) = c ≫ g₀ := by
      refine (GroupScheme.pointsMulEquiv_comp t G.X _ _).trans ?_
      refine (congrArg (_ ≫ ·) (MulEquiv.apply_symm_apply _ _)).trans ?_
      exact (Category.assoc _ _ _).symm
    refine (show ψ.app (mapHom (T := T) P) y = _ from ?_)
    rw [hc, h1]
    refine Eq.symm ((map_mul (GroupScheme.pointsMulEquiv t G.X P) _ _).trans ?_)
    refine congrArg₂ (· * ·) ((map_mul (GroupScheme.pointsMulEquiv t G.X P) _ _).trans (congrArg₂ (· * ·) h3 (h2.trans ?_)))
      ((map_inv (GroupScheme.pointsMulEquiv t G.X P) _).trans (congrArg (·⁻¹) h3))
    change φ.app (mapHom (T := T) P) y = _
    rw [hc])
  -- the point of `G` with values in `T`
  let g' : overLeft (𝟙 T) ⟶ GA.X := g
  let g₂ : T ⟶ G.X := (leftPoints G (𝟙 T)).symm g'
  have key {Z : Over S} (f : Z ⟶ T) : leftPoints G f (f ≫ g₂) = toUnit _ ≫ g := by
    refine (GroupScheme.pointsMulEquiv t G.X (overLeft f)).injective ?_
    refine (pointsMulEquiv_leftPoints (H := G) f (f ≫ g₂)).trans ?_
    refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp t G.X _ _).symm
    have e1 : g₂ = (overLeftIso (𝟙 T)).inv ≫ GroupScheme.pointsMulEquiv t G.X (overLeft (𝟙 T)) g' := rfl
    rw [e1, ← Category.assoc, ← Category.assoc]
    have e2 : ((overLeftIso f).hom ≫ f) ≫ (overLeftIso (𝟙 T)).inv =
        (Over.map t).map (toUnit (overLeft f) : overLeft f ⟶ overLeft (𝟙 T)) := by
      ext1
      change (𝟙 _ ≫ f.left) ≫ 𝟙 _ = f.left
      rw [Category.id_comp, Category.comp_id]
    rw [e2]
    rfl
  refine ⟨g₂, ?_, HomSections.ext_app fun Z f x ↦ ?_⟩
  · refine (leftPoints G (nilIncl t J)).injective ((key (nilIncl t J)).trans ?_)
    refine hg.trans ?_
    refine (GroupScheme.pointsMulEquiv t G.X (closedOver J)).injective ?_
    refine (MulEquiv.apply_symm_apply _ _).trans ?_
    exact (pointsMulEquiv_leftPoints (H := G) (nilIncl t J) g₀).symm
  · refine (leftPoints G f).injective ?_
    refine (leftPoints_app ψ f x).symm.trans ?_
    have h4 : leftPoints H f x ≫ v.hom.hom = leftPoints H f x ≫ conjHom g u := congrArg (leftPoints H f x ≫ ·) hgv
    refine h4.trans ((comp_conjHom g u (leftPoints H f x)).trans ?_)
    rw [conjSections_app, map_mul, map_mul, map_inv]
    have h5 := leftPoints_app φ f x
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (key f).symm h5) (congrArg (·⁻¹) (key f).symm)

end Lifting

section Functors

variable (H G)

/-- The functor `M_H = Hom(H, G)`: its points over `T` are the homomorphisms `H_T ⟶ G_T`. -/
noncomputable abbrev homFunctor : (Over S)ᵒᵖ ⥤ Type (u + 1) := groupHomFunctor (yonedaGrpObj H.X) (yonedaGrpObj G.X)

variable {H G}

lemma homFunctor_map {T T' : Over S} (f : T' ⟶ T) (φ : HomSections H G T) : (homFunctor H G).map f.op φ = φ.res f := rfl

/-- XI 2.1: if `H` is of multiplicative type and `G` is smooth, the functor `M_H = Hom(H, G)` is formally smooth. -/
theorem isFormallySmooth_homFunctor (hH : IsMultiplicativeType H) [Smooth G.X.hom] : IsFormallySmooth (homFunctor H G) :=
  fun _ _ _ hJ t φ₀ ↦ exists_homSections_lift t hH hJ φ₀

/-- XI 2.2: let `w : H₁ ⟶ H₂` be a homomorphism of groups of multiplicative type, and `G` smooth. The morphism
`Hom(H₂, G) ⟶ Hom(H₁, G)` defined by `w` is formally smooth. -/
theorem isFormallySmoothHom_precomp {H₁ H₂ : Grp (Over S)} (h₁ : IsMultiplicativeType H₁) (h₂ : IsMultiplicativeType H₂) (w : H₁ ⟶ H₂)
    [Smooth G.X.hom] :
    IsFormallySmoothHom (F := homFunctor H₂ G) (G := homFunctor H₁ G) fun _ φ ↦ precompSections (H := H₂) (G := G) w φ := by
  intro A _ J hJ t φ₀ ψ hψ
  obtain ⟨φ, hφ⟩ := exists_homSections_lift t h₂ hJ φ₀
  obtain ⟨g, hg, hgψ⟩ := exists_conjSections_lift t h₁ hJ (precompSections w φ) ψ 1 (by
    rw [conjSections_one, res_precompSections, hφ]
    exact hψ.symm)
  refine ⟨conjSections g φ, ?_, ?_⟩
  · refine (res_conjSections (nilIncl t J) g φ).trans ?_
    rw [hg, conjSections_one, hφ]
  · exact hgψ.symm

lemma res_id {T : Over S} (φ : HomSections H G T) : φ.res (𝟙 T) = φ := HomSections.ext_app fun _ f x ↦ by
  rw [HomSections.res_app, Category.comp_id]

lemma res_comp {T T' T'' : Over S} (f : T' ⟶ T) (g : T'' ⟶ T') (φ : HomSections H G T) : φ.res (g ≫ f) = (φ.res f).res g :=
  HomSections.ext_app fun _ k x ↦ by
    rw [HomSections.res_app, HomSections.res_app, HomSections.res_app, Category.assoc]

/-- The functor `G ×_S M_H`. -/
noncomputable def pointHomFunctor (H G : Grp (Over S)) : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := (T.unop ⟶ G.X) × HomSections H G T.unop
  map {T T'} f := TypeCat.ofHom fun x : (T.unop ⟶ G.X) × HomSections H G T.unop ↦ (f.unop ≫ x.1, x.2.res f.unop)
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact Prod.ext (Category.id_comp _) (res_id _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact Prod.ext (Category.assoc _ _ _) (res_comp _ _ _)

/-- The functor `M_H ×_S M_H`. -/
noncomputable def homHomFunctor (H G : Grp (Over S)) : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := HomSections H G T.unop × HomSections H G T.unop
  map {T T'} f := TypeCat.ofHom fun x : HomSections H G T.unop × HomSections H G T.unop ↦ (x.1.res f.unop, x.2.res f.unop)
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact Prod.ext (res_id _) (res_id _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact Prod.ext (res_comp _ _ _) (res_comp _ _ _)

/-- XI 2.3: the morphism `R : G ×_S M ⟶ M ×_S M`, with `M = Hom(H, G)`, defined by `(g, v) ↦ (int(g) ∘ v, v)`. -/
noncomputable def conjGraph ⦃T : Over S⦄ (x : (pointHomFunctor H G).obj (op T)) : (homHomFunctor H G).obj (op T) :=
  (conjSections (H := H) (G := G) x.1 x.2, x.2)

lemma isNatural_conjGraph : IsNatural (conjGraph (H := H) (G := G)) := fun _ _ f x ↦
  Prod.ext (res_conjSections f x.1 x.2).symm rfl

/-- XI 2.3: if `H` is of multiplicative type and `G` is smooth, the morphism `R : G ×_S M ⟶ M ×_S M`, with values `(int(g) ∘ v, v)`, is
formally smooth. -/
theorem isFormallySmoothHom_conjGraph (hH : IsMultiplicativeType H) [Smooth G.X.hom] :
    IsFormallySmoothHom (conjGraph (H := H) (G := G)) := by
  intro A _ J hJ t ⟨g₀, φ₀⟩ ⟨ψ, φ⟩ h
  have h1 : conjSections (H := H) (G := G) g₀ φ₀ = ψ.res (nilIncl t J) := congrArg Prod.fst h
  have h2 : φ₀ = φ.res (nilIncl t J) := congrArg Prod.snd h
  subst h2
  obtain ⟨g, hg, hgψ⟩ := exists_conjSections_lift t hH hJ φ ψ g₀ h1.symm
  exact ⟨(g, φ), Prod.ext hg rfl, Prod.ext hgψ.symm rfl⟩

/-- A homomorphism, as a homomorphism over an `S`-scheme. -/
noncomputable def constSections (u : H ⟶ G) (T : Over S) : HomSections H G T :=
  HomSections.mk' (fun _ _ x ↦ x ≫ u.hom.hom) (fun _ _ x y ↦ by rw [MonObj.mul_comp]) fun _ _ _ h x ↦ Category.assoc _ _ _

@[simp]
lemma constSections_app (u : H ⟶ G) {T Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) : (constSections u T).app f x = x ≫ u.hom.hom := rfl

lemma res_constSections (u : H ⟶ G) {T T' : Over S} (a : T' ⟶ T) : (constSections u T).res a = constSections u T' := rfl

/-- XI 2.4: the transporter `Transp(v₁, v₂)`: its points over `T` are the points `g` of `G` with `int(g) ∘ v₁ = v₂` over `T`. -/
noncomputable def transporter (v₁ v₂ : H ⟶ G) : Subfunctor (yoneda.obj G.X) where
  obj T := {g : T.unop ⟶ G.X | conjSections g (constSections v₁ T.unop) = constSections v₂ T.unop}
  map {T T'} f g hg := by
    have hg' : conjSections (show T.unop ⟶ G.X from g) (constSections v₁ T.unop) = constSections v₂ T.unop := hg
    change conjSections (f.unop ≫ (show T.unop ⟶ G.X from g)) (constSections v₁ T'.unop) = constSections v₂ T'.unop
    rw [← res_constSections v₁ f.unop, ← res_conjSections, hg', res_constSections]

/-- XI 2.4: the centralizer of a homomorphism: its points over `T` are the points of `G` that commute with the values of `v`. -/
noncomputable abbrev centralizerFunctor (v : H ⟶ G) : Subfunctor (yoneda.obj G.X) := transporter v v

lemma mem_transporter_iff (v₁ v₂ : H ⟶ G) {T : Over S} (g : T ⟶ G.X) : g ∈ (transporter v₁ v₂).obj (op T) ↔
    ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ H.X), (f ≫ g) * (x ≫ v₁.hom.hom) * (f ≫ g)⁻¹ = x ≫ v₂.hom.hom :=
  ⟨fun h _ f x ↦ congrArg (fun φ : HomSections H G T ↦ φ.app f x) h, fun h ↦ HomSections.ext_app fun _ f x ↦ h f x⟩

/-- XI 2.4: if `H` is of multiplicative type and `G` is smooth, the transporter `Transp(v₁, v₂)` is formally smooth over `S`. -/
theorem isFormallySmooth_transporter (hH : IsMultiplicativeType H) [Smooth G.X.hom] (v₁ v₂ : H ⟶ G) :
    IsFormallySmooth (transporter v₁ v₂).toFunctor := by
  intro A _ J hJ t ⟨g₀, hg₀⟩
  have hg₀' : conjSections (show nilOver t J ⟶ G.X from g₀) (constSections v₁ (nilOver t J)) = constSections v₂ (nilOver t J) := hg₀
  obtain ⟨g, hg, hgψ⟩ := exists_conjSections_lift t hH hJ (constSections v₁ (Over.mk t)) (constSections v₂ (Over.mk t)) g₀ hg₀'.symm
  exact ⟨⟨g, hgψ.symm⟩, Subtype.ext hg⟩

/-- XI 2.4: if `H` is of multiplicative type and `G` is smooth, the centralizer of a homomorphism `v : H ⟶ G` is formally smooth over `S`. -/
theorem isFormallySmooth_centralizer (hH : IsMultiplicativeType H) [Smooth G.X.hom] (v : H ⟶ G) :
    IsFormallySmooth (centralizerFunctor v).toFunctor := isFormallySmooth_transporter hH v v

end Functors

section SubgroupTransporter

variable {K : Grp (Over S)}

/-- The composite of a homomorphism over `T` with a homomorphism `k : K ⟶ G` over `S`. -/
noncomputable def postcompSections {T : Over S} (k : K ⟶ G) (φ : HomSections H K T) : HomSections H G T :=
  HomSections.mk' (fun _ f x ↦ φ.app f x ≫ k.hom.hom) (fun _ f x y ↦ by rw [φ.app_mul, MonObj.mul_comp])
    fun _ _ f h x ↦ by rw [φ.app_comp, Category.assoc]

@[simp]
lemma postcompSections_app {T Z : Over S} (k : K ⟶ G) (φ : HomSections H K T) (f : Z ⟶ T) (x : Z ⟶ H.X) :
    (postcompSections k φ).app f x = φ.app f x ≫ k.hom.hom := rfl

lemma res_postcompSections {T T' : Over S} (a : T' ⟶ T) (k : K ⟶ G) (φ : HomSections H K T) :
    (postcompSections k φ).res a = postcompSections k (φ.res a) := rfl

/-- XI 2.5: the transporter `Transp(u, K)` of a homomorphism `u : H ⟶ G` to a subgroup `k : K ⟶ G`: its points over `T` are the points `g` of
`G` such that `int(g) ∘ u` factors through `K` over `T`. -/
noncomputable def subgroupTransporter (u : H ⟶ G) (k : K ⟶ G) : Subfunctor (yoneda.obj G.X) where
  obj T := {g : T.unop ⟶ G.X | ∀ ⦃Z : Over S⦄ (f : Z ⟶ T.unop) (x : Z ⟶ H.X),
    ∃ y : Z ⟶ K.X, y ≫ k.hom.hom = (f ≫ g) * (x ≫ u.hom.hom) * (f ≫ g)⁻¹}
  map {T T'} f g hg Z f' x := by
    have hg' : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T.unop) (x : Z ⟶ H.X),
      ∃ y : Z ⟶ K.X, y ≫ k.hom.hom = (f ≫ (show T.unop ⟶ G.X from g)) * (x ≫ u.hom.hom) * (f ≫ (show T.unop ⟶ G.X from g))⁻¹ := hg
    obtain ⟨y, hy⟩ := hg' (f' ≫ f.unop) x
    refine ⟨y, hy.trans ?_⟩
    rw [Category.assoc]
    rfl

/-- The homomorphism `int(g) ∘ u : H ⟶ K` over `T`, for a point `g` of `Transp(u, K)`. -/
lemma exists_sections_of_mem_subgroupTransporter {u : H ⟶ G} {k : K ⟶ G} [Mono k.hom.hom] {T : Over S} {g : T ⟶ G.X}
    (hg : g ∈ (subgroupTransporter u k).obj (op T)) : ∃ w : HomSections H K T, postcompSections k w = conjSections g (constSections u T) := by
  have hg' : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ H.X), ∃ y : Z ⟶ K.X, y ≫ k.hom.hom = (f ≫ g) * (x ≫ u.hom.hom) * (f ≫ g)⁻¹ := hg
  choose a ha using hg'
  refine ⟨HomSections.mk' (fun Z f x ↦ a f x) (fun Z f x y ↦ ?_) (fun Z Z' f h x ↦ ?_), HomSections.ext_app fun Z f x ↦ ha f x⟩
  · rw [← cancel_mono k.hom.hom, ha, MonObj.mul_comp, MonObj.mul_comp, ha, ha]
    group
  · rw [← cancel_mono k.hom.hom, ha]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [ha, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Category.assoc]

/-- XI 2.5: let `H` be of multiplicative type, `G` smooth, `u : H ⟶ G` a homomorphism, and `K` a subgroup of `G` (here: a monomorphism
`k : K ⟶ G`) that is smooth or of multiplicative type. Then `Transp(u, K)` is formally smooth over `S`. -/
theorem isFormallySmooth_subgroupTransporter (hH : IsMultiplicativeType H) [Smooth G.X.hom] (u : H ⟶ G) (k : K ⟶ G) [Mono k.hom.hom]
    (hK : Smooth K.X.hom ∨ IsMultiplicativeType K) : IsFormallySmooth (subgroupTransporter u k).toFunctor := by
  intro A _ J hJ t ⟨g₀, hg₀⟩
  obtain ⟨w₀, hw₀⟩ := exists_sections_of_mem_subgroupTransporter (T := nilOver t J) (g := g₀) hg₀
  obtain ⟨w, hw⟩ : ∃ w : HomSections H K (Over.mk t), w.res (nilIncl t J) = w₀ := by
    rcases hK with hK | hK
    · exact exists_homSections_lift t hH hJ w₀
    · exact exists_homSections_lift_of_isMultiplicativeType t hH hK hJ w₀
  obtain ⟨g, hg, hgψ⟩ := exists_conjSections_lift t hH hJ (constSections u (Over.mk t)) (postcompSections k w) g₀ (by
    rw [res_postcompSections, hw, hw₀, res_constSections])
  refine ⟨⟨g, fun Z f x ↦ ⟨w.app f x, ?_⟩⟩, Subtype.ext hg⟩
  exact congrArg (fun φ : HomSections H G (Over.mk t) ↦ φ.app f x) hgψ

end SubgroupTransporter

end SGA.SGA3.ExposeXI
