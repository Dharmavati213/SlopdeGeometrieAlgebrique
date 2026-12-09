/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctor

/-!
# SGA 3, Exposé VI_B, 6.6 and 6.8: central and characteristic subgroup functors

For a group functor `G` on a category `C` and a subgroup functor `H` (`SubgroupFunctor`):

* 6.6: `H` is invariant if its normalizer is `G` (`IsNormal`, `isNormal_iff_normalizer_eq_top`),
  central if its centralizer is `G` (`IsCentral`), characteristic if every automorphism of the
  restriction `G_T` of `G` to the objects over `T` maps `H_T` into itself, for every `T`
  (`IsCharacteristic`). A central or a characteristic subgroup is invariant
  (`IsCentral.isNormal`, `IsCharacteristic.isNormal`, by the inner automorphisms `innerAut`).
* 6.8: the centre of `G` is central and characteristic (`isCentral_center`,
  `isCharacteristic_center`).

* 6.7, invariance: for a homomorphism of group objects `u : H ⟶ G` in a cartesian monoidal category
  (for instance group schemes over `S`), its image `range u` is invariant iff the morphism
  `H × G ⟶ G`, `(h, g) ↦ g⁻¹ h g`, factors through `u` (`isNormal_range_iff`), and it is
  central iff that morphism is `u ∘ pr₁` (`centralizer_range_eq_top_iff`); it is characteristic iff
  every automorphism of `G_T` sends the points `u ∘ x` to points of the image
  (`isCharacteristic_range_iff`; automorphisms of the group functor `G_T`, which are those of the
  `T`-group `G_T` by Yoneda).

The second sentence of 6.8 (`G⁰` is characteristic) is in `CharacteristicNeutral`.
-/

universe w v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.SubgroupFunctor

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} (H : SubgroupFunctor G)

/-- SGA 3 VI_B 6.6: `H` is central in `G` if its centralizer is `G`. -/
def IsCentral : Prop := H.centralizer = ⊤

/-- SGA 3 VI_B 6.6: `H` is characteristic in `G` if, for every `T` and every automorphism `a` of the
group functor `G_T` (the restriction of `G` to objects over `T`), `a(H_T) ⊆ H_T`. -/
def IsCharacteristic : Prop :=
  ∀ (T : C) (a : (Over.forget T).op ⋙ G ≅ (Over.forget T).op ⋙ G) (U : (Over T)ᵒᵖ)
    (x : G.obj (op (unop U).left)), x ∈ H.obj (op (unop U).left) →
      (a.hom.app U).hom x ∈ H.obj (op (unop U).left)

/-- SGA 3 VI_B 6.6, N.B.: a central subgroup is invariant. -/
lemma IsCentral.isNormal {H : SubgroupFunctor G} (h : H.IsCentral) : H.IsNormal := by
  rw [isNormal_iff_normalizer_eq_top]
  refine ext fun U ↦ ?_
  rw [top_obj, eq_top_iff]
  intro g _
  have hg : g ∈ H.centralizer.obj U := by rw [h]; trivial
  exact PresheafAction.centralizer_le_normalizer _ _ U hg

variable (G) in
/-- Conjugation by a section `g` of `G` over `T`, as an automorphism of `G_T`. -/
def innerAut {T : C} (g : G.obj (op T)) : (Over.forget T).op ⋙ G ≅ (Over.forget T).op ⋙ G :=
  NatIso.ofComponents
    (fun V ↦ (MulAut.conj ((G.map (unop V).hom.op).hom g)).toGrpIso)
    fun {V W} h ↦ by
      ext x
      have hw : (G.map (unop W).hom.op).hom g =
          (G.map h.unop.left.op).hom ((G.map (unop V).hom.op).hom g) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Over.w h.unop]
      simp [MulEquiv.toGrpIso, hw]

/-- SGA 3 VI_B 6.6, N.B.: a characteristic subgroup is invariant. -/
lemma IsCharacteristic.isNormal {H : SubgroupFunctor G} (h : H.IsCharacteristic) : H.IsNormal := by
  intro U
  refine ⟨fun x hx g ↦ ?_⟩
  have := h (unop U) (innerAut G g) (op (Over.mk (𝟙 (unop U)))) x hx
  simpa [innerAut] using this

/-- SGA 3 VI_B 6.8: the centre of `G` is central. -/
lemma isCentral_center : (center G).IsCentral := by
  refine ext fun U ↦ ?_
  rw [top_obj, eq_top_iff]
  intro g _
  rw [mem_centralizer_obj]
  intro V f x hx
  simpa using ((mem_center_obj x).1 hx (𝟙 V) ((G.map f).hom g)).symm

/-- SGA 3 VI_B 6.8: the centre of `G` is characteristic. -/
lemma isCharacteristic_center : (center G).IsCharacteristic := by
  intro T a U x hx
  rw [mem_center_obj]
  intro V f y
  let V' : Over T := Over.mk (f.unop ≫ (unop U).hom)
  let h : U ⟶ op V' := (Over.homMk f.unop rfl : V' ⟶ unop U).op
  have hnat : (G.map f).hom ((a.hom.app U).hom x) = (a.hom.app (op V')).hom ((G.map f).hom x) :=
    (ConcreteCategory.congr_hom (a.hom.naturality h) x).symm
  have hy : y = (a.hom.app (op V')).hom ((a.inv.app (op V')).hom y) := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
    rfl
  rw [hnat, hy]
  have hc := (mem_center_obj x).1 hx f ((a.inv.app (op V')).hom y)
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul, hc.eq]

section Representable

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G H : C} [GrpObj G]
  [GrpObj H]

/-- The image of a homomorphism `u : H ⟶ G` of group objects, as a subgroup functor of `G`. -/
def range (u : H ⟶ G) [IsMonHom u] : SubgroupFunctor (yonedaGrpObj G) where
  obj T := ((yonedaGrpObjHom u).app T).hom.range
  map_mem {T T'} f x hx := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨f.unop ≫ y, Category.assoc _ _ _⟩

lemma mem_range_obj (u : H ⟶ G) [IsMonHom u] {T : Cᵒᵖ} (x : T.unop ⟶ G) :
    x ∈ (range u).obj T ↔ ∃ y : T.unop ⟶ H, y ≫ u = x := Iff.rfl

/-- Precomposition is a homomorphism for the group structures of `Hom(-, G)`. -/
lemma comp_mul_comp {X Y : C} (z : X ⟶ Y) (a b : Y ⟶ G) : z ≫ (a * b) = (z ≫ a) * (z ≫ b) :=
  map_mul ((yonedaGrpObj G).map z.op).hom a b

lemma comp_inv_comp {X Y : C} (z : X ⟶ Y) (a : Y ⟶ G) : z ≫ a⁻¹ = (z ≫ a)⁻¹ :=
  map_inv ((yonedaGrpObj G).map z.op).hom a

/-- **SGA 3 VI_B 6.7**: the image of `u : H ⟶ G` is invariant iff the morphism
`H × G ⟶ G`, `(h, g) ↦ g⁻¹ h g`, factors through `u`. -/
theorem isNormal_range_iff (u : H ⟶ G) [IsMonHom u] :
    (range u).IsNormal ↔ ∃ c : H ⊗ G ⟶ H, c ≫ u = (snd H G)⁻¹ * (fst H G ≫ u) * snd H G := by
  constructor
  · intro h
    have := (h (op (H ⊗ G))).conj_mem (fst H G ≫ u) ⟨fst H G, rfl⟩ (snd H G)⁻¹
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.trans (congrArg _ (inv_inv (snd H G)))⟩
  · rintro ⟨c, hc⟩ T
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hx
    let g' : T.unop ⟶ G := g
    let y' : T.unop ⟶ H := y
    refine ⟨lift y' g'⁻¹ ≫ c, ?_⟩
    change (lift y' g'⁻¹ ≫ c) ≫ u = g' * (y' ≫ u) * g'⁻¹
    have e1 : lift y' g'⁻¹ ≫ snd H G = g'⁻¹ := lift_snd _ _
    have e2 : lift y' g'⁻¹ ≫ fst H G = y' := lift_fst _ _
    rw [Category.assoc, hc, comp_mul_comp, comp_mul_comp, comp_inv_comp, e1, ← Category.assoc, e2,
      inv_inv]

/-- **SGA 3 VI_B 6.7**: the image of `u : H ⟶ G` is central iff `(h, g) ↦ g⁻¹ h g` is `u ∘ pr₁`. -/
theorem centralizer_range_eq_top_iff (u : H ⟶ G) [IsMonHom u] :
    (range u).centralizer = ⊤ ↔ (snd H G)⁻¹ * (fst H G ≫ u) * snd H G = fst H G ≫ u := by
  constructor
  · intro h
    have hg : (snd H G : (yonedaGrpObj G).obj (op (H ⊗ G))) ∈ (range u).centralizer.obj _ := by
      rw [h]; trivial
    have hc := (mem_centralizer_obj _ _).1 hg (𝟙 _) (fst H G ≫ u) ⟨fst H G, rfl⟩
    simp only [Functor.map_id, GrpCat.hom_id] at hc
    change snd H G * (fst H G ≫ u) = (fst H G ≫ u) * snd H G at hc
    rw [_root_.mul_assoc, ← hc, inv_mul_cancel_left]
  · intro hc
    refine ext fun T ↦ ?_
    rw [top_obj, eq_top_iff]
    intro g _
    rw [mem_centralizer_obj]
    rintro V f _ ⟨y, rfl⟩
    let g' : V.unop ⟶ G := ((yonedaGrpObj G).map f).hom g
    let y' : V.unop ⟶ H := y
    have h1 : lift y' g' ≫ ((snd H G)⁻¹ * (fst H G ≫ u) * snd H G) = lift y' g' ≫ fst H G ≫ u :=
      congrArg (lift y' g' ≫ ·) hc
    rw [comp_mul_comp, comp_mul_comp, comp_inv_comp, lift_snd, ← Category.assoc, lift_fst] at h1
    change g' * (y' ≫ u) = (y' ≫ u) * g'
    calc g' * (y' ≫ u) = g' * (g'⁻¹ * (y' ≫ u) * g') := by rw [h1]
      _ = (y' ≫ u) * g' := by simp only [_root_.mul_assoc, mul_inv_cancel_left]

/-- **SGA 3 VI_B 6.7**, "characteristic": the image of `u : H ⟶ G` is characteristic iff for every
`T` and every automorphism `a` of the group functor `G_T` (a `T`-group automorphism of `G_T`, by
Yoneda), `a ∘ u_T` factors through `u_T`: every point `x` of `H` over `U ⟶ T` has `a(u ∘ x) = u ∘ y`
for some point `y` of `H` over `U`. -/
theorem isCharacteristic_range_iff (u : H ⟶ G) [IsMonHom u] :
    (range u).IsCharacteristic ↔
      ∀ (T : C) (a : (Over.forget T).op ⋙ yonedaGrpObj G ≅ (Over.forget T).op ⋙ yonedaGrpObj G)
        (U : (Over T)ᵒᵖ) (x : (unop U).left ⟶ H),
        ∃ y : (unop U).left ⟶ H, y ≫ u = (a.hom.app U).hom (x ≫ u) := by
  constructor
  · intro h T a U x
    exact h T a U (x ≫ u) ⟨x, rfl⟩
  · rintro h T a U _ ⟨x, rfl⟩
    exact h T a U x

end Representable

end CategoryTheory.SubgroupFunctor
