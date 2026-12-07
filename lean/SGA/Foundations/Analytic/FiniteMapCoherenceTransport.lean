/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapCoherence
import SGA.Foundations.Analytic.LocalHomeomorphSpace

/-!
# Coherence of direct images is local on the base

Consider a commutative square with `j`, `j'` open immersions, in which `j'` has all the points of
`Y` over the image of `j` in its image (`IsOpenSquare p p' j j'`):
```
Y' --j'--> Y
|p'        |p
v          v
D  --j-->  X
```
Then `p_* 𝒪_Y` is coherent at `j(d)` (in the sense of fibres, `IsDirectImageCoherentAt`) if
`p'_* 𝒪_{Y'}` is coherent at `d` (`IsOpenSquare.isDirectImageCoherentAt`). There is such a square
for every `p` and `j` (`exists_isOpenSquare`), and `p'` is finite if `p` is
(`IsOpenSquare.isFiniteMap`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y D Y' : LocallyRingedSpace.{0}}

/-- Sections over an open set inside the image of an open immersion lift. -/
lemma exists_c_app_eq_of_subset_range {A B : LocallyRingedSpace.{0}} (f : A ⟶ B)
    [hf : IsOpenImmersion f] (U : Opens B) (hU : (U : Set B.toTopCat) ⊆ Set.range f.base)
    (t : A.presheaf.obj (op ((Opens.map f.base).obj U))) :
    ∃ s : B.presheaf.obj (op U), f.c.app (op U) s = t := by
  have hU' : hf.base_open.functor.obj ((Opens.map f.base).obj U) = U :=
    Opens.ext (Set.image_preimage_eq_of_subset hU)
  have hiso : IsIso (f.c.app (op U)) := by
    have h := hf.c_iso ((Opens.map f.base).obj U)
    rw [hU'] at h
    exact h
  exact (ConcreteCategory.bijective_of_isIso (f.c.app (op U))).2 t

/-- A commutative square whose horizontal maps are open immersions (assumed separately), and in
which `Y'` is the part of `Y` over the image of `D`. -/
structure IsOpenSquare (p : Y ⟶ X) (p' : Y' ⟶ D) (j : D ⟶ X) (j' : Y' ⟶ Y) : Prop where
  w : p' ≫ j = j' ≫ p
  mem_range : ∀ y : Y, p.base y ∈ Set.range j.base → y ∈ Set.range j'.base

/-- The part of `Y` over an open subspace of `X`. -/
theorem exists_isOpenSquare (p : Y ⟶ X) (j : D ⟶ X) [hj : IsOpenImmersion j] :
    ∃ (Y' : LocallyRingedSpace.{0}) (p' : Y' ⟶ D) (j' : Y' ⟶ Y),
      IsOpenImmersion j' ∧ IsOpenSquare p p' j j' := by
  let U : Opens Y := (Opens.map p.base).obj ⟨Set.range j.base, hj.base_open.isOpen_range⟩
  have hU : Set.range (Y.ofRestrict U.isOpenEmbedding).base = (U : Set Y.toTopCat) :=
    TopologicalSpace.Opens.set_range_inclusion' U
  have hle : Set.range (Y.ofRestrict U.isOpenEmbedding ≫ p).base ⊆ Set.range j.base := by
    rintro _ ⟨y, rfl⟩
    exact y.2
  refine ⟨Y.restrict U.isOpenEmbedding, IsOpenImmersion.lift j _ hle,
    Y.ofRestrict U.isOpenEmbedding, inferInstance, IsOpenImmersion.lift_fac _ _ _, fun y hy ↦ ?_⟩
  rw [hU]
  exact hy

namespace IsOpenSquare

variable {p : Y ⟶ X} {p' : Y' ⟶ D} {j : D ⟶ X} {j' : Y' ⟶ Y} (H : IsOpenSquare p p' j j')

include H

lemma base_apply (y : Y') : p.base (j'.base y) = j.base (p'.base y) :=
  (congrArg (fun k : Y' ⟶ X ↦ k.base y) H.w).symm

lemma preimage_eq (W : Opens X) :
    (Opens.map j'.base).obj ((Opens.map p.base).obj W) =
      (Opens.map p'.base).obj ((Opens.map j.base).obj W) :=
  Opens.ext (Set.ext fun y ↦ by
    change p.base (j'.base y) ∈ W ↔ j.base (p'.base y) ∈ W
    rw [H.base_apply])

lemma mem_fiber {d : D} (y : p'.base ⁻¹' {d}) : j'.base y.1 ∈ p.base ⁻¹' {j.base d} := by
  change p.base (j'.base y.1) = j.base d
  rw [H.base_apply, show p'.base y.1 = d from y.2]

/-- The sections over `p⁻¹ W`, restricted to `Y'`. -/
def restrictSections (W : Opens X) :
    Y.presheaf.obj (op ((Opens.map p.base).obj W)) →+*
      Y'.presheaf.obj (op ((Opens.map p'.base).obj ((Opens.map j.base).obj W))) :=
  (j'.c.app (op ((Opens.map p.base).obj W)) ≫
    Y'.presheaf.map (eqToHom (congrArg op (H.preimage_eq W)))).hom

lemma germ_restrictSections (W : Opens X) (s : Y.presheaf.obj (op ((Opens.map p.base).obj W)))
    (y : Y') (hy : y ∈ (Opens.map p'.base).obj ((Opens.map j.base).obj W))
    (hy' : j'.base y ∈ (Opens.map p.base).obj W) :
    Y'.presheaf.germ _ y hy (H.restrictSections W s) =
      (j'.stalkMap y).hom (Y.presheaf.germ _ (j'.base y) hy' s) := by
  refine Eq.trans ?_ (LocallyRingedSpace.stalkMap_germ_apply j' _ y hy' s).symm
  exact Y'.presheaf.germ_res_apply _ y hy _

/-- The stalks of `Y` at the points of the fibre over `j(d)` are those of `Y'` over `d`. -/
def fiberMap (d : D) : (∀ y : p.base ⁻¹' {j.base d}, Y.presheaf.stalk y.1) →+*
    ∀ y : p'.base ⁻¹' {d}, Y'.presheaf.stalk y.1 :=
  RingHom.pi fun y ↦ (j'.stalkMap y.1).hom.comp
    (Pi.evalRingHom (fun y : p.base ⁻¹' {j.base d} ↦ Y.presheaf.stalk y.1)
      ⟨j'.base y.1, H.mem_fiber y⟩)

lemma fiberMap_apply (d : D) (g : ∀ y : p.base ⁻¹' {j.base d}, Y.presheaf.stalk y.1)
    (y : p'.base ⁻¹' {d}) :
    H.fiberMap d g y = (j'.stalkMap y.1).hom (g ⟨j'.base y.1, H.mem_fiber y⟩) :=
  rfl

lemma fiberMap_fiberGerm {W : Opens X} (d : D) (hd : j.base d ∈ W)
    (s : Y.presheaf.obj (op ((Opens.map p.base).obj W))) :
    H.fiberMap d (fiberGerm p hd s) =
      fiberGerm p' (W := (Opens.map j.base).obj W) hd (H.restrictSections W s) :=
  funext fun y ↦ (H.germ_restrictSections W s y.1 _ _).symm

/-- Pulling a section of `𝒪_X` back to `Y'` through `Y` or through `D`. -/
lemma restrictSections_c_app (W : Opens X) (a : X.presheaf.obj (op W)) :
    H.restrictSections W (p.c.app (op W) a) =
      p'.c.app (op ((Opens.map j.base).obj W)) (j.c.app (op W) a) := by
  refine TopCat.Presheaf.section_ext Y'.sheaf _ _ _ fun y hy ↦ ?_
  have hy' : j'.base y ∈ (Opens.map p.base).obj W := by
    change p.base (j'.base y) ∈ W
    rw [H.base_apply]
    exact hy
  change Y'.presheaf.germ _ y hy (H.restrictSections W (p.c.app (op W) a)) =
    Y'.presheaf.germ _ y hy (p'.c.app (op ((Opens.map j.base).obj W)) (j.c.app (op W) a))
  rw [H.germ_restrictSections W _ y hy hy']
  have e₁ : (j'.stalkMap y).hom (Y.presheaf.germ ((Opens.map p.base).obj W) (j'.base y) hy'
      (p.c.app (op W) a)) = ((j' ≫ p).stalkMap y).hom (X.presheaf.germ W _ hy' a) :=
    (LocallyRingedSpace.stalkMap_germ_apply j' _ y hy' (p.c.app (op W) a)).trans
      (LocallyRingedSpace.stalkMap_germ_apply (j' ≫ p) W y hy' a).symm
  have e₂ : Y'.presheaf.germ _ y hy (p'.c.app (op ((Opens.map j.base).obj W)) (j.c.app (op W) a)) =
      ((p' ≫ j).stalkMap y).hom (X.presheaf.germ W _ hy a) :=
    (LocallyRingedSpace.stalkMap_germ_apply (p' ≫ j) W y hy a).symm
  rw [e₁, e₂]
  have key : ∀ (k₁ k₂ : Y' ⟶ X) (_ : k₁ = k₂) (h₁ : k₁.base y ∈ W) (h₂ : k₂.base y ∈ W),
      (k₁.stalkMap y).hom (X.presheaf.germ W _ h₁ a) =
        (k₂.stalkMap y).hom (X.presheaf.germ W _ h₂ a) := by
    rintro k₁ _ rfl h₁ h₂
    rfl
  exact key _ _ H.w.symm _ _

lemma fiberMap_fiberHom (d : D) (c : X.presheaf.stalk (j.base d)) :
    H.fiberMap d (fiberHom p (j.base d) c) = fiberHom p' d ((j.stalkMap d).hom c) := by
  obtain ⟨W, hW, a, rfl⟩ := X.presheaf.exists_germ_eq c
  rw [fiberHom_germ, fiberMap_fiberGerm, restrictSections_c_app]
  have e := LocallyRingedSpace.stalkMap_germ_apply j W d hW a
  exact ((congrArg (fiberHom p' d) e).trans
    (fiberHom_germ p' (W := (Opens.map j.base).obj W) hW (j.c.app (op W) a))).symm

section OpenImmersion

variable [hj : IsOpenImmersion j] [hj' : IsOpenImmersion j']

/-- The stalks of `j'` as ring isomorphisms. -/
lemma bijective_fiberMap (d : D) : Function.Bijective (H.fiberMap d) := by
  have hst (y : Y') : Function.Bijective (j'.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (j'.stalkMap y)
  constructor
  · intro g g' h
    funext y
    obtain ⟨y, hy⟩ := y
    obtain ⟨y', rfl⟩ := H.mem_range y ⟨d, hy.symm⟩
    have hy' : y' ∈ p'.base ⁻¹' {d} := by
      exact hj.base_open.injective ((H.base_apply y').symm.trans hy)
    exact (hst y').1 (congrFun h ⟨y', hy'⟩)
  · intro g
    have hex (y : p.base ⁻¹' {j.base d}) : ∃ t : Y.presheaf.stalk y.1,
        ∀ (y' : p'.base ⁻¹' {d}) (e : j'.base y'.1 = y.1),
          (j'.stalkMap y'.1).hom (e ▸ t) = g y' := by
      obtain ⟨y, hy⟩ := y
      obtain ⟨y', rfl⟩ := H.mem_range y ⟨d, hy.symm⟩
      have hy' : y' ∈ p'.base ⁻¹' {d} := by
        exact hj.base_open.injective ((H.base_apply y').symm.trans hy)
      obtain ⟨t, ht⟩ := (hst y').2 (g ⟨y', hy'⟩)
      refine ⟨t, fun y'' e ↦ ?_⟩
      obtain ⟨y'', hy''⟩ := y''
      obtain rfl := hj'.base_open.injective e
      exact ht
    choose t ht using hex
    exact ⟨t, funext fun y' ↦ ht ⟨j'.base y'.1, H.mem_fiber y'⟩ y' rfl⟩

omit H hj' in
/-- The stalk maps of `j` are isomorphisms. -/
private lemma bijective_stalkMap (d : D) : Function.Bijective (j.stalkMap d).hom :=
  ConcreteCategory.bijective_of_isIso (j.stalkMap d)

omit H in
/-- The open set `j(W)`. -/
private lemma exists_image_open (W : Opens D) : ∃ U : Opens X,
    (U : Set X.toTopCat) ⊆ Set.range j.base ∧ ∀ d : D, j.base d ∈ U ↔ d ∈ W := by
  refine ⟨⟨j.base '' (W : Set D.toTopCat), hj.base_open.isOpenMap _ W.isOpen⟩, ?_, fun d ↦ ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact ⟨d, rfl⟩
  · constructor
    · rintro ⟨d', hd', e⟩
      exact hj.base_open.injective e ▸ hd'
    · exact fun hd ↦ ⟨d, hd, rfl⟩

/-- `p_* 𝒪_Y` is of finite type at `j(d)` if `p'_* 𝒪_{Y'}` is at `d`. -/
theorem isDirectImageFiniteAt {d : D} (hd : IsDirectImageFiniteAt p' d) :
    IsDirectImageFiniteAt p (j.base d) := by
  obtain ⟨W, hW, ι, hι, v, hv⟩ := hd
  obtain ⟨U, hU, hUW⟩ := exists_image_open (j := j) W
  -- the sections over `p⁻¹ U` with the given restrictions
  have hle : (Opens.map j'.base).obj ((Opens.map p.base).obj U) ≤ (Opens.map p'.base).obj W := by
    intro y hy
    refine (hUW (p'.base y)).mp ?_
    rw [← H.base_apply]
    exact hy
  choose u hu using fun i ↦ exists_c_app_eq_of_subset_range j' ((Opens.map p.base).obj U)
    (fun y hy ↦ H.mem_range y (hU hy))
    (Y'.presheaf.map (homOfLE hle).op (v i))
  refine ⟨U, (hUW d).mpr hW, ι, hι, u, fun x hx g ↦ ?_⟩
  obtain ⟨e, rfl⟩ := hU hx
  have he : e ∈ W := (hUW e).mp hx
  obtain ⟨c, hc⟩ := hv e he (H.fiberMap e g)
  choose c' hc' using fun i ↦ (bijective_stalkMap (j := j) e).2 (c i)
  refine ⟨c', (H.bijective_fiberMap e).1 ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, fiberMap_fiberHom, hc']
  congr 1
  funext y
  rw [fiberMap_apply, fiberGerm_apply, fiberGerm_apply]
  have hy : y.1 ∈ (Opens.map j'.base).obj ((Opens.map p.base).obj U) := by
    change p.base (j'.base y.1) ∈ U
    rw [H.base_apply]
    refine (hUW _).mpr ?_
    rw [show p'.base y.1 = e from y.2]
    exact he
  refine Eq.trans ?_ (LocallyRingedSpace.stalkMap_germ_apply j' _ y.1 hy (u i)).symm
  rw [hu]
  exact (Y'.presheaf.germ_res_apply (homOfLE hle) y.1 hy (v i)).symm

/-- `p_* 𝒪_Y` has finite relations at `j(d)` if `p'_* 𝒪_{Y'}` has at `d`. -/
theorem hasDirectImageRelationsAt {d : D} (hd : HasDirectImageRelationsAt p' d) :
    HasDirectImageRelationsAt p (j.base d) := by
  intro W hW ι κ _ _ s
  obtain ⟨W', hW'W, hW', μ, hμ, r, hr⟩ := hd ((Opens.map j.base).obj W) hW ι κ
    fun i k ↦ H.restrictSections W (s i k)
  obtain ⟨U, hU, hUW'⟩ := exists_image_open (j := j) W'
  have hUW : U ≤ W := by
    intro x hx
    obtain ⟨e, rfl⟩ := hU hx
    exact hW'W ((hUW' e).mp hx)
  have hle : (Opens.map j.base).obj U ≤ W' := fun e he ↦ (hUW' e).mp he
  choose t ht using fun m i ↦ exists_c_app_eq_of_subset_range j U hU
    (D.presheaf.map (homOfLE hle).op (r m i))
  refine ⟨U, hUW, (hUW' d).mpr hW', μ, hμ, t, fun x hx c ↦ ?_⟩
  obtain ⟨e, rfl⟩ := hU hx
  have he : e ∈ W' := (hUW' e).mp hx
  have hbij := bijective_stalkMap (j := j) e
  have htr (m : μ) (i : ι) : (j.stalkMap e).hom (X.presheaf.germ U (j.base e) hx (t m i)) =
      D.presheaf.germ W' e he (r m i) := by
    refine (LocallyRingedSpace.stalkMap_germ_apply j U e hx (t m i)).trans ?_
    rw [ht]
    exact D.presheaf.germ_res_apply (homOfLE hle) e hx (r m i)
  have h₁ : (∀ k, ∑ i, fiberHom p (j.base e) (c i) * fiberGerm p (hUW hx) (s i k) = 0) ↔
      ∀ k, ∑ i, fiberHom p' e ((j.stalkMap e).hom (c i)) *
        fiberGerm p' (hW'W he) (H.restrictSections W (s i k)) = 0 := by
    refine forall_congr' fun k ↦ ?_
    rw [← (H.bijective_fiberMap e).1.eq_iff, map_zero, map_sum]
    refine Eq.congr (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [map_mul, fiberMap_fiberHom, fiberMap_fiberGerm]
  rw [h₁, hr e he, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    choose b hb using fun m ↦ hbij.2 (a m)
    refine ⟨b, funext fun i ↦ hbij.1 ?_⟩
    refine Eq.trans ?_ (congrFun ha i)
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hb, htr]
  · rintro ⟨b, rfl⟩
    refine ⟨fun m ↦ (j.stalkMap e).hom (b m), funext fun i ↦ ?_⟩
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, htr]

/-- **Coherence of direct images is local on the base.** -/
theorem isDirectImageCoherentAt {d : D} (hd : IsDirectImageCoherentAt p' d) :
    IsDirectImageCoherentAt p (j.base d) :=
  ⟨H.isDirectImageFiniteAt hd.1, H.hasDirectImageRelationsAt hd.2⟩

omit hj' in
/-- A closed map restricted to an open part of the base is closed. -/
lemma isClosedMap (hj' : IsOpenEmbedding j'.base) (hp : IsClosedMap p.base) :
    IsClosedMap p'.base := by
  intro C hC
  -- the closure of `j'(C)` meets the image of `j'` in `j'(C)`
  have h1 : p'.base '' C = j.base ⁻¹' (p.base '' closure (j'.base '' C)) := by
    ext e
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨j'.base y, subset_closure ⟨y, hy, rfl⟩, H.base_apply y⟩
    · rintro ⟨y, hy, hye⟩
      obtain ⟨y', rfl⟩ := H.mem_range y ⟨e, hye.symm⟩
      have hy' : y' ∈ C := by
        have h2 : y' ∈ closure C := by
          rw [hj'.isInducing.closure_eq_preimage_closure_image]
          exact hy
        rwa [hC.closure_eq] at h2
      exact ⟨y', hy', hj.base_open.injective ((H.base_apply y').symm.trans hye)⟩
  rw [h1]
  exact (hp _ isClosed_closure).preimage j.base.hom.continuous

omit hj in
lemma finite_fiber {d : D} (hfin : (p.base ⁻¹' {j.base d}).Finite) :
    (p'.base ⁻¹' {d}).Finite := by
  refine (hfin.preimage (hj'.base_open.injective.injOn)).subset fun y hy ↦ ?_
  exact H.mem_fiber ⟨y, hy⟩

end OpenImmersion

end IsOpenSquare

end AlgebraicGeometry.LocallyRingedSpace
