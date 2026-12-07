/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapIntegral
import SGA.Foundations.Analytic.RiemannExtensionNormal

/-!
# SGA 1, XII.5.3: coverings of normal analytic spaces and their restriction to a dense open subset

Let `X` be an analytic space over `ℂ`, `Y` a closed analytic subset and `U = X ∖ Y`. Let `X₁` and `X₂` be analytic spaces over `X`.
Assume that `X₁` is normal, that the part of `X₁` over `U` is dense in `X₁`, and that `X₂` is finite over `X`. Then every morphism over
`X` from the part of `X₁` over `U` to `X₂` extends to exactly one morphism `X₁ ⟶ X₂` over `X`
(`bijective_restrict_of_isAnalyticSubset`).

This is XII.5.3: the functor that restricts normal finite coverings of `X` to `U` is fully faithful.

The proof is shorter than SGA's. A function on `X₂` gives a function on the part of `X₁` over `U`. It satisfies a monic equation, because
`X₂` is finite over `X`. So it extends to `X₁` by Riemann's extension theorem on normal spaces (`exists_extension_of_monic`). SGA first
reduces to the case where everything is smooth.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- A locally ringed space is normal if its local rings are integrally closed domains. -/
def IsNormalSpace (X : LocallyRingedSpace.{0}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- A normal space is reduced. -/
lemma IsNormalSpace.isReduced {X : LocallyRingedSpace.{0}} (h : IsNormalSpace X) (x : X) :
    IsReduced (X.presheaf.stalk x) := by
  have := (h x).1
  infer_instance

/-- XII.5.0: a finite covering of an analytic space `X`: a finite map `p : X' ⟶ X` such that the inverse image of a nowhere dense closed
analytic subset is nowhere dense.

Difference from SGA: SGA says that every irreducible component of `X'` dominates an irreducible component of `X`. SGA uses this only
through the density that we state here. -/
structure IsFiniteCovering {X X' : LocallyRingedSpace.{0}} (p : X' ⟶ X) : Prop where
  isFiniteMap : IsFiniteMap p
  interior_preimage : ∀ Y : Set X, IsAnalyticSubset Y → interior Y = ∅ → interior (p.base ⁻¹' Y) = ∅

/-- The stalk map of a composite, on the germ of a section. -/
lemma stalkMap_comp_germ {A B C : LocallyRingedSpace.{0}} (f : A ⟶ B) (g : B ⟶ C) (a : A) (W : Opens C)
    (h : (f ≫ g).base a ∈ W) (c : C.presheaf.obj (op W)) :
    ((f ≫ g).stalkMap a).hom (C.presheaf.germ W _ h c) =
      (f.stalkMap a).hom ((g.stalkMap (f.base a)).hom (C.presheaf.germ W (g.base (f.base a)) h c)) := by
  rw [LocallyRingedSpace.stalkMap_comp]
  rfl

section Morphisms

variable {X X₁ X₂ : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {p₁ : X₁ ⟶ X} {p₂ : X₂ ⟶ X} {Y : Set X}

/-- The part of `X₁` over the complement of a closed set `Y`. -/
def partOver (p₁ : X₁ ⟶ X) (hY : IsClosed Y) : Opens X₁ :=
  ⟨p₁.base ⁻¹' Yᶜ, hY.isOpen_compl.preimage p₁.base.hom.continuous⟩

/-- The inclusion of the part of `X₁` over the complement of `Y`. -/
abbrev partOverι (p₁ : X₁ ⟶ X) (hY : IsClosed Y) : X₁.restrict (partOver p₁ hY).isOpenEmbedding ⟶ X₁ :=
  X₁.ofRestrict (partOver p₁ hY).isOpenEmbedding

lemma partOverι_base_mem (hY : IsClosed Y) (y : X₁.restrict (partOver p₁ hY).isOpenEmbedding) :
    (partOverι p₁ hY).base y ∈ partOver p₁ hY :=
  y.2

/-- Every point of the part over the complement of `Y` is in the image of the inclusion. -/
lemma exists_partOverι_eq (hY : IsClosed Y) (y : X₁) (hy : y ∈ partOver p₁ hY) :
    ∃ y' : X₁.restrict (partOver p₁ hY).isOpenEmbedding, (partOverι p₁ hY).base y' = y :=
  ⟨⟨y, hy⟩, rfl⟩

/-- The part over the complement of `Y` is dense if the inverse image of `Y` is nowhere dense. -/
lemma frequently_mem_partOver (hY : IsClosed Y) (hint : interior (p₁.base ⁻¹' Y) = ∅) (y : X₁) :
    ∃ᶠ y' in 𝓝 y, y' ∈ partOver p₁ hY :=
  mem_closure_iff_frequently.mp (interior_eq_empty_iff_dense_compl.mp hint y)

/-- A section on `X₁` that has germ zero on the part over the complement of `Y` is zero. -/
lemma germ_eq_of_forall_partOver (h₁ : IsAnalyticSpaceOver ℂ X₁ (p₁ ≫ s)) (hn : IsNormalSpace X₁) (hY : IsClosed Y)
    (hint : interior (p₁.base ⁻¹' Y) = ∅) {M M' : Opens X₁} (r : X₁.presheaf.obj (op M)) (r' : X₁.presheaf.obj (op M'))
    (h : ∀ (y' : X₁.restrict (partOver p₁ hY).isOpenEmbedding) (hM : (partOverι p₁ hY).base y' ∈ M)
      (hM' : (partOverι p₁ hY).base y' ∈ M'), ((partOverι p₁ hY).stalkMap y').hom (X₁.presheaf.germ M _ hM r) =
        ((partOverι p₁ hY).stalkMap y').hom (X₁.presheaf.germ M' _ hM' r')) (y : X₁) (hM : y ∈ M) (hM' : y ∈ M') :
    X₁.presheaf.germ M y hM r = X₁.presheaf.germ M' y hM' r' := by
  let t : X₁.presheaf.obj (op (M ⊓ M')) := X₁.presheaf.map (homOfLE (inf_le_left : M ⊓ M' ≤ M)).op r -
    X₁.presheaf.map (homOfLE (inf_le_right : M ⊓ M' ≤ M')).op r'
  have hgerm (y : X₁) (hy : y ∈ M ⊓ M') : X₁.presheaf.germ (M ⊓ M') y hy t =
      X₁.presheaf.germ M y hy.1 r - X₁.presheaf.germ M' y hy.2 r' := by
    rw [map_sub, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  have h0 := germ_eq_zero_of_frequently h₁ t hn.isReduced (fun y hy ↦ by
    refine ((frequently_mem_partOver hY hint y).and_eventually ((M ⊓ M').isOpen.mem_nhds hy)).mono ?_
    rintro y' ⟨hy'U, hy'M⟩
    refine ⟨hy'M, ?_⟩
    obtain ⟨y'', rfl⟩ := exists_partOverι_eq hY y' hy'U
    rw [hgerm, sub_eq_zero]
    exact (ConcreteCategory.bijective_of_isIso ((partOverι p₁ hY).stalkMap y'')).1 (h y'' hy'M.1 hy'M.2)) y ⟨hM, hM'⟩
  exact sub_eq_zero.mp ((hgerm y ⟨hM, hM'⟩).symm.trans h0)

variable (hX : IsAnalyticSpaceOver ℂ X s) (h₁ : IsAnalyticSpaceOver ℂ X₁ (p₁ ≫ s)) (h₂ : IsAnalyticSpaceOver ℂ X₂ (p₂ ≫ s))
  (hp₂ : IsFiniteMap p₂) (hn : IsNormalSpace X₁) (hY : IsAnalyticSubset Y) (hint : interior (p₁.base ⁻¹' Y) = ∅)

include h₁ hp₂ hn hint in
/-- Two morphisms over `X` that agree over the complement of `Y` are equal. -/
theorem hom_ext_of_partOver [T2Space X₂.toPresheafedSpace] {u v : X₁ ⟶ X₂} (hu : u ≫ p₂ = p₁) (hv : v ≫ p₂ = p₁)
    (huv : partOverι p₁ hY.isClosed ≫ u = partOverι p₁ hY.isClosed ≫ v) : u = v := by
  refine hom_ext_of_pushforward hp₂.1.isClosedMap hp₂.2 hu hv fun W t y hy₁ hy₂ ↦ ?_
  have eu := LocallyRingedSpace.stalkMap_germ_apply u ((Opens.map p₂.base).obj W) y hy₁ t
  have ev := LocallyRingedSpace.stalkMap_germ_apply v ((Opens.map p₂.base).obj W) y hy₂ t
  refine eu.trans (Eq.trans ?_ ev.symm)
  refine germ_eq_of_forall_partOver h₁ hn hY.isClosed hint _ _ (fun y' hM hM' ↦ ?_) y hy₁ hy₂
  -- the two pull-backs to the part over the complement of `Y`
  have key (w : X₁ ⟶ X₂) (hw : (partOverι p₁ hY.isClosed ≫ w).base y' ∈ (Opens.map p₂.base).obj W) :
      ((partOverι p₁ hY.isClosed).stalkMap y').hom (X₁.presheaf.germ ((Opens.map w.base).obj ((Opens.map p₂.base).obj W)) _ hw
        (w.c.app (op ((Opens.map p₂.base).obj W)) t)) =
      ((partOverι p₁ hY.isClosed ≫ w).stalkMap y').hom (X₂.presheaf.germ ((Opens.map p₂.base).obj W) _ hw t) := by
    rw [LocallyRingedSpace.stalkMap_comp]
    exact congrArg _ (LocallyRingedSpace.stalkMap_germ_apply w ((Opens.map p₂.base).obj W) _ hw t).symm
  refine (key u hM).trans (Eq.trans ?_ (key v hM').symm)
  have hcongr (f g : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X₂) (e : f = g)
      (hf : f.base y' ∈ (Opens.map p₂.base).obj W) (hg : g.base y' ∈ (Opens.map p₂.base).obj W) :
      (f.stalkMap y').hom (X₂.presheaf.germ ((Opens.map p₂.base).obj W) _ hf t) =
        (g.stalkMap y').hom (X₂.presheaf.germ ((Opens.map p₂.base).obj W) _ hg t) := by
    subst e
    rfl
  exact hcongr _ _ huv hM hM'

section Extension

variable {v : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X₂} (hv : v ≫ p₂ = partOverι p₁ hY.isClosed ≫ p₁)

/-- The section `r` of `𝒪_{X₁}` over the inverse image of `W` extends the pull-back by `v` of the section `t` of `𝒪_{X₂}`. -/
def IsExtensionOf (hY : IsClosed Y) (v : X₁.restrict (partOver p₁ hY).isOpenEmbedding ⟶ X₂) (W : Opens X)
    (t : X₂.presheaf.obj (op ((Opens.map p₂.base).obj W))) {M : Opens X₁} (r : X₁.presheaf.obj (op M)) : Prop :=
  ∀ (y : X₁.restrict (partOver p₁ hY).isOpenEmbedding) (hM : (partOverι p₁ hY).base y ∈ M)
    (hW : v.base y ∈ (Opens.map p₂.base).obj W),
    ((partOverι p₁ hY).stalkMap y).hom (X₁.presheaf.germ M _ hM r) =
      (v.stalkMap y).hom (X₂.presheaf.germ ((Opens.map p₂.base).obj W) _ hW t)

include hv in
lemma base_mem_iff (W : Opens X) (y : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding) :
    v.base y ∈ (Opens.map p₂.base).obj W ↔ (partOverι p₁ hY.isClosed).base y ∈ (Opens.map p₁.base).obj W := by
  have e : p₂.base (v.base y) = p₁.base ((partOverι p₁ hY.isClosed).base y) :=
    congrArg (fun f : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X ↦ f.base y) hv
  change p₂.base (v.base y) ∈ W ↔ p₁.base _ ∈ W
  rw [e]

include h₁ hn hint hv in
/-- An extension is unique. -/
lemma IsExtensionOf.germ_eq {W : Opens X} {t : X₂.presheaf.obj (op ((Opens.map p₂.base).obj W))} {M M' : Opens X₁}
    {r : X₁.presheaf.obj (op M)} {r' : X₁.presheaf.obj (op M')} (hM : M ≤ (Opens.map p₁.base).obj W)
    (hr : IsExtensionOf (p₂ := p₂) hY.isClosed v W t r) (hr' : IsExtensionOf (p₂ := p₂) hY.isClosed v W t r') (y : X₁)
    (hyM : y ∈ M) (hyM' : y ∈ M') : X₁.presheaf.germ M y hyM r = X₁.presheaf.germ M' y hyM' r' :=
  germ_eq_of_forall_partOver h₁ hn hY.isClosed hint r r' (fun y' hy'M hy'M' ↦ by
    have hW := (base_mem_iff hY hv W y').mpr (hM hy'M)
    exact (hr y' hy'M hW).trans (hr' y' hy'M' hW).symm) y hyM hyM'

include hX h₁ h₂ hp₂ hn hY hint hv in
/-- The pull-back of a section of `𝒪_{X₂}` extends near every point. -/
lemma exists_isExtensionOf_near [T2Space X₂.toPresheafedSpace] (W : Opens X)
    (t : X₂.presheaf.obj (op ((Opens.map p₂.base).obj W))) (y : X₁) (hy : y ∈ (Opens.map p₁.base).obj W) :
    ∃ (N : Opens X₁) (_ : N ≤ (Opens.map p₁.base).obj W) (_ : y ∈ N) (r : X₁.presheaf.obj (op N)),
      IsExtensionOf (p₂ := p₂) hY.isClosed v W t r := by
  let j := partOverι p₁ hY.isClosed
  -- the section on the part over the complement of `Y`, as a section on an open subset of `X₁`
  let O : Opens (X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding) := (Opens.map v.base).obj ((Opens.map p₂.base).obj W)
  let V : Opens X₁ := (partOver p₁ hY.isClosed).isOpenEmbedding.isOpenMap.functor.obj O
  have hVO : (Opens.map j.base).obj V ≤ O := by
    rintro z ⟨z', hz', he⟩
    have : z' = z := Subtype.ext he
    exact this ▸ hz'
  have hjV (z : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding) (hz : z ∈ O) : j.base z ∈ V := ⟨z, hz, rfl⟩
  have hsurj : Function.Surjective (j.c.app (op V)) := by
    have hjo : PresheafedSpace.IsOpenImmersion j.toHom := inferInstance
    have := hjo.c_iso O
    exact (ConcreteCategory.bijective_of_isIso (j.toHom.c.app (op (hjo.opensFunctor.obj O)))).2
  obtain ⟨σ, hσ⟩ := hsurj ((X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding).presheaf.map (homOfLE hVO).op
    (v.c.app (op ((Opens.map p₂.base).obj W)) t))
  have hσext : IsExtensionOf (p₂ := p₂) hY.isClosed v W t σ := by
    intro z hz hzW
    refine (LocallyRingedSpace.stalkMap_germ_apply j V z hz σ).trans ?_
    rw [hσ]
    refine ((X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding).presheaf.germ_res_apply (homOfLE hVO) z hz _).trans ?_
    exact (LocallyRingedSpace.stalkMap_germ_apply v ((Opens.map p₂.base).obj W) z hzW t).symm
  -- the monic equation
  obtain ⟨W', hW', hyW', m, c, hc⟩ := exists_monic_section hX h₂ hp₂ t (p₁.base y) hy
  -- an equation of `Y`
  obtain ⟨WY, hyWY, k, a, ha⟩ := hY (p₁.base y)
  let N : Opens X₁ := (Opens.map p₁.base).obj (W' ⊓ WY)
  have hyN : y ∈ N := ⟨hyW', hyWY⟩
  let f : Fin k → X₁.presheaf.obj (op N) := fun i ↦
    X₁.presheaf.map ((Opens.map p₁.base).map (homOfLE (inf_le_right : W' ⊓ WY ≤ WY))).op (p₁.c.app (op WY) (a i))
  have hfgerm (z : X₁) (hz : z ∈ N) (i : Fin k) : X₁.presheaf.germ N z hz (f i) =
      (p₁.stalkMap z).hom (X.presheaf.germ WY (p₁.base z) hz.2 (a i)) := by
    refine (X₁.presheaf.germ_res_apply ((Opens.map p₁.base).map (homOfLE (inf_le_right : W' ⊓ WY ≤ WY))) z hz _).trans ?_
    exact (LocallyRingedSpace.stalkMap_germ_apply p₁ WY z hz.2 (a i)).symm
  have hfunit (z : X₁) (hz : z ∈ N) (i : Fin k) : IsUnit (X₁.presheaf.germ N z hz (f i)) ↔
      IsUnit (X.presheaf.germ WY (p₁.base z) hz.2 (a i)) := by
    rw [hfgerm]
    exact ⟨fun h ↦ isUnit_of_map_unit (p₁.stalkMap z).hom _ h, fun h ↦ h.map (p₁.stalkMap z).hom⟩
  obtain ⟨i, hi⟩ : ∃ i, X₁.presheaf.germ N y hyN (f i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hnear : ∀ᶠ z in 𝓝 y, ∀ i, ∀ hz : z ∈ N, X₁.presheaf.germ N z hz (f i) = 0 := by
      refine eventually_all.mpr fun i ↦ ?_
      obtain ⟨N₀, hyN₀, e, e', h⟩ := X₁.presheaf.germ_eq y hyN hyN (f i) 0 ((hcon i).trans (map_zero _).symm)
      filter_upwards [N₀.isOpen.mem_nhds hyN₀] with z hz hzN
      have h₃ : X₁.presheaf.germ N₀ z hz (X₁.presheaf.map e.op (f i)) = 0 := by rw [h, map_zero, map_zero]
      exact (X₁.presheaf.germ_res_apply e z hz (f i)).symm.trans h₃
    have hmem : ∀ᶠ z in 𝓝 y, z ∈ p₁.base ⁻¹' Y := by
      filter_upwards [hnear, N.isOpen.mem_nhds hyN] with z hz hzN
      refine (ha (p₁.base z) hzN.2).mpr fun i hu ↦ ?_
      have hu' := (hfunit z hzN i).mpr hu
      rw [hz i hzN] at hu'
      exact not_isUnit_zero hu'
    have : y ∈ interior (p₁.base ⁻¹' Y) := mem_interior_iff_mem_nhds.mpr hmem
    rw [hint] at this
    exact this
  have hNW : N ≤ (Opens.map p₁.base).obj W := fun z hz ↦ hW' hz.1
  have hVunit (z : X₁) (hz : z ∈ N) (hu : IsUnit (X₁.presheaf.germ N z hz (f i))) : z ∈ V := by
    have hzY : p₁.base z ∉ Y := fun hzY ↦ (ha (p₁.base z) hz.2).mp hzY i ((hfunit z hz i).mp hu)
    obtain ⟨z', rfl⟩ := exists_partOverι_eq hY.isClosed z hzY
    exact hjV z' ((base_mem_iff hY hv W z').mpr (hNW hz))
  let c₁ : Fin m → X₁.presheaf.obj (op N) := fun l ↦
    X₁.presheaf.map ((Opens.map p₁.base).map (homOfLE (inf_le_left : W' ⊓ WY ≤ W'))).op (p₁.c.app (op W') (c l))
  have hdom := (hn y).1
  have hic := (hn y).2
  have heq (z : X₁) (hzN : z ∈ N) (hzV : z ∈ V) : X₁.presheaf.germ V z hzV σ ^ m +
      ∑ l, X₁.presheaf.germ N z hzN (c₁ l) * X₁.presheaf.germ V z hzV σ ^ (l : ℕ) = 0 := by
    obtain ⟨z', hz'O, rfl⟩ := hzV
    change X₁.presheaf.germ V (j.base z') ⟨z', hz'O, rfl⟩ σ ^ m + ∑ l, X₁.presheaf.germ N (j.base z') hzN (c₁ l) *
      X₁.presheaf.germ V (j.base z') ⟨z', hz'O, rfl⟩ σ ^ (l : ℕ) = 0
    refine (ConcreteCategory.bijective_of_isIso (j.stalkMap z')).1 ?_
    have e₁ := hσext z' ⟨z', hz'O, rfl⟩ hz'O
    have hzW' : v.base z' ∈ (Opens.map p₂.base).obj W' := (base_mem_iff hY hv W' z').mpr hzN.1
    have e₂ (l : Fin m) : (j.stalkMap z').hom (X₁.presheaf.germ N (j.base z') hzN (c₁ l)) =
        (v.stalkMap z').hom (X₂.presheaf.germ ((Opens.map p₂.base).obj W') (v.base z') hzW' (p₂.c.app (op W') (c l))) := by
      have e₃ : X₁.presheaf.germ N (j.base z') hzN (c₁ l) =
          (p₁.stalkMap (j.base z')).hom (X.presheaf.germ W' (p₁.base (j.base z')) hzN.1 (c l)) := by
        refine (X₁.presheaf.germ_res_apply ((Opens.map p₁.base).map (homOfLE (inf_le_left : W' ⊓ WY ≤ W'))) _ hzN _).trans ?_
        exact (LocallyRingedSpace.stalkMap_germ_apply p₁ W' _ hzN.1 (c l)).symm
      have e₄ : X₂.presheaf.germ ((Opens.map p₂.base).obj W') (v.base z') hzW' (p₂.c.app (op W') (c l)) =
          (p₂.stalkMap (v.base z')).hom (X.presheaf.germ W' (p₂.base (v.base z')) hzW' (c l)) :=
        (LocallyRingedSpace.stalkMap_germ_apply p₂ W' _ hzW' (c l)).symm
      have hcomp (f g : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X) (e : f = g) (hf : f.base z' ∈ W')
          (hg : g.base z' ∈ W') : (f.stalkMap z').hom (X.presheaf.germ W' _ hf (c l)) =
            (g.stalkMap z').hom (X.presheaf.germ W' _ hg (c l)) := by
        subst e
        rfl
      have e₅ := (stalkMap_comp_germ v p₂ z' W' hzW' (c l)).symm.trans
        ((hcomp _ _ hv hzW' hzN.1).trans (stalkMap_comp_germ j p₁ z' W' hzN.1 (c l)))
      exact (congrArg (j.stalkMap z').hom e₃).trans (e₅.symm.trans (congrArg (v.stalkMap z').hom e₄).symm)
    have e₆ := congrArg (v.stalkMap z').hom (hc (v.base z') hzW')
    rw [map_add, map_pow, map_sum, map_zero] at e₆
    change (j.stalkMap z').hom _ = (j.stalkMap z').hom 0
    rw [map_add, map_pow, map_sum, map_zero]
    refine Eq.trans ?_ e₆
    have e₁' : (j.stalkMap z').hom (X₁.presheaf.germ V (j.base z') ⟨z', hz'O, rfl⟩ σ) =
        (v.stalkMap z').hom (X₂.presheaf.germ ((Opens.map p₂.base).obj W) (v.base z') (hW' hzW') t) := e₁
    congr 1
    · rw [e₁']
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, e₁', e₂]
  obtain ⟨N', hN', hyN', r, hr⟩ := exists_extension_of_monic h₁ hn.isReduced y hyN (f i) hi hVunit σ c₁ heq
  refine ⟨N', hN'.trans hNW, hyN', r, fun z hzN' hzW ↦ ?_⟩
  rw [hr _ hzN' (hjV z hzW)]
  exact hσext z (hjV z hzW) hzW

include hX h₁ h₂ hp₂ hn hY hint hv in
/-- The pull-back of a section of `𝒪_{X₂}` over the inverse image of `W` extends to exactly one section of `𝒪_{X₁}` over the inverse
image of `W`. -/
lemma existsUnique_isExtensionOf [T2Space X₂.toPresheafedSpace] (W : Opens X)
    (t : X₂.presheaf.obj (op ((Opens.map p₂.base).obj W))) :
    ∃! r : X₁.presheaf.obj (op ((Opens.map p₁.base).obj W)), IsExtensionOf (p₂ := p₂) hY.isClosed v W t r := by
  choose N hNW hyN r hr using fun y : (Opens.map p₁.base).obj W ↦
    exists_isExtensionOf_near hX h₁ h₂ hp₂ hn hY hint hv W t y.1 y.2
  have hcov : (Opens.map p₁.base).obj W ≤ iSup N := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyN _⟩
  have hcompat : TopCat.Presheaf.IsCompatible X₁.presheaf N r := by
    intro i i'
    refine TopCat.Presheaf.section_ext X₁.sheaf _ _ _ fun y hy ↦ ?_
    change X₁.presheaf.germ _ y hy (X₁.presheaf.map _ _) = X₁.presheaf.germ _ y hy (X₁.presheaf.map _ _)
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact IsExtensionOf.germ_eq h₁ hn hY hint hv (hNW i) (hr i) (hr i') y _ _
  obtain ⟨R, hR, -⟩ := X₁.sheaf.existsUnique_gluing' N ((Opens.map p₁.base).obj W) (fun i ↦ homOfLE (hNW i)) hcov r hcompat
  have hRgerm (y : X₁) (hy : y ∈ (Opens.map p₁.base).obj W) (i : (Opens.map p₁.base).obj W) (hyi : y ∈ N i) :
      X₁.presheaf.germ ((Opens.map p₁.base).obj W) y hy R = X₁.presheaf.germ (N i) y hyi (r i) := by
    have e := congrArg (X₁.presheaf.germ (N i) y hyi) (hR i)
    exact (X₁.presheaf.germ_res_apply (homOfLE (hNW i)) y hyi R).symm.trans e
  refine ⟨R, fun z hz hzW ↦ ?_, fun R' hR' ↦ ?_⟩
  · rw [hRgerm _ hz ⟨_, hz⟩ (hyN ⟨_, hz⟩)]
    exact hr ⟨_, hz⟩ z _ hzW
  · refine TopCat.Presheaf.section_ext X₁.sheaf _ _ _ fun y hy ↦ ?_
    change X₁.presheaf.germ _ y hy R' = X₁.presheaf.germ _ y hy R
    rw [hRgerm y hy ⟨y, hy⟩ (hyN ⟨y, hy⟩)]
    exact IsExtensionOf.germ_eq h₁ hn hY hint hv le_rfl hR' (hr ⟨y, hy⟩) y _ _

include hX h₁ h₂ hp₂ hn hY hint hv in
/-- A morphism over `X` on the part of `X₁` over the complement of `Y` extends to `X₁`. -/
theorem exists_extension_of_partOver [T2Space X₂.toPresheafedSpace] :
    ∃ u : X₁ ⟶ X₂, u ≫ p₂ = p₁ ∧ partOverι p₁ hY.isClosed ≫ u = v := by
  choose ρ hρ hρu using fun W ↦ existsUnique_isExtensionOf hX h₁ h₂ hp₂ hn hY hint hv W
  -- the extensions form a homomorphism of rings
  let ρ' (W : Opens X) : X₂.presheaf.obj (op ((Opens.map p₂.base).obj W)) →+*
      X₁.presheaf.obj (op ((Opens.map p₁.base).obj W)) :=
    { toFun := ρ W
      map_one' := (hρu W 1 1 fun y hM hW ↦ by simp only [map_one]).symm
      map_mul' := fun t t' ↦ (hρu W (t * t') (ρ W t * ρ W t') fun y hM hW ↦ by
        rw [map_mul, map_mul, map_mul, map_mul, hρ W t y hM hW, hρ W t' y hM hW]).symm
      map_zero' := (hρu W 0 0 fun y hM hW ↦ by simp only [map_zero]).symm
      map_add' := fun t t' ↦ (hρu W (t + t') (ρ W t + ρ W t') fun y hM hW ↦ by
        rw [map_add, map_add, map_add, map_add, hρ W t y hM hW, hρ W t' y hM hW]).symm }
  have hnat (W W' : Opens X) (i : W' ⟶ W) (t : X₂.presheaf.obj (op ((Opens.map p₂.base).obj W))) :
      ρ' W' (X₂.presheaf.map ((Opens.map p₂.base).map i).op t) =
        X₁.presheaf.map ((Opens.map p₁.base).map i).op (ρ' W t) := by
    refine (hρu W' _ _ fun y hM hW ↦ ?_).symm
    have e₁ := X₁.presheaf.germ_res_apply ((Opens.map p₁.base).map i) _ hM (ρ W t)
    have e₂ := X₂.presheaf.germ_res_apply ((Opens.map p₂.base).map i) _ hW t
    refine (congrArg ((partOverι p₁ hY.isClosed).stalkMap y).hom e₁).trans ?_
    refine Eq.trans ?_ (congrArg (v.stalkMap y).hom e₂).symm
    exact hρ W t y (i.le hM) (i.le hW)
  have hs (W : Opens X) (a : X.presheaf.obj (op W)) : ρ' W (p₂.c.app (op W) a) = p₁.c.app (op W) a := by
    refine (hρu W _ _ fun y hM hW ↦ ?_).symm
    have e₃ := (LocallyRingedSpace.stalkMap_germ_apply p₁ W _ hM a).symm
    have e₄ := (LocallyRingedSpace.stalkMap_germ_apply p₂ W _ hW a).symm
    have hcomp (f g : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X) (e : f = g) (hf : f.base y ∈ W)
        (hg : g.base y ∈ W) : (f.stalkMap y).hom (X.presheaf.germ W _ hf a) =
          (g.stalkMap y).hom (X.presheaf.germ W _ hg a) := by
      subst e
      rfl
    have e₅ := (stalkMap_comp_germ v p₂ y W hW a).symm.trans
      ((hcomp _ _ hv hW hM).trans (stalkMap_comp_germ (partOverι p₁ hY.isClosed) p₁ y W hM a))
    refine (congrArg ((partOverι p₁ hY.isClosed).stalkMap y).hom e₃).trans ?_
    refine Eq.trans ?_ (congrArg (v.stalkMap y).hom e₄).symm
    exact e₅.symm
  obtain ⟨u, hu, hu'⟩ := exists_hom_of_pushforward ρ' hnat hp₂.1.isClosedMap hp₂.2
    h₁.hasTrivialResidueExtensions_of_comp hs
  refine ⟨u, hu, ?_⟩
  refine hom_ext_of_pushforward (q₁ := partOverι p₁ hY.isClosed ≫ p₁) hp₂.1.isClosedMap hp₂.2
    (by rw [Category.assoc, hu]) hv fun W t y hy₁ hy₂ ↦ ?_
  have hyM := (base_mem_iff hY hv W y).mp hy₂
  rw [LocallyRingedSpace.stalkMap_comp]
  have e := hu' W t ((partOverι p₁ hY.isClosed).base y) hyM hy₁
  refine (congrArg ((partOverι p₁ hY.isClosed).stalkMap y).hom e.symm).trans ?_
  exact hρ W t y hyM hy₂

end Extension

include hX h₁ h₂ hp₂ hn hint in
/-- XII.5.3 (fully faithful): let `X` be an analytic space over `ℂ`, `Y` a closed analytic subset and `U = X ∖ Y`. Let `X₁` be a normal
analytic space over `X` such that the part of `X₁` over `U` is dense, and let `X₂` be a Hausdorff analytic space that is finite over `X`.
The morphisms `X₁ ⟶ X₂` over `X` are the morphisms over `X` from the part of `X₁` over `U` to `X₂`. (These are the morphisms over `U` from
the part of `X₁` over `U` to the part of `X₂` over `U`.)

Differences from SGA: SGA asks that `X` be normal and that `X₁` and `X₂` be normal finite coverings of `X`. Here `X` and `X₂` need not be
normal, and `X₁` need not be finite over `X`. SGA's analytic spaces are Hausdorff. -/
theorem bijective_restrict_of_isAnalyticSubset [T2Space X₂.toPresheafedSpace] :
    Function.Bijective (fun u : {u : X₁ ⟶ X₂ // u ≫ p₂ = p₁} ↦
      (⟨partOverι p₁ hY.isClosed ≫ u.1, by rw [Category.assoc, u.2]⟩ :
        {v : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X₂ // v ≫ p₂ = partOverι p₁ hY.isClosed ≫ p₁})) := by
  constructor
  · intro u v huv
    exact Subtype.ext (hom_ext_of_partOver h₁ hp₂ hn hY hint u.2 v.2 (congrArg Subtype.val huv))
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, huv⟩ := exists_extension_of_partOver hX h₁ h₂ hp₂ hn hY hint hv
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩

end Morphisms

/-- XII.5.3: let `X` be a normal analytic space over `ℂ` and `Y` a closed analytic subset whose complement `U` is dense. For two normal
finite coverings `X₁` and `X₂` of `X`, every morphism over `U` between their parts over `U` extends to exactly one morphism over `X`.

Differences from SGA: "finite covering" is `IsFiniteCovering`; the spaces `X₁`, `X₂` are Hausdorff, as in SGA. It is not used that `X`
and `X₂` are normal. -/
theorem bijective_restrict_of_isFiniteCovering {X X₁ X₂ : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {p₁ : X₁ ⟶ X} {p₂ : X₂ ⟶ X}
    (hX : IsAnalyticSpaceOver ℂ X s) (h₁ : IsAnalyticSpaceOver ℂ X₁ (p₁ ≫ s)) (h₂ : IsAnalyticSpaceOver ℂ X₂ (p₂ ≫ s))
    [T2Space X₂.toPresheafedSpace] (hp₁ : IsFiniteCovering p₁) (hp₂ : IsFiniteCovering p₂) (hn : IsNormalSpace X₁)
    {Y : Set X} (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ) :
    Function.Bijective (fun u : {u : X₁ ⟶ X₂ // u ≫ p₂ = p₁} ↦
      (⟨partOverι p₁ hY.isClosed ≫ u.1, by rw [Category.assoc, u.2]⟩ :
        {v : X₁.restrict (partOver p₁ hY.isClosed).isOpenEmbedding ⟶ X₂ // v ≫ p₂ = partOverι p₁ hY.isClosed ≫ p₁})) :=
  bijective_restrict_of_isAnalyticSubset hX h₁ h₂ hp₂.isFiniteMap hn hY
    (hp₁.interior_preimage Y hY (interior_eq_empty_iff_dense_compl.mpr hdense))

end SGA.SGA1.ExposeXII
