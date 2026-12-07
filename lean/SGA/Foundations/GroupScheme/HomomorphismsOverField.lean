/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import SGA.Foundations.GroupScheme.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFinite

/-!
# Homomorphisms of group schemes over an algebraically closed field

Let `K` be an algebraically closed field and `u : G ⟶ H` a homomorphism of group schemes locally of
finite type over `K`.

* `GroupScheme.leftTranslation`, `GroupScheme.rightTranslation`: translations by a rational point.
* `GroupScheme.eq_univ_of_invariant`: an open subset `W` of `H` is equal to `H` if it is stable
  under the left translations by the points `u(g)`, contains the complement of the closure of
  `u(G)`, and meets this closure.
* `GroupScheme.isFinite_of_finite_fibres`: if `u` is quasi-compact with finite fibres, it is finite.

## References

* SGA 3, Exposé VI_A, 2.5.2; Exposé VI_B, 1.4.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

section Translation

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]

/-- The left translation by a section `g`. -/
noncomputable def leftTranslation (g : 𝟙_ (Over S) ⟶ G) : G ≅ G where
  hom := (toUnit G ≫ g) * 𝟙 G
  inv := (toUnit G ≫ g)⁻¹ * 𝟙 G
  hom_inv_id := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit G) (toUnit G), inv_mul_cancel_left]
  inv_hom_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit G) (toUnit G), mul_inv_cancel_left]

/-- The right translation by a section `g`. -/
noncomputable def rightTranslation (g : 𝟙_ (Over S) ⟶ G) : G ≅ G where
  hom := 𝟙 G * (toUnit G ≫ g)
  inv := 𝟙 G * (toUnit G ≫ g)⁻¹
  hom_inv_id := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit G) (toUnit G), mul_inv_cancel_right]
  inv_hom_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit G) (toUnit G), inv_mul_cancel_right]

lemma comp_leftTranslation_hom (g x : 𝟙_ (Over S) ⟶ G) : x ≫ (leftTranslation g).hom = g * x := by
  rw [leftTranslation, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (x ≫ toUnit G) (𝟙 _), Category.id_comp]

lemma comp_rightTranslation_hom (g x : 𝟙_ (Over S) ⟶ G) :
    x ≫ (rightTranslation g).hom = x * g := by
  rw [rightTranslation, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (x ≫ toUnit G) (𝟙 _), Category.id_comp]

lemma leftTranslation_hom_comp (u : G ⟶ H) [IsMonHom u] (g : 𝟙_ (Over S) ⟶ G) :
    (leftTranslation g).hom ≫ u = u ≫ (leftTranslation (g ≫ u)).hom := by
  rw [leftTranslation, leftTranslation, MonObj.mul_comp, MonObj.comp_mul, Category.id_comp,
    Category.comp_id, Category.assoc, ← Category.assoc u, toUnit_unique (u ≫ toUnit H) (toUnit G)]

/-- A group scheme over a field is separated over it. -/
lemma isSeparated_hom {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G] :
    IsSeparated G.hom := by
  have : G.left.IsSeparated := isSeparated_of_groupScheme_over_field (Grp.mk G)
  have h : IsSeparated (G.hom ≫ terminal.from (Spec (.of k))) := by
    rw [Subsingleton.elim (G.hom ≫ terminal.from (Spec (.of k))) (terminal.from G.left)]
    exact (Scheme.isSeparated_iff _).mp this
  exact IsSeparated.of_comp G.hom (terminal.from (Spec (.of k)))

end Translation

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Over (Spec (.of K))}

/-- The point of `G` defined by a rational point. -/
noncomputable def pt (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) : G.left :=
  g.left (⊥ : PrimeSpectrum K)

omit [IsAlgClosed K] in
lemma pt_comp (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) (f : G ⟶ H) : pt (g ≫ f) = f.left (pt g) := rfl

/-- Over an algebraically closed field, a closed point is rational. -/
lemma exists_pt_eq [LocallyOfFiniteType G.hom] {x : G.left} (hx : IsClosed {x}) :
    ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ G, pt g = x :=
  ⟨Over.homMk (pointOfClosedPoint G.hom x hx) (pointOfClosedPoint_comp G.hom x hx),
    pointOfClosedPoint_apply G.hom x hx _⟩

/-- A nonempty open subset has a rational point. -/
lemma exists_pt_mem [LocallyOfFiniteType G.hom] {U : Set G.left} (hU : IsOpen U)
    (h : U.Nonempty) : ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ G, pt g ∈ U := by
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have hd : Dense (closedPoints G.left) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨x, hxU, hx⟩ := hd.inter_open_nonempty U hU h
  obtain ⟨g, hg⟩ := exists_pt_eq (G := G) hx
  exact ⟨g, hg ▸ hxU⟩

variable [GrpObj G] [GrpObj H] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
  (u : G ⟶ H) [IsMonHom u]

/-- The closure of the image of a homomorphism. -/
def closedImage : Set H.left := closure (Set.range u.left)

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] [IsMonHom u] [GrpObj G]
  [GrpObj H] in
lemma mem_closedImage (x : G.left) : u.left x ∈ closedImage u := subset_closure ⟨x, rfl⟩

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] in
/-- The closure of the image is stable under the left translations by the points of the image. -/
lemma leftTranslation_mem_closedImage (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) {h : H.left}
    (hh : h ∈ closedImage u) : (leftTranslation (g ≫ u)).hom.left h ∈ closedImage u := by
  refine map_mem_closure (leftTranslation (g ≫ u)).hom.left.continuous hh ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(leftTranslation g).hom.left x, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, leftTranslation_hom_comp]
  rfl

omit [LocallyOfFiniteType H.hom] in
/-- The closure of the image is stable under the right translations by its rational points. -/
lemma rightTranslation_mem_closedImage {d : 𝟙_ (Over (Spec (.of K))) ⟶ H}
    (hd : pt d ∈ closedImage u) {h : H.left} (hh : h ∈ closedImage u) :
    (rightTranslation d).hom.left h ∈ closedImage u := by
  have h1 : Set.MapsTo (rightTranslation d).hom.left (Set.range u.left) (closedImage u) := by
    rintro _ ⟨x, rfl⟩
    let f : G ⟶ H := u ≫ (rightTranslation d).hom
    change f.left x ∈ closedImage u
    by_contra hx
    have hopen : IsOpen (f.left ⁻¹' (closedImage u)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage f.left.continuous
    obtain ⟨g, hg⟩ := exists_pt_mem hopen ⟨x, hx⟩
    refine hg ?_
    have e : f.left (pt g) = (leftTranslation (g ≫ u)).hom.left (pt d) := by
      rw [← pt_comp, ← pt_comp, ← Category.assoc, comp_rightTranslation_hom,
        comp_leftTranslation_hom]
    rw [e]
    exact leftTranslation_mem_closedImage u g hd
  exact closure_minimal (Set.mapsTo_iff_subset_preimage.mp h1)
    (isClosed_closure.preimage (rightTranslation d).hom.left.continuous) hh

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] in
/-- The closure of the image is stable under inversion. -/
lemma inv_mem_closedImage {h : H.left} (hh : h ∈ closedImage u) :
    (ι[H] : H ⟶ H).left h ∈ closedImage u := by
  refine map_mem_closure (ι[H] : H ⟶ H).left.continuous hh ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(ι[G] : G ⟶ G).left x, ?_⟩
  have e : (ι[G] : G ⟶ G) ≫ u = u ≫ (ι[H] : H ⟶ H) := by
    rw [GrpObj.inv_eq_inv, GrpObj.inv_comp, Category.id_comp, Hom.inv_def]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e]
  rfl

/-- Let `W` be an open subset of `H` which is stable under the left translations by the points
`u(g)`, which contains the complement of the closure of `u(G)`, and which meets this closure. Then
`W = H`. -/
theorem eq_univ_of_invariant {W : Set H.left} (hW : IsOpen W)
    (hinv : ∀ (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) (h : H.left), h ∈ W →
      (leftTranslation (g ≫ u)).hom.left h ∈ W)
    (hcompl : (closedImage u)ᶜ ⊆ W) (hne : (W ∩ closedImage u).Nonempty) : W = Set.univ := by
  by_contra hWne
  have hJ : JacobsonSpace H.left := LocallyOfFiniteType.jacobsonSpace H.hom
  -- a rational point `c` which is not in `W`
  have hcl : IsClosed Wᶜ := hW.isClosed_compl
  obtain ⟨x, hxW, hx⟩ : (Wᶜ ∩ closedPoints H.left).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have := closure_inter_closedPoints hcl
    rw [he, closure_empty] at this
    exact hWne (Set.compl_empty_iff.mp this.symm)
  obtain ⟨c, rfl⟩ := exists_pt_eq (G := H) hx
  have hc : pt c ∈ closedImage u := by
    by_contra h
    exact hxW (hcompl h)
  have hc' : pt c⁻¹ ∈ closedImage u := by
    have := inv_mem_closedImage u hc
    rwa [← pt_comp, ← Hom.inv_def] at this
  -- the points `y` with `y c ∈ W`
  let W' : Set H.left := (rightTranslation c).hom.left ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (rightTranslation c).hom.left.continuous
  obtain ⟨w, hwW, hwC⟩ := hne
  have hw' : (rightTranslation c⁻¹).hom.left w ∈ W' ∩ closedImage u := by
    refine ⟨?_, rightTranslation_mem_closedImage u hc' hwC⟩
    change (rightTranslation c).hom.left ((rightTranslation c⁻¹).hom.left w) ∈ W
    have e : (rightTranslation c⁻¹).hom ≫ (rightTranslation c).hom = 𝟙 H := by
      change (𝟙 H * (toUnit H ≫ c⁻¹)) ≫ (𝟙 H * (toUnit H ≫ c)) = 𝟙 H
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
        toUnit_unique (_ ≫ toUnit H) (toUnit H), GrpObj.comp_inv, inv_mul_cancel_right]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e]
    exact hwW
  obtain ⟨_, hyW, ⟨x, rfl⟩⟩ := mem_closure_iff.mp hw'.2 W' hW' hw'.1
  obtain ⟨g, hg⟩ := exists_pt_mem (hW'.preimage u.left.continuous) ⟨x, hyW⟩
  have hg' : pt ((g ≫ u) * c) ∈ W := by
    have : (rightTranslation c).hom.left (u.left (pt g)) ∈ W := hg
    rwa [← pt_comp, ← pt_comp, comp_rightTranslation_hom] at this
  refine hxW ?_
  have := hinv g⁻¹ _ hg'
  rw [← pt_comp, comp_leftTranslation_hom, GrpObj.inv_comp, inv_mul_cancel_left] at this
  exact this

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] in
/-- If `V` is an open subscheme of `H` over which `u` is finite, then `u` is finite over the left
translate of `V` by a point `u(g)`. -/
lemma isFinite_pullback_snd_translate (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) {V : Scheme.{u}}
    (j : V ⟶ H.left) (hj : IsFinite (pullback.snd u.left j)) :
    IsFinite (pullback.snd u.left (j ≫ (leftTranslation (g ≫ u)).hom.left)) := by
  have h1 : IsPullback (leftTranslation g).hom.left u.left u.left
      (leftTranslation (g ≫ u)).hom.left := by
    have : IsPullback (leftTranslation g).hom u u (leftTranslation (g ≫ u)).hom :=
      IsPullback.of_horiz_isIso ⟨leftTranslation_hom_comp u g⟩
    exact this.map (Over.forget _)
  have h2 := (IsPullback.of_hasPullback u.left j).paste_horiz h1
  rw [← h2.isoPullback_inv_snd]
  infer_instance

/-- Over an algebraically closed field, a quasi-compact homomorphism with finite fibres between
group schemes locally of finite type is finite. -/
theorem isFinite_of_finite_fibres [QuasiCompact u.left]
    (hfin : ∀ h : H.left, (u.left ⁻¹' {h}).Finite) : IsFinite u.left := by
  let W : Set H.left := {h | ∃ (V : Scheme.{u}) (j : V ⟶ H.left), IsOpenImmersion j ∧
    h ∈ Set.range j ∧ IsFinite (pullback.snd u.left j)}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro h ⟨V, j, hj, hh, hf⟩
    exact ⟨Set.range j, fun y hy ↦ ⟨V, j, hj, hy, hf⟩, j.isOpenEmbedding.isOpen_range, hh⟩
  have hlft : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have hW : W = Set.univ := by
    refine eq_univ_of_invariant u hWopen ?_ ?_ ?_
    · rintro g h ⟨V, j, hj, ⟨y, hy⟩, hf⟩
      have hiso : IsIso (leftTranslation (g ≫ u)).hom.left :=
        (Over.forget _).map_isIso (leftTranslation (g ≫ u)).hom
      refine ⟨V, j ≫ (leftTranslation (g ≫ u)).hom.left, inferInstance, ⟨y, ?_⟩,
        isFinite_pullback_snd_translate u g j hf⟩
      rw [Scheme.Hom.comp_apply, hy]
    · intro h hh
      let V : H.left.Opens := ⟨(closedImage u)ᶜ, isClosed_closure.isOpen_compl⟩
      have hempty : IsEmpty ↥(pullback u.left V.ι) := by
        refine ⟨fun x ↦ ?_⟩
        have h1 : u.left (pullback.fst u.left V.ι x) = V.ι (pullback.snd u.left V.ι x) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
        have h2 : V.ι (pullback.snd u.left V.ι x) ∈ (closedImage u)ᶜ :=
          (pullback.snd u.left V.ι x).2
        rw [← h1] at h2
        exact h2 (mem_closedImage u _)
      exact ⟨V, V.ι, inferInstance, ⟨⟨h, hh⟩, rfl⟩, inferInstance⟩
    · -- the generic points of the image
      obtain ⟨I, f, i, hfi, hicl, hdom, hqc⟩ : ∃ (I : Scheme.{u}) (f : G.left ⟶ I) (i : I ⟶ H.left),
          f ≫ i = u.left ∧ IsClosedImmersion i ∧ IsDominant f ∧ QuasiCompact f :=
        ⟨_, u.left.toImage, u.left.imageι, u.left.toImage_imageι, inferInstance, inferInstance,
          inferInstance⟩
      have hsep : IsSeparated f := by
        have : IsSeparated (f ≫ i ≫ H.hom) := by
          rw [reassoc_of% hfi, Over.w]
          exact isSeparated_hom G
        exact IsSeparated.of_comp f (i ≫ H.hom)
      have hflft : LocallyOfFiniteType f := by
        have : LocallyOfFiniteType (f ≫ i) := by
          rw [hfi]
          exact hlft
        exact locallyOfFiniteType_of_comp f i
      let x : I := f (pt η[G])
      let gp : I := (genericPoints.ofComponent
        ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩).1
      have hg : gp ∈ genericPoints I := (genericPoints.ofComponent
        ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩).2
      have hfing : (f ⁻¹' {gp}).Finite := by
        refine (hfin (i gp)).subset fun y hy ↦ ?_
        have hy' : f y = gp := hy
        change u.left y = i gp
        rw [← hfi, Scheme.Hom.comp_apply, hy']
      obtain ⟨V₀, hgV, hV₀⟩ :=
        (finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict f gp hg).mp hfing
      obtain ⟨V', hV', hVV⟩ := i.isEmbedding.isOpen_iff.mp V₀.1.isOpen
      let V : H.left.Opens := ⟨V', hV'⟩
      have hpre : i ⁻¹ᵁ V = V₀.1 := TopologicalSpace.Opens.ext hVV
      have hres : IsFinite (u.left ∣_ V) := by
        have h1 : IsFinite (f ∣_ (i ⁻¹ᵁ V)) := by
          rw [hpre]
          exact hV₀
        have h2 : IsFinite (f ∣_ (i ⁻¹ᵁ V) ≫ i ∣_ V) := inferInstance
        have h3 : IsFinite ((f ≫ i) ∣_ V) := by
          rw [morphismRestrict_comp]
          exact h2
        exact hfi ▸ h3
      have hsnd : IsFinite (pullback.snd u.left V.ι) := by
        have h1 := (isPullback_morphismRestrict u.left V).flip
        rw [← h1.isoPullback_inv_snd]
        infer_instance
      refine ⟨i gp, ⟨V, V.ι, inferInstance, ⟨⟨i gp, ?_⟩, rfl⟩, hsnd⟩, ?_⟩
      · change gp ∈ i ⁻¹ᵁ V
        rw [hpre]
        exact hgV
      · have hd : gp ∈ closure (Set.range f) := f.denseRange gp
        refine map_mem_closure i.continuous hd ?_
        rintro _ ⟨y, rfl⟩
        refine ⟨y, ?_⟩
        rw [← hfi, Scheme.Hom.comp_apply]
  have hall : ∀ h : H.left, h ∈ W := fun h ↦ hW ▸ Set.mem_univ h
  choose V j hj hmem hf using hall
  let 𝒰 : H.left.OpenCover :=
    Scheme.Cover.mkOfCovers H.left V j fun h ↦ ⟨h, (hmem h).choose, (hmem h).choose_spec⟩
  exact IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) (𝒰 := 𝒰) fun h ↦ hf h

end AlgClosed

end AlgebraicGeometry.GroupScheme
