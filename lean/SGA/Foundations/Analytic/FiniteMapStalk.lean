/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalks of the direct image along a closed map with finite fibres

Let `p : Y → X` be a continuous closed map, `Y` Hausdorff, `x : X` a point whose fibre `p⁻¹(x)` is
finite, and `F` a sheaf of commutative rings on `Y`. Then the stalk of `p_* F` at `x` is the
product of the stalks of `F` at the points of `p⁻¹(x)`:
`(p_* F)_x ≅ ∏_{y ∈ p⁻¹(x)} F_y`.

## Main declarations

* `IsClosedMap.exists_isOpen_preimage_subset`: for a closed map, an open set containing the fibre
  over `x` contains the preimage of an open neighbourhood of `x`.
* `TopCat.Presheaf.stalkPushforwardToPi`: the ring map `(p_* F)_x → ∏_{y ∈ p⁻¹(x)} F_y`, sending
  the germ of a section `s ∈ (p_* F)(W) = F(p⁻¹ W)` to its germs at the points of the fibre.
* `TopCat.Presheaf.injective_stalkPushforwardToPi`: it is injective when `p` is closed and `F` is
  a sheaf (no finiteness needed).
* `TopCat.Presheaf.bijective_stalkPushforwardToPi`: it is bijective when moreover `Y` is Hausdorff
  and `p⁻¹(x)` is finite; `TopCat.Presheaf.stalkPushforwardPiEquiv` is the resulting ring
  isomorphism, and `TopCat.Presheaf.bijective_stalkPushforwardToPi_of_isProperMap` the version for
  proper maps.

## References

* Stacks Project, Tag 09V2 (stalks of the direct image along a finite map).
* B. Iversen, *Cohomology of sheaves*, II.6 (proper base change for proper maps with finite
  fibres).
* R. Godement, *Topologie algébrique et théorie des faisceaux*, II.4.1.
-/

universe u

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

/-- For a closed map `f`, an open set `N` containing the fibre `f⁻¹(y)` contains the preimage of
an open neighbourhood of `y`. -/
theorem IsClosedMap.exists_isOpen_preimage_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : IsClosedMap f) {y : β} {N : Set α} (hN : IsOpen N)
    (h : f ⁻¹' {y} ⊆ N) : ∃ W : Set β, IsOpen W ∧ y ∈ W ∧ f ⁻¹' W ⊆ N := by
  refine ⟨(f '' Nᶜ)ᶜ, (hf _ hN.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, hzy⟩
    exact hz (h hzy)
  · intro z hz
    by_contra hzN
    exact hz ⟨z, hzN, rfl⟩

namespace TopCat.Presheaf

variable {X Y : TopCat.{u}} (p : Y ⟶ X) (F : Y.Presheaf CommRingCat.{u}) (x : X)

/-- A point of the fibre `p⁻¹(x)` maps to `x`. -/
private lemma apply_eq_of_mem_fibre {p : Y ⟶ X} {x : X} (y : p ⁻¹' {x}) : p y = x :=
  y.2

/-- A point of the fibre `p⁻¹(x)` lies in `p⁻¹(W)` for every `W ∋ x`. -/
private lemma mem_preimage_of_mem_fibre {p : Y ⟶ X} {x : X} {W : Opens X} (hx : x ∈ W)
    (y : p ⁻¹' {x}) : (y : Y) ∈ (Opens.map p).obj W :=
  show p y ∈ W from (apply_eq_of_mem_fibre y).symm ▸ hx

/-- The ring map from the stalk of `p_* F` at `x` to the product of the stalks of `F` at the
points of the fibre `p⁻¹(x)`. -/
noncomputable def stalkPushforwardToPi :
    (p _* F).stalk x ⟶ CommRingCat.of (∀ y : p ⁻¹' {x}, F.stalk y) :=
  CommRingCat.ofHom <| RingHom.pi fun y =>
    (eqToHom (congrArg (p _* F).stalk (apply_eq_of_mem_fibre y).symm) ≫
      stalkPushforward CommRingCat p F y).hom

/-- The value at `y ∈ p⁻¹(x)` of the image of the germ of `s ∈ (p_* F)(W) = F(p⁻¹ W)` is the germ
of `s` at `y`.

The coercions are written with explicit types so that the left-hand side is in `simp`-normal form
(`simp` reduces the types `↑(CommRingCat.of _)` and `((p _* F).obj (op W))` of the coercions); use
`stalkPushforwardToPi_germ'` with `simp only` or `rw` on a goal that `simp` has not normalised. -/
@[simp]
lemma stalkPushforwardToPi_germ (W : Opens X) (hx : x ∈ W)
    (s : ToType (F.obj (op ((Opens.map p).obj W)))) (y : p ⁻¹' {x}) :
    DFunLike.coe (F := (p _* F).stalk x →+* ∀ y : p ⁻¹' {x}, F.stalk y)
      (ConcreteCategory.hom (stalkPushforwardToPi p F x))
      (DFunLike.coe (F := F.obj (op ((Opens.map p).obj W)) →+* (p _* F).stalk x)
        (ConcreteCategory.hom ((p _* F).germ W x hx)) s) y =
      F.germ ((Opens.map p).obj W) y (mem_preimage_of_mem_fibre hx y) s := by
  rcases y with ⟨y, hy⟩
  obtain rfl : p y = x := hy
  change (eqToHom rfl ≫ stalkPushforward CommRingCat p F y).hom ((p _* F).germ W (p y) hx s) = _
  rw [eqToHom_refl, Category.id_comp]
  exact stalkPushforward_germ_apply CommRingCat p F W y hx s

/-- A version of `stalkPushforwardToPi_germ` for `rw` and `simp only`: the type of the germ map
`(p _* F).germ W x hx` is left as elaborated, as in `stalkPushforwardToPi p F x ((p _* F).germ W x
hx s) y`. -/
lemma stalkPushforwardToPi_germ' (W : Opens X) (hx : x ∈ W)
    (s : ToType (F.obj (op ((Opens.map p).obj W)))) (y : p ⁻¹' {x}) :
    DFunLike.coe (F := (p _* F).stalk x →+* ∀ y : p ⁻¹' {x}, F.stalk y)
      (ConcreteCategory.hom (stalkPushforwardToPi p F x)) ((p _* F).germ W x hx s) y =
      F.germ ((Opens.map p).obj W) y (mem_preimage_of_mem_fibre hx y) s :=
  stalkPushforwardToPi_germ p F x W hx s y

/-- The sections over an empty open set of a sheaf form a subsingleton. -/
private lemma subsingleton_of_eq_bot {F : Y.Presheaf CommRingCat.{u}} (hF : F.IsSheaf) {V : Opens Y}
    (hV : V = ⊥) :
    Subsingleton (ToType (F.obj (op V))) :=
  ⟨fun a b => TopCat.Sheaf.eq_of_locally_eq' (⟨F, hF⟩ : TopCat.Sheaf CommRingCat.{u} Y)
    (Empty.elim : Empty → Opens Y) V (fun i => i.elim) (by simp [hV]) a b (fun i => i.elim)⟩

/-- The map `(p_* F)_x → ∏_{y ∈ p⁻¹(x)} F_y` is injective when `p` is closed and `F` is a sheaf. -/
theorem injective_stalkPushforwardToPi (hp : IsClosedMap p) (hF : F.IsSheaf) :
    Function.Injective (stalkPushforwardToPi p F x) := by
  refine (injective_iff_map_eq_zero (stalkPushforwardToPi p F x).hom).mpr fun t ht => ?_
  obtain ⟨W, hxW, s, rfl⟩ := (p _* F).exists_germ_eq t
  -- `s` vanishes on a neighbourhood `N y` of each point `y` of the fibre.
  have key (y : p ⁻¹' {x}) :
      ∃ (N : Opens Y) (_ : (y : Y) ∈ N) (i : N ⟶ (Opens.map p).obj W), F.map i.op s = 0 := by
    have hy := congrFun ht y
    rw [stalkPushforwardToPi_germ'] at hy
    obtain ⟨N, hyN, i, _, e⟩ :=
      F.germ_eq (y : Y) (mem_preimage_of_mem_fibre hxW y) (mem_preimage_of_mem_fibre hxW y) s 0
        (hy.trans (map_zero _).symm)
    exact ⟨N, hyN, i, e.trans (map_zero _)⟩
  choose N hyN i hi using key
  obtain ⟨W', hW'o, hxW', hW'⟩ := hp.exists_isOpen_preimage_subset (⨆ y, N y).isOpen
    fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyN _⟩
  obtain ⟨W'', hxW'', hW''W, hW''⟩ : ∃ W'' : Opens X, x ∈ W'' ∧ W'' ≤ W ∧ W''.1 ⊆ W' :=
    ⟨⟨W', hW'o⟩ ⊓ W, ⟨hxW', hxW⟩, inf_le_right, inf_le_left⟩
  -- Hence `s` vanishes on `p⁻¹(W'')`, which is covered by the `N y`.
  have hzero : F.map ((Opens.map p).map (homOfLE hW''W)).op s = 0 := by
    refine section_ext (⟨F, hF⟩ : TopCat.Sheaf CommRingCat.{u} Y) _ _ _
      fun z hz => ?_
    obtain ⟨y, hzy⟩ := Opens.mem_iSup.mp (hW' (hW'' hz))
    change F.germ _ z hz _ = F.germ _ z hz 0
    rw [map_zero, germ_res_apply, ← germ_res_apply F (i y) z hzy, hi, map_zero]
  calc (p _* F).germ W x hxW s
      = (p _* F).germ W'' x hxW'' ((p _* F).map (homOfLE hW''W).op s) :=
        (germ_res_apply _ _ _ _ _).symm
    _ = 0 := by
        change (p _* F).germ W'' x _ (F.map ((Opens.map p).map (homOfLE hW''W)).op s) = 0
        rw [hzero, map_zero]

/-- The map `(p_* F)_x → ∏_{y ∈ p⁻¹(x)} F_y` is surjective when `p` is closed, `Y` is Hausdorff,
the fibre `p⁻¹(x)` is finite and `F` is a sheaf. -/
theorem surjective_stalkPushforwardToPi [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    Function.Surjective (stalkPushforwardToPi p F x) := by
  intro g
  choose U hyU s hs using fun y : p ⁻¹' {x} => F.exists_germ_eq (g y)
  -- Shrink the domains of the representatives to be pairwise disjoint.
  obtain ⟨T, hT, hdisj⟩ := hfin.t2_separation
  let V (y : p ⁻¹' {x}) : Opens Y := U y ⊓ ⟨T y, (hT y).2⟩
  have hyV (y : p ⁻¹' {x}) : (y : Y) ∈ V y := ⟨hyU y, (hT y).1⟩
  let sV (y : p ⁻¹' {x}) : ToType (F.obj (op (V y))) := F.map (homOfLE inf_le_left).op (s y)
  have hV (y y' : p ⁻¹' {x}) (h : y ≠ y') : V y ⊓ V y' = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    exact (Set.disjoint_left.mp (hdisj y.2 y'.2 (Subtype.coe_injective.ne h)) hz.1.2 hz.2.2).elim
  have compat : IsCompatible F V sV := by
    intro y y'
    by_cases h : y = y'
    · subst h
      rw [Subsingleton.elim (Opens.infLELeft (V y) (V y)) (Opens.infLERight (V y) (V y))]
    · have := subsingleton_of_eq_bot hF (hV y y' h)
      exact Subsingleton.elim _ _
  obtain ⟨gl, hgl, -⟩ :=
    TopCat.Sheaf.existsUnique_gluing (⟨F, hF⟩ : TopCat.Sheaf CommRingCat.{u} Y) V sV compat
  obtain ⟨W, hWo, hxW, hW⟩ := hp.exists_isOpen_preimage_subset (iSup V).isOpen
    fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV _⟩
  obtain ⟨W', hxW, hW'⟩ : ∃ W' : Opens X, x ∈ W' ∧ (Opens.map p).obj W' ≤ iSup V :=
    ⟨⟨W, hWo⟩, hxW, hW⟩
  refine ⟨(p _* F).germ W' x hxW (F.map (homOfLE hW').op gl), funext fun y => ?_⟩
  rw [stalkPushforwardToPi_germ', germ_res_apply, ← hs y,
    ← germ_res_apply F (Opens.leSupr V y) y (hyV y)]
  change F.germ (V y) y _ (F.map (Opens.leSupr V y).op gl) = _
  rw [hgl y, germ_res_apply]

/-- The stalk of `p_* F` at `x` is the product of the stalks of `F` at the points of the fibre
`p⁻¹(x)`, when `p` is closed, `Y` is Hausdorff, `p⁻¹(x)` is finite and `F` is a sheaf. -/
theorem bijective_stalkPushforwardToPi [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    Function.Bijective (stalkPushforwardToPi p F x) :=
  ⟨injective_stalkPushforwardToPi p F x hp hF, surjective_stalkPushforwardToPi p F x hp hfin hF⟩

/-- The version of `bijective_stalkPushforwardToPi` for proper maps. -/
theorem bijective_stalkPushforwardToPi_of_isProperMap [T2Space Y] (hp : IsProperMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    Function.Bijective (stalkPushforwardToPi p F x) :=
  bijective_stalkPushforwardToPi p F x hp.isClosedMap hfin hF

/-- The ring isomorphism `(p_* F)_x ≃ ∏_{y ∈ p⁻¹(x)} F_y` given by the germs at the points of the
fibre, when `p` is closed, `Y` is Hausdorff, `p⁻¹(x)` is finite and `F` is a sheaf. -/
noncomputable def stalkPushforwardPiEquiv [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    (p _* F).stalk x ≃+* ∀ y : p ⁻¹' {x}, F.stalk y :=
  RingEquiv.ofBijective (stalkPushforwardToPi p F x).hom
    (bijective_stalkPushforwardToPi p F x hp hfin hF)

@[simp]
lemma stalkPushforwardPiEquiv_apply [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) (t : (p _* F).stalk x) :
    stalkPushforwardPiEquiv p F x hp hfin hF t = stalkPushforwardToPi p F x t :=
  rfl

end TopCat.Presheaf
