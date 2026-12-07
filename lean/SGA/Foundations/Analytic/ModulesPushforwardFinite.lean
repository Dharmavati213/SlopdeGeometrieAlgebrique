/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapStalk
import SGA.Foundations.Analytic.ModulesExactness
import SGA.Foundations.Analytic.ModulesStalkFree
import SGA.Foundations.Analytic.CoherentFree

/-!
# Direct images of modules along maps with finite fibres

Let `p : Y → X` be a continuous closed map with finite fibres from a Hausdorff space `Y` (for
instance a finite map of analytic spaces: proper with finite fibres).

* `TopCat.Presheaf.stalkPushforwardToPiAb`, `TopCat.Presheaf.bijective_stalkPushforwardToPiAb`:
  for a sheaf of abelian groups `F` on `Y`, `(p_* F)_x ≅ ∏_{y ∈ p⁻¹(x)} F_y` (the version of
  `TopCat.Presheaf.bijective_stalkPushforwardToPi` for abelian groups instead of rings; it
  applies to the underlying abelian sheaves of modules).
* `LocallyRingedSpace.Modules.preservesEpimorphisms_pushforward`,
  `LocallyRingedSpace.Modules.preservesHomology_pushforward`: for a morphism `f` of locally ringed
  spaces whose underlying map is closed with finite fibres from a Hausdorff space, the direct image
  `f_*` of modules is exact.
* `LocallyRingedSpace.Modules.pushforwardCompIso`: `(f ≫ g)_* ≅ f_* ⋙ g_*`.
* `LocallyRingedSpace.Modules.pushforwardFreeIso`: `f_*(𝒪_Xᴵ) ≅ (f_* 𝒪_X)ᴵ` for `I` finite (any
  `f`: `f_*` is additive).

References: Stacks Project, Tag 09V2 (stalks of direct images along finite maps), Tag 03QP
(exactness of direct images along finite morphisms); Grauert–Remmert, *Coherent analytic
sheaves*, 2.3 (finite maps).
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace TopCat.Presheaf

variable {X Y : TopCat.{u}} (p : Y ⟶ X) (F : Y.Presheaf AddCommGrpCat.{u}) (x : X)

/-- A point of the fibre `p⁻¹(x)` lies in `p⁻¹(W)` for every `W ∋ x`. -/
lemma mem_map_obj_of_mem_fibre {p : Y ⟶ X} {x : X} {W : Opens X} (hx : x ∈ W)
    (y : p ⁻¹' {x}) : (y : Y) ∈ (Opens.map p).obj W :=
  show p y ∈ W from (show p y = x from y.2).symm ▸ hx

/-- The additive map from the stalk of `p_* F` at `x` to the product of the stalks of `F` at the
points of the fibre `p⁻¹(x)`, for a presheaf of abelian groups `F`. -/
noncomputable def stalkPushforwardToPiAb :
    (p _* F).stalk x ⟶ AddCommGrpCat.of (∀ y : p ⁻¹' {x}, F.stalk y) :=
  AddCommGrpCat.ofHom <| AddMonoidHom.pi fun y =>
    (eqToHom (congrArg (p _* F).stalk (show p y = x from y.2).symm) ≫
      stalkPushforward AddCommGrpCat p F y).hom

/-- The value at `y ∈ p⁻¹(x)` of the image of the germ of `s ∈ (p_* F)(W) = F(p⁻¹ W)` is the germ
of `s` at `y`. -/
lemma stalkPushforwardToPiAb_germ (W : Opens X) (hx : x ∈ W)
    (s : ToType (F.obj (op ((Opens.map p).obj W)))) (y : p ⁻¹' {x}) :
    (stalkPushforwardToPiAb p F x).hom ((p _* F).germ W x hx s) y =
      F.germ ((Opens.map p).obj W) y (mem_map_obj_of_mem_fibre hx y) s := by
  rcases y with ⟨y, hy⟩
  obtain rfl : p y = x := hy
  change (eqToHom rfl ≫ stalkPushforward AddCommGrpCat p F y).hom
    ((p _* F).germ W (p y) hx s) = _
  rw [eqToHom_refl, Category.id_comp]
  exact stalkPushforward_germ_apply AddCommGrpCat p F W y hx s

/-- The sections over an empty open set of a sheaf of abelian groups form a subsingleton. -/
private lemma subsingleton_of_eq_bot {F : Y.Presheaf AddCommGrpCat.{u}} (hF : F.IsSheaf)
    {V : Opens Y} (hV : V = ⊥) : Subsingleton (ToType (F.obj (op V))) :=
  ⟨fun a b => TopCat.Sheaf.eq_of_locally_eq' (⟨F, hF⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (Empty.elim : Empty → Opens Y) V (fun i => i.elim) (by simp [hV]) a b (fun i => i.elim)⟩

/-- The map `(p_* F)_x → ∏_{y ∈ p⁻¹(x)} F_y` is injective when `p` is closed and `F` is a sheaf. -/
theorem injective_stalkPushforwardToPiAb (hp : IsClosedMap p) (hF : F.IsSheaf) :
    Function.Injective (stalkPushforwardToPiAb p F x).hom := by
  refine (injective_iff_map_eq_zero (stalkPushforwardToPiAb p F x).hom).mpr fun t ht => ?_
  obtain ⟨W, hxW, s, rfl⟩ := (p _* F).exists_germ_eq t
  have key (y : p ⁻¹' {x}) :
      ∃ (N : Opens Y) (_ : (y : Y) ∈ N) (i : N ⟶ (Opens.map p).obj W), F.map i.op s = 0 := by
    have hy := congrFun ht y
    rw [stalkPushforwardToPiAb_germ] at hy
    obtain ⟨N, hyN, i, _, e⟩ :=
      F.germ_eq (y : Y) (mem_map_obj_of_mem_fibre hxW y) (mem_map_obj_of_mem_fibre hxW y) s 0
        (hy.trans (map_zero _).symm)
    exact ⟨N, hyN, i, e.trans (map_zero _)⟩
  choose N hyN i hi using key
  obtain ⟨W', hW'o, hxW', hW'⟩ := hp.exists_isOpen_preimage_subset (⨆ y, N y).isOpen
    fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyN _⟩
  obtain ⟨W'', hxW'', hW''W, hW''⟩ : ∃ W'' : Opens X, x ∈ W'' ∧ W'' ≤ W ∧ W''.1 ⊆ W' :=
    ⟨⟨W', hW'o⟩ ⊓ W, ⟨hxW', hxW⟩, inf_le_right, inf_le_left⟩
  have hzero : F.map ((Opens.map p).map (homOfLE hW''W)).op s = 0 := by
    refine section_ext (⟨F, hF⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y) _ _ _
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
theorem surjective_stalkPushforwardToPiAb [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    Function.Surjective (stalkPushforwardToPiAb p F x).hom := by
  intro g
  choose U hyU s hs using fun y : p ⁻¹' {x} => F.exists_germ_eq (g y)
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
    TopCat.Sheaf.existsUnique_gluing (⟨F, hF⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y) V sV compat
  obtain ⟨W, hWo, hxW, hW⟩ := hp.exists_isOpen_preimage_subset (iSup V).isOpen
    fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV _⟩
  obtain ⟨W', hxW, hW'⟩ : ∃ W' : Opens X, x ∈ W' ∧ (Opens.map p).obj W' ≤ iSup V :=
    ⟨⟨W, hWo⟩, hxW, hW⟩
  refine ⟨(p _* F).germ W' x hxW (F.map (homOfLE hW').op gl), funext fun y => ?_⟩
  rw [stalkPushforwardToPiAb_germ, germ_res_apply, ← hs y,
    ← germ_res_apply F (Opens.leSupr V y) y (hyV y)]
  change F.germ (V y) y _ (F.map (Opens.leSupr V y).op gl) = _
  rw [hgl y, germ_res_apply]

/-- The stalk of `p_* F` at `x` is the product of the stalks of `F` at the points of the fibre
`p⁻¹(x)`, when `p` is closed, `Y` is Hausdorff, `p⁻¹(x)` is finite and `F` is a sheaf of abelian
groups. -/
theorem bijective_stalkPushforwardToPiAb [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    Function.Bijective (stalkPushforwardToPiAb p F x).hom :=
  ⟨injective_stalkPushforwardToPiAb p F x hp hF,
    surjective_stalkPushforwardToPiAb p F x hp hfin hF⟩

/-- The additive isomorphism `(p_* F)_x ≃ ∏_{y ∈ p⁻¹(x)} F_y`. -/
noncomputable def stalkPushforwardPiAddEquiv [T2Space Y] (hp : IsClosedMap p)
    (hfin : (p ⁻¹' {x}).Finite) (hF : F.IsSheaf) :
    (p _* F).stalk x ≃+ ∀ y : p ⁻¹' {x}, F.stalk y :=
  AddEquiv.ofBijective (stalkPushforwardToPiAb p F x).hom
    (bijective_stalkPushforwardToPiAb p F x hp hfin hF)

end TopCat.Presheaf

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y Z : LocallyRingedSpace.{u}}

/-! ### Composition and finite free modules -/

/-- The direct image along a composite is the composite of the direct images. -/
noncomputable def pushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforward (f ≫ g) ≅ pushforward f ⋙ pushforward g :=
  Iso.refl _

instance additive_pushforward (f : X ⟶ Y) : (pushforward f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- `f_*(𝒪_Xᴵ) ≅ (f_* 𝒪_X)ᴵ` for a finite index type `I`. -/
noncomputable def pushforwardFreeIso (f : X ⟶ Y) (I : Type u) [Finite I] :
    (pushforward f).obj (freeModule X I) ≅
      ∐ fun _ : I ↦ (pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  PreservesCoproduct.iso (pushforward f) _

/-! ### Exactness -/

/-- The underlying presheaf of abelian groups of `f_* M` is the direct image of that of `M`. -/
lemma pushforward_presheaf (f : X ⟶ Y) (M : X.Modules) :
    ((pushforward f).obj M).presheaf = f.base _* M.presheaf :=
  rfl

/-- The stalk maps of `f_* g` are computed fibrewise by those of `g`. -/
lemma stalkPushforwardToPiAb_stalkMap_pushforward (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N)
    (y : Y) (t : ((pushforward f).obj M).presheaf.stalk y) (x : f.base ⁻¹' {y}) :
    (TopCat.Presheaf.stalkPushforwardToPiAb f.base N.presheaf y).hom
        (stalkMap ((pushforward f).map g) y t) x =
      stalkMap g x.1 ((TopCat.Presheaf.stalkPushforwardToPiAb f.base M.presheaf y).hom t x) := by
  obtain ⟨W, hyW, s, rfl⟩ := ((pushforward f).obj M).presheaf.exists_germ_eq t
  erw [stalkMap_germ, TopCat.Presheaf.stalkPushforwardToPiAb_germ,
    TopCat.Presheaf.stalkPushforwardToPiAb_germ, stalkMap_germ]
  rfl

variable [T2Space X.toPresheafedSpace]

/-- For `f` closed with finite fibres from a Hausdorff space, the stalk maps of `f_* g` are
surjective when `g` is an epimorphism of `𝒪_X`-modules. -/
theorem surjective_stalkMap_pushforward (f : X ⟶ Y) (hf : IsClosedMap f.base)
    (hfin : ∀ y, (f.base ⁻¹' {y}).Finite) {M N : X.Modules} (g : M ⟶ N) [Epi g] (y : Y) :
    Function.Surjective (stalkMap ((pushforward f).map g) y) := by
  have hg (x : X) : Function.Surjective (stalkMap g x) := by
    have := (epi_iff_stalkFunctor_map_epi g).mp inferInstance x
    exact (ModuleCat.epi_iff_surjective _).mp this
  intro n
  set φM := TopCat.Presheaf.stalkPushforwardToPiAb f.base M.presheaf y
  set φN := TopCat.Presheaf.stalkPushforwardToPiAb f.base N.presheaf y
  choose m hm using fun x : f.base ⁻¹' {y} ↦ hg x.1 (φN.hom n x)
  obtain ⟨t, ht⟩ := TopCat.Presheaf.surjective_stalkPushforwardToPiAb f.base M.presheaf y hf
    (hfin y) M.isSheaf m
  refine ⟨t, TopCat.Presheaf.injective_stalkPushforwardToPiAb f.base N.presheaf y hf N.isSheaf ?_⟩
  funext x
  have h := stalkPushforwardToPiAb_stalkMap_pushforward f g y t x
  rw [ht] at h
  exact h.trans (hm x)

/-- For `f` closed with finite fibres from a Hausdorff space, `f_*` preserves epimorphisms of
modules (Stacks 03QP for finite maps). -/
theorem preservesEpimorphisms_pushforward (f : X ⟶ Y) (hf : IsClosedMap f.base)
    (hfin : ∀ y, (f.base ⁻¹' {y}).Finite) : (pushforward f).PreservesEpimorphisms where
  preserves g _ := by
    rw [epi_iff_stalkFunctor_map_epi]
    intro y
    rw [ModuleCat.epi_iff_surjective]
    exact surjective_stalkMap_pushforward f hf hfin g y

/-- For `f` closed with finite fibres from a Hausdorff space, `f_*` is an exact functor on
modules. -/
theorem preservesHomology_pushforward (f : X ⟶ Y) (hf : IsClosedMap f.base)
    (hfin : ∀ y, (f.base ⁻¹' {y}).Finite) : (pushforward f).PreservesHomology :=
  have := preservesEpimorphisms_pushforward f hf hfin
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- For `f` closed with finite fibres from a Hausdorff space, `f_*` preserves exact sequences of
modules. -/
theorem exact_map_pushforward (f : X ⟶ Y) (hf : IsClosedMap f.base)
    (hfin : ∀ y, (f.base ⁻¹' {y}).Finite) {S : ShortComplex X.Modules} (hS : S.Exact) :
    (S.map (pushforward f)).Exact :=
  have := preservesHomology_pushforward f hf hfin
  hS.map _

end AlgebraicGeometry.LocallyRingedSpace.Modules
