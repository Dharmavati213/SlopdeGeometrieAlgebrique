/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Modules
import SGA.Foundations.Cohomology.ClosedEmbeddingCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentSiteSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-!
# Direct images of coherent modules along closed immersions cut out by finitely many equations

Let `f : X ⟶ Y` be a morphism of locally ringed spaces which is a closed immersion cut out by
finitely many global equations, in the following sectionwise sense
(`LocallyRingedSpace.ClosedImmersionPresentation`): the image of `f` is closed, `𝒪_Y → f_* 𝒪_X`
is locally surjective on sections, and there are global sections `g₁, …, g_k` of `𝒪_Y`, mapped
to `0` in `𝒪_X`, which generate the kernel of `𝒪_Y → f_* 𝒪_X` locally. Then the direct image
`f_* M` of a coherent `𝒪_X`-module is a coherent `𝒪_Y`-module
(`ClosedImmersionPresentation.isCoherent_pushforward`, coherence in the sense of the Stacks
library, Tag 01BV), hence of finite presentation (Stacks 01BW, `isFinitePresentation_pushforward`).

The proof uses the sectionwise form of coherence (Stacks 03DL (10),
`Stacks.SheafOfModules.Site.isCoherent_iff_isFiniteTypeSections`):

* *finite type*: local generators of `M` over an open `W ⊆ X` are local generators of `f_* M`
  over any open `V ⊆ Y` with `f⁻¹ V ⊆ W`, since coefficients in `𝒪_X` lift locally to `𝒪_Y`; off
  the image of `f`, `f_* M` vanishes;
* *relations*: the relations among finitely many sections `s` of `f_* M` over `V` are generated,
  near a point of the image, by lifts of local generators of the relations of `M` among `s` and
  by the vectors `gₗ eⱼ`; off the image, by the standard basis vectors.

References: Stacks Project, Tags 01BV, 01BW, 03DL; EGA 0_I 5.3.13; Grauert–Remmert, *Coherent
analytic sheaves*, 1.5.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{u}}

/-- A presentation of a morphism of locally ringed spaces `f : X ⟶ Y` as a closed immersion cut
out by finitely many global equations: the image of `f` is closed, every section of `𝒪_X` is
locally the image of a section of `𝒪_Y`, and the kernel of `𝒪_Y → f_* 𝒪_X` is locally generated
by finitely many global sections `g₁, …, g_k` of `𝒪_Y`. -/
structure ClosedImmersionPresentation (f : X ⟶ Y) where
  isClosed_range : IsClosed (Set.range f.base)
  exists_c_app_eq : ∀ (W : Opens X) (b : X.presheaf.obj (op W)) (z : X), z ∈ W →
    ∃ (V : Opens Y) (h : (Opens.map f.base).obj V ≤ W), f.base z ∈ V ∧
      ∃ a : Y.presheaf.obj (op V), f.c.app (op V) a = X.presheaf.map (homOfLE h).op b
  /-- The number of equations. -/
  k : ℕ
  /-- The equations. -/
  g : Fin k → Y.presheaf.obj (op ⊤)
  c_app_g : ∀ l, f.c.app (op ⊤) (g l) = 0
  exists_eq_sum : ∀ (V : Opens Y) (a : Y.presheaf.obj (op V)), f.c.app (op V) a = 0 →
    ∀ y ∈ V, ∃ (V' : Opens Y) (h : V' ≤ V), y ∈ V' ∧ ∃ c : Fin k → Y.presheaf.obj (op V'),
      Y.presheaf.map (homOfLE h).op a = ∑ l, c l * Y.presheaf.map (homOfLE le_top).op (g l)

/-! ### Generalities on restrictions -/

section Generalities

private lemma mem_iInf_opens {T : Type*} [TopologicalSpace T] {ι : Type*} [Finite ι]
    {O : ι → Opens T} {y : T} : y ∈ ⨅ i, O i ↔ ∀ i, y ∈ O i := by
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  rfl

private lemma presheaf_map_map (Z : LocallyRingedSpace.{u}) {U V W : (Opens Z)ᵒᵖ} (i : U ⟶ V)
    (j : V ⟶ W) (k : U ⟶ W) (x : Z.presheaf.obj U) :
    Z.presheaf.map j (Z.presheaf.map i x) = Z.presheaf.map k x := by
  rw [← CommRingCat.comp_apply, ← Z.presheaf.map_comp,
    show i ≫ j = k from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]

private lemma presheaf_map_congr (Z : LocallyRingedSpace.{u}) {U V : (Opens Z)ᵒᵖ} (i j : U ⟶ V)
    (x : Z.presheaf.obj U) : Z.presheaf.map i x = Z.presheaf.map j x := by
  rw [show i = j from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]

private lemma c_app_map (f : X ⟶ Y) {V V' : Opens Y} (i : op V ⟶ op V')
    (j : op ((Opens.map f.base).obj V) ⟶ op ((Opens.map f.base).obj V'))
    (a : Y.presheaf.obj (op V)) :
    f.c.app (op V') (Y.presheaf.map i a) = X.presheaf.map j (f.c.app (op V) a) := by
  have h := congrArg (fun φ ↦ φ a) (congrArg CommRingCat.Hom.hom (f.c.naturality i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.trans (X.presheaf_map_congr _ _ _)

private lemma module_map_map {Z : LocallyRingedSpace.{u}} (M : Z.Modules) {U V W : (Opens Z)ᵒᵖ}
    (i : U ⟶ V) (j : V ⟶ W) (k : U ⟶ W) (x : M.val.obj U) :
    M.val.map j (M.val.map i x) = M.val.map k x := by
  rw [← PresheafOfModules.map_comp_apply]
  exact M.val.congr_map_apply (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x

/-- Restricting a linear combination of restrictions. -/
private lemma sum_smul_restrictₛₗ_comp {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (P : PresheafOfModules.{u} R) {I : Type*} [Fintype I] {U V W : C} (s : I → P.obj (op U))
    (g : V ⟶ U) (h : W ⟶ V) (a : I → R.obj (op V)) (t : P.obj (op V))
    (e : ∑ i, a i • P.restrictₛₗ g.op (s i) = t) :
    ∑ i, R.map h.op (a i) • P.restrictₛₗ (h ≫ g).op (s i) = P.restrictₛₗ h.op t := by
  subst e
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smulₛₗ]
  congr 1
  simp only [PresheafOfModules.restrictₛₗ_apply, op_comp, PresheafOfModules.map_comp_apply]
  rfl

/-- Sections of a sheaf of modules over an empty open form a trivial module. -/
private lemma subsingleton_module_of_eq_bot {Z : LocallyRingedSpace.{u}} (M : Z.Modules)
    {U : Opens Z} (hU : U = ⊥) : Subsingleton (M.val.obj (op U)) :=
  TopCat.Sheaf.subsingleton_obj_of_eq_bot M.toAbSheaf hU

/-- Sections of the structure sheaf over an empty open form a trivial ring. -/
private lemma subsingleton_presheaf_of_eq_bot (Z : LocallyRingedSpace.{u}) {U : Opens Z}
    (hU : U = ⊥) :
    Subsingleton (Z.presheaf.obj (op U)) :=
  subsingleton_module_of_eq_bot (SheafOfModules.unit Z.ringCatSheaf) hU

/-- A covering family of the slice site over `U` covers every point of `U`. -/
private lemma exists_mem_of_coversTop_over {T : TopCat.{u}} {U : Opens T} {I : Type*}
    {Uc : I → Over U} (h : ((Opens.grothendieckTopology T).over U).CoversTop Uc) {z : T}
    (hz : z ∈ U) :
    ∃ i, z ∈ (Uc i).left := by
  have h₁ := h (Over.mk (𝟙 U))
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology] at h₁
  obtain ⟨W, ρ, hρ, hzW⟩ := h₁ z hz
  rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff] at hρ
  obtain ⟨i, ⟨φ⟩⟩ := hρ
  exact ⟨i, φ.left.le hzW⟩

private lemma coe_sum_smul_apply {A : Type*} [Ring A] {ι κ : Type*} [Fintype ι]
    (Q : Submodule A (κ → A)) (a : ι → A) (e : ι → Q) (j : κ) :
    ((∑ k, a k • e k : Q) : κ → A) j = ∑ k, a k * (e k : κ → A) j := by
  simp [Finset.sum_apply]

end Generalities

namespace ClosedImmersionPresentation

variable {f : X ⟶ Y} (P : ClosedImmersionPresentation f)

/-- The open complement of the image of `f`. -/
def complOpen : Opens Y := ⟨(Set.range f.base)ᶜ, P.isClosed_range.isOpen_compl⟩

lemma preimage_eq_bot_of_le {V : Opens Y} (h : V ≤ P.complOpen) :
    (Opens.map f.base).obj V = ⊥ := by
  ext x
  simp only [Opens.map_coe, Set.mem_preimage, SetLike.mem_coe, Opens.coe_bot,
    Set.mem_empty_iff_false, iff_false]
  exact fun hx ↦ h hx ⟨x, rfl⟩

include P in
/-- Lifting finitely many sections of `𝒪_X` near a point, inside a given neighbourhood `V₀`. -/
theorem exists_c_app_eq_family {ι : Type*} [Finite ι] (W : Opens X)
    (b : ι → X.presheaf.obj (op W)) (z : X) (hz : z ∈ W) (V₀ : Opens Y) (hV₀ : f.base z ∈ V₀) :
    ∃ (V : Opens Y) (_ : V ≤ V₀) (h : (Opens.map f.base).obj V ≤ W), f.base z ∈ V ∧
      ∃ a : ι → Y.presheaf.obj (op V),
        ∀ i, f.c.app (op V) (a i) = X.presheaf.map (homOfLE h).op (b i) := by
  choose V hV hzV a ha using fun i ↦ P.exists_c_app_eq W (b i) z hz
  obtain ⟨V₁, hV₁, hzV₁, -⟩ := P.exists_c_app_eq W 1 z hz
  let V' : Opens Y := V₀ ⊓ (V₁ ⊓ ⨅ i, V i)
  have hle : ∀ i, V' ≤ V i := fun i ↦ inf_le_right.trans (inf_le_right.trans (iInf_le _ i))
  have hW : (Opens.map f.base).obj V' ≤ W :=
    ((Opens.map f.base).monotone (inf_le_right.trans inf_le_left)).trans hV₁
  refine ⟨V', inf_le_left, hW, ⟨hV₀, hzV₁, mem_iInf_opens.mpr hzV⟩,
    fun i ↦ Y.presheaf.map (homOfLE (hle i)).op (a i), fun i ↦ ?_⟩
  rw [c_app_map f _ ((Opens.map f.base).map (homOfLE (hle i))).op, ha, presheaf_map_map]

/-- The kernel of `𝒪_Y → f_* 𝒪_X` is generated by the equations, for finitely many sections at
once. -/
theorem exists_eq_sum_family {ι : Type*} [Finite ι] {V : Opens Y}
    (d : ι → Y.presheaf.obj (op V)) (hd : ∀ j, f.c.app (op V) (d j) = 0) (y : Y) (hy : y ∈ V) :
    ∃ (V' : Opens Y) (h : V' ≤ V), y ∈ V' ∧ ∃ c : ι → Fin P.k → Y.presheaf.obj (op V'),
      ∀ j, Y.presheaf.map (homOfLE h).op (d j) =
        ∑ l, c j l * Y.presheaf.map (homOfLE le_top).op (P.g l) := by
  choose V' h hyV' c hc using fun j ↦ P.exists_eq_sum V (d j) (hd j) y hy
  let V'' : Opens Y := V ⊓ ⨅ j, V' j
  have hle : ∀ j, V'' ≤ V' j := fun j ↦ inf_le_right.trans (iInf_le _ j)
  refine ⟨V'', inf_le_left, ⟨hy, mem_iInf_opens.mpr hyV'⟩,
    fun j l ↦ Y.presheaf.map (homOfLE (hle j)).op (c j l), fun j ↦ ?_⟩
  rw [← Y.presheaf_map_map (homOfLE (h j)).op (homOfLE (hle j)).op, hc, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, presheaf_map_map]

/-! ### Finite type -/

variable (M : X.Modules)

include P in
/-- **The direct image of a module of finite type is of finite type** (sectionwise form,
Stacks 03DL): local generators of `M` over `W` generate `f_* M` over every `V` with
`f⁻¹ V ⊆ W`, and `f_* M` vanishes off the image of `f`. -/
theorem isFiniteTypeSections_pushforward
    (hM : Stacks.SheafOfModules.IsFiniteTypeSections (Opens.grothendieckTopology X) M.val) :
    Stacks.SheafOfModules.IsFiniteTypeSections (Opens.grothendieckTopology Y)
      ((Modules.pushforward f).obj M).val := by
  obtain ⟨I, U, hU, hgen⟩ := hM.exists_generators
  choose n s hs using hgen
  rw [Opens.coversTop_iff] at hU
  let ι := Option (Σ i : I, {V : Opens Y // (Opens.map f.base).obj V ≤ U i})
  let Vc : ι → Opens Y := fun o ↦ o.elim P.complOpen fun p ↦ p.2.1
  refine ⟨⟨ι, Vc, ?_, fun o ↦ ?_⟩⟩
  · rw [Opens.coversTop_iff]
    refine eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ?_
    by_cases hy : y ∈ Set.range f.base
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨i, hi⟩ := hU.exists_mem z
      obtain ⟨V, h, hzV, -⟩ := P.exists_c_app_eq (U i) 1 z hi
      exact ⟨some ⟨i, V, h⟩, hzV⟩
    · exact ⟨none, hy⟩
  · cases o with
    | none =>
      refine ⟨0, Fin.elim0, fun V g t ↦ ⟨⊤, (Opens.grothendieckTopology Y).top_mem V,
        fun W h _ ↦ ⟨Fin.elim0, ?_⟩⟩⟩
      have := subsingleton_module_of_eq_bot M
        (P.preimage_eq_bot_of_le ((leOfHom h).trans (leOfHom g)))
      exact @Subsingleton.elim _ this _ _
    | some p =>
      obtain ⟨i, V₀, hV₀⟩ := p
      let N := (Modules.pushforward f).obj M
      let s' : Fin (n i) → N.val.obj (op V₀) := fun j ↦ M.val.map (homOfLE hV₀).op (s i j)
      refine ⟨n i, s', fun V g t ↦ ?_⟩
      let S₀ : Sieve V :=
        { arrows := fun W h ↦ ∃ a : Fin (n i) → Y.ringCatSheaf.obj.obj (op W),
            ∑ j, a j • N.val.restrictₛₗ (h ≫ g).op (s' j) = N.val.restrictₛₗ h.op t
          downward_closed := by
            rintro W W' h ⟨a, ha⟩ h'
            refine ⟨fun j ↦ Y.ringCatSheaf.obj.map h'.op (a j), ?_⟩
            refine (sum_smul_restrictₛₗ_comp N.val s' (h ≫ g) h' a _ ha).trans ?_
            exact (PresheafOfModules.map_comp_apply _ _ _ _).symm }
      refine ⟨S₀, ?_, fun W h hS ↦ hS⟩
      rw [Opens.mem_grothendieckTopology]
      intro y hy
      by_cases hyr : y ∈ Set.range f.base
      · obtain ⟨z, rfl⟩ := hyr
        obtain ⟨SX, hSX, hgenX⟩ :=
          hs i ((Opens.map f.base).obj V) ((Opens.map f.base).map g ≫ homOfLE hV₀) t
        rw [Opens.mem_grothendieckTopology] at hSX
        obtain ⟨W', ρ, hρ, hzW'⟩ := hSX z hy
        obtain ⟨b, hb⟩ := hgenX W' ρ hρ
        obtain ⟨W, hWV, hW, hzW, a, ha⟩ := P.exists_c_app_eq_family W' b z hzW' V hy
        refine ⟨W, homOfLE hWV, ⟨a, ?_⟩, hzW⟩
        have e := sum_smul_restrictₛₗ_comp M.val (s i)
          (ρ ≫ (Opens.map f.base).map g ≫ homOfLE hV₀) (homOfLE hW) b _ hb
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (e.trans ?_)
        · change (show X.ringCatSheaf.obj.obj (op ((Opens.map f.base).obj W)) from
            f.c.app (op W) (a j)) • (show M.val.obj (op ((Opens.map f.base).obj W)) from
              M.val.map ((Opens.map f.base).map (homOfLE hWV ≫ g)).op
                (M.val.map (homOfLE hV₀).op (s i j))) = _
          erw [ha j]
          congr 1
          exact module_map_map M _ _ _ _
        · exact module_map_map M _ _ _ _
      · refine ⟨V ⊓ P.complOpen, homOfLE inf_le_left, ⟨0, ?_⟩, ⟨hy, hyr⟩⟩
        have := subsingleton_module_of_eq_bot M
          (P.preimage_eq_bot_of_le (V := V ⊓ P.complOpen) inf_le_right)
        exact @Subsingleton.elim _ this _ _

/-! ### Relations -/

open Stacks.SheafOfModules in
include P in
/-- Off the image of `f`, the relations among finitely many sections of `f_* M` are generated by
the standard basis vectors. -/
lemma exists_generatesLocally_relations_of_le_complOpen {V₀ : Opens Y} {n : ℕ}
    (s : Fin n → ((Modules.pushforward f).obj M).val.obj (op V₀)) (Vc : Over V₀)
    (hVc : Vc.left ≤ P.complOpen) :
    ∃ (q : ℕ) (e : Fin q → (relationsPresheaf ((Modules.pushforward f).obj M).val s).obj (op Vc)),
      GeneratesLocally ((Opens.grothendieckTopology Y).over V₀)
        (relationsPresheaf ((Modules.pushforward f).obj M).val s) e := by
  classical
  refine ⟨n, fun j ↦ ⟨Pi.single j 1, LinearMap.mem_ker.mpr (@Subsingleton.elim _
    (subsingleton_module_of_eq_bot M (P.preimage_eq_bot_of_le hVc)) _ _)⟩, ?_⟩
  intro V φ t
  refine ⟨⊤, ((Opens.grothendieckTopology Y).over V₀).top_mem V, fun W ψ _ ↦
    ⟨fun j ↦ ((relationsPresheaf ((Modules.pushforward f).obj M).val s).restrictₛₗ ψ.op t).1 j,
      Subtype.ext (funext fun j' ↦ ?_)⟩⟩
  refine (coe_sum_smul_apply _ _ _ j').trans ?_
  rw [Finset.sum_eq_single j' (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j') h)]
  · change _ * (Y.ringCatSheaf.obj.map (ψ ≫ φ).left.op
      (Pi.single (M := fun _ ↦ Y.ringCatSheaf.obj.obj (op Vc.left)) j' 1 j')) = _
    rw [Pi.single_eq_same, map_one, mul_one]
  · change _ * (Y.ringCatSheaf.obj.map (ψ ≫ φ).left.op
      (Pi.single (M := fun _ ↦ Y.ringCatSheaf.obj.obj (op Vc.left)) j 1 j')) = 0
    rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero, mul_zero]

open Stacks.SheafOfModules in
include P in
/-- Near a point of the image of `f`, the relations among finitely many sections `s` of `f_* M`
are generated by lifts `R` of local generators `r` of the relations of `M` among `s` and by the
vectors `gₗ eⱼ`. -/
lemma exists_generatesLocally_relations_of_lift {V₀ : Opens Y} {n : ℕ}
    (s : Fin n → ((Modules.pushforward f).obj M).val.obj (op V₀))
    (Uc : Over ((Opens.map f.base).obj V₀)) {m : ℕ}
    (r : Fin m → (relationsPresheaf M.val
      (show Fin n → M.val.obj (op ((Opens.map f.base).obj V₀)) from s)).obj (op Uc))
    (hr : GeneratesLocally ((Opens.grothendieckTopology X).over _)
      (relationsPresheaf M.val (show Fin n → M.val.obj (op ((Opens.map f.base).obj V₀)) from s))
      r)
    (Vc : Over V₀) (hVc : (Opens.map f.base).obj Vc.left ≤ Uc.left)
    (R : Fin m × Fin n → Y.presheaf.obj (op Vc.left))
    (hR : ∀ kj, f.c.app (op Vc.left) (R kj) =
      X.presheaf.map (homOfLE hVc).op ((r kj.1).1 kj.2)) :
    ∃ (q : ℕ) (e : Fin q → (relationsPresheaf ((Modules.pushforward f).obj M).val s).obj (op Vc)),
      GeneratesLocally ((Opens.grothendieckTopology Y).over V₀)
        (relationsPresheaf ((Modules.pushforward f).obj M).val s) e := by
  classical
  let sX : Fin n → M.val.obj (op ((Opens.map f.base).obj V₀)) := s
  let G : Fin P.k → Y.presheaf.obj (op Vc.left) := fun l ↦
    Y.presheaf.map (homOfLE le_top).op (P.g l)
  have hG : ∀ l, f.c.app (op Vc.left) (G l) = 0 := fun l ↦ by
    rw [c_app_map f _ ((Opens.map f.base).map (homOfLE le_top)).op, P.c_app_g, map_zero]
  let ι' := Fin m ⊕ (Fin P.k × Fin n)
  let gv : ι' → Fin n → Y.presheaf.obj (op Vc.left) :=
    Sum.elim (fun k j ↦ R (k, j)) (fun lj ↦ Pi.single lj.2 (G lj.1))
  have key : ∀ g, ∑ j, (show Y.ringCatSheaf.obj.obj (op Vc.left) from gv g j) •
      ((Modules.pushforward f).obj M).val.restrictₛₗ Vc.hom.op (s j) = 0 := by
    intro g
    cases g with
    | inl k =>
      have h0 := (r k).2
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at h0
      have h1 := sum_smul_restrictₛₗ_comp M.val sX Uc.hom (homOfLE hVc) _ _ h0
      rw [map_zero] at h1
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
      change (show X.ringCatSheaf.obj.obj (op ((Opens.map f.base).obj Vc.left)) from
        f.c.app (op Vc.left) (R (k, j))) • (show M.val.obj (op ((Opens.map f.base).obj Vc.left))
          from M.val.map ((Opens.map f.base).map Vc.hom).op (sX j)) = _
      erw [hR (k, j)]
      rfl
    | inr lj =>
      rw [Finset.sum_eq_single lj.2 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · change (show X.ringCatSheaf.obj.obj (op ((Opens.map f.base).obj Vc.left)) from
          f.c.app (op Vc.left) (Pi.single (M := fun _ : Fin n ↦ Y.presheaf.obj (op Vc.left))
            lj.2 (G lj.1) lj.2)) •
            (show M.val.obj (op ((Opens.map f.base).obj Vc.left))
              from M.val.map ((Opens.map f.base).map Vc.hom).op (sX lj.2)) = 0
        rw [Pi.single_eq_same, hG]
        exact zero_smul _ _
      · change (show X.ringCatSheaf.obj.obj (op ((Opens.map f.base).obj Vc.left)) from
          f.c.app (op Vc.left) (Pi.single (M := fun _ : Fin n ↦ Y.presheaf.obj (op Vc.left))
            lj.2 (G lj.1) j)) •
            (show M.val.obj (op ((Opens.map f.base).obj Vc.left))
              from M.val.map ((Opens.map f.base).map Vc.hom).op (sX j)) = 0
        rw [Pi.single_eq_of_ne hj, map_zero]
        exact zero_smul _ _
  let gens : ι' → (relationsPresheaf ((Modules.pushforward f).obj M).val s).obj (op Vc) :=
    fun g ↦ ⟨gv g, LinearMap.mem_ker.mpr ((Fintype.linearCombination_apply _ _ _).trans (key g))⟩
  suffices hgen : GeneratesLocally ((Opens.grothendieckTopology Y).over V₀)
      (relationsPresheaf ((Modules.pushforward f).obj M).val s) gens from
    ⟨Fintype.card ι', gens ∘ (Fintype.equivFin ι').symm,
      generatesLocally_comp_equiv _ _ hgen⟩
  intro V φ t
  let tv : Fin n → Y.presheaf.obj (op V.left) := fun j ↦ t.1 j
  let S₀ : Sieve V.left :=
    { arrows := fun O ρ ↦ ∃ a : ι' → Y.presheaf.obj (op O), ∀ j,
        Y.presheaf.map ρ.op (tv j) = ∑ g, a g * Y.presheaf.map (ρ ≫ φ.left).op (gv g j)
      downward_closed := by
        rintro O O' ρ ⟨a, ha⟩ ρ'
        refine ⟨fun g ↦ Y.presheaf.map ρ'.op (a g), fun j ↦ ?_⟩
        rw [op_comp, Functor.map_comp, CommRingCat.comp_apply, ha j, map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [map_mul, presheaf_map_map] }
  refine ⟨(Sieve.overEquiv V).symm S₀,
    GrothendieckTopology.overEquiv_symm_mem_over _ V S₀ ?_, fun W ψ hψ ↦ ?_⟩
  swap
  · obtain ⟨a, ha⟩ := hψ
    refine ⟨a, Subtype.ext (funext fun j ↦ ?_)⟩
    exact (coe_sum_smul_apply _ a _ j).trans
      ((Finset.sum_congr rfl fun g _ ↦ rfl).trans (ha j).symm)
  rw [Opens.mem_grothendieckTopology]
  intro y hy
  -- Step A: modulo lifts of the relations `r`, `t` lies in the kernel of `𝒪_Y → f_* 𝒪_X`
  obtain ⟨O₁, h₁, hyO₁, B, hB⟩ : ∃ (O₁ : Opens Y) (h₁ : O₁ ≤ V.left), y ∈ O₁ ∧
      ∃ B : Fin m → Y.presheaf.obj (op O₁), ∀ j, f.c.app (op O₁)
        (Y.presheaf.map (homOfLE h₁).op (tv j) -
          ∑ k, B k * Y.presheaf.map (homOfLE (h₁.trans φ.left.le)).op (R (k, j))) = 0 := by
    by_cases hyr : y ∈ Set.range f.base
    · obtain ⟨w, rfl⟩ := hyr
      let Vx : Over ((Opens.map f.base).obj V₀) := Over.mk ((Opens.map f.base).map V.hom)
      let τ : (relationsPresheaf M.val sX).obj (op Vx) :=
        ⟨fun j ↦ f.c.app (op V.left) (tv j), LinearMap.mem_ker.mpr
          ((Fintype.linearCombination_apply _ _ _).trans
            ((Fintype.linearCombination_apply _ _ _).symm.trans (LinearMap.mem_ker.mp t.2)))⟩
      let φX : Vx ⟶ Uc := Over.homMk
        (homOfLE (((Opens.map f.base).monotone φ.left.le).trans hVc)) (Subsingleton.elim _ _)
      obtain ⟨SX, hSX, hSXgen⟩ := hr Vx φX τ
      rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology] at hSX
      obtain ⟨W', ρ', hρ', hwW'⟩ := hSX w hy
      rw [Sieve.overEquiv_iff] at hρ'
      obtain ⟨b, hb⟩ := hSXgen _ _ hρ'
      let b' : Fin m → X.presheaf.obj (op W') := fun k ↦ b k
      have hbj : ∀ j, ∑ k, b' k * X.presheaf.map (ρ' ≫ φX.left).op ((r k).1 j) =
          X.presheaf.map ρ'.op (f.c.app (op V.left) (tv j)) := fun j ↦
        (coe_sum_smul_apply _ b _ j).symm.trans (congrArg (fun x ↦ (x.1 : Fin n → _) j) hb)
      obtain ⟨O₁, hO₁V, hO₁W', hyO₁, B, hB⟩ :=
        P.exists_c_app_eq_family W' b' w hwW' V.left hy
      refine ⟨O₁, hO₁V, hyO₁, B, fun j ↦ ?_⟩
      rw [map_sub, map_sum, sub_eq_zero,
        c_app_map f _ ((Opens.map f.base).map (homOfLE hO₁V)).op,
        (X.presheaf_map_map ρ'.op (homOfLE hO₁W').op
          ((Opens.map f.base).map (homOfLE hO₁V)).op _).symm, ← hbj j, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, hB k,
        c_app_map f _ ((Opens.map f.base).map (homOfLE (hO₁V.trans φ.left.le))).op, hR (k, j)]
      congr 1
      exact (X.presheaf_map_map _ _ (homOfLE ((hO₁W'.trans (leOfHom ρ')).trans
        ((Opens.map f.base).monotone φ.left.le |>.trans hVc))).op _).trans
        (X.presheaf_map_map _ _ _ _).symm
    · refine ⟨V.left ⊓ P.complOpen, inf_le_left, ⟨hy, hyr⟩, 0, fun j ↦ ?_⟩
      exact @Subsingleton.elim _ (X.subsingleton_presheaf_of_eq_bot
        (P.preimage_eq_bot_of_le (V := V.left ⊓ P.complOpen) inf_le_right)) _ _
  -- Step B: the kernel of `𝒪_Y → f_* 𝒪_X` is generated by the equations
  obtain ⟨O₂, h₂, hyO₂, c, hc⟩ := P.exists_eq_sum_family _ hB y hyO₁
  refine ⟨O₂, homOfLE (h₂.trans h₁), ⟨Sum.elim (fun k ↦ Y.presheaf.map (homOfLE h₂).op (B k))
    (fun lj ↦ c lj.2 lj.1), fun j ↦ ?_⟩, hyO₂⟩
  have hcj := hc j
  rw [map_sub, sub_eq_iff_eq_add', map_sum] at hcj
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, presheaf_map_map Y _ _ _ (tv j) |>.symm, hcj]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, presheaf_map_map]
    rfl
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single j (fun j' _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · change _ = c j l * Y.presheaf.map _
        (Pi.single (M := fun _ : Fin n ↦ Y.presheaf.obj (op Vc.left)) j (G l) j)
      rw [Pi.single_eq_same, presheaf_map_map]
    · change c j' l * Y.presheaf.map _
        (Pi.single (M := fun _ : Fin n ↦ Y.presheaf.obj (op Vc.left)) j' (G l) j) = 0
      rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero, mul_zero]

open Stacks.SheafOfModules in
include P in
/-- **The relations among finitely many sections of `f_* M` are of finite type** (sectionwise
form, Stacks 03DL (10)), when those of `M` are. -/
theorem isFiniteTypeSections_relationsPresheaf_pushforward
    (hM : ∀ (U : Opens X) (n : ℕ) (s : Fin n → M.val.obj (op U)),
      IsFiniteTypeSections ((Opens.grothendieckTopology X).over U) (relationsPresheaf M.val s))
    (V₀ : Opens Y) (n : ℕ) (s : Fin n → ((Modules.pushforward f).obj M).val.obj (op V₀)) :
    IsFiniteTypeSections ((Opens.grothendieckTopology Y).over V₀)
      (relationsPresheaf ((Modules.pushforward f).obj M).val s) := by
  classical
  let sX : Fin n → M.val.obj (op ((Opens.map f.base).obj V₀)) := s
  obtain ⟨I, Uc, hUc, hgen⟩ := (hM _ n sX).exists_generators
  choose m r hr using hgen
  choose Vl hVl₀ hVl hzVl R hR using fun (i : I) (z : (Uc i).left) ↦
    P.exists_c_app_eq_family (Uc i).left
      (fun kj : Fin (m i) × Fin n ↦ (show X.presheaf.obj (op (Uc i).left) from (r i kj.1).1 kj.2))
      z.1 z.2 V₀ ((Uc i).hom.le z.2)
  let ι := Option (Σ i : I, (Uc i).left)
  let Vobj : ι → Over V₀ := fun o ↦
    o.elim (Over.mk (homOfLE (inf_le_left : V₀ ⊓ P.complOpen ≤ V₀)))
      fun p ↦ Over.mk (homOfLE (hVl₀ p.1 p.2))
  refine ⟨⟨ι, Vobj, ?_, fun o ↦ ?_⟩⟩
  · intro V
    rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology]
    intro y hy
    have hyV₀ : y ∈ V₀ := V.hom.le hy
    obtain ⟨o, ho⟩ : ∃ o, y ∈ (Vobj o).left := by
      by_cases hyr : y ∈ Set.range f.base
      · obtain ⟨z, rfl⟩ := hyr
        obtain ⟨i, hi⟩ := exists_mem_of_coversTop_over hUc (z := z) hyV₀
        exact ⟨some ⟨i, ⟨z, hi⟩⟩, hzVl i ⟨z, hi⟩⟩
      · exact ⟨none, ⟨hyV₀, hyr⟩⟩
    refine ⟨V.left ⊓ (Vobj o).left, homOfLE inf_le_left, ?_, ⟨hy, ho⟩⟩
    rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
    exact ⟨o, ⟨Over.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _)⟩⟩
  · cases o with
    | none => exact P.exists_generatesLocally_relations_of_le_complOpen M s _ inf_le_right
    | some p =>
      exact P.exists_generatesLocally_relations_of_lift M s (Uc p.1) (r p.1) (hr p.1) _
        (hVl p.1 p.2) (R p.1 p.2) (hR p.1 p.2)

include P in
/-- **Direct images of coherent modules along closed immersions cut out by finitely many
equations are coherent** (coherence on the site, Stacks 01BV; EGA 0_I 5.3.13): if `M` is a
coherent `𝒪_X`-module, so is the `𝒪_Y`-module `f_* M`. -/
theorem isCoherent_pushforward (hM : Stacks.SheafOfModules.Site.IsCoherent.{u, u, u} M) :
    Stacks.SheafOfModules.Site.IsCoherent.{u, u, u} ((Modules.pushforward f).obj M) := by
  have h := (Stacks.SheafOfModules.Site.isCoherent_iff_isFiniteTypeSections (C := Opens X)
    (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (M := M)).mp hM
  exact Stacks.SheafOfModules.Site.isCoherent_of_isFiniteTypeSections (C := Opens Y)
    (J := Opens.grothendieckTopology Y) (R := Y.ringCatSheaf)
    (M := (Modules.pushforward f).obj M) (P.isFiniteTypeSections_pushforward M h.1)
    (P.isFiniteTypeSections_relationsPresheaf_pushforward M h.2)

include P in
/-- **Direct images of coherent modules along closed immersions cut out by finitely many
equations are of finite presentation** (Stacks 01BW (1): coherent modules are of finite
presentation). -/
theorem isFinitePresentation_pushforward
    (hM : Stacks.SheafOfModules.Site.IsCoherent.{u, u, u} M) :
    ((Modules.pushforward f).obj M).IsFinitePresentation := by
  have h := P.isCoherent_pushforward M hM
  have : _root_.SheafOfModules.IsCoherent ((Modules.pushforward f).obj M) :=
    ⟨h.isFiniteType, h.kernel_isFiniteType⟩
  exact isFinitePresentation_of_isCoherent _

include P in
/-- `isFinitePresentation_pushforward` for a module which is coherent in the sense of
`Stacks.SheafOfModules.IsCoherent` (for instance a finitely presented module over a coherent
structure sheaf, Stacks 01BZ). -/
theorem isFinitePresentation_pushforward_of_isCoherent
    (hM : Stacks.SheafOfModules.IsCoherent M) :
    ((Modules.pushforward f).obj M).IsFinitePresentation :=
  P.isFinitePresentation_pushforward M
    (Stacks.SheafOfModules.Site.IsCoherent.mk.{u, u, u} (C := Opens X)
      (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (M := M) hM.isFiniteType
      hM.kernel_isFiniteType)

end ClosedImmersionPresentation

end AlgebraicGeometry.LocallyRingedSpace
