/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHom

/-!
# Twisting `𝒪_X`-modules by a line cocycle on a locally ringed space

This is the locally ringed space version of `Scheme.LineBundle.twist`
(`SGA.Foundations.Cohomology.Twist`), needed for Serre's twists `𝓜(d)` of analytic sheaves on
`X^an`. A line cocycle `𝓛` on a locally ringed space `X` is an open cover `(Uᵢ)` of `X` with
transition units `gᵢⱼ ∈ 𝒪_X(Uᵢ ∩ Uⱼ)ˣ` satisfying the cocycle condition. For an `𝒪_X`-module `M`
and `n : ℤ`, the sections of the twist `M ⊗ 𝓛^{⊗n}` over an open `V` are the families
`sᵢ ∈ M(V ∩ Uᵢ)` with `sᵢ = gᵢⱼⁿ sⱼ` on `V ∩ Uᵢ ∩ Uⱼ` (EGA 0_I 5.4; Hartshorne II.5).

* `LocallyRingedSpace.LineCocycle`, `LineCocycle.trans` (the powers `gᵢⱼⁿ`, `n : ℤ`);
* `LineCocycle.twist 𝓛 M n : X.Modules`;
* `LineCocycle.twistEquiv`: on an open `V ⊆ Uₖ`, sections of the twist over `V` are sections of
  `M` over `V` (local triviality).

Functoriality, `𝓛^{⊗a} ⊗ 𝓛^{⊗b} ≅ 𝓛^{⊗(a+b)}` and stalks are in
`SGA.Foundations.Analytic.ModulesTwistFunctor`, finite presentation in
`SGA.Foundations.Analytic.ModulesTwistFinitePresentation`.

## Implementation notes

Opens are taken in `Opens X.carrier`, the type indexing `X.presheaf`, rather than `Opens X`
(which goes through the irreducible `LocallyRingedSpace.toTopCat`): with `Opens X`, terms such as
`X.presheaf.map (homOfLE h).op r • m` fail to find their `SMul` instance. The two types are
definitionally equal, so opens of type `Opens X` can be passed to every declaration here. The simp
lemma `PresheafOfModules.presheaf_obj_coe` is disabled in this file, since it rewrites the types of
sections of `M.presheaf` (which unfolds to `M.val.presheaf`) and blocks `map_zero`, `smul_zero`.
-/

set_option backward.isDefEq.respectTransparency false

-- `M.presheaf.obj U` is reducible to `M.val.presheaf.obj U`; this simp lemma would rewrite the
-- types of sections and break `map_zero`, `smul_zero`, … (mathlib's `Scheme.Modules.presheaf` is
-- irreducible instead).
attribute [-simp] PresheafOfModules.presheaf_obj_coe

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

/-- A line cocycle on a locally ringed space `X`: an open cover `(Uᵢ)` of `X` with transition
units `gᵢⱼ ∈ 𝒪_X(Uᵢ ∩ Uⱼ)ˣ` satisfying the cocycle condition `gᵢⱼ gⱼₖ = gᵢₖ` (EGA 0_I 5.4.7).
This is the locally ringed space version of `Scheme.LineBundle`. -/
structure LineCocycle (X : LocallyRingedSpace.{u}) where
  /-- The index type of the trivializing cover. -/
  ι : Type u
  /-- The trivializing open cover. -/
  U : ι → Opens X.carrier
  iSup_eq_top : ⨆ i, U i = ⊤
  /-- The transition functions. -/
  g : ∀ i j, (X.presheaf.obj (op (U i ⊓ U j)))ˣ
  cocycle : ∀ i j k,
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j)).op (g i j) *
      X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        U i ⊓ U j ⊓ U k ≤ U j ⊓ U k)).op (g j k) =
      X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        U i ⊓ U j ⊓ U k ≤ U i ⊓ U k)).op (g i k)

/-! ### Restriction lemmas -/

namespace TwistAux

variable {X : LocallyRingedSpace.{u}}

lemma presheaf_map_map {V₁ V₂ V₃ : Opens X.carrier} (h₁ : V₂ ≤ V₁) (h₂ : V₃ ≤ V₂)
    (r : X.presheaf.obj (op V₁)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op r) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op r := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

@[simp]
lemma presheaf_map_self {V : Opens X.carrier} (h : V ≤ V) (a : X.presheaf.obj (op V)) :
    X.presheaf.map (homOfLE h).op a = a := by
  rw [show homOfLE h = 𝟙 V from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id,
    CommRingCat.id_apply]

@[simp]
lemma modules_map_smul (M : X.Modules) {V W : Opens X.carrier} (i : W ⟶ V)
    (r : X.presheaf.obj (op V)) (m : M.presheaf.obj (op V)) :
    M.presheaf.map i.op (r • m) = X.presheaf.map i.op r • M.presheaf.map i.op m :=
  M.val.map_smul _ _ _

lemma presheaf_map_injective_of_eq {V W : Opens X.carrier} (h : W = V) :
    Function.Injective (X.presheaf.map (homOfLE h.le).op) := by
  intro a b hab
  have := congrArg (X.presheaf.map (homOfLE h.ge).op) hab
  rwa [presheaf_map_map, presheaf_map_map, presheaf_map_self, presheaf_map_self] at this

lemma modules_map_self (M : X.Modules) {V : Opens X.carrier} (h : V ≤ V)
    (a : M.presheaf.obj (op V)) :
    M.presheaf.map (homOfLE h).op a = a := by
  rw [show homOfLE h = 𝟙 V from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  rfl

lemma modules_map_injective_of_eq (M : X.Modules) {V W : Opens X.carrier} (h : W = V) :
    Function.Injective (M.presheaf.map (homOfLE h.le).op) :=
  Modules.presheaf_map_injective_of_eq M _ h

lemma hom_app_presheaf_map {M N : X.Modules} (φ : M ⟶ N) {U V : Opens X.carrier}
    (i : U ⟶ V) (x : M.presheaf.obj (op V)) :
    φ.val.app (op U) (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.val.app (op V) x) :=
  PresheafOfModules.naturality_apply φ.val i.op x

lemma hom_app_smul {M N : X.Modules} (φ : M ⟶ N) (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (x : M.presheaf.obj (op U)) :
    φ.val.app (op U) (r • x) = r • φ.val.app (op U) x :=
  (φ.val.app (op U)).hom.map_smul r x

/-- Restriction of units of sections of the structure sheaf. -/
noncomputable def unitsRes {V W : Opens X.carrier} (h : W ≤ V) :
    (X.presheaf.obj (op V))ˣ →* (X.presheaf.obj (op W))ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom

@[simp]
lemma coe_unitsRes {V W : Opens X.carrier} (h : W ≤ V) (u : (X.presheaf.obj (op V))ˣ) :
    (unitsRes h u : X.presheaf.obj (op W)) = X.presheaf.map (homOfLE h).op u :=
  rfl

end TwistAux

open TwistAux

namespace LineCocycle

variable {X : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) (n : ℤ)

/-! ### Powers of the transition functions -/

/-- The transition function `gᵢⱼⁿ ∈ 𝒪_X(Uᵢ ∩ Uⱼ)` of `𝓛^{⊗n}`. -/
noncomputable def trans (i j : 𝓛.ι) : X.presheaf.obj (op (𝓛.U i ⊓ 𝓛.U j)) :=
  ((𝓛.g i j ^ n : (X.presheaf.obj (op (𝓛.U i ⊓ 𝓛.U j)))ˣ) :
    X.presheaf.obj (op (𝓛.U i ⊓ 𝓛.U j)))

/-- The cocycle condition for the units `gᵢⱼ`, restricted to any `W ⊆ Uᵢ ∩ Uⱼ ∩ Uₖ`. -/
lemma unitsRes_cocycle (i j k : 𝓛.ι) {W : Opens X.carrier} (hW : W ≤ 𝓛.U i ⊓ 𝓛.U j ⊓ 𝓛.U k) :
    unitsRes (hW.trans (inf_le_left)) (𝓛.g i j) *
        unitsRes (hW.trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right)) (𝓛.g j k) =
      unitsRes (hW.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right)) (𝓛.g i k) := by
  ext
  have := congrArg (X.presheaf.map (homOfLE hW).op) (𝓛.cocycle i j k)
  simp only [map_mul, presheaf_map_map] at this
  simpa only [Units.val_mul, coe_unitsRes] using this

lemma g_self (k : 𝓛.ι) : 𝓛.g k k = 1 := by
  have h := 𝓛.unitsRes_cocycle k k k (W := 𝓛.U k ⊓ 𝓛.U k ⊓ 𝓛.U k) le_rfl
  have h' : unitsRes (le_rfl.trans inf_le_left : 𝓛.U k ⊓ 𝓛.U k ⊓ 𝓛.U k ≤ 𝓛.U k ⊓ 𝓛.U k)
      (𝓛.g k k) = 1 := by
    simpa using h
  ext
  apply presheaf_map_injective_of_eq
    (show 𝓛.U k ⊓ 𝓛.U k ⊓ 𝓛.U k = 𝓛.U k ⊓ 𝓛.U k by simp)
  simpa using congrArg Units.val h'

lemma trans_self (k : 𝓛.ι) : 𝓛.trans n k k = 1 := by
  simp [trans, g_self]

/-- The cocycle condition for the transition functions `gᵢⱼⁿ` of `𝓛^{⊗n}`. -/
lemma trans_cocycle (i j k : 𝓛.ι) {W : Opens X.carrier} (hW : W ≤ 𝓛.U i ⊓ 𝓛.U j ⊓ 𝓛.U k) :
    X.presheaf.map (homOfLE (hW.trans inf_le_left)).op (𝓛.trans n i j) *
        X.presheaf.map (homOfLE (hW.trans (le_inf (inf_le_left.trans inf_le_right)
          inf_le_right))).op (𝓛.trans n j k) =
      X.presheaf.map (homOfLE (hW.trans (le_inf (inf_le_left.trans inf_le_left)
        inf_le_right))).op (𝓛.trans n i k) := by
  simp only [trans, ← coe_unitsRes, map_zpow, ← Units.val_mul, ← mul_zpow,
    𝓛.unitsRes_cocycle i j k hW]

lemma trans_add (a b : ℤ) (i j : 𝓛.ι) :
    𝓛.trans (a + b) i j = 𝓛.trans a i j * 𝓛.trans b i j := by
  simp [trans, zpow_add]

lemma trans_zero (i j : 𝓛.ι) : 𝓛.trans 0 i j = 1 := by
  simp [trans]

/-! ### Sections of the twist -/

variable (M : X.Modules)

/-- The condition defining sections of `M ⊗ 𝓛^{⊗n}` over `V`. -/
def IsTwistSection (V : Opens X.carrier) (s : ∀ i, M.presheaf.obj (op (V ⊓ 𝓛.U i))) : Prop :=
  ∀ i j, M.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
      V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ V ⊓ 𝓛.U i)).op (s i) =
    X.presheaf.map (homOfLE (inf_le_right : V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ 𝓛.U i ⊓ 𝓛.U j)).op
        (𝓛.trans n i j) •
      M.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
        V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ V ⊓ 𝓛.U j)).op (s j)

/-- The group of sections of `M ⊗ 𝓛^{⊗n}` over `V`. -/
def twistAddSubgroup (V : Opens X.carrier) :
    AddSubgroup (∀ i, M.presheaf.obj (op (V ⊓ 𝓛.U i))) where
  carrier := {s | 𝓛.IsTwistSection n M V s}
  add_mem' {s t} hs ht i j := by
    simp only [Pi.add_apply, map_add, hs i j, ht i j, smul_add]
  zero_mem' i j := by simp
  neg_mem' {s} hs i j := by simp [hs i j]

section Module

variable (V : Opens X.carrier)

/-- `𝒪_X(V)` acts on sections of `M ⊗ 𝓛^{⊗n}` over `V`. -/
noncomputable instance : SMul (X.presheaf.obj (op V)) (𝓛.twistAddSubgroup n M V) where
  smul r s := ⟨fun i ↦ X.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op r • s.1 i,
    fun i j ↦ by
      simp only [modules_map_smul, s.2 i j, presheaf_map_map]
      exact smul_comm _ _ _⟩

lemma twist_smul_apply (r : X.presheaf.obj (op V)) (s : 𝓛.twistAddSubgroup n M V) (i : 𝓛.ι) :
    (r • s).1 i = X.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op r • s.1 i :=
  rfl

noncomputable instance : Module (X.presheaf.obj (op V)) (𝓛.twistAddSubgroup n M V) where
  one_smul s := by ext i; simp [twist_smul_apply]
  mul_smul r r' s := by ext i; simp [twist_smul_apply, mul_smul]
  smul_zero r := by ext i; simp [twist_smul_apply]
  smul_add r s t := by ext i; simp [twist_smul_apply, smul_add]
  add_smul r r' s := by ext i; simp [twist_smul_apply, add_smul]
  zero_smul s := by ext i; simp [twist_smul_apply]

end Module

/-- Restriction of sections of `M ⊗ 𝓛^{⊗n}` from `V` to `V' ≤ V`. -/
noncomputable def twistResHom {V V' : Opens X.carrier} (h : V' ≤ V) :
    𝓛.twistAddSubgroup n M V →+ 𝓛.twistAddSubgroup n M V' where
  toFun s := ⟨fun i ↦ M.presheaf.map (homOfLE (inf_le_inf_right _ h)).op (s.1 i), fun i j ↦ by
    have := congrArg (M.presheaf.map (homOfLE (inf_le_inf_right _ h :
      V' ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ V ⊓ (𝓛.U i ⊓ 𝓛.U j))).op) (s.2 i j)
    simp only [modules_map_smul, TopCat.Presheaf.map_map_apply, presheaf_map_map] at this ⊢
    exact this⟩
  map_zero' := by ext; simp
  map_add' s t := by ext; simp

@[simp]
lemma twistResHom_apply {V V' : Opens X.carrier} (h : V' ≤ V) (s : 𝓛.twistAddSubgroup n M V)
    (i : 𝓛.ι) :
    (𝓛.twistResHom n M h s).1 i = M.presheaf.map (homOfLE (inf_le_inf_right _ h)).op (s.1 i) :=
  rfl

/-- The presheaf of abelian groups of sections of `M ⊗ 𝓛^{⊗n}`. -/
noncomputable def twistPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.carrier where
  obj V := AddCommGrpCat.of (𝓛.twistAddSubgroup n M V.unop)
  map {V V'} f := AddCommGrpCat.ofHom (𝓛.twistResHom n M f.unop.le)
  map_id V := by
    ext s i
    simp
  map_comp f g := by
    ext s i
    simp [TopCat.Presheaf.map_map_apply]

lemma twistResHom_smul {V V' : Opens X.carrier} (h : V' ≤ V) (r : X.presheaf.obj (op V))
    (s : 𝓛.twistAddSubgroup n M V) :
    𝓛.twistResHom n M h (r • s) = X.presheaf.map (homOfLE h).op r • 𝓛.twistResHom n M h s := by
  ext i
  simp [twist_smul_apply, presheaf_map_map]

noncomputable instance (V : (Opens X.carrier)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj V) ((𝓛.twistPresheaf n M).obj V) :=
  inferInstanceAs (Module (X.presheaf.obj (op V.unop)) (𝓛.twistAddSubgroup n M V.unop))

/-- The presheaf of `𝒪_X`-modules of sections of `M ⊗ 𝓛^{⊗n}`. -/
noncomputable def twistPresheafOfModules : _root_.PresheafOfModules X.ringCatSheaf.obj :=
  _root_.PresheafOfModules.ofPresheaf (𝓛.twistPresheaf n M)
    fun _ _ f r s ↦ 𝓛.twistResHom_smul n M f.unop.le r s

lemma twistPresheaf_map_apply {V V' : (Opens X.carrier)ᵒᵖ} (f : V ⟶ V')
    (s : (𝓛.twistPresheaf n M).obj V) (i : 𝓛.ι) :
    ((𝓛.twistPresheaf n M).map f s).1 i =
      M.presheaf.map (homOfLE (inf_le_inf_right _ f.unop.le)).op (s.1 i) :=
  rfl

/-- The sections of `M ⊗ 𝓛^{⊗n}` form a sheaf. -/
lemma isSheaf_twistPresheaf : (𝓛.twistPresheaf n M).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι' W sf hsf
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier := ⟨M.presheaf, M.isSheaf⟩
  have hglue (i : 𝓛.ι) : ∃! t : M.presheaf.obj (op ((⨆ k, W k) ⊓ 𝓛.U i)), ∀ k,
      M.presheaf.map (homOfLE (inf_le_inf_right (𝓛.U i) (le_iSup W k))).op t = (sf k).1 i := by
    refine TopCat.Sheaf.existsUnique_gluing' F (fun k ↦ W k ⊓ 𝓛.U i) _
      (fun k ↦ homOfLE (inf_le_inf_right (𝓛.U i) (le_iSup W k))) (by rw [iSup_inf_eq])
      (fun k ↦ (sf k).1 i) fun k l ↦ ?_
    have h := congrArg (fun (s : 𝓛.twistAddSubgroup n M (W k ⊓ W l)) ↦
      M.presheaf.map (homOfLE (le_inf (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right) :
          (W k ⊓ 𝓛.U i) ⊓ (W l ⊓ 𝓛.U i) ≤ (W k ⊓ W l) ⊓ 𝓛.U i)).op (s.1 i)) (hsf k l)
    simp only [twistPresheaf_map_apply, TopCat.Presheaf.map_map_apply] at h
    exact h
  choose t ht htu using hglue
  refine ⟨⟨t, fun i j ↦ ?_⟩, fun k ↦ ?_, fun s' hs' ↦ ?_⟩
  · refine TopCat.Sheaf.eq_of_locally_eq' F (fun k ↦ W k ⊓ (𝓛.U i ⊓ 𝓛.U j))
      ((⨆ k, W k) ⊓ (𝓛.U i ⊓ 𝓛.U j))
      (fun k ↦ homOfLE (inf_le_inf_right _ (le_iSup W k))) (by rw [iSup_inf_eq]) _ _
      fun k ↦ ?_
    have h := (sf k).2 i j
    have ei : M.presheaf.map (homOfLE (inf_le_inf_right _ (le_iSup W k) :
          W k ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ (⨆ k, W k) ⊓ (𝓛.U i ⊓ 𝓛.U j))).op
        (M.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
          (⨆ k, W k) ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ (⨆ k, W k) ⊓ 𝓛.U i)).op (t i)) =
        M.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
          W k ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ W k ⊓ 𝓛.U i)).op ((sf k).1 i) := by
      rw [TopCat.Presheaf.map_map_apply, ← ht i k, TopCat.Presheaf.map_map_apply]
    have ej : M.presheaf.map (homOfLE (inf_le_inf_right _ (le_iSup W k) :
          W k ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ (⨆ k, W k) ⊓ (𝓛.U i ⊓ 𝓛.U j))).op
        (M.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
          (⨆ k, W k) ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ (⨆ k, W k) ⊓ 𝓛.U j)).op (t j)) =
        M.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
          W k ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ W k ⊓ 𝓛.U j)).op ((sf k).1 j) := by
      rw [TopCat.Presheaf.map_map_apply, ← ht j k, TopCat.Presheaf.map_map_apply]
    change M.presheaf.map _ (M.presheaf.map _ (t i)) =
      M.presheaf.map _ (X.presheaf.map _ (𝓛.trans n i j) • M.presheaf.map _ (t j))
    rw [ei, modules_map_smul, ej, presheaf_map_map]
    exact h
  · exact Subtype.ext (funext fun i ↦ ht i k)
  · exact Subtype.ext (funext fun i ↦
      htu i (s'.1 i) fun k ↦
        congrArg (fun (s : 𝓛.twistAddSubgroup n M (W k)) ↦ s.1 i) (hs' k))

/-- The twist `M ⊗ 𝓛^{⊗n}` of an `𝒪_X`-module `M` by the `n`-th power of a line cocycle
(EGA 0_I 5.4; Hartshorne II.5). This is the locally ringed space version of
`Scheme.LineBundle.twist`. -/
noncomputable def twist (M : X.Modules) (n : ℤ) : X.Modules :=
  ⟨𝓛.twistPresheafOfModules n M, 𝓛.isSheaf_twistPresheaf n M⟩

/-! ### Local triviality -/

section Trivialization

variable {M n} (k : 𝓛.ι) {V : Opens X.carrier} (hV : V ≤ 𝓛.U k)

/-- On an open `V ⊆ Uₖ`, a section of `M ⊗ 𝓛^{⊗n}` is determined by its `k`-th component. -/
noncomputable def twistToModule :
    𝓛.twistAddSubgroup n M V →ₗ[X.presheaf.obj (op V)] M.presheaf.obj (op V) where
  toFun s := M.presheaf.map (homOfLE (le_inf le_rfl hV)).op (s.1 k)
  map_add' s t := by simp
  map_smul' r s := by
    simp only [twist_smul_apply, modules_map_smul, presheaf_map_map, RingHom.id_apply]
    rw [presheaf_map_self]

lemma twistToModule_apply (s : 𝓛.twistAddSubgroup n M V) :
    𝓛.twistToModule k hV s = M.presheaf.map (homOfLE (le_inf le_rfl hV)).op (s.1 k) :=
  rfl

variable (n) in
/-- On an open `V ⊆ Uₖ`, the section of `M ⊗ 𝓛^{⊗n}` with `k`-th component `t`: its `i`-th
component is `gᵢₖⁿ t`. -/
noncomputable def twistOfModule :
    M.presheaf.obj (op V) →ₗ[X.presheaf.obj (op V)] 𝓛.twistAddSubgroup n M V where
  toFun t := ⟨fun i ↦ X.presheaf.map (homOfLE (le_inf inf_le_right (inf_le_left.trans hV) :
      V ⊓ 𝓛.U i ≤ 𝓛.U i ⊓ 𝓛.U k)).op (𝓛.trans n i k) •
        M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op t, fun i j ↦ by
    have hc := 𝓛.trans_cocycle n i j k (W := V ⊓ (𝓛.U i ⊓ 𝓛.U j))
      (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
        (inf_le_left.trans hV))
    simp only [modules_map_smul, TopCat.Presheaf.map_map_apply, presheaf_map_map, smul_smul]
    rw [hc]⟩
  map_add' t t' := by ext i; simp [smul_add]
  map_smul' r t := by
    ext i
    simp only [twist_smul_apply, modules_map_smul, RingHom.id_apply, smul_smul]
    rw [mul_comm]

lemma twistOfModule_apply (t : M.presheaf.obj (op V)) (i : 𝓛.ι) :
    (𝓛.twistOfModule n k hV t).1 i = X.presheaf.map (homOfLE (le_inf inf_le_right
      (inf_le_left.trans hV) : V ⊓ 𝓛.U i ≤ 𝓛.U i ⊓ 𝓛.U k)).op (𝓛.trans n i k) •
        M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op t :=
  rfl

lemma twistToModule_twistOfModule (t : M.presheaf.obj (op V)) :
    𝓛.twistToModule k hV (𝓛.twistOfModule n k hV t) = t := by
  rw [twistToModule_apply, twistOfModule_apply, modules_map_smul, presheaf_map_map,
    TopCat.Presheaf.map_map_apply, trans_self, map_one, one_smul, modules_map_self]

lemma twistOfModule_twistToModule (s : 𝓛.twistAddSubgroup n M V) :
    𝓛.twistOfModule n k hV (𝓛.twistToModule k hV s) = s := by
  ext i
  rw [twistOfModule_apply, twistToModule_apply, TopCat.Presheaf.map_map_apply]
  have h := s.2 i k
  have hW : V ⊓ 𝓛.U i = V ⊓ (𝓛.U i ⊓ 𝓛.U k) :=
    le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hV)))
      (inf_le_inf_left _ inf_le_left)
  apply modules_map_injective_of_eq M hW.symm
  simp only [modules_map_smul, TopCat.Presheaf.map_map_apply, presheaf_map_map]
  exact h.symm

/-- On an open `V ⊆ Uₖ`, sections of `M ⊗ 𝓛^{⊗n}` over `V` are sections of `M` over `V`. -/
noncomputable def twistEquiv :
    𝓛.twistAddSubgroup n M V ≃ₗ[X.presheaf.obj (op V)] M.presheaf.obj (op V) :=
  LinearEquiv.ofLinearMap (𝓛.twistToModule k hV) (𝓛.twistOfModule n k hV)
    (LinearMap.ext fun t ↦ 𝓛.twistToModule_twistOfModule k hV t)
    (LinearMap.ext fun s ↦ 𝓛.twistOfModule_twistToModule k hV s)

lemma twistToModule_twistResHom {V' : Opens X.carrier} (h : V' ≤ V) (s : 𝓛.twistAddSubgroup n M V) :
    𝓛.twistToModule k (h.trans hV) (𝓛.twistResHom n M h s) =
      M.presheaf.map (homOfLE h).op (𝓛.twistToModule k hV s) := by
  simp [twistToModule_apply, TopCat.Presheaf.map_map_apply]

/-- On an open contained in `Uᵢ ∩ Uⱼ`, the `i`-th and `j`-th trivializations of a section of
`M ⊗ 𝓛^{⊗a}` differ by `gᵢⱼᵃ`. -/
lemma twistToModule_eq_smul {a : ℤ} {W : Opens X.carrier} (σ : 𝓛.twistAddSubgroup a M W) {i j : 𝓛.ι}
    (hi : W ≤ 𝓛.U i) (hj : W ≤ 𝓛.U j) :
    𝓛.twistToModule i hi σ =
      X.presheaf.map (homOfLE (le_inf hi hj)).op (𝓛.trans a i j) • 𝓛.twistToModule j hj σ := by
  have h := congrArg (M.presheaf.map (homOfLE (le_inf le_rfl (le_inf hi hj) :
    W ≤ W ⊓ (𝓛.U i ⊓ 𝓛.U j))).op) (σ.2 i j)
  rw [TopCat.Presheaf.map_map_apply, modules_map_smul, TopCat.Presheaf.map_map_apply,
    presheaf_map_map] at h
  exact h

end Trivialization

end LineCocycle

end AlgebraicGeometry.LocallyRingedSpace
