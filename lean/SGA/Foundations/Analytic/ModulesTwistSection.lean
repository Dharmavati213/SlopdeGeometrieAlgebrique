/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesTwist
import SGA.Foundations.Analytic.ModulesExactness

/-!
# Sections of a line cocycle and multiplication by them

Let `𝓛` be a line cocycle on a locally ringed space `X` (`SGA.Foundations.Analytic.ModulesTwist`):
an open cover `(Uᵢ)` with transition units `gᵢⱼ`. A global section of `𝓛^{⊗m}` (`m : ℕ`) is a
family `sᵢ ∈ 𝒪_X(Uᵢ)` with `sᵢ = gᵢⱼᵐ sⱼ` on `Uᵢ ∩ Uⱼ` (`LineCocycle.sections`, as
`Scheme.LineBundle.sections`). Multiplication by such a section is a morphism of `𝒪_X`-modules
`M ⟶ M ⊗ 𝓛^{⊗m}`, `t ↦ (sᵢ · t|_{V ∩ Uᵢ})ᵢ` (`LineCocycle.mulSection`; EGA 0_I 5.4).
Over an open `V ⊆ Uₖ` it is multiplication by `sₖ` under the
trivialization `twistEquiv` (`twistToModule_mulSection`), hence bijective where `sₖ` is a unit
(`mulSection_app_bijective`). This is the locally ringed space version of
`Scheme.LineBundle.mulSection` (`SGA.Foundations.Cohomology.TwistProjection`).

We also record stalkwise criteria for morphisms of `𝒪_X`-modules: a morphism is zero, a
monomorphism, an epimorphism or an isomorphism as soon as it is so on all stalks
(`Modules.eq_zero_of_forall_stalkFunctor_map_eq_zero`,
`Modules.isIso_of_forall_isIso_stalkFunctor_map`; from `SGA.Foundations.Analytic.ModulesExactness`).
-/

set_option backward.isDefEq.respectTransparency false

-- as in `SGA.Foundations.Analytic.ModulesTwist`: this simp lemma rewrites the types of sections
attribute [-simp] PresheafOfModules.presheaf_obj_coe

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

/-- A morphism of `𝒪_X`-modules vanishes if it vanishes on all stalks. -/
lemma eq_zero_of_forall_stalkFunctor_map_eq_zero {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x, (stalkFunctor x).map φ = 0) : φ = 0 := by
  ext1
  refine PresheafOfModules.hom_ext fun U ↦ ?_
  ext t
  refine TopCat.Presheaf.section_ext N.toAbSheaf U.unop _ _ fun x hx ↦ ?_
  have := congrArg (fun g ↦ g.hom (M.presheaf.germ U.unop x hx t)) (h x)
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at this
  change stalkMap φ x _ = 0 at this
  rw [stalkMap_germ] at this
  change N.presheaf.germ U.unop x hx (φ.val.app U t) = N.presheaf.germ U.unop x hx 0
  rw [this, map_zero]

/-- A morphism of `𝒪_X`-modules is a monomorphism if it is injective on all stalks. -/
lemma mono_of_forall_mono_stalkFunctor_map {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x, Mono ((stalkFunctor x).map φ)) : Mono φ := by
  let S := ShortComplex.mk (0 : M ⟶ M) φ zero_comp
  have hS : S.Exact := (exact_iff_stalkFunctor_map_exact S).mpr fun x ↦
    (ShortComplex.exact_iff_mono _ ((stalkFunctor x).map_zero M M)).mpr (h x)
  exact (S.exact_iff_mono rfl).mp hS

/-- A morphism of `𝒪_X`-modules is an epimorphism if it is surjective on all stalks. -/
lemma epi_of_forall_epi_stalkFunctor_map {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x, Epi ((stalkFunctor x).map φ)) : Epi φ := by
  let S := ShortComplex.mk φ (0 : N ⟶ N) comp_zero
  have hS : S.Exact := (exact_iff_stalkFunctor_map_exact S).mpr fun x ↦
    (ShortComplex.exact_iff_epi _ ((stalkFunctor x).map_zero N N)).mpr (h x)
  exact (S.exact_iff_epi rfl).mp hS

/-- A morphism of `𝒪_X`-modules is an isomorphism if it is bijective on all stalks. -/
lemma isIso_of_forall_isIso_stalkFunctor_map {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x, IsIso ((stalkFunctor x).map φ)) : IsIso φ := by
  have := mono_of_forall_mono_stalkFunctor_map φ fun x ↦ inferInstance
  have := epi_of_forall_epi_stalkFunctor_map φ fun x ↦ inferInstance
  exact isIso_of_mono_of_epi φ

/-- A monomorphism of `𝒪_X`-modules is injective on stalks. -/
lemma injective_stalkFunctor_map_of_mono {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (x : X) :
    Function.Injective ((stalkFunctor x).map φ) :=
  (ModuleCat.mono_iff_injective _).mp ((stalkFunctor x).map_mono φ)

/-- An epimorphism of `𝒪_X`-modules is surjective on stalks. -/
lemma surjective_stalkFunctor_map_of_epi {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (x : X) :
    Function.Surjective ((stalkFunctor x).map φ) :=
  (ModuleCat.epi_iff_surjective _).mp ((stalkFunctor x).map_epi φ)

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

open TwistAux

variable {X : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle)

/-- The global sections of the `m`-th tensor power `𝓛^{⊗m}`: families `sᵢ ∈ 𝒪_X(Uᵢ)` with
`sᵢ = gᵢⱼᵐ sⱼ` on `Uᵢ ∩ Uⱼ`. -/
def sections (m : ℕ) : Type u :=
  {s : ∀ i, X.presheaf.obj (op (𝓛.U i)) // ∀ i j,
    X.presheaf.map (homOfLE (inf_le_left : 𝓛.U i ⊓ 𝓛.U j ≤ 𝓛.U i)).op (s i) =
      ((𝓛.g i j : X.presheaf.obj (op (𝓛.U i ⊓ 𝓛.U j)))) ^ m *
        X.presheaf.map (homOfLE (inf_le_right : 𝓛.U i ⊓ 𝓛.U j ≤ 𝓛.U j)).op (s j)}

variable {m : ℕ} (s : 𝓛.sections m) (M : X.Modules)

lemma trans_natCast_eq_pow (i j : 𝓛.ι) :
    𝓛.trans (m : ℤ) i j = (𝓛.g i j : X.presheaf.obj (op (𝓛.U i ⊓ 𝓛.U j))) ^ m := by
  rw [trans, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The relation `sᵢ = gᵢⱼᵐ sⱼ`, restricted to an open `V ∩ Uᵢ ∩ Uⱼ`. -/
lemma sections_res (V : Opens X.carrier) (i j : 𝓛.ι) :
    X.presheaf.map (homOfLE (inf_le_right.trans inf_le_left :
        V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ 𝓛.U i)).op (s.1 i) =
      X.presheaf.map (homOfLE (inf_le_right : V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ 𝓛.U i ⊓ 𝓛.U j)).op
          (𝓛.trans m i j) *
        X.presheaf.map (homOfLE (inf_le_right.trans inf_le_right :
          V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ 𝓛.U j)).op (s.1 j) := by
  obtain ⟨sv, hs⟩ := s
  have h := congrArg (X.presheaf.map (homOfLE (inf_le_right :
    V ⊓ (𝓛.U i ⊓ 𝓛.U j) ≤ 𝓛.U i ⊓ 𝓛.U j)).op) (hs i j)
  rw [map_mul, presheaf_map_map, presheaf_map_map] at h
  rw [trans_natCast_eq_pow]
  exact h

/-- Multiplication by a section `s` of `𝓛^{⊗m}` on the sections of `M` over `V`. -/
noncomputable def mulSectionAddHom (V : Opens X.carrier) :
    M.presheaf.obj (op V) →+ 𝓛.twistAddSubgroup m M V where
  toFun t := ⟨fun i ↦ X.presheaf.map (homOfLE (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)).op (s.1 i) •
      M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op t, fun i j ↦ by
    simp only [modules_map_smul, TopCat.Presheaf.map_map_apply, presheaf_map_map, smul_smul]
    congr 1
    exact 𝓛.sections_res s V i j⟩
  map_zero' := by ext i; simp
  map_add' t t' := by ext i; simp [smul_add]

lemma mulSectionAddHom_apply (V : Opens X.carrier) (t : M.presheaf.obj (op V)) (i : 𝓛.ι) :
    (𝓛.mulSectionAddHom s M V t).1 i =
      X.presheaf.map (homOfLE (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)).op (s.1 i) •
        M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op t :=
  rfl

/-- **Multiplication by a section** `s` of `𝓛^{⊗m}`, as a morphism `M ⟶ M ⊗ 𝓛^{⊗m}` of
`𝒪_X`-modules: `t ↦ (sᵢ · t|_{V ∩ Uᵢ})ᵢ` (EGA 0_I 5.4). -/
noncomputable def mulSection : M ⟶ 𝓛.twist M m :=
  ⟨_root_.PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (𝓛.mulSectionAddHom s M V.unop)
      naturality V V' f := by
        ext t
        refine Subtype.ext (funext fun i ↦ ?_)
        change X.presheaf.map _ (s.1 i) • M.presheaf.map _ (M.presheaf.map f t) =
          M.presheaf.map _ (X.presheaf.map _ (s.1 i) • M.presheaf.map _ t)
        rw [modules_map_smul, presheaf_map_map]
        congr 1
        exact Modules.presheaf_map_map M _ _ _ _ t }
    fun V r t ↦ Subtype.ext (funext fun i ↦ by
      change X.presheaf.map _ (s.1 i) • M.presheaf.map _ (r • t) =
        X.presheaf.map _ r • (X.presheaf.map _ (s.1 i) • M.presheaf.map _ t)
      rw [modules_map_smul]
      exact smul_comm _ _ _)⟩

lemma mulSection_app_apply (V : Opens X.carrier) (t : M.presheaf.obj (op V)) (i : 𝓛.ι) :
    ((𝓛.mulSection s M).val.app (op V) t : 𝓛.twistAddSubgroup m M V).1 i =
      X.presheaf.map (homOfLE (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)).op (s.1 i) •
        M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op t :=
  rfl

/-- Over an open `V ⊆ Uₖ`, multiplication by `s` is multiplication by `sₖ` under the
trivialization `twistToModule`. -/
lemma twistToModule_mulSection (k : 𝓛.ι) {V : Opens X.carrier} (hV : V ≤ 𝓛.U k)
    (t : M.presheaf.obj (op V)) :
    𝓛.twistToModule (n := m) (M := M) k hV ((𝓛.mulSection s M).val.app (op V) t) =
      X.presheaf.map (homOfLE hV).op (s.1 k) • t := by
  change M.presheaf.map (homOfLE (le_inf le_rfl hV)).op
    (X.presheaf.map (homOfLE (inf_le_right : V ⊓ 𝓛.U k ≤ 𝓛.U k)).op (s.1 k) •
      M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U k ≤ V)).op t) = _
  rw [modules_map_smul, TopCat.Presheaf.map_map_apply, presheaf_map_map, modules_map_self]

/-- Multiplication by `s` is bijective on sections over an open `V ⊆ Uₖ` on which `sₖ` is
invertible. -/
lemma mulSection_app_bijective (k : 𝓛.ι) {V : Opens X.carrier} (hV : V ≤ 𝓛.U k)
    (hu : IsUnit (X.presheaf.map (homOfLE hV).op (s.1 k))) :
    Function.Bijective ((𝓛.mulSection s M).val.app (op V)) := by
  have h : ⇑((𝓛.mulSection s M).val.app (op V)) =
      ⇑(𝓛.twistEquiv (M := M) (n := m) k hV).symm ∘
        (fun t : M.presheaf.obj (op V) ↦ X.presheaf.map (homOfLE hV).op (s.1 k) • t) := by
    ext t : 1
    apply (𝓛.twistEquiv (M := M) (n := m) k hV).injective
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
    exact 𝓛.twistToModule_mulSection s M k hV t
  rw [h]
  refine (𝓛.twistEquiv (M := M) (n := m) k hV).symm.bijective.comp ?_
  obtain ⟨u, hu⟩ := hu
  refine Function.bijective_iff_has_inverse.mpr ⟨fun t ↦ (↑u⁻¹ : X.presheaf.obj (op V)) • t,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [← hu, smul_smul, Units.inv_mul, one_smul]
  · simp only [← hu, smul_smul, Units.mul_inv, one_smul]

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle
