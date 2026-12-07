/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesTwistSection
import SGA.Foundations.Analytic.ModulesTwistFunctor
import SGA.Foundations.Analytic.ModulesGenerator

/-!
# Multiplication by a section of a line cocycle: naturality, stalks, modules killed by a section

Let `𝓛` be a line cocycle on a locally ringed space `X` and `s` a section of `𝓛^{⊗m}`
(`SGA.Foundations.Analytic.ModulesTwistSection`). Multiplication by `s`,
`mulSection s M : M ⟶ M ⊗ 𝓛^{⊗m}`, is natural in `M` (`mulSection_naturality`) and commutes with
twisting (`twistMap_mulSection_comp_twistTwistIso`). On the stalk at `x ∈ Uₖ`, under the
identification `(M ⊗ 𝓛^{⊗m})ₓ ≃ Mₓ` of `twistStalkLinearEquiv`, it is multiplication by the
germ of `sₖ` (`twistStalkLinearEquiv_mulSection`): bijective if this germ is a unit
(`isIso_stalkFunctor_map_mulSection`), with image in `𝔪ₓ (M ⊗ 𝓛^{⊗m})ₓ` otherwise
(`stalkFunctor_map_mulSection_mem_maximalIdeal_smul`).

A module `M` is *killed by `s`* (`IsKilledBy`) if `mulSection s M = 0`; equivalently, the germs
of the `sₖ` kill the stalks of `M` (`isKilledBy_iff`). This property passes to subobjects,
quotients and twists, to kernels and cokernels of multiplication by any other section, and the
kernel and cokernel of multiplication by `s` are killed by `s`. These are the modules used in
Serre's proof of GAGA (Serre, GAGA, no. 15–16: sheaves annihilated by linear forms).
-/

set_option backward.isDefEq.respectTransparency false

attribute [-simp] PresheafOfModules.presheaf_obj_coe

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

open TwistAux

variable {X : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) {m : ℕ} (s : 𝓛.sections m)

/-- Multiplication by a section is natural in the module. -/
lemma mulSection_naturality {M N : X.Modules} (φ : M ⟶ N) :
    φ ≫ 𝓛.mulSection s N = 𝓛.mulSection s M ≫ (𝓛.twistFunctor m).map φ := by
  refine TwistAux.hom_ext fun V t ↦ Subtype.ext (funext fun i ↦ ?_)
  change X.presheaf.map _ (s.1 i) • N.presheaf.map _ ((Modules.mapPresheaf φ).app (op V) t) =
    (Modules.mapPresheaf φ).app _ (X.presheaf.map _ (s.1 i) • M.presheaf.map _ t)
  rw [mapPresheaf_app_smul, mapPresheaf_app_map]

/-- Sections of `eqToHom` between twists `M ⊗ 𝓛^{⊗a}` and `M ⊗ 𝓛^{⊗b}`, `a = b`. -/
lemma eqToHom_twist_app (M : X.Modules) {a b : ℤ} (h : a = b) (V : Opens X.carrier)
    (t : (𝓛.twist M a).presheaf.obj (op V)) (i : 𝓛.ι) :
    ((Modules.mapPresheaf (eqToHom (congrArg (𝓛.twist M) h))).app (op V) t :
      𝓛.twistAddSubgroup b M V).1 i = (t : 𝓛.twistAddSubgroup a M V).1 i := by
  subst h
  rfl

/-- Multiplication by `s` commutes with twisting: on `M ⊗ 𝓛^{⊗d}`, multiplying by `s` and then
identifying `(M ⊗ 𝓛^{⊗d}) ⊗ 𝓛^{⊗m}` with `M ⊗ 𝓛^{⊗(m+d)}` is the twist of multiplication by `s`
on `M`. -/
lemma twistMap_mulSection_comp_twistTwistIso (M : X.Modules) (d : ℤ) :
    (𝓛.twistFunctor d).map (𝓛.mulSection s M) ≫ (𝓛.twistTwistIso M m d).hom =
      𝓛.mulSection s (𝓛.twist M d) ≫ (𝓛.twistTwistIso M d m).hom ≫
        eqToHom (congrArg (𝓛.twist M) (add_comm d m)) := by
  refine TwistAux.hom_ext fun V t ↦ Subtype.ext (funext fun i ↦ ?_)
  refine Eq.trans ?_ (𝓛.eqToHom_twist_app M (add_comm d m) V _ i).symm
  have e1 := 𝓛.twistToModule_mulSection s M i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)
    ((t : 𝓛.twistAddSubgroup d M V).1 i)
  refine e1.trans ?_
  change _ = 𝓛.twistToModule (n := d) (M := M) i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)
    (X.presheaf.map (homOfLE (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)).op (s.1 i) •
      𝓛.twistResHom d M (inf_le_left : V ⊓ 𝓛.U i ≤ V) t)
  rw [LinearMap.map_smul, twistToModule_apply, twistResHom_apply]
  congr 1
  rw [Modules.map_map_homOfLE, modules_map_self]

/-- Every point lies in some member of the trivializing cover. -/
lemma exists_mem_cover (x : X) : ∃ k, x ∈ 𝓛.U k :=
  Opens.mem_iSup.mp (by rw [𝓛.iSup_eq_top]; trivial)

section Stalk

variable {x : X}

/-- On stalks, multiplication by `s` is multiplication by the germ of `sₖ` under the
identification `(M ⊗ 𝓛^{⊗m})ₓ ≃ Mₓ` given by the `k`-th trivialization, `x ∈ Uₖ`. -/
lemma twistStalkLinearEquiv_mulSection (k : 𝓛.ι) (hx : x ∈ 𝓛.U k) (M : X.Modules)
    (t : (Modules.stalkFunctor x).obj M) :
    𝓛.twistStalkLinearEquiv k hx M m ((Modules.stalkFunctor x).map (𝓛.mulSection s M) t) =
      X.presheaf.germ (𝓛.U k) x hx (s.1 k) • t := by
  obtain ⟨V, hV, hxV, u, rfl⟩ := exists_germ_eq_of_mem _ hx t
  change 𝓛.twistStalkLinearEquiv k hx M m
    (Modules.stalkMap (𝓛.mulSection s M) x (M.presheaf.germ V x hxV u)) = _
  rw [modules_stalkMap_germ, twistStalkLinearEquiv_germ_of_le _ _ hx hV hxV]
  erw [twistToModule_mulSection]
  rw [modules_germ_smul, TopCat.Presheaf.germ_res_apply]

/-- On stalks, multiplication by `s` is `t ↦ e⁻¹(sₖ,ₓ • t)`. -/
lemma stalkFunctor_map_mulSection_apply (k : 𝓛.ι) (hx : x ∈ 𝓛.U k) (M : X.Modules)
    (t : (Modules.stalkFunctor x).obj M) :
    (Modules.stalkFunctor x).map (𝓛.mulSection s M) t =
      (𝓛.twistStalkLinearEquiv k hx M m).symm (X.presheaf.germ (𝓛.U k) x hx (s.1 k) • t) := by
  rw [← twistStalkLinearEquiv_mulSection, LinearEquiv.symm_apply_apply]

/-- Multiplication by `s` is bijective on the stalk at a point `x ∈ Uₖ` where the germ of `sₖ`
is a unit. -/
lemma bijective_stalkFunctor_map_mulSection (k : 𝓛.ι) (hx : x ∈ 𝓛.U k) (M : X.Modules)
    (hu : IsUnit (X.presheaf.germ (𝓛.U k) x hx (s.1 k))) :
    Function.Bijective ((Modules.stalkFunctor x).map (𝓛.mulSection s M)) := by
  have h : ⇑((Modules.stalkFunctor x).map (𝓛.mulSection s M)) =
      ⇑(𝓛.twistStalkLinearEquiv k hx M m).symm ∘
        fun t ↦ X.presheaf.germ (𝓛.U k) x hx (s.1 k) • t :=
    funext fun t ↦ 𝓛.stalkFunctor_map_mulSection_apply s k hx M t
  rw [h]
  refine (𝓛.twistStalkLinearEquiv k hx M m).symm.bijective.comp ?_
  obtain ⟨u, hu⟩ := hu
  refine Function.bijective_iff_has_inverse.mpr ⟨fun t ↦ (↑u⁻¹ : X.presheaf.stalk x) • t,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [← hu, smul_smul, Units.inv_mul, one_smul]
  · simp only [← hu, smul_smul, Units.mul_inv, one_smul]

/-- Multiplication by `s` is an isomorphism on the stalk at a point `x ∈ Uₖ` where the germ of
`sₖ` is a unit. -/
lemma isIso_stalkFunctor_map_mulSection (k : 𝓛.ι) (hx : x ∈ 𝓛.U k) (M : X.Modules)
    (hu : IsUnit (X.presheaf.germ (𝓛.U k) x hx (s.1 k))) :
    IsIso ((Modules.stalkFunctor x).map (𝓛.mulSection s M)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (𝓛.bijective_stalkFunctor_map_mulSection s k hx M hu)

/-- At a point `x ∈ Uₖ` where `sₖ` vanishes (its germ is not a unit), the image of multiplication
by `s` on the stalk lies in `𝔪ₓ • (M ⊗ 𝓛^{⊗m})ₓ`. -/
lemma stalkFunctor_map_mulSection_mem_maximalIdeal_smul (k : 𝓛.ι) (hx : x ∈ 𝓛.U k)
    (M : X.Modules) (hu : ¬IsUnit (X.presheaf.germ (𝓛.U k) x hx (s.1 k)))
    (t : (Modules.stalkFunctor x).obj M) :
    (Modules.stalkFunctor x).map (𝓛.mulSection s M) t ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
        (⊤ : Submodule (X.presheaf.stalk x) ((Modules.stalkFunctor x).obj (𝓛.twist M m))) := by
  rw [stalkFunctor_map_mulSection_apply _ s k hx, LinearEquiv.map_smul]
  exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal _).mpr hu) Submodule.mem_top

end Stalk

/-! ### Modules killed by a section -/

section IsKilledBy

variable {M N : X.Modules}

/-- `M` is killed by the section `s` of `𝓛^{⊗m}`: multiplication by `s` is zero on `M`. -/
def IsKilledBy (s : 𝓛.sections m) (M : X.Modules) : Prop :=
  𝓛.mulSection s M = 0

/-- `M` is killed by `s` iff on the stalk at every `x ∈ Uₖ`, the germ of `sₖ` kills `Mₓ`. -/
lemma isKilledBy_iff : 𝓛.IsKilledBy s M ↔ ∀ (x : X) (k : 𝓛.ι) (hx : x ∈ 𝓛.U k)
    (t : (Modules.stalkFunctor x).obj M), X.presheaf.germ (𝓛.U k) x hx (s.1 k) • t = 0 := by
  constructor
  · intro h x k hx t
    rw [← twistStalkLinearEquiv_mulSection, show 𝓛.mulSection s M = 0 from h,
      Functor.map_zero]
    exact map_zero _
  · intro h
    refine Modules.eq_zero_of_forall_stalkFunctor_map_eq_zero _ fun x ↦ ?_
    obtain ⟨k, hx⟩ := 𝓛.exists_mem_cover x
    ext t
    apply (𝓛.twistStalkLinearEquiv k hx M m).injective
    rw [twistStalkLinearEquiv_mulSection, h x k hx t]
    exact (map_zero _).symm

variable {𝓛 s} in
/-- A subobject of a module killed by `s` is killed by `s`. -/
lemma IsKilledBy.of_mono (ι : M ⟶ N) [Mono ι] (h : 𝓛.IsKilledBy s N) : 𝓛.IsKilledBy s M := by
  have e := 𝓛.mulSection_naturality s ι
  rw [show 𝓛.mulSection s N = 0 from h, comp_zero] at e
  exact (cancel_mono ((𝓛.twistFunctor m).map ι)).mp (by rw [← e, zero_comp])

variable {𝓛 s} in
/-- A quotient of a module killed by `s` is killed by `s`. -/
lemma IsKilledBy.of_epi (π : N ⟶ M) [Epi π] (h : 𝓛.IsKilledBy s N) : 𝓛.IsKilledBy s M := by
  have e := 𝓛.mulSection_naturality s π
  rw [show 𝓛.mulSection s N = 0 from h, zero_comp] at e
  exact (cancel_epi π).mp (by rw [e, comp_zero])

variable {𝓛 s} in
/-- If `M` is killed by `s`, so are its twists. -/
lemma IsKilledBy.twist (h : 𝓛.IsKilledBy s M) (d : ℤ) : 𝓛.IsKilledBy s (𝓛.twist M d) := by
  rw [isKilledBy_iff] at h ⊢
  intro x k hx t
  apply (𝓛.twistStalkLinearEquiv k hx M d).injective
  rw [LinearEquiv.map_smul, h x k hx, map_zero]

/-- If `M` is killed by `s`, so are its twists. -/
lemma isKilledBy_twist (h : 𝓛.IsKilledBy s M) (d : ℤ) : 𝓛.IsKilledBy s (𝓛.twist M d) :=
  h.twist d

variable {𝓛 s} in
/-- If `M` is killed by `s`, so is the kernel of multiplication by any section `s'`. -/
lemma IsKilledBy.kernel_mulSection {m' : ℕ} (s' : 𝓛.sections m') (h : 𝓛.IsKilledBy s M) :
    𝓛.IsKilledBy s (kernel (𝓛.mulSection s' M)) :=
  h.of_mono (kernel.ι _)

variable {𝓛 s} in
/-- If `M` is killed by `s`, so is the cokernel of multiplication by any section `s'`. -/
lemma IsKilledBy.cokernel_mulSection {m' : ℕ} (s' : 𝓛.sections m') (h : 𝓛.IsKilledBy s M) :
    𝓛.IsKilledBy s (cokernel (𝓛.mulSection s' M)) :=
  (h.twist m').of_epi (cokernel.π _)

/-- The kernel of multiplication by `s` is killed by `s`. -/
lemma isKilledBy_kernel_mulSection : 𝓛.IsKilledBy s (kernel (𝓛.mulSection s M)) := by
  have e := 𝓛.mulSection_naturality s (kernel.ι (𝓛.mulSection s M))
  rw [kernel.condition] at e
  exact (cancel_mono ((𝓛.twistFunctor m).map (kernel.ι (𝓛.mulSection s M)))).mp
    (by rw [← e, zero_comp])

/-- The cokernel of multiplication by `s` is killed by `s`. -/
lemma isKilledBy_cokernel_mulSection : 𝓛.IsKilledBy s (cokernel (𝓛.mulSection s M)) := by
  rw [isKilledBy_iff]
  intro x k hx t
  obtain ⟨w, rfl⟩ := Modules.surjective_stalkFunctor_map_of_epi (cokernel.π (𝓛.mulSection s M))
    x t
  have hw : X.presheaf.germ (𝓛.U k) x hx (s.1 k) • w =
      (Modules.stalkFunctor x).map (𝓛.mulSection s M) (𝓛.twistStalkLinearEquiv k hx M m w) := by
    rw [stalkFunctor_map_mulSection_apply _ s k hx, LinearEquiv.map_smul,
      LinearEquiv.symm_apply_apply]
  rw [← LinearMap.map_smul_of_tower, hw, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    cokernel.condition, Functor.map_zero]
  rfl

end IsKilledBy

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle
