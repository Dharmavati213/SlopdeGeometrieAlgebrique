/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoveringModule
import SGA.Foundations.Analytic.CoveringModuleLocal
import SGA.Foundations.Analytic.CoherentFree
import SGA.Foundations.Analytic.CoherentAcyclicNear
import SGA.Foundations.Analytic.ModulesTwistFinitePresentation
import StacksFrontier.AlgebraicGeometry.FiniteColimits.Basic
import Mathlib.Topology.Covering.Basic

/-!
# The algebra of a finite covering is locally free

Let `p : E → X` be a covering map with finite fibres onto (part of) a locally ringed space `X`.
Over an evenly covered open `W`, `p⁻¹(W) ≅ W × T` with `T` finite, and the `𝒪_X`-module
`p_* p⁻¹ 𝒪_X` (`LocallyRingedSpace.coveringModule p`) is `𝒪_W^T` there
(`LocallyRingedSpace.CoveringSheets.freeOverIso`). Hence:

* `LocallyRingedSpace.isFinitePresentation_coveringModule`: `p_* p⁻¹ 𝒪_X` is of finite
  presentation (locally free of finite rank);
* `LocallyRingedSpace.exists_coveringStalkEquiv`: its stalk at `x` is `𝒪_{X,x}^{p⁻¹(x)}`, the germ
  of a section `a` going to its values `(a(t))_{t ∈ p⁻¹(x)}`.

References: SGA 1 XII.4.6, XII.5.1; Stacks Project, Tag 01C6 (locally free modules).
-/

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{u}}

/-! ### Sections of finite free modules as families of sections -/

namespace Modules

variable {I : Type u}

/-- The `j`-th projection of `𝒪_X^I` sends the basis section `eᵢ` to `δᵢⱼ`. -/
lemma freeProj_app_freeBasis [DecidableEq I] (i j : I) (V : Opens X) :
    (freeProj j).val.app (op V) (freeBasis (X := X) i V) =
      if i = j then (1 : X.presheaf.obj (op V)) else 0 := by
  rw [freeBasis_eq]
  change (SheafOfModules.ιFree (R := X.ringCatSheaf) i ≫ freeProj j).val.app (op V)
    (1 : X.presheaf.obj (op V)) = _
  rw [ιFree_freeProj]
  split_ifs
  · rfl
  · rfl

/-- The `j`-th projection of `𝒪_X^I` sends `∑ᵢ aᵢ eᵢ` to `aⱼ`. -/
lemma freeProj_app_sum_smul_freeBasis [Fintype I] [DecidableEq I] (j : I) (V : Opens X)
    (a : I → X.presheaf.obj (op V)) :
    (freeProj j).val.app (op V) (∑ i, a i • freeBasis (X := X) i V) = a j := by
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans ((Finset.sum_ite_eq' Finset.univ j a).trans
    (by simp))
  change (freeProj j).val.app (op V) (a i • freeBasis i V) = if i = j then a i else 0
  rw [app_smul, freeProj_app_freeBasis]
  split_ifs
  · exact mul_one (a i)
  · exact smul_zero (a i)

/-- Sections of `𝒪_X^I` over `V` are the families `I → 𝒪_X(V)`, through `a ↦ ∑ᵢ aᵢ eᵢ`. -/
def freeSectionsPiEquiv [Fintype I] (V : Opens X) :
    (I → X.presheaf.obj (op V)) ≃ₗ[X.presheaf.obj (op V)] (freeModule X I).presheaf.obj (op V) :=
  LinearEquiv.ofBijective (Fintype.linearCombination _ fun i ↦ freeBasis i V)
    ⟨fun a b h ↦ by
      classical
      funext j
      have h' := congrArg ((freeProj j).val.app (op V)) h
      simp only [Fintype.linearCombination_apply] at h'
      rwa [freeProj_app_sum_smul_freeBasis, freeProj_app_sum_smul_freeBasis] at h',
    fun f ↦ by
      obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeBasis V f
      exact ⟨a, rfl⟩⟩

lemma freeSectionsPiEquiv_apply [Fintype I] (V : Opens X) (a : I → X.presheaf.obj (op V)) :
    freeSectionsPiEquiv V a = ∑ i, a i • freeBasis (X := X) i V :=
  rfl

/-- Restriction of `∑ᵢ aᵢ eᵢ` is `∑ᵢ aᵢ|_{V'} eᵢ`. -/
lemma freeSectionsPiEquiv_res [Fintype I] {V V' : Opens X} (h : V' ≤ V)
    (a : I → X.presheaf.obj (op V)) :
    (freeModule X I).presheaf.map (homOfLE h).op (freeSectionsPiEquiv V a) =
      freeSectionsPiEquiv V' (fun i ↦ X.presheaf.map (homOfLE h).op (a i)) := by
  rw [freeSectionsPiEquiv_apply, freeSectionsPiEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Modules.map_smul]
  congr 1
  exact (SheafOfModules.freeSection (R := X.ringCatSheaf) i).2 (homOfLE h).op

end Modules

/-! ### The covering module over an evenly covered open -/

variable {E : Type u} [TopologicalSpace E] {p : C(E, X.carrier)}

namespace CoveringSheets

open Modules

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Fintype I]
  (D : CoveringSheets p I)

/-- Over an open `V` of the evenly covered open `W`, sections of `𝒪_X^I` are sections of
`p_* p⁻¹ 𝒪_X`: `∑ᵢ aᵢ eᵢ ↦ (e ↦ (a_{i(e)})_{p(e)})`. -/
def freeEquiv {V : Opens X.carrier} (hV : V ≤ D.W) :
    (freeModule X I).presheaf.obj (op V) ≃ₗ[X.presheaf.obj (op V)] coveringSections p V :=
  (freeSectionsPiEquiv V).symm.trans (D.trivEquiv hV)

lemma freeEquiv_res {V V' : Opens X.carrier} (hV : V ≤ D.W) (h : V' ≤ V)
    (s : (freeModule X I).presheaf.obj (op V)) :
    D.freeEquiv (h.trans hV) ((freeModule X I).presheaf.map (homOfLE h).op s) =
      coveringRes p h (D.freeEquiv hV s) := by
  obtain ⟨a, rfl⟩ := (freeSectionsPiEquiv V).surjective s
  rw [freeSectionsPiEquiv_res]
  simp only [freeEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, trivEquiv_apply]
  exact (D.coveringRes_triv hV h a).symm

/-- **The covering module is free over an evenly covered open**: on the slice site over `W`,
`𝒪_X^I ≅ p_* p⁻¹ 𝒪_X`. -/
def freeOverIso :
    (freeModule X I).over D.W ≅ (coveringModule p).over D.W :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    _root_.PresheafOfModules.isoMk
      (fun V ↦ (D.freeEquiv (leOfHom V.unop.hom)).toModuleIso)
      (fun V V' f ↦ by
        ext s
        exact D.freeEquiv_res (leOfHom V.unop.hom) (leOfHom f.unop.left) s)

end CoveringSheets

variable (p)

/-- The `𝒪_X`-algebra `p_* p⁻¹ 𝒪_X` of a covering map with finite fibres is of finite
presentation (it is locally free of finite rank). -/
theorem isFinitePresentation_coveringModule (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    SheafOfModules.IsFinitePresentation.{u} (coveringModule p) := by
  have h (x : X.carrier) : ∃ W : Opens X.carrier, x ∈ W ∧
      ((coveringModule p).over W).IsFinitePresentation := by
    obtain ⟨_, D, hxD⟩ := exists_coveringSheets_of_isEvenlyCovered p (hp x)
    have := (hfin x).fintype
    exact ⟨D.W, hxD, Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{u, u, u}
      D.freeOverIso (Stacks.SheafOfModules.isFinitePresentation_over _ inferInstance D.W)⟩
  choose W hxW hW using h
  refine (Stacks.SheafOfModules.isFinitePresentation_iff_exists_cover_isFinitePresentation
    (coveringModule p)).mpr ⟨X.carrier, W, (Opens.coversTop_iff _ _).mpr ?_, hW⟩
  exact eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩

/-- The values of the sections of `p_* p⁻¹ 𝒪_X` at the points of the fibre over `x`, as a morphism
to the skyscraper module `𝒪_{X,x}^{p⁻¹(x)}` at `x`. -/
def coveringFibreSkyscraper (x : X.carrier) :
    coveringModule p ⟶ Modules.skyscraper x
      (ModuleCat.of (X.presheaf.stalk x) (p ⁻¹' {x} → X.presheaf.stalk x)) :=
  ⟨{ app V := ModuleCat.ofHom (R := X.presheaf.obj V)
        (X := (coveringModule p).val.obj V)
        (Y := Modules.skyscraperSections x
          (ModuleCat.of (X.presheaf.stalk x) (p ⁻¹' {x} → X.presheaf.stalk x)) V.unop)
        { toFun a hx t := coveringEvalFibre p hx.down t a
          map_add' a b := by
            funext hx t
            exact map_add _ _ _
          map_smul' r a := by
            funext hx t
            change coveringEvalFibre p hx.down t
                (algebraMap (X.presheaf.obj (op V.unop)) (coveringSections p V.unop) r *
                  (show coveringSections p V.unop from a)) =
              X.presheaf.germ V.unop x hx.down r * coveringEvalFibre p hx.down t a
            rw [map_mul, coveringEvalFibre_algebraMap] }
     naturality i := by
       ext a
       funext hx t
       rfl }⟩

/-- The value of `fromSkyscraper` of `coveringFibreSkyscraper` on the germ of a section. -/
lemma fromSkyscraper_coveringFibreSkyscraper_germ (x : X.carrier) (V : Opens X.carrier)
    (hx : x ∈ V) (a : (coveringModule p).presheaf.obj (op V)) :
    (Modules.fromSkyscraper x (coveringFibreSkyscraper p x)).hom
        ((coveringModule p).presheaf.germ V x hx a) =
      fun t ↦ coveringEvalFibre p hx t (coveringModuleSectionsEquiv p V a) :=
  Modules.fromSkyscraperAddHom_germ x (coveringFibreSkyscraper p x) V hx a

/-- The stalk of `p_* p⁻¹ 𝒪_X` at `x`, for a covering map with finite fibres: the map sending the
germ of a section `a` to the family `(a(t))_{t ∈ p⁻¹(x)}` of its values in `𝒪_{X,x}` is an
`𝒪_{X,x}`-linear bijection onto `𝒪_{X,x}^{p⁻¹(x)}`. -/
theorem exists_coveringStalkEquiv (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (x : X.carrier) :
    ∃ L : (coveringModule p).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        (p ⁻¹' {x} → X.presheaf.stalk x),
      ∀ (V : Opens X.carrier) (hx : x ∈ V) (a : (coveringModule p).presheaf.obj (op V)),
        L ((coveringModule p).presheaf.germ V x hx a) =
          fun t ↦ coveringEvalFibre p hx t (coveringModuleSectionsEquiv p V a) := by
  classical
  obtain ⟨_, D, hxW⟩ := exists_coveringSheets_of_isEvenlyCovered p (hp x)
  have := (hfin x).fintype
  have hT (t : p ⁻¹' {x}) : p t.1 ∈ D.W := by
    rw [show p t.1 = x from t.2]
    exact hxW
  let L₀ := (Modules.fromSkyscraper x (coveringFibreSkyscraper p x)).hom
  -- the germs at `x` of the idempotent sections `1_{Oᵢ}` of the sheets
  let m (i : p ⁻¹' {x}) : (coveringModule p).presheaf.stalk x :=
    (coveringModule p).presheaf.germ D.W x hxW
      ((coveringModuleSectionsEquiv p D.W).symm (D.triv le_rfl fun j ↦ if i = j then 1 else 0))
  have hdecomp (V : Opens X.carrier) (hV : V ≤ D.W) (hx : x ∈ V)
      (f : p ⁻¹' {x} → X.presheaf.obj (op V)) :
      (coveringModule p).presheaf.germ V x hx
        ((coveringModuleSectionsEquiv p V).symm (D.triv hV f)) =
        ∑ i, X.presheaf.germ V x hx (f i) • m i := by
    rw [LinearMap.pi_apply_eq_sum_univ (D.triv hV) f, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    erw [Modules.germ_smul]
    congr 1
    have h : D.triv hV (fun j ↦ if i = j then 1 else 0) =
        coveringRes p hV (D.triv le_rfl fun j ↦ if i = j then 1 else 0) := by
      rw [D.coveringRes_triv le_rfl hV]
      congr 1
      funext j
      split_ifs
      · exact (map_one _).symm
      · exact (map_zero _).symm
    rw [h]
    exact TopCat.Presheaf.germ_res_apply _ (homOfLE hV) x hx _
  have hLm (i : p ⁻¹' {x}) : L₀ (m i) = fun t ↦ if i = D.idx t.1 (hT t) then 1 else 0 := by
    refine (fromSkyscraper_coveringFibreSkyscraper_germ p x D.W hxW _).trans (funext fun t ↦ ?_)
    rw [LinearEquiv.apply_symm_apply, D.coveringEvalFibre_triv le_rfl hxW t _ (hT t)]
    split_ifs
    · exact map_one _
    · exact map_zero _
  have hinj : Function.Injective L₀ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨V, hVW, hxV, a, rfl⟩ := (coveringModule p).presheaf.exists_le_germ_eq s hxW
    obtain ⟨f, hf⟩ := D.surjective_triv hVW (coveringModuleSectionsEquiv p V a)
    have ha : a = (coveringModuleSectionsEquiv p V).symm (D.triv hVW f) := by
      rw [hf, LinearEquiv.symm_apply_apply]
    have hs' := (fromSkyscraper_coveringFibreSkyscraper_germ p x V hxV a).symm.trans hs
    rw [ha, hdecomp V hVW hxV f]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsec : D.sec i x hxW ∈ p ⁻¹' {x} := D.p_sec i x hxW
    have h0 := congrFun hs' ⟨_, hsec⟩
    rw [← hf, D.coveringEvalFibre_triv hVW hxV _ f (hT _), D.idx_sec] at h0
    rw [h0]
    exact zero_smul _ (m i)
  have hsurj : Function.Surjective L₀ := by
    intro c
    refine ⟨∑ t, c t • m (D.idx t.1 (hT t)), ?_⟩
    rw [map_sum]
    funext t'
    rw [Finset.sum_apply, Finset.sum_eq_single t']
    · rw [map_smul, hLm]
      simp
    · intro t _ ht
      have hne : D.idx t.1 (hT t) ≠ D.idx t'.1 (hT t') := fun h ↦ ht (Subtype.ext
        (D.eq_of_idx_eq ((show p t.1 = x from t.2).trans (show p t'.1 = x from t'.2).symm)
          _ _ h))
      rw [map_smul, hLm]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact ⟨LinearEquiv.ofBijective L₀ ⟨hinj, hsurj⟩, fun V hx a ↦
    fromSkyscraper_coveringFibreSkyscraper_germ p x V hx a⟩

end AlgebraicGeometry.LocallyRingedSpace
