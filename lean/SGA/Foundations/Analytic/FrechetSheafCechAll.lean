/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FrechetSheafCech

/-!
# Finiteness of `Hᵖ` from Fréchet structures on sections (Cartan–Serre, all degrees)

`SGA.Foundations.Analytic.FrechetSheafCech` proves the theorem of Cartan and Serre in degree one
from covers by `H¹`-acyclic opens. Here is the version in every degree, for Leray covers: let `F`
be a sheaf of complex vector spaces on a space `X` with a family of section functionals `J`
(`TopCat.Sheaf.SectionFunctionals`) such that every `F(W)` has an admissible (Fréchet) topology, the
restriction maps are continuous and `F(U) → F(V)` is compact whenever `closure V ⊆ U`. If
`U₁, …, Uₙ` and `V₁, …, Vₙ` are open covers of `X` with `closure Vᵢ ⊆ Uᵢ` for which `F` is
Leray-acyclic, then `Hᵖ(X, F)` is finite-dimensional for every `p`
(`TopCat.Sheaf.SectionFunctionals.module_finite_H'`).

* `TopCat.Sheaf.exists_eq_cechRefine_add_cechD_of_isLerayAcyclic`: if `F` is Leray-acyclic for
  two finite covers `V i ≤ U i`, every Čech cocycle of `V` of degree `≥ 1` is the restriction of a
  cocycle of `U` up to a coboundary (dimension shifting).
* `TopCat.Sheaf.cechCocyclesToH'`: the class in `Hᵖ(W, F)` of a Čech cocycle of a Leray cover of
  `W`; it is onto, natural in `F` and vanishes on coboundaries.

Reference: H. Cartan, J.-P. Serre, *Un théorème de finitude concernant les variétés analytiques
compactes*, C. R. Acad. Sci. Paris 237 (1953), 128–130.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology TopCat.Presheaf

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

section Refine

variable [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- If `F` is Leray-acyclic for two finite families `V i ≤ U i` with the same union, every Čech
cocycle of `V` of degree `p + 1` is the restriction of a cocycle of `U` up to a coboundary.
(For `p = 0` this is `exists_eq_cechRefine_add_cechD`.) -/
theorem exists_eq_cechRefine_add_cechD_of_isLerayAcyclic {n : ℕ} {U V : Fin n → Opens X}
    (hVU : ∀ i, V i ≤ U i) {W : Opens X} (hU : ⨆ i, U i = W) (hV : ⨆ i, V i = W) (p : ℕ)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hUF : IsLerayAcyclic U F) (hVF : IsLerayAcyclic V F) (d : CechCochain V F.obj (p + 1))
    (hd : cechD V F.obj (p + 1) d = 0) :
    ∃ c : CechCochain U F.obj (p + 1), cechD U F.obj (p + 1) c = 0 ∧
      ∃ b : CechCochain V F.obj p,
        d = cechRefine F.obj id hVU (p + 1) c + cechD V F.obj p b := by
  induction p generalizing F with
  | zero =>
    refine exists_eq_cechRefine_add_cechD F U hU id hVU hV (fun i ↦ ?_) d hd
    have h := hUF.subsingleton_H' (fun _ : Fin 1 ↦ i) 0
    have e : cechOpen U (fun _ : Fin 1 ↦ i) = U i :=
      le_antisymm (cechOpen_le U (fun _ : Fin 1 ↦ i) 0) (le_iInf fun _ ↦ le_rfl)
    rw [e] at h
    exact h
  | succ p ih =>
    have hS := injSeq_shortExact F
    have hI := cechComplex_exactAt_of_injective (injSeq F).X₂ V (p + 1)
    rw [cechComplex_exactAt_succ_iff] at hI
    obtain ⟨y, hy⟩ := hI (cechCochainMap V (injSeq F).f.hom (p + 2) d)
      (by rw [cechD_cechCochainMap, hd, map_zero])
    obtain ⟨c', hc', b', hb'⟩ := ih (injSeq F).X₃ hUF.injSeqX₃ hVF.injSeqX₃
      (cechCochainMap V (injSeq F).g.hom (p + 1) y)
      (by rw [cechD_cechCochainMap, hy, cechCochainMap_g_f])
    choose C hC using fun x ↦ surjective_app_of_subsingleton_H'_one hS _
      (hUF.subsingleton_H' (m := p + 1) x 0) (c' x)
    choose B hB using fun x ↦ surjective_app_of_subsingleton_H'_one hS _
      (hVF.subsingleton_H' (m := p) x 0) (b' x)
    have hC' : cechCochainMap U (injSeq F).g.hom (p + 1) C = c' := funext hC
    have hB' : cechCochainMap V (injSeq F).g.hom p B = b' := funext hB
    obtain ⟨c, hc⟩ := exists_cechCochainMap_eq hS U (p + 2) (cechD U (injSeq F).X₂.obj (p + 1) C)
      (by rw [← cechD_cechCochainMap, hC', hc'])
    obtain ⟨b, hb⟩ := exists_cechCochainMap_eq hS V (p + 1)
      (y - cechRefine (injSeq F).X₂.obj id hVU (p + 1) C - cechD V (injSeq F).X₂.obj p B) (by
        rw [map_sub, map_sub, cechRefine_cechCochainMap, ← cechD_cechCochainMap, hC', hB', hb']
        abel)
    refine ⟨c, cechCochainMap_injective hS U (p + 3) ?_, b,
      cechCochainMap_injective hS V (p + 2) ?_⟩
    · rw [← cechD_cechCochainMap, hc, cechD_cechD, map_zero]
    · rw [map_add, cechRefine_cechCochainMap, hc, ← cechD_cechCochainMap, hb, map_sub, map_sub,
        cechD_cechD, cechD_cechRefine, hy]
      abel

end Refine

section Class

variable {n : ℕ} (U : Fin n → Opens X)
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- The inclusion of the Čech cocycles in the cochains, as a morphism of abelian groups. -/
def cechCocyclesHom (p : ℕ) :
    AddCommGrpCat.of (cechCocycles U F.obj p) ⟶ (cechComplex U F.obj).X p :=
  AddCommGrpCat.ofHom (cechCocycles U F.obj p).subtype

lemma cechCocyclesHom_comp_d (p : ℕ) :
    cechCocyclesHom U F p ≫ (cechComplex U F.obj).d p (p + 1) = 0 :=
  AddCommGrpCat.ext fun z ↦ (cechComplex_d_apply U F.obj p z.1).trans
    (mem_cechCocycles_iff.mp z.2)

/-- The class of a Čech cocycle in Čech cohomology. -/
def cechCocyclesToHomology (p : ℕ) :
    AddCommGrpCat.of (cechCocycles U F.obj p) ⟶ (cechComplex U F.obj).homology p :=
  (cechComplex U F.obj).liftCycles (cechCocyclesHom U F p) (p + 1) (by simp)
    (cechCocyclesHom_comp_d U F p) ≫ (cechComplex U F.obj).homologyπ p

lemma cechCocyclesToHomology_surjective (p : ℕ) :
    Function.Surjective (cechCocyclesToHomology U F p) := by
  intro x
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((cechComplex U F.obj).homologyπ p)).mp
    inferInstance x
  have hz : cechD U F.obj p ((cechComplex U F.obj).iCycles p z) = 0 :=
    (cechComplex_d_apply U F.obj p _).symm.trans ((ConcreteCategory.comp_apply _ _ z).symm.trans
      (congrArg (fun (f : (cechComplex U F.obj).cycles p ⟶ (cechComplex U F.obj).X (p + 1)) ↦ f z)
        ((cechComplex U F.obj).iCycles_d p (p + 1))))
  refine ⟨⟨(cechComplex U F.obj).iCycles p z, mem_cechCocycles_iff.mpr hz⟩, ?_⟩
  rw [cechCocyclesToHomology, ConcreteCategory.comp_apply]
  congr 1
  apply (AddCommGrpCat.mono_iff_injective ((cechComplex U F.obj).iCycles p)).mp inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  rfl

lemma cechCocyclesToHomology_naturality
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G)
    (p : ℕ) : cechCocyclesToHomology U F p ≫
        HomologicalComplex.homologyMap (cechComplexMap U φ.hom) p =
      AddCommGrpCat.ofHom (cechCocyclesMap U φ.hom p) ≫ cechCocyclesToHomology U G p := by
  rw [cechCocyclesToHomology, cechCocyclesToHomology, Category.assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.comp_liftCycles_assoc]
  rfl

/-- The coboundary of a cochain, as a cocycle. -/
def cechDCocycles (p : ℕ) :
    (cechComplex U F.obj).X p ⟶ AddCommGrpCat.of (cechCocycles U F.obj (p + 1)) :=
  AddCommGrpCat.ofHom (X := CechCochain U F.obj p) ((cechD U F.obj p).codRestrict _ fun b ↦
    mem_cechCocycles_iff.mpr (cechD_cechD U F.obj p b))

lemma cechDCocycles_comp (p : ℕ) :
    cechDCocycles U F p ≫ cechCocyclesToHomology U F (p + 1) = 0 := by
  have h : cechDCocycles U F p ≫ (cechComplex U F.obj).liftCycles (cechCocyclesHom U F (p + 1))
      (p + 2) (by simp) (cechCocyclesHom_comp_d U F (p + 1)) =
        (cechComplex U F.obj).toCycles p (p + 1) := by
    rw [← cancel_mono ((cechComplex U F.obj).iCycles (p + 1)), Category.assoc,
      HomologicalComplex.liftCycles_i, HomologicalComplex.toCycles_i]
    exact AddCommGrpCat.ext fun b ↦ (cechComplex_d_apply U F.obj p b).symm
  rw [cechCocyclesToHomology, reassoc_of% h]
  exact (cechComplex U F.obj).toCycles_comp_homologyπ p (p + 1)

variable [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

variable {U F}

/-- The class in `Hᵖ(⋃ Uᵢ, F)` of a Čech cocycle of a family `U` for which `F` is Leray-acyclic. -/
def cechCocyclesToH' (hF : IsLerayAcyclic U F) (p : ℕ) :
    cechCocycles U F.obj p →+ F.H' p (⨆ i, U i) :=
  (cechCocyclesToHomology U F p ≫ (cechHomologyIso p F hF).hom).hom

lemma cechCocyclesToH'_surjective (hF : IsLerayAcyclic U F) (p : ℕ) :
    Function.Surjective (cechCocyclesToH' hF p) :=
  ((cechHomologyIso p F hF).addCommGroupIsoToAddEquiv.surjective).comp
    (cechCocyclesToHomology_surjective U F p)

lemma cechCocyclesToH'_naturality
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (hF : IsLerayAcyclic U F) (hG : IsLerayAcyclic U G) (φ : F ⟶ G) (p : ℕ)
    (z : cechCocycles U F.obj p) :
    cechCocyclesToH' hG p (cechCocyclesMap U φ.hom p z) =
      CategoryTheory.Sheaf.H'.map φ p (⨆ i, U i) (cechCocyclesToH' hF p z) := by
  have h : AddCommGrpCat.ofHom (cechCocyclesMap U φ.hom p) ≫ cechCocyclesToHomology U G p ≫
        (cechHomologyIso p G hG).hom = (cechCocyclesToHomology U F p ≫
          (cechHomologyIso p F hF).hom) ≫ CategoryTheory.Sheaf.H'.map φ p (⨆ i, U i) := by
    rw [← Category.assoc, ← cechCocyclesToHomology_naturality, Category.assoc, Category.assoc,
      cechHomologyIso_naturality p hF hG φ]
  exact ConcreteCategory.congr_hom h z

lemma cechCocyclesToH'_cechD (hF : IsLerayAcyclic U F) (p : ℕ) (b : CechCochain U F.obj p) :
    cechCocyclesToH' hF (p + 1)
      ⟨cechD U F.obj p b, mem_cechCocycles_iff.mpr (cechD_cechD U F.obj p b)⟩ = 0 := by
  have h : cechDCocycles U F p ≫ cechCocyclesToHomology U F (p + 1) ≫
      (cechHomologyIso (p + 1) F hF).hom = 0 := by
    rw [reassoc_of% (cechDCocycles_comp U F p), Limits.zero_comp]
  exact ConcreteCategory.congr_hom h b

end Class

namespace SectionFunctionals

variable [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

variable {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  [∀ W : Opens X, Module ℂ (F.obj.obj (op W))] (J : SectionFunctionals F)

/-- The finiteness argument, with the source `B` of the coboundaries left open (`B = 0` in degree
`0`, `B = Č^{p-1}(V, F)` in degree `p ≥ 1`). -/
theorem module_finite_H'_of_coprod
    (hall : ∀ W : Opens X, J.HasAdmissible W)
    (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    (hcpt : ∀ {U V : Opens X} (h : V ≤ U), closure (V : Set X) ⊆ U →
      IsCompactOperator (J.resSec h))
    {n : ℕ} {U V : Fin n → Opens X} (hVU : ∀ i, V i ≤ U i)
    (hcl : ∀ i, closure (V i : Set X) ⊆ U i)
    (hVF : IsLerayAcyclic V F) (p : ℕ)
    {B : Type*} [AddCommGroup B] [Module ℂ B] [Module ℝ B] [IsScalarTower ℝ ℂ B] [UniformSpace B]
    [IsUniformAddGroup B] [ContinuousSMul ℂ B] [FirstCountableTopology B] [CompleteSpace B]
    [LocallyConvexSpace ℝ B] (d : B →L[ℂ] J.SecCochain V p)
    (hd : ∀ b, cechD V F.obj p (d b) = 0)
    (hd' : ∀ b, cechCocyclesToH' hVF p ⟨d b, mem_cechCocycles_iff.mpr (hd b)⟩ = 0)
    (hsurj : ∀ z : CechCochain V F.obj p, cechD V F.obj p z = 0 →
      ∃ c : CechCochain U F.obj p, cechD U F.obj p c = 0 ∧
        ∃ b : B, z = cechRefine F.obj id hVU p c + (show CechCochain V F.obj p from d b))
    (θ : ℂ → (F ⟶ F))
    (hθ : ∀ (c : ℂ) (W : Opens X) (x : F.obj.obj (op W)), (θ c).hom.app (op W) x = c • x)
    [Module ℂ (F.H' p (⨆ i, V i))]
    (hmod : ∀ (c : ℂ) (y : F.H' p (⨆ i, V i)),
      c • y = CategoryTheory.Sheaf.H'.map (θ c) p (⨆ i, V i) y) :
    Module.Finite ℂ (F.H' p (⨆ i, V i)) := by
  have hT2 : ∀ W : Opens X, T2Space (J.Sec W) := fun W ↦ J.t2Space (hall W)
  let A := LinearMap.ker (J.cechDCLM U hcont p : J.SecCochain U p →ₗ[ℂ] J.SecCochain U (p + 1))
  let Z := LinearMap.ker (J.cechDCLM V hcont p : J.SecCochain V p →ₗ[ℂ] J.SecCochain V (p + 1))
  have hA : IsClosed (A : Set (J.SecCochain U p)) := (J.cechDCLM U hcont p).isClosed_ker
  have hZ : IsClosed (Z : Set (J.SecCochain V p)) := (J.cechDCLM V hcont p).isClosed_ker
  have : CompleteSpace A := hA.completeSpace_coe
  have : CompleteSpace Z := hZ.completeSpace_coe
  have hrZ : ∀ a : A, J.cechRefineCLM hcont hVU p (A.subtypeL a) ∈ Z := fun a ↦ by
    have ha : cechD U F.obj p a.1 = 0 := LinearMap.mem_ker.1 a.2
    exact LinearMap.mem_ker.2 ((cechD_cechRefine F.obj id hVU a.1).trans
      ((congrArg (cechRefine F.obj id hVU (p + 1)) ha).trans (map_zero _)))
  let r : A →L[ℂ] Z := ((J.cechRefineCLM hcont hVU p).comp A.subtypeL).codRestrict Z hrZ
  let d' : B →L[ℂ] Z := d.codRestrict Z fun b ↦ LinearMap.mem_ker.2 (hd b)
  have hr : IsCompactOperator r :=
    ((J.isCompactOperator_cechRefineCLM hcont hcpt hVU hcl p).comp_clm
      A.subtypeL).codRestrict hrZ hZ
  have hrd : Function.Surjective (r.coprod d') := by
    intro z
    obtain ⟨c, hc, b, hb⟩ := hsurj z.1 (LinearMap.mem_ker.1 z.2)
    exact ⟨(⟨c, LinearMap.mem_ker.2 hc⟩, b), Subtype.ext hb.symm⟩
  have hfin := ContinuousLinearMap.finiteDimensional_quotient_range_of_surjective_coprod hr hrd
  let Φ : Z →ₗ[ℂ] F.H' p (⨆ i, V i) :=
    { toFun := fun z ↦ cechCocyclesToH' hVF p
        ⟨z.1, mem_cechCocycles_iff.2 (LinearMap.mem_ker.1 z.2)⟩
      map_add' := fun z z' ↦ by
        rw [← map_add]
        rfl
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, hmod, ← cechCocyclesToH'_naturality hVF hVF]
        congr 1
        exact Subtype.ext (funext fun x ↦ (hθ c _ (z.1 x)).symm) }
  have hΦ : LinearMap.range (d' : B →ₗ[ℂ] Z) ≤ LinearMap.ker Φ := by
    rintro _ ⟨b, rfl⟩
    exact LinearMap.mem_ker.2 (hd' b)
  refine Module.Finite.of_surjective ((LinearMap.range (d' : B →ₗ[ℂ] Z)).liftQ Φ hΦ) fun y ↦ ?_
  obtain ⟨c, hc⟩ := cechCocyclesToH'_surjective hVF p y
  exact ⟨Submodule.Quotient.mk ⟨c.1, LinearMap.mem_ker.2 (mem_cechCocycles_iff.1 c.2)⟩, hc⟩

/-- **Cartan–Serre finiteness in every degree**, abstract form. Let `F` be a sheaf of complex
vector spaces on `X` with a family of section functionals `J` such that every `F(W)` has an
admissible (Fréchet) topology, the restriction maps are continuous, and `F(U) → F(V)` is a compact
operator whenever `closure V ⊆ U`. Let `V i ⊆ closure (V i) ⊆ U i` be two finite families with the
same union `W` for which `F` is Leray-acyclic (no higher cohomology on finite
intersections). Then `Hᵖ(W, F)` is finite-dimensional for every `p`, for any `ℂ`-structure
induced by a family `θ c` of endomorphisms of `F` acting on sections as `c • -`. -/
theorem module_finite_H'
    (hall : ∀ W : Opens X, J.HasAdmissible W)
    (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    (hcpt : ∀ {U V : Opens X} (h : V ≤ U), closure (V : Set X) ⊆ U →
      IsCompactOperator (J.resSec h))
    {n : ℕ} {U V : Fin n → Opens X} (hVU : ∀ i, V i ≤ U i)
    (hcl : ∀ i, closure (V i : Set X) ⊆ U i) {W : Opens X} (hU : ⨆ i, U i = W)
    (hV : ⨆ i, V i = W) (hUF : IsLerayAcyclic U F) (hVF : IsLerayAcyclic V F) (p : ℕ)
    (θ : ℂ → (F ⟶ F))
    (hθ : ∀ (c : ℂ) (W : Opens X) (x : F.obj.obj (op W)), (θ c).hom.app (op W) x = c • x)
    [Module ℂ (F.H' p W)]
    (hmod : ∀ (c : ℂ) (y : F.H' p W), c • y = CategoryTheory.Sheaf.H'.map (θ c) p W y) :
    Module.Finite ℂ (F.H' p W) := by
  subst hV
  cases p with
  | zero =>
    refine J.module_finite_H'_of_coprod hall hcont hcpt hVU hcl hVF 0 (B := PUnit.{1})
      (d := 0) (fun _ ↦ map_zero _) (fun _ ↦ map_zero _) (fun z hz ↦ ?_) θ hθ hmod
    obtain ⟨s, rfl⟩ := exists_cechAugmentation_eq V F z hz
    refine ⟨cechAugmentation U F.obj (F.obj.map (homOfLE hU.le).op s),
      cechD_cechAugmentation _ _ _, PUnit.unit, ?_⟩
    have h := cechRefine_cechAugmentation (P := F.obj) id hVU hU.le (le_refl (⨆ i, V i)) s
    rw [h, map_homOfLE_self_apply]
    exact (add_zero _).symm
  | succ p =>
    exact J.module_finite_H'_of_coprod hall hcont hcpt hVU hcl hVF (p + 1)
      (d := J.cechDCLM V hcont p) (fun b ↦ cechD_cechD V F.obj p b)
      (fun b ↦ cechCocyclesToH'_cechD hVF p b)
      (fun z hz ↦ exists_eq_cechRefine_add_cechD_of_isLerayAcyclic hVU hU rfl p F hUF hVF z hz)
      θ hθ hmod

end SectionFunctionals

end TopCat.Sheaf
