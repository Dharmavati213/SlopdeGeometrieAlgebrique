/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperPencil

/-!
# SGA 1, Exposé XII, 4.4: multiplying an analytic sheaf by a function with poles

Let `X` be proper over `ℂ`, `I` an ideal sheaf, `U` the complement of its support and `f` a function
on `U`, given as a map `g : I^k → 𝒪_X` (multiplication by `f`). Let `𝓕` be an analytic sheaf on
`X^an` without torsion.

* `pairs g 𝓕`: the sheaf of the pairs `(m, m')` of sections of `𝓕` with `m' = f m`, that is
  `g(b) m = b m'` for all `b ∈ I^k`; `pairsFst`, `pairsSnd` are `(m, m') ↦ m` and `(m, m') ↦ m'`.
* `(m, m') ↦ m` is injective (`mono_pairsFst`), and its cokernel is killed by `I^k`
  (`killedBy_cokernel_pairsFst`).
* For a constant `c`, the kernel and the cokernel of `(m, m') ↦ m' - c m` (`pairsMap`) are killed by
  the functions `g(b) - c b`, `b ∈ I^k` (`killedBy_kernel_pairsMap`, `killedBy_cokernel_pairsMap`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Y : LocallyRingedSpace.{0}}

/-- The sum of two modules of finite presentation is of finite presentation. -/
lemma isFinitePresentation_biprod
    [Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit Y.ringCatSheaf)] (M N : Y.Modules)
    [hM : M.IsFinitePresentation] [hN : N.IsFinitePresentation] :
    (M ⊞ N).IsFinitePresentation := by
  let S : ShortComplex Y.Modules := ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) biprod.snd (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.mk (S := S) biprod.fst biprod.inr (by simp [S]) (by simp [S])
      (by simp [S])).shortExact
  have : S.X₁.IsFinitePresentation := hM
  have : S.X₃.IsFinitePresentation := hN
  exact isFinitePresentation_X₂_of_shortExact hS

/-- A germ of `M ⊕ N` is determined by its components. -/
lemma biprod_stalk_ext {M N : Y.Modules} (y : Y) (p : (M ⊞ N).presheaf.stalk y)
    (h₁ : stalkMap (biprod.fst : M ⊞ N ⟶ M) y p = 0)
    (h₂ : stalkMap (biprod.snd : M ⊞ N ⟶ N) y p = 0) : p = 0 := by
  have e : stalkMap (𝟙 (M ⊞ N)) y p = p := congrArg (fun k ↦ k.hom p) ((stalkFunctor y).map_id _)
  have e' : stalkMap (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N) y p =
      stalkMap (biprod.fst ≫ biprod.inl : M ⊞ N ⟶ M ⊞ N) y p +
        stalkMap (biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N) y p := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalkFunctor (X := Y) y)
    have := Functor.additive_of_preservesBinaryBiproducts (stalkFunctor (X := Y) y)
    exact congrArg (fun k ↦ k.hom p) ((stalkFunctor y).map_add (f := biprod.fst ≫ biprod.inl)
      (g := (biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N)))
  rw [← e, ← biprod.total, e', stalkMap_comp_apply, stalkMap_comp_apply, h₁, h₂, map_zero, map_zero,
    add_zero]

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  {I : X.IdealSheafData} {k : ℕ} (g : idealPow I k ⟶ structureModule X)
  (𝓕 : (analyticSpace X).Modules)

/-- The pairs `(m, m')` of sections of `𝓕` with `g(b) m = b m'` for all `b ∈ I^k`. -/
def pairs : (analyticSpace X).Modules :=
  kernel (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕))

/-- `(m, m') ↦ m`. -/
def pairsFst : pairs g 𝓕 ⟶ 𝓕 := kernel.ι (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕)) ≫ biprod.fst

/-- `(m, m') ↦ m'`. -/
def pairsSnd : pairs g 𝓕 ⟶ 𝓕 := kernel.ι (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕)) ≫ biprod.snd

instance isFinitePresentation_anPow : ((analytification X).obj (idealPow I k)).IsFinitePresentation
    :=
  have : IsNoetherian X := isNoetherian_of_isProper
  have := isCoherent_idealPow I k
  isFinitePresentation_analytification _

lemma isFinitePresentation_pairs [𝓕.IsFinitePresentation] : (pairs g 𝓕).IsFinitePresentation := by
  have := isFinitePresentation_biprod 𝓕 𝓕
  have := isFinitePresentation_sheafHom ((analytification X).obj (idealPow I k)) 𝓕
  exact isFinitePresentation_kernel _

lemma pairsFst_comp_act : pairsFst g 𝓕 ≫ act g 𝓕 = pairsSnd g 𝓕 ≫ act (powι I k) 𝓕 := by
  have h := kernel.condition (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕))
  have e : biprod.desc (act g 𝓕) (-act (powι I k) 𝓕) =
      biprod.fst ≫ act g 𝓕 - biprod.snd ≫ act (powι I k) 𝓕 := by
    rw [biprod.desc_eq, Preadditive.comp_neg, sub_eq_add_neg]
  have h' : kernel.ι (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕)) ≫
      (biprod.fst ≫ act g 𝓕 - biprod.snd ≫ act (powι I k) 𝓕) = 0 :=
    (congrArg (fun z ↦ kernel.ι (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕)) ≫ z) e).symm.trans h
  rw [Preadditive.comp_sub, sub_eq_zero] at h'
  rw [pairsFst, pairsSnd, Category.assoc, Category.assoc]
  exact h'

/-- In a pair, `g(b) m = b m'`. -/
lemma smul_pairsFst (x : analyticSpace X) (μ : (pairs g 𝓕).presheaf.stalk x)
    (b : ((analytification X).obj (idealPow I k)).presheaf.stalk x) :
    anEval g x b • stalkMap (pairsFst g 𝓕) x μ =
      anEval (powι I k) x b • stalkMap (pairsSnd g 𝓕) x μ := by
  rw [← homStalkMap_act, ← homStalkMap_act, ← stalkMap_comp_apply, ← stalkMap_comp_apply,
    pairsFst_comp_act]

/-- A pair is determined by its two components. -/
lemma pairs_ext (x : analyticSpace X) (μ : (pairs g 𝓕).presheaf.stalk x)
    (h₁ : stalkMap (pairsFst g 𝓕) x μ = 0) (h₂ : stalkMap (pairsSnd g 𝓕) x μ = 0) : μ = 0 := by
  apply injective_stalkMap_of_mono (kernel.ι (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕))) x
  rw [map_zero]
  refine biprod_stalk_ext x _ ?_ ?_
  · rw [← stalkMap_comp_apply]
    exact h₁
  · rw [← stalkMap_comp_apply]
    exact h₂

/-- For a germ `m` of `𝓕` and `b ∈ I^k`, the pair `(b m, g(b) m)`. -/
lemma exists_pairs (x : analyticSpace X)
    (b : ((analytification X).obj (idealPow I k)).presheaf.stalk x) (m : 𝓕.presheaf.stalk x) :
    ∃ μ : (pairs g 𝓕).presheaf.stalk x,
      stalkMap (pairsFst g 𝓕) x μ = anEval (powι I k) x b • m ∧
        stalkMap (pairsSnd g 𝓕) x μ = anEval g x b • m := by
  let p : (𝓕 ⊞ 𝓕).presheaf.stalk x :=
    stalkMap biprod.inl x (anEval (powι I k) x b • m) + stalkMap biprod.inr x (anEval g x b • m)
  have hdesc : stalkMap (biprod.desc (act g 𝓕) (-act (powι I k) 𝓕)) x p = 0 := by
    have hneg : ∀ t, stalkMap (-act (powι I k) 𝓕) x t = -stalkMap (act (powι I k) 𝓕) x t := by
      intro t
      have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
        (stalkFunctor (X := analyticSpace X) x)
      have := Functor.additive_of_preservesBinaryBiproducts (stalkFunctor (X := analyticSpace X) x)
      exact congrArg (fun k ↦ k.hom t) ((stalkFunctor x).map_neg (f := act (powι I k) 𝓕))
    rw [map_add, ← stalkMap_comp_apply, ← stalkMap_comp_apply, biprod.inl_desc, biprod.inr_desc,
      hneg, add_neg_eq_zero]
    apply (bijective_homStalkMap _ _ x).1
    refine LinearMap.ext fun b' ↦ ?_
    rw [homStalkMap_act, homStalkMap_act, smul_smul, smul_smul, anEval_mul_comm g (powι I k) x b' b]
  obtain ⟨μ, hμ⟩ := exists_kernel_ι_stalkMap_eq _ x p hdesc
  have h : ∀ t : 𝓕.presheaf.stalk x, stalkMap (𝟙 𝓕) x t = t := fun t ↦
    congrArg (fun k ↦ k.hom t) ((stalkFunctor x).map_id _)
  refine ⟨μ, ?_, ?_⟩
  · refine (stalkMap_comp_apply _ _ x μ).trans ((congrArg _ hμ).trans ?_)
    rw [map_add, ← stalkMap_comp_apply, ← stalkMap_comp_apply, biprod.inl_fst, biprod.inr_fst,
      stalkMap_zero_apply, add_zero, h]
  · refine (stalkMap_comp_apply _ _ x μ).trans ((congrArg _ hμ).trans ?_)
    rw [map_add, ← stalkMap_comp_apply, ← stalkMap_comp_apply, biprod.inl_snd, biprod.inr_snd,
      stalkMap_zero_apply, zero_add, h]

variable {𝓕}

/-- If `b t = 0` for all `b ∈ I^k` and `𝓕` has no torsion, then `t = 0`. -/
lemma eq_zero_of_forall_anEval (h𝓕 : IsTorsionFree I 𝓕) (x : analyticSpace X)
    (t : 𝓕.presheaf.stalk x) (ht : ∀ b, anEval (powι I k) x b • t = 0) : t = 0 := by
  refine h𝓕.eq_zero k x t fun a ha ↦ ?_
  have ha' : a ∈ LinearMap.range (anEval (powι I k) x) := by
    rw [range_anEval_pow]
    exact ha
  obtain ⟨b, rfl⟩ := ha'
  exact ht b

/-- `(m, m') ↦ m` is injective, for `𝓕` without torsion. -/
lemma mono_pairsFst (h𝓕 : IsTorsionFree I 𝓕) : Mono (pairsFst g 𝓕) := by
  refine (mono_iff_stalkFunctor_map_mono _).mpr fun x ↦ (ModuleCat.mono_iff_injective _).mpr
    ((injective_iff_map_eq_zero _).mpr fun μ hμ ↦ ?_)
  change stalkMap (pairsFst g 𝓕) x μ = 0 at hμ
  refine pairs_ext g 𝓕 x μ hμ (eq_zero_of_forall_anEval (k := k) h𝓕 x _ fun b ↦ ?_)
  rw [← smul_pairsFst, hμ, smul_zero]

/-- The cokernel of `(m, m') ↦ m` is killed by `I^k`. -/
lemma killedBy_cokernel_pairsFst : KilledBy (powι I k) (cokernel (pairsFst g 𝓕)) := by
  refine (killedBy_iff _ _).mpr fun x b t ↦ ?_
  obtain ⟨m, rfl⟩ := surjective_stalkMap_of_epi (cokernel.π (pairsFst g 𝓕)) x t
  obtain ⟨μ, hμ, -⟩ := exists_pairs g 𝓕 x b m
  rw [← _root_.map_smul, ← hμ, ← stalkMap_comp_apply, cokernel.condition, stalkMap_zero_apply]

variable (𝓕)

/-- `(m, m') ↦ m' - c m`. -/
def pairsMap (c : ℂ) : pairs g 𝓕 ⟶ 𝓕 :=
  pairsSnd g 𝓕 - pairsFst g 𝓕 ≫ smulEnd 𝓕 (anConstHom X c)

/-- The map `b ↦ g(b) - c b`, `I^k → 𝒪_X`. -/
def subCst (c : ℂ) : idealPow I k ⟶ structureModule X :=
  g - powι I k ≫ cst c (structureModule X)

/-- The germ of a constant. -/
def cstGerm (c : ℂ) (x : analyticSpace X) : (analyticSpace X).presheaf.stalk x :=
  (analyticSpace X).presheaf.germ ⊤ x trivial (anConstHom X c)

lemma stalkMap_smulEnd (c : ℂ) (x : analyticSpace X) (t : 𝓕.presheaf.stalk x) :
    stalkMap (smulEnd 𝓕 (anConstHom X c)) x t = cstGerm c x • t := by
  obtain ⟨V, hxV, t, rfl⟩ := 𝓕.presheaf.exists_germ_eq t
  refine (stalkMap_germ _ x V hxV t).trans ?_
  refine (Modules.germ_smul 𝓕 x V hxV
    ((analyticSpace X).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (anConstHom X c)) t).trans ?_
  rw [TopCat.Presheaf.germ_res_apply]
  rfl

lemma stalkMap_sub_apply {𝓐 𝓑 : (analyticSpace X).Modules} (a b : 𝓐 ⟶ 𝓑) (x : analyticSpace X)
    (t : 𝓐.presheaf.stalk x) : stalkMap (a - b) x t = stalkMap a x t - stalkMap b x t := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (stalkFunctor (X := analyticSpace X) x)
  have := Functor.additive_of_preservesBinaryBiproducts (stalkFunctor (X := analyticSpace X) x)
  exact congrArg (fun k ↦ k.hom t) ((stalkFunctor x).map_sub (f := a) (g := b))

lemma stalkMap_pairsMap (c : ℂ) (x : analyticSpace X) (μ : (pairs g 𝓕).presheaf.stalk x) :
    stalkMap (pairsMap g 𝓕 c) x μ =
      stalkMap (pairsSnd g 𝓕) x μ - cstGerm c x • stalkMap (pairsFst g 𝓕) x μ := by
  rw [pairsMap, stalkMap_sub_apply, stalkMap_comp_apply, stalkMap_smulEnd]

lemma anEval_comp_cst {E : X.Modules} (u : E ⟶ unitModule X) (c : ℂ) (x : analyticSpace X)
    (b : ((analytification X).obj E).presheaf.stalk x) :
    anEval (u ≫ cst c (unitModule X)) x b = cstGerm c x * anEval u x b := by
  have e : anUnitHom (u ≫ cst c (unitModule X)) = anUnitHom u ≫ smulEnd _ (anConstHom X c) := by
    rw [anUnitHom, Functor.map_comp, analytification_map_cst, Category.assoc, anUnitHom,
      Category.assoc, comp_smulEnd]
  rw [anEval, e, LinearMap.comp_apply]
  refine (congrArg (stalkUnitLinearEquiv x) ((stalkMap_comp_apply _ _ x b).trans
    (stalkMap_smulEnd _ c x _))).trans ?_
  exact _root_.map_smul (stalkUnitLinearEquiv x) _ _

lemma anEval_sub {E : X.Modules} (u v : E ⟶ unitModule X) (x : analyticSpace X)
    (b : ((analytification X).obj E).presheaf.stalk x) :
    anEval (u - v) x b = anEval u x b - anEval v x b := by
  have e : anUnitHom (u - v) = anUnitHom u - anUnitHom v := by
    rw [anUnitHom, Functor.map_sub, Preadditive.sub_comp, anUnitHom, anUnitHom]
  rw [anEval, e, LinearMap.comp_apply]
  refine (congrArg (stalkUnitLinearEquiv x) (stalkMap_sub_apply _ _ x b)).trans ?_
  exact map_sub (stalkUnitLinearEquiv x) _ _

lemma anEval_subCst (c : ℂ) (x : analyticSpace X)
    (b : ((analytification X).obj (idealPow I k)).presheaf.stalk x) :
    anEval (subCst g c) x b = anEval g x b - cstGerm c x * anEval (powι I k) x b := by
  rw [subCst, anEval_sub, ← anEval_comp_cst]

/-- The cokernel of `(m, m') ↦ m' - c m` is killed by the functions `g(b) - c b`. -/
lemma killedBy_cokernel_pairsMap (c : ℂ) :
    KilledBy (subCst g c) (cokernel (pairsMap g 𝓕 c)) := by
  refine (killedBy_iff _ _).mpr fun x b t ↦ ?_
  obtain ⟨m, rfl⟩ := surjective_stalkMap_of_epi (cokernel.π (pairsMap g 𝓕 c)) x t
  obtain ⟨μ, hμ₁, hμ₂⟩ := exists_pairs g 𝓕 x b m
  have h : stalkMap (pairsMap g 𝓕 c) x μ = anEval (subCst g c) x b • m := by
    rw [stalkMap_pairsMap, hμ₁, hμ₂, anEval_subCst, sub_smul, mul_smul]
  rw [← _root_.map_smul, ← h, ← stalkMap_comp_apply, cokernel.condition, stalkMap_zero_apply]

variable {𝓕}

/-- The kernel of `(m, m') ↦ m' - c m` is killed by the functions `g(b) - c b`, for `𝓕` without
torsion. -/
lemma killedBy_kernel_pairsMap (h𝓕 : IsTorsionFree I 𝓕) (c : ℂ) :
    KilledBy (subCst g c) (kernel (pairsMap g 𝓕 c)) := by
  have := mono_pairsFst g h𝓕
  refine (killedBy_iff _ _).mpr fun x b n ↦ ?_
  apply injective_stalkMap_of_mono (kernel.ι (pairsMap g 𝓕 c)) x
  apply injective_stalkMap_of_mono (pairsFst g 𝓕) x
  rw [map_zero, map_zero]
  set μ := stalkMap (kernel.ι (pairsMap g 𝓕 c)) x n with hμ
  have h := stalkMap_kernel_ι (pairsMap g 𝓕 c) x n
  rw [← hμ, stalkMap_pairsMap, sub_eq_zero] at h
  rw [_root_.map_smul, _root_.map_smul, ← hμ, anEval_subCst, sub_smul, smul_pairsFst, h, mul_comm,
    mul_smul, sub_self]

end AnalyticGluing

end SGA.SGA1.ExposeXII
