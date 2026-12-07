/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperClosed
import SGA.Foundations.Analytic.PolesFactor
import SGA.Foundations.Analytic.ModulesHomLocalLift
import SGA.Foundations.Analytic.ModulesTwistPullbackIso

/-!
# SGA 1, Exposé XII, 4.4: maps from powers of an ideal lift near every point

Let `X` be proper over `ℂ`, `I` an ideal sheaf with affine complement `U`. For every `n` there is
`m ≥ n` with the following property (`exists_forall_lift`). Let `p : 𝓑 → 𝓒` be an epimorphism of
analytic sheaves and `φ : (I^n)^an → 𝓒` a map. Then the restriction of `φ` to `(I^m)^an` lifts to
`𝓑`
on the stalk at every point.

The reason: `X` is separated, so `U` meets an affine open `V` in an affine open, and near the points
of `V` the inclusion `I^m ⊆ I^n` factors through a free module (`CohomologyAux.exists_factor`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace

/-- A map of modules which is bijective on sections over a family of opens which contains
arbitrarily
small neighbourhoods of `y` is bijective on the stalk at `y`. -/
lemma bijective_stalkMap_of_basis {Y : LocallyRingedSpace.{0}} {E F : Y.Modules} (f : E ⟶ F) (y : Y)
    (h : ∀ W : Opens Y, y ∈ W → ∃ V : Opens Y, y ∈ V ∧ V ≤ W ∧
      Function.Bijective (f.val.app (op V))) : Function.Bijective (Modules.stalkMap f y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨W, hyW, t, rfl⟩ := E.presheaf.exists_germ_eq t
    replace ht : F.presheaf.germ W y hyW (f.val.app (op W) t) = 0 :=
      (Modules.stalkMap_germ f y W hyW t).symm.trans ht
    obtain ⟨W', hyW', i, j, hW'⟩ := F.presheaf.germ_eq y hyW hyW (f.val.app (op W) t) 0
      (by rw [ht, map_zero])
    obtain ⟨V, hyV, hVW', hb⟩ := h W' hyW'
    let i' : V ⟶ W := homOfLE (hVW'.trans i.le)
    have h₀ : f.val.app (op V) (E.presheaf.map i'.op t) = 0 := by
      have e₁ : f.val.app (op V) (E.presheaf.map i'.op t) = F.presheaf.map i'.op
          (f.val.app (op W) t) := congr($((Modules.mapPresheaf f).naturality i'.op) t)
      have e₂ : F.presheaf.map i'.op (f.val.app (op W) t) =
          F.presheaf.map (homOfLE hVW').op (F.presheaf.map i.op (f.val.app (op W) t)) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      rw [e₁, e₂]
      refine (congrArg (F.presheaf.map (homOfLE hVW').op) hW').trans ?_
      rw [map_zero, map_zero]
    have h₁ : E.presheaf.map i'.op t = 0 := hb.1 (h₀.trans (map_zero _).symm)
    rw [← E.presheaf.germ_res_apply i' y hyV t, h₁, map_zero]
  · intro t
    obtain ⟨W, hyW, t, rfl⟩ := F.presheaf.exists_germ_eq t
    obtain ⟨V, hyV, hVW, hb⟩ := h W hyW
    obtain ⟨s, hs⟩ := hb.2 (F.presheaf.map (homOfLE hVW).op t)
    refine ⟨E.presheaf.germ V y hyV s, ?_⟩
    refine (Modules.stalkMap_germ f y V hyV s).trans ?_
    rw [hs]
    exact F.presheaf.germ_res_apply (homOfLE hVW) y hyV t

section Stalk

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] (x : analyticSpace X)

/-- `F ↦ (F^an)_x`. -/
def anStalk : X.Modules ⥤ ModuleCat.{0} ((analyticSpace X).presheaf.stalk x) :=
  analytification X ⋙ Modules.stalkFunctor x

/-- `(F^an)_x` is the extension of scalars of `F_y`, `y` the image of `x`. -/
def anStalkIso : anStalk x ≅ Modules.stalkFunctor (X := X.toLocallyRingedSpace)
    ((toScheme X).base x) ⋙ ModuleCat.extendScalars ((toScheme X).stalkMap x).hom :=
  Modules.pullbackStalkIso x (toScheme X)

instance : PreservesColimits (anStalk x) :=
  inferInstanceAs (PreservesColimits (Modules.pullback (toScheme X) ⋙ Modules.stalkFunctor x))

instance : (anStalk x).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (anStalk x)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- A map which is an isomorphism on the stalk at `y` is an isomorphism on the analytic stalk at
`x`. -/
lemma isIso_anStalk_map {E F : X.Modules} (f : E ⟶ F)
    (h : Function.Bijective (Modules.stalkMap (X := X.toLocallyRingedSpace) f
      ((toScheme X).base x))) : IsIso ((anStalk x).map f) := by
  have h₁ : IsIso ((Modules.stalkFunctor (X := X.toLocallyRingedSpace)
      ((toScheme X).base x)).map f) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h
  have h₂ : IsIso ((Modules.stalkFunctor (X := X.toLocallyRingedSpace) ((toScheme X).base x) ⋙
      ModuleCat.extendScalars ((toScheme X).stalkMap x).hom).map f) :=
    inferInstanceAs (IsIso ((ModuleCat.extendScalars ((toScheme X).stalkMap x).hom).map _))
  exact (NatIso.isIso_map_iff (anStalkIso x) f).mpr h₂

/-- `(𝒪_X^an)_x` is free of rank one. -/
def anStalkUnitIso : (anStalk x).obj (structureModule X) ≅
    ModuleCat.of ((analyticSpace X).presheaf.stalk x) ((analyticSpace X).presheaf.stalk x) :=
  (Modules.stalkFunctor x).mapIso (Modules.pullbackObjUnitIso (toScheme X)) ≪≫
    Modules.stalkUnitIso x

/-- A map which is bijective on sections over the affine opens in a neighbourhood of `y` is an
isomorphism on the analytic stalk at `x`. -/
lemma isIso_anStalk_map_of_affine {E F : X.Modules} (f : E ⟶ F) {V₀ : X.Opens}
    (hx : (toScheme X).base x ∈ V₀)
    (h : ∀ V : X.Opens, IsAffineOpen V → V ≤ V₀ → Function.Bijective (f.app V)) :
    IsIso ((anStalk x).map f) := by
  refine isIso_anStalk_map x f (bijective_stalkMap_of_basis (Y := X.toLocallyRingedSpace) f _
    fun W hW ↦ ?_)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show (toScheme X).base x ∈ ((V₀ ⊓ (show X.Opens from W) : X.Opens) : Set X) from ⟨hx, hW⟩)
    (Opens.isOpen _)
  exact ⟨V, hyV, fun z hz ↦ (hVW hz).2, h V hV fun z hz ↦ (hVW hz).1⟩

/-- Over the complement of the support of `A`, the powers of `A` are free. -/
lemma projective_anStalk_idealPow (A : X.IdealSheafData)
    (hx : (toScheme X).base x ∈ (A.support.compl : X.Opens)) (l : ℕ) :
    Module.Projective ((analyticSpace X).presheaf.stalk x) ((anStalk x).obj (idealPow A l)) := by
  have hiso : IsIso ((anStalk x).map (powι A l)) := by
    refine isIso_anStalk_map_of_affine x (powι A l) hx fun V _ hVA ↦ ⟨Subtype.val_injective, ?_⟩
    intro s
    have h := Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple_obj_eq_top_of_disjoint_support
        A
      l (structureModule X) (W := (A.support.compl : X.Opens)) disjoint_compl_left hVA
    exact ⟨⟨s, h.ge Submodule.mem_top⟩, rfl⟩
  exact Module.Projective.of_equiv
    (asIso ((anStalk x).map (powι A l)) ≪≫ anStalkUnitIso x).toLinearEquiv.symm

/-- Near the points where `A` is everything, `(I A)^m → I^m` is an isomorphism. -/
lemma isIso_anStalk_subPowMap {J I A : X.IdealSheafData} (hJ : J = I * A)
    (hx : (toScheme X).base x ∈ (A.support.compl : X.Opens)) (hJI : J ≤ I) (m : ℕ) :
    IsIso ((anStalk x).map (subPowMap hJI m)) := by
  refine isIso_anStalk_map_of_affine x _ hx fun V hV hVA ↦ ⟨?_, fun s ↦ ?_⟩
  · intro s t hst
    refine Subtype.ext ?_
    have h₁ := congrArg (fun k : idealPow J m ⟶ structureModule X ↦ k.app V s) (subPowMap_ι hJI m)
    have h₂ := congrArg (fun k : idealPow J m ⟶ structureModule X ↦ k.app V t) (subPowMap_ι hJI m)
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    exact congrArg ((powι I m).app V) hst
  · have htop : A.ideal ⟨V, hV⟩ = ⊤ :=
      Stacks.AlgebraicGeometry.IdealPower.ideal_eq_top_of_disjoint_support A (V := ⟨V, hV⟩)
        (Set.disjoint_left.mpr fun z hz hz' ↦ hVA hz hz')
    have hJV : J.ideal ⟨V, hV⟩ = I.ideal ⟨V, hV⟩ := by
      rw [hJ]
      change I.ideal ⟨V, hV⟩ * A.ideal ⟨V, hV⟩ = _
      rw [htop, Ideal.mul_top]
    have h₁ := obj_idealPow_affineOpen J m ⟨V, hV⟩
    have h₂ := obj_idealPow_affineOpen I m ⟨V, hV⟩
    rw [hJV] at h₁
    refine ⟨⟨s.1, (h₁.trans h₂.symm).ge s.2⟩, Subtype.ext ?_⟩
    exact congrArg (fun k : idealPow J m ⟶ structureModule X ↦
      k.app V ⟨s.1, (h₁.trans h₂.symm).ge s.2⟩) (subPowMap_ι hJI m)

end Stalk

/-! ### Lifting -/

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- The lifting property at a point `x`: the restriction of a map `(I^n)^an → 𝓒` to `(I^m)^an` lifts
on the stalk at `x` along every epimorphism `𝓑 → 𝓒`. -/
def LiftsAt (I : X.IdealSheafData) {n m : ℕ} (h : n ≤ m) (x : analyticSpace X) : Prop :=
  ∀ {𝓑 𝓒 : (analyticSpace X).Modules} (p : 𝓑 ⟶ 𝓒) [Epi p]
    (φ : (analytification X).obj (idealPow I n) ⟶ 𝓒),
    ∃ l : ((analytification X).obj (idealPow I m)).presheaf.stalk x
      →ₗ[(analyticSpace X).presheaf.stalk x] 𝓑.presheaf.stalk x,
      (Modules.stalkMap p x).comp l =
        Modules.stalkMap ((analytification X).map (idealPowMap I h) ≫ φ) x

/-- The lifting property for `m` implies the one for larger `m`. -/
lemma LiftsAt.of_le {I : X.IdealSheafData} {n m k : ℕ} {h : n ≤ m} {x : analyticSpace X}
    (hx : LiftsAt I h x) (hk : m ≤ k) : LiftsAt I (h.trans hk) x := by
  intro 𝓑 𝓒 p _ φ
  obtain ⟨l, hl⟩ := hx p φ
  refine ⟨l.comp (Modules.stalkMap ((analytification X).map (idealPowMap I hk)) x), ?_⟩
  rw [← LinearMap.comp_assoc, hl, ← idealPowMap_comp I h hk, Functor.map_comp, Category.assoc]
  exact (congrArg ModuleCat.Hom.hom ((Modules.stalkFunctor x).map_comp
    ((analytification X).map (idealPowMap I hk))
      ((analytification X).map (idealPowMap I h) ≫ φ))).symm

/-- The lifting property holds over an affine open `V`, for `m` large. -/
lemma exists_liftsAt_of_affine (I : X.IdealSheafData)
    (hU : IsAffineOpen (I.support.compl : X.Opens)) (n : ℕ) {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ (m : ℕ) (h : n ≤ m), ∀ x : analyticSpace X, (toScheme X).base x ∈ V → LiftsAt I h x := by
  have : IsNoetherian X := isNoetherian_of_isProper
  let A : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨(V : Set X)ᶜ,
      V.2.isClosed_compl⟩
  have hA : (A.support.compl : X.Opens) = V := by
    ext x
    change x ∉ (A.support : Set X) ↔ x ∈ V
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact not_not
  let J : X.IdealSheafData := I * A
  have hJ : (J.support.compl : X.Opens) = I.support.compl ⊓ A.support.compl := by
    ext x
    change ¬ (x ∈ I.support ∨ x ∈ A.support) ↔ x ∉ I.support ∧ x ∉ A.support
    exact not_or
  have hJI : J ≤ I := fun W ↦ (Ideal.mul_le_left : I.ideal W * A.ideal W ≤ I.ideal W)
  have hVA : IsAffineOpen (A.support.compl : X.Opens) := hA ▸ hV
  have hW : IsAffineOpen (J.support.compl : X.Opens) := by
    rw [hJ]
    have := isSeparated_scheme (X := X)
    exact hU.inf hVA
  obtain ⟨m, h, r, l, α, β, e⟩ := exists_factor hJI (hJ.le.trans inf_le_right)
    (fun x hx ↦ (hJ.le hx).1) hVA hW n
  refine ⟨m, h, fun x hx ↦ ?_⟩
  intro 𝓑 𝓒 p _ φ
  have hxA : (toScheme X).base x ∈ (A.support.compl : X.Opens) := hA ▸ hx
  have hiso : IsIso ((anStalk x).map (subPowMap hJI m)) := isIso_anStalk_subPowMap x rfl hxA hJI m
  have hproj : ∀ j, Module.Projective ((analyticSpace X).presheaf.stalk x)
      ((anStalk x).obj (idealPow A (l j))) := fun j ↦ projective_anStalk_idealPow x A hxA (l j)
  -- the stalk of the sum of the powers of `A` is projective
  have hP : Projective ((anStalk x).obj (⨁ fun j ↦ idealPow A (l j))) := by
    have hj : ∀ j, Projective ((anStalk x).obj (idealPow A (l j))) := fun j ↦
      (IsProjective.iff_projective _).mp (hproj j)
    have hb : Projective (⨁ fun j ↦ (anStalk x).obj (idealPow A (l j))) := inferInstance
    exact Projective.of_iso ((anStalk x).mapBiproduct fun j ↦ idealPow A (l j)).symm hb
  have hpx : Epi ((Modules.stalkFunctor x).map p) :=
    (Modules.epi_iff_stalkFunctor_map_epi p).mp inferInstance x
  let g : (anStalk x).obj (⨁ fun j ↦ idealPow A (l j)) ⟶ (Modules.stalkFunctor x).obj 𝓒 :=
    (anStalk x).map β ≫ (Modules.stalkFunctor x).map φ
  let g' := Projective.factorThru g ((Modules.stalkFunctor x).map p)
  have hg' : g' ≫ (Modules.stalkFunctor x).map p = g := Projective.factorThru_comp _ _
  let q : (anStalk x).obj (idealPow I m) ⟶ (Modules.stalkFunctor x).obj 𝓑 :=
    inv ((anStalk x).map (subPowMap hJI m)) ≫ (anStalk x).map α ≫ g'
  have hq : q ≫ (Modules.stalkFunctor x).map p =
      (anStalk x).map (idealPowMap I h) ≫ (Modules.stalkFunctor x).map φ := by
    simp only [q, Category.assoc, hg', g]
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
        Category.assoc]
  refine ⟨q.hom, ?_⟩
  refine (congrArg ModuleCat.Hom.hom hq).trans ?_
  exact (congrArg ModuleCat.Hom.hom ((Modules.stalkFunctor x).map_comp
    ((analytification X).map (idealPowMap I h)) φ)).symm

/-- **Local lifting.** Let `I` be an ideal sheaf with affine complement. For every `n` there is
`m ≥ n` such that the restriction to `(I^m)^an` of any map `(I^n)^an → 𝓒` lifts, on the stalk at
every
point, along every epimorphism `𝓑 → 𝓒`. -/
theorem exists_forall_lift (I : X.IdealSheafData) (hU : IsAffineOpen (I.support.compl : X.Opens))
    (n : ℕ) : ∃ (m : ℕ) (h : n ≤ m), ∀ x : analyticSpace X, LiftsAt I h x := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have hV : ∀ y : X, ∃ V : X.Opens, IsAffineOpen V ∧ y ∈ V := fun y ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
    exact ⟨V, hV, hyV⟩
  choose V hVa hyV using hV
  choose m hm hl using fun y ↦ exists_liftsAt_of_affine I hU n (hVa y)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ (V y : Set X))
    (fun y ↦ (V y).2) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyV y⟩)
  refine ⟨n + ∑ y ∈ t, m y, Nat.le_add_right _ _, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ((toScheme X).base x)))
  exact LiftsAt.of_le (hl y x hxy) ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) hy).trans
    (Nat.le_add_left _ _))

end AnalyticGluing

end SGA.SGA1.ExposeXII
