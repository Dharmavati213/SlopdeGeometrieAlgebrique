/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperStepLift

/-!
# SGA 1, Exposé XII, 4.4: good points

Let `X` be proper over `ℂ` and `𝓕` a coherent analytic sheaf on `X^an`. A point `x ∈ X^an` is *good*
(`GoodAt 𝓕 x`) if there are a coherent `E` and a map `E^an → 𝓕` which is surjective at `x`.

* The good points form an open set (`isOpen_setOf_goodAt`), and one map works for a compact set of
  good points (`exists_hom_of_isCompact`).
* Suppose that every coherent analytic sheaf on every closed subscheme `Z ≠ X` is algebraic. Let
  `f` be
  a function on an affine open `U`, not constant. For all `c` outside a countable set, the points of
  `U` where `f = c` are good (`exists_countable_goodAt`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- The point `x` is good for `𝓕`: some map `E^an → 𝓕`, `E` coherent, is surjective at `x`. -/
def GoodAt (𝓕 : (analyticSpace X).Modules) (x : analyticSpace X) : Prop :=
  ∃ (E : X.Modules) (_ : E.IsCoherent) (u : (analytification X).obj E ⟶ 𝓕),
    Function.Surjective (stalkMap u x)

lemma GoodAt.of_surjective {𝓖 𝓕 : (analyticSpace X).Modules} {x : analyticSpace X}
    (h : GoodAt 𝓖 x) (j : 𝓖 ⟶ 𝓕) (hj : Function.Surjective (stalkMap j x)) : GoodAt 𝓕 x := by
  obtain ⟨E, hE, u, hu⟩ := h
  refine ⟨E, hE, u ≫ j, fun t ↦ ?_⟩
  obtain ⟨s, rfl⟩ := hj t
  obtain ⟨r, rfl⟩ := hu s
  exact ⟨r, stalkMap_comp_apply _ _ _ _⟩

/-- The good points form an open set. -/
lemma isOpen_setOf_goodAt (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] :
    IsOpen {x | GoodAt 𝓕 x} := by
  have := isFiniteType_of_isFinitePresentation 𝓕
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨E, hE, u, hu⟩
  exact ⟨_, fun y hy ↦ ⟨E, hE, u, hy⟩, isOpen_setOf_surjective_stalkMap u, hu⟩

/-- One map `E^an → 𝓕` is surjective at all points of a compact set of good points. -/
lemma exists_hom_of_isCompact (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation]
    {K : Set (analyticSpace X)} (hK : IsCompact K) (h : ∀ x ∈ K, GoodAt 𝓕 x) :
    ∃ (E : X.Modules) (_ : E.IsCoherent) (u : (analytification X).obj E ⟶ 𝓕),
      ∀ x ∈ K, Function.Surjective (stalkMap u x) := by
  have := isFiniteType_of_isFinitePresentation 𝓕
  refine hK.induction_on (p := fun K ↦ ∃ (E : X.Modules) (_ : E.IsCoherent)
    (u : (analytification X).obj E ⟶ 𝓕), ∀ x ∈ K, Function.Surjective (stalkMap u x)) ?_ ?_ ?_ ?_
  · exact ⟨unitModule X, inferInstance, 0, fun x hx ↦ absurd hx (Set.notMem_empty x)⟩
  · rintro s t hst ⟨E, hE, u, hu⟩
    exact ⟨E, hE, u, fun x hx ↦ hu x (hst hx)⟩
  · rintro s t ⟨E, hE, u, hu⟩ ⟨E', hE', u', hu'⟩
    let w : (analytification X).obj (E ⊞ E') ⟶ 𝓕 :=
      (analytification X).map biprod.fst ≫ u + (analytification X).map biprod.snd ≫ u'
    have h₁ : (analytification X).map biprod.inl ≫ w = u := by
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, biprod.inl_fst, biprod.inl_snd, CategoryTheory.Functor.map_id,
            Functor.map_zero,
        Category.id_comp, zero_comp, add_zero]
    have h₂ : (analytification X).map biprod.inr ≫ w = u' := by
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, biprod.inr_fst, biprod.inr_snd, CategoryTheory.Functor.map_id,
            Functor.map_zero,
        Category.id_comp, zero_comp, zero_add]
    refine ⟨E ⊞ E', isCoherent_biprod hE hE', w, fun x hx t ↦ ?_⟩
    rcases hx with hx | hx
    · obtain ⟨r, rfl⟩ := hu x hx t
      exact ⟨_, (stalkMap_comp_apply _ _ _ r).symm.trans
        (congrArg (fun k : (analytification X).obj E ⟶ 𝓕 ↦ stalkMap k x r) h₁)⟩
    · obtain ⟨r, rfl⟩ := hu' x hx t
      exact ⟨_, (stalkMap_comp_apply _ _ _ r).symm.trans
        (congrArg (fun k : (analytification X).obj E' ⟶ 𝓕 ↦ stalkMap k x r) h₂)⟩
  · intro x hx
    obtain ⟨E, hE, u, hu⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds
      ((isOpen_setOf_surjective_stalkMap u).mem_nhds hu), E, hE, u, fun y hy ↦ hy⟩

/-- The sections of a coherent module over an affine open `U` generate the stalks of its
analytification over `U`. -/
lemma span_unitGerm_affine (N : X.Modules) [N.IsCoherent] {U : X.Opens} (hU : IsAffineOpen U)
    {r : ℕ} (q : Fin r → Γ(N, U)) (hq : Submodule.span Γ(X, U) (Set.range q) = ⊤)
    (x : analyticSpace X) (hx : (toScheme X).base x ∈ U) :
    Submodule.span ((analyticSpace X).presheaf.stalk x) (Set.range fun j ↦
      unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N (q j) x hx) = ⊤ := by
  have hNq : N.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  set S := Submodule.span ((analyticSpace X).presheaf.stalk x) (Set.range fun j ↦
    unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N (q j) x hx) with hS
  -- germs of sections over `U`
  have h₁ : ∀ m : Γ(N, U), unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N m x hx ∈ S := by
    intro m
    have hm : m ∈ Submodule.span Γ(X, U) (Set.range q) := hq ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero =>
      rw [unitGerm_zero (toScheme X) (Y := X.toLocallyRingedSpace) N (V := U) x hx]
      exact zero_mem _
    | add a b _ _ ha hb =>
      have h : unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N (a + b) x hx =
          unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N a x hx +
            unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N b x hx := by
        rw [unitGerm, map_add, map_add]
        rfl
      rw [h]
      exact add_mem ha hb
    | smul c m _ hm =>
      have h := unitGerm_smul (toScheme X) (Y := X.toLocallyRingedSpace) N (V := U) c m x hx
      rw [h]
      exact Submodule.smul_mem _ _ hm
  refine top_unique ((span_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N x).ge.trans
    (Submodule.span_le.mpr ?_))
  rintro _ ⟨V, hxV, s, rfl⟩
  change Opens X at V
  obtain ⟨c, hcV, hxc⟩ := hU.exists_basicOpen_le (V := V) ⟨(toScheme X).base x, hxV⟩ hx
  have hcU : X.basicOpen c ≤ U := X.basicOpen_le c
  obtain ⟨m, n, hm⟩ := exists_pow_smul_eq_map N hU c (N.presheaf.map (homOfLE hcV).op s)
  have hxc' : (toScheme X).base x ∈ X.basicOpen c := hxc
  have e₁ := unitGerm_map (toScheme X) (Y := X.toLocallyRingedSpace) N (homOfLE hcV) s x hxc'
  have e₂ := unitGerm_map (toScheme X) (Y := X.toLocallyRingedSpace) N (homOfLE hcU) m x hxc'
  have e₃ := unitGerm_smul (toScheme X) (Y := X.toLocallyRingedSpace) N (V := X.basicOpen c)
    (X.presheaf.map (homOfLE hcU).op (c ^ n)) (N.presheaf.map (homOfLE hcV).op s) x hxc'
  have hunit : IsUnit (anGerm (X.presheaf.map (homOfLE hcU).op (c ^ n)) x hxc') := by
    have hu : IsUnit (X.presheaf.germ U _ hx c) := (Scheme.mem_basicOpen X c _ hx).mp hxc
    have hu' := (hu.map ((toScheme X).stalkMap x).hom).pow n
    have e₄ : anGerm (X.presheaf.map (homOfLE hcU).op (c ^ n)) x hxc' =
        (((toScheme X).stalkMap x).hom (X.presheaf.germ U _ hx c)) ^ n := by
      rw [anGerm_map hcU _ x hxc', anGerm, map_pow, map_pow]
    rw [e₄]
    exact hu'
  have e₅ : anGerm (X.presheaf.map (homOfLE hcU).op (c ^ n)) x hxc' •
      unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N s x hxV =
        unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N m x hx := by
    refine (congrArg (fun z ↦ anGerm (X.presheaf.map (homOfLE hcU).op (c ^ n)) x hxc' • z)
      e₁.symm).trans ?_
    refine e₃.symm.trans ?_
    refine Eq.trans ?_ e₂
    exact congrArg (fun z ↦ unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N z x hxc') hm
  obtain ⟨v, hv⟩ := hunit
  have e₆ : unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N s x hxV =
      (↑v⁻¹ : (analyticSpace X).presheaf.stalk x) •
        unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N m x hx := by
    rw [← e₅, ← hv, smul_smul, Units.inv_mul, one_smul]
  rw [SetLike.mem_coe, e₆]
  exact Submodule.smul_mem _ _ (h₁ m)

variable {I : X.IdealSheafData} {k : ℕ} (g : idealPow I k ⟶ structureModule X)

/-- The constant function `c` on `U`. -/
def cstFun (I : X.IdealSheafData) (c : ℂ) : Γ(X, (I.support.compl : X.Opens)) :=
  X.presheaf.map (homOfLE (le_top : (I.support.compl : X.Opens) ≤ ⊤)).op (constHom X c)

omit [IsProper (X ↘ Spec (.of ℂ))] in
lemma subFun_eq (c : ℂ) : subFun g c =
    (show Γ(X, (I.support.compl : X.Opens)) from poleValue I g) - cstFun I c := by
  have h₂ : (show Γ(X, (I.support.compl : X.Opens)) from
      poleValue I (powι I k ≫ cst c (structureModule X))) = cstFun I c * 1 := rfl
  rw [mul_one] at h₂
  rw [← h₂]
  rfl

/-- Over `U`, the second component of a pair is `f` times the first. -/
lemma stalkMap_pairsSnd_eq (𝓕 : (analyticSpace X).Modules) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ (I.support.compl : X.Opens))
    (μ : (pairs g 𝓕).presheaf.stalk x) : stalkMap (pairsSnd g 𝓕) x μ =
      anGerm (show Γ(X, (I.support.compl : X.Opens)) from poleValue I g) x hx •
        stalkMap (pairsFst g 𝓕) x μ := by
  have h := smul_pairsFst g 𝓕 x μ (unitGerm (toScheme X) (Y := X.toLocallyRingedSpace)
    (idealPow I k) (oneSection I k) x hx)
  rw [anEval_unitGerm g x hx (oneSection I k),
    anEval_unitGerm (powι I k) x hx (oneSection I k)] at h
  have h1 : anGerm (show Γ(X, (I.support.compl : X.Opens)) from
      (powι I k).app (I.support.compl : X.Opens) (oneSection I k)) x hx = 1 := by
    have : (show Γ(X, (I.support.compl : X.Opens)) from
      (powι I k).app (I.support.compl : X.Opens) (oneSection I k)) = 1 := rfl
    rw [this, anGerm, map_one, map_one]
  rw [h1, one_smul] at h
  exact h.symm

/-- **Good points.** Suppose that every coherent analytic sheaf on every closed subscheme `Z ≠ X` is
algebraic. Let `I` be an ideal sheaf with affine complement `U` (not empty) and `f` a function on
`U`,
not constant. For all `c` outside a countable set, the points `x` of `U` with `f(x) = c` are good
for
`𝓕`. -/
theorem exists_countable_goodAt (hX : AllAlgebraicOnClosed X)
    (hU : IsAffineOpen (I.support.compl : X.Opens)) {y : X} (hy : y ∉ I.support)
    (f : Γ(X, (I.support.compl : X.Opens))) (hf : ∀ c, f ≠ cstFun I c)
    (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] :
    ∃ D : Set ℂ, D.Countable ∧ ∀ c ∉ D, ∀ (x : analyticSpace X)
      (hx : (toScheme X).base x ∈ (I.support.compl : X.Opens)),
      anGerm f x hx - cstGerm c x ∈ IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) →
        GoodAt 𝓕 x := by
  have : IsNoetherian X := isNoetherian_of_isProper
  obtain ⟨𝓖, j, h𝓖f, hj, h𝓖, hjU⟩ := exists_torsionFree hX I hy 𝓕
  have hOq : (structureModule X).IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
    (M := unitModule X)
  obtain ⟨k, -, g, hg⟩ := exists_hom_idealPow (I := I) (structureModule X) f 0
  obtain ⟨D, hD, hDc⟩ := exists_countable_poleH 𝓖 (I := I) f
  refine ⟨D, hD, fun c hc x hx hfx ↦ GoodAt.of_surjective ?_ j (hjU x hx)⟩
  obtain ⟨hD₀, hD₁⟩ := hDc c hc
  rw [← hg] at hD₀ hD₁
  have hsub : subFun g c ≠ 0 := by
    rw [subFun_eq, sub_ne_zero]
    intro h
    exact hf c (hg.symm.trans h)
  have hmono := mono_pairsMap g hX hU 𝓖 h𝓖 c hsub hD₀
  have hpf := isFinitePresentation_pairs g 𝓖
  have hcf : (cokernel (pairsMap g 𝓖 c)).IsFinitePresentation := isFinitePresentation_cokernel _
  have hcoh := isCoherent_idealPow I k
  have hw : subCst g c ≠ 0 := fun h ↦ hsub (by rw [subFun, h]; rfl)
  obtain ⟨Q, hQ, ⟨e⟩⟩ := isAlgebraic_of_killedBy hX (subCst g c) hw _ (killedBy_cokernel_pairsMap g
      𝓖 c)
  have hQq : Q.IsQuasicoherent := hQ.isQuasicoherent
  have hQt : Q.IsFiniteType := hQ.isFiniteType
  -- finitely many sections over `U` generate `Q`
  have hfin := finite_sections_of_isFiniteType Q hU
  obtain ⟨r, q, hq⟩ := Module.Finite.exists_fin (R := Γ(X, (I.support.compl : X.Opens)))
    (M := Γ(Q, (I.support.compl : X.Opens)))
  choose n hn φ hφ using fun i ↦ exists_hom_idealPow (I := I) Q (q i) 0
  choose m hm l hl using fun i ↦
    exists_lift_pairsMap g hX hU hy 𝓖 h𝓖 c hD₁ e (φ i)
  -- the sum of the lifts
  let E : X.Modules := ⨁ fun i ↦ idealPow I (m i)
  have hEi : ∀ i, (idealPow I (m i)).IsCoherent := fun i ↦ isCoherent_idealPow I (m i)
  have hE : E.IsCoherent := isCoherent_biproduct _
  let u : (analytification X).obj E ⟶ 𝓖 :=
    ∑ i, (analytification X).map (biproduct.π (fun i ↦ idealPow I (m i)) i) ≫ l i
  have hu : ∀ i, (analytification X).map (biproduct.ι (fun i ↦ idealPow I (m i)) i) ≫ u = l i := by
    intro i
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← Category.assoc, ← Functor.map_comp, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
        Category.id_comp]
    · intro i' _ hi
      rw [← Category.assoc, ← Functor.map_comp, biproduct.ι_π_ne _ hi.symm, Functor.map_zero,
        zero_comp]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  refine ⟨E, hE, u, ?_⟩
  let p := cokernel.π (pairsMap g 𝓖 c)
  let R := LinearMap.range (stalkMap u x)
  -- the image of `E^an` generates `𝓠` at `x`
  have hRp : R.map (stalkMap p x) = ⊤ := by
    refine top_unique ?_
    have hsp := span_unitGerm_affine Q hU q hq x hx
    have hspan : Submodule.map (stalkMap e.hom x) (Submodule.span ((analyticSpace X).presheaf.stalk
        x)
        (Set.range fun i ↦ unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) Q (q i) x hx)) = ⊤
            := by
      rw [hsp, Submodule.map_top, LinearMap.range_eq_top]
      exact surjective_stalkMap_of_epi e.hom x
    rw [← hspan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    let b := unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) (idealPow I (m i))
      (oneSection I (m i)) x hx
    refine ⟨stalkMap (l i) x b, ⟨stalkMap ((analytification X).map
      (biproduct.ι (fun i ↦ idealPow I (m i)) i)) x b, ?_⟩, ?_⟩
    · rw [← stalkMap_comp_apply, hu]
    · rw [← stalkMap_comp_apply, hl i, stalkMap_comp_apply]
      congr 1
      refine (stalkMap_pullback_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace)
        (idealPowMap I (hm i) ≫ φ i) (oneSection I (m i)) x hx).trans ?_
      have h₀ : (idealPowMap I (hm i) ≫ φ i).val.app (op (I.support.compl : X.Opens))
          (oneSection I (m i)) = q i := by
        refine Eq.trans ?_ (hφ i)
        exact poleValue_idealPowMap_comp (hm i) (φ i)
      exact congrArg (fun z ↦ unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) Q z x hx) h₀
  -- Nakayama
  have := module_finite_stalk 𝓖 x
  have hle : (⊤ : Submodule ((analyticSpace X).presheaf.stalk x) (𝓖.presheaf.stalk x)) ≤
      R ⊔ IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) • ⊤ := by
    intro t _
    obtain ⟨s, hs, hst⟩ : stalkMap p x t ∈ R.map (stalkMap p x) := hRp ▸ Submodule.mem_top
    have h0 : stalkMap p x (t - s) = 0 := by rw [map_sub, hst, sub_self]
    have hex := (exact_iff_stalkFunctor_map_exact (ShortComplex.mk (pairsMap g 𝓖 c) p
      (cokernel.condition _))).mp (ShortComplex.exact_cokernel _) x
    obtain ⟨μ, hμ⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (t - s) h0
    change stalkMap (pairsMap g 𝓖 c) x μ = t - s at hμ
    rw [stalkMap_pairsMap, stalkMap_pairsSnd_eq g 𝓖 x hx, ← sub_smul] at hμ
    have hmax : t - s ∈ IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) •
        (⊤ : Submodule ((analyticSpace X).presheaf.stalk x) (𝓖.presheaf.stalk x)) := by
      rw [← hμ]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      have hgf : (show Γ(X, (I.support.compl : X.Opens)) from poleValue I g) = f := hg
      rw [hgf]
      exact hfx
    have h := Submodule.add_mem_sup hs hmax
    rwa [add_sub_cancel] at h
  have htop : R = ⊤ := top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle)
  exact LinearMap.range_eq_top.mp htop

end AnalyticGluing

end SGA.SGA1.ExposeXII
