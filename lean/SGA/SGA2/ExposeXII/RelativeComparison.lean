/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.CohomologyVanishingProjective
import SGA.SGA2.ExposeXII.ComparisonInjective
import StacksFrontier.AlgebraicGeometry.FormalGeometry.IdealTowerComparisonElements

/-!
# SGA 2, Exposé XII, 2.1–2.3 over a base: the comparison theorem

Let `f : X → W` be proper, `W` affine and noetherian, `L` ample on `X`, `t` a section of `L`, and `F` coherent
on `X` and flat over `W`. Let `X_m` be the zero scheme of `t^m` and `F_m` the restriction of `F` to `X_m`.
Suppose that `t` is `F`-regular (here: `t` vanishes at no associated point of `F`) and that on every fibre the
depth of `F_s` is greater than `n` at the closed points.

* `exists_bijective_Hgroup_unit` (XII.2.3): for `m` large, `Hⁱ(X, F) → Hⁱ(X_m, F_m)` is bijective for `i < n` and
  injective for `i ≤ n`.
* `isIso_zeroSchemeComparison_of_relativeDepth`, `injective_zeroSchemeComparison_of_relativeDepth` (XII.2.2): the
  map `Hⁱ(X, F) → lim Hⁱ(X_m, F_m)` is bijective for `i < n` and injective for `i ≤ n`.

The proof is SGA's: by XII.1.5, `Hⁱ(X, F(-m)) = 0` for `i ≤ n` and `m` large.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (sheafDepthAt)
open Stacks.Divisors (twistPow associatedPoints)
open Stacks.SheafOfModules.Invertible (sectionPow' sectionsDegreeOne tensorPowerModule')

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal

variable {X : Scheme.{u}}

section Sequence

/-- In a short exact sequence `0 → A → B → C → 0` with `Hⁱ(A) = 0`, the map `Hⁱ(B) → Hⁱ(C)` is injective. -/
theorem injective_Hgroup_map_of_isZero {T : ShortComplex X.Modules} (hT : T.ShortExact) (i : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ i T.X₁)) :
    Function.Injective ((Hfunctor X.ringCatSheaf ⊤ i).map T.g) := by
  let D := Stacks.SerreAffinenessCriterion.cohomologyDeltaFunctor X ⊤
  have h1 : IsZero ((D.functor i).obj T.X₁) := h
  have hmono : Mono ((D.functor i).map T.g) :=
    (ShortComplex.exact_iff_mono _ (h1.eq_of_src _ _)).mp (D.exact_map hT i)
  exact (AddCommGrpCat.mono_iff_injective _).mp hmono

/-- In a short exact sequence `0 → A → B → C → 0` with `Hⁱ⁺¹(A) = 0`, the map `Hⁱ(B) → Hⁱ(C)` is
surjective. -/
theorem surjective_Hgroup_map_of_isZero {T : ShortComplex X.Modules} (hT : T.ShortExact) (i : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ (i + 1) T.X₁)) :
    Function.Surjective ((Hfunctor X.ringCatSheaf ⊤ i).map T.g) := by
  let D := Stacks.SerreAffinenessCriterion.cohomologyDeltaFunctor X ⊤
  have h1 : IsZero ((D.functor (i + 1)).obj T.X₁) := h
  have hepi : Epi ((D.functor i).map T.g) :=
    (ShortComplex.exact_iff_epi _ (h1.eq_of_tgt _ _)).mp (D.exact_δ₁ hT i)
  exact (AddCommGrpCat.epi_iff_surjective _).mp hepi

/-- Let `N` be invertible, `s` a section of `N` that vanishes at no associated point of `M`, and `i` the inclusion
of its zero scheme. Then multiplication by `s` gives an exact sequence `0 → M → M ⊗ N → i_*i^*(M ⊗ N) → 0`. -/
theorem exists_shortExact_unit_zeroScheme [IsLocallyNoetherian X] (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X N] (s : Γ(N, ⊤)) (M : X.Modules) [SheafOfModules.IsCoherent M]
    (hs : ∀ x ∈ associatedPoints M, x ∉ (zeroScheme X N s).support) :
    ∃ (T : ShortComplex X.Modules) (_ : T.ShortExact) (_ : T.X₁ ≅ M)
      (e₂ : T.X₂ ≅ Scheme.Modules.tensorObj M N)
      (e₃ : T.X₃ ≅ (Scheme.Modules.pushforward (zeroScheme X N s).subschemeι).obj
        ((Scheme.Modules.pullback (zeroScheme X N s).subschemeι).obj (Scheme.Modules.tensorObj M N))),
      T.g ≫ e₃.hom = e₂.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (zeroScheme X N s).subschemeι).unit.app
          (Scheme.Modules.tensorObj M N) := by
  obtain ⟨s', rfl⟩ : ∃ s' : N.sections, s'.eval (op ⊤) = s :=
    ⟨(Stacks.NonvanishingSpelling.sectionsEquiv X N).symm s,
      (Stacks.NonvanishingSpelling.sectionsEquiv X N).apply_symm_apply s⟩
  set g : Stacks.Ample.unitModule X ⟶ N := N.unitHomEquiv.symm s' with hg
  have hg' : g = Stacks.EnriquesSeveriZariski.sectionHom N (s'.eval (op ⊤)) :=
    congrArg N.unitHomEquiv.symm
      ((Stacks.NonvanishingSpelling.sectionsEquiv X N).symm_apply_apply s').symm
  let ru := Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) M
  let φ : M ⟶ Scheme.Modules.tensorObj M N := ru.inv ≫ Scheme.Modules.tensorLeftMap M g
  have hMN : SheafOfModules.IsCoherent (Scheme.Modules.tensorObj M N) :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X M N
  have : (Scheme.Modules.tensorObj M N).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  have : M.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent M
  have hmono : Mono φ := by
    refine Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints
      φ fun x ↦ ?_
    by_cases hx : x ∈ associatedPoints M
    · refine Or.inl ?_
      have hbij : Function.Bijective (stalkLinearMap _ _ g x) := by
        rw [hg']
        exact Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_sectionHom _ _
          (Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme N _ (hs x hx))
      have h1 := Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_tensorLeftMap M g x hbij
      have h2 := Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse ru.inv ru.hom
        ru.inv_hom_id ru.hom_inv_id x
      exact (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_comp _ _ x h2 h1).injective
    · exact Or.inr hx
  obtain ⟨e, he⟩ := AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme_twist' X N s' M
  obtain ⟨h, hS⟩ := ShortComplex.shortExact_of_cokernelIso φ hmono e he
  exact ⟨_, hS, Iso.refl _, Iso.refl _, Iso.refl _,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Sequence

/-- The map `Hⁱ(F) → Hⁱ(i_*i^*F)` only depends on `F` up to isomorphism. -/
theorem bijective_Hgroup_unit_of_iso {Z : Scheme.{u}} (ι : Z ⟶ X) {F G : X.Modules} (e : F ≅ G) (n : ℕ) :
    (Function.Injective ((Hfunctor X.ringCatSheaf ⊤ n).map
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app F)) →
    Function.Injective ((Hfunctor X.ringCatSheaf ⊤ n).map
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app G))) ∧
    (Function.Surjective ((Hfunctor X.ringCatSheaf ⊤ n).map
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app F)) →
    Function.Surjective ((Hfunctor X.ringCatSheaf ⊤ n).map
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app G))) := by
  let R : X.Modules ⥤ X.Modules := Scheme.Modules.pullback ι ⋙ Scheme.Modules.pushforward ι
  let H : X.Modules ⥤ AddCommGrpCat.{u} := Hfunctor X.ringCatSheaf ⊤ n
  let η := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit
  have hnat : η.app G = e.inv ≫ η.app F ≫ R.map e.hom := by
    have h1 := η.naturality e.hom
    rw [Functor.id_map] at h1
    rw [← show e.hom ≫ η.app G = η.app F ≫ R.map e.hom from h1, Iso.inv_hom_id_assoc]
  have key : H.map (η.app G) = H.map e.inv ≫ H.map (η.app F) ≫ H.map (R.map e.hom) := by
    rw [hnat, H.map_comp, H.map_comp]
  have b1 : Function.Bijective (H.map e.inv) := ConcreteCategory.bijective_of_isIso _
  have b2 : Function.Bijective (H.map (R.map e.hom)) := ConcreteCategory.bijective_of_isIso _
  have hfun : ⇑(H.map (η.app G)) = H.map (R.map e.hom) ∘ H.map (η.app F) ∘ H.map e.inv := by
    rw [key]
    rfl
  constructor
  · intro h
    change Function.Injective (H.map (η.app G))
    rw [hfun]
    exact b2.injective.comp (Function.Injective.comp h b1.injective)
  · intro h
    change Function.Surjective (H.map (η.app G))
    rw [hfun]
    exact b2.surjective.comp (Function.Surjective.comp h b1.surjective)

section Relative

variable {W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W] (f : X ⟶ W) [IsProper f]
  (L : X.Modules) [hLinv : Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤)) (F : X.Modules) [SheafOfModules.IsCoherent F]

include hL in
/-- **XII.2.3**: for `m` large, `Hⁱ(X, F) → Hⁱ(X_m, F_m)` is injective for `i ≤ n` and bijective for `i < n`.

`X_m` is the zero scheme of `t^m`, and the target is written as the cohomology on `X` of the direct image.
Compared with SGA: `f` is proper with an ample module (in SGA: projective), and `W` is affine. -/
theorem exists_bijective_Hgroup_unit (hflat : IsFlatOver f.toLRSHom.toShHom F) (n : ℕ)
    (hdepth : HasRelativeDepthGT f F n)
    (ht : ∀ x ∈ associatedPoints F, x ∉ (zeroScheme X L t).support) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (∀ i ≤ n, Function.Injective ((Hfunctor X.ringCatSheaf ⊤ i).map
        ((Scheme.Modules.pullbackPushforwardAdjunction
          (zeroScheme X L t ^ m).subschemeι).unit.app F))) ∧
      ∀ i < n, Function.Surjective ((Hfunctor X.ringCatSheaf ⊤ i).map
        ((Scheme.Modules.pullbackPushforwardAdjunction
          (zeroScheme X L t ^ m).subschemeι).unit.app F)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨m₀, h⟩ := exists_isZero_Hgroup_twistPow_of_relativeDepth f L hL F hflat n hdepth
  refine ⟨max 1 (-m₀).toNat, fun m hm ↦ ?_⟩
  have hm1 : m ≠ 0 := by
    have := (le_max_left _ _).trans hm
    omega
  have hm2 : -((1 * m : ℕ) : ℤ) ≤ m₀ := by
    have := (le_max_right _ _).trans hm
    have := Int.self_le_toNat (-m₀)
    push_cast
    omega
  have hinv : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X L
  let N : X.Modules := tensorPowerModule' L ((1 * m : ℕ) : ℤ)
  have : Stacks.Ample.IsInvertibleModule X N :=
    Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L ((1 * m : ℕ) : ℤ)
  let s : Γ(N, ⊤) := (sectionPow' L (sectionsDegreeOne L t) m).eval (op ⊤)
  have hZ : zeroScheme X N s = zeroScheme X L t ^ m := zeroScheme_sectionPow'_degreeOne L t m
  have hsupp : (zeroScheme X N s).support = (zeroScheme X L t).support := by
    rw [hZ, Scheme.IdealSheafData.support_pow _ _ hm1]
  let M : X.Modules := twistPow L F (-((1 * m : ℕ) : ℤ))
  obtain ⟨T, hT, e₁, e₂, e₃, hcomm⟩ := exists_shortExact_unit_zeroScheme N s M (fun x hx ↦ by
    rw [hsupp]
    exact ht x ((Stacks.Divisors.associatedPoints_twist_eq L F _).subset hx))
  let H (i : ℕ) : X.Modules ⥤ AddCommGrpCat.{u} := Hfunctor X.ringCatSheaf ⊤ i
  let η := (Scheme.Modules.pullbackPushforwardAdjunction (zeroScheme X N s).subschemeι).unit.app
    (Scheme.Modules.tensorObj M N)
  have hη (i : ℕ) : ⇑((H i).map η) = (H i).map e₃.hom ∘ (H i).map T.g ∘ (H i).map e₂.inv := by
    have : η = e₂.inv ≫ T.g ≫ e₃.hom := by rw [hcomm, Iso.inv_hom_id_assoc]
    rw [this, (H i).map_comp, (H i).map_comp]
    rfl
  have hzero (i : ℕ) (hi : i ≤ n) : IsZero (Hgroup X.ringCatSheaf ⊤ i T.X₁) :=
    (h _ hm2 i hi).of_iso ((H i).mapIso e₁)
  have b₂ (i : ℕ) : Function.Bijective ((H i).map e₂.inv) := ConcreteCategory.bijective_of_isIso _
  have b₃ (i : ℕ) : Function.Bijective ((H i).map e₃.hom) := ConcreteCategory.bijective_of_isIso _
  have hinj (i : ℕ) (hi : i ≤ n) : Function.Injective ((H i).map η) := by
    rw [hη]
    exact (b₃ i).injective.comp
      ((injective_Hgroup_map_of_isZero hT i (hzero i hi)).comp (b₂ i).injective)
  have hsurj (i : ℕ) (hi : i < n) : Function.Surjective ((H i).map η) := by
    rw [hη]
    exact (b₃ i).surjective.comp
      ((surjective_Hgroup_map_of_isZero hT i (hzero (i + 1) hi)).comp (b₂ i).surjective)
  have key (i : ℕ) := bijective_Hgroup_unit_of_iso (zeroScheme X N s).subschemeι
    (twistNegTensorIso L F ((1 * m : ℕ) : ℤ)) i
  rw [← hZ]
  exact ⟨fun i hi ↦ (key i).1 (hinj i hi), fun i hi ↦ (key i).2 (hsurj i hi)⟩

include hL in
/-- **XII.2.2 (and 2.1)**, `i ≤ n`: the map `Hⁱ(X, F) → lim Hⁱ(X_m, F_m)` is injective.

Compared with SGA: the maps `Hⁱ(X, F) → Hⁱ(X̂, F̂) → lim Hⁱ(X_m, F_m)` are stated through their composite (the
cohomology of `X̂` is not formalized); `f` is proper with an ample module (in SGA: projective); `W` is affine, as
in 2.2. -/
theorem injective_zeroSchemeComparison_of_relativeDepth (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (n : ℕ) (hdepth : HasRelativeDepthGT f F n)
    (ht : ∀ x ∈ associatedPoints F, x ∉ (zeroScheme X L t).support) (i : ℕ) (hi : i ≤ n) :
    haveI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
    Function.Injective (Stacks.Algebraization.zeroSchemeComparison X L t F i) := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨m, hm⟩ := exists_bijective_Hgroup_unit f L hL t F hflat n hdepth ht
  have hinj := (hm m le_rfl).1 i hi
  intro z w hzw
  have hπ := Stacks.Algebraization.IdealTower.comparison_π
    (Stacks.Algebraization.zeroSchemeTowerIdeal X L t)
    (Stacks.Algebraization.zeroSchemeTowerIdeal_succ_le X L t) F i (op m)
  refine hinj ?_
  refine (ConcreteCategory.bijective_of_isIso (Stacks.Algebraization.IdealTower.cohomologyIso
    (Stacks.Algebraization.zeroSchemeTowerIdeal X L t)
    (Stacks.Algebraization.zeroSchemeTowerIdeal_succ_le X L t) F i (op m)).hom).injective ?_
  have h1 := ConcreteCategory.congr_hom hπ z
  have h2 := ConcreteCategory.congr_hom hπ w
  exact h1.symm.trans ((congrArg _ hzw).trans h2)

include hL in
/-- **XII.2.2 (and 2.1)**, `i < n`: the map `Hⁱ(X, F) → lim Hⁱ(X_m, F_m)` is bijective.

Compared with SGA: as for `injective_zeroSchemeComparison_of_relativeDepth`. -/
theorem isIso_zeroSchemeComparison_of_relativeDepth (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (n : ℕ) (hdepth : HasRelativeDepthGT f F n)
    (ht : ∀ x ∈ associatedPoints F, x ∉ (zeroScheme X L t).support) (i : ℕ) (hi : i < n) :
    haveI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
    IsIso (Stacks.Algebraization.zeroSchemeComparison X L t F i) := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨m, hm⟩ := exists_bijective_Hgroup_unit f L hL t F hflat n hdepth ht
  let J := Stacks.Algebraization.zeroSchemeTowerIdeal X L t
  let hJ := Stacks.Algebraization.zeroSchemeTowerIdeal_succ_le X L t
  let H : X.Modules ⥤ AddCommGrpCat.{u} := Hfunctor X.ringCatSheaf ⊤ i
  let σ := Stacks.Algebraization.IdealTower.system J hJ F
  let η (k : ℕ) : F ⟶ σ.obj (op k) := (Scheme.Modules.pullbackPushforwardAdjunction
    (Stacks.Algebraization.IdealTower.ι J k)).unit.app F
  have hcomp (a b : ℕ) (hab : a ≤ b) (x : H.obj F) :
      H.map (σ.map (homOfLE hab).op) (H.map (η b) x) = H.map (η a) x := by
    have h1 : η b ≫ σ.map (homOfLE hab).op = η a :=
      (Stacks.Algebraization.IdealTower.cone J hJ F).w (homOfLE hab).op
    have h2 := congrArg H.map h1
    rw [H.map_comp] at h2
    exact ConcreteCategory.congr_hom h2 x
  refine Stacks.Algebraization.IdealTower.isIso_comparison_of_elements_mul J hJ F i 1 le_rfl
    (fun x hx ↦ ?_) fun c hc ↦ ?_
  · exact (hm m le_rfl).1 i hi.le ((hx m).trans (map_zero _).symm)
  · obtain ⟨x, hx⟩ := (hm m le_rfl).2 i hi (c m)
    refine ⟨x, fun k ↦ ?_⟩
    rw [one_mul]
    change H.map (η k) x = c k
    have hx' : H.map (η m) x = c m := hx
    rcases le_total k m with hk | hk
    · rw [← hc k m hk, ← hx']
      exact (hcomp k m hk x).symm
    · -- the map from level `k` to level `m` is injective
      obtain ⟨y, hy⟩ := (hm k hk).2 i hi (c k)
      have hy' : H.map (η k) y = c k := hy
      have hxy : x = y := (hm m le_rfl).1 i hi.le (by
        have h1 := hcomp m k hk y
        rw [hy'] at h1
        exact hx'.trans ((hc m k hk).symm.trans h1))
      rw [hxy, hy']

end Relative

end SGA.SGA2.ExposeXII
