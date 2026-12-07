/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperExtension

/-!
# SGA 1, Exposé XII, 4.4 for proper schemes

For `X` proper over `ℂ`, every coherent analytic sheaf on `X^an` is `F^an` for a coherent
`𝒪_X`-module
`F` (`allAlgebraic_of_isProper`). With the full faithfulness
(`bijective_analytification_map_of_isProper`) this is XII.4.4
(`coherentEquivalenceStatement : CoherentEquivalenceStatement`).

SGA uses Chow's lemma and the comparison for projective morphisms. The proof here uses neither. It
goes
by induction on closed subschemes: suppose the theorem known for all closed subschemes `Z ≠ X`, and
let `𝓕` be a coherent analytic sheaf on `X^an`.

* Let `f` be a function on an affine open `U`, not constant. For all constants `c` outside a
  countable
  set, some map `E^an → 𝓕`, `E` coherent, is surjective at all points of `U` with `f = c`. (The
  sheaf
  `𝓕 / (f - c)` comes from a smaller closed subscheme, so it has many sections with poles outside
  `U`.
  Such a section lifts to `𝓕` if `c` is not an eigenvalue of `f` on a space of countable dimension.)
* So `X^an` is covered by finitely many small boxes such that one map `u : E^an → 𝓕` is surjective
  at all
  points of their boundaries. The cokernel of `u` is then supported at finitely many points, because
  its endomorphisms form a finite-dimensional space.
* The same holds for the kernel of `u`. Sheaves supported at finitely many points are algebraic,
  and so
  are extensions of them by algebraic sheaves; this gives `𝓕`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux

namespace CategoryTheory.Abelian

/-- For `a : A → B` and `b : B → C`, the cokernel of `b` is the cokernel of
`coker a → coker (a b)`. -/
lemma nonempty_cokernel_iso {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] {A B C : 𝒞} (a : A ⟶ B)
    (b : B ⟶ C) : Nonempty (cokernel (cokernel.desc a (b ≫ cokernel.π (a ≫ b))
      (by rw [← Category.assoc, cokernel.condition])) ≅ cokernel b) := by
  set δ := cokernel.desc a (b ≫ cokernel.π (a ≫ b))
    (by rw [← Category.assoc, cokernel.condition]) with hδ
  have hπδ : cokernel.π a ≫ δ = b ≫ cokernel.π (a ≫ b) := cokernel.π_desc _ _ _
  have h₁ : (a ≫ b) ≫ cokernel.π b = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  have h₂ : δ ≫ cokernel.desc (a ≫ b) (cokernel.π b) h₁ = 0 := by
    rw [← cancel_epi (cokernel.π a), ← Category.assoc, hπδ, Category.assoc, cokernel.π_desc,
      cokernel.condition, comp_zero]
  have h₃ : b ≫ cokernel.π (a ≫ b) ≫ cokernel.π δ = 0 := by
    rw [← Category.assoc, ← hπδ, Category.assoc, cokernel.condition, comp_zero]
  refine ⟨⟨cokernel.desc δ (cokernel.desc (a ≫ b) (cokernel.π b) h₁) h₂,
    cokernel.desc b (cokernel.π (a ≫ b) ≫ cokernel.π δ) h₃, ?_, ?_⟩⟩
  · rw [← cancel_epi (cokernel.π δ), ← cancel_epi (cokernel.π (a ≫ b))]
    simp
  · rw [← cancel_epi (cokernel.π b)]
    simp

end CategoryTheory.Abelian

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- If the theorem holds for all closed subschemes `Z ≠ X`, then for every coherent analytic sheaf
`𝓕`
on `X^an` there is a map `E^an → 𝓕`, `E` coherent, whose cokernel is killed by a power of an ideal
sheaf
with finite support. -/
lemma exists_hom_finite_cokernel (hX : AllAlgebraicOnClosed X) (𝓕 : (analyticSpace X).Modules)
    [𝓕.IsFinitePresentation] : ∃ (E : X.Modules) (_ : E.IsCoherent)
      (u : (analytification X).obj E ⟶ 𝓕) (I : X.IdealSheafData) (k : ℕ),
        (I.support : Set X).Finite ∧ k ≠ 0 ∧ ∀ (x : analyticSpace X), ∀ a ∈ anIdeal I x ^ k,
          ∀ t : (cokernel u).presheaf.stalk x, a • t = 0 := by
  obtain ⟨n, B, E, hE, u, hB, hcov, hu⟩ := exists_boxes hX 𝓕
  have : ((analytification X).obj E).IsFinitePresentation :=
    (isAlgebraic_analytification E).isFinitePresentation
  have hcf : (cokernel u).IsFinitePresentation := isFinitePresentation_cokernel u
  have hzero : ∀ i, (B i).ZeroOnBoundary (cokernel u) := fun i x hx hx' ↦ ⟨fun a b ↦ by
    have hz : ∀ a : (cokernel u).presheaf.stalk x, a = 0 := fun a ↦ by
      obtain ⟨t, rfl⟩ := surjective_stalkMap_of_epi (cokernel.π u) x a
      obtain ⟨r, rfl⟩ := hu i x hx hx' t
      rw [← stalkMap_comp_apply, cokernel.condition, stalkMap_zero_apply]
    rw [hz a, hz b]⟩
  obtain ⟨I, k, hI, hk, h⟩ := exists_idealSheaf B hB hcov hzero
  exact ⟨E, hE, u, I, k, hI, hk, h⟩

/-- **The induction step**: if the theorem holds for all closed subschemes `Z ≠ X`, it holds for
`X`. -/
theorem allAlgebraic_of_closed (hX : AllAlgebraicOnClosed X) : AllAlgebraic X := by
  intro 𝓕 h𝓕
  obtain ⟨E, hE, u, I, k, hI, hk, hC⟩ := exists_hom_finite_cokernel hX 𝓕
  have hEa := isAlgebraic_analytification E
  have hEf : ((analytification X).obj E).IsFinitePresentation := hEa.isFinitePresentation
  have hKf : (kernel u).IsFinitePresentation := isFinitePresentation_kernel u
  obtain ⟨E₂, hE₂, u₂, I₂, k₂, hI₂, hk₂, hC₂⟩ := exists_hom_finite_cokernel hX (kernel u)
  have hE₂a := isAlgebraic_analytification E₂
  have hE₂f : ((analytification X).obj E₂).IsFinitePresentation := hE₂a.isFinitePresentation
  have hcf : (cokernel u₂).IsFinitePresentation := isFinitePresentation_cokernel u₂
  -- the image of `u` is algebraic
  have hC₂a : IsAlgebraic (cokernel u₂) := isAlgebraic_of_finite_support I₂ hI₂ k₂ hk₂ _ hC₂
  have hG : IsAlgebraic (cokernel (u₂ ≫ kernel.ι u)) := hE₂a.cokernel hEa _
  obtain ⟨e⟩ := Abelian.nonempty_cokernel_iso u₂ (kernel.ι u)
  have himg : IsAlgebraic (Abelian.image u) :=
    (hC₂a.cokernel hG _).of_iso (e ≪≫ Abelian.coimageIsoImage u)
  exact isAlgebraic_of_finite_quotient (shortExact_image_ι u) h𝓕 himg I hI k hk hC

/-! ### The induction -/

/-- The ideal sheaves on a noetherian scheme satisfy the ascending chain condition. -/
lemma wellFoundedGT_idealSheafData (X : Scheme.{0}) [IsNoetherian X] :
    WellFoundedGT X.IdealSheafData := by
  obtain ⟨n, V, hV, -, hcov⟩ := exists_finite_affine_cover X
  let W : Fin n → X.affineOpens := fun i ↦ ⟨V i, hV i⟩
  have hnoeth : ∀ i, IsNoetherianRing Γ(X, (W i).1) := fun i ↦
    IsLocallyNoetherian.component_noetherian (W i)
  have hwf : ∀ i, WellFoundedLT (Ideal Γ(X, (W i).1))ᵒᵈ := fun i ↦
    have : WellFoundedGT (Ideal Γ(X, (W i).1)) := inferInstance
    inferInstance
  let f : X.IdealSheafData → ∀ i, (Ideal Γ(X, (W i).1))ᵒᵈ := fun I i ↦ OrderDual.toDual (I.ideal (W
      i))
  have hf : StrictAnti f := by
    refine Antitone.strictAnti_of_injective (fun I J h i ↦ h (W i)) fun I J h ↦ ?_
    exact Scheme.IdealSheafData.ext_of_iSup_eq_top W hcov fun i ↦
      OrderDual.toDual.injective (congrFun h i)
  exact hf.wellFoundedGT

/-- For closed immersions `Z' → Z → X`, the ideal of `Z'` in `X` is larger than that of `Z` if
`Z' ≠ Z`. -/
lemma ker_lt_ker_comp {X Z Z' : Scheme.{0}} (j : Z' ⟶ Z) (ι : Z ⟶ X) [IsClosedImmersion j]
    [IsClosedImmersion ι] (hj : j.ker ≠ ⊥) : ι.ker < (j ≫ ι).ker := by
  refine lt_of_le_of_ne (Scheme.Hom.le_ker_comp j ι) fun he ↦ hj ?_
  have hcov : ⨆ V : X.affineOpens, ι ⁻¹ᵁ V.1 = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (ι z)) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hzV⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun V : X.affineOpens ↦ ⟨ι ⁻¹ᵁ V.1, V.2.preimage ι⟩) hcov fun V ↦ ?_
  refine le_antisymm (fun b hb ↦ ?_) bot_le
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hb
  obtain ⟨a, rfl⟩ := ι.app_surjective V.1 V.2 b
  have ha : a ∈ (j ≫ ι).ker.ideal V := by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app]
    exact hb
  rw [← he, Scheme.Hom.ker_apply, RingHom.mem_ker] at ha
  exact (Submodule.mem_bot _).mpr ha

/-- **XII.4.4, essential surjectivity**: for `X` proper over `ℂ`, every coherent analytic sheaf on
`X^an` is isomorphic to `F^an` for a coherent `𝒪_X`-module `F`. -/
theorem allAlgebraic_of_isProper (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] : AllAlgebraic X := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have hwf := wellFoundedGT_idealSheafData X
  suffices H : ∀ (I : X.IdealSheafData) (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))]
      [IsProper (Z ↘ Spec (.of ℂ))] (ι : Z ⟶ X) [ι.IsOver (Spec (.of ℂ))] [IsClosedImmersion ι],
      ι.ker = I → AllAlgebraic Z by
    exact H _ X (𝟙 X) rfl
  intro I
  induction I using hwf.induction with
  | _ I ih =>
  intro Z _ _ ι _ _ hI
  refine allAlgebraic_of_closed fun Z' _ _ j _ _ hj ↦ ?_
  have hlt := ker_lt_ker_comp j ι hj
  rw [hI] at hlt
  have : (j ≫ ι).IsOver (Spec (.of ℂ)) := inferInstance
  exact ih _ hlt Z' (j ≫ ι) rfl

end AnalyticGluing

open AnalyticGluing

/-- **XII.4.4** (GAGA, coherent sheaves): for `X` proper over `ℂ`, `F ↦ F^an` is an equivalence
between
coherent `𝒪_X`-modules and coherent analytic sheaves on `X^an`. This proves
`CoherentEquivalenceStatement`. It differs from SGA only in this: it is stated in universe `0`; a
coherent
analytic sheaf is a module of finite presentation on `X^an` (the same by Oka's theorem); the
equivalence
is stated as full faithfulness and essential surjectivity; and `X^an` is built for separated `X`. -/
theorem coherentEquivalenceStatement : CoherentEquivalenceStatement :=
  fun X _ _ ↦
    have : IsNoetherian X := isNoetherian_of_isProper
    ⟨fun F _ ↦ isFinitePresentation_analytification F,
      fun F G _ _ ↦ bijective_analytification_map_of_isProper X F G,
      fun 𝓕 h𝓕 ↦ allAlgebraic_of_isProper X 𝓕 h𝓕⟩

end SGA.SGA1.ExposeXII
