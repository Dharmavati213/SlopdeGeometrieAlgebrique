/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.AdicSheafSystem
import SGA.Foundations.Cohomology.Thickening
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Chain

/-!
# Sections on the infinitesimal neighbourhoods of a closed subscheme

Let `f : X ⟶ Spec A` be a morphism, `A` noetherian, `I ⊆ A` an ideal, `i : Y ⟶ X` the closed subscheme with ideal
`I 𝒪_X`, and `M` a quasi-coherent module on `X`. Let `Y_n` be the closed subscheme with ideal `Iⁿ⁺¹ 𝒪_X`. The
sections of `M / Iⁿ⁺¹ M` on `X` are the sections of the restriction of `M` to `Y_n`.

* `CohomologyAux.quotientIsoPushforward`: `M / Iⁿ⁺¹ M` is the direct image of the restriction of `M` to `Y_n`.
* `CohomologyAux.isInfinitesimalSectionsComplete_of_bijective`: if `Γ(X, M)` is the limit of the `Γ(X, M / Iⁿ⁺¹ M)`,
  then it is the limit of the `Γ(Y_n, M)`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open Stacks.Algebraization (nthInfinitesimalNeighbourhood nthInfinitesimalNeighbourhoodι
  nthInfinitesimalNeighbourhoodTransition)

namespace AlgebraicGeometry.CohomologyAux

section Restrict

variable {X Z Z' : Scheme.{u}} (M : X.Modules)

/-- For `Z ⟶ Z' ⟶ X`, the map from the restriction of `M` to `Z'` to the restriction of `M` to `Z`. -/
noncomputable def restrictionMap (g : Z ⟶ Z') (h : Z' ⟶ X) (k : Z ⟶ X) (w : g ≫ h = k) :
    (Scheme.Modules.pullback h).obj M ⟶ (Scheme.Modules.pushforward g).obj ((Scheme.Modules.pullback k).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app _ ≫ (Scheme.Modules.pushforward g).map
    ((Scheme.Modules.pullbackComp g h).hom.app M ≫ (Scheme.Modules.pullbackCongr w).hom.app M)

/-- The map of `restrictionMap`, on `X`. -/
noncomputable def pushforwardRestrictionMap (g : Z ⟶ Z') (h : Z' ⟶ X) (k : Z ⟶ X) (w : g ≫ h = k) :
    (Scheme.Modules.pushforward h).obj ((Scheme.Modules.pullback h).obj M) ⟶
      (Scheme.Modules.pushforward k).obj ((Scheme.Modules.pullback k).obj M) :=
  (Scheme.Modules.pushforward h).map (restrictionMap M g h k w) ≫
    (Scheme.Modules.pushforwardComp g h).hom.app _ ≫ (Scheme.Modules.pushforwardCongr w).hom.app _

theorem unit_comp_pushforwardRestrictionMap (g : Z ⟶ Z') (h : Z' ⟶ X) (k : Z ⟶ X) (w : g ≫ h = k) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M ≫ pushforwardRestrictionMap M g h k w =
      (Scheme.Modules.pullbackPushforwardAdjunction k).unit.app M := by
  subst w
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  have h1 := Scheme.Modules.pullbackApp_comp g h M V s
  refine Eq.trans ?_ h1.symm
  change ((Scheme.Modules.pullback (g ≫ h)).obj M).presheaf.map (eqToHom rfl).op
    (((Scheme.Modules.pullbackComp g h).hom.app M ≫ (Scheme.Modules.pullbackCongr rfl).hom.app M).app (g ⁻¹ᵁ h ⁻¹ᵁ V)
      (Scheme.Modules.pullbackApp g _ _ (Scheme.Modules.pullbackApp h M V s))) = _
  have h2 : (Scheme.Modules.pullbackComp g h).hom.app M ≫ (Scheme.Modules.pullbackCongr (f := g ≫ h) rfl).hom.app M =
      (Scheme.Modules.pullbackComp g h).hom.app M := by
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
  rw [h2, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The map on global sections of Stacks, in terms of `pushforwardRestrictionMap`. -/
theorem pullbackSectionsMap_restrict {P Q : Over X} (g : P ⟶ Q)
    (y : Γ((Scheme.Modules.pushforward Q.hom).obj ((Scheme.Modules.pullback Q.hom).obj M), ⊤)) :
    pullbackSectionsMap M g (((Scheme.Modules.pullback Q.hom).obj M).presheaf.map
        (eqToHom (show ⊤ = Q.hom ⁻¹ᵁ ⊤ by simp)).op y) =
      ((Scheme.Modules.pullback P.hom).obj M).presheaf.map (eqToHom (show ⊤ = P.hom ⁻¹ᵁ ⊤ by simp)).op
        ((pushforwardRestrictionMap M g.left Q.hom P.hom (Over.w g)).app ⊤ y) := by
  have hb : (restrictionMap M g.left Q.hom P.hom (Over.w g)).app ⊤ (((Scheme.Modules.pullback Q.hom).obj M).presheaf.map
      (eqToHom (show ⊤ = Q.hom ⁻¹ᵁ ⊤ by simp)).op y) =
      ((Scheme.Modules.pushforward g.left).obj ((Scheme.Modules.pullback P.hom).obj M)).presheaf.map
        (eqToHom (show ⊤ = Q.hom ⁻¹ᵁ ⊤ by simp)).op
          ((restrictionMap M g.left Q.hom P.hom (Over.w g)).app (Q.hom ⁻¹ᵁ ⊤) y) :=
    hom_app_presheaf_map (restrictionMap M g.left Q.hom P.hom (Over.w g)) (eqToHom (show ⊤ = Q.hom ⁻¹ᵁ ⊤ by simp))
      (show Γ((Scheme.Modules.pullback Q.hom).obj M, Q.hom ⁻¹ᵁ ⊤) from y)
  refine (congrArg (((Scheme.Modules.pullback P.hom).obj M).presheaf.map (eqToHom (by simp)).op) hb).trans ?_
  let N := (Scheme.Modules.pullback P.hom).obj M
  have key : ∀ {W₁ W₂ W₃ W₄ : P.left.Opens} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₄) (c : W₁ ⟶ W₃) (d : W₃ ⟶ W₄) (z : Γ(N, W₄)),
      N.presheaf.map a.op (N.presheaf.map b.op z) = N.presheaf.map c.op (N.presheaf.map d.op z) := by
    intro W₁ W₂ W₃ W₄ a b c d z
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact key _ _ _ _ _

end Restrict

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A) {X Y : Scheme.{u}} (f : X ⟶ Spec A) (M : X.Modules)
  [M.IsQuasicoherent] (i : Y ⟶ X) [IsClosedImmersion i]
  (hi : ∀ V : X.Opens, IsAffineOpen V → RingHom.ker (i.app V).hom = idealV f I V 1)

include hi in
omit [IsNoetherianRing A] in
/-- The ideal of `Y_n`. -/
theorem ker_nthInfinitesimalNeighbourhoodι_app (n : ℕ) {V : X.Opens} (hV : IsAffineOpen V) :
    RingHom.ker ((nthInfinitesimalNeighbourhoodι i n).app V).hom = idealV f I V (n + 1) := by
  have h1 := Stacks.Algebraization.ker_nthInfinitesimalNeighbourhoodι i n
  have h2 := congrArg (fun K : X.IdealSheafData ↦ K.ideal ⟨V, hV⟩) h1
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at h2
  rw [h2, hi V hV, idealV, idealV, pow_one, ← Ideal.map_pow]

/-- The restriction of `M` to `Y_n`, as a module on `X`. -/
noncomputable abbrev restrictNeighbourhood (n : ℕ) : X.Modules :=
  (Scheme.Modules.pushforward (nthInfinitesimalNeighbourhoodι i n)).obj
    ((Scheme.Modules.pullback (nthInfinitesimalNeighbourhoodι i n)).obj M)

/-- The map from `M` to its restriction to `Y_n`. -/
noncomputable abbrev toRestrictNeighbourhood (n : ℕ) : M ⟶ restrictNeighbourhood M i n :=
  (Scheme.Modules.pullbackPushforwardAdjunction (nthInfinitesimalNeighbourhoodι i n)).unit.app M

include hi in
omit [IsNoetherianRing A] [M.IsQuasicoherent] in
theorem smulEnd_comp_toRestrictNeighbourhood (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    M.smulEnd (f.specStructureRingHom a) ≫ toRestrictNeighbourhood M i n = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  refine section_ext_affine fun V hV hVU ↦ ?_
  have h1 : (restrictNeighbourhood M i n).presheaf.map (homOfLE hVU).op
      ((M.smulEnd (f.specStructureRingHom a) ≫ toRestrictNeighbourhood M i n).app U s) =
      (toRestrictNeighbourhood M i n).app V ((M.smulEnd (f.specStructureRingHom a)).app V
        (M.presheaf.map (homOfLE hVU).op s)) :=
    (hom_app_presheaf_map (M.smulEnd (f.specStructureRingHom a) ≫ toRestrictNeighbourhood M i n)
      (homOfLE hVU) s).symm
  have h2 : (toRestrictNeighbourhood M i n).app V ((M.smulEnd (f.specStructureRingHom a)).app V
      (M.presheaf.map (homOfLE hVU).op s)) = 0 := by
    refine Scheme.Modules.pullbackApp_eq_zero_of_mem_smul_top (nthInfinitesimalNeighbourhoodι i n) M _ ?_
    rw [ker_nthInfinitesimalNeighbourhoodι_app I f i hi n hV]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (structMapV f V) ha) Submodule.mem_top
  exact (h1.trans h2).trans (map_zero _).symm

/-- The map from `M / Iⁿ⁺¹ M` to the restriction of `M` to `Y_n`. -/
noncomputable def quotientToPushforward (n : ℕ) : M.quotientIdealPow f I n ⟶ restrictNeighbourhood M i n :=
  cokernel.desc _ (toRestrictNeighbourhood M i n) (Sigma.hom_ext _ _ fun a ↦ by
    simp only [Scheme.Modules.idealPowSMul, Sigma.ι_desc_assoc, comp_zero]
    exact smulEnd_comp_toRestrictNeighbourhood I f M i hi n a.2)

omit [IsNoetherianRing A] [M.IsQuasicoherent] in
theorem toQuotientIdealPow_quotientToPushforward (n : ℕ) :
    M.toQuotientIdealPow f I n ≫ quotientToPushforward I f M i hi n = toRestrictNeighbourhood M i n :=
  cokernel.π_desc _ _ _

/-- `M / Iⁿ⁺¹ M` is the restriction of `M` to `Y_n`. -/
theorem isIso_quotientToPushforward (n : ℕ) : IsIso (quotientToPushforward I f M i hi n) := by
  have : (restrictNeighbourhood M i n).IsQuasicoherent := isQuasicoherent_pushforward _ _
  refine isIso_of_bijective_app_affine _ fun V hV ↦ ?_
  have key : ∀ s : Γ(M, V), (quotientToPushforward I f M i hi n).app V ((M.toQuotientIdealPow f I n).app V s) =
      Scheme.Modules.pullbackApp (nthInfinitesimalNeighbourhoodι i n) M V s := fun s ↦
    (Scheme.Modules.Hom.comp_app_apply _ _ _ s).symm.trans
      (congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ V s) (toQuotientIdealPow_quotientToPushforward I f M i hi n))
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := toQuotientIdealPow_app_surjective I f n hV (M := M) q
    have h1 := Scheme.Modules.mem_smul_top_of_pullbackApp_eq_zero (nthInfinitesimalNeighbourhoodι i n) M hV s
      ((key s).symm.trans hq)
    rw [ker_nthInfinitesimalNeighbourhoodι_app I f i hi n hV] at h1
    rw [quotientIdealPow_app_eq_zero_iff I f M n hV]
    rwa [idealV, pow_one, ← Ideal.map_pow]
  · obtain ⟨s, rfl⟩ := Scheme.Modules.surjective_pullbackApp_of_isClosedImmersion
      (nthInfinitesimalNeighbourhoodι i n) M hV y
    exact ⟨_, key s⟩

/-- `M / Iⁿ⁺¹ M` is the restriction of `M` to `Y_n`. -/
noncomputable def quotientIsoPushforward (n : ℕ) : M.quotientIdealPow f I n ≅ restrictNeighbourhood M i n :=
  have := isIso_quotientToPushforward I f M i hi n
  asIso (quotientToPushforward I f M i hi n)

omit [IsNoetherianRing A] [M.IsQuasicoherent] in
/-- The isomorphisms are compatible with restriction from `Y_{n+1}` to `Y_n`. -/
theorem quotientToPushforward_comp_restriction (n : ℕ)
    (g : nthInfinitesimalNeighbourhood i n ⟶ nthInfinitesimalNeighbourhood i (n + 1))
    (w : g ≫ nthInfinitesimalNeighbourhoodι i (n + 1) = nthInfinitesimalNeighbourhoodι i n) :
    quotientToPushforward I f M i hi (n + 1) ≫ pushforwardRestrictionMap M g _ _ w =
      M.quotientIdealPowMap f I n ≫ quotientToPushforward I f M i hi n := by
  rw [← cancel_epi (M.toQuotientIdealPow f I (n + 1)), ← Category.assoc, toQuotientIdealPow_quotientToPushforward,
    unit_comp_pushforwardRestrictionMap, Scheme.Modules.toQuotientIdealPow_comp_map_assoc,
    toQuotientIdealPow_quotientToPushforward]

/-- The sections of `M / Iⁿ⁺¹ M` are the sections of `M` on `Y_n`. -/
noncomputable def quotientSectionsMap (n : ℕ) :
    Γ(M.quotientIdealPow f I n, ⊤) ⟶ Γ((Scheme.Modules.pullback (nthInfinitesimalNeighbourhoodι i n)).obj M, ⊤) :=
  (quotientToPushforward I f M i hi n).app ⊤ ≫
    ((Scheme.Modules.pullback (nthInfinitesimalNeighbourhoodι i n)).obj M).presheaf.map (eqToHom (by simp)).op

theorem bijective_quotientSectionsMap (n : ℕ) : Function.Bijective (quotientSectionsMap I f M i hi n) := by
  have := isIso_quotientToPushforward I f M i hi n
  have h1 : IsIso ((quotientToPushforward I f M i hi n).app ⊤) := inferInstance
  have h2 : IsIso (((Scheme.Modules.pullback (nthInfinitesimalNeighbourhoodι i n)).obj M).presheaf.map
      (eqToHom (show ⊤ = nthInfinitesimalNeighbourhoodι i n ⁻¹ᵁ ⊤ by simp)).op) := inferInstance
  have h3 : IsIso (quotientSectionsMap I f M i hi n) := IsIso.comp_isIso' h1 h2
  exact ConcreteCategory.bijective_of_isIso _

omit [IsNoetherianRing A] [M.IsQuasicoherent] in
theorem quotientSectionsMap_app (n : ℕ) (t : Γ(M, ⊤)) :
    quotientSectionsMap I f M i hi n ((M.toQuotientIdealPow f I n).app ⊤ t) =
      pullbackGlobalSections (nthInfinitesimalNeighbourhoodι i n) M t := by
  have h : (quotientToPushforward I f M i hi n).app ⊤ ((M.toQuotientIdealPow f I n).app ⊤ t) =
      (toRestrictNeighbourhood M i n).app ⊤ t :=
    (Scheme.Modules.Hom.comp_app_apply _ _ _ t).symm.trans
      (congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ ⊤ t) (toQuotientIdealPow_quotientToPushforward I f M i hi n))
  exact congrArg (((Scheme.Modules.pullback (nthInfinitesimalNeighbourhoodι i n)).obj M).presheaf.map
    (eqToHom (by simp)).op) h

omit [IsNoetherianRing A] [M.IsQuasicoherent] in
/-- Restriction of sections from `Y_{n+1}` to `Y_n`. -/
theorem pullbackSectionsMap_quotientSectionsMap (n : ℕ) (x : Γ(M.quotientIdealPow f I (n + 1), ⊤)) :
    pullbackSectionsMap M (nthInfinitesimalNeighbourhoodTransition i (Nat.le_succ n))
        (quotientSectionsMap I f M i hi (n + 1) x) =
      quotientSectionsMap I f M i hi n ((M.quotientIdealPowMap f I n).app ⊤ x) := by
  have w := Over.w (nthInfinitesimalNeighbourhoodTransition i (Nat.le_succ n))
  have h1 : (quotientToPushforward I f M i hi n).app ⊤ ((M.quotientIdealPowMap f I n).app ⊤ x) =
      (pushforwardRestrictionMap M _ _ _ w).app ⊤ ((quotientToPushforward I f M i hi (n + 1)).app ⊤ x) :=
    (Scheme.Modules.Hom.comp_app_apply _ _ _ x).symm.trans
      ((congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ ⊤ x)
        (quotientToPushforward_comp_restriction I f M i hi n _ w)).symm.trans
          (Scheme.Modules.Hom.comp_app_apply _ _ _ x))
  refine (pullbackSectionsMap_restrict M (nthInfinitesimalNeighbourhoodTransition i (Nat.le_succ n))
    ((quotientToPushforward I f M i hi (n + 1)).app ⊤ x)).trans ?_
  exact congrArg (((Scheme.Modules.pullback (nthInfinitesimalNeighbourhoodι i n)).obj M).presheaf.map
    (eqToHom (by simp)).op) h1.symm

/-- The isomorphism `H⁰(X, M) = Γ(X, M)` is natural. -/
theorem equiv₀_map_eq_app {M' N' : X.Modules} (φ : M' ⟶ N') (x : M'.H 0) :
    Scheme.Modules.H.equiv₀ N' (Scheme.Modules.H'.map φ 0 ⊤ x) = φ.app ⊤ (Scheme.Modules.H.equiv₀ M' x) :=
  CategoryTheory.Sheaf.H'.equiv₀_naturality (Scheme.Modules.Hom.toAbSheaf φ) x

include hi in
/-- If `Γ(X, M)` is the limit of the `Γ(X, M / Iⁿ⁺¹ M)`, then it is the limit of the sections of `M` on the
infinitesimal neighbourhoods `Y_n`. -/
theorem isInfinitesimalSectionsComplete_of_bijective (h : Function.Bijective (M.toFormalLimit f I 0)) :
    Stacks.Algebraization.IsInfinitesimalSectionsComplete i M := by
  intro s hs
  choose q hq using fun n ↦ (bijective_quotientSectionsMap I f M i hi n).2 (s n)
  have hcompat : ∀ n, (M.quotientIdealPowMap f I n).app ⊤ (q (n + 1)) = q n := fun n ↦ by
    refine (bijective_quotientSectionsMap I f M i hi n).1 ?_
    rw [← pullbackSectionsMap_quotientSectionsMap, hq, hq]
    exact hs n (n + 1) (Nat.le_succ n)
  let z : M.formalLimit f I 0 := ⟨fun n ↦ (Scheme.Modules.H.equiv₀ _).symm (q n), fun n ↦ by
    refine (Scheme.Modules.H.equiv₀ _).injective ?_
    rw [equiv₀_map_eq_app, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hcompat]⟩
  -- a section `t` of `M` restricts to `s` if and only if its image in the limit is `z`
  have key : ∀ t : Γ(M, ⊤), (∀ n, pullbackGlobalSections (nthInfinitesimalNeighbourhoodι i n) M t = s n) ↔
      M.toFormalLimit f I 0 ((Scheme.Modules.H.equiv₀ M).symm t) = z := by
    intro t
    have h1 : ∀ n, (Scheme.Modules.H.equiv₀ _) ((M.toFormalLimit f I 0 ((Scheme.Modules.H.equiv₀ M).symm t)).1 n) =
        (M.toQuotientIdealPow f I n).app ⊤ t := fun n ↦
      (equiv₀_map_eq_app _ _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))
    constructor
    · intro ht
      refine Subtype.ext (funext fun n ↦ (Scheme.Modules.H.equiv₀ _).injective ?_)
      rw [h1]
      change _ = Scheme.Modules.H.equiv₀ _ ((Scheme.Modules.H.equiv₀ _).symm (q n))
      rw [LinearEquiv.apply_symm_apply]
      refine (bijective_quotientSectionsMap I f M i hi n).1 ?_
      rw [quotientSectionsMap_app, hq, ht]
    · intro ht n
      rw [← quotientSectionsMap_app I f M i hi, ← h1, ht, ← hq]
      change quotientSectionsMap I f M i hi n (Scheme.Modules.H.equiv₀ _ ((Scheme.Modules.H.equiv₀ _).symm (q n))) = _
      rw [LinearEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := h.2 z
  refine ⟨Scheme.Modules.H.equiv₀ M x, (key _).2 (by rw [LinearEquiv.symm_apply_apply, hx]), fun t ht ↦ ?_⟩
  have h2 := h.1 (((key t).1 ht).trans hx.symm)
  rw [← h2, LinearEquiv.apply_symm_apply]

end AlgebraicGeometry.CohomologyAux
