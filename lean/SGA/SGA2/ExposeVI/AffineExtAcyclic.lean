/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SchemeExtSequence
import SGA.SGA2.ExposeVI.AffineInternalHomNaturality
import SGA.SGA2.ExposeII.AffineExactness
import SGA.SGA2.ExposeI.RightDerivedZeroNaturality

/-!
# SGA 2, VI.2: injective modules over a noetherian ring have no higher sheaf Ext

Let `R` be a noetherian ring, `E` an injective `R`-module and `M` a finite `R`-module. Then
`ℰxtⁱ(M~, E~) = 0` for `i > 0` (`isZero_schemeExt_tilde_of_injective`). The sheaf `E~` need not be
shown injective among all `𝒪`-modules: one writes `M` as a quotient of a finite free module and
argues by induction on `i`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- The derived functors in positive degrees of a functor isomorphic to the identity are zero. -/
theorem isZero_rightDerived_succ_of_iso_id {C : Type*} [Category C] [Abelian C]
    [HasInjectiveResolutions C] (F : C ⥤ C) [F.Additive] (e : F ≅ 𝟭 C) (n : ℕ) (A : C) :
    IsZero ((F.rightDerived (n + 1)).obj A) := by
  let I := injectiveResolution A
  have : (𝟭 C).Additive := inferInstance
  refine IsZero.of_iso ?_ ((ExposeI.rightDerivedFunctorIso e (n + 1)).app A ≪≫
    I.isoRightDerivedObj (𝟭 C) (n + 1))
  have h : I.cocomplex.ExactAt (n + 1) := I.cocomplex_exactAt_succ n
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp h

/-- `ℰxtⁱ(𝒪, G) = 0` for `i > 0`. -/
theorem isZero_schemeExt_unit_succ (n : ℕ) (G : X.Modules) :
    IsZero ((schemeExt (SheafOfModules.unit X.ringCatSheaf) (n + 1)).obj G) :=
  isZero_rightDerived_succ_of_iso_id _ schemeHomUnitIso n G

/-- `ℋom(F, -) ≅ ℋom(F', -)` for isomorphic modules `F`, `F'`. -/
def schemeHomFunctorIsoOfIso {F F' : X.Modules} (e : F ≅ F') :
    schemeHomFunctor F ≅ schemeHomFunctor F' where
  hom := schemeHomPrecomp e.inv
  inv := schemeHomPrecomp e.hom
  hom_inv_id := by
    ext G : 2
    exact (schemeModuleInternalHomSourceIso e G).hom_inv_id
  inv_hom_id := by
    ext G : 2
    exact (schemeModuleInternalHomSourceIso e G).inv_hom_id

/-- `ℰxtⁿ(F, -) ≅ ℰxtⁿ(F', -)` for isomorphic modules `F`, `F'`. -/
def schemeExtIsoOfIso {F F' : X.Modules} (e : F ≅ F') (n : ℕ) : schemeExt F n ≅ schemeExt F' n :=
  ExposeI.rightDerivedFunctorIso (schemeHomFunctorIsoOfIso e) n

section Affine

variable {R : CommRingCat.{u}}

/-- `M ↦ M~` sends short exact sequences to short exact sequences of modules. -/
theorem tilde_map_shortExact {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (S.map (tilde.functor R)).ShortExact := by
  have h := ExposeII.affineTildeAb_shortExact hS
  have hf : Mono ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map (tilde.map S.f)) := h.mono_f
  have hg : Epi ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map (tilde.map S.g)) := h.epi_g
  let T : ShortComplex (SheafOfModules.{u} (Spec R).ringCatSheaf) :=
    ShortComplex.mk (tilde.map S.f) (tilde.map S.g) (S.map (tilde.functor R)).zero
  have : Mono T.f := (SheafOfModules.toSheaf (Spec R).ringCatSheaf).mono_of_mono_map hf
  have : Epi T.g := (SheafOfModules.toSheaf (Spec R).ringCatSheaf).epi_of_epi_map hg
  have hT : T.ShortExact :=
    ⟨(T.exact_map_iff_of_faithful (SheafOfModules.toSheaf (Spec R).ringCatSheaf)).mp h.exact⟩
  exact hT

/-- The sheaf Ext of a zero module is zero. -/
theorem isZero_schemeExt_of_isZero {F : X.Modules} (hF : IsZero F) (n : ℕ) (G : X.Modules) :
    IsZero ((schemeExt F n).obj G) := by
  let I := injectiveResolution G
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj (schemeHomFunctor F) n)
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  ext U φ
  apply moduleLocalHom_ext
  intro V x
  have hx : (x : F.val.obj (op V.left)) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun a : F ⟶ F => a.val.app (op V.left))
      ((IsZero.iff_id_eq_zero F).mp hF)) x
  change φ.val.app (op V) x = 0
  rw [hx]
  exact map_zero (φ.val.app (op V)).hom

/-- The short exact sequence `0 → R → Rᵏ⁺¹ → Rᵏ → 0`. -/
def finiteFreeSequence (R : CommRingCat.{u}) (k : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (X₁ := ModuleCat.of R R) (X₂ := ModuleCat.of R (Fin (k + 1) → R))
    (X₃ := ModuleCat.of R (Fin k → R))
    (ModuleCat.ofHom (LinearMap.single R (fun _ => R) 0))
    (ModuleCat.ofHom (LinearMap.funLeft R R Fin.succ)) (by
      refine ModuleCat.hom_ext (LinearMap.ext fun r => funext fun i => ?_)
      exact Pi.single_eq_of_ne (M := fun _ : Fin (k + 1) => R) (Fin.succ_ne_zero i) r)

theorem finiteFreeSequence_shortExact (k : ℕ) : (finiteFreeSequence R k).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro v hv
    refine ⟨v 0, ?_⟩
    have hv' : ∀ i : Fin k, v i.succ = 0 := fun i => congrFun hv i
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Pi.single_eq_same (M := fun _ : Fin (k + 1) => R) 0 (v 0)
    · exact (Pi.single_eq_of_ne (M := fun _ : Fin (k + 1) => R) (Fin.succ_ne_zero i) (v 0)).trans
        (hv' i).symm
  · exact (ModuleCat.mono_iff_injective _).mpr (Pi.single_injective (M := fun _ => R) 0)
  · refine (ModuleCat.epi_iff_surjective _).mpr fun v => ⟨Fin.cons 0 v, ?_⟩
    funext i
    rfl

/-- `ℰxtⁱ((Rᵏ)~, G) = 0` for `i > 0`. -/
theorem isZero_schemeExt_finiteFree_succ (k n : ℕ) (G : (Spec R).Modules) :
    IsZero ((schemeExt (tilde (ModuleCat.of R (Fin k → R))) (n + 1)).obj G) := by
  induction k with
  | zero =>
    refine isZero_schemeExt_of_isZero ?_ _ _
    exact (tilde.functor R).map_isZero (ModuleCat.isZero_of_subsingleton _)
  | succ k ih =>
    have hT := tilde_map_shortExact (finiteFreeSequence_shortExact (R := R) k)
    exact isZero_rightDerived_X₂
      (schemeHomSequence ((finiteFreeSequence R k).map (tilde.functor R)))
      (fun G _ => schemeHomSequence_shortExact _ hT G) G (n + 1) ih
      ((isZero_schemeExt_unit_succ n G).of_iso ((schemeExtIsoOfIso tildeSelf (n + 1)).app G))

/-- For `E` injective and `K ⊆ P` finitely presented, `ℋom(P~, E~) → ℋom(K~, E~)` is epi. -/
theorem epi_schemeHomPrecomp_tilde {K P : ModuleCat.{u} R} [Module.FinitePresentation R K]
    [Module.FinitePresentation R P] (a : K ⟶ P) [Mono a] (E : ModuleCat.{u} R) [Injective E] :
    Epi ((schemeHomPrecomp (tilde.map a)).app (tilde E)) := by
  have hs : Epi (ModuleCat.ofHom (LinearMap.lcomp R E a.hom)) := by
    refine (ModuleCat.epi_iff_surjective _).mpr fun φ => ?_
    refine ⟨(Injective.factorThru (ModuleCat.ofHom φ) a).hom, ?_⟩
    have h := Injective.comp_factorThru (ModuleCat.ofHom φ) a
    exact congrArg ModuleCat.Hom.hom h
  have ht : Epi ((tilde.functor R).map (ModuleCat.ofHom (LinearMap.lcomp R E a.hom))) :=
    inferInstance
  have h := affineInternalHomIso_precomp P a E
  have h1 : Epi (tilde.map (ModuleCat.ofHom (LinearMap.lcomp R E a.hom)) ≫
      (affineInternalHomIso K E).hom) :=
    @epi_comp _ _ _ _ _ _ ht _ inferInstance
  have h2 : Epi ((affineInternalHomIso P E).hom ≫
      (schemeHomPrecomp (tilde.map a)).app (tilde E)) := by
    have e : (affineInternalHomIso P E).hom ≫ (schemeHomPrecomp (tilde.map a)).app (tilde E) =
        tilde.map (ModuleCat.ofHom (LinearMap.lcomp R E a.hom)) ≫
          (affineInternalHomIso K E).hom := h.symm
    rw [e]
    exact h1
  exact @epi_of_epi _ _ _ _ _ _ _ h2

/-- In degree zero, `ℰxt⁰` of a map is epi if `ℋom` of it is. -/
theorem epi_rightDerived_zero_app {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasInjectiveResolutions C] {P Q : C ⥤ D} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteLimits Q] (α : P ⟶ Q) (A : C) (h : Epi (α.app A)) :
    Epi ((α.rightDerived 0).app A) := by
  have e := ExposeI.rightDerivedZeroIsoSelf_natTrans α A
  have h1 : Epi ((α.rightDerived 0).app A ≫ Q.rightDerivedZeroIsoSelf.hom.app A) := by
    rw [e]
    exact epi_comp _ _
  have h2 : (α.rightDerived 0).app A =
      ((α.rightDerived 0).app A ≫ Q.rightDerivedZeroIsoSelf.hom.app A) ≫
        Q.rightDerivedZeroIsoSelf.inv.app A := by
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [h2]
  exact epi_comp _ _

/-- A finite module is a quotient of a finite free one, as a short exact sequence. -/
theorem exists_finiteFree_shortExact [IsNoetherianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] : ∃ (k : ℕ) (S : ShortComplex (ModuleCat.{u} R)),
      S.ShortExact ∧ S.X₂ = ModuleCat.of R (Fin k → R) ∧ S.X₃ = M ∧ Module.Finite R S.X₁ := by
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R M
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker π).subtype) (ModuleCat.ofHom π) (by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact x.property)
  refine ⟨k, S, ?_, rfl, rfl, inferInstanceAs (Module.Finite R (LinearMap.ker π))⟩
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun v hv => ⟨⟨v, hv⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr hπ

/-- **Injective modules over a noetherian ring have no higher sheaf Ext**: if `R` is noetherian, `E`
injective and `M` finite, then `ℰxtⁱ(M~, E~) = 0` for `i > 0`. -/
theorem isZero_schemeExt_tilde_of_injective [IsNoetherianRing R] (E : ModuleCat.{u} R)
    [Injective E] (n : ℕ) : ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      IsZero ((schemeExt (tilde M) (n + 1)).obj (tilde E)) := by
  induction n with
  | zero =>
    intro M _
    obtain ⟨k, S, hS, h2, h3, h1⟩ := exists_finiteFree_shortExact M
    subst h3
    have : Module.Finite R S.X₂ := h2 ▸ inferInstanceAs (Module.Finite R (Fin k → R))
    have : Module.FinitePresentation R S.X₁ := Module.finitePresentation_of_finite _ _
    have : Module.FinitePresentation R S.X₂ := Module.finitePresentation_of_finite _ _
    have : Mono S.f := hS.mono_f
    have hT := tilde_map_shortExact hS
    refine isZero_rightDerived_X₁_succ (schemeHomSequence (S.map (tilde.functor R)))
      (fun G _ => schemeHomSequence_shortExact _ hT G) (tilde E) 0 ?_ ?_
    · have : PreservesFiniteLimits (schemeHomSequence (S.map (tilde.functor R))).X₂ :=
        inferInstanceAs (PreservesFiniteLimits (schemeHomFunctor (tilde S.X₂)))
      have : PreservesFiniteLimits (schemeHomSequence (S.map (tilde.functor R))).X₃ :=
        inferInstanceAs (PreservesFiniteLimits (schemeHomFunctor (tilde S.X₁)))
      exact epi_rightDerived_zero_app (schemeHomSequence (S.map (tilde.functor R))).g (tilde E)
        (epi_schemeHomPrecomp_tilde S.f E)
    · have h := isZero_schemeExt_finiteFree_succ k 0 (tilde E)
      rw [← h2] at h
      exact h
  | succ n ih =>
    intro M _
    obtain ⟨k, S, hS, h2, h3, h1⟩ := exists_finiteFree_shortExact M
    subst h3
    have hT := tilde_map_shortExact hS
    refine isZero_rightDerived_X₁_succ_of_isZero (schemeHomSequence (S.map (tilde.functor R)))
      (fun G _ => schemeHomSequence_shortExact _ hT G) (tilde E) (n + 1) (ih S.X₁) ?_
    have h := isZero_schemeExt_finiteFree_succ k (n + 1) (tilde E)
    rw [← h2] at h
    exact h

end Affine

end SGA.SGA2.ExposeVI
