/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.Devissage
import SGA.SGA1.ExposeXII.RelativeComparisonChangeBase

/-!
# SGA 1, XII.4.2: reduction steps

* `IsRelativelyComparable.of_total`: XII.4.2 for a finite direct sum follows from XII.4.2 for the summands.
* `isRelativelyComparable_iff_of_bijective`: let `G ⟶ Q` be a map of coherent modules that is bijective on an affine open
  set `U`. If XII.4.2 holds for the coherent modules supported on the complement of `U`, then it holds for `G` if and only
  if it holds for `Q`.
* `isRelativelyComparable_of_vanishesOff_range`: let `ι : Z ⟶ X` be a closed immersion. If XII.4.2 holds for `f ι` and all
  coherent modules on `Z`, then it holds for `f` and all coherent modules supported on `ι(Z)`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry AnalyticGeometry

namespace CategoryTheory

/-- The derived functors are additive. -/
instance additive_rightDerived {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasInjectiveResolutions A] (F : A ⥤ B) [F.Additive] (n : ℕ) : (F.rightDerived n).Additive where
  map_add {X Y u v} := by
    let I := injectiveResolution X
    let J := injectiveResolution Y
    obtain ⟨α, hα⟩ := exists_injectiveResolution_lift (I := I) J u
    obtain ⟨β, hβ⟩ := exists_injectiveResolution_lift (I := I) J v
    have key (w : X ⟶ Y) (γ : I.cocomplex ⟶ J.cocomplex) (hγ : I.aug ≫ γ.f 0 = w ≫ J.aug) :
        (F.rightDerived n).map w = (I.isoRightDerivedObj' F n).hom ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map γ) n ≫ (J.isoRightDerivedObj' F n).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact InjectiveResolution.isoRightDerivedObj_hom_naturality w I J γ hγ F n
    rw [key u α hα, key v β hβ, key (u + v) (α + β) (by
      rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, hα, hβ, Preadditive.add_comp]), Functor.map_add,
      HomologicalComplex.homologyMap_add, Preadditive.add_comp, Preadditive.comp_add]

end CategoryTheory

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules CohomologyAux

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.2 for a module that is a finite direct sum of modules for which XII.4.2 holds. -/
theorem IsRelativelyComparable.of_total {k : ℕ} {F : X.toLocallyRingedSpace.Modules}
    (G : Fin k → X.toLocallyRingedSpace.Modules) (i : ∀ j, G j ⟶ F) (π : ∀ j, F ⟶ G j)
    (htot : ∑ j, π j ≫ i j = 𝟙 F) (h : ∀ j, IsRelativelyComparable f (G j)) : IsRelativelyComparable f F := by
  rw [isRelativelyComparable_iff]
  intro p
  let A := (LocallyRingedSpace.Modules.pushforward f.toLRSHom ⋙ modulesAn Y).rightDerived p
  let B := (LocallyRingedSpace.Modules.pushforward (analyticMap f)).rightDerived p
  have hAadd : A.Additive := additive_rightDerived _ p
  have hBadd : B.Additive := additive_rightDerived _ p
  have hj (j : Fin k) : IsIso (relativeMap f (G j) p) := (isRelativelyComparable_iff f (G j)).mp (h j) p
  have hi (j : Fin k) : A.map (i j) ≫ relativeMap f F p = relativeMap f (G j) p ≫ B.map ((modulesAn X).map (i j)) :=
    derivedComparison_square _ _ _ _ _ _ p
  have hπ (j : Fin k) : A.map (π j) ≫ relativeMap f (G j) p = relativeMap f F p ≫ B.map ((modulesAn X).map (π j)) :=
    derivedComparison_square _ _ _ _ _ _ p
  have hA : ∑ j, A.map (π j) ≫ A.map (i j) = 𝟙 (A.obj F) := by
    rw [← A.map_id, ← htot, A.map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (A.map_comp _ _).symm
  have hB : ∑ j, B.map ((modulesAn X).map (π j)) ≫ B.map ((modulesAn X).map (i j)) =
      𝟙 (B.obj ((modulesAn X).obj F)) := by
    rw [← B.map_id, ← (modulesAn X).map_id, ← htot, (modulesAn X).map_sum, B.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(modulesAn X).map_comp, B.map_comp]
  let inv : B.obj ((modulesAn X).obj F) ⟶ A.obj F :=
    ∑ j, B.map ((modulesAn X).map (π j)) ≫ CategoryTheory.inv (relativeMap f (G j) p) ≫ A.map (i j)
  refine ⟨inv, ?_, ?_⟩
  · rw [Preadditive.comp_sum, ← hA]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Category.assoc, ← hπ j, Category.assoc, IsIso.hom_inv_id_assoc]
  · rw [Preadditive.sum_comp, ← hB]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Category.assoc, Category.assoc, hi j, IsIso.inv_hom_id_assoc]

/-- XII.4.2 for a module without nonzero sections. -/
lemma IsRelativelyComparable.of_forall_eq_zero (N : X.Modules) (hN : ∀ (V : X.Opens) (s : Γ(N, V)), s = 0) :
    IsRelativelyComparable f N := by
  have hep : Epi (0 : (show X.toLocallyRingedSpace.Modules from N) ⟶ (show X.toLocallyRingedSpace.Modules from N)) :=
    epi_of_surjective_of_basis _ (𝓑 := Set.univ)
      (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun V _ m ↦ ⟨0, (hN V m).symm⟩
  have hz : IsZero (show X.toLocallyRingedSpace.Modules from N) :=
    IsZero.of_epi_zero (show X.toLocallyRingedSpace.Modules from N) _
  exact IsRelativelyComparable.of_isZero f (fun p ↦ Functor.map_isZero _ hz)
    fun p ↦ Functor.map_isZero _ ((modulesAn X).map_isZero hz)

/-- Let `φ : G ⟶ Q` be a map of coherent modules that is bijective on sections over an affine open set `U`. Suppose that
XII.4.2 holds for all coherent modules supported on the complement of `U`. Then XII.4.2 holds for `G` if and only if it
holds for `Q`. -/
theorem isRelativelyComparable_iff_of_bijective [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U)
    (IH : ∀ N : X.Modules, N.IsCoherent → VanishesOff N (U : Set X)ᶜ → IsRelativelyComparable f N)
    (G Q : X.Modules) [G.IsCoherent] [Q.IsCoherent] (φ : G ⟶ Q) (hφ : Function.Bijective (φ.app U)) :
    IsRelativelyComparable f G ↔ IsRelativelyComparable f Q := by
  have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : Q.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have hS₁ := shortExact_kernelSequence (Abelian.factorThruImage φ)
  have hS₂ := shortExact_kernelSequence (cokernel.π φ)
  have : (Abelian.image φ).IsQuasicoherent := isQuasicoherent_image φ
  have : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₂.IsQuasicoherent :=
    ‹G.IsQuasicoherent›
  have : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₃.IsQuasicoherent :=
    ‹(Abelian.image φ).IsQuasicoherent›
  have : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₁.IsQuasicoherent :=
    isQuasicoherent_X₁_of_shortExact hS₁
  have : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₂.IsCoherent :=
    ‹G.IsCoherent›
  have hK : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₁.IsCoherent :=
    isCoherent_X₁_of_shortExact hS₁
  have : (ShortComplex.kernelSequence (cokernel.π φ)).X₁.IsQuasicoherent :=
    ‹(Abelian.image φ).IsQuasicoherent›
  have : (ShortComplex.kernelSequence (cokernel.π φ)).X₂.IsCoherent := ‹Q.IsCoherent›
  have hC : (ShortComplex.kernelSequence (cokernel.π φ)).X₃.IsCoherent :=
    isCoherent_X₃_of_shortExact hS₂
  have hFK : IsRelativelyComparable f (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₁ :=
    IH _ hK (vanishesOff_kernel_factorThruImage φ hU hφ.1)
  have hFC : IsRelativelyComparable f (ShortComplex.kernelSequence (cokernel.π φ)).X₃ :=
    IH _ hC (vanishesOff_cokernel φ hU hφ.2)
  constructor
  · intro hG
    have hI : IsRelativelyComparable f (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₃ :=
      IsRelativelyComparable.of_shortExact_X₃ f (S := ShortComplex.kernelSequence (Abelian.factorThruImage φ)) hS₁
        hFK hG
    exact IsRelativelyComparable.of_shortExact_X₂ f (S := ShortComplex.kernelSequence (cokernel.π φ)) hS₂ hI hFC
  · intro hQ
    have hI : IsRelativelyComparable f (ShortComplex.kernelSequence (cokernel.π φ)).X₁ :=
      IsRelativelyComparable.of_shortExact_X₁ f (S := ShortComplex.kernelSequence (cokernel.π φ)) hS₂ hQ hFC
    exact IsRelativelyComparable.of_shortExact_X₂ f (S := ShortComplex.kernelSequence (Abelian.factorThruImage φ)) hS₁
      hFK hI

/-- Let `ι : Z ⟶ X` be a closed immersion. If XII.4.2 holds for `f ι` and all coherent modules on `Z`, then it holds for
`f` and all coherent modules supported on `ι(Z)`. -/
theorem isRelativelyComparable_of_vanishesOff_range [IsLocallyNoetherian X] [CompactSpace X] {Z : Scheme.{0}}
    [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))] [IsSeparated (Z ↘ Spec (.of ℂ))]
    (ι : Z ⟶ X) [ι.IsOver (Spec (.of ℂ))] [IsClosedImmersion ι] (g : Z ⟶ Y) [g.IsOver (Spec (.of ℂ))] (hg : ι ≫ f = g)
    (hZ : ∀ N : Z.Modules, N.IsCoherent → IsRelativelyComparable g N) (N : X.Modules) [N.IsCoherent]
    (hN : VanishesOff N (Set.range ι)) : IsRelativelyComparable f N := by
  refine prop_of_vanishesOff_range (X := X) (fun N ↦ IsRelativelyComparable f N)
    (fun N _ h ↦ IsRelativelyComparable.of_forall_eq_zero f N h)
    (fun S hS _ _ _ h₁ h₃ ↦ IsRelativelyComparable.of_shortExact_X₂ f (S := S) hS h₁ h₃) ι (fun N hN ↦ ?_) N hN
  have : N.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : N.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have hc : ((Scheme.Modules.pullback ι).obj N).IsCoherent := ⟨inferInstance, inferInstance⟩
  have hq : ((Scheme.Modules.pullback ι).obj N).IsQuasicoherent := hc.isQuasicoherent
  exact (isRelativelyComparable_comp_iff_of_isFinite ι f g hg ((Scheme.Modules.pullback ι).obj N)).mp (hZ _ hc)

end SGA.SGA1.ExposeXII.AnalyticGluing
