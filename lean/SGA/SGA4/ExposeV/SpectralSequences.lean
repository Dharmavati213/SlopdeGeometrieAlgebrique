/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.CategoryTheory.Sites.CechToCohomology
import SGA.SGA4.ExposeV.FlasqueSheaves

/-!
# SGA 4 V 3.2, 3.4, 5.3: three spectral sequences

All three are spectral sequences of a composite functor `G ∘ F`, where `F` keeps injective objects.
The general statement is `exists_compositeSpectralSequence` (Stacks 015N). It says that a spectral
sequence exists. It says nothing about maps between spectral sequences.

`(C, J)` is a small site. Coefficients are abelian sheaves. A derived functor `R^n` is
`Functor.rightDerivedPlus n`.

* 3.2: `H^p(R, ℋ^q(F)) ⇒ H^{p+q}(aR, F)` for a presheaf of sets `R`.
* 3.4: `Ȟ^p(X, ℋ^q(F)) ⇒ H^{p+q}(X, F)`.
* 5.3.2: `H^p(T, R^q u_* F) ⇒ H^{p+q}(u^* T, F)`.
-/

universe w v u u' u''

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- V.0.3, (ii) ⇒ (i), for a functor `F` that keeps injective objects: the spectral sequence
`R^p G (R^q F (X)) ⇒ R^{p+q} (G ∘ F) (X)`. -/
theorem exists_compositeSpectralSequence {A : Type u} {B : Type u'} {D : Type u''} [Category.{v} A]
    [Category.{v} B] [Category.{v} D] [Abelian A] [Abelian B] [Abelian D] [EnoughInjectives A]
    [EnoughInjectives B] (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] (X : A) :
    ∃ E : CohomologicalSpectralSequence D 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        (G.rightDerivedPlus p).obj ((F.rightDerivedPlus q).obj X))) ∧
      SpectralSequence.AbutsTo E (fun n ↦ ((F ⋙ G).rightDerivedPlus n).obj X) := by
  obtain ⟨K, hrest⟩ := Functor.exists_abutsTo_homology_rightDerivedFunctorPlus_comp F G
    (fun I _ ↦ Functor.rightAcyclic_of_injective _ _)
    ((DerivedCategory.Plus.singleFunctor A 0).obj X)
  obtain ⟨E, -, hE, habuts⟩ :=
    hrest _ (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl)
  exact ⟨E, hE, habuts⟩

/-- Maps out of `N` into `R(-)` are the maps out of `L N`, for an adjunction `L ⊣ R` with `L`
additive. -/
noncomputable def homCompIso {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v} B]
    [Preadditive A] [Preadditive B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [L.Additive] (N : B) :
    R ⋙ preadditiveCoyoneda.obj (op N) ≅ preadditiveCoyoneda.obj (op (L.obj N)) :=
  NatIso.ofComponents (fun M ↦ (adj.homAddEquiv N M).symm.toAddCommGrpIso) (fun {M M'} g ↦ by
    ext x
    exact adj.homEquiv_naturality_right_symm x g)

/-- The spectral sequence `R^p Hom(N, R^q R (F)) ⇒ R^{p+q} Hom(L N, F)` of an adjunction `L ⊣ R`
with `L` exact. Here `R^p Hom(N, -)` is `Ext^p(N, -)`. -/
theorem exists_adjunctionSpectralSequence {A : Type u} {B : Type u'} [Category.{v} A]
    [Category.{v} B] [Abelian A] [Abelian B] [EnoughInjectives A] [EnoughInjectives B] {L : B ⥤ A}
    {R : A ⥤ B} (adj : L ⊣ R) [L.Additive] [R.Additive] [L.PreservesMonomorphisms] (N : B) (F : A) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{v} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op N)).rightDerivedPlus p).obj ((R.rightDerivedPlus q).obj F))) ∧
      SpectralSequence.AbutsTo E
        (fun n ↦ ((preadditiveCoyoneda.obj (op (L.obj N))).rightDerivedPlus n).obj F) := by
  have : R.PreservesInjectiveObjects := ⟨fun {I} hI ↦ adj.map_injective I hI⟩
  obtain ⟨E, h₁, h₂⟩ := exists_compositeSpectralSequence R (preadditiveCoyoneda.obj (op N)) F
  exact ⟨E, h₁, h₂.of_iso fun n ↦
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPlusNatIsoOfIso
      (homCompIso adj N) n).app F⟩

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- V.3.2, existence: for a presheaf of sets `T` and an abelian sheaf `F` there is a spectral
sequence `H^p(T, ℋ^q(F)) ⇒ H^{p+q}(aT, F)`. The first cohomology is taken in the topos of
presheaves; `aT` is the sheaf of `T`; `ℋ^q` is the derived functor of the inclusion of sheaves in
presheaves (2.4.2). SGA's sequence is functorial in `T` and `F`, and has modules as coefficients. -/
theorem exists_presheafSpectralSequence (T : Cᵒᵖ ⥤ Type w) (F : Sheaf J AddCommGrpCat.{w}) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op (Presheaf.freeAbelian.obj T))).rightDerivedPlus p).obj
          (((sheafToPresheaf J AddCommGrpCat.{w}).rightDerivedPlus q).obj F))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj
          (op ((Presheaf.freeAbelianSheaf J).obj T))).rightDerivedPlus n).obj F) :=
  exists_adjunctionSpectralSequence (sheafificationAdjunction J AddCommGrpCat.{w})
    (Presheaf.freeAbelian.obj T) F

section Cech

/-- V.2.4.5: the functor `G ↦ ℋ̌⁰(G)(X)`, the colimit of the `G(R)` over the covering sieves `R` of
`X`. -/
noncomputable abbrev cechZero (X : C) : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} :=
  J.plusFunctor AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)

instance (X : C) : PreservesFiniteLimits (cechZero J X) :=
  have : PreservesFiniteLimits (J.plusFunctor AddCommGrpCat.{w}) := inferInstance
  comp_preservesFiniteLimits _ _

instance (X : C) : (cechZero J X).Additive :=
  have : PreservesBinaryBiproducts (cechZero J X) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The functor `F ↦ F(X)` on abelian sheaves. -/
noncomputable abbrev sectionsOver (X : C) : Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
  sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)

/-- For a sheaf `F`, `ℋ̌⁰(F)(X) = F(X)`. -/
noncomputable def cechZeroIso (X : C) :
    sheafToPresheaf J AddCommGrpCat.{w} ⋙ cechZero J X ≅ sectionsOver J X :=
  have (F : Sheaf J AddCommGrpCat.{w}) :
      IsIso ((Functor.whiskerRight (J.toPlusNatTrans AddCommGrpCat.{w})
        ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X))).app F.obj) := by
    have := J.isIso_toPlus_of_isSheaf F.obj F.property
    exact inferInstanceAs (IsIso (((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)).map
      (J.toPlus F.obj)))
  (NatIso.ofComponents (fun F ↦ asIso ((Functor.whiskerRight (J.toPlusNatTrans AddCommGrpCat.{w})
    ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X))).app F.obj)) (fun {F G} f ↦
      (Functor.whiskerRight (J.toPlusNatTrans AddCommGrpCat.{w})
        ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X))).naturality
          ((sheafToPresheaf J AddCommGrpCat.{w}).map f))).symm

/-- V.3.4, existence: the spectral sequence `Ȟ^p(X, ℋ^q(F)) ⇒ H^{p+q}(X, F)`. As in 2.4.5, `Ȟ^p(X,
-)` is the `p`-th derived functor of `ℋ̌⁰(-)(X)` on presheaves, and `H^n(X, -)` is the `n`-th
derived functor of `F ↦ F(X)`. SGA's sequence is functorial in `X` and `F`. -/
theorem exists_cechSpectralSequence (X : C) (F : Sheaf J AddCommGrpCat.{w}) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((cechZero J X).rightDerivedPlus p).obj
          (((sheafToPresheaf J AddCommGrpCat.{w}).rightDerivedPlus q).obj F))) ∧
      SpectralSequence.AbutsTo E (fun n ↦ ((sectionsOver J X).rightDerivedPlus n).obj F) := by
  have : (sheafToPresheaf J AddCommGrpCat.{w}).PreservesInjectiveObjects :=
    ⟨fun {I} hI ↦ (sheafificationAdjunction J AddCommGrpCat.{w}).map_injective I hI⟩
  obtain ⟨E, h₁, h₂⟩ :=
    exists_compositeSpectralSequence (sheafToPresheaf J AddCommGrpCat.{w}) (cechZero J X) F
  exact ⟨E, h₁, h₂.of_iso fun n ↦
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPlusNatIsoOfIso
      (cechZeroIso J X) n).app F⟩

end Cech

section DirectImage

variable {J} {D : Type w} [SmallCategory D] (K : GrothendieckTopology D) (u : D ⥤ C)
  [u.IsContinuous K J] [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} K J)]

/-- V.5.3.2, existence: for a continuous functor `u` between small sites whose inverse image is
exact, a sheaf of sets `T` on the target and an abelian sheaf `F`, there is a spectral sequence
`H^p(T, R^q u_* F) ⇒ H^{p+q}(u^* T, F)`. The abutment is written with `u^* ℤ[T]`, which is `ℤ[u^*
T]` (`freeSheafCompPullbackIso`). -/
theorem exists_leraySpectralSequence_over (T : Sheaf K (Type w)) (F : Sheaf J AddCommGrpCat.{w})
    [(u.sheafPullback AddCommGrpCat.{w} K J).Additive]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).Additive] :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op ((freeSheaf K).obj T))).rightDerivedPlus p).obj
          (((u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).rightDerivedPlus q).obj F))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj (op ((u.sheafPullback AddCommGrpCat.{w} K J).obj
          ((freeSheaf K).obj T)))).rightDerivedPlus n).obj F) :=
  exists_adjunctionSpectralSequence (u.sheafAdjunctionContinuous AddCommGrpCat.{w} K J)
    ((freeSheaf K).obj T) F

end DirectImage

end SGA.SGA4.ExposeV
