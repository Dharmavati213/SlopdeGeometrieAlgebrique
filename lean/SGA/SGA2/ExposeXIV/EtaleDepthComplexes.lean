/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BlowUpSquare.Triangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedBelowDerivedDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedEtaleCohomology
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleLocalDerivedBaseChange

/-!
# SGA 2, XIV.1: étale depth of complexes of abelian sheaves

Let `U` be an open subset of `X` with complement `Y`, and `K` an object of the derived category of abelian
étale sheaves on `X`. Let `C` be the cone of `K → Rι_* ι^* K`, where `ι : U ⟶ X`. The sheaves with support of
SGA are `ℋ^p_Y(K) = H^{p-1}(C)`.

* `HasEtaleDepthComplex U K n` (XIV.1.2, complexes): condition (i) of XIV.1.1 3°, `ℋ^p_Y(K) = 0` for `p < n`.
* `HasEtaleDepthComplex.restriction` (XIV.1.1 3°, (i) ⇒ (ii)): for every `W` étale over `X`, the restriction
  `H^p(W, K) → H^p(W_U, K)` is bijective for `p < n - 1` and injective for `p = n - 1`.
* `HasEtaleDepthComplex.of_le` (XIV.1.3): the depth along `Y` is at most the depth along a closed subset.
* `hasEtaleDepthComplex_shift_iff` (XIV.1.6 e)): the depth of `K[1]` is the depth of `K` minus `1`.
* `forall_hasEtaleDepthComplex_iff` (XIV.1.6 g)): the depth is infinite if and only if `K → Rι_* ι^* K` is an
  isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### Morphisms with a cone in degrees `≥ m` -/

section Coconnected

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

/-- The cone of `f` is in degrees `≥ m`. -/
def IsCoconnected {A B : D} (f : A ⟶ B) (m : ℤ) : Prop :=
  ∀ ⦃C : D⦄ (g : B ⟶ C) (h : C ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D → t.IsGE C m

variable {t}

theorem isCoconnected_of_distTriang {A B C : D} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) {m : ℤ} (hC : t.IsGE C m) : IsCoconnected t f m := by
  intro C' g' h' hT'
  let e := isoTriangleOfIso₁₂ _ _ hT hT' (Iso.refl A) (Iso.refl B) (by simp)
  have e₃ : C ≅ C' := Triangle.π₃.mapIso e
  exact t.isGE_of_iso e₃ m

/-- It is enough to know one cone. -/
theorem isCoconnected_iff_exists {A B : D} (f : A ⟶ B) (m : ℤ) : IsCoconnected t f m ↔
    ∃ (C : D) (g : B ⟶ C) (h : C ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D ∧ t.IsGE C m := by
  constructor
  · intro hf
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle f
    exact ⟨C, g, h, hT, hf g h hT⟩
  · rintro ⟨C, g, h, hT, hC⟩
    exact isCoconnected_of_distTriang hT hC

theorem IsCoconnected.of_le {A B : D} {f : A ⟶ B} {m n : ℤ} (h : IsCoconnected t f n) (hmn : m ≤ n) :
    IsCoconnected t f m := fun C g k hT ↦
  have : t.IsGE C n := h g k hT
  t.isGE_of_ge _ m n hmn

/-- Isomorphic morphisms. -/
theorem IsCoconnected.of_iso {A B A' B' : D} {f : A ⟶ B} {f' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B')
    (w : f ≫ b.hom = a.hom ≫ f') {m : ℤ} (h : IsCoconnected t f m) : IsCoconnected t f' m := by
  obtain ⟨C, g, k, hT, hC⟩ := (isCoconnected_iff_exists f m).1 h
  obtain ⟨C', g', k', hT'⟩ := distinguished_cocone_triangle f'
  let e := isoTriangleOfIso₁₂ _ _ hT hT' a b w
  have e₃ : C ≅ C' := Triangle.π₃.mapIso e
  exact isCoconnected_of_distTriang hT' (t.isGE_of_iso e₃ m)

theorem isCoconnected_of_isIso {A B : D} (f : A ⟶ B) [IsIso f] (m : ℤ) : IsCoconnected t f m := by
  intro C g h hT
  have hC : IsZero C := (Triangle.isZero₃_iff_isIso₁ _ hT).2 ‹_›
  exact t.isGE_of_isZero hC m

variable [IsTriangulated D]

/-- If the composite `f ≫ g` and `g` have cones in degrees `≥ m`, so has `f`. -/
theorem IsCoconnected.of_comp {A B C : D} {f : A ⟶ B} {g : B ⟶ C} {m : ℤ}
    (h : IsCoconnected t (f ≫ g) m) (hg : IsCoconnected t g m) : IsCoconnected t f m := by
  obtain ⟨Z₁, v₁, w₁, h₁⟩ := distinguished_cocone_triangle f
  obtain ⟨Z₂, v₂, w₂, h₂⟩ := distinguished_cocone_triangle g
  obtain ⟨Z₃, v₃, w₃, h₃⟩ := distinguished_cocone_triangle (f ≫ g)
  have o := someOctahedron rfl h₁ h₂ h₃
  have hZ₂ : t.IsGE Z₂ m := hg _ _ h₂
  have hZ₃ : t.IsGE Z₃ m := h _ _ h₃
  refine isCoconnected_of_distTriang h₁ ?_
  -- the triangle `Z₂[-1] → Z₁ → Z₃`
  have hT := inv_rot_of_distTriang _ o.mem
  have hs' : t.IsGE (Z₂⟦(-1 : ℤ)⟧) (m + 1) := t.isGE_shift Z₂ m (-1) (m + 1) (by lia)
  have hs : t.IsGE (Z₂⟦(-1 : ℤ)⟧) m := t.isGE_of_ge _ m (m + 1) (by lia)
  exact t.isGE₂ _ hT m hs hZ₃

/-- The composite of two morphisms with cones in degrees `≥ m`. -/
theorem IsCoconnected.comp {A B C : D} {f : A ⟶ B} {g : B ⟶ C} {m : ℤ} (hf : IsCoconnected t f m)
    (hg : IsCoconnected t g m) : IsCoconnected t (f ≫ g) m := by
  obtain ⟨Z₁, v₁, w₁, h₁⟩ := distinguished_cocone_triangle f
  obtain ⟨Z₂, v₂, w₂, h₂⟩ := distinguished_cocone_triangle g
  obtain ⟨Z₃, v₃, w₃, h₃⟩ := distinguished_cocone_triangle (f ≫ g)
  have o := someOctahedron rfl h₁ h₂ h₃
  exact isCoconnected_of_distTriang h₃ (t.isGE₂ _ o.mem m (hf _ _ h₁) (hg _ _ h₂))

end Coconnected

/-! ### The definition -/

/-- The derived category of abelian étale sheaves on `X`. -/
abbrev EtaleDerived (X : Scheme.{u}) : Type _ :=
  DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})

section Definition

variable {X : Scheme.{u}} (U : X.Opens) (K : EtaleDerived X)

/-- The functor `Rι_* ι^*`, for the inclusion `ι` of an open subset. -/
abbrev openDerived : EtaleDerived X ⥤ EtaleDerived X :=
  etaleAbelianDerivedInverseImage.{u, 0} U.ι ⋙ etaleAbelianDerivedDirectImage.{u, 0} U.ι

/-- The morphism `K → Rι_* ι^* K`. -/
abbrev openUnit : K ⟶ (openDerived U).obj K := (etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.app K

/-- **SGA 2 XIV.1.2**, complexes: `K` has étale `Y`-depth `≥ n`, where `Y` is the complement of `U`. This is
condition (i) of XIV.1.1 3°: `ℋ^p_Y(K) = 0` for `p < n`, where `ℋ^p_Y(K)` is the cohomology sheaf in degree
`p - 1` of the cone of `K → Rι_* ι^* K`. (SGA takes complexes with degrees bounded below; this is not needed for
the definition.) -/
def HasEtaleDepthComplex (n : ℤ) : Prop := IsCoconnected DerivedCategory.TStructure.t (openUnit U K) (n - 1)

variable {U K}

theorem HasEtaleDepthComplex.of_ge {m n : ℤ} (h : HasEtaleDepthComplex U K n) (hmn : m ≤ n) :
    HasEtaleDepthComplex U K m := IsCoconnected.of_le h (by lia)

theorem HasEtaleDepthComplex.of_iso {K' : EtaleDerived X} (e : K ≅ K') {n : ℤ}
    (h : HasEtaleDepthComplex U K n) : HasEtaleDepthComplex U K' n :=
  IsCoconnected.of_iso e ((openDerived U).mapIso e)
    ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.naturality e.hom).symm h

/-- A complex in degrees `≥ a` has étale depth `≥ a` along every closed set. (The case where nothing is
known on `U`; it starts the inductions of SGA.) -/
theorem hasEtaleDepthComplex_of_isGE {a : ℤ} (hK : K.IsGE a) : HasEtaleDepthComplex U K a := by
  intro C g h hT
  have h₁ : ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K).IsGE a := by
    rw [DerivedCategory.isGE_iff] at hK ⊢
    intro i hi
    exact ((etaleAbelianInverseImage.{u, 0} U.ι).map_isZero (hK i hi)).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} U.ι) i).app K)
  have h₂ : ((openDerived U).obj K).IsGE a := isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} U.ι _ a h₁
  have hT' := rot_of_distTriang _ hT
  have h₃ : DerivedCategory.TStructure.t.IsGE (K⟦(1 : ℤ)⟧) (a - 1) :=
    DerivedCategory.TStructure.t.isGE_shift K a 1 (a - 1) (by lia)
  have h₄ : DerivedCategory.TStructure.t.IsGE ((openDerived U).obj K) (a - 1) :=
    DerivedCategory.TStructure.t.isGE_of_ge _ (a - 1) a (by lia)
  exact DerivedCategory.TStructure.t.isGE₂ _ hT' (a - 1) h₄ h₃

end Definition

/-! ### Exactness of inverse and direct images -/

section Images

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem isGE_derivedInverseImage (K : EtaleDerived Y) (a : ℤ) (hK : K.IsGE a) :
    ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K).IsGE a := by
  rw [DerivedCategory.isGE_iff] at hK ⊢
  intro i hi
  exact ((etaleAbelianInverseImage.{u, 0} f).map_isZero (hK i hi)).of_iso
    ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} f) i).app K)

/-- Inverse images of morphisms with a cone in degrees `≥ m`. -/
theorem isCoconnected_derivedInverseImage {A B : EtaleDerived Y} {u : A ⟶ B} {m : ℤ}
    (h : IsCoconnected DerivedCategory.TStructure.t u m) : IsCoconnected DerivedCategory.TStructure.t
      ((etaleAbelianDerivedInverseImage.{u, 0} f).map u) m := by
  obtain ⟨C, v, w, hT, hC⟩ := (isCoconnected_iff_exists u m).1 h
  exact isCoconnected_of_distTriang
    ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT) (isGE_derivedInverseImage f C m hC)

/-- Direct images of morphisms with a cone in degrees `≥ m`. -/
theorem isCoconnected_derivedDirectImage {A B : EtaleDerived X} {u : A ⟶ B} {m : ℤ}
    (h : IsCoconnected DerivedCategory.TStructure.t u m) : IsCoconnected DerivedCategory.TStructure.t
      ((etaleAbelianDerivedDirectImage.{u, 0} f).map u) m := by
  obtain ⟨C, v, w, hT, hC⟩ := (isCoconnected_iff_exists u m).1 h
  exact isCoconnected_of_distTriang
    ((etaleAbelianDerivedDirectImage.{u, 0} f).map_distinguished _ hT)
    (isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} f C m hC)

end Images

/-! ### Restriction to étale schemes -/

section Etale

variable {X : Scheme.{u}} (U : X.Opens) (K : EtaleDerived X) {W : Scheme.{u}} (g : W ⟶ X) [Etale g]

omit [Etale g] in
/-- Let `W' = X' ×_X W`, with `o : W ⟶ X` étale. The inverse image on `W` of `K → Rb_* b^* K` is, up to an
isomorphism, the morphism `K' → Rb'_* b'^* K'` for the inverse image `K'` of `K` on `W`. -/
theorem exists_iso_unit_of_isPullback {X' W' : Scheme.{u}} (b : X' ⟶ X) (o : W ⟶ X) [Etale o] (o' : W' ⟶ X')
    [Etale o'] (b' : W' ⟶ W) (sq : IsPullback o' b' b o) :
    ∃ e : (etaleAbelianDerivedInverseImage.{u, 0} o).obj ((etaleAbelianDerivedDirectImage.{u, 0} b).obj
        ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K)) ≅
      (etaleAbelianDerivedDirectImage.{u, 0} b').obj ((etaleAbelianDerivedInverseImage.{u, 0} b').obj
        ((etaleAbelianDerivedInverseImage.{u, 0} o).obj K)),
      (etaleAbelianDerivedInverseImage.{u, 0} o).map
          ((etaleAbelianDerivedAdjunction.{u, 0} b).unit.app K) ≫ e.hom =
        (etaleAbelianDerivedAdjunction.{u, 0} b').unit.app
          ((etaleAbelianDerivedInverseImage.{u, 0} o).obj K) := by
  let α := etaleAbelianDerivedSquare.{u, 0} b o o' b' (o' ≫ b) rfl sq.w
  have hα : IsIso α.natTrans := by
    dsimp only [α, etaleAbelianDerivedSquare]
    infer_instance
  have hβ : IsIso (etaleAbelianDerivedBaseChange.{u, 0} b o o' b' sq.w) :=
    isIso_etaleAbelianDerivedBaseChange_of_isPullback_of_etale.{u, 0} b o o' b' sq sq.w
  rw [etaleAbelianDerivedBaseChange_eq_mateEquiv.{u, 0} b o o' b' (o' ≫ b) rfl sq.w] at hβ
  have h := unit_mateEquiv (etaleAbelianDerivedAdjunction.{u, 0} b)
    (etaleAbelianDerivedAdjunction.{u, 0} b') α K
  have h₁ : IsIso ((mateEquiv (etaleAbelianDerivedAdjunction.{u, 0} b)
      (etaleAbelianDerivedAdjunction.{u, 0} b') α).natTrans.app
        ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K)) := inferInstance
  have h₂ : IsIso (α.natTrans.app K) := inferInstance
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  refine ⟨asIso ((mateEquiv (etaleAbelianDerivedAdjunction.{u, 0} b)
      (etaleAbelianDerivedAdjunction.{u, 0} b') α).natTrans.app
        ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K)) ≪≫
    (asIso ((etaleAbelianDerivedDirectImage.{u, 0} b').map (α.natTrans.app K))).symm, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, ← Category.assoc]
  rw [IsIso.comp_inv_eq]
  exact h

/-- The morphism `g^* K → g^* Rι_* ι^* K` is, up to an isomorphism, the morphism `K' → Rι'_* ι'^* K'` for
`K' = g^* K`, if `g` is étale. -/
theorem exists_iso_openUnit_etale : ∃ e : (etaleAbelianDerivedInverseImage.{u, 0} g).obj ((openDerived U).obj K) ≅
    (openDerived (g ⁻¹ᵁ U)).obj ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K),
    (etaleAbelianDerivedInverseImage.{u, 0} g).map (openUnit U K) ≫ e.hom =
      openUnit (g ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K) :=
  exists_iso_unit_of_isPullback K U.ι g (g ∣_ U) (g ⁻¹ᵁ U).ι (isPullback_morphismRestrict g U)

variable {U K}

/-- The restriction of a complex to a scheme étale over `X` has the same depth. -/
theorem HasEtaleDepthComplex.etaleInverseImage {n : ℤ} (h : HasEtaleDepthComplex U K n) :
    HasEtaleDepthComplex (g ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K) n := by
  obtain ⟨e, he⟩ := exists_iso_openUnit_etale U K g
  exact IsCoconnected.of_iso (Iso.refl _) e (by rw [he, Iso.refl_hom, Category.id_comp])
    (isCoconnected_derivedInverseImage g h)

end Etale

/-! ### XIV.1.1 3°, (i) ⇒ (ii) -/

section Cohomology

variable {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}

theorem isLE_etaleConstantIntegers (Y : Scheme.{u}) (p : ℤ) :
    DerivedCategory.TStructure.t.IsLE (etaleConstantIntegers.{u, 0} Y p) p := by
  let F := (DerivedCategory.singleFunctor _ p).obj
    ((constantSheaf (Spec (CommRingCat.of (ULift.{u} ℤ))).smallEtaleTopology
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ)))
  have hF : DerivedCategory.IsLE F p := inferInstance
  change DerivedCategory.IsLE ((etaleAbelianDerivedInverseImage.{u, 0} (toSpecULiftZ Y)).obj F) p
  rw [DerivedCategory.isLE_iff] at hF ⊢
  intro i hi
  exact ((etaleAbelianInverseImage.{u, 0} (toSpecULiftZ Y)).map_isZero (hF i hi)).of_iso
    ((Functor.mapDerivedCategoryHomologyFunctorIso
      (etaleAbelianInverseImage.{u, 0} (toSpecULiftZ Y)) i).app F)

/-- The restriction `H^p(X, K) → H^p(U, ι^* K)` is, up to a bijection, the composition with `K → Rι_* ι^* K`. -/
theorem restriction_eq (p : ℤ) (x : etaleDerivedCohomology.{u, 0} X p K) :
    (etaleAbelianDerivedAdjunction.{u, 0} U.ι).homEquiv _ _
      ((etaleConstantIntegersIso.{u, 0} U.ι p).inv ≫ etaleDerivedCohomologyRestriction.{u, 0} U.ι p K x) =
        x ≫ openUnit U K := by
  rw [etaleDerivedCohomologyRestriction_apply, Iso.inv_hom_id_assoc, Adjunction.homEquiv_unit]
  exact ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.naturality x).symm

/-- Global form of XIV.1.1 3°, (i) ⇒ (ii). -/
theorem HasEtaleDepthComplex.restriction_top {n : ℤ} (h : HasEtaleDepthComplex U K n) (p : ℤ) :
    (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K)) ∧
      (p ≤ n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K)) := by
  obtain ⟨C, v, w, hT, hC⟩ := (isCoconnected_iff_exists _ _).1 h
  let Z := etaleConstantIntegers.{u, 0} X p
  have hZ : DerivedCategory.TStructure.t.IsLE Z p := isLE_etaleConstantIntegers X p
  let e : etaleDerivedCohomology.{u, 0} U.toScheme p ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K) ≃
      (Z ⟶ (openDerived U).obj K) :=
    (etaleConstantIntegersIso.{u, 0} U.ι p).homFromEquiv.trans
      ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).homEquiv _ _)
  have he (x : etaleDerivedCohomology.{u, 0} X p K) :
      e (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K x) = x ≫ openUnit U K := restriction_eq p x
  have hinj : p ≤ n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K) := by
    intro hp
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have h₀ : e 0 = 0 := by
      have h₂ := he 0
      rw [map_zero] at h₂
      exact h₂.trans Limits.zero_comp
    have h₁ : x ≫ openUnit U K = 0 := by rw [← he, hx, h₀]
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) x h₁
    have hs : DerivedCategory.TStructure.t.IsGE (C⟦(-1 : ℤ)⟧) n :=
      DerivedCategory.TStructure.t.isGE_shift C (n - 1) (-1) n (by lia)
    have hy₀ : y = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE y p n (by lia) hZ hs
    rw [hy, hy₀]
    exact Limits.zero_comp
  refine ⟨fun hp ↦ ⟨hinj (by lia), fun z ↦ ?_⟩, hinj⟩
  have h₁ : e z ≫ v = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE (e z ≫ v) p (n - 1) hp hZ hC
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT (e z) h₁
  exact ⟨x, e.injective ((he x).trans hx.symm)⟩

/-- **XIV.1.1 3°, (i) ⇒ (ii)**: if `K` has étale `Y`-depth `≥ n`, then for every `g : W ⟶ X` étale, the map
`H^p(W, K) → H^p(W_U, K)` is bijective for `p < n - 1` and injective for `p = n - 1` (here: for `p ≤ n - 1`),
where `W_U` is the part of `W` over the complement `U` of `Y`. Cohomology of complexes is
`H^p(W, K) = Hom(ℤ_W[-p], K)` (Stacks). No condition on the degrees of `K` is needed. -/
theorem HasEtaleDepthComplex.restriction {n : ℤ} (h : HasEtaleDepthComplex U K n) {W : Scheme.{u}} (g : W ⟶ X)
    [Etale g] (p : ℤ) :
    (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
      ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) ∧
    (p ≤ n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
      ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) :=
  (h.etaleInverseImage g).restriction_top p

end Cohomology

/-! ### XIV.1.3 and XIV.1.6 -/

section Formal

variable {X : Scheme.{u}} {U V : X.Opens} {K : EtaleDerived X}

/-- For `U ≤ V`, the unit for `U` is the unit for `V` followed by the direct image of the unit on `V` for `U`. -/
theorem exists_openUnit_fac (hUV : U ≤ V) (K : EtaleDerived X) :
    ∃ κ : (openDerived V).obj K ⟶ (openDerived U).obj K, openUnit V K ≫ κ = openUnit U K ∧
      ∀ m : ℤ, IsCoconnected DerivedCategory.TStructure.t (openUnit U K) m →
        IsCoconnected DerivedCategory.TStructure.t κ m := by
  let π : U.toScheme ⟶ V.toScheme := X.homOfLE hUV
  have hc : U.ι = π ≫ V.ι := (X.homOfLE_ι hUV).symm
  let κ := (etaleAbelianDerivedUnitCompMap.{u, 0} π V.ι U.ι hc).app K
  refine ⟨κ, etaleAbelianDerivedAdjunction_unit_app_comp_unitCompMap.{u, 0} π V.ι U.ι hc K, fun m hm ↦ ?_⟩
  -- the unit on `V` for the open subset `U`
  have sq : IsPullback (𝟙 U.toScheme) π U.ι V.ι := by
    refine IsOpenImmersion.isPullback (𝟙 U.toScheme) π U.ι V.ι ?_ ?_
    · rw [← hc, Category.id_comp]
    · rw [Scheme.opensRange_homOfLE, Scheme.Opens.opensRange_ι]
  obtain ⟨e, he⟩ := exists_iso_unit_of_isPullback K U.ι V.ι (𝟙 U.toScheme) π sq
  have h₁ : IsCoconnected DerivedCategory.TStructure.t ((etaleAbelianDerivedAdjunction.{u, 0} π).unit.app
      ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K)) m :=
    IsCoconnected.of_iso (Iso.refl _) e (by rw [he, Iso.refl_hom, Category.id_comp])
      (isCoconnected_derivedInverseImage V.ι hm)
  have h₂ := isCoconnected_derivedDirectImage V.ι h₁
  let e₂ := (etaleAbelianDerivedDirectImage.{u, 0} V.ι).mapIso
      ((etaleAbelianDerivedDirectImage.{u, 0} π).mapIso
        ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} π V.ι U.ι hc).symm.app K)) ≪≫
    (etaleAbelianDerivedDirectImageCompIso'.{u, 0} π V.ι U.ι hc).symm.app
      ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K)
  refine IsCoconnected.of_iso (Iso.refl _) e₂ ?_ h₂
  rw [Iso.refl_hom]
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (etaleAbelianDerivedUnitCompMap_app.{u, 0} π V.ι U.ι hc K).symm

/-- **XIV.1.3**, complexes: if `K` has étale `Y`-depth `≥ n`, it has étale `Z`-depth `≥ n` for every closed
subset `Z` of `Y`; here `V ⊇ U` are the complements of `Z ⊆ Y`. -/
theorem HasEtaleDepthComplex.of_le (hUV : U ≤ V) {n : ℤ} (h : HasEtaleDepthComplex U K n) :
    HasEtaleDepthComplex V K n := by
  obtain ⟨κ, hκ, hm⟩ := exists_openUnit_fac hUV K
  have h₁ : IsCoconnected DerivedCategory.TStructure.t (openUnit V K ≫ κ) (n - 1) := by
    rw [hκ]
    exact h
  exact h₁.of_comp (hm _ h)

/-- The restriction to `U` of `K → Rι_* ι^* K` is an isomorphism. -/
theorem isIso_map_openUnit (K : EtaleDerived X) :
    IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map (openUnit U K)) :=
  isIso_map_etaleAbelianDerivedAdjunction_unit_of_isPullback_of_isIso.{u, 0} U.ι U.ι (𝟙 _) (𝟙 _)
    (IsPullback.of_isLimit (PullbackCone.isLimitMkIdId U.ι)) K

/-- The morphism `K → Rι_* ι^* K` is an isomorphism if `K` is itself of the form `Rι_* ι^* K'`. -/
theorem isIso_openUnit_openDerived (K : EtaleDerived X) : IsIso (openUnit U ((openDerived U).obj K)) := by
  let adj := etaleAbelianDerivedAdjunction.{u, 0} U.ι
  have h₁ : IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map (adj.unit.app K)) := isIso_map_openUnit K
  have h₂ : IsIso (adj.counit.app ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K)) :=
    IsIso.of_isIso_fac_left (adj.left_triangle_components K)
  let M := (etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K
  have h₃ : IsIso (adj.unit.app ((etaleAbelianDerivedDirectImage.{u, 0} U.ι).obj M) ≫
      (etaleAbelianDerivedDirectImage.{u, 0} U.ι).map (adj.counit.app M)) := by
    rw [adj.right_triangle_components M]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((etaleAbelianDerivedDirectImage.{u, 0} U.ι).map
    (adj.counit.app M)) inferInstance h₃

/-- A morphism `f : K → B` is, up to an isomorphism, the morphism `K → Rι_* ι^* K`, if its restriction to `U` and
the morphism `B → Rι_* ι^* B` are isomorphisms. -/
theorem exists_iso_openUnit {K B : EtaleDerived X} (f : K ⟶ B)
    [IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map f)] [IsIso (openUnit U B)] :
    ∃ e : (openDerived U).obj K ≅ B, openUnit U K ≫ e.hom = f := by
  have h₁ : IsIso ((openDerived U).map f) := by
    change IsIso ((etaleAbelianDerivedDirectImage.{u, 0} U.ι).map
      ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map f))
    infer_instance
  have hn : f ≫ openUnit U B = openUnit U K ≫ (openDerived U).map f :=
    (etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.naturality f
  refine ⟨asIso ((openDerived U).map f) ≪≫ (asIso (openUnit U B)).symm, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, ← Category.assoc]
  rw [← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem HasEtaleDepthComplex.shift {n : ℤ} (h : HasEtaleDepthComplex U K n) (a : ℤ) :
    HasEtaleDepthComplex U (K⟦a⟧) (n - a) := by
  obtain ⟨C, v, w, hT, hC⟩ := (isCoconnected_iff_exists _ _).1 h
  let F := etaleAbelianDerivedInverseImage.{u, 0} U.ι
  let f : K⟦a⟧ ⟶ ((openDerived U).obj K)⟦a⟧ := (openUnit U K)⟦a⟧'
  have h₁ : IsIso (F.map f) := by
    have := isIso_map_openUnit (U := U) K
    have hn := (F.commShiftIso a).hom.naturality (openUnit U K)
    have h₂ : IsIso ((F.commShiftIso a).hom.app K ≫ (F.map (openUnit U K))⟦a⟧') := inferInstance
    have h₃ : IsIso (F.map f ≫ (F.commShiftIso a).hom.app ((openDerived U).obj K)) := by
      have h₄ : F.map f ≫ (F.commShiftIso a).hom.app ((openDerived U).obj K) =
        (F.commShiftIso a).hom.app K ≫ (F.map (openUnit U K))⟦a⟧' := hn
      rw [h₄]
      exact h₂
    exact IsIso.of_isIso_comp_right _ ((F.commShiftIso a).hom.app ((openDerived U).obj K))
  have h₂ : IsIso (openUnit U (((openDerived U).obj K)⟦a⟧)) := by
    let e := ((openDerived U).commShiftIso a).app K
    have := isIso_openUnit_openDerived (U := U) (K⟦a⟧)
    have hn : e.hom ≫ openUnit U (((openDerived U).obj K)⟦a⟧) =
        openUnit U ((openDerived U).obj (K⟦a⟧)) ≫ (openDerived U).map e.hom :=
      (etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.naturality e.hom
    have h₃ : IsIso (e.hom ≫ openUnit U (((openDerived U).obj K)⟦a⟧)) := by
      rw [hn]
      infer_instance
    exact IsIso.of_isIso_comp_left e.hom _
  obtain ⟨e, he⟩ := exists_iso_openUnit (U := U) f
  have hCa : DerivedCategory.TStructure.t.IsGE (C⟦a⟧) (n - a - 1) :=
    DerivedCategory.TStructure.t.isGE_shift C (n - 1) a (n - a - 1) (by lia)
  have hT' := Triangle.shift_distinguished _ hT a
  -- the shifted triangle, with another sign
  have h₃ : IsCoconnected DerivedCategory.TStructure.t (a.negOnePow • f) (n - a - 1) :=
    isCoconnected_of_distTriang hT' hCa
  have h₄ : IsCoconnected DerivedCategory.TStructure.t f (n - a - 1) := by
    let ε : K⟦a⟧ ≅ K⟦a⟧ := a.negOnePow • Iso.refl (K⟦a⟧)
    refine IsCoconnected.of_iso ε (Iso.refl _) ?_ h₃
    rw [Iso.refl_hom, Category.comp_id]
    change a.negOnePow • f = (a.negOnePow • 𝟙 _) ≫ f
    rw [Linear.units_smul_comp, Category.id_comp]
  exact IsCoconnected.of_iso (Iso.refl _) e.symm (by
    rw [← he, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.refl_hom,
      Category.id_comp]) h₄

/-- **XIV.1.6 e)**: the depth of `K[1]` is the depth of `K` minus `1`. -/
theorem hasEtaleDepthComplex_shift_iff (n : ℤ) :
    HasEtaleDepthComplex U (K⟦(1 : ℤ)⟧) (n - 1) ↔ HasEtaleDepthComplex U K n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shift 1⟩
  have h₁ := h.shift (-1)
  rw [sub_neg_eq_add, sub_add_cancel] at h₁
  exact h₁.of_iso ((shiftEquiv (EtaleDerived X) (1 : ℤ)).unitIso.symm.app K)

/-- **XIV.1.6 g)**: the étale depth is infinite if and only if `K → Rι_* ι^* K` is an isomorphism. -/
theorem forall_hasEtaleDepthComplex_iff :
    (∀ n, HasEtaleDepthComplex U K n) ↔ IsIso (openUnit U K) := by
  constructor
  · intro h
    obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ?_
    have hC : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor _ i).obj C) := fun i ↦ by
      have h₁ : C.IsGE (i + 1) := by
        have h₂ := h (i + 2) _ _ hT
        rwa [show i + 2 - 1 = i + 1 by lia] at h₂
      exact DerivedCategory.isZero_of_isGE C (i + 1) i (by lia)
    have h₀ : IsIso (0 : C ⟶ 0) := by
      rw [DerivedCategory.isIso_iff]
      intro i
      exact ⟨0, (hC i).eq_of_src _ _,
        ((DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _)).eq_of_src _ _⟩
    exact (isZero_zero _).of_iso (asIso (0 : C ⟶ 0))
  · intro _ n
    exact isCoconnected_of_isIso _ _

end Formal

end SGA.SGA2.ExposeXIV
