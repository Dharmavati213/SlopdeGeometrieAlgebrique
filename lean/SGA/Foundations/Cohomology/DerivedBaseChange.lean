/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The map on derived functors induced by `θ : F ⋙ D ⟶ E ⋙ G`, with `D` and `E` exact

Let `F : A ⥤ B`, `G : A' ⥤ B'` be additive functors, `E : A ⥤ A'`, `D : B ⥤ B'` exact functors and
`θ : F ⋙ D ⟶ E ⋙ G`. For every object `X` of `A` and every `p` we define a map

  `θ_p : D (R^p F (X)) ⟶ R^p G (E X)`     (`CategoryTheory.derivedBaseChange`).

Take an injective resolution `I` of `X` and an injective resolution `J` of `E X`. Since `E` is exact, `E I` is a
resolution of `E X`, and the identity of `E X` extends to a map `E I → J`. Now take cohomology of
`D F I → G E I → G J`. The map `E I → J` is unique up to homotopy, so the map on cohomology does not depend on it
(`derivedBaseChange_eq`).

If `F` and `G` are left exact, then `θ_0` is an isomorphism if and only if `θ` is, at `X`
(`isIso_derivedBaseChange_zero`).
-/

noncomputable section

universe v u

namespace CategoryTheory

open Limits

section Resolution

variable {A : Type*} [Category* A] [Abelian A]

/-- A resolution of an object, not necessarily by injective objects. -/
structure ExactResolution (Z : A) where
  /-- the complex -/
  cocomplex : CochainComplex A ℕ
  /-- the augmentation -/
  ι : Z ⟶ cocomplex.X 0
  mono : Mono ι
  w : ι ≫ cocomplex.d 0 1 = 0
  exact₀ : (ShortComplex.mk _ _ w).Exact
  exact_succ : ∀ n, (ShortComplex.mk (cocomplex.d n (n + 1)) (cocomplex.d (n + 1) (n + 2))
    (cocomplex.d_comp_d _ _ _)).Exact

/-- The augmentation `Y ⟶ J⁰` of an injective resolution. -/
def InjectiveResolution.aug {Y : A} (J : InjectiveResolution Y) : Y ⟶ J.cocomplex.X 0 := J.ι.f 0

lemma InjectiveResolution.aug_d {Y : A} (J : InjectiveResolution Y) :
    J.aug ≫ J.cocomplex.d 0 1 = 0 := J.ι_f_zero_comp_complex_d

instance {Y : A} (J : InjectiveResolution Y) : Mono J.aug := inferInstanceAs (Mono (J.ι.f 0))

namespace ExactResolution

variable {Z Y : A} (P : ExactResolution Z) (J : InjectiveResolution Y) (f : Z ⟶ Y)

/-- An extension of `f : Z ⟶ Y` to a map from a resolution of `Z` to an injective resolution of `Y`, in degree
`0`. -/
def desc₀ : P.cocomplex.X 0 ⟶ J.cocomplex.X 0 :=
  haveI := P.mono
  Injective.factorThru (f ≫ J.aug) P.ι

lemma ι_desc₀ : P.ι ≫ P.desc₀ J f = f ≫ J.aug := by
  have := P.mono
  exact Injective.comp_factorThru _ _

/-- The extension in degree `1`. -/
def desc₁ : P.cocomplex.X 1 ⟶ J.cocomplex.X 1 :=
  P.exact₀.descToInjective (P.desc₀ J f ≫ J.cocomplex.d 0 1) (by
    change P.ι ≫ _ = 0
    rw [← Category.assoc, ι_desc₀, Category.assoc, J.aug_d, comp_zero])

lemma d_desc₁ : P.cocomplex.d 0 1 ≫ P.desc₁ J f = P.desc₀ J f ≫ J.cocomplex.d 0 1 :=
  P.exact₀.comp_descToInjective _ _

/-- The extension in the other degrees. -/
def descSucc (n : ℕ) (g : P.cocomplex.X n ⟶ J.cocomplex.X n)
    (g' : P.cocomplex.X (n + 1) ⟶ J.cocomplex.X (n + 1))
    (w : P.cocomplex.d n (n + 1) ≫ g' = g ≫ J.cocomplex.d n (n + 1)) :
    Σ' g'' : P.cocomplex.X (n + 2) ⟶ J.cocomplex.X (n + 2),
      P.cocomplex.d (n + 1) (n + 2) ≫ g'' = g' ≫ J.cocomplex.d (n + 1) (n + 2) :=
  ⟨(P.exact_succ n).descToInjective (g' ≫ J.cocomplex.d (n + 1) (n + 2))
      (by change P.cocomplex.d n (n + 1) ≫ _ = 0; simp [reassoc_of% w]),
    (P.exact_succ n).comp_descToInjective _ _⟩

/-- An extension of `f : Z ⟶ Y` to a map from a resolution of `Z` to an injective resolution of `Y`. -/
def desc : P.cocomplex ⟶ J.cocomplex :=
  CochainComplex.mkHom _ _ (P.desc₀ J f) (P.desc₁ J f) (P.d_desc₁ J f).symm
    fun n ⟨g, g', w⟩ ↦ ⟨(P.descSucc J n g g' w.symm).1, (P.descSucc J n g g' w.symm).2.symm⟩

lemma desc_f_zero : (P.desc J f).f 0 = P.desc₀ J f := CochainComplex.mkHom_f_0 ..

lemma ι_desc : P.ι ≫ (P.desc J f).f 0 = f ≫ J.aug := by rw [desc_f_zero, ι_desc₀]

section Homotopy

variable (f : P.cocomplex ⟶ J.cocomplex) (comm : P.ι ≫ f.f 0 = 0)

/-- Auxiliary: a homotopy in degree `0`. -/
def homotopyZero : P.cocomplex.X 1 ⟶ J.cocomplex.X 0 := P.exact₀.descToInjective (f.f 0) comm

@[reassoc]
lemma d_homotopyZero : P.cocomplex.d 0 1 ≫ P.homotopyZero J f comm = f.f 0 :=
  P.exact₀.comp_descToInjective _ _

/-- Auxiliary: a homotopy in degree `1`. -/
def homotopyOne : P.cocomplex.X 2 ⟶ J.cocomplex.X 1 :=
  (P.exact_succ 0).descToInjective (f.f 1 - P.homotopyZero J f comm ≫ J.cocomplex.d 0 1) (by
    change P.cocomplex.d 0 1 ≫ _ = 0
    rw [Preadditive.comp_sub, d_homotopyZero_assoc, HomologicalComplex.Hom.comm, sub_self])

lemma d_homotopyOne : P.cocomplex.d 1 2 ≫ P.homotopyOne J f comm =
    f.f 1 - P.homotopyZero J f comm ≫ J.cocomplex.d 0 1 :=
  (P.exact_succ 0).comp_descToInjective _ _

/-- Auxiliary: a homotopy in the other degrees. -/
def homotopySucc (n : ℕ) (g : P.cocomplex.X (n + 1) ⟶ J.cocomplex.X n)
    (g' : P.cocomplex.X (n + 2) ⟶ J.cocomplex.X (n + 1))
    (w : f.f (n + 1) = P.cocomplex.d (n + 1) (n + 2) ≫ g' + g ≫ J.cocomplex.d n (n + 1)) :
    P.cocomplex.X (n + 3) ⟶ J.cocomplex.X (n + 2) :=
  (P.exact_succ (n + 1)).descToInjective (f.f (n + 2) - g' ≫ J.cocomplex.d _ _) (by
    change P.cocomplex.d (n + 1) (n + 2) ≫ _ = 0
    rw [Preadditive.comp_sub, ← HomologicalComplex.Hom.comm, w, Preadditive.add_comp,
      Category.assoc, Category.assoc, HomologicalComplex.d_comp_d, comp_zero, add_zero, sub_self])

lemma d_homotopySucc (n : ℕ) (g : P.cocomplex.X (n + 1) ⟶ J.cocomplex.X n)
    (g' : P.cocomplex.X (n + 2) ⟶ J.cocomplex.X (n + 1))
    (w : f.f (n + 1) = P.cocomplex.d (n + 1) (n + 2) ≫ g' + g ≫ J.cocomplex.d n (n + 1)) :
    P.cocomplex.d (n + 2) (n + 3) ≫ P.homotopySucc J f n g g' w =
      f.f (n + 2) - g' ≫ J.cocomplex.d _ _ :=
  (P.exact_succ (n + 1)).comp_descToInjective _ _

/-- A map to an injective resolution that vanishes on the augmentation is homotopic to `0`. -/
def descHomotopyZero : Homotopy f 0 :=
  Homotopy.mkCoinductive _ (P.homotopyZero J f comm) (P.d_homotopyZero J f comm).symm
    (P.homotopyOne J f comm) (by rw [d_homotopyOne]; exact (add_sub_cancel _ _).symm)
    (fun n ⟨g, g', w⟩ ↦ ⟨P.homotopySucc J f n g g' (by simp only [w, add_comm]),
      by rw [d_homotopySucc]; exact (add_sub_cancel _ _).symm⟩)

/-- Two maps to an injective resolution that agree on the augmentation are homotopic. -/
def descHomotopy (g h : P.cocomplex ⟶ J.cocomplex) (comm : P.ι ≫ g.f 0 = P.ι ≫ h.f 0) :
    Homotopy g h :=
  Homotopy.equivSubZero.invFun (P.descHomotopyZero J _ (by
    rw [HomologicalComplex.sub_f_apply, Preadditive.comp_sub, comm, sub_self]))

end Homotopy

end ExactResolution

end Resolution

section Map

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] (E : A ⥤ A') [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E]

/-- The image of an injective resolution under an exact functor. -/
def InjectiveResolution.mapExact {X : A} (I : InjectiveResolution X) : ExactResolution (E.obj X) where
  cocomplex := (E.mapHomologicalComplex _).obj I.cocomplex
  ι := E.map I.aug
  mono := inferInstance
  w := by
    change E.map I.aug ≫ E.map (I.cocomplex.d 0 1) = 0
    rw [← E.map_comp, I.aug_d, E.map_zero]
  exact₀ := I.exact₀.map E
  exact_succ n := (I.exact_succ n).map E

variable {F : A ⥤ B} {G : A' ⥤ B'} {D : B ⥤ B'} [F.Additive] [G.Additive] [D.Additive]
  (θ : F ⋙ D ⟶ E ⋙ G)

/-- The map of complexes `D F I ⟶ G E I` induced by `θ`. -/
def natTransComplexMap (K : CochainComplex A ℕ) :
    (D.mapHomologicalComplex _).obj ((F.mapHomologicalComplex (.up ℕ)).obj K) ⟶
      (G.mapHomologicalComplex _).obj ((E.mapHomologicalComplex (.up ℕ)).obj K) where
  f n := θ.app (K.X n)
  comm' i j _ := (θ.naturality (K.d i j)).symm

/-- The map of complexes `D F I ⟶ G J` induced by `θ` and by a map `E I ⟶ J`. -/
def baseChangeComplexMap {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (E.obj X))
    (φ : (I.mapExact E).cocomplex ⟶ J.cocomplex) :
    (D.mapHomologicalComplex _).obj ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ⟶
      (G.mapHomologicalComplex _).obj J.cocomplex :=
  natTransComplexMap E θ I.cocomplex ≫ (G.mapHomologicalComplex _).map φ

variable [HasInjectiveResolutions A] [HasInjectiveResolutions A'] [PreservesFiniteLimits D]
  [PreservesFiniteColimits D]

/-- `D (Rᵖ F (X))` is the cohomology of `D F I`, for an injective resolution `I` of `X`. -/
def mapRightDerivedIso {X : A} (I : InjectiveResolution X) (p : ℕ) :
    D.obj ((F.rightDerived p).obj X) ≅ ((D.mapHomologicalComplex (.up ℕ)).obj
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)).homology p :=
  D.mapIso (I.isoRightDerivedObj F p) ≪≫
    ((((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).sc p).mapHomologyIso D).symm

/-- The map `θ_p : D (Rᵖ F (X)) ⟶ Rᵖ G (E X)`, for chosen resolutions. -/
def derivedBaseChangeOf {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (E.obj X)) (p : ℕ)
    (φ : (I.mapExact E).cocomplex ⟶ J.cocomplex) :
    D.obj ((F.rightDerived p).obj X) ⟶ (G.rightDerived p).obj (E.obj X) :=
  (mapRightDerivedIso I p).hom ≫
    HomologicalComplex.homologyMap (baseChangeComplexMap E θ I J φ) p ≫ (J.isoRightDerivedObj G p).inv

/-- The map `θ_p : D (Rᵖ F (X)) ⟶ Rᵖ G (E X)`. -/
def derivedBaseChange (X : A) (p : ℕ) :
    D.obj ((F.rightDerived p).obj X) ⟶ (G.rightDerived p).obj (E.obj X) :=
  derivedBaseChangeOf E θ (injectiveResolution X) (injectiveResolution (E.obj X)) p
    (((injectiveResolution X).mapExact E).desc _ (𝟙 _))

/-- The map `θ_p` does not depend on the map `E I ⟶ J` that extends the identity. -/
lemma derivedBaseChangeOf_eq {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (E.obj X))
    (p : ℕ) {φ ψ : (I.mapExact E).cocomplex ⟶ J.cocomplex}
    (h : (I.mapExact E).ι ≫ φ.f 0 = (I.mapExact E).ι ≫ ψ.f 0) :
    derivedBaseChangeOf E θ I J p φ = derivedBaseChangeOf E θ I J p ψ := by
  have H : Homotopy (baseChangeComplexMap E θ I J φ) (baseChangeComplexMap E θ I J ψ) :=
    (G.mapHomotopy ((I.mapExact E).descHomotopy J φ ψ h)).compLeft _
  rw [derivedBaseChangeOf, derivedBaseChangeOf, H.homologyMap_eq p]

end Map

section Zero

variable {B : Type*} [Category* B] [Abelian B]

/-- If `a : Z ⟶ K⁰` is a kernel of `K⁰ ⟶ K¹`, then `Z` is isomorphic to the object of cycles of degree `0`. -/
lemma isIso_liftCycles_of_exact {K : CochainComplex B ℕ} {Z : B} (a : Z ⟶ K.X 0) [Mono a]
    (w : a ≫ K.d 0 1 = 0) (h : (ShortComplex.mk _ _ w).Exact) :
    IsIso (K.liftCycles a 1 (by simp) w) := by
  let l := K.liftCycles a 1 (by simp) w
  have hl : l ≫ K.iCycles 0 = a := K.liftCycles_i _ _ _ _
  have : Mono (ShortComplex.mk _ _ w).f := ‹Mono a›
  let m : K.cycles 0 ⟶ Z := h.lift (K.iCycles 0) (K.iCycles_d 0 1)
  have hm : m ≫ a = K.iCycles 0 := h.lift_f _ _
  refine ⟨m, ?_, ?_⟩
  · rw [← cancel_mono a, Category.assoc, hm, hl, Category.id_comp]
  · rw [← cancel_mono (K.iCycles 0), Category.assoc, hl, hm, Category.id_comp]

/-- A map of complexes is an isomorphism on `H⁰` if it is an isomorphism on kernels in degree `0`. -/
lemma isIso_homologyMap_zero {K L : CochainComplex B ℕ} (τ : K ⟶ L) {Z W : B} (a : Z ⟶ K.X 0)
    (b : W ⟶ L.X 0) [Mono a] [Mono b] (wa : a ≫ K.d 0 1 = 0) (wb : b ≫ L.d 0 1 = 0)
    (ha : (ShortComplex.mk _ _ wa).Exact) (hb : (ShortComplex.mk _ _ wb).Exact) (t : Z ⟶ W) [IsIso t]
    (h : a ≫ τ.f 0 = t ≫ b) : IsIso (HomologicalComplex.homologyMap τ 0) := by
  have := isIso_liftCycles_of_exact a wa ha
  have := isIso_liftCycles_of_exact b wb hb
  have hK : IsIso (K.homologyπ 0) := (CochainComplex.isoHomologyπ₀ K).isIso_hom
  have hL : IsIso (L.homologyπ 0) := (CochainComplex.isoHomologyπ₀ L).isIso_hom
  have hcyc : K.liftCycles a 1 (by simp) wa ≫ HomologicalComplex.cyclesMap τ 0 =
      t ≫ L.liftCycles b 1 (by simp) wb := by
    rw [← cancel_mono (L.iCycles 0)]
    simp [h]
  have hc : IsIso (HomologicalComplex.cyclesMap τ 0) := by
    let l := K.liftCycles a 1 (by simp) wa
    have hl : IsIso l := isIso_liftCycles_of_exact a wa ha
    have h₁ : IsIso (l ≫ HomologicalComplex.cyclesMap τ 0) := by
      have : l ≫ HomologicalComplex.cyclesMap τ 0 = t ≫ L.liftCycles b 1 (by simp) wb := hcyc
      rw [this]
      exact IsIso.comp_isIso' inferInstance inferInstance
    exact IsIso.of_isIso_comp_left l _
  have hsq : K.homologyπ 0 ≫ HomologicalComplex.homologyMap τ 0 =
      HomologicalComplex.cyclesMap τ 0 ≫ L.homologyπ 0 := HomologicalComplex.homologyπ_naturality τ 0
  have : IsIso (K.homologyπ 0 ≫ HomologicalComplex.homologyMap τ 0) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_left (K.homologyπ 0) _

variable {A A' B' : Type*} [Category* A] [Category* A'] [Category* B'] [Abelian A]
  [Abelian A'] [Abelian B'] (E : A ⥤ A') [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] {F : A ⥤ B} {G : A' ⥤ B'} {D : B ⥤ B'} [F.Additive] [G.Additive]
  [D.Additive] (θ : F ⋙ D ⟶ E ⋙ G) [HasInjectiveResolutions A] [HasInjectiveResolutions A']
  [PreservesFiniteLimits D] [PreservesFiniteColimits D] [PreservesFiniteLimits F]
  [PreservesFiniteLimits G]

/-- If `F` and `G` are left exact and `θ` is an isomorphism at `X`, then `θ_0` is an isomorphism at `X`. -/
theorem isIso_derivedBaseChange_zero (X : A) [IsIso (θ.app X)] :
    IsIso (derivedBaseChange E θ X 0) := by
  let I := injectiveResolution X
  let J := injectiveResolution (E.obj X)
  let φ := (I.mapExact E).desc J (𝟙 _)
  let τ := baseChangeComplexMap E θ I J φ
  have hφ : (I.mapExact E).ι ≫ φ.f 0 = J.aug := by
    rw [ExactResolution.ι_desc, Category.id_comp]
  let a : D.obj (F.obj X) ⟶ D.obj (F.obj (I.cocomplex.X 0)) := D.map (F.map I.aug)
  let b : G.obj (E.obj X) ⟶ G.obj (J.cocomplex.X 0) := G.map J.aug
  have hab : a ≫ τ.f 0 = θ.app X ≫ b := by
    have h₁ : D.map (F.map I.aug) ≫ θ.app _ = θ.app X ≫ G.map (E.map I.aug) := θ.naturality _
    have h₂ : G.map (E.map I.aug) ≫ G.map (φ.f 0) = G.map J.aug :=
      (G.map_comp _ _).symm.trans (congrArg G.map hφ)
    change D.map (F.map I.aug) ≫ θ.app _ ≫ G.map (φ.f 0) = _
    rw [reassoc_of% h₁]
    exact congrArg (θ.app X ≫ ·) h₂
  have haI := I.exact₀.map_of_mono_of_preservesKernel (F ⋙ D) (inferInstanceAs (Mono I.aug))
    inferInstance
  have hbJ := J.exact₀.map_of_mono_of_preservesKernel G (inferInstanceAs (Mono J.aug)) inferInstance
  have hma : Mono a := inferInstanceAs (Mono ((F ⋙ D).map I.aug))
  have hmb : Mono b := inferInstanceAs (Mono (G.map J.aug))
  have hτ : IsIso (HomologicalComplex.homologyMap τ 0) :=
    isIso_homologyMap_zero τ a b
      (by
        change D.map (F.map I.aug) ≫ D.map (F.map (I.cocomplex.d 0 1)) = 0
        rw [← D.map_comp, ← F.map_comp, I.aug_d, F.map_zero, D.map_zero])
      (by
        change G.map J.aug ≫ G.map (J.cocomplex.d 0 1) = 0
        rw [← G.map_comp, J.aug_d, G.map_zero])
      haI hbJ (θ.app X) hab
  have h : IsIso ((mapRightDerivedIso I 0).hom ≫ HomologicalComplex.homologyMap τ 0 ≫
      (J.isoRightDerivedObj G 0).inv : D.obj ((F.rightDerived 0).obj X) ⟶ _) :=
    IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hτ (Iso.isIso_inv _))
  exact h

end Zero

end CategoryTheory
