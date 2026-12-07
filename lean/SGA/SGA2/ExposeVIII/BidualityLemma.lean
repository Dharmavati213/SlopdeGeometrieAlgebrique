/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.BidualitySpectralSequence
import SGA.SGA2.ExposeVIII.InjectiveResolutions
import StacksFrontier.Algebra.Homology.MapTotalFiltration
import StacksFrontier.Algebra.Homology.TotalComplexFiniteSupport
import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
import StacksFrontier.Algebra.Homology.SpectralSequence.AbutsTo
import StacksFrontier.Algebra.Homology.SpectralSequence.AbutsToTransport
import StacksFrontier.Algebra.Homology.SpectralSequence.DoubleComplex

/-!
# SGA 2, VIII.1.2: the spectral sequence of biduality

Let `A` be a noetherian ring, `T` a left exact functor on `A`-modules with `R¹T(Hom(N, C)) = 0` for `N` of
finite type and `C` injective, and `M` a module of finite type and of finite projective dimension. Then
there is a spectral sequence with `E₂^{p,q} = Extᵖ_T(Ext^{-q}(M, A), A)` and limit `R^{p+q}T(M)`.

As in SGA it is the first spectral sequence of the double complex `T(Hom(Hom(L, A), CA))`.
-/

noncomputable section

universe v w u

open CategoryTheory Limits Opposite HomologicalComplex

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeVIII

variable {A : Type u} [CommRing A] {D : Type w} [Category.{v} D] [Abelian D]

/-! ### The complex `Hom(P, N)` -/

/-- The complex `Hom(P, N)`, with `Hom(P^{-q}, N)` in degree `q`. -/
def homTo (P : CochainComplex (ModuleCat.{u} A) ℤ) (N : ModuleCat.{u} A) :
    CochainComplex (ModuleCat.{u} A) ℤ where
  X q := ((linearYoneda A (ModuleCat.{u} A)).obj N).obj (op (P.X (-q)))
  d q q' := ((linearYoneda A (ModuleCat.{u} A)).obj N).map (P.d (-q') (-q)).op
  shape q q' h := by
    rw [P.shape (-q') (-q) (fun h' => h (by
      have h'' : -q' + 1 = -q := h'
      change q + 1 = q'
      omega)), op_zero, Functor.map_zero]
  d_comp_d' q q' q'' _ _ := by
    rw [← Functor.map_comp, ← op_comp, P.d_comp_d, op_zero, Functor.map_zero]

/-- The complex `Hom(P, N)` as a functor in `N`. -/
def homFrom (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj N := homTo P N
  map c := { f := fun q => ((linearYoneda A (ModuleCat.{u} A)).map c).app (op (P.X (-q)))
             comm' := fun q q' _ =>
              (((linearYoneda A (ModuleCat.{u} A)).map c).naturality (P.d (-q') (-q)).op).symm }
  map_id N := by
    ext q : 1
    exact ((linearCoyoneda A (ModuleCat.{u} A)).obj (op (P.X (-q)))).map_id N
  map_comp c c' := by
    ext q : 1
    exact ((linearCoyoneda A (ModuleCat.{u} A)).obj (op (P.X (-q)))).map_comp c c'

instance (P : CochainComplex (ModuleCat.{u} A) ℤ) : (homFrom P).Additive where
  map_add {N N' c c'} := by
    ext q : 1
    exact ((linearCoyoneda A (ModuleCat.{u} A)).obj (op (P.X (-q)))).map_add

variable (T : ModuleCat.{u} A ⥤ D) [T.Additive]

/-- The double complex `T(Hom(P^{-q}, J^p))`. -/
abbrev homDouble (P J : CochainComplex (ModuleCat.{u} A) ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((homFrom P).mapHomologicalComplex (ComplexShape.up ℤ)).obj J

/-- The part of the complex `P` around the degree `-q`. -/
abbrev scNeg (P : CochainComplex (ModuleCat.{u} A) ℤ) (q : ℤ) : ShortComplex (ModuleCat.{u} A) :=
  P.sc' (-(q + 1)) (-q) (-(q - 1))

/-- `Extᵖ_T(N, -)`: the right derived functors of `N' ↦ T(Hom(N, N'))`. -/
abbrev extFunctor (N : ModuleCat.{u} A) (p : ℕ) : ModuleCat.{u} A ⥤ D :=
  ((linearCoyoneda A (ModuleCat.{u} A)).obj (op N) ⋙ T).rightDerived p

variable {T} [PreservesFiniteLimits T] [IsNoetherianRing A]

/-- The homology of `T(Hom(P, C))` in degree `q` is `T(Hom(H^{-q}(P), C))`, if `C` is injective. -/
def homologyHomToIso (hT : IsAcyclicOnHom T) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    [∀ i, Module.Finite A (P.X i)] (q : ℤ) (C : ModuleCat.{u} A) [Injective C] :
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (homTo P C)).homology q ≅
      ((linearCoyoneda A (ModuleCat.{u} A)).obj (op (scNeg P q).homology) ⋙ T).obj C :=
  ShortComplex.homologyMapIso (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (homTo P C)).isoSc'
    (q - 1) q (q + 1) (by simp) (by simp)) ≪≫
    (haveI : Module.Finite A (scNeg P q).X₂ := inferInstanceAs (Module.Finite A (P.X (-q)))
     haveI : Module.Finite A (scNeg P q).X₃ := inferInstanceAs (Module.Finite A (P.X (-(q - 1))))
     homHomologyIso hT (scNeg P q) C)

omit [Abelian D] in
/-- `isoSc'` is natural on homology. -/
private theorem homologyMap_isoSc' [Abelian D] {K K' : CochainComplex D ℤ} (f : K ⟶ K') (q : ℤ)
    (h₁ : (ComplexShape.up ℤ).prev q = q - 1) (h₂ : (ComplexShape.up ℤ).next q = q + 1) :
    homologyMap f q ≫ ShortComplex.homologyMap (K'.isoSc' (q - 1) q (q + 1) h₁ h₂).hom =
      ShortComplex.homologyMap (K.isoSc' (q - 1) q (q + 1) h₁ h₂).hom ≫
        ShortComplex.homologyMap
          ((shortComplexFunctor' D (ComplexShape.up ℤ) (q - 1) q (q + 1)).map f) := by
  have h : (shortComplexFunctor D (ComplexShape.up ℤ) q).map f ≫
      (K'.isoSc' (q - 1) q (q + 1) h₁ h₂).hom =
    (K.isoSc' (q - 1) q (q + 1) h₁ h₂).hom ≫
      (shortComplexFunctor' D (ComplexShape.up ℤ) (q - 1) q (q + 1)).map f :=
    (natIsoSc' D (ComplexShape.up ℤ) (q - 1) q (q + 1) h₁ h₂).hom.naturality f
  generalize K.isoSc' (q - 1) q (q + 1) h₁ h₂ = a at h ⊢
  generalize K'.isoSc' (q - 1) q (q + 1) h₁ h₂ = a' at h ⊢
  let b : K.sc q ⟶ K'.sc q := (shortComplexFunctor D (ComplexShape.up ℤ) q).map f
  let b' : K.sc' (q - 1) q (q + 1) ⟶ K'.sc' (q - 1) q (q + 1) :=
    (shortComplexFunctor' D (ComplexShape.up ℤ) (q - 1) q (q + 1)).map f
  have h' : b ≫ a'.hom = a.hom ≫ b' := h
  change ShortComplex.homologyMap b ≫ ShortComplex.homologyMap a'.hom =
    ShortComplex.homologyMap a.hom ≫ ShortComplex.homologyMap b'
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, h']

theorem homologyHomToIso_naturality (hT : IsAcyclicOnHom T) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    [∀ i, Module.Finite A (P.X i)] (q : ℤ) {C C' : ModuleCat.{u} A} [Injective C] [Injective C']
    (c : C ⟶ C') :
    homologyMap ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ((homFrom P).map c)) q ≫
        (homologyHomToIso hT P q C').hom =
      (homologyHomToIso hT P q C).hom ≫
        ((linearCoyoneda A (ModuleCat.{u} A)).obj (op (scNeg P q).homology) ⋙ T).map c := by
  have : Module.Finite A (scNeg P q).X₂ := inferInstanceAs (Module.Finite A (P.X (-q)))
  have : Module.Finite A (scNeg P q).X₃ := inferInstanceAs (Module.Finite A (P.X (-(q - 1))))
  have h₁ := homHomologyIso_naturality hT (scNeg P q) c
  have h₃ := homologyMap_isoSc'
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ((homFrom P).map c)) q (by simp) (by simp)
  dsimp only [homologyHomToIso, Iso.trans_hom, ShortComplex.homologyMapIso_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact h₁

/-- The complex with `H^q(T(Hom(P, J^p)))` in degree `p` is `T(Hom(H^{-q}(P), J))`, if `J` is a complex of
injective modules. -/
def mapHomologyHomDoubleIso (hT : IsAcyclicOnHom T) (P J : CochainComplex (ModuleCat.{u} A) ℤ)
    [∀ i, Module.Finite A (P.X i)] [∀ i, Injective (J.X i)] (q : ℤ) :
    ((homologyFunctor D (ComplexShape.up ℤ) q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex₂.TotalMap.mapBicomplex T (homDouble P J)) ≅
      (((linearCoyoneda A (ModuleCat.{u} A)).obj (op (scNeg P q).homology) ⋙ T).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj J :=
  Hom.isoOfComponents (fun p => homologyHomToIso hT P q (J.X p))
    (fun p p' _ => (homologyHomToIso_naturality hT P q (J.d p p')).symm)

/-- The homology of the complex `T(Hom(N, CB))` is `Extᵖ_T(N, B)`. -/
def homologyMapCochainComplexIso (N : ModuleCat.{u} A) {B : ModuleCat.{u} A}
    (I : InjectiveResolution B) (p : ℕ) :
    ((((linearCoyoneda A (ModuleCat.{u} A)).obj (op N) ⋙ T).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I.cochainComplex).homology (p : ℤ) ≅ (extFunctor T N p).obj B :=
  ExposeI.injectiveResolutionIntHomologyIso ((linearCoyoneda A (ModuleCat.{u} A)).obj (op N) ⋙ T) I p

end SGA.SGA2.ExposeVIII
