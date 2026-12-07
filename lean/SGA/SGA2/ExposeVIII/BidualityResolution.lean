/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.BidualityLemma
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Projective.Extend
import StacksFrontier.Algebra.Homology.ProjectiveDimension.FiniteResolution

/-!
# SGA 2, VIII.1.2: an injective resolution of `L` by `Hom(Hom(L, A), CA)`

Let `L` be a bounded complex of projective modules of finite type.

* `bidualComplexIso`: `L ≅ Hom(Hom(L, A), A)`;
* `injective_homModule`: `Hom(Q, C)` is injective, if `Q` is projective and `C` injective;
* `exists_quasiIso_total_homDouble`: `Hom(L', A) → Hom(L', CA)` is a quasi-isomorphism, if `L'` is a
  bounded complex of projective modules;
* `homologyHomToIsoExt`: `Hʲ(Hom(L, A)) ≅ Extʲ(M, A)`, if `L` is a resolution of `M`.
-/

noncomputable section

universe v w u

open CategoryTheory Limits Opposite HomologicalComplex MonoidalCategory ZeroObject

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeVIII

variable {A : Type u} [CommRing A]

/-! ### Modules -/

/-- `Hom(Q, C)` is injective, if `Q` is projective and `C` injective. -/
theorem injective_homModule (Q C : ModuleCat.{u} A) [Projective Q] [Injective C] :
    Injective (ModuleCat.of A (Q ⟶ C)) := by
  have hQ : Module.Projective A Q := (IsProjective.iff_projective (R := A) (P := Q)).mpr inferInstance
  have : (tensorLeft Q).PreservesMonomorphisms := ⟨fun {X Y} f hf => by
    rw [ModuleCat.mono_iff_injective] at hf ⊢
    exact Module.Flat.lTensor_preserves_injective_linearMap f.hom hf⟩
  exact Injective.injective_of_adjoint (ihom.adjunction Q) C

/-- The map `N → Hom(Hom(N, A), A)`. -/
def bidualMap (N : ModuleCat.{u} A) :
    N ⟶ ModuleCat.of A (ModuleCat.of A (N ⟶ ModuleCat.of A A) ⟶ ModuleCat.of A A) :=
  ModuleCat.ofHom
    { toFun := fun n => ModuleCat.ofHom
        { toFun := fun φ => φ.hom n
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun n n' => by ext φ; exact φ.hom.map_add n n'
      map_smul' := fun a n => by ext φ; exact φ.hom.map_smul a n }

instance isIso_bidualMap (N : ModuleCat.{u} A) [Module.Finite A N] [Projective N] :
    IsIso (bidualMap N) := by
  have hN : Module.Projective A N := (IsProjective.iff_projective (R := A) (P := N)).mpr inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  have h := Module.bijective_dual_eval A N
  let e : ModuleCat.of A (N ⟶ ModuleCat.of A A) ≃ₗ[A] Module.Dual A N := ModuleCat.homLinearEquiv
  let e' : Module.Dual A (Module.Dual A N) ≃ₗ[A]
      (ModuleCat.of A (N ⟶ ModuleCat.of A A) ⟶ ModuleCat.of A A) :=
    e.dualMap.trans (ModuleCat.homLinearEquiv (S := A)
      (M := ModuleCat.of A (N ⟶ ModuleCat.of A A)) (N := ModuleCat.of A A)).symm
  exact e'.bijective.comp h

/-- `N → Hom(Hom(N, A), A)` is natural. -/
theorem bidualMap_naturality {N N' : ModuleCat.{u} A} (f : N ⟶ N') :
    f ≫ bidualMap N' = bidualMap N ≫
      ((linearYoneda A (ModuleCat.{u} A)).obj (ModuleCat.of A A)).map
        (((linearYoneda A (ModuleCat.{u} A)).obj (ModuleCat.of A A)).map f.op).op := by
  ext n φ
  rfl

/-- `L ≅ Hom(Hom(L, A), A)`, for a complex of projective modules of finite type. -/
def bidualComplexIso (L : CochainComplex (ModuleCat.{u} A) ℤ) [∀ i, Module.Finite A (L.X i)]
    [∀ i, Projective (L.X i)] : L ≅ homTo (homTo L (ModuleCat.of A A)) (ModuleCat.of A A) :=
  Hom.isoOfComponents
    (fun q => L.XIsoOfEq (neg_neg q).symm ≪≫ asIso (bidualMap (L.X (- -q))))
    (fun q q' _ => by
      have h := bidualMap_naturality (L.d (- -q) (- -q'))
      change ((L.XIsoOfEq (neg_neg q).symm).hom ≫ bidualMap (L.X (- -q))) ≫ _ =
        L.d q q' ≫ (L.XIsoOfEq (neg_neg q').symm).hom ≫ bidualMap (L.X (- -q'))
      rw [Category.assoc, d_comp_XIsoOfEq_hom_assoc]
      refine (congrArg (_ ≫ ·) h.symm).trans ?_
      rw [XIsoOfEq_hom_comp_d_assoc])

/-! ### The double complex `Hom(P, J)` -/

section Double

variable (P : CochainComplex (ModuleCat.{u} A) ℤ) {B : ModuleCat.{u} A} (I : InjectiveResolution B)

/-- The map `B → J⁰`. -/
def augmentation : B ⟶ I.cochainComplex.X 0 :=
  I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv

instance : Mono (augmentation I) := by
  have : Mono (I.ι.f 0) := inferInstance
  exact mono_comp (I.ι.f 0) (I.cochainComplexXIso 0 0 rfl).inv

theorem augmentation_comp_d : augmentation I ≫ I.cochainComplex.d 0 1 = 0 := by
  rw [I.cochainComplex_d 0 1 0 1 rfl rfl, augmentation, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, I.ι_f_zero_comp_complex_d, zero_comp]

theorem exact_augmentation : (ShortComplex.mk _ _ (augmentation_comp_d I)).Exact := by
  let e : ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d ≅ ShortComplex.mk _ _ (augmentation_comp_d I) :=
    ShortComplex.isoMk (Iso.refl B) (I.cochainComplexXIso 0 0 rfl).symm
      (I.cochainComplexXIso 1 1 rfl).symm
      (by
        change 𝟙 _ ≫ augmentation I = I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv
        rw [augmentation, Category.id_comp])
      (by
        change (I.cochainComplexXIso 0 0 rfl).inv ≫ I.cochainComplex.d 0 1 =
          I.cocomplex.d 0 1 ≫ (I.cochainComplexXIso 1 1 rfl).inv
        rw [I.cochainComplex_d 0 1 0 1 rfl rfl, Iso.inv_hom_id_assoc])
  exact ShortComplex.exact_of_iso e I.exact₀

/-- `Hom(Q, -)` preserves exact sequences, if `Q` is projective. -/
theorem exact_map_linearCoyoneda (Q : ModuleCat.{u} A) [Projective Q]
    (S : ShortComplex (ModuleCat.{u} A)) (hS : S.Exact) :
    (S.map ((linearCoyoneda A (ModuleCat.{u} A)).obj (op Q))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro (x : Q ⟶ S.X₂) (hx : x ≫ S.g = 0)
  exact ⟨hS.liftFromProjective x hx, hS.liftFromProjective_comp x hx⟩

/-- The map `Hom(P, B) → Hom(P, J⁰)`. -/
def homToAugmentation :
    homTo P B ⟶ _root_.rowZero (homDouble P I.cochainComplex).flip where
  f q := ((homFrom P).map (augmentation I)).f q
  comm' q q' h := ((homFrom P).map (augmentation I)).comm' q q' h

variable (d : ℤ) (hP : ∀ i, i < 0 ∨ d < i → IsZero (P.X i))

include hP in
theorem isZero_homTo_X (N : ModuleCat.{u} A) (q : ℤ) (hq : q < -d ∨ 0 < q) :
    IsZero ((homTo P N).X q) :=
  ((linearYoneda A (ModuleCat.{u} A)).obj N).map_isZero (hP (-q) (by omega)).op

theorem isZero_homDouble_X (p : ℤ) (hp : p < 0) (q : ℤ) :
    IsZero (((homDouble P I.cochainComplex).X p).X q) :=
  ((linearCoyoneda A (ModuleCat.{u} A)).obj (op (P.X (-q)))).map_isZero
    (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 p hp)

include hP in
theorem hypotheses_homDouble [∀ i, Projective (P.X i)] :
    _root_.Hypotheses (homTo P B) (homDouble P I.cochainComplex).flip
      (homToAugmentation P I) where
  diagonalFinite n := by
    refine (Set.finite_Icc (-d) 0).subset fun q hq => ?_
    by_contra h
    refine hq (isZero_homTo_X P d hP (I.cochainComplex.X (n - q)) q ?_)
    by_contra h'
    exact h ⟨by omega, by omega⟩
  zero_of_neg q p hp := isZero_homDouble_X P I p hp q
  exactAt_of_ne_zero q p hp := by
    have hJ : I.cochainComplex.ExactAt p := by
      rw [exactAt_iff_isZero_homology]
      have := (quasiIso_iff I.ι').mp inferInstance p
      rw [quasiIsoAt_iff_isIso_homologyMap] at this
      exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hp)
        (asIso (homologyMap I.ι' p)).symm
    rw [exactAt_iff' _ (p - 1) p (p + 1) (by simp) (by simp)] at hJ ⊢
    exact exact_map_linearCoyoneda (P.X (-q)) _ hJ
  inducesIsoKernel q := by
    let Φ := (linearCoyoneda A (ModuleCat.{u} A)).obj (op (P.X (-q)))
    have hw : Φ.map (augmentation I) ≫ Φ.map (I.cochainComplex.d 0 1) = 0 := by
      rw [← Φ.map_comp, augmentation_comp_d, Φ.map_zero]
    refine ⟨hw, ?_⟩
    have hex : (ShortComplex.mk _ _ hw).Exact :=
      exact_map_linearCoyoneda (P.X (-q)) _ (exact_augmentation I)
    have hmono : Mono (Φ.map (augmentation I)) := by
      rw [ModuleCat.mono_iff_injective]
      intro (x : P.X (-q) ⟶ B) (y : P.X (-q) ⟶ B) (hxy : x ≫ augmentation I = y ≫ augmentation I)
      exact (cancel_mono _).mp hxy
    have h₁ : Epi (kernel.lift (Φ.map (I.cochainComplex.d 0 1)) (Φ.map (augmentation I)) hw) :=
      (ShortComplex.mk _ _ hw).exact_iff_epi_kernel_lift.mp hex
    have h₂ : Mono (kernel.lift (Φ.map (I.cochainComplex.d 0 1)) (Φ.map (augmentation I)) hw) :=
      mono_of_mono_fac (kernel.lift_ι _ _ hw)
    exact isIso_of_mono_of_epi (kernel.lift (Φ.map (I.cochainComplex.d 0 1)) _ hw)

include hP in
theorem finite_homDouble (n : ℤ) :
    {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧
      ¬ IsZero (((homDouble P I.cochainComplex).X pq.1).X pq.2)}.Finite := by
  refine ((Set.finite_Icc (-d) 0).image fun q => (n - q, q)).subset ?_
  rintro ⟨p, q⟩ ⟨hpq, hz⟩
  refine ⟨q, ?_, by ext <;> dsimp at hpq ⊢; omega⟩
  by_contra h
  refine hz (isZero_homTo_X P d hP (I.cochainComplex.X p) q ?_)
  by_contra h'
  exact h ⟨by omega, by omega⟩

include hP in
/-- `Hom(P, B) → Hom(P, CB)` is an injective resolution, if `P` is a bounded complex of projective modules
and `CB` is an injective resolution of `B`. -/
theorem exists_isInjectiveResolution_total [∀ i, Projective (P.X i)] :
    ∃ (_ : (homDouble P I.cochainComplex).HasTotal (ComplexShape.up ℤ))
      (f : homTo P B ⟶ (homDouble P I.cochainComplex).total (ComplexShape.up ℤ)),
      IsInjectiveResolution f ∧
        CochainComplex.IsStrictlyGE
          ((homDouble P I.cochainComplex).total (ComplexShape.up ℤ)) (-d) := by
  obtain ⟨h, f, -, hf⟩ := _root_.quasiIso_total_of_resolution_flip _ _ _
    (hypotheses_homDouble P I d hP)
  refine ⟨h, f, ⟨fun n => ?_, hf⟩, ?_⟩
  · let S : Set ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⁻¹' {n}) := {i | ¬ IsZero ((homDouble P I.cochainComplex).toGradedObject i.1)}
    have : Finite ↥S := ((finite_homDouble P I d hP n).preimage
      Subtype.val_injective.injOn).subset fun i hi => ⟨i.2, hi⟩
    exact StacksDraft.TotalComplexQuasiIso.injective_cofan_pt _
      ((homDouble P I.cochainComplex).toGradedObject.isColimitCofanMapObj _ n) S
      (fun i hi => not_not.mp hi) fun i =>
        injective_homModule (P.X (-i.1.2)) (I.cochainComplex.X i.1.1)
  · rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    refine StacksDraft.TotalComplexQuasiIso.isZero_cofan_pt _
      ((homDouble P I.cochainComplex).toGradedObject.isColimitCofanMapObj _ n) fun i => ?_
    obtain ⟨⟨p, q⟩, hpq⟩ := i
    have hpq' : p + q = n := hpq
    by_cases hp : p < 0
    · exact isZero_homDouble_X P I p hp q
    · exact isZero_homTo_X P d hP (I.cochainComplex.X p) q (by omega)

end Double

/-! ### The homology of `Hom(L, A)` -/

/-- `Hʲ(Hom(L, N)) ≅ Extʲ(M, N)`, if `L` is a projective resolution of `M`. -/
def homologyHomToIsoExt {M : ModuleCat.{u} A} (R : ProjectiveResolution M) (N : ModuleCat.{u} A)
    (j : ℕ) :
    (homTo R.cochainComplex N).homology (j : ℤ) ≅
      ((Ext A (ModuleCat.{u} A) j).obj (op M)).obj N := by
  let F := (linearYoneda A (ModuleCat.{u} A)).obj N
  let K : HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℤ) :=
    (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj R.cochainComplex.op
  let e₁ : (homTo R.cochainComplex N).homology (j : ℤ) ≅ K.homology (-j) :=
    K.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt (j - 1) j (j + 1) (by simp) (by simp)
      (i' := -(j - 1 : ℤ)) (j' := -j) (k' := -(j + 1 : ℤ)) rfl rfl rfl
      (ComplexShape.prev_eq' _ (show -(j : ℤ) + 1 = -(j - 1 : ℤ) by omega))
      (ComplexShape.next_eq' _ (show -(j + 1 : ℤ) + 1 = -(j : ℤ) by omega))
  let e₂ : K ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.complex.op).extend
      ComplexShape.embeddingDownNat.op :=
    (F.mapHomologicalComplex (ComplexShape.down ℤ)).mapIso
        (R.complex.extendOpIso ComplexShape.embeddingDownNat).symm ≪≫
      ExposeI.mapExtendIso F ComplexShape.embeddingDownNat.op R.complex.op
  exact e₁ ≪≫ (homologyFunctor _ _ _).mapIso e₂ ≪≫
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.complex.op).extendHomologyIso
      ComplexShape.embeddingDownNat.op (j := j) (j' := -(j : ℤ)) rfl) ≪≫ (R.isoExt j N).symm

/-! ### The spectral sequence -/

variable {D : Type w} [Category.{v} D] [Abelian D] {T : ModuleCat.{u} A ⥤ D} [T.Additive]

variable (T) in
/-- The right derived functors `RⁿT`, for an integer `n`; they are zero if `n < 0`. -/
def rightDerivedInt (n : ℤ) (M : ModuleCat.{u} A) : D :=
  match n with
  | .ofNat n => (T.rightDerived n).obj M
  | .negSucc _ => 0

/-- `RⁿT(M)` is the homology of `T(CM)`, also for `n < 0`. -/
def homologyMapCochainComplexIsoInt {M : ModuleCat.{u} A} (I : InjectiveResolution M) (n : ℤ) :
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology n ≅
      rightDerivedInt T n M :=
  match n with
  | .ofNat n => ExposeI.injectiveResolutionIntHomologyIso T I n
  | .negSucc n => IsZero.iso (StacksDraft.TotalComplexQuasiIso.isZero_homology_of_isZero_X _
      (T.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 _
        (Int.negSucc_lt_zero n)))) (Limits.isZero_zero D)

/-- `T` sends two injective resolutions, bounded on the left, of one complex to complexes with the same
homology. -/
theorem nonempty_homology_iso_of_isInjectiveResolution {L J J' : CochainComplex (ModuleCat.{u} A) ℤ}
    {x : L ⟶ J} {x' : L ⟶ J'} (hx : IsInjectiveResolution x) (hx' : IsInjectiveResolution x')
    (d d' : ℤ) [J.IsStrictlyGE d] [J'.IsStrictlyGE d'] (n : ℤ) :
    Nonempty (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology n ≅
      ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj J').homology n) := by
  obtain ⟨f, ⟨hf⟩⟩ := exists_lift_isInjectiveResolution hx hx' d' (𝟙 L)
  obtain ⟨g, ⟨hg⟩⟩ := exists_lift_isInjectiveResolution hx' hx d (𝟙 L)
  have h₁ : Homotopy (x ≫ f) x' := hf.trans (Homotopy.ofEq (Category.id_comp _))
  have h₂ : Homotopy (x' ≫ g) x := hg.trans (Homotopy.ofEq (Category.id_comp _))
  obtain ⟨a⟩ := lift_isInjectiveResolution_unique hx hx d (u := 𝟙 L) (v := f ≫ g) (w := 𝟙 J)
    ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((h₁.compRight g).trans
      (h₂.trans (Homotopy.ofEq (Category.id_comp _).symm)))⟩
    ⟨Homotopy.ofEq (by rw [Category.comp_id, Category.id_comp])⟩
  obtain ⟨b⟩ := lift_isInjectiveResolution_unique hx' hx' d' (u := 𝟙 L) (v := g ≫ f) (w := 𝟙 J')
    ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((h₂.compRight f).trans
      (h₁.trans (Homotopy.ofEq (Category.id_comp _).symm)))⟩
    ⟨Homotopy.ofEq (by rw [Category.comp_id, Category.id_comp])⟩
  let e : HomotopyEquiv J J' := ⟨f, g, a, b⟩
  exact ⟨(T.mapHomotopyEquiv e).toHomologyIso n⟩

/-- The first spectral sequence of a double complex with finite diagonals. -/
theorem exists_spectralSequence_of_finite
    (K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)]
    (hfin : ∀ n : ℤ, {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero ((K.X pq.1).X pq.2)}.Finite) :
    ∃ E : CohomologicalSpectralSequence D 2,
      (∀ p q : ℤ, Nonempty ((E.page 2).X (p, q) ≅
        (((homologyFunctor D (ComplexShape.up ℤ) q).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).homology p)) ∧
      SpectralSequence.AbutsTo E (fun n => (K.total (ComplexShape.up ℤ)).homology n) := by
  let E := CochainComplex.filteredSpectralSequence K.totalFiltration₁
  obtain ⟨e, -, hδ, -, -, -⟩ := CochainComplex.exists_iso_spectralSequence_page
    K.totalFiltration₁ _ (fun _ _ => rfl) _ (fun _ _ _ => rfl) _ (fun _ _ _ => rfl)
  obtain ⟨-, -, hE2⟩ := K.exists_iso_pages_totalFiltration₁ _ (fun _ _ => rfl) _
    (fun _ _ _ => rfl) _ (fun _ _ _ => rfl) E e hδ
  have hAbuts := CochainComplex.Filtered.abutsTo_of_isDegreewiseFinite'
    K.totalFiltration₁ (K.isDegreewiseFinite_totalFiltration₁ hfin)
  exact ⟨E.shiftStart zero_le_two, hE2, hAbuts.shiftStart zero_le_two⟩

variable (T) in
/-- `Extᵖ_T(N, -)` depends only on the isomorphism class of `N`. -/
def extFunctorIso {N N' : ModuleCat.{u} A} (e : N ≅ N') (p : ℕ) :
    extFunctor T N p ≅ extFunctor T N' p :=
  let α : (linearCoyoneda A (ModuleCat.{u} A)).obj (op N) ⋙ T ≅
      (linearCoyoneda A (ModuleCat.{u} A)).obj (op N') ⋙ T :=
    Functor.isoWhiskerRight ((linearCoyoneda A (ModuleCat.{u} A)).mapIso e.symm.op) T
  { hom := NatTrans.rightDerived α.hom p
    inv := NatTrans.rightDerived α.inv p
    hom_inv_id := by
      rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
    inv_hom_id := by
      rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id] }

/-- The homology of `Hom(L, N)` in degree `q`, if `L` is a projective resolution of `M`. -/
def scNegHomologyIso {M : ModuleCat.{u} A} (R : ProjectiveResolution M) (N : ModuleCat.{u} A)
    (q : ℕ) :
    (scNeg (homTo R.cochainComplex N) (-(q : ℤ))).homology ≅
      ((Ext A (ModuleCat.{u} A) q).obj (op M)).obj N :=
  (ShortComplex.homologyMapIso ((homTo R.cochainComplex N).isoSc' (-(-(q : ℤ) + 1)) (- -(q : ℤ))
    (-(-(q : ℤ) - 1)) (ComplexShape.prev_eq' _ (show -(-(q : ℤ) + 1) + 1 = - -(q : ℤ) by omega))
      (ComplexShape.next_eq' _ (show - -(q : ℤ) + 1 = -(-(q : ℤ) - 1) by omega)))).symm ≪≫
  eqToIso (congrArg (fun i : ℤ => (homTo R.cochainComplex N).homology i) (neg_neg (q : ℤ))) ≪≫
    homologyHomToIsoExt R N q

variable [PreservesFiniteLimits T] [IsNoetherianRing A]

/-- VIII.1.2, for a given finite resolution `L → M` by projective modules of finite type: there is a
spectral sequence with `E₂^{p,q} = Extᵖ_T(Ext^{-q}(M, A), A)` and limit `R^{p+q}T(M)`. -/
theorem exists_biduality_spectralSequence_of_resolution (hT : IsAcyclicOnHom T)
    {M : ModuleCat.{u} A} (R : ProjectiveResolution M) (hR : ∀ i, Module.Finite A (R.complex.X i))
    (d : ℕ) (hd : ∀ i, d < i → IsZero (R.complex.X i)) :
    ∃ E : CohomologicalSpectralSequence D 2,
      (∀ p q : ℕ, Nonempty ((E.page 2).X ((p : ℤ), -(q : ℤ)) ≅
        (extFunctor T (((Ext A (ModuleCat.{u} A) q).obj (op M)).obj (ModuleCat.of A A)) p).obj
          (ModuleCat.of A A))) ∧
      (∀ p q : ℤ, p < 0 ∨ 0 < q → IsZero ((E.page 2).X (p, q))) ∧
      SpectralSequence.AbutsTo E (fun n => rightDerivedInt T n M) := by
  let L := R.cochainComplex
  have hLfin : ∀ i, Module.Finite A (L.X i) := by
    intro i
    by_cases hi : i ≤ 0
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hi
      exact Module.Finite.equiv (R.cochainComplexXIso (-k) k).symm.toLinearEquiv
    · have := (ModuleCat.isZero_iff_subsingleton).mp
        (CochainComplex.isZero_of_isStrictlyLE L 0 i (by omega))
      infer_instance
  have hLproj : ∀ i, Projective (L.X i) := inferInstance
  have hL₀ : ∀ i, i < -(d : ℤ) ∨ 0 < i → IsZero (L.X i) := by
    rintro i (hi | hi)
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (show i ≤ 0 by omega)
      exact IsZero.of_iso (hd k (by omega)) (R.cochainComplexXIso (-k) k)
    · exact CochainComplex.isZero_of_isStrictlyLE L 0 i hi
  let P := homTo L (ModuleCat.of A A)
  have hLproj' : ∀ i, Module.Projective A (L.X i) := fun i =>
    (IsProjective.iff_projective (R := A) (P := L.X i)).mpr (hLproj i)
  have hPfin : ∀ i, Module.Finite A (P.X i) := fun i =>
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := A) (M := L.X (-i))
      (N := ModuleCat.of A A)).symm
  have hPproj : ∀ i, Projective (P.X i) := fun i => by
    have : Module.Projective A (P.X i) := Module.Projective.of_equiv (ModuleCat.homLinearEquiv (S := A)
      (M := L.X (-i)) (N := ModuleCat.of A A)).symm
    exact (IsProjective.iff_projective (R := A) (P := P.X i)).mp this
  have hP : ∀ i, i < 0 ∨ (d : ℤ) < i → IsZero (P.X i) := fun i hi =>
    ((linearYoneda A (ModuleCat.{u} A)).obj (ModuleCat.of A A)).map_isZero
      (hL₀ (-i) (by omega)).op
  let I : InjectiveResolution (ModuleCat.of A A) := injectiveResolution (ModuleCat.of A A)
  obtain ⟨hTot, f, hf, hge⟩ := exists_isInjectiveResolution_total P I d hP
  let B := homDouble P I.cochainComplex
  let TB := HomologicalComplex₂.TotalMap.mapBicomplex T B
  have hfin : ∀ n : ℤ, {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero ((B.X pq.1).X pq.2)}.Finite :=
    finite_homDouble P I d hP
  have hfinT : ∀ n : ℤ, {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero ((TB.X pq.1).X pq.2)}.Finite :=
    fun n => (hfin n).subset fun pq h => ⟨h.1, fun h' => h.2 (T.map_isZero h')⟩
  let : TB.HasTotal (ComplexShape.up ℤ) :=
    HomologicalComplex₂.hasTotal_of_finite TB (ComplexShape.up ℤ) hfinT
  obtain ⟨E, hE2, hAbuts⟩ := exists_spectralSequence_of_finite TB hfinT
  -- the second page
  have hpage : ∀ p q : ℤ, Nonempty ((E.page 2).X (p, q) ≅
      ((((linearCoyoneda A (ModuleCat.{u} A)).obj (op (scNeg P q).homology) ⋙
        T).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology p) :=
    fun p q => ⟨(hE2 p q).some ≪≫ (homologyFunctor D (ComplexShape.up ℤ) p).mapIso
      (mapHomologyHomDoubleIso hT P I.cochainComplex q)⟩
  refine ⟨E, fun p q => ?_, fun p q hpq => ?_, ?_⟩
  · exact ⟨(hpage p (-q)).some ≪≫ homologyMapCochainComplexIso _ I p ≪≫
      (extFunctorIso T (scNegHomologyIso R (ModuleCat.of A A) q) p).app (ModuleCat.of A A)⟩
  · refine IsZero.of_iso ?_ (hpage p q).some
    refine StacksDraft.TotalComplexQuasiIso.isZero_homology_of_isZero_X _ (T.map_isZero ?_)
    rcases hpq with hp | hq
    · exact ((linearCoyoneda A (ModuleCat.{u} A)).obj _).map_isZero
        (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 p hp)
    · have hz : IsZero (scNeg P q).homology :=
        ShortComplex.isZero_homology_of_isZero_X₂ _ (hP (-q) (Or.inl (by omega)))
      exact ((linearYoneda A (ModuleCat.{u} A)).obj (I.cochainComplex.X p)).map_isZero hz.op
  · let J : InjectiveResolution M := injectiveResolution M
    let x : L ⟶ B.total (ComplexShape.up ℤ) := (bidualComplexIso L).hom ≫ f
    have hx : IsInjectiveResolution x :=
      ⟨hf.injective, by have := hf.quasiIso; exact inferInstanceAs (QuasiIso (_ ≫ f))⟩
    let y : L ⟶ J.cochainComplex := R.π' ≫ J.ι'
    have hy : IsInjectiveResolution y :=
      ⟨fun i => inferInstance, inferInstanceAs (QuasiIso (R.π' ≫ J.ι'))⟩
    have : CochainComplex.IsStrictlyGE (B.total (ComplexShape.up ℤ)) (-(d : ℤ)) := hge
    refine hAbuts.of_nonempty_iso fun n => ?_
    obtain ⟨e₂⟩ := nonempty_homology_iso_of_isInjectiveResolution (T := T) hx hy (-(d : ℤ)) 0 n
    exact ⟨(homologyFunctor D (ComplexShape.up ℤ) n).mapIso
      (HomologicalComplex₂.TotalMap.totalIsoOfFinite T B hfin) ≪≫ e₂ ≪≫
        homologyMapCochainComplexIsoInt J n⟩

/-- VIII.1.2: let `A` be a noetherian ring and `T` a left exact additive functor on `A`-modules such that
`R¹T(Hom(N, C)) = 0` for every module `N` of finite type and every injective module `C`. Let `M` be an
`A`-module of finite type and of finite projective dimension. Then there is a spectral sequence with
`E₂^{p,q} = Extᵖ_T(Ext^{-q}(M, A), A)` and limit `R^{p+q}T(M)`.

SGA takes a functor with values in abelian groups; here `T` has values in any abelian category. The terms
with `p < 0` or `q > 0` are zero. -/
theorem exists_biduality_spectralSequence (hT : IsAcyclicOnHom T) (M : ModuleCat.{u} A)
    [Module.Finite A M] (d : ℕ) [HasProjectiveDimensionLE M d] :
    ∃ E : CohomologicalSpectralSequence D 2,
      (∀ p q : ℕ, Nonempty ((E.page 2).X ((p : ℤ), -(q : ℤ)) ≅
        (extFunctor T (((Ext A (ModuleCat.{u} A) q).obj (op M)).obj (ModuleCat.of A A)) p).obj
          (ModuleCat.of A A))) ∧
      (∀ p q : ℤ, p < 0 ∨ 0 < q → IsZero ((E.page 2).X (p, q))) ∧
      SpectralSequence.AbutsTo E (fun n => rightDerivedInt T n M) := by
  obtain ⟨F, hF⟩ :=
    (ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite M d).mp inferInstance
  exact exists_biduality_spectralSequence_of_resolution hT
    (F.toProjectiveResolution fun n => (F.property n).1) (fun n => (F.property n).2) d hF

end SGA.SGA2.ExposeVIII
