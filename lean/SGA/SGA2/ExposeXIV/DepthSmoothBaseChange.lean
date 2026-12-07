/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.PlusToUnboundedBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeHolds

/-!
# SGA 2, XIV.1.13.1: étale depth and smooth morphisms

Let `f : X ⟶ S` be smooth, `U` a retrocompact open subset of `S` with complement `Z`, and `K` a complex of abelian étale
sheaves on `S`. Suppose that the degrees of `K` are bounded below, and that its cohomology sheaves are torsion, of orders
which are invertible on `S`.

* `HasEtaleDepthComplex.smoothInverseImage` (XIV.1.13.1 for `f` smooth, in the form used in XIV.1.13): if `K` has étale
  `Z`-depth `≥ n`, then `f^* K` has étale `f⁻¹(Z)`-depth `≥ n`.
* `hasEtaleDepthComplex_inverseImage_iff_of_smooth`: these are equivalent if `f` is also surjective.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- The cohomology sheaves of `K` are torsion, of orders which are invertible on `S`. -/
def HasInvertibleTorsion (S : Scheme.{u}) {X : Scheme.{u}} (K : EtaleDerived X) : Prop :=
  ∀ q : ℤ, HasTorsionOrdersInvertibleOn S ((DerivedCategory.homologyFunctor _ q).obj K)

/-- The base change map of the bounded below derived categories and the one of the unbounded derived categories. -/
theorem isIso_unboundedBaseChange {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (w : g' ≫ f = f' ≫ g) (M : EtaleDerived X) {a : ℤ} (hM : M.IsGE a)
    (h : ∀ E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
      Nonempty (DerivedCategory.Plus.ι.obj E ≅ M) → IsIso ((smallEtaleDerivedBaseChangeAb g f f' g' w.symm).app E)) :
    IsIso ((etaleAbelianDerivedBaseChange.{u, 0} f g g' f' w).app M) := by
  let M' : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := ⟨M, ⟨a, hM⟩⟩
  have hM' : M'.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff M' a).mp hM
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso M' a
  obtain ⟨I, hI, ⟨e₁⟩, ⟨e₂⟩⟩ : ∃ (I : CochainComplex.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
      (_ : ∀ m, Injective (I.obj.X m)),
      Nonempty (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj I)) ≅
        M) ∧ Nonempty (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I.obj) ≅ M) := by
    let I := (InjectiveObject.ι (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})).mapCochainComplexPlus.obj L
    let e₀ : DerivedCategory.Q.obj I.obj ≅ M := DerivedCategory.Plus.ι.mapIso e
    let e₃ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I.obj) ≅ M :=
      (DerivedCategory.quotientCompQhIso _).app I.obj ≪≫ e₀
    exact ⟨I, fun m ↦ (L.obj.X m).property, ⟨e₃⟩, ⟨e₃⟩⟩
  have h₁ := isIso_etaleAbelianDerivedBaseChange_app_of_isIso_smallEtaleDerivedBaseChangeAb f g g' f' w I
    (fun n ↦ by
      have := hI n
      exact Functor.rightAcyclic_of_injective _ _) (h _ ⟨e₁⟩)
  exact (NatTrans.isIso_app_iff_of_iso _ e₂).1 h₁

theorem HasInvertibleTorsion.homology_plus {S X : Scheme.{u}} {M : EtaleDerived X} (hM : HasInvertibleTorsion S M)
    {E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})}
    (e : DerivedCategory.Plus.ι.obj E ≅ M) (q : ℤ) :
    HasTorsionOrdersInvertibleOn S ((DerivedCategory.Plus.homologyFunctor _ q).obj E) := by
  let i : (DerivedCategory.homologyFunctor _ q).obj M ≅ (DerivedCategory.Plus.homologyFunctor _ q).obj E :=
    (DerivedCategory.homologyFunctor _ q).mapIso e.symm
  exact LocallyAnnihilated.of_epi i.hom (hM q)

/-- Inverse images have the same property. -/
theorem HasInvertibleTorsion.inverseImage {S S' X X' : Scheme.{u}} (p : S' ⟶ S) (f : X' ⟶ X) {M : EtaleDerived X}
    (hM : HasInvertibleTorsion S M) :
    HasInvertibleTorsion S' ((etaleAbelianDerivedInverseImage.{u, 0} f).obj M) := by
  intro q
  have h₁ : HasTorsionOrdersInvertibleOn S ((etaleAbelianInverseImage.{u, 0} f).obj
      ((DerivedCategory.homologyFunctor _ q).obj M)) :=
    locallyAnnihilated_etaleAbelianInverseImage.{u, 0} f ⟨1, one_pos, by simp⟩
      (fun m n hm hn ↦ ⟨Nat.mul_pos hm.1 hn.1, by
        rw [Nat.cast_mul]
        exact hm.2.mul hn.2⟩) _ (hM q)
  have h₂ : HasTorsionOrdersInvertibleOn S ((DerivedCategory.homologyFunctor _ q).obj
      ((etaleAbelianDerivedInverseImage.{u, 0} f).obj M)) :=
    LocallyAnnihilated.of_epi ((Functor.mapDerivedCategoryHomologyFunctorIso
      (etaleAbelianInverseImage.{u, 0} f) q).app M).inv h₁
  intro V x
  obtain ⟨R, hR, hk⟩ := h₂ V x
  refine ⟨R, hR, fun Z g hg ↦ ?_⟩
  obtain ⟨n, ⟨hn, hu⟩, hx⟩ := hk Z g hg
  refine ⟨n, ⟨hn, ?_⟩, hx⟩
  have h₃ := hu.map p.appTop.hom
  rwa [map_natCast] at h₃

/-- Smooth base change (SGA 4 XVI 1.2, Stacks 0EYU) for complexes. -/
theorem isIso_smallEtaleDerivedBaseChangeAb_of_smooth {X S V W : Scheme.{u}} {f : X ⟶ S} {j : V ⟶ S} {i : W ⟶ X}
    {h : W ⟶ V} (sq : IsPullback i h f j) [Smooth f] [QuasiCompact j] [QuasiSeparated j]
    (E : DerivedCategory.Plus (Sheaf V.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hE : ∀ q : ℤ, HasTorsionOrdersInvertibleOn S ((DerivedCategory.Plus.homologyFunctor _ q).obj E)) :
    IsIso ((smallEtaleDerivedBaseChangeAb f j i h sq.w).app E) := by
  let D : PUnit.{u + 1}ᵒᵖ ⥤ Scheme.{u} := (Functor.const _).obj X
  let c : Cone D := { pt := X, π := 𝟙 _ }
  have hc : IsLimit c :=
    { lift s := s.π.app (Opposite.op PUnit.unit)
      fac s j := by
        obtain ⟨⟨⟩⟩ := j
        exact Category.comp_id _
      uniq s m hm := (Category.comp_id m).symm.trans (hm (Opposite.op PUnit.unit)) }
  have hD : ∀ ⦃i j : PUnit.{u + 1}ᵒᵖ⦄ (a : i ⟶ j), IsAffineHom (D.map a) :=
    fun _ _ _ ↦ inferInstanceAs (IsAffineHom (𝟙 X))
  have hp : ∀ i, Smooth (((Functor.const PUnit.{u + 1}ᵒᵖ).map f : D ⟶ _).app i) := fun _ ↦ ‹Smooth f›
  have hw : ∀ i, c.π.app i ≫ ((Functor.const PUnit.{u + 1}ᵒᵖ).map f : D ⟶ _).app i = f := fun _ ↦ Category.id_comp f
  exact smoothLimitBaseChange_holds PUnit.{u + 1} S D ((Functor.const _).map f) hp hD c hc f hw V W j i h sq E hE

/-- Smooth base change for complexes, in the unbounded derived categories. -/
theorem isIso_etaleAbelianDerivedBaseChange_of_smooth {X S V W : Scheme.{u}} {f : X ⟶ S} {j : V ⟶ S} {i : W ⟶ X}
    {h : W ⟶ V} (sq : IsPullback i h f j) (w : h ≫ j = i ≫ f) [Smooth f] [QuasiCompact j] [QuasiSeparated j]
    (M : EtaleDerived V) {a : ℤ} (hM : M.IsGE a) (ht : HasInvertibleTorsion S M) :
    IsIso ((etaleAbelianDerivedBaseChange.{u, 0} j f h i w).app M) :=
  isIso_unboundedBaseChange j f h i w M hM fun E he ↦ he.elim fun e ↦
    isIso_smallEtaleDerivedBaseChangeAb_of_smooth sq E (ht.homology_plus e)

variable {X S : Scheme.{u}}

/-- Smooth base change (SGA 4 XVI 1.2, Stacks 0EYU) for direct images from a retrocompact open subset. -/
theorem commutesWithOpenDirectImage_of_smooth (f : X ⟶ S) (U : S.Opens) (K : EtaleDerived S) [Smooth f]
    [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion S K) :
    CommutesWithOpenDirectImage U K f :=
  have : QuasiSeparated U.ι := quasiSeparated_of_isOpenImmersion U.ι
  isIso_etaleAbelianDerivedBaseChange_of_smooth (isPullback_morphismRestrict f U).flip
    (isPullback_morphismRestrict f U).w ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K)
    (isGE_derivedInverseImage U.ι K a hK) (HasInvertibleTorsion.inverseImage (𝟙 S) U.ι ht)

variable {f : X ⟶ S} {U : S.Opens} {K : EtaleDerived S}

/-- **XIV.1.13.1**, in the form used in the proof of XIV.1.13, for `f` smooth: let `U` be retrocompact in `S` with
complement `Z`, and let `K` have degrees bounded below, with cohomology sheaves that are torsion of orders invertible on
`S`. If `K` has étale `Z`-depth `≥ n`, then `f^* K` has étale `f⁻¹(Z)`-depth `≥ n`.

SGA supposes only that `f` is locally `m`-acyclic for a certain `m`. -/
theorem HasEtaleDepthComplex.smoothInverseImage [Smooth f] [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a)
    (ht : HasInvertibleTorsion S K) {n : ℤ} (h : HasEtaleDepthComplex U K n) :
    HasEtaleDepthComplex (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) n :=
  (commutesWithOpenDirectImage_of_smooth f U K hK ht).hasEtaleDepthComplex h

/-- If `f` is smooth and surjective, `K` and `f^* K` have the same depth along `Z` and `f⁻¹(Z)`. -/
theorem hasEtaleDepthComplex_inverseImage_iff_of_smooth [Smooth f] [Surjective f] [QuasiCompact U.ι] {a : ℤ}
    (hK : K.IsGE a) (ht : HasInvertibleTorsion S K) {n : ℤ} :
    HasEtaleDepthComplex (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) n ↔
      HasEtaleDepthComplex U K n :=
  (commutesWithOpenDirectImage_of_smooth f U K hK ht).hasEtaleDepthComplex_iff

end SGA.SGA2.ExposeXIV
