/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.EtaleLimitBaseChange
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.LocalSchemeAffineLimit

/-!
# Direct images from the local scheme at a point

Let `X` be a locally noetherian scheme, `x` a point, and `j : Spec 𝒪_{X, x} ⟶ X`. Then, for abelian sheaves, `j^* j_* G = G`
(`isIso_counit_fromSpecStalk`) and `j^* R^q j_* G = 0` for `q ≥ 1` (`isZero_pullback_rightDerived_fromSpecStalk`).

The reason: `j` is a limit of open immersions, so direct images commute with the change of base along `j`; and
`Spec 𝒪 ×_X Spec 𝒪 = Spec 𝒪`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

/-- The morphism from a local scheme of a locally noetherian scheme is quasi-compact. -/
theorem quasiCompact_fromSpecStalk [IsLocallyNoetherian X] : QuasiCompact (X.fromSpecStalk x) := by
  have : IsNoetherian (Spec (X.presheaf.stalk x)) := inferInstance
  exact quasiCompact_of_noetherianSpace_source _

/-- The morphism from a local scheme is quasi-separated. -/
theorem quasiSeparated_fromSpecStalk : QuasiSeparated (X.fromSpecStalk x) :=
  have : IsIso (pullback.diagonal (X.fromSpecStalk x)) := (pullback.isIso_diagonal_iff _).2 inferInstance
  ⟨quasiCompact_of_isIso _⟩

/-- Direct images along `j : Spec 𝒪_{X, x} ⟶ X` commute with the change of base along `j` itself. -/
theorem isIso_higherBaseChangeMapAb_fromSpecStalk [IsLocallyNoetherian X] (q : ℕ)
    (G : Sheaf (Spec (X.presheaf.stalk x)).smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso ((higherBaseChangeMapAb (X.fromSpecStalk x) (X.fromSpecStalk x) (𝟙 _) (𝟙 _) rfl q).app G) := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let V₀ : AffineOpenNhds X x := ⟨⟨V, hxV⟩, hV⟩
  let N := localAffineEtaleDiagram x V₀
  let D : (LocalAffineIndex x V₀)ᵒᵖ ⥤ Scheme.{u} := N ⋙ Scheme.Etale.forget X ⋙ Over.forget X
  let p : D ⟶ (Functor.const (LocalAffineIndex x V₀)ᵒᵖ).obj X :=
    { app := fun i ↦ (N.obj i).hom
      naturality := fun i i' b ↦ by
        show (N.map b).left ≫ (N.obj i').hom = (N.obj i).hom ≫ 𝟙 X
        simpa using (N.map b).w }
  have := quasiCompact_fromSpecStalk x
  have := quasiSeparated_fromSpecStalk x
  exact EtaleLimitBaseChange.isIso_higherBaseChangeMapAb_of_etaleLimit D p (fun i ↦ (N.obj i).prop)
    (fun i i' b ↦ isAffineHom_localAffineDiagram_map x V₀ b) (localAffineCone x V₀) (isLimitLocalAffineCone x V₀)
    (X.fromSpecStalk x) (localAffineCone_π_app_comp x V₀) (X.fromSpecStalk x) (𝟙 _) (𝟙 _)
    (IsKernelPair.id_of_mono (X.fromSpecStalk x)) q G

/-- Let `j : Spec 𝒪_{X, x} ⟶ X`, with `X` locally noetherian. Then `j^* j_* G ⟶ G` is an isomorphism. -/
theorem isIso_counit_fromSpecStalk [IsLocallyNoetherian X]
    (G : Sheaf (Spec (X.presheaf.stalk x)).smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso ((smallEtaleAdjunctionAb (X.fromSpecStalk x)).counit.app G) := by
  let j := X.fromSpecStalk x
  let e : Spec (X.presheaf.stalk x) ⟶ Spec (X.presheaf.stalk x) := 𝟙 _
  let G' := (smallEtalePushforwardAb e).obj ((smallEtalePullbackAb e).obj G)
  have hid : (smallEtalePushforwardAb e).IsEquivalence :=
    Functor.isEquivalence_of_iso (smallEtalePushforwardAbIdOf e rfl).symm
  have hu : IsIso ((smallEtaleAdjunctionAb e).unit.app G) := inferInstance
  have h := (isIso_higherBaseChangeMapAb_zero_app_iff j j e e rfl G).1 (isIso_higherBaseChangeMapAb_fromSpecStalk x 0 G)
  rw [smallEtaleBaseChangeAb_app_eq] at h
  have h₁ : IsIso ((smallEtalePullbackAb j).map ((smallEtaleSquarePushforwardIso j j e e rfl).hom.app
      ((smallEtalePullbackAb e).obj G)) ≫ (smallEtaleAdjunctionAb j).counit.app G') :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h
  have h₂ : IsIso ((smallEtaleAdjunctionAb j).counit.app G') :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h₁
  have hn := (smallEtaleAdjunctionAb j).counit.naturality ((smallEtaleAdjunctionAb e).unit.app G)
  have h₃ : IsIso ((smallEtaleAdjunctionAb j).counit.app G ≫ (smallEtaleAdjunctionAb e).unit.app G) := by
    exact hn ▸ @IsIso.comp_isIso _ _ _ _ _ _ _
      (Functor.map_isIso (smallEtalePushforwardAb j ⋙ smallEtalePullbackAb j) ((smallEtaleAdjunctionAb e).unit.app G)) h₂
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hu h₃

/-- Let `j : Spec 𝒪_{X, x} ⟶ X`, with `X` locally noetherian. Then `j^* R^q j_* G = 0` for `q ≥ 1`. -/
theorem isZero_pullback_rightDerived_fromSpecStalk [IsLocallyNoetherian X]
    (G : Sheaf (Spec (X.presheaf.stalk x)).smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) (hq : 1 ≤ q) :
    IsZero ((smallEtalePullbackAb (X.fromSpecStalk x)).obj
      (((smallEtalePushforwardAb (X.fromSpecStalk x)).rightDerived q).obj G)) := by
  let e : Spec (X.presheaf.stalk x) ⟶ Spec (X.presheaf.stalk x) := 𝟙 _
  have h := isIso_higherBaseChangeMapAb_fromSpecStalk x q G
  obtain ⟨q, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hid : (smallEtalePushforwardAb e).IsEquivalence :=
    Functor.isEquivalence_of_iso (smallEtalePushforwardAbIdOf e rfl).symm
  have hz : IsZero (((smallEtalePushforwardAb e).rightDerived (q + 1)).obj ((smallEtalePullbackAb e).obj G)) :=
    Functor.isZero_rightDerived_of_exact _ _ _ q.succ_pos
  exact hz.of_iso (@asIso _ _ _ _ _ h)

end AlgebraicGeometry.Scheme
