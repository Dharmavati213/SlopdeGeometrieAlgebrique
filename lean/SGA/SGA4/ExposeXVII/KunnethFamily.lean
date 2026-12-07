/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.Kunneth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-!
# SGA 4, Exposé XVII, 5.4.4: the Künneth formula for a finite family

Let `f_i : X'_i → X_i` be separated morphisms of finite type of `S`-schemes, for `i = 0, …, n`. Let `P` be the
product of the `X_i` over `S`, `P'` the product of the `X'_i`, and `F : P' → P` the product of the `f_i`. Then
`⊠ R(f_i)_! K_i ≅ RF_! (⊠ K_i)` (`nonempty_kunnethFamilyIso`).

Here the product of `n + 1` schemes is `(X_0 ×_S X_1) ×_S X_2 …`, and the external tensor product is built in the
same order.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

section Product

variable {S : Scheme.{u}} {X X' : ℕ → Scheme.{u}} (a : ∀ i, X i ⟶ S) (f : ∀ i, X' i ⟶ X i)

/-- The product over `S` of `X_0, …, X_n`, as a scheme over `S`. -/
noncomputable def iteratedProduct : ℕ → Over S
  | 0 => Over.mk (a 0)
  | n + 1 => Over.mk (pullback.fst (iteratedProduct n).hom (a (n + 1)) ≫ (iteratedProduct n).hom)

/-- The projection from the product of `X_0, …, X_{n+1}` to the product of `X_0, …, X_n`. -/
noncomputable def iteratedProductFst (n : ℕ) :
    (iteratedProduct a (n + 1)).left ⟶ (iteratedProduct a n).left :=
  pullback.fst (iteratedProduct a n).hom (a (n + 1))

/-- The projection from the product of `X_0, …, X_{n+1}` to `X_{n+1}`. -/
noncomputable def iteratedProductSnd (n : ℕ) : (iteratedProduct a (n + 1)).left ⟶ X (n + 1) :=
  pullback.snd (iteratedProduct a n).hom (a (n + 1))

/-- The square that defines the product of `X_0, …, X_{n+1}`. -/
theorem isPullback_iteratedProduct (n : ℕ) :
    IsPullback (iteratedProductFst a n) (iteratedProductSnd a n) (iteratedProduct a n).hom (a (n + 1)) :=
  IsPullback.of_hasPullback _ _

/-- The product of `f_0, …, f_n`, as a morphism over `S`. -/
noncomputable def iteratedProductMap : ∀ n : ℕ,
    iteratedProduct (fun i => f i ≫ a i) n ⟶ iteratedProduct a n
  | 0 => Over.homMk (f 0) rfl
  | n + 1 => Over.homMk (pullback.lift
      (iteratedProductFst (fun i => f i ≫ a i) n ≫ (iteratedProductMap n).left)
      (iteratedProductSnd (fun i => f i ≫ a i) n ≫ f (n + 1)) (by
        have h := (isPullback_iteratedProduct (fun i => f i ≫ a i) n).w
        rw [Category.assoc, Category.assoc, Over.w]
        exact h)) (by
      show pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc, Category.assoc, Over.w]
      rfl)

theorem iteratedProductMap_fst (n : ℕ) :
    (iteratedProductMap a f (n + 1)).left ≫ iteratedProductFst a n =
      iteratedProductFst (fun i => f i ≫ a i) n ≫ (iteratedProductMap a f n).left :=
  pullback.lift_fst _ _ _

theorem iteratedProductMap_snd (n : ℕ) :
    (iteratedProductMap a f (n + 1)).left ≫ iteratedProductSnd a n =
      iteratedProductSnd (fun i => f i ≫ a i) n ≫ f (n + 1) :=
  pullback.lift_snd _ _ _

/-- The external tensor product of `K_0, …, K_n` on the product of `X_0, …, X_n`. -/
noncomputable def iteratedBox (Λ : Type) [CommRing Λ] (K : ∀ i, DerivedCategory (EtaleModules.{u, 0} Λ (X i))) :
    ∀ n : ℕ, DerivedCategory (EtaleModules.{u, 0} Λ (iteratedProduct a n).left)
  | 0 => K 0
  | n + 1 => ((etaleDerivedTensor.{u, 0} Λ (iteratedProduct a (n + 1)).left).obj
      ((etaleModuleDerivedInverseImage.{u, 0} Λ (iteratedProductFst a n)).obj (iteratedBox Λ K n))).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ (iteratedProductSnd a n)).obj (K (n + 1)))

/-- A property of morphisms that is stable under base change and composition holds for the structure map of
the product of `X_0, …, X_n`, if it holds for the `X_i → S`. -/
theorem iteratedProduct_hom_prop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (h : ∀ i, P (a i)) (n : ℕ) : P (iteratedProduct a n).hom := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    exact P.comp_mem _ _ (P.of_isPullback (isPullback_iteratedProduct a n).flip (h (n + 1))) ih

/-- A property of morphisms that is stable under base change and composition holds for the product of
`f_0, …, f_n`, if it holds for the `f_i`. -/
theorem iteratedProductMap_prop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (h : ∀ i, P (f i)) (n : ℕ) : P (iteratedProductMap a f n).left := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    -- the product map is `P'_n × X'_{n+1} → P_n × X'_{n+1} → P_n × X_{n+1}`
    let W := pullback (iteratedProductSnd a n) (f (n + 1))
    let w₁ : W ⟶ (iteratedProduct a (n + 1)).left := pullback.fst _ _
    let w₂ : W ⟶ X' (n + 1) := pullback.snd _ _
    have hW : IsPullback w₁ w₂ (iteratedProductSnd a n) (f (n + 1)) := IsPullback.of_hasPullback _ _
    have hW' : IsPullback (w₁ ≫ iteratedProductFst a n) w₂ (iteratedProduct a n).hom (f (n + 1) ≫ a (n + 1)) :=
      hW.paste_horiz (isPullback_iteratedProduct a n)
    let k : (iteratedProduct (fun i => f i ≫ a i) (n + 1)).left ⟶ W :=
      hW.lift (iteratedProductMap a f (n + 1)).left (iteratedProductSnd (fun i => f i ≫ a i) n)
        (iteratedProductMap_snd a f n)
    have hk₁ : k ≫ w₁ = (iteratedProductMap a f (n + 1)).left := hW.lift_fst _ _ _
    have hk₂ : k ≫ w₂ = iteratedProductSnd (fun i => f i ≫ a i) n := hW.lift_snd _ _ _
    have hk : IsPullback k (iteratedProductFst (fun i => f i ≫ a i) n) (w₁ ≫ iteratedProductFst a n)
        (iteratedProductMap a f n).left := by
      refine IsPullback.of_right ?_ ?_ hW'.flip
      · rw [hk₂, Over.w]
        exact (isPullback_iteratedProduct (fun i => f i ≫ a i) n).flip
      · rw [← Category.assoc, hk₁, iteratedProductMap_fst]
    rw [← hk₁]
    exact P.comp_mem _ _ (P.of_isPullback hk.flip ih) (P.of_isPullback hW.flip (h (n + 1)))

end Product

/-- XVII.5.4.4: the Künneth formula for a finite, non-empty family. Let `f_i : X'_i → X_i` be separated morphisms
of finite type of `S`-schemes, and `F` the product of `f_0, …, f_n`. Then `⊠ R(f_i)_! K_i ≅ RF_! (⊠ K_i)`.

Differences with SGA. The ring `Λ` is constant and commutative, with `m = 0` in `Λ` for some `m > 0`. The scheme
`S` is quasi-compact and quasi-separated, and so are the morphisms `X_i → S`. The complexes may be unbounded. The
theorem says that the two sides are isomorphic. It says nothing about the order of the factors. Families are
indexed by `0, …, n`. In Lean they are given for all indices; for the larger ones take `X'_i = X_i = S`. Each `R(-)_!`
is computed with any compactification. -/
theorem nonempty_kunnethFamilyIso (Λ : Type) [CommRing Λ] (m : ℕ) (hm : 0 < m) (hΛ : (m : Λ) = 0)
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {X X' : ℕ → Scheme.{u}} (a : ∀ i, X i ⟶ S)
    [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)] (f : ∀ i, X' i ⟶ X i) [∀ i, IsSeparated (f i)]
    [∀ i, LocallyOfFiniteType (f i)] [∀ i, QuasiCompact (f i)]
    (j : ∀ i, CompactificationOf (Over.mk (f i)))
    (K : ∀ i, DerivedCategory (EtaleModules.{u, 0} Λ (X' i))) (n : ℕ)
    (J : CompactificationOf (Over.mk (iteratedProductMap a f n).left)) :
    Nonempty (iteratedBox a Λ (fun i => (derivedLowerShriekUnbounded.{u, 0} (f i) (j i) Λ).obj (K i)) n ≅
      (derivedLowerShriekUnbounded.{u, 0} (iteratedProductMap a f n).left J Λ).obj
        (iteratedBox (fun i => f i ≫ a i) Λ K n)) := by
  have hX : ∀ i, CompactSpace (X i) := fun i => QuasiCompact.compactSpace_of_compactSpace (a i)
  have hX' : ∀ i, QuasiSeparatedSpace (X i) := fun i => quasiSeparatedSpace_of_quasiSeparated (a i)
  have hP : ∀ n, CompactSpace (iteratedProduct a n).left := fun n => by
    have : QuasiCompact (iteratedProduct a n).hom := iteratedProduct_hom_prop a @QuasiCompact inferInstance n
    exact QuasiCompact.compactSpace_of_compactSpace (iteratedProduct a n).hom
  have hP' : ∀ n, QuasiSeparatedSpace (iteratedProduct a n).left := fun n => by
    have : QuasiSeparated (iteratedProduct a n).hom :=
      iteratedProduct_hom_prop a @QuasiSeparated inferInstance n
    exact quasiSeparatedSpace_of_quasiSeparated (iteratedProduct a n).hom
  have hs : ∀ n, IsSeparated (iteratedProductMap a f n).left := iteratedProductMap_prop a f @IsSeparated inferInstance
  have hl : ∀ n, LocallyOfFiniteType (iteratedProductMap a f n).left :=
    iteratedProductMap_prop a f @LocallyOfFiniteType inferInstance
  have hq : ∀ n, QuasiCompact (iteratedProductMap a f n).left :=
    iteratedProductMap_prop a f @QuasiCompact inferInstance
  induction n with
  | zero =>
    exact ⟨(derivedLowerShriekUnboundedCompactificationIso (f 0) (j 0) J Λ ⟨m, hm, hΛ⟩).app (K 0)⟩
  | succ n ih =>
    have hc : CompactSpace (iteratedProduct (fun i => f i ≫ a i) n).left :=
      QuasiCompact.compactSpace_of_compactSpace (iteratedProductMap a f n).left
    have hc' : QuasiSeparatedSpace (iteratedProduct (fun i => f i ≫ a i) n).left := by
      have : QuasiSeparated (iteratedProductMap a f n).left := IsSeparated.instQuasiSeparated _
      exact quasiSeparatedSpace_of_quasiSeparated (iteratedProductMap a f n).left
    obtain ⟨J', -⟩ := (isIso_derivedLowerShriekUnboundedTensorMap Λ m hm hΛ (iteratedProductMap a f n).left).1
    obtain ⟨e⟩ := ih J'
    have hZ' : IsPullback (iteratedProductFst (fun i => f i ≫ a i) n)
        (iteratedProductSnd (fun i => f i ≫ a i) n)
        ((iteratedProductMap a f n).left ≫ (iteratedProduct a n).hom) (f (n + 1) ≫ a (n + 1)) := by
      rw [Over.w]
      exact isPullback_iteratedProduct (fun i => f i ≫ a i) n
    obtain ⟨e'⟩ := nonempty_kunnethIso Λ m hm hΛ (isPullback_iteratedProduct a n) hZ'
      (iteratedProductMap_fst a f n) (iteratedProductMap_snd a f n) J' (j (n + 1)) J
      (iteratedBox (fun i => f i ≫ a i) Λ K n) (K (n + 1))
    exact ⟨((etaleDerivedTensor.{u, 0} Λ (iteratedProduct a (n + 1)).left).mapIso
      ((etaleModuleDerivedInverseImage.{u, 0} Λ (iteratedProductFst a n)).mapIso e)).app _ ≪≫ e'⟩

end SGA.SGA4.ExposeXVII
