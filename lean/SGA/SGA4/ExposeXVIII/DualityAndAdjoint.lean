/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.TraceMapPairingCriterion
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing

/-!
# From a perfect pairing to an isomorphism with the right adjoint

This file has no geometry in it. Let `Φ ⊣ Ψ` be an adjunction between triangulated categories, and `O`
an object of the second one such that `Hom(Y, O) = Hom(Hom(O, Y), Hom(O, O))` for every `Y`. A linear
map `τ : Hom(O, Φ D) → Hom(O, O)` (a "trace") gives a map `θ : D → Ψ O`. Then `y ↦ y ≫ θ` is bijective
on `Hom(K, D)` if and only if the pairing of `Hom(K, D)` with `Hom(O, Φ K)` given by `τ` is perfect
(`exists_map_to_rightAdjoint`).

The second part compares such pairings in a derived category with pairings of `Ext` groups
(`bijective_tracePairing_of_ext`). SGA 4 XVIII 3.2.5 uses both.
-/

universe w w'

open CategoryTheory Limits Abelian Opposite

namespace SGA.SGA4.ExposeXVIII

section Adjoint

variable {T T' : Type*} [Category* T] [Category* T'] [Preadditive T] [Preadditive T'] {Φ : T ⥤ T'}
  {Ψ : T' ⥤ T} [Φ.Additive] (adj : Φ ⊣ Ψ) (O : T')
  (hO : ∀ Y : T', Function.Bijective (Stacks.RelativeDuality.homCompPairing O O Y))

/-- The pairing of `Hom(K, D)` with `Hom(O, Φ K)` given by a trace `τ : Hom(O, Φ D) → A`. -/
def tracePairingMap (Φ : T ⥤ T') [Φ.Additive] (O : T') {A : Type*} [AddCommGroup A] {D : T}
    (τ : (O ⟶ Φ.obj D) →+ A) (K : T) (y : K ⟶ D) : (O ⟶ Φ.obj K) →+ A :=
  AddMonoidHom.mk' (fun x => τ (x ≫ Φ.map y)) (fun x x' => by
    rw [Preadditive.add_comp, map_add])

include adj hO in
/-- A trace `τ : Hom(O, Φ D) → Hom(O, O)` gives a map `θ : D → Ψ O`. For every `K`, the map `y ↦ y ≫ θ`
on `Hom(K, D)` is bijective as soon as the pairing given by `τ` is. -/
theorem exists_map_to_rightAdjoint {D : T} (τ : (O ⟶ Φ.obj D) →+ (O ⟶ O)) :
    ∃ θ : D ⟶ Ψ.obj O, ∀ K : T, Function.Bijective (tracePairingMap Φ O τ K) →
      Function.Bijective (fun y : K ⟶ D => y ≫ θ) := by
  obtain ⟨t, ht⟩ := (hO (Φ.obj D)).2 τ
  refine ⟨adj.homEquiv D O t, fun K hK => ?_⟩
  let e : (K ⟶ Ψ.obj O) → ((O ⟶ Φ.obj K) →+ (O ⟶ O)) := fun g =>
    Stacks.RelativeDuality.homCompPairing O O (Φ.obj K) ((adj.homEquiv K O).symm g)
  have he : Function.Bijective e := (hO (Φ.obj K)).comp (adj.homEquiv K O).symm.bijective
  rw [← Function.Bijective.of_comp_iff' he]
  convert hK using 1
  funext y
  ext x
  show x ≫ (adj.homEquiv K O).symm (y ≫ adj.homEquiv D O t) = τ (x ≫ Φ.map y)
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, ← ht, ← Category.assoc]
  rfl

end Adjoint

section Transfer

variable {T T' T'' : Type*} [Category* T] [Category* T'] [Category* T''] [Preadditive T]
  [Preadditive T'] [Preadditive T''] {Φ : T ⥤ T'} [Φ.Additive] {G : T ⥤ T''} [G.Additive]
  {L : T' ⥤ T''} [L.Additive] {R : T'' ⥤ T'} (adj : L ⊣ R) (ψ : Φ ≅ G ⋙ R) {O : T'} {O' : T''}
  (e : O' ≅ L.obj O)

/-- If `Φ = R ∘ G`, with `L ⊣ R` and `O' ≅ L(O)`, then `Hom(O, Φ K) = Hom(O', G K)`. -/
def homTransfer (K : T) : (O ⟶ Φ.obj K) ≃+ (O' ⟶ G.obj K) where
  toFun x := e.hom ≫ (adj.homEquiv O (G.obj K)).symm (x ≫ ψ.hom.app K)
  invFun z := adj.homEquiv O (G.obj K) (e.inv ≫ z) ≫ ψ.inv.app K
  left_inv x := by simp
  right_inv z := by simp
  map_add' x y := by
    rw [Preadditive.add_comp, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

omit [Preadditive T] [Φ.Additive] [G.Additive] in
/-- The identification `homTransfer` is natural. -/
theorem homTransfer_comp {K K' : T} (x : O ⟶ Φ.obj K) (y : K ⟶ K') :
    homTransfer adj ψ e K' (x ≫ Φ.map y) = homTransfer adj ψ e K x ≫ G.map y := by
  show e.hom ≫ (adj.homEquiv O (G.obj K')).symm ((x ≫ Φ.map y) ≫ ψ.hom.app K') =
    (e.hom ≫ (adj.homEquiv O (G.obj K)).symm (x ≫ ψ.hom.app K)) ≫ G.map y
  rw [Category.assoc, Category.assoc, ψ.hom.naturality, Functor.comp_map, ← Category.assoc x,
    Adjunction.homEquiv_naturality_right_symm]

/-- The pairing given by `τ` for `G` is perfect at `K` if and only if the one for `Φ` is. -/
theorem bijective_tracePairingMap_transfer {A : Type*} [AddCommGroup A] {D : T}
    (τ : (O' ⟶ G.obj D) →+ A) (K : T) (h : Function.Bijective (tracePairingMap G O' τ K)) :
    Function.Bijective (tracePairingMap Φ O
      (τ.comp (homTransfer adj ψ e D).toAddMonoidHom) K) := by
  let E : ((O' ⟶ G.obj K) →+ A) ≃ ((O ⟶ Φ.obj K) →+ A) :=
    (AddEquiv.addMonoidHomCongrLeft (homTransfer adj ψ e K).symm).toEquiv
  have hcomp : E ∘ tracePairingMap G O' τ K = tracePairingMap Φ O
      (τ.comp (homTransfer adj ψ e D).toAddMonoidHom) K := by
    funext y
    ext x
    show τ (homTransfer adj ψ e K x ≫ G.map y) = τ (homTransfer adj ψ e D (x ≫ Φ.map y))
    rw [homTransfer_comp]
  rw [← hcomp]
  exact E.bijective.comp h

end Transfer

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (M : C ⥤ D)
  [M.CommShift ℤ]

/-- A compatibility of shifts, used in `comp_mapExactFunctor_hom`. -/
private theorem shift_comp_aux {i j N : ℤ} (h : j + i = N) {O Fb Zb : D} {F Z : C} (x : O ⟶ Fb⟦i⟧)
    (a : Fb ⟶ M.obj F) (y : F ⟶ Z⟦j⟧) (b : M.obj Z ≅ Zb) :
    (x ≫ (a ≫ (M.map y ≫ (M.commShiftIso j).hom.app Z) ≫ b.hom⟦j⟧')⟦i⟧' ≫
        (shiftFunctorAdd' D j i N h).inv.app Zb) ≫ b.inv⟦N⟧' ≫ (M.commShiftIso N).inv.app Z =
      (x ≫ a⟦i⟧' ≫ (M.commShiftIso i).inv.app F) ≫
        M.map (y⟦i⟧' ≫ (shiftFunctorAdd' C j i N h).inv.app Z) := by
  have h1 := (shiftFunctorAdd' D j i N h).inv.naturality b.hom
  have h2 : (M.commShiftIso N).inv.app Z = (shiftFunctorAdd' D j i N h).hom.app (M.obj Z) ≫
      ((M.commShiftIso j).inv.app Z)⟦i⟧' ≫ (M.commShiftIso i).inv.app (Z⟦j⟧) ≫
        M.map ((shiftFunctorAdd' C j i N h).inv.app Z) := by
    rw [M.commShiftIso_add' h, Functor.CommShift.isoAdd'_inv_app]
  have h3 := (M.commShiftIso i).inv.naturality y
  dsimp at h1 h3
  have h4 : (b.hom⟦N⟧' ≫ b.inv⟦N⟧' : (M.obj Z)⟦N⟧ ⟶ _) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have h5 : ((M.commShiftIso j).hom.app Z)⟦i⟧' ≫ ((M.commShiftIso j).inv.app Z)⟦i⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h4, h2, Iso.inv_hom_id_app_assoc, reassoc_of% h5, reassoc_of% h3]

/-- Shifting a map `X ⟶ Y⟦j⟧` by `i` is a bijection onto the maps `X⟦i⟧ ⟶ Y⟦j + i⟧`. -/
theorem bijective_shift_map (X Y : C) {i j N : ℤ} (h : j + i = N) :
    Function.Bijective (fun y : X ⟶ Y⟦j⟧ => y⟦i⟧' ≫ (shiftFunctorAdd' C j i N h).inv.app Y) :=
  ((isIso_iff_yoneda_map_bijective ((shiftFunctorAdd' C j i N h).inv.app Y)).1 inferInstance
    _).comp ⟨(shiftFunctor C i).map_injective, (shiftFunctor C i).map_surjective⟩

end Shift

section Ext

attribute [-instance] CategoryTheory.catToReflQuiver

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [HasExt.{w} A]
  [Category* B] [Abelian B] [HasDerivedCategory B] [HasExt.{w'} B] (G : A ⥤ B) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- `G(F)[0][n] ≅ G(F[0][n])`, for an exact functor `G`. -/
noncomputable def mapSingleShiftIso (F : A) (n : ℤ) :
    ((DerivedCategory.singleFunctor B 0).obj (G.obj F))⟦n⟧ ≅
      G.mapDerivedCategory.obj (((DerivedCategory.singleFunctor A 0).obj F)⟦n⟧) :=
  (shiftFunctor (DerivedCategory B) n).mapIso ((G.mapDerivedCategorySingleFunctor 0).symm.app F) ≪≫
    (G.mapDerivedCategory.commShiftIso n).symm.app _

/-- Composition in `Ext` and composition in the derived category: for `x ∈ Ext^i(O, G F)` and
`y ∈ Ext^j(F, D)`, the class `x ∘ G(y)` is the composite of `x` with `G(y[i])`. -/
theorem comp_mapExactFunctor_hom {O : B} {F D : A} {i j N : ℕ} (h : i + j = N)
    (x : Ext.{w'} O (G.obj F) i) (y : Ext.{w} F D j) :
    (x.comp (y.mapExactFunctor G) h).hom ≫ (mapSingleShiftIso G D N).hom =
      (x.hom ≫ (mapSingleShiftIso G F i).hom) ≫
        G.mapDerivedCategory.map (y.hom⟦(i : ℤ)⟧' ≫
          (shiftFunctorAdd' (DerivedCategory A) (j : ℤ) i N (by omega)).inv.app _) := by
  let S := DerivedCategory.singleFunctor A 0
  let M := G.mapDerivedCategory
  let a := (G.mapDerivedCategorySingleFunctor 0)
  have hy := Ext.mapExactFunctor_hom (F := G) y
  rw [Ext.comp_hom, hy]
  exact shift_comp_aux M (by omega) x.hom (a.inv.app F) y.hom (a.app D)

omit [HasExt A] in
/-- There are no maps `X[0] ⟶ Y[0][n]` for `n < 0`. -/
theorem subsingleton_hom_singleFunctor_shift (X Y : A) (n : ℤ) (hn : n < 0) :
    Subsingleton ((DerivedCategory.singleFunctor A 0).obj X ⟶
      ((DerivedCategory.singleFunctor A 0).obj Y)⟦n⟧) := by
  refine ⟨fun f g => ?_⟩
  have h1 : (((DerivedCategory.singleFunctor A 0).obj Y)⟦n⟧).IsGE (0 - n) :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 n (0 - n) (by omega)
  have h2 : (((DerivedCategory.singleFunctor A 0).obj X)).IsLE 0 := inferInstance
  exact (DerivedCategory.TStructure.t.zero f 0 (0 - n) (by omega)).trans
    (DerivedCategory.TStructure.t.zero g 0 (0 - n) (by omega)).symm

variable (O : B) (D₀ : A) (N : ℕ) {A₀ : Type*} [AddCommGroup A₀]
  (t : Ext.{w'} O (G.obj D₀) N →+ A₀)
  (τ : ((DerivedCategory.singleFunctor B 0).obj O ⟶
    G.mapDerivedCategory.obj (((DerivedCategory.singleFunctor A 0).obj D₀)⟦(N : ℤ)⟧)) →+ A₀)
  (hτ : ∀ x, τ (x.hom ≫ (mapSingleShiftIso G D₀ N).hom) = t x)

include hτ in
/-- A pairing of `Ext` groups that is perfect gives a perfect pairing in the derived category. The
hypothesis `hF` says: `y ↦ (x ↦ t (x ∘ G(y)))` is a bijection from `Ext^j(F, D₀)` to the dual of
`Ext^i(O, G F)`, for `i + j = N`. -/
theorem bijective_tracePairing_of_ext (F : A)
    (hF : ∀ (i j : ℕ) (h : i + j = N) (φ : Ext.{w'} O (G.obj F) i →+ A₀),
      ∃! y : Ext.{w} F D₀ j, ∀ x, t (x.comp (y.mapExactFunctor G) h) = φ x)
    (hO : ∀ q : ℕ, N < q → Subsingleton (Ext.{w'} O (G.obj F) q))
    (hD : ∀ q : ℕ, N < q → Subsingleton (Ext.{w} F D₀ q)) (i : ℤ) :
    Function.Bijective (tracePairingMap G.mapDerivedCategory
      ((DerivedCategory.singleFunctor B 0).obj O) τ
      (((DerivedCategory.singleFunctor A 0).obj F)⟦i⟧)) := by
  have hey := bijective_shift_map ((DerivedCategory.singleFunctor A 0).obj F)
    ((DerivedCategory.singleFunctor A 0).obj D₀) (i := i) (j := N - i) (N := N) (by omega)
  have hex : Function.Bijective (fun x : (DerivedCategory.singleFunctor B 0).obj O ⟶
      ((DerivedCategory.singleFunctor B 0).obj (G.obj F))⟦i⟧ =>
        x ≫ (mapSingleShiftIso G F i).hom) :=
    (isIso_iff_yoneda_map_bijective (mapSingleShiftIso G F i).hom).1 inferInstance _
  -- both groups are zero unless `0 ≤ i ≤ N`
  have key : (¬ (0 ≤ i ∧ i ≤ N)) → Function.Bijective (tracePairingMap G.mapDerivedCategory
      ((DerivedCategory.singleFunctor B 0).obj O) τ
      (((DerivedCategory.singleFunctor A 0).obj F)⟦i⟧)) := by
    intro hi
    have h1 : Subsingleton ((DerivedCategory.singleFunctor A 0).obj F ⟶
        ((DerivedCategory.singleFunctor A 0).obj D₀)⟦(N : ℤ) - i⟧) := by
      by_cases h : i < 0
      · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ N - i by omega)
        rw [hq]
        have := hD q (by omega)
        exact (Ext.homEquiv (X := F) (Y := D₀) (n := q)).symm.subsingleton
      · exact subsingleton_hom_singleFunctor_shift F D₀ _ (by omega)
    have h2 : Subsingleton ((DerivedCategory.singleFunctor B 0).obj O ⟶
        ((DerivedCategory.singleFunctor B 0).obj (G.obj F))⟦i⟧) := by
      by_cases h : i < 0
      · exact subsingleton_hom_singleFunctor_shift O (G.obj F) _ h
      · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ i by omega)
        rw [hq]
        have := hO q (by omega)
        exact (Ext.homEquiv (X := O) (Y := G.obj F) (n := q)).symm.subsingleton
    have h1' := hey.surjective.subsingleton
    have h2' := hex.surjective.subsingleton
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, ?_⟩⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  by_cases hi : 0 ≤ i ∧ i ≤ N
  swap
  · exact key hi
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m + j = N := ⟨N - m, by omega⟩
  -- the two changes of variables
  let ey : Ext.{w} F D₀ j ≃ ((((DerivedCategory.singleFunctor A 0).obj F)⟦(m : ℤ)⟧) ⟶
      ((DerivedCategory.singleFunctor A 0).obj D₀)⟦(N : ℤ)⟧) :=
    Ext.homEquiv.trans (Equiv.ofBijective _ (bijective_shift_map
      ((DerivedCategory.singleFunctor A 0).obj F) ((DerivedCategory.singleFunctor A 0).obj D₀)
        (i := m) (j := j) (N := N) (by omega)))
  let ex : Ext.{w'} O (G.obj F) m ≃+ ((DerivedCategory.singleFunctor B 0).obj O ⟶
      G.mapDerivedCategory.obj (((DerivedCategory.singleFunctor A 0).obj F)⟦(m : ℤ)⟧)) :=
    AddEquiv.mk' (Ext.homEquiv.trans (Equiv.ofBijective _ hex)) (fun x x' => by
      show (x + x').hom ≫ _ = x.hom ≫ _ + x'.hom ≫ _
      rw [Ext.add_hom, Preadditive.add_comp])
  have hcompat : ∀ (x : Ext.{w'} O (G.obj F) m) (y : Ext.{w} F D₀ j),
      tracePairingMap G.mapDerivedCategory ((DerivedCategory.singleFunctor B 0).obj O) τ _ (ey y)
        (ex x) = t (x.comp (y.mapExactFunctor G) hj) := by
    intro x y
    rw [← hτ, comp_mapExactFunctor_hom G hj x y]
    rfl
  constructor
  · intro y y' hy
    obtain ⟨y, rfl⟩ := ey.surjective y
    obtain ⟨y', rfl⟩ := ey.surjective y'
    obtain ⟨z, -, hz⟩ := hF m j hj (AddMonoidHom.mk' (fun x => t (x.comp (y.mapExactFunctor G) hj))
      (fun x x' => by rw [Ext.add_comp, map_add]))
    rw [hz y (fun x => rfl), hz y' (fun x => ?_)]
    rw [← hcompat, ← hy, hcompat]
    rfl
  · intro φ
    obtain ⟨y, hy, -⟩ := hF m j hj (φ.comp ex.toAddMonoidHom)
    refine ⟨ey y, AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := ex.surjective x
    rw [hcompat, hy]
    rfl

end Ext

end SGA.SGA4.ExposeXVIII
