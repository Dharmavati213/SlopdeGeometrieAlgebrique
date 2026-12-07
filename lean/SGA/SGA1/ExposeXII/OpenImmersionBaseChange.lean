/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesOpenImmersionUnit
import SGA.SGA1.ExposeXII.RelativeComparisonBasic

/-!
# Modules on locally ringed spaces: restriction to open sets

This is used to show that XII.4.2 is local on the base. Let `j` be an open immersion of locally ringed spaces.

* `isIso_of_isIso_pullback`: a map of modules is an isomorphism if its inverse images along a covering family of open
  immersions are.
* `isFlasque_toAbSheaf_pullback`: the inverse image along `j` of an injective module is flasque.
* `isIso_baseChangeMap_of_isOpenImmersion`: direct images commute with restriction to an open subset of the target.
* `baseChangeOfAdjunctions_vertical`, `baseChangeOfAdjunctions_change`: base change maps of squares placed side by side,
  and base change maps for two different choices of the adjoints.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry

namespace CategoryTheory

section Vertical

variable {A B A' B' A'' B'' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Category* A'']
  [Category* B''] {L₁ : A ⥤ A'} {R₁ : A' ⥤ A} {M₁ : B ⥤ B'} {S₁ : B' ⥤ B} {L₂ : A' ⥤ A''} {R₂ : A'' ⥤ A'}
  {M₂ : B' ⥤ B''} {S₂ : B'' ⥤ B'} (a₁ : L₁ ⊣ R₁) (b₁ : M₁ ⊣ S₁) (a₂ : L₂ ⊣ R₂) (b₂ : M₂ ⊣ S₂) {I : A ⥤ B}
  {J : A' ⥤ B'} {K : A'' ⥤ B''} (α₁ : R₁ ⋙ I ⟶ J ⋙ S₁) (α₂ : R₂ ⋙ J ⟶ K ⋙ S₂)

/-- The composition of two squares of functors. -/
def squareComp : (R₂ ⋙ R₁) ⋙ I ⟶ K ⋙ S₂ ⋙ S₁ where
  app N := α₁.app (R₂.obj N) ≫ S₁.map (α₂.app N)
  naturality N N' u := by
    have h₁ := α₁.naturality (R₂.map u)
    have h₂ := α₂.naturality u
    change I.map (R₁.map (R₂.map u)) ≫ α₁.app _ ≫ S₁.map (α₂.app N') =
      (α₁.app _ ≫ S₁.map (α₂.app N)) ≫ S₁.map (S₂.map (K.map u))
    have h₁' : I.map (R₁.map (R₂.map u)) ≫ α₁.app _ = α₁.app _ ≫ S₁.map (J.map (R₂.map u)) := h₁
    have h₂' : J.map (R₂.map u) ≫ α₂.app N' = α₂.app N ≫ S₂.map (K.map u) := h₂
    rw [reassoc_of% h₁', ← S₁.map_comp, h₂', S₁.map_comp, Category.assoc]

/-- The base change map of a composition of two squares, in the direction of the adjoints. -/
lemma baseChangeOfAdjunctions_vertical (F : A) :
    baseChangeOfAdjunctions (a₁.comp a₂) (b₁.comp b₂) (squareComp α₁ α₂) F =
      M₂.map (baseChangeOfAdjunctions a₁ b₁ α₁ F) ≫ baseChangeOfAdjunctions a₂ b₂ α₂ (L₁.obj F) := by
  apply (b₂.homEquiv _ _).injective
  apply (b₁.homEquiv _ _).injective
  have h₁ : b₁.homEquiv _ _ (baseChangeOfAdjunctions a₁ b₁ α₁ F) =
      I.map (a₁.unit.app F) ≫ α₁.app (L₁.obj F) := Equiv.apply_symm_apply _ _
  have h₂ : b₂.homEquiv _ _ (baseChangeOfAdjunctions a₂ b₂ α₂ (L₁.obj F)) =
      J.map (a₂.unit.app (L₁.obj F)) ≫ α₂.app (L₂.obj (L₁.obj F)) := Equiv.apply_symm_apply _ _
  have hc (x : M₂.obj (M₁.obj (I.obj F)) ⟶ K.obj (L₂.obj (L₁.obj F))) :
      (b₁.comp b₂).homEquiv _ _ x = b₁.homEquiv _ _ (b₂.homEquiv _ _ x) := by
    rw [Adjunction.comp_homEquiv]
    rfl
  have h₃ : b₁.homEquiv _ _ (b₂.homEquiv _ _
      (baseChangeOfAdjunctions (a₁.comp a₂) (b₁.comp b₂) (squareComp α₁ α₂) F)) =
      I.map ((a₁.comp a₂).unit.app F) ≫ (squareComp α₁ α₂).app (L₂.obj (L₁.obj F)) :=
    (hc _).symm.trans (Equiv.apply_symm_apply ((b₁.comp b₂).homEquiv _ _) _)
  have h₄ : α₁.app (L₁.obj F) ≫ S₁.map (J.map (a₂.unit.app (L₁.obj F))) =
      I.map (R₁.map (a₂.unit.app (L₁.obj F))) ≫ α₁.app (R₂.obj (L₂.obj (L₁.obj F))) :=
    (α₁.naturality (a₂.unit.app (L₁.obj F))).symm
  have h₅ : (a₁.comp a₂).unit.app F = a₁.unit.app F ≫ R₁.map (a₂.unit.app (L₁.obj F)) := by
    simp [Adjunction.comp]
  have h₆ : b₁.homEquiv _ _ (b₂.homEquiv _ _ (M₂.map (baseChangeOfAdjunctions a₁ b₁ α₁ F) ≫
      baseChangeOfAdjunctions a₂ b₂ α₂ (L₁.obj F))) = (I.map (a₁.unit.app F) ≫ α₁.app (L₁.obj F)) ≫
        S₁.map (J.map (a₂.unit.app (L₁.obj F)) ≫ α₂.app (L₂.obj (L₁.obj F))) := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, h₁, h₂]
  refine h₃.trans (Eq.trans ?_ h₆.symm)
  rw [h₅, I.map_comp, S₁.map_comp, Category.assoc, Category.assoc, reassoc_of% h₄]
  rfl

end Vertical

section Change

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {L L' : A ⥤ A'} {R R' : A' ⥤ A}
  {M M' : B ⥤ B'} {S S' : B' ⥤ B} (a : L ⊣ R) (a' : L' ⊣ R') (b : M ⊣ S) (b' : M' ⊣ S') {I : A ⥤ B} {J : A' ⥤ B'}
  (α : R ⋙ I ⟶ J ⋙ S) (α' : R' ⋙ I ⟶ J ⋙ S') (ρ : R ⟶ R') (σ : S ⟶ S')

/-- The base change maps for two choices of the adjoints. -/
lemma baseChangeOfAdjunctions_change
    (h : ∀ N : A', I.map (ρ.app N) ≫ α'.app N = α.app N ≫ σ.app (J.obj N)) (F : A) :
    ((conjugateEquiv b b').symm σ).app (I.obj F) ≫ baseChangeOfAdjunctions a b α F =
      baseChangeOfAdjunctions a' b' α' F ≫ J.map (((conjugateEquiv a a').symm ρ).app F) := by
  apply (b'.homEquiv _ _).injective
  have h₁ : a.unit.app F ≫ ρ.app (L.obj F) = a'.unit.app F ≫ R'.map (((conjugateEquiv a a').symm ρ).app F) :=
    unit_conjugateEquiv_symm a a' ρ F
  have h₂ : b.unit.app (I.obj F) ≫ σ.app (M.obj (I.obj F)) =
      b'.unit.app (I.obj F) ≫ S'.map (((conjugateEquiv b b').symm σ).app (I.obj F)) :=
    unit_conjugateEquiv_symm b b' σ (I.obj F)
  have h₃ : b.unit.app (I.obj F) ≫ S.map (baseChangeOfAdjunctions a b α F) =
      I.map (a.unit.app F) ≫ α.app (L.obj F) :=
    (b.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h₄ : b'.homEquiv _ _ (baseChangeOfAdjunctions a' b' α' F) =
      I.map (a'.unit.app F) ≫ α'.app (L'.obj F) := Equiv.apply_symm_apply _ _
  have h₅ : α'.app (L'.obj F) ≫ S'.map (J.map (((conjugateEquiv a a').symm ρ).app F)) =
      I.map (R'.map (((conjugateEquiv a a').symm ρ).app F)) ≫ α'.app (L.obj F) :=
    (α'.naturality (((conjugateEquiv a a').symm ρ).app F)).symm
  have h₆ : σ.app (M.obj (I.obj F)) ≫ S'.map (baseChangeOfAdjunctions a b α F) =
      S.map (baseChangeOfAdjunctions a b α F) ≫ σ.app (J.obj (L.obj F)) :=
    (σ.naturality (baseChangeOfAdjunctions a b α F)).symm
  have g₁ := b'.homEquiv_naturality_right (((conjugateEquiv b b').symm σ).app (I.obj F))
    (baseChangeOfAdjunctions a b α F)
  have g₂ := b'.homEquiv_naturality_right (baseChangeOfAdjunctions a' b' α' F)
    (J.map (((conjugateEquiv a a').symm ρ).app F))
  refine g₁.trans (Eq.trans ?_ g₂.symm)
  rw [h₄, Adjunction.homEquiv_unit, ← h₂, Category.assoc, h₆, reassoc_of% h₃, Category.assoc, h₅,
    ← Category.assoc (I.map _) (I.map _), ← I.map_comp, ← h₁, I.map_comp, Category.assoc, h]

end Change

end CategoryTheory

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}}

/-- A map of modules is an isomorphism if its inverse images along a covering family of open immersions are. -/
theorem isIso_of_isIso_pullback {ι : Type*} {U : ι → LocallyRingedSpace.{u}} (j : ∀ i, U i ⟶ Y)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)] (hj : ∀ y : Y, ∃ i, y ∈ Set.range (j i).base) {M N : Y.Modules}
    (u : M ⟶ N) (hu : ∀ i, IsIso ((pullback (j i)).map u)) : IsIso u := by
  let 𝓑 : Set (Opens Y) := {V | ∃ i, (V : Set Y) ⊆ Set.range (j i).base}
  have h𝓑 : Opens.IsBasis 𝓑 := by
    refine Opens.isBasis_iff_nbhd.mpr fun {V y} hy ↦ ?_
    obtain ⟨i, hi⟩ := hj y
    exact ⟨V ⊓ ⟨_, (isOpenEmbedding_base (j i)).isOpen_range⟩, ⟨i, Set.inter_subset_right⟩, ⟨hy, hi⟩, inf_le_left⟩
  have hbij (V : Opens Y) (hV : V ∈ 𝓑) : Function.Bijective (u.val.app (op V)) := by
    obtain ⟨i, hi⟩ := hV
    have hM := bijective_unitSections_of_isOpenImmersion (j i) M V hi
    have hN := bijective_unitSections_of_isOpenImmersion (j i) N V hi
    have hnat (m : M.val.obj (op V)) : unitSections (j i) N V (u.val.app (op V) m) =
        ((pullback (j i)).map u).val.app (op ((Opens.map (j i).base).obj V)) (unitSections (j i) M V m) := by
      have h := (pullbackPushforwardAdjunction (j i)).unit.naturality u
      exact congrArg (fun t ↦ t.val.app (op V) m) h
    have hmid : Function.Bijective (((pullback (j i)).map u).val.app (op ((Opens.map (j i).base).obj V))) := by
      have : IsIso ((pullback (j i)).map u) := hu i
      constructor
      · intro a b hab
        have h1 := congrArg (fun t ↦ t.val.app (op ((Opens.map (j i).base).obj V)) a)
          (IsIso.hom_inv_id ((pullback (j i)).map u))
        have h2 := congrArg (fun t ↦ t.val.app (op ((Opens.map (j i).base).obj V)) b)
          (IsIso.hom_inv_id ((pullback (j i)).map u))
        exact h1.symm.trans ((congrArg ((inv ((pullback (j i)).map u)).val.app _) hab).trans h2)
      · intro b
        exact ⟨(inv ((pullback (j i)).map u)).val.app _ b,
          congrArg (fun t ↦ t.val.app (op ((Opens.map (j i).base).obj V)) b)
            (IsIso.inv_hom_id ((pullback (j i)).map u))⟩
    have hc : Function.Bijective (unitSections (j i) N V ∘ u.val.app (op V)) := by
      have e : unitSections (j i) N V ∘ u.val.app (op V) =
          ((pullback (j i)).map u).val.app (op ((Opens.map (j i).base).obj V)) ∘ unitSections (j i) M V :=
        funext hnat
      rw [e]
      exact hmid.comp hM
    exact (Function.Bijective.of_comp_iff' hN _).mp hc
  have hepi : Epi u := epi_of_surjective_of_basis u h𝓑 fun V hV ↦ (hbij V hV).2
  have hmono : Mono u := by
    refine Preadditive.mono_of_kernel_zero ?_
    have hz : Epi (0 : kernel u ⟶ kernel u) := by
      refine epi_of_surjective_of_basis _ h𝓑 fun V hV k ↦ ⟨0, ?_⟩
      have hk : Function.Injective ((kernel.ι u).val.app (op V)) := by
        have hm : Mono ((toAbFunctor Y).map (kernel.ι u)) := inferInstance
        have hm' := (Sheaf.Hom.mono_iff_presheaf_mono (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u} _).mp hm
        have hm'' := (NatTrans.mono_iff_mono_app _).mp hm' (op V)
        exact (AddCommGrpCat.mono_iff_injective _).mp hm''
      apply hk
      apply (hbij V hV).1
      have h0 := congrArg (fun t ↦ t.val.app (op V) k) (kernel.condition u)
      refine Eq.trans ?_ h0.symm
      exact (congrArg (u.val.app (op V)) (map_zero _)).trans (map_zero _)
    exact (IsZero.of_epi_zero (kernel u) (kernel u)).eq_of_src _ _
  exact isIso_of_mono_of_epi u

/-- The image of an open set under an open immersion. -/
def imageOpens (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j] (W : Opens X) : Opens Y :=
  (isOpenEmbedding_base j).functor.obj W

lemma map_imageOpens (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j] (W : Opens X) :
    (Opens.map j.base).obj (imageOpens j W) = W := by
  ext x
  constructor
  · rintro ⟨x', hx', e⟩
    have : x' = x := (isOpenEmbedding_base j).injective e
    exact this ▸ hx'
  · exact fun hx ↦ ⟨x, hx, rfl⟩

/-- The inverse image of an injective module along an open immersion is flasque. -/
theorem isFlasque_toAbSheaf_pullback (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j] (I : Y.Modules) [Injective I] :
    TopCat.Sheaf.IsFlasque ((pullback j).obj I).toAbSheaf where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    have hle : V.unop ≤ U.unop := leOfHom i.unop
    have hle' : imageOpens j V.unop ≤ imageOpens j U.unop := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hle hx, rfl⟩
    -- every section over `V` comes from a section of `I` over the image of `V`
    have key : ∀ (W W' : Opens X) (h : W' ≤ W) (O O' : Opens Y) (hO : (Opens.map j.base).obj O = W)
        (hO' : (Opens.map j.base).obj O' = W') (_ : (O' : Set Y) ⊆ Set.range j.base) (hOO : O' ≤ O),
        Function.Surjective (((pullback j).obj I).toAbSheaf.obj.map (homOfLE h).op) := by
      rintro W W' h O O' rfl rfl hr hOO t
      obtain ⟨m', rfl⟩ := (bijective_unitSections_of_isOpenImmersion j I O' hr).2 t
      obtain ⟨m, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
        ((isFlasque_toAbSheaf_of_injective I).epi (homOfLE hOO).op) m'
      exact ⟨unitSections j I O m, (unitSections_map j I hOO m).symm⟩
    exact key U.unop V.unop hle (imageOpens j U.unop) (imageOpens j V.unop) (map_imageOpens j _) (map_imageOpens j _)
      (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) hle'

/-- The inverse image of an injective module along an open immersion is acyclic for direct images. -/
theorem isZero_rightDerived_pushforward_pullback {Z : LocallyRingedSpace.{u}} (j : X ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion j] (g : X ⟶ Z) (I : Y.Modules) [Injective I] (q : ℕ) :
    IsZero (((pushforward g).rightDerived (q + 1)).obj ((pullback j).obj I)) := by
  refine isZero_rightDerived_pushforward_of_basis g (𝓑 := Set.univ)
    (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) q _ fun V _ r _ ↦ ?_
  have := isFlasque_toAbSheaf_pullback j I
  exact TopCat.Sheaf.subsingleton_H'_of_isFlasque r _ _

variable {X' Y' : LocallyRingedSpace.{u}}

/-- A map of modules is an isomorphism if it is bijective on sections over all open sets. -/
lemma isIso_of_bijective_app {M N : Y.Modules} (u : M ⟶ N)
    (h : ∀ V : Opens Y, Function.Bijective (u.val.app (op V))) : IsIso u := by
  have hepi : Epi u := epi_of_surjective_of_basis u (𝓑 := Set.univ)
    (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun V _ ↦ (h V).2
  have hmono : Mono u := by
    refine Preadditive.mono_of_kernel_zero ?_
    have hz : Epi (0 : kernel u ⟶ kernel u) := by
      refine epi_of_surjective_of_basis _ (𝓑 := Set.univ)
        (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun V _ k ↦ ⟨0, ?_⟩
      have hk : Function.Injective ((kernel.ι u).val.app (op V)) := by
        have hm : Mono ((toAbFunctor Y).map (kernel.ι u)) := inferInstance
        have hm' := (Sheaf.Hom.mono_iff_presheaf_mono (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u} _).mp hm
        have hm'' := (NatTrans.mono_iff_mono_app _).mp hm' (op V)
        exact (AddCommGrpCat.mono_iff_injective _).mp hm''
      apply hk
      apply (h V).1
      have h0 := congrArg (fun t ↦ t.val.app (op V) k) (kernel.condition u)
      refine Eq.trans ?_ h0.symm
      exact (congrArg (u.val.app (op V)) (map_zero _)).trans (map_zero _)
    exact (IsZero.of_epi_zero (kernel u) (kernel u)).eq_of_src _ _
  exact isIso_of_mono_of_epi u

/-- Direct images commute with restriction to an open subset of the target. -/
theorem isIso_baseChangeMap_of_isOpenImmersion {f : X ⟶ Y} {j : Y' ⟶ Y} {j' : X' ⟶ X} {f' : X' ⟶ Y'}
    [LocallyRingedSpace.IsOpenImmersion j] [LocallyRingedSpace.IsOpenImmersion j'] (w : f' ≫ j = j' ≫ f)
    (hr : f.base ⁻¹' Set.range j.base ⊆ Set.range j'.base) (F : X.Modules) : IsIso (baseChangeMap w F) := by
  refine isIso_of_bijective_app _ fun W ↦ ?_
  have key : ∀ (W : Opens Y') (V : Opens Y) (hV : (Opens.map j.base).obj V = W)
      (_ : (V : Set Y) ⊆ Set.range j.base), Function.Bijective ((baseChangeMap w F).val.app (op W)) := by
    rintro W V rfl hVr
    have h₁ := bijective_unitSections_of_isOpenImmersion j ((pushforward f).obj F) V hVr
    have h₂ := bijective_unitSections_of_isOpenImmersion j' F ((Opens.map f.base).obj V)
      ((Set.preimage_mono hVr).trans hr)
    have h₃ (s : ((pushforward f).obj F).val.obj (op V)) :
        (baseChangeMap w F).val.app (op ((Opens.map j.base).obj V)) (unitSections j ((pushforward f).obj F) V s) =
          (baseChangeAdjoint w F).val.app (op V) s :=
      congrArg (fun t ↦ t.val.app (op V) s) (unit_comp_pushforward_map_baseChangeMap w F)
    have h₄ : Function.Bijective ((baseChangeAdjoint w F).val.app (op V)) := by
      have e : ((baseChangeAdjoint w F).val.app (op V) : _ → _) =
          ((pullback j').obj F).val.presheaf.map (eqToHom (by
            change op ((Opens.map (j' ≫ f).base).obj V) = op ((Opens.map (f' ≫ j).base).obj V)
            rw [w])) ∘ unitSections j' F ((Opens.map f.base).obj V) :=
        funext fun s ↦ baseChangeAdjoint_val_app w F (op V) s
      rw [e]
      exact (ConcreteCategory.bijective_of_isIso _).comp h₂
    have h₅ : Function.Bijective ((baseChangeMap w F).val.app (op ((Opens.map j.base).obj V)) ∘
        unitSections j ((pushforward f).obj F) V) := by
      rw [show (baseChangeMap w F).val.app (op ((Opens.map j.base).obj V)) ∘
        unitSections j ((pushforward f).obj F) V = (baseChangeAdjoint w F).val.app (op V) from funext h₃]
      exact h₄
    exact (Function.Bijective.of_comp_iff _ h₁).mp h₅
  exact key W (imageOpens j W) (map_imageOpens j W) (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)

end AlgebraicGeometry.LocallyRingedSpace.Modules
