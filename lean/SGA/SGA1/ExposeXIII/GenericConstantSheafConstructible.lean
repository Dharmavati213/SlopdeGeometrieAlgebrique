/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstantSheafNagata
import SGA.SGA1.ExposeXIII.GenericConstantSheafGeneral
import StacksFrontier.AlgebraicGeometry.NagataNormalization.IntegralClosureBaseChange

/-!
# SGA 1, Exposé XIII, 3.1 1) a): the direct image is constructible

Let `S` be an irreducible scheme, `X` and `Y` of finite presentation over `S`, and `f : X ⟶ Y` an `S`-morphism.

* `genericCohomologicalPropernessStatement`: XIII 3.1 1) a), as SGA states it. Over a nonempty open subset `S'` of `S`, for every finite constant sheaf `F'` on `X'`,
  the direct image `f'_* F'` is constructible, and `(F', f')` is cohomologically proper relative to `S'` in dimension `≤ 0`.

How it works. SGA reduces to a base of finite type over `ℤ`. Then `Y` is noetherian and Nagata, and `f_* F` is constructible over all of `Y`, without shrinking `S`
(`isConstructibleSheaf_pushforward_of_constantValue`). Over the open subset where `F` is cohomologically proper, `f'_* F'` is the inverse image of `f_* F`, so it is
constructible too.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleBaseChangeMap IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Generically

/-- A property `P` of `S`-morphisms holds after every change of base to a nonempty open subset of `S`. -/
def GenericallyHolds (P : ∀ ⦃S Y X : Scheme.{u}⦄, (Y ⟶ S) → (X ⟶ Y) → Prop) {S X Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) : Prop :=
  ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), Set.range t ⊆ (W : Set S) →
    IsPullback g s' s t → IsPullback h f' f g → P s' f'

variable {P : ∀ ⦃S Y X : Scheme.{u}⦄, (Y ⟶ S) → (X ⟶ Y) → Prop} {S X Y S₀ X₀ Y₀ : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {s₀ : Y₀ ⟶ S₀} {f₀ : X₀ ⟶ Y₀}

/-- Over an open subscheme of the base. -/
theorem GenericallyHolds.of_isOpenImmersion (j : S₀ ⟶ S) [IsOpenImmersion j] {gY : Y₀ ⟶ Y} {gX : X₀ ⟶ X} (hY₀ : IsPullback gY s₀ s j)
    (hX₀ : IsPullback gX f₀ f gY) (H : GenericallyHolds P s₀ f₀) : GenericallyHolds P s f := by
  obtain ⟨W, ⟨w, hw⟩, H⟩ := H
  refine ⟨j ''ᵁ W, ⟨j w, w, hw, rfl⟩, fun S' Y' X' t s' g h f' ht hY hX ↦ ?_⟩
  let t₀ : S' ⟶ S₀ := IsOpenImmersion.lift j t (ht.trans (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩))
  have ht₀ : t₀ ≫ j = t := IsOpenImmersion.lift_fac _ _ _
  have ht₀W : Set.range t₀ ⊆ (W : Set S₀) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, hw, hwy⟩ := ht ⟨y, rfl⟩
    have h₂ : j (t₀ y) = j w := by
      rw [← Scheme.Hom.comp_apply, ht₀]
      exact hwy.symm
    rw [j.isOpenEmbedding.injective h₂]
    exact hw
  let g₀ : Y' ⟶ Y₀ := hY₀.lift g (s' ≫ t₀) (by rw [hY.w, Category.assoc, ht₀])
  have hg₀ : g₀ ≫ gY = g := hY₀.lift_fst _ _ _
  have hY₁ : IsPullback g₀ s' s₀ t₀ := by
    refine IsPullback.of_right (h₁₂ := gY) (h₂₂ := j) (v₁₃ := s) ?_ (hY₀.lift_snd _ _ _) hY₀
    rw [hg₀, ht₀]
    exact hY
  let h₀ : X' ⟶ X₀ := hX₀.lift h (f' ≫ g₀) (by rw [hX.w, Category.assoc, hg₀])
  have hX₁ : IsPullback h₀ f' f₀ g₀ := by
    refine IsPullback.of_right (h₁₂ := gX) (h₂₂ := gY) (v₁₃ := f) ?_ (hX₀.lift_snd _ _ _) hX₀
    rw [hX₀.lift_fst, hg₀]
    exact hX
  exact H t₀ s' g₀ h₀ f' ht₀W hY₁ hX₁

/-- After a dominant change of base. -/
theorem GenericallyHolds.of_dominant (c : S ⟶ S₀) [IsDominant c] {gY : Y ⟶ Y₀} {gX : X ⟶ X₀} (hY₀ : IsPullback gY s s₀ c)
    (hX₀ : IsPullback gX f f₀ gY) (H : GenericallyHolds P s₀ f₀) : GenericallyHolds P s f := by
  obtain ⟨W, hW, H⟩ := H
  obtain ⟨x, hx⟩ := c.denseRange.exists_mem_open W.isOpen hW
  refine ⟨c ⁻¹ᵁ W, ⟨x, hx⟩, fun S' Y' X' t s' g h f' ht hY hX ↦ ?_⟩
  refine H (t ≫ c) s' (g ≫ gY) (h ≫ gX) f' ?_ (hY.paste_horiz hY₀) (hX.paste_horiz hX₀)
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact ht ⟨y, rfl⟩

end Generically

/-- The finite constant sheaves on `X` are cohomologically proper for `f : X ⟶ Y` relative to `S` in dimension `≤ 0`, and their direct images are constructible. -/
def ConstConstructible ⦃S Y X : Scheme.{u}⦄ (s : Y ⟶ S) (f : X ⟶ Y) : Prop :=
  ∀ (E : Type u) [Finite E], ConstLEZero s f E ∧ ∀ (A : Sheaf X.smallEtaleTopology (Type u)) (_ : ConstantValue A E), IsConstructibleSheaf ((etalePushforward f).obj A)

section FiniteType

/-- Two sheaves with the same constant value are isomorphic. -/
lemma nonempty_iso_of_constantValue₂ {X : Scheme.{u}} {A B : Sheaf X.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E) (κ' : ConstantValue B E) :
    Nonempty (A ≅ B) := by
  obtain ⟨i⟩ := nonempty_iso_of_constantValue κ
  obtain ⟨i'⟩ := nonempty_iso_of_constantValue κ'
  exact ⟨i ≪≫ i'.symm⟩

/-- **XIII 3.1 1) a)** over a base of finite type over `ℤ`. -/
theorem genericallyHolds_constConstructible_of_finiteType {A₀ : Type u} [CommRing A₀] [Algebra.FiniteType ℤ A₀] [IrreducibleSpace (Spec (.of A₀))]
    {X Y : Scheme.{u}} (pY : Y ⟶ Spec (.of A₀)) [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    [QuasiCompact f] [QuasiSeparated f] : GenericallyHolds ConstConstructible pY f := by
  obtain ⟨W, hW, H⟩ := isGenericallyConstLEZero pY f
  refine ⟨W, hW, fun S' Y' X' t s' g h f' ht hY hX E _ ↦ ⟨H t s' g h f' ht hY hX E, fun A κ ↦ ?_⟩⟩
  -- the noetherian scheme over `W`
  have hN : IsNagataScheme (Spec (.of A₀)) := isNagataScheme_spec_of_isNagataRing A₀ (IsNagataRing.of_finiteType Int.isNagataRing)
  have hA₀ : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℤ A₀
  let Y₁ := pullback pY W.ι
  let s₁ : Y₁ ⟶ W := pullback.snd pY W.ι
  let X₁ := pullback f (pullback.fst pY W.ι)
  let f₁ : X₁ ⟶ Y₁ := pullback.snd f (pullback.fst pY W.ι)
  have hY₁ : IsPullback (pullback.fst pY W.ι) s₁ pY W.ι := IsPullback.of_hasPullback _ _
  have hX₁ : IsPullback (pullback.fst f (pullback.fst pY W.ι)) f₁ f (pullback.fst pY W.ι) := IsPullback.of_hasPullback _ _
  have hS₀n : IsLocallyNoetherian (Spec (.of A₀)) := inferInstance
  have hWn : IsLocallyNoetherian (W : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have hWc : CompactSpace (W : Scheme.{u}) := by
    have h₁ : TopologicalSpace.NoetherianSpace (Spec (.of A₀)) := inferInstance
    exact isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact _)
  have hY₁f : LocallyOfFiniteType s₁ := inferInstance
  have hY₁q : QuasiCompact s₁ := inferInstance
  have hY₁n : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian s₁
  have hY₁c : CompactSpace Y₁ := QuasiCompact.compactSpace_of_compactSpace s₁
  have hY₁N : IsNoetherian Y₁ := { toIsLocallyNoetherian := hY₁n, toCompactSpace := hY₁c }
  have hY₁N' : IsNagataScheme Y₁ := isNagataScheme_of_locallyOfFiniteType (s₁ ≫ W.ι) hN
  have hf₁f : LocallyOfFiniteType f₁ := inferInstance
  have hf₁q : QuasiCompact f₁ := inferInstance
  -- the constant sheaf on `X₁`
  let A₁ := (constantSheaf X₁.smallEtaleTopology (Type u)).obj E
  have κ₁ := (nonempty_constantValue_constantSheaf E X₁).some
  have hc₁ : IsConstructibleSheaf ((etalePushforward f₁).obj A₁) := isConstructibleSheaf_pushforward_of_constantValue f₁ hY₁N' κ₁
  -- the change of base to `S'`
  let t₁ : S' ⟶ W := IsOpenImmersion.lift W.ι t (by rwa [Scheme.Opens.range_ι])
  have ht₁ : t₁ ≫ W.ι = t := IsOpenImmersion.lift_fac _ _ _
  let g₁ : Y' ⟶ Y₁ := hY₁.lift g (s' ≫ t₁) (by rw [hY.w, Category.assoc, ht₁])
  have hg₁ : g₁ ≫ pullback.fst pY W.ι = g := hY₁.lift_fst _ _ _
  have hY₂ : IsPullback g₁ s' s₁ t₁ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst pY W.ι) (h₂₂ := W.ι) (v₁₃ := pY) ?_ (hY₁.lift_snd _ _ _) hY₁
    rw [hg₁, ht₁]
    exact hY
  let h₁ : X' ⟶ X₁ := hX₁.lift h (f' ≫ g₁) (by rw [hX.w, Category.assoc, hg₁])
  have hX₂ : IsPullback h₁ f' f₁ g₁ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f (pullback.fst pY W.ι)) (h₂₂ := pullback.fst pY W.ι) (v₁₃ := f) ?_ (hX₁.lift_snd _ _ _) hX₁
    rw [hX₁.lift_fst, hg₁]
    exact hX
  have H₁ : ConstLEZero s₁ f₁ E := H W.ι s₁ _ _ f₁ (by rw [Scheme.Opens.range_ι]) hY₁ hX₁ E
  have hiso : IsIso ((etaleBaseChangeMap hX₂.w).app A₁) := ((constLEZero_iff κ₁).1 H₁) t₁ s' g₁ h₁ f' hY₂ hX₂
  obtain ⟨i⟩ := nonempty_iso_of_constantValue₂ κ (constantValuePullback κ₁ h₁)
  exact (hc₁.etalePullback g₁).of_iso (asIso ((etaleBaseChangeMap hX₂.w).app A₁) ≪≫ (etalePushforward f').mapIso i.symm)

end FiniteType

section General

/-- A model of finite type over `ℤ`: an `A`-morphism of finite presentation comes from a morphism over a finitely generated subring of `A`. -/
theorem exists_finiteType_model {A : CommRingCat.{u}} {X Y : Scheme.{u}} (pY : Y ⟶ Spec A) [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY]
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    ∃ (A₀ : Subalgebra ℤ A) (_ : A₀.FG) (Y₀ X₀ : Scheme.{u}) (p₀ : Y₀ ⟶ Spec (.of A₀)) (f₀ : X₀ ⟶ Y₀) (gY : Y ⟶ Y₀) (gX : X ⟶ X₀),
      LocallyOfFinitePresentation p₀ ∧ QuasiCompact p₀ ∧ QuasiSeparated p₀ ∧ LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
      IsPullback gY pY p₀ (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) ∧ IsPullback gX f f₀ gY := by
  let E := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let c := Algebra.FGSubalgebra.specCone ℤ A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  let pY' : Y ⟶ c.pt := pY
  have hpY₁ : LocallyOfFinitePresentation pY' := ‹LocallyOfFinitePresentation pY›
  have hpY₂ : QuasiCompact pY' := ‹QuasiCompact pY›
  have hpY₃ : QuasiSeparated pY' := ‹QuasiSeparated pY›
  obtain ⟨j, Yj, qj, eY, _, _, _, hYj⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc pY'
  have := Scheme.compactSpace_baseChangeDiagram (E := E) qj
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) qj
  let C := Scheme.baseChangeConeOver hYj
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc hYj
  let f' : X ⟶ C.pt := f
  have hf₁ : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  have hf₂ : QuasiCompact f' := ‹QuasiCompact f›
  have hf₃ : QuasiSeparated f' := ‹QuasiSeparated f›
  obtain ⟨o, Xo, fo, eX, h₁, h₂, h₃, hXo⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hC f'
  let pD : (Scheme.baseChangeDiagramOver E qj).obj o ⟶ E.obj o.left := pullback.snd qj (E.map o.hom)
  have hD : IsPullback (C.π.app o) pY' pD (c.π.app o.left) := Scheme.isPullback_baseChangeCone hYj o
  have hpD₁ : LocallyOfFinitePresentation pD := MorphismProperty.pullback_snd _ _ ‹_›
  have hpD₂ : QuasiCompact pD := MorphismProperty.pullback_snd _ _ ‹_›
  have hpD₃ : QuasiSeparated pD := MorphismProperty.pullback_snd _ _ ‹_›
  exact ⟨o.left.unop.1, o.left.unop.2, _, Xo, pD, fo, C.π.app o, eX, hpD₁, hpD₂, hpD₃, h₁, h₂, h₃, hD, hXo⟩

/-- **XIII 3.1 1) a)** over an affine base. -/
theorem genericallyHolds_constConstructible_of_affine {A : CommRingCat.{u}} [IrreducibleSpace (Spec A)] {X Y : Scheme.{u}} (pY : Y ⟶ Spec A)
    [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    GenericallyHolds ConstConstructible pY f := by
  obtain ⟨A₀, hA₀, Y₀, X₀, p₀, f₀, gY, gX, _, _, _, _, _, _, hY, hX⟩ := exists_finiteType_model pY f
  have hft : Algebra.FiniteType ℤ A₀ := (Subalgebra.fg_iff_finiteType _).1 hA₀
  let c₀ : Spec A ⟶ Spec (.of A₀) := Spec.map (CommRingCat.ofHom A₀.val.toRingHom)
  have hc₀ : IsDominant c₀ := by
    refine ⟨?_⟩
    have h₁ : Function.Injective A₀.val.toRingHom := Subtype.val_injective
    have h₂ : DenseRange (PrimeSpectrum.comap A₀.val.toRingHom) :=
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
        rw [(RingHom.injective_iff_ker_eq_bot _).1 h₁]
        exact bot_le)
    exact h₂
  have hS₀ : IrreducibleSpace (Spec (.of A₀)) := by
    have h₁ : IsIrreducible (Set.univ : Set (Spec (.of A₀))) := by
      have h₂ : IsIrreducible (Set.range c₀) := by
        rw [← Set.image_univ]
        exact (irreducibleSpace_def _ |>.1 inferInstance).image _ c₀.continuous.continuousOn
      have h₃ := h₂.closure
      rwa [hc₀.denseRange.closure_range] at h₃
    exact (irreducibleSpace_def _).2 h₁
  exact GenericallyHolds.of_dominant c₀ hY hX (genericallyHolds_constConstructible_of_finiteType p₀ f₀)

variable {S X Y : Scheme.{u}} [IrreducibleSpace S] (pY : Y ⟶ S) [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y)
  [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f]

/-- **XIII 3.1 1) a)**: over every scheme over a nonempty open subset of `S`, the finite constant sheaves on `X` are cohomologically proper for `f` in dimension
`≤ 0`, and their direct images are constructible. -/
theorem genericallyHolds_constConstructible : GenericallyHolds ConstConstructible pY f := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint S)) isOpen_univ
  let j : Spec Γ(S, U) ⟶ S := hU.fromSpec
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hirr : IrreducibleSpace (Spec Γ(S, U)) := by
    have hne : Nonempty (Spec Γ(S, U)) := by
      have h₁ : genericPoint S ∈ Set.range j := by
        have h₂ : Set.range j = (U : Set S) := hU.range_fromSpec
        rw [h₂]
        exact hηU
      exact ⟨h₁.choose⟩
    exact j.isOpenEmbedding.irreducibleSpace
  have hY := IsPullback.of_hasPullback pY j
  have hX := IsPullback.of_hasPullback f (pullback.fst pY j)
  exact GenericallyHolds.of_isOpenImmersion j hY hX (genericallyHolds_constConstructible_of_affine (pullback.snd pY j) (pullback.snd f (pullback.fst pY j)))

end General

/-- **XIII 3.1 1) a)**, as SGA states it: let `S` be irreducible, `X` and `Y` of finite presentation over `S`, and `f : X ⟶ Y` an `S`-morphism. There is a nonempty
open subset `S'` of `S` such that, for every finite constant sheaf of sets `F'` on `X' = X ×_S S'`, the direct image `f'_* F'` is constructible and `(F', f')` is
cohomologically proper relative to `S'` in dimension `≤ 0`. -/
theorem genericCohomologicalPropernessStatement : GenericCohomologicalPropernessStatement.{u} := by
  intro S X Y _ pX pY _ _ _ _ _ _ f hf
  have h₁ : LocallyOfFinitePresentation (f ≫ pY) := hf ▸ inferInstance
  have h₂ : QuasiCompact (f ≫ pY) := hf ▸ inferInstance
  have h₃ : QuasiSeparated (f ≫ pY) := hf ▸ inferInstance
  have hfp : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.of_comp f pY
  have hfs : QuasiSeparated f := QuasiSeparated.of_comp f pY
  have hfq : QuasiCompact f := QuasiCompact.of_comp f pY
  obtain ⟨W, hW, H⟩ := genericallyHolds_constConstructible pY f
  refine ⟨W, hW, fun E _ ↦ ?_⟩
  have hX : IsPullback (pullback.fst pX W.ι) (pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp)) f (pullback.fst pY W.ι) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd pY W.ι) (v₂₂ := pY) (h₃₁ := W.ι) ?_ (by simp) (IsPullback.of_hasPullback pY W.ι)
    have h₁ : pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp) ≫ pullback.snd pY W.ι = pullback.snd pX W.ι := by simp
    rw [h₁, hf]
    exact IsPullback.of_hasPullback pX W.ι
  obtain ⟨H₁, H₂⟩ := H W.ι _ _ _ _ (by rw [Scheme.Opens.range_ι]) (IsPullback.of_hasPullback pY W.ι) hX E
  exact ⟨H₂ _ (nonempty_constantValue_constantSheaf E _).some, constLEZero_iff_constantSheaf.1 H₁⟩

end SGA.SGA1.ExposeXIII
