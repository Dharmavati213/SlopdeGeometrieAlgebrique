/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Action.Basic
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibreProper
import SGA.SGA1.ExposeX.TameLiftingFiniteLevel
import SGA.SGA1.ExposeX.TameLiftingNormalization

/-!
# SGA 1, Exposé X, 3.7: which principal coverings of the geometric generic fibre extend

Let `V` be a complete discrete valuation ring with fraction field `K`, and `X` a proper scheme over
`V` with geometrically connected fibres. SGA 1 X.3.7 says when a principal covering of `X_{K_s}`
comes from a principal covering of `X`: it is defined over some `X_{K'}`, `K'` a finite extension of
`K`, and the condition is that over a larger finite extension `K''` it extends to a principal
covering of `X_{V''}`, `V''` the normalization of `V` in `K''`.

* `isEquivalence_pullback_baseChange_of_isProper`: `X_{V''} ⟶ X` induces an equivalence of the
  categories of étale coverings (IX.1.10 and IX.4.10). The versions of `TameLiftingBaseChange` ask
  `X` to be normal.
* `exists_finiteSubext_fEt_hom`: a morphism between the inverse images on `X_{K_s}` of two étale
  coverings of `X_{K'}` is defined over a finite extension of `K'` (EGA IV 8.8.2).
* `IsPrincipalAction`: principal coverings, as objects of mathlib's category `Action (FEt S) G`.
* `nonempty_iso_principalCovering_iff`: X.3.7.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory IsLocalRing
open SGA.SGA1.ExposeV (FiniteSubext)

namespace SGA.SGA1.ExposeX

/-! ### Change of the complete base -/

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `π₁(X_{V'}) ≅ π₁(X_V)` of the paragraph before X.3.7: let `R → R'` be a local
homomorphism of henselian local rings whose residue field extension `k → k'` is finite and purely
inseparable, and `f : X ⟶ Spec R` proper with geometrically connected fibres. Then base change along
`X ×_R R' ⟶ X` is an equivalence of the categories of étale coverings. (SGA: `R` and `R'` are
complete discrete valuation rings with the same algebraically closed residue field, and `X` is
moreover separable over `R`, or simple over `R`.) -/
theorem isEquivalence_pullback_baseChange_of_isProper (R R' : Type u) [CommRing R]
    [HenselianLocalRing R] [CommRing R'] [HenselianLocalRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] [Module.Finite (ResidueField R) (ResidueField R')]
    [IsPurelyInseparable (ResidueField R) (ResidueField R')] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [GeometricallyConnected f] :
    (FEt.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))).IsEquivalence
    := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let f' := pullback.snd f φ
  have : IsProper f' := MorphismProperty.pullback_snd _ _ inferInstance
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
  let ρ' := Spec.map (CommRingCat.ofHom (algebraMap R' (ResidueField R')))
  let σ := Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) (ResidueField R')))
  have hres : ρ' ≫ φ = σ ≫ ρ := by
    simp only [ρ', φ, σ, ρ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  -- the closed fibres and the map `g₀ : X'₀ ⟶ X₀`
  have t : IsPullback (pullback.fst f ρ) (pullback.snd f ρ) f ρ := IsPullback.of_hasPullback f ρ
  have s : IsPullback (pullback.fst f' ρ' ≫ pullback.fst f φ) (pullback.snd f' ρ') f (σ ≫ ρ) := by
    rw [← hres]
    exact (IsPullback.of_hasPullback f' ρ').paste_horiz (IsPullback.of_hasPullback f φ)
  have sq := IsPullback.of_right' s t
  set g₀ := t.lift (pullback.fst f' ρ' ≫ pullback.fst f φ) (pullback.snd f' ρ' ≫ σ)
    (by rw [s.w, Category.assoc])
  have h : pullback.fst f' ρ' ≫ pullback.fst f φ = g₀ ≫ pullback.fst f ρ := (t.lift_fst _ _ _).symm
  -- base change along the closed fibres
  have : (FEt.pullback (pullback.fst f ρ)).IsEquivalence :=
    ExposeIX.isEquivalence_pullback_closedFibre_of_henselianLocalRing R X f
  have : (FEt.pullback (pullback.fst f' ρ')).IsEquivalence :=
    ExposeIX.isEquivalence_pullback_closedFibre_of_henselianLocalRing R' _ f'
  -- `X'₀ ⟶ X₀` is a universal homeomorphism
  have : IsFinite σ := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : UniversallyInjective σ :=
    ExposeIX.universallyInjective_specMap_of_isPurelyInseparable (ResidueField R) (ResidueField R')
  have : Surjective σ := ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : LocallyOfFinitePresentation σ := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    have : Algebra.FinitePresentation (ResidueField R) (ResidueField R') :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  have : IsFinite g₀ := MorphismProperty.of_isPullback sq.flip ‹_›
  have : UniversallyInjective g₀ := MorphismProperty.of_isPullback sq.flip ‹_›
  have : Surjective g₀ := MorphismProperty.of_isPullback sq.flip ‹_›
  have : LocallyOfFinitePresentation g₀ := MorphismProperty.of_isPullback sq.flip ‹_›
  have : ConnectedSpace ↥(pullback f ρ) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) ρ _ _ t
  have : (FEt.pullback g₀).IsEquivalence :=
    isEquivalence_pullback_of_isFinite_of_universallyInjective g₀
  have : (FEt.pullback (pullback.fst f' ρ' ≫ pullback.fst f φ)).IsEquivalence := by
    rw [h]; exact ExposeV.FEt.isEquivalence_pullback_comp g₀ (pullback.fst f ρ)
  exact FEt.isEquivalence_pullback_right_of_comp (pullback.fst f' ρ') (pullback.fst f φ)

/-! ### Morphisms of étale coverings over an algebraic extension -/

/-- The isomorphism `q^* m^* ≅ m'^*` for `q ≫ m = m'`. -/
noncomputable def FEt.pullbackTriangle {S T U : Scheme.{u}} (q : S ⟶ T) (m : T ⟶ U) (m' : S ⟶ U)
    (h : q ≫ m = m') : FEt.pullback m ⋙ FEt.pullback q ≅ FEt.pullback m' :=
  (MorphismProperty.Over.pullbackComp q m).symm ≪≫ MorphismProperty.Over.pullbackCongr h

@[reassoc]
lemma FEt.pullbackTriangle_hom_app_left_fst {S T U : Scheme.{u}} (q : S ⟶ T) (m : T ⟶ U)
    (m' : S ⟶ U) (h : q ≫ m = m') (Y : FEt U) :
    ((FEt.pullbackTriangle q m m' h).hom.app Y).left ≫ pullback.fst Y.hom m' =
      pullback.fst (pullback.snd Y.hom m) q ≫ pullback.fst Y.hom m := by
  have h₁ : ((MorphismProperty.Over.pullbackComp q m).inv.app Y).left ≫
      pullback.fst Y.hom (q ≫ m) =
        pullback.fst (pullback.snd Y.hom m) q ≫ pullback.fst Y.hom m := by
    rw [← MorphismProperty.Over.pullbackComp_left_fst_fst, ← Category.assoc]
    erw [← MorphismProperty.Comma.comp_left]
    rw [Iso.inv_hom_id_app]
    erw [Category.id_comp]
  rw [← h₁]
  have h₂ := MorphismProperty.Over.pullbackCongr_hom_app_left_fst
    (P := ExposeV.finiteEtaleHom) (A := Y) h
  exact (Category.assoc _ _ _).trans (congrArg
    (((MorphismProperty.Over.pullbackComp q m).inv.app Y).left ≫ ·) h₂)

section Limit

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
  {S : Scheme.{u}} (h : S ⟶ Spec (.of k)) [CompactSpace S] [QuasiSeparatedSpace S]

set_option backward.isDefEq.respectTransparency false in
/-- EGA IV 8.8.2 for étale coverings: let `E/k` be an algebraic extension, `S` a quasi-compact and
quasi-separated scheme over `k`, and `Y`, `Y'` étale coverings of `S`. Every morphism `Y_E ⟶ Y'_E`
over `S_E` comes from a morphism `Y_L ⟶ Y'_L` over `S_L`, for some finite subextension `L` of
`E/k`. Here `S_E` and `S_L` are any schemes that are base changes of `S`. -/
theorem exists_finiteSubext_fEt_hom {SE : Scheme.{u}} {mE : SE ⟶ S} {hE : SE ⟶ Spec (.of E)}
    (sqE : IsPullback mE hE h (Spec.map (CommRingCat.ofHom (algebraMap k E)))) (Y Y' : FEt S)
    (φ : (FEt.pullback mE).obj Y ⟶ (FEt.pullback mE).obj Y') :
    ∃ L : FiniteSubext k E, ∀ {SL : Scheme.{u}} {mL : SL ⟶ S} {hL : SL ⟶ Spec (.of L.1)}
      (_ : IsPullback mL hL h (ExposeV.specFiniteSubextι k E L)) (q : SE ⟶ SL)
      (hq : q ≫ mL = mE) (_ : q ≫ hL = hE ≫ Spec.map (CommRingCat.ofHom (algebraMap L.1 E))),
      ∃ ψ : (FEt.pullback mL).obj Y ⟶ (FEt.pullback mL).obj Y',
        (FEt.pullback q).map ψ ≫ (FEt.pullbackTriangle q mL mE hq).hom.app Y' =
          (FEt.pullbackTriangle q mL mE hq).hom.app Y ≫ φ := by
  have : IsFinite Y.hom := Y.prop.1
  have : IsFinite Y'.hom := Y'.prop.1
  have : Etale Y'.hom := Y'.prop.2
  have : CompactSpace ↥Y.left := QuasiCompact.compactSpace_of_compactSpace (Y := S) Y.hom
  have : QuasiSeparatedSpace ↥Y.left := quasiSeparatedSpace_of_quasiSeparated (Y := S) Y.hom
  -- `Y_E` as a base change of `Y`
  let g : Y.left ⟶ Spec (.of k) := Y.hom ≫ h
  have hY : IsPullback (pullback.fst Y.hom mE) (pullback.snd Y.hom mE ≫ hE) g
      (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    ((IsPullback.of_hasPullback Y.hom mE).flip.paste_horiz sqE.flip).flip
  let a : pullback g (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⟶ Y'.left :=
    hY.isoPullback.inv ≫ φ.left ≫ pullback.fst Y'.hom mE
  obtain ⟨L, b, hb, hb'⟩ := ExposeV.exists_finiteSubext_hom g Y'.hom Y.hom a (by
    have h₁ := MorphismProperty.Over.w φ
    change φ.left ≫ pullback.snd Y'.hom mE = pullback.snd Y.hom mE at h₁
    simp only [a, Category.assoc]
    rw [pullback.condition, reassoc_of% h₁, ← pullback.condition, ← Category.assoc,
      IsPullback.isoPullback_inv_fst])
  refine ⟨L, fun {SL mL hL} sqL q hq hq' ↦ ?_⟩
  have hYL : IsPullback (pullback.fst Y.hom mL) (pullback.snd Y.hom mL ≫ hL) g
      (ExposeV.specFiniteSubextι k E L) :=
    ((IsPullback.of_hasPullback Y.hom mL).flip.paste_horiz sqL.flip).flip
  let bL : pullback Y.hom mL ⟶ Y'.left := hYL.isoPullback.hom ≫ b
  have hbL : bL ≫ Y'.hom = pullback.snd Y.hom mL ≫ mL := by
    simp only [bL, Category.assoc]
    rw [hb', ← Category.assoc, IsPullback.isoPullback_hom_fst, pullback.condition]
  let ψ : (FEt.pullback mL).obj Y ⟶ (FEt.pullback mL).obj Y' :=
    MorphismProperty.Over.homMk (pullback.lift bL (pullback.snd Y.hom mL) hbL)
      (pullback.lift_snd _ _ _)
  refine ⟨ψ, ?_⟩
  ext : 1
  -- the projection `Y_E ⟶ Y_L`
  have key : ((FEt.pullbackTriangle q mL mE hq).hom.app Y).left ≫ hY.isoPullback.hom ≫
      (ExposeV.baseChangeCone g).π.app (Opposite.op L) =
        pullback.fst (pullback.snd Y.hom mL) q ≫ hYL.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      erw [pullback.lift_fst]
      rw [Category.comp_id, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst,
        FEt.pullbackTriangle_hom_app_left_fst]
    · simp only [Category.assoc]
      erw [pullback.lift_snd]
      rw [IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd_assoc]
      have h₁ := MorphismProperty.Over.w ((FEt.pullbackTriangle q mL mE hq).hom.app Y)
      change _ ≫ pullback.snd Y.hom mE = pullback.snd (pullback.snd Y.hom mL) q at h₁
      rw [Category.assoc, reassoc_of% h₁]
      have h₂ : pullback.fst (pullback.snd Y.hom mL) q ≫ pullback.snd Y.hom mL =
        pullback.snd (pullback.snd Y.hom mL) q ≫ q := pullback.condition
      rw [reassoc_of% h₂, hq']
      rfl
  have hL₁ : ((FEt.pullback q).map ψ ≫ (FEt.pullbackTriangle q mL mE hq).hom.app Y').left =
      ((FEt.pullback q).map ψ).left ≫ ((FEt.pullbackTriangle q mL mE hq).hom.app Y').left := rfl
  have hL₂ : ((FEt.pullbackTriangle q mL mE hq).hom.app Y ≫ φ).left =
      ((FEt.pullbackTriangle q mL mE hq).hom.app Y).left ≫ φ.left := rfl
  have hfst : ((FEt.pullback q).map ψ).left ≫ pullback.fst (pullback.snd Y'.hom mL) q =
      pullback.fst (pullback.snd Y.hom mL) q ≫ ψ.left := by
    simp only [MorphismProperty.Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  rw [hL₁, hL₂]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, FEt.pullbackTriangle_hom_app_left_fst, reassoc_of% hfst]
    have h₂ : ψ.left ≫ pullback.fst Y'.hom mL = bL := pullback.lift_fst _ _ _
    rw [h₂]
    change _ ≫ hYL.isoPullback.hom ≫ b = _
    rw [← reassoc_of% key]
    erw [hb]
    simp only [a, Iso.hom_inv_id_assoc]
  · have h₁ := MorphismProperty.Over.w ((FEt.pullback q).map ψ ≫
      (FEt.pullbackTriangle q mL mE hq).hom.app Y')
    have h₂ := MorphismProperty.Over.w ((FEt.pullbackTriangle q mL mE hq).hom.app Y ≫ φ)
    rw [hL₁] at h₁
    rw [hL₂] at h₂
    exact h₁.trans h₂.symm

end Limit

/-! ### Principal coverings -/

section Principal

variable {S : Scheme.{u}} {G : Type*} [Group G]

/-- V.2.7, V.5.11: an étale covering `Z` of `S` on which the group `G` acts is a principal covering
with group `G` if `G` acts simply transitively on its geometric fibres, which are not empty. (`Z` is
an object of mathlib's `Action (FEt S) G`, so `G` acts on the left; SGA's right action is
`z · g = g⁻¹ z`.) -/
def IsPrincipalAction (Z : Action (FEt S) G) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ S),
    Nonempty ((ExposeV.FEt.fiber Ω a).obj Z.V) ∧
      ∀ x y : (ExposeV.FEt.fiber Ω a).obj Z.V, ∃! g : G, (ExposeV.FEt.fiber Ω a).map (Z.ρ g) x = y

/-- The condition of `IsPrincipalAction` at one geometric point depends on the fibre functor only up
to isomorphism. -/
theorem existsUnique_map_ρ_iff_of_iso {C : Type*} [Category* C] {F F' : C ⥤ FintypeCat.{u}}
    (e : F ≅ F') (Z : Action C G) :
    (Nonempty (F.obj Z.V) ∧ ∀ x y : F.obj Z.V, ∃! g : G, F.map (Z.ρ g) x = y) ↔
      (Nonempty (F'.obj Z.V) ∧ ∀ x y : F'.obj Z.V, ∃! g : G, F'.map (Z.ρ g) x = y) := by
  let ε : F.obj Z.V ≃ F'.obj Z.V := FintypeCat.equivEquivIso.symm (e.app Z.V)
  have hε (g : G) (x : F.obj Z.V) : ε (F.map (Z.ρ g) x) = F'.map (Z.ρ g) (ε x) :=
    ConcreteCategory.congr_hom (e.hom.naturality (Z.ρ g)) x
  refine and_congr (Equiv.nonempty_congr ε) ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨g, hg, hu⟩ := h (ε.symm x) (ε.symm y)
    refine ⟨g, ?_, fun g' hg' ↦ hu g' ?_⟩
    · have := hε g (ε.symm x)
      rw [hg, ε.apply_symm_apply, ε.apply_symm_apply] at this
      exact this.symm
    · apply ε.injective
      rw [hε, ε.apply_symm_apply, ε.apply_symm_apply]
      exact hg'
  · obtain ⟨g, hg, hu⟩ := h (ε x) (ε y)
    refine ⟨g, ε.injective ((hε _ _).trans hg), fun g' hg' ↦ hu g' ?_⟩
    simp only [← hg', hε]

/-- V.2.7: the inverse image of a principal covering is a principal covering. -/
theorem IsPrincipalAction.pullback {Z : Action (FEt S) G} (hZ : IsPrincipalAction Z)
    {T : Scheme.{u}} (f : T ⟶ S) : IsPrincipalAction (((FEt.pullback f).mapAction G).obj Z) := by
  intro Ω _ _ a
  exact (existsUnique_map_ρ_iff_of_iso (ExposeV.FEt.pullbackFiberIso Ω f a) Z).mpr (hZ Ω (a ≫ f))

/-- Over a connected base, being a principal covering can be checked on one geometric fibre, so it
can be checked after base change to any non-empty scheme. -/
theorem IsPrincipalAction.of_pullback [ConnectedSpace S] {T : Scheme.{u}} [Nonempty T] (f : T ⟶ S)
    {Z : Action (FEt S) G} (hZ : IsPrincipalAction (((FEt.pullback f).mapAction G).obj Z)) :
    IsPrincipalAction Z := by
  intro Ω _ _ a
  obtain ⟨t⟩ : Nonempty T := inferInstance
  let b := ExposeV.geometricPointAt T t
  obtain ⟨γ⟩ := ExposeV.etalePaths.nonempty _ Ω (b ≫ f) a
  exact (existsUnique_map_ρ_iff_of_iso γ Z).mp ((existsUnique_map_ρ_iff_of_iso
    (ExposeV.FEt.pullbackFiberIso _ f b) Z).mp (hZ _ b))

/-- A `G`-covering isomorphic to a principal covering is principal. -/
theorem IsPrincipalAction.of_iso {Z Z' : Action (FEt S) G} (hZ : IsPrincipalAction Z)
    (e : Z ≅ Z') : IsPrincipalAction Z' := by
  intro Ω _ _ a
  obtain ⟨h₁, h₂⟩ := hZ Ω a
  let F := ExposeV.FEt.fiber Ω a
  let ε : F.obj Z.V ≃ F.obj Z'.V :=
    FintypeCat.equivEquivIso.symm (F.mapIso ((Action.forget _ _).mapIso e))
  have hε (g : G) (x : F.obj Z.V) : ε (F.map (Z.ρ g) x) = F.map (Z'.ρ g) (ε x) := by
    change F.map e.hom.hom (F.map (Z.ρ g) x) = F.map (Z'.ρ g) (F.map e.hom.hom x)
    rw [← FintypeCat.comp_apply, ← FintypeCat.comp_apply, ← F.map_comp, ← F.map_comp, e.hom.comm]
  refine ⟨h₁.map ε, fun x y ↦ ?_⟩
  obtain ⟨g, hg, hu⟩ := h₂ (ε.symm x) (ε.symm y)
  refine ⟨g, ?_, fun g' hg' ↦ hu g' ?_⟩
  · have := hε g (ε.symm x)
    rw [hg, ε.apply_symm_apply, ε.apply_symm_apply] at this
    exact this.symm
  · apply ε.injective
    rw [hε, ε.apply_symm_apply, ε.apply_symm_apply]
    exact hg'

/-- The inverse images of a `G`-covering along two equal composites are isomorphic. -/
noncomputable def mapActionPullbackTriangle (G : Type*) [Group G] {S T U : Scheme.{u}} (q : S ⟶ T)
    (m : T ⟶ U) (m' : S ⟶ U) (h : q ≫ m = m') (Z : Action (FEt U) G) :
    ((FEt.pullback q).mapAction G).obj (((FEt.pullback m).mapAction G).obj Z) ≅
      ((FEt.pullback m').mapAction G).obj Z :=
  (Functor.mapActionCongr G (FEt.pullbackTriangle q m m' h)).app Z

/-- If `q` is faithful and reflects isomorphisms, and the underlying morphism of an isomorphism
between the images under `H ⋙ q ≅ H'` of two objects with an action of `G` comes from a morphism `ψ`
between the images under `H`, then `ψ` is an equivariant isomorphism. -/
theorem nonempty_iso_action_of_triangle {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {H : C ⥤ D} {q : D ⥤ E} {H' : C ⥤ E} [q.Faithful] [q.ReflectsIsomorphisms] (τ : H ⋙ q ≅ H')
    (Y Y' : Action C G) (φ : (H'.mapAction G).obj Y ≅ (H'.mapAction G).obj Y')
    (ψ : H.obj Y.V ⟶ H.obj Y'.V) (hψ : q.map ψ ≫ τ.hom.app Y'.V = τ.hom.app Y.V ≫ φ.hom.hom) :
    Nonempty ((H.mapAction G).obj Y ≅ (H.mapAction G).obj Y') := by
  let φ₀ : H'.obj Y.V ≅ H'.obj Y'.V := (Action.forget _ _).mapIso φ
  have hφ₀ (g : G) : H'.map (Y.ρ g) ≫ φ₀.hom = φ₀.hom ≫ H'.map (Y'.ρ g) := φ.hom.comm g
  replace hψ : q.map ψ = τ.hom.app Y.V ≫ φ₀.hom ≫ τ.inv.app Y'.V := by
    have : q.map ψ ≫ τ.hom.app Y'.V = τ.hom.app Y.V ≫ φ₀.hom := hψ
    rw [← reassoc_of% this, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have : IsIso (q.map ψ) := by
    rw [hψ]
    infer_instance
  have : IsIso ψ := isIso_of_reflects_iso ψ q
  refine ⟨Action.mkIso (asIso ψ : H.obj Y.V ≅ H.obj Y'.V) fun g ↦ ?_⟩
  change H.map (Y.ρ g) ≫ ψ = ψ ≫ H.map (Y'.ρ g)
  apply q.map_injective
  have n₁ : q.map (H.map (Y.ρ g)) ≫ τ.hom.app Y.V = τ.hom.app Y.V ≫ H'.map (Y.ρ g) :=
    τ.hom.naturality (Y.ρ g)
  have n₂ : H'.map (Y'.ρ g) ≫ τ.inv.app Y'.V = τ.inv.app Y'.V ≫ q.map (H.map (Y'.ρ g)) :=
    τ.inv.naturality (Y'.ρ g)
  rw [q.map_comp, q.map_comp, hψ, Category.assoc, Category.assoc, ← n₂, reassoc_of% n₁,
    reassoc_of% (hφ₀ g)]

/-- `exists_finiteSubext_fEt_hom` for isomorphisms of `G`-coverings. -/
theorem exists_finiteSubext_iso_action {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]
    [Algebra.IsAlgebraic k E] {S : Scheme.{u}} (h : S ⟶ Spec (.of k)) [CompactSpace S]
    [QuasiSeparatedSpace S] {SE : Scheme.{u}} [Nonempty SE] {mE : SE ⟶ S} {hE : SE ⟶ Spec (.of E)}
    (sqE : IsPullback mE hE h (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    {G : Type*} [Group G] (Y Y' : Action (FEt S) G)
    (φ : ((FEt.pullback mE).mapAction G).obj Y ≅ ((FEt.pullback mE).mapAction G).obj Y') :
    ∃ L : FiniteSubext k E, ∀ {SL : Scheme.{u}} [ConnectedSpace SL] {mL : SL ⟶ S}
      {hL : SL ⟶ Spec (.of L.1)} (_ : IsPullback mL hL h (ExposeV.specFiniteSubextι k E L))
      (q : SE ⟶ SL) (_ : q ≫ mL = mE)
      (_ : q ≫ hL = hE ≫ Spec.map (CommRingCat.ofHom (algebraMap L.1 E))),
      Nonempty (((FEt.pullback mL).mapAction G).obj Y ≅
        ((FEt.pullback mL).mapAction G).obj Y') := by
  obtain ⟨L, hL⟩ := exists_finiteSubext_fEt_hom h sqE Y.V Y'.V φ.hom.hom
  refine ⟨L, fun {SL _ mL hL'} sqL q hq hq' ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hL sqL q hq hq'
  -- base change from `S_L` to `S_E` is faithful and reflects isomorphisms
  obtain ⟨t⟩ : Nonempty SE := inferInstance
  let b := ExposeV.geometricPointAt SE t
  let F' := ExposeV.FEt.fiber _ (b ≫ q)
  have eF : FEt.pullback q ⋙ ExposeV.FEt.fiber _ b ≅ F' := ExposeV.FEt.pullbackFiberIso _ q b
  have : FiberFunctor (FEt.pullback q ⋙ ExposeV.FEt.fiber _ b) :=
    ExposeV.fiberFunctor_of_iso eF.symm
  have : (FEt.pullback q).Faithful :=
    ExposeIX.faithful_of_fiberFunctor (FEt.pullback q) (ExposeV.FEt.fiber _ b)
  have : (FEt.pullback q).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp (FEt.pullback q) (ExposeV.FEt.fiber _ b)
  exact nonempty_iso_action_of_triangle (FEt.pullbackTriangle q mL mE hq) Y Y' φ ψ hψ

end Principal

/-! ### X.3.7 -/

section Lemma

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [IsSepClosed (ResidueField R)]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  (K' : Type u) [Field K'] [Algebra K K'] [Algebra R K'] [IsScalarTower R K K']
  [FiniteDimensional K K']
  (Ks : Type u) [Field Ks] [Algebra K Ks] [Algebra K' Ks] [Algebra R Ks] [IsScalarTower K K' Ks]
  [IsScalarTower R K' Ks] [Algebra.IsSeparable K Ks]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [GeometricallyConnected f]
  (G : Type*) [Group G]

/-- The scheme `X_A = X ×_R A`, for an `R`-algebra `A`. -/
local notation "X[" A "]" => pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The projection `X_B ⟶ X_A`, for `R`-algebras `A → B`. -/
local notation "pr[" A ", " B "]" => pullbackMapOfIsScalarTower R f A B

/-- The projection `X_A ⟶ X`, for an `R`-algebra `A`. -/
local notation "prX[" A "]" => pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R A)))

omit [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [IsSepClosed (ResidueField R)] [IsProper f] [GeometricallyConnected f] in
/-- `X_B` is the base change of `X_A`. -/
theorem isPullback_pullbackMapOfIsScalarTower (A B : Type u) [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    IsPullback pr[A, B] (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  refine IsPullback.of_right (h₁₂ := prX[A]) (v₁₃ := f)
    (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap R A))) ?_
    (pullbackMapOfIsScalarTower_snd R f A B) (IsPullback.of_hasPullback _ _)
  rw [pullbackMapOfIsScalarTower_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]
  exact IsPullback.of_hasPullback _ _

include K in
set_option backward.isDefEq.respectTransparency false in
/-- X.3.7: let `R` be a complete discrete valuation ring with separably closed residue field, `K`
its fraction field, `Ks` a separable algebraic extension of `K` (SGA: the separable closure), `K'` a
finite subextension, `f : X ⟶ Spec R` proper with geometrically connected fibres, and `Z'` a
covering of `X_{K'}` on which the group `G` acts (SGA: a connected principal covering). Then
`Z'_{Ks}` is isomorphic to the inverse image of a principal covering `Z` of `X` if and only if there
is a finite extension `K''` of `K'` in `Ks` such that `Z'_{K''}` is isomorphic to the inverse image of a principal covering of `X_{V''}`, `V''` the
normalization of `R` in `K''`.

More general than SGA, which asks the residue field to be algebraically closed and `f` to be
separable. Isomorphisms are those of `G`-coverings. -/
theorem nonempty_iso_principalCovering_iff (Z' : Action (FEt X[K']) G) :
    (∃ Z : Action (FEt X) G, IsPrincipalAction Z ∧
        Nonempty (((FEt.pullback pr[K', Ks]).mapAction G).obj Z' ≅
          ((FEt.pullback prX[Ks]).mapAction G).obj Z)) ↔
      ∃ (K'' : IntermediateField K' Ks) (_ : FiniteDimensional K' K'')
        (E : Action (FEt X[integralClosure R K'']) G), IsPrincipalAction E ∧
          Nonempty (((FEt.pullback pr[K', K'']).mapAction G).obj Z' ≅
            ((FEt.pullback pr[integralClosure R K'', K'']).mapAction G).obj E) := by
  have : Algebra.IsSeparable K' Ks := Algebra.isSeparable_tower_top_of_isSeparable K K' Ks
  have : Algebra.IsAlgebraic K' Ks := Algebra.IsSeparable.isAlgebraic K' Ks
  have : HenselianLocalRing R := ExposeIX.henselianLocalRing_of_isAdicComplete R
  have hconn (L : Type u) [Field L] [Algebra R L] : ConnectedSpace ↥(X[L]) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) _ _ _
      (IsPullback.of_hasPullback _ _)
  have hne : Nonempty ↥(X[Ks]) := (hconn Ks).toNonempty
  have hfst (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
      [IsScalarTower R A B] : pr[A, B] ≫ prX[A] = prX[B] := pullbackMapOfIsScalarTower_fst R f A B
  constructor
  · rintro ⟨Z, hZ, ⟨φ⟩⟩
    let h : X[K'] ⟶ Spec (.of K') := pullback.snd _ _
    have : IsProper h := MorphismProperty.pullback_snd _ _ inferInstance
    have : CompactSpace ↥(X[K']) := QuasiCompact.compactSpace_of_compactSpace h
    have : QuasiSeparatedSpace ↥(X[K']) := quasiSeparatedSpace_of_quasiSeparated h
    let Y := ((FEt.pullback prX[K']).mapAction G).obj Z
    let φ' : ((FEt.pullback pr[K', Ks]).mapAction G).obj Z' ≅
        ((FEt.pullback pr[K', Ks]).mapAction G).obj Y :=
      φ ≪≫ (mapActionPullbackTriangle G _ _ _ (hfst K' Ks) Z).symm
    have := hconn Ks
    obtain ⟨L, hL⟩ := exists_finiteSubext_iso_action h
      (isPullback_pullbackMapOfIsScalarTower R f K' Ks) Z' Y φ'
    have := L.2
    have := hconn L.1
    have : IsScalarTower R L.1 Ks := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Nonempty (((FEt.pullback pr[K', L.1]).mapAction G).obj Z' ≅
        ((FEt.pullback pr[K', L.1]).mapAction G).obj Y) := by
      refine hL (isPullback_pullbackMapOfIsScalarTower R f K' L.1) (pr[L.1, Ks]) ?_ ?_
      · apply pullback.hom_ext
        · rw [Category.assoc, hfst, hfst, hfst]
        · rw [Category.assoc, pullbackMapOfIsScalarTower_snd, pullbackMapOfIsScalarTower_snd,
            pullbackMapOfIsScalarTower_snd_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          rfl
      · exact pullbackMapOfIsScalarTower_snd R f L.1 Ks
    obtain ⟨χ⟩ := this
    exact ⟨L.1, L.2, ((FEt.pullback prX[integralClosure R L.1]).mapAction G).obj Z, hZ.pullback _,
      ⟨χ ≪≫ mapActionPullbackTriangle G _ _ _ (hfst K' L.1) Z ≪≫
        (mapActionPullbackTriangle G _ _ _ (hfst (integralClosure R L.1) L.1) Z).symm⟩⟩
  · rintro ⟨K'', hK'', E, hE, ⟨φ⟩⟩
    have : FiniteDimensional K K'' := FiniteDimensional.trans K K' K''
    have : IsScalarTower K K'' Ks := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower R K'' Ks := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsSeparable K K'' := Algebra.isSeparable_tower_bot_of_isSeparable K K'' Ks
    have : IsScalarTower R K K'' := IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R K' K'', IsScalarTower.algebraMap_apply R K K',
        ← IsScalarTower.algebraMap_apply K K' K'']
    let V := integralClosure R K''
    have : IsDiscreteValuationRing V := isDiscreteValuationRing_integralClosure R K K''
    have : IsLocalHom (algebraMap R V) := isLocalHom_integralClosure R K K''
    have : IsAdicComplete (maximalIdeal V) V := isAdicComplete_integralClosure R K K''
    have : Module.Finite (ResidueField R) (ResidueField V) :=
      finite_residueField_integralClosure R K K''
    have : IsPurelyInseparable (ResidueField R) (ResidueField V) :=
      isPurelyInseparable_residueField_integralClosure R K K''
    have : HenselianLocalRing V := ExposeIX.henselianLocalRing_of_isAdicComplete V
    have : (FEt.pullback prX[V]).IsEquivalence :=
      isEquivalence_pullback_baseChange_of_isProper R V f
    have : ((FEt.pullback prX[V]).mapAction G).IsEquivalence :=
      ((FEt.pullback prX[V]).asEquivalence.mapAction G).isEquivalence_functor
    let Z := ((FEt.pullback prX[V]).mapAction G).objPreimage E
    let e : ((FEt.pullback prX[V]).mapAction G).obj Z ≅ E :=
      ((FEt.pullback prX[V]).mapAction G).objObjPreimageIso E
    have : ConnectedSpace X := ExposeIX.connectedSpace_of_universally_isQuotientMap f
      (ExposeIX.universally_isQuotientMap_of_universallyClosed f)
    have : Nonempty ↥(X[V]) := (hconn K'').toNonempty.map pr[V, K'']
    refine ⟨Z, (hE.of_iso e.symm).of_pullback prX[V], ⟨?_⟩⟩
    have h₁ : pr[K'', Ks] ≫ pr[K', K''] = pr[K', Ks] := by
      apply pullback.hom_ext
      · rw [Category.assoc, hfst, hfst, hfst]
      · rw [Category.assoc, pullbackMapOfIsScalarTower_snd, pullbackMapOfIsScalarTower_snd,
          pullbackMapOfIsScalarTower_snd_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
    exact (mapActionPullbackTriangle G _ _ _ h₁ Z').symm ≪≫
      ((FEt.pullback pr[K'', Ks]).mapAction G).mapIso (φ ≪≫
        ((FEt.pullback pr[V, K'']).mapAction G).mapIso e.symm ≪≫
        mapActionPullbackTriangle G _ _ _ (hfst V K'') Z) ≪≫
      mapActionPullbackTriangle G _ _ _ (hfst K'' Ks) Z

end Lemma

end SGA.SGA1.ExposeX
