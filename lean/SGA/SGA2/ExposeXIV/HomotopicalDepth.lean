/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthGroupsPointwise
import SGA.SGA2.ExposeX.Purity
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves
import SGA.SGA1.ExposeXIII.ProLQuotient
import SGA.Foundations.Etale.SectionsRestrict
import SGA.SGA1.ExposeXIII.RelativeAbhyankarField
import SGA.Foundations.Etale.ConstantGroup
import SGA.Foundations.Etale.TorsorLocallyConstant

/-!
# SGA 2, XIV.1: homotopical depth and homotopical purity

* `HasHomotopicalDepthThree U L` (XIV.1.2): `prof hop_Y^L(X) ≥ 3`, for a set `L` of prime numbers.
* `hasEtaleDepthGroup_puncturedSpec_of_isPure`: a pure strictly henselian local ring has étale depth `≥ 3` at
  its closed point, for every locally constant sheaf of finite groups.
* `hasEtaleDepthGroup_three_of_isRegularLocalRing`, `hasHomotopicalDepthThree_of_isRegularLocalRing` (XIV.1.11,
  the regular case): homotopical purity.
* `hasEtaleDepthGroup_three_of_isPure_strictLocalization`: the same if the strict localizations at the points of
  `Y` are pure.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing
open SGA.SGA1.ExposeV SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

/-- **XIV.1.2**, homotopical depth: `prof hop_Y^L(X) ≥ 3`, where `Y` is the complement of `U` and `L` a set of
prime numbers: every constant sheaf of finite `L`-groups has étale `Y`-depth `≥ 3`. (A finite `L`-group is a
finite group whose order has its prime factors in `L`.) -/
def HasHomotopicalDepthThree {X : Scheme.{u}} (U : X.Opens) (L : Set ℕ) : Prop :=
  ∀ (C : Type u) [Group C], IsLGroup L C → ∀ (G : X.Etaleᵒᵖ ⥤ GrpCat.{u})
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)),
    Nonempty (ConstantGroup G C) → HasEtaleDepthGroup U G hG 3

/-! ### Sheaves represented by finite étale schemes -/

section Represented

variable {T : Scheme.{u}} {V : T.Opens}

/-- The condition on sections, for isomorphic sheaves. -/
theorem HasSectionDepth.of_iso {F F' : Sheaf T.smallEtaleTopology (Type u)} (e : F ≅ F') {n : ℕ}
    (h : HasSectionDepth V F n) : HasSectionDepth V F' n := by
  have hb (W : T.Etale) : Function.Bijective (e.hom.hom.app (op W)) := RestrictsBijectively.bijective_hom_app e _
  have hc : e.hom.hom.app _ ∘ F.obj.map (openPartι V (Etale.top T)).op =
      F'.obj.map (openPartι V (Etale.top T)).op ∘ e.hom.hom.app _ := by
    funext x
    exact NatTrans.naturality_apply e.hom.hom (openPartι V (Etale.top T)).op x
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h₁ := (hb (openPart V (Etale.top T))).1.comp (h.1 hn)
    rw [hc] at h₁
    exact Function.Injective.of_comp_right h₁ (hb _).2
  · have h₁ := (hb (openPart V (Etale.top T))).comp (h.2 hn)
    rw [hc] at h₁
    exact (Function.Bijective.of_comp_iff _ (hb _)).1 h₁

/-- Finite étale morphisms as étale coverings. -/
def toFEt (E : T.Etale) [IsFinite E.hom] : FEt T := MorphismProperty.Over.mk ⊤ E.hom ⟨inferInstance, E.prop⟩

variable (V) in
/-- The sections of a sheaf represented by a finite étale scheme extend uniquely, if the restriction of étale
coverings is fully faithful. -/
theorem hasSectionDepth_etaleYoneda (hV : (FEt.pullback V.ι).FullyFaithful) (E : T.Etale) [IsFinite E.hom] :
    HasSectionDepth V ((etaleYoneda T).obj E) 2 := by
  have hb : Function.Bijective (((etaleYoneda T).obj E).obj.map (openPartι V (Etale.top T)).op) := by
    let t : FEt T := MorphismProperty.Over.mk ⊤ (𝟙 T) ⟨inferInstance, inferInstanceAs (Etale (𝟙 T))⟩
    have hbij := (hV.map_bijective t (toFEt E))
    let P := openPart V (Etale.top T)
    -- the morphisms over `V` from the trivial covering
    let α (s : P ⟶ E) : (FEt.pullback V.ι).obj t ⟶ (FEt.pullback V.ι).obj (toFEt E) :=
      MorphismProperty.Over.homMk (pullback.lift s.left (pullback.snd (𝟙 T) V.ι) (by
        have hs : s.left ≫ E.hom = P.hom := MorphismProperty.Over.w s
        refine hs.trans ?_
        rfl)) (pullback.lift_snd _ _ _)
    have hα : Function.Injective α := by
      intro s s' h
      refine MorphismProperty.Over.Hom.ext ?_
      have h₁ := congrArg (fun r ↦ r.left ≫ pullback.fst E.hom V.ι) h
      have e₁ (s : P ⟶ E) : (α s).left ≫ pullback.fst E.hom V.ι = s.left := pullback.lift_fst _ _ _
      exact (e₁ s).symm.trans (h₁.trans (e₁ s'))
    have hαm (a : Etale.top T ⟶ E) : α (openPartι V (Etale.top T) ≫ a) =
        (FEt.pullback V.ι).map (MorphismProperty.Over.homMk a.left (MorphismProperty.Over.w a) : t ⟶ toFEt E) := by
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
        exact pullback.lift_fst _ _ _
      · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
        exact pullback.lift_snd _ _ _
    refine ⟨fun a a' h ↦ ?_, fun s ↦ ?_⟩
    · have h₁ : openPartι V (Etale.top T) ≫ a = openPartι V (Etale.top T) ≫ a' := h
      have h₂ := hbij.1 ((hαm a).symm.trans ((congrArg α h₁).trans (hαm a')))
      exact MorphismProperty.Over.Hom.ext (congrArg (·.left) h₂)
    · obtain ⟨b, hb⟩ := hbij.2 (α s)
      let a : Etale.top T ⟶ E := MorphismProperty.Over.homMk b.left (MorphismProperty.Over.w b)
      refine ⟨a, hα ((hαm a).trans ?_)⟩
      exact hb
  exact ⟨fun _ ↦ hb.1, fun _ ↦ hb⟩

/-- A torsor under a locally constant sheaf of finite groups on an open subset of a strictly henselian local
scheme is trivial, if the étale coverings of the open subset extend. -/
theorem h1IsTrivial_of_essSurj {A : CommRingCat.{u}} [IsStrictlyHenselian A] (D : (Spec A).Opens)
    [(FEt.pullback D.ι).EssSurj] (K : (Spec A).Etaleᵒᵖ ⥤ GrpCat.{u})
    (hK : Presieve.IsSheaf (Spec A).smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat))
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf K hK)) : H1IsTrivial D K := by
  intro R
  have hfin' : IsLocallyConstantFiniteSheaf (⟨restrictGroup K D.ι ⋙ CategoryTheory.forget GrpCat,
      (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_restrictGroup hK D.ι)⟩ :
      Sheaf D.toScheme.smallEtaleTopology (Type u)) :=
    (hfin.etalePullback D.ι).of_iso ((etalePullbackIsoRestrict D.ι).app _)
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso (isLocallyConstantFiniteSheaf_torsor
    (isSheaf_restrictGroup hK D.ι) hfin' R)
  -- extend the étale covering
  let E := (FEt.pullback D.ι).objPreimage (toFEt V)
  let i : (FEt.pullback D.ι).obj E ≅ toFEt V := (FEt.pullback D.ι).objObjPreimageIso (toFEt V)
  have hE : IsFinite E.hom := E.prop.1
  have hEe : Etale E.hom := E.prop.2
  by_cases hne : Nonempty E.left
  · -- a section of the covering
    obtain ⟨x, hx⟩ : ∃ x : E.left, E.hom x = closedPoint A := by
      obtain ⟨x⟩ := hne
      have hcl : IsClosed (Set.range E.hom) := E.hom.isClosedMap.isClosed_range
      have h₁ : closedPoint A ∈ Set.range E.hom :=
        (IsLocalRing.specializes_closedPoint (E.hom x)).mem_closed hcl ⟨x, rfl⟩
      exact h₁
    obtain ⟨σ, hσ, -⟩ := exists_lift_of_closedPoint (𝟙 (Spec A)) E.hom x hx
    let s₀ : D.toScheme ⟶ ((FEt.pullback D.ι).obj E).left :=
      pullback.lift (D.ι ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
    have hs₀ : s₀ ≫ ((FEt.pullback D.ι).obj E).hom = 𝟙 _ := pullback.lift_snd _ _ _
    have hi : i.hom.left ≫ V.hom = ((FEt.pullback D.ι).obj E).hom := MorphismProperty.Over.w i.hom
    let s : Etale.top D.toScheme ⟶ V := MorphismProperty.Over.homMk (s₀ ≫ i.hom.left) (by
      rw [Category.assoc, hi, hs₀]
      rfl)
    exact ⟨e.hom.hom.app (op (Etale.top D.toScheme)) s⟩
  · -- the covering is empty
    have hV₀ : IsEmpty V.left := by
      refine ⟨fun v ↦ hne ⟨?_⟩⟩
      exact pullback.fst E.hom D.ι (i.inv.left v)
    have hcov : (⊥ : Sieve (Etale.top D.toScheme)) ∈ D.toScheme.smallEtaleTopology (Etale.top D.toScheme) := by
      refine (mem_smallEtaleTopology_iff _ _).2 fun d ↦ ?_
      obtain ⟨N, a, n, ⟨x⟩, -⟩ := (mem_smallEtaleTopology_iff _ _).1 (R.nonemptySieve_mem _) d
      obtain ⟨b, -⟩ := (RestrictsBijectively.bijective_hom_app e (op N)).2 x
      exact (hV₀.false ((show N ⟶ V from b).left n)).elim
    obtain ⟨x, -, -⟩ := R.isSheaf ⊥ hcov (fun _ _ h ↦ h.elim) (fun _ _ _ _ _ _ _ h ↦ h.elim)
    exact ⟨x⟩

/-- A pure strictly henselian local ring has étale depth `≥ 3` at its closed point, for every locally constant
sheaf of finite groups. "Pure" (X.3.2) means that the étale coverings of the spectrum and of the punctured
spectrum are the same. -/
theorem hasEtaleDepthGroup_puncturedSpec_of_isPure (A : Type u) [CommRing A] [IsStrictlyHenselian A]
    (hA : ExposeX.IsPure A) (K : (Spec (.of A)).Etaleᵒᵖ ⥤ GrpCat.{u})
    (hK : Presieve.IsSheaf (Spec (.of A)).smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat))
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf K hK)) :
    HasSectionDepth (puncturedSpec (.of A)) (PresheafOfGroups.toSheaf K hK) 3 ∧
      H1IsTrivial (puncturedSpec (.of A)) K := by
  have h₁ : (FEt.pullback (puncturedSpec (.of A)).ι).IsEquivalence := (ExposeX.isPure_iff A).1 hA
  refine ⟨?_, h1IsTrivial_of_essSurj (A := .of A) (puncturedSpec (.of A)) K hK hfin⟩
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso hfin
  have h₂ := hasSectionDepth_etaleYoneda (puncturedSpec (.of A))
    (Functor.FullyFaithful.ofFullyFaithful (FEt.pullback (puncturedSpec (.of A)).ι)) V
  have h₃ := h₂.of_iso e
  exact ⟨fun _ ↦ h₃.1 one_le_two, fun _ ↦ h₃.2 le_rfl⟩

end Represented

/-! ### XIV.1.11 -/

section Purity

variable {X : Scheme.{u}} (U : X.Opens) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))

/-- **XIV.1.11**, general form: if `U` is retrocompact and the strict localizations of `X` at the points of its
complement `Y` are pure (X.3.2), every locally constant sheaf of finite groups has étale `Y`-depth `≥ 3`. -/
theorem hasEtaleDepthGroup_three_of_isPure_strictLocalization [QuasiCompact U.ι]
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf F hF))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint ∉ U →
      ExposeX.IsPure ξ.strictLocalization) : HasEtaleDepthGroup U F hF 3 := by
  refine hasEtaleDepthGroup_of_hasPointDepth U F hF fun y hy ↦ ?_
  refine GroupLocalModel.exists_ofGeometricPoint F hF (Q := fun _ M ↦ M.HasPointDepth 3)
    fun Ω _ _ ξ hξ ↦ ?_
  have h₁ := hasEtaleDepthGroup_puncturedSpec_of_isPure ξ.strictLocalization (h Ω ξ (hξ ▸ hy))
    (etalePullbackGroup ξ.fromSpecStrictLocalization hF) (isSheaf_etalePullbackGroup _ hF)
    ((hfin.etalePullback ξ.fromSpecStrictLocalization).of_iso
      (asIso (SectionMap.isInverseImage_unitGroup (m := ξ.fromSpecStrictLocalization) hF).isInverseImageMap.toHom))
  exact ⟨h₁.1, fun _ ↦ h₁.2⟩

/-- **XIV.1.11, homotopical purity, regular case**: let `X` be locally noetherian, `U` an open subset with
complement `Y`, and suppose that the local rings of `X` at the points of `Y` are regular of dimension `≥ 2` (SGA:
`X` regular, `codim(Y, X) ≥ 2`). Then every locally constant sheaf of finite groups has étale `Y`-depth `≥ 3`. -/
theorem hasEtaleDepthGroup_three_of_isRegularLocalRing [IsLocallyNoetherian X]
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf F hF))
    (h : ∀ y, y ∉ U → IsRegularLocalRing (X.presheaf.stalk y) ∧ 2 ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasEtaleDepthGroup U F hF 3 := by
  refine hasEtaleDepthGroup_three_of_isPure_strictLocalization U F hF hfin fun Ω _ _ ξ hξ ↦ ?_
  obtain ⟨hreg, hdim⟩ := h _ hξ
  have hN : IsNoetherianRing ξ.strictLocalization := isNoetherianRing_strictLocalization ξ
  have hm := map_maximalIdeal_strictLocalization ξ
  have hreg' : IsRegularLocalRing ξ.strictLocalization :=
    (SGA.SGA1.ExposeI.isRegularLocalRing_iff_of_flat hm).1 hreg
  refine ExposeX.isPure_of_isRegularLocalRing _ ?_
  rw [← SGA.SGA1.ExposeI.ringKrullDim_eq_of_flat_of_map_maximalIdeal hm]
  exact hdim

/-- **XIV.1.11, homotopical purity, regular case**: `prof hop_Y(X) ≥ 3` if `X` is locally noetherian and its
local rings at the points of `Y` are regular of dimension `≥ 2`. -/
theorem hasHomotopicalDepthThree_of_isRegularLocalRing [IsLocallyNoetherian X] (L : Set ℕ)
    (h : ∀ y, y ∉ U → IsRegularLocalRing (X.presheaf.stalk y) ∧ 2 ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasHomotopicalDepthThree U L := by
  rintro C _ ⟨hC, -⟩ G hG ⟨γ⟩
  exact hasEtaleDepthGroup_three_of_isRegularLocalRing U G hG (γ.isLocallyConstantFiniteSheaf hG) h

/-- **XIV.1.11, homotopical purity, complete intersections**: the case where the strict localizations at the
points of `Y` are complete intersections of dimension `≥ 3`. As in X.3.4, depth `≥ 2` is assumed, although it
follows; SGA makes the hypothesis on the local rings, which are complete intersections if and only if their
strict localizations are (Stacks 09Q7). -/
theorem hasEtaleDepthGroup_three_of_isCompleteIntersectionRing [IsLocallyNoetherian X]
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf F hF))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) [IsNoetherianRing ξ.strictLocalization],
      ξ.imagePoint ∉ U → LocalCompleteIntersection.IsCompleteIntersectionRing ξ.strictLocalization ∧
        3 ≤ ringKrullDim ξ.strictLocalization ∧
        2 ≤ Module.depth ξ.strictLocalization (maximalIdeal ξ.strictLocalization) ξ.strictLocalization) :
    HasEtaleDepthGroup U F hF 3 := by
  refine hasEtaleDepthGroup_three_of_isPure_strictLocalization U F hF hfin fun Ω _ _ ξ hξ ↦ ?_
  have hN : IsNoetherianRing ξ.strictLocalization := isNoetherianRing_strictLocalization ξ
  obtain ⟨h₁, h₂, h₃⟩ := h Ω ξ hξ
  exact ExposeX.isPure_of_isCompleteIntersectionRing _ h₁ h₂ h₃

/-- **XIV.1.6 d)** for local rings, in one direction: if `prof hop ≥ 3` at the closed point of a strictly
henselian local ring, with constant coefficients `C`, then the torsors under `C` on the punctured spectrum are
trivial. -/
theorem HasHomotopicalDepthThree.h1IsTrivial {A : CommRingCat.{u}} [IsStrictlyHenselian A] {L : Set ℕ}
    (h : HasHomotopicalDepthThree (puncturedSpec A) L) (C : Type u) [Group C] (hC : IsLGroup L C)
    (G : (Spec A).Etaleᵒᵖ ⥤ GrpCat.{u})
    (hG : Presieve.IsSheaf (Spec A).smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (γ : ConstantGroup G C) : H1IsTrivial (puncturedSpec A) G :=
  ((hasEtaleDepthGroup_puncturedSpec_iff G hG 3).1 (h C hC G hG ⟨γ⟩)).2 le_rfl

end Purity

end SGA.SGA2.ExposeXIV
