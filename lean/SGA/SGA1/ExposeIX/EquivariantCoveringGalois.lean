/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EquivariantCoveringLimits
import SGA.SGA1.ExposeV.QuotientHasQuotients
import SGA.SGA1.ExposeV.SchemeGaloisCategory

/-!
# SGA 1, IX.5.8: the equivariant coverings form a Galois category

Let a group `Γ` act on a connected scheme `S'`. IX.5.8: the category `C'₀` of étale coverings of
`S'` with a compatible action of `Γ` is a Galois category, and for every geometric point `a'`
of `S'` the
functor `X' ↦ X'_{a'}` is a fibre functor.

* `EquivariantCovering.restrict`: an open and closed subset of a covering, stable under `Γ`, is an
  equivariant covering;
* `EquivariantCovering.preGaloisCategory`, `EquivariantCovering.galoisCategory`;
* `EquivariantCovering.fiber`, `EquivariantCovering.fiberFunctor_fiber`: the fibre functor.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV

variable {S' : Scheme.{u}} {Γ : Type u} [Group Γ] {T : Γ → (S' ⟶ S')}

namespace EquivariantCovering

section Restrict

variable (E : EquivariantCovering T) (U : E.X.left.Opens) (hU : IsClosed (U : Set E.X.left))
  (hst : ∀ (γ : Γ) (x : E.X.left), x ∈ U → E.act γ x ∈ U)

/-- The action of `γ` on a stable open subset. -/
noncomputable def restrictAct (γ : Γ) : (U : Scheme.{u}) ⟶ U :=
  IsOpenImmersion.lift U.ι (U.ι ≫ E.act γ) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hst γ _ x.2)

@[reassoc (attr := simp)]
lemma restrictAct_ι (γ : Γ) : restrictAct E U hst γ ≫ U.ι = U.ι ≫ E.act γ :=
  IsOpenImmersion.lift_fac _ _ _

lemma isRightAction_restrictAct : IsRightAction (restrictAct E U hst) where
  map_one := by
    rw [← cancel_mono U.ι, restrictAct_ι, E.isRightAction.map_one]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_mul γ δ := by
    rw [← cancel_mono U.ι, restrictAct_ι, E.isRightAction.map_mul, Category.assoc,
      restrictAct_ι, restrictAct_ι_assoc]

/-- A stable open and closed subset of an equivariant covering. -/
noncomputable def restrict : EquivariantCovering T where
  X := FEt.restrict E.X U hU
  act := restrictAct E U hst
  isRightAction := isRightAction_restrictAct E U hst
  act_hom γ := by
    change restrictAct E U hst γ ≫ U.ι ≫ E.X.toBase = (U.ι ≫ E.X.toBase) ≫ T γ
    have h : E.act γ ≫ E.X.toBase = E.X.toBase ≫ T γ := E.act_hom γ
    rw [restrictAct_ι_assoc, h, Category.assoc]

/-- The inclusion of a stable open and closed subset. -/
noncomputable def restrictι : restrict E U hU hst ⟶ E :=
  ⟨FEt.restrictι E.X U hU, fun γ ↦ restrictAct_ι E U hst γ⟩

end Restrict

section Galois

variable (hT : IsRightAction T)
include hT

lemma hasLimitsOfShape (J : Type v) [Category.{w} J] [HasLimitsOfShape J (FEt S')] :
    HasLimitsOfShape J (EquivariantCovering T) :=
  ⟨fun K ↦ hasLimit K hT⟩

lemma preservesLimitsOfShape_forget (J : Type v) [Category.{w} J] [HasLimitsOfShape J (FEt S')] :
    PreservesLimitsOfShape J (forget T) :=
  ⟨fun {K} ↦ preservesLimit_forget K hT⟩

lemma hasColimitsOfShape (J : Type v) [Category.{w} J] [HasColimitsOfShape J (FEt S')] :
    HasColimitsOfShape J (EquivariantCovering T) :=
  ⟨fun K ↦ hasColimit K hT⟩

lemma preservesColimitsOfShape_forget (J : Type v) [Category.{w} J]
    [HasColimitsOfShape J (FEt S')] : PreservesColimitsOfShape J (forget T) :=
  ⟨fun {K} ↦ preservesColimit_forget K hT⟩

omit hT

/-- The underlying morphism of schemes. -/
def base {E E' : EquivariantCovering T} (f : E ⟶ E') : E.X.left ⟶ E'.X.left := (Hom.hom f).left

lemma act_base {E E' : EquivariantCovering T} (f : E ⟶ E') (γ : Γ) :
    E.act γ ≫ base f = base f ≫ E'.act γ :=
  Hom.act_comp f γ

lemma base_toBase {E E' : EquivariantCovering T} (f : E ⟶ E') :
    base f ≫ E'.X.toBase = E.X.toBase :=
  MorphismProperty.Over.w (Hom.hom f)

instance {E E' : EquivariantCovering T} (f : E ⟶ E') : IsFinite (base f) :=
  inferInstanceAs (IsFinite (Hom.hom f).left)

instance {E E' : EquivariantCovering T} (f : E ⟶ E') : Etale (base f) :=
  inferInstanceAs (Etale (Hom.hom f).left)

lemma act_mem_range {E E' : EquivariantCovering T} (f : E ⟶ E') (γ : Γ) {x : E'.X.left}
    (hx : x ∈ Set.range (base f)) : E'.act γ x ∈ Set.range (base f) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨E.act γ y, by rw [← Scheme.Hom.comp_apply, act_base, Scheme.Hom.comp_apply]⟩

lemma act_mem_compl_range {E E' : EquivariantCovering T} (f : E ⟶ E') (γ : Γ) {x : E'.X.left}
    (hx : x ∉ Set.range (base f)) : E'.act γ x ∉ Set.range (base f) := by
  intro h
  refine hx ?_
  have h1 := act_mem_range f γ⁻¹ h
  rwa [← Scheme.Hom.comp_apply, ← E'.isRightAction.map_mul, mul_inv_cancel,
    E'.isRightAction.map_one] at h1

/-- The image of a morphism, as an open subset. -/
def rangeOpens {E E' : EquivariantCovering T} (f : E ⟶ E') : E'.X.left.Opens :=
  ⟨Set.range (base f), (base f).isOpenMap.isOpen_range⟩

lemma isClosed_rangeOpens {E E' : EquivariantCovering T} (f : E ⟶ E') :
    IsClosed (rangeOpens f : Set E'.X.left) :=
  (base f).isClosedMap.isClosed_range

/-- The complement of the image of a morphism, as an open subset. -/
def complOpens {E E' : EquivariantCovering T} (f : E ⟶ E') : E'.X.left.Opens :=
  ⟨(Set.range (base f))ᶜ, (base f).isClosedMap.isClosed_range.isOpen_compl⟩

lemma isClosed_complOpens {E E' : EquivariantCovering T} (f : E ⟶ E') :
    IsClosed (complOpens f : Set E'.X.left) :=
  (base f).isOpenMap.isOpen_range.isClosed_compl

lemma isCompl_rangeOpens_complOpens {E E' : EquivariantCovering T} (f : E ⟶ E') :
    IsCompl (rangeOpens f) (complOpens f) := by
  constructor
  · rw [disjoint_iff]
    ext y
    simp [rangeOpens, complOpens]
  · rw [codisjoint_iff]
    ext y
    simp [rangeOpens, complOpens]

/-- The image of a morphism, as an equivariant covering. -/
noncomputable def range {E E' : EquivariantCovering T} (f : E ⟶ E') : EquivariantCovering T :=
  restrict E' (rangeOpens f) (isClosed_rangeOpens f) fun γ _ hx ↦ act_mem_range f γ hx

/-- The complement of the image of a morphism, as an equivariant covering. -/
noncomputable def compl {E E' : EquivariantCovering T} (f : E ⟶ E') : EquivariantCovering T :=
  restrict E' (complOpens f) (isClosed_complOpens f) fun γ _ hx ↦ act_mem_compl_range f γ hx

/-- The inclusion of the image. -/
noncomputable def rangeι {E E' : EquivariantCovering T} (f : E ⟶ E') : range f ⟶ E' :=
  restrictι _ _ _ _

/-- The inclusion of the complement of the image. -/
noncomputable def complι {E E' : EquivariantCovering T} (f : E ⟶ E') : compl f ⟶ E' :=
  restrictι _ _ _ _

/-- The map from the source onto the image, as a morphism of schemes. -/
noncomputable def baseToRange {E E' : EquivariantCovering T} (f : E ⟶ E') :
    E.X.left ⟶ (rangeOpens f : Scheme.{u}) :=
  IsOpenImmersion.lift (rangeOpens f).ι (base f) (by rw [Scheme.Opens.range_ι]; rfl)

@[reassoc]
lemma baseToRange_ι {E E' : EquivariantCovering T} (f : E ⟶ E') :
    baseToRange f ≫ (rangeOpens f).ι = base f :=
  IsOpenImmersion.lift_fac _ _ _

/-- The map from the source onto the image. -/
noncomputable def toRange {E E' : EquivariantCovering T} (f : E ⟶ E') : E ⟶ range f :=
  ⟨MorphismProperty.Over.homMk (baseToRange f) (by
      change baseToRange f ≫ (rangeOpens f).ι ≫ E'.X.toBase = E.X.toBase
      rw [baseToRange_ι_assoc, base_toBase]),
    fun γ ↦ by
      have hst : ∀ (γ : Γ) (x : E'.X.left), x ∈ rangeOpens f → E'.act γ x ∈ rangeOpens f :=
        fun γ _ hx ↦ act_mem_range f γ hx
      have h : E.act γ ≫ baseToRange f =
          baseToRange f ≫ restrictAct E' (rangeOpens f) hst γ := by
        rw [← cancel_mono (rangeOpens f).ι, Category.assoc, baseToRange_ι, Category.assoc,
          restrictAct_ι, baseToRange_ι_assoc, act_base]
      exact h⟩

lemma toRange_rangeι {E E' : EquivariantCovering T} (f : E ⟶ E') : toRange f ≫ rangeι f = f :=
  hom_ext_left (baseToRange_ι f)

include hT

/-- An equivariant covering is the sum of the image of a morphism and of its complement. -/
lemma nonempty_isColimit_rangeι_complι {E E' : EquivariantCovering T} (f : E ⟶ E') :
    Nonempty (IsColimit (BinaryCofan.mk (rangeι f) (complι f))) := by
  have := hasColimitsOfShape hT (Discrete WalkingPair)
  have := preservesColimitsOfShape_forget hT (Discrete WalkingPair)
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := Discrete WalkingPair)
    (G := forget T)
  refine ⟨isColimitOfReflects (forget T) ?_⟩
  exact (isColimitMapCoconeBinaryCofanEquiv (forget T) (rangeι f) (complι f)).symm
    (FEt.restrictIsColimit E'.X (rangeOpens f) (complOpens f) (isClosed_rangeOpens f)
      (isClosed_complOpens f) (isCompl_rangeOpens_complOpens f))

/-- (G 3): a monomorphism of equivariant coverings is the inclusion of a direct summand. -/
lemma monoInducesIsoOnDirectSummand {E E' : EquivariantCovering T} (f : E ⟶ E') [Mono f] :
    ∃ (Z : EquivariantCovering T) (u : Z ⟶ E'), Nonempty (IsColimit (BinaryCofan.mk f u)) := by
  have := hasLimitsOfShape hT WalkingCospan
  have := preservesLimitsOfShape_forget hT WalkingCospan
  have := hasColimitsOfShape hT (Discrete WalkingPair)
  have := preservesColimitsOfShape_forget hT (Discrete WalkingPair)
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := Discrete WalkingPair)
    (G := forget T)
  have h1 : Mono ((forget T).map f) := inferInstance
  have h2 : Mono (base f) := inferInstanceAs
    (Mono ((MorphismProperty.Over.forget finiteEtaleHom ⊤ S' ⋙ Over.forget S').map
      ((forget T).map f)))
  have h3 : IsOpenImmersion (base f) := IsOpenImmersion.of_flat_of_mono (base f)
  refine ⟨compl f, complι f, ⟨isColimitOfReflects (forget T) ?_⟩⟩
  refine (isColimitMapCoconeBinaryCofanEquiv (forget T) f (complι f)).symm ?_
  apply isColimitOfReflects (MorphismProperty.Over.forget finiteEtaleHom ⊤ S' ⋙ Over.forget S')
  refine (isColimitMapCoconeBinaryCofanEquiv _ _ _).symm ?_
  refine (AlgebraicGeometry.nonempty_isColimit_binaryCofanMk_of_isCompl (base f)
    (complOpens f).ι ?_).some
  rw [Scheme.Opens.opensRange_ι]
  exact isCompl_rangeOpens_complOpens f

/-- IX.5.8: the equivariant coverings satisfy the axioms (G 1), (G 2), (G 3) of a Galois
category. -/
theorem preGaloisCategory : PreGaloisCategory (EquivariantCovering T) where
  hasTerminal := hasLimitsOfShape hT _
  hasPullbacks := hasLimitsOfShape hT _
  hasFiniteCoproducts := ⟨fun n ↦ hasColimitsOfShape hT (Discrete (Fin n))⟩
  hasQuotientsByFiniteGroups _ _ _ := hasColimitsOfShape hT _
  monoInducesIsoOnDirectSummand f _ := monoInducesIsoOnDirectSummand hT f

/-- An epimorphism of equivariant coverings is surjective. -/
theorem surjective_of_epi {E E' : EquivariantCovering T} (f : E ⟶ E') [Epi f] :
    Surjective (base f) := by
  have := hasColimitsOfShape hT (Discrete WalkingPair)
  have := preservesColimitsOfShape_forget hT (Discrete WalkingPair)
  obtain ⟨hc⟩ := nonempty_isColimit_rangeι_complι hT f
  let i₁ : E' ⟶ E' ⨿ E' := coprod.inl
  let i₂ : E' ⟶ E' ⨿ E' := coprod.inr
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : E' ⟶ E' ⨿ E', rangeι f ≫ g = rangeι f ≫ i₁ ∧
      complι f ≫ g = complι f ≫ i₂ := by
    obtain ⟨g, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hc (rangeι f ≫ i₁) (complι f ≫ i₂)
    exact ⟨g, h₁, h₂⟩
  have h1 : f ≫ g = f ≫ i₁ := by
    rw [← toRange_rangeι f, Category.assoc, Category.assoc, hg₁]
  have h2 : g = i₁ := (cancel_epi f).mp h1
  have h3 : complι f ≫ i₁ = complι f ≫ i₂ := by
    rw [← h2]
    exact hg₂
  -- compare the sum with the explicit sum of étale coverings
  let hs : IsColimit (BinaryCofan.mk ((forget T).map i₁) ((forget T).map i₂)) :=
    mapIsColimitOfPreservesOfIsColimit (forget T) i₁ i₂ (coprodIsCoprod E' E')
  let c := FEt.coprodCofan E'.X E'.X
  obtain ⟨d, hd₁, hd₂⟩ : ∃ d : (E' ⨿ E').X ⟶ c.pt, Hom.hom i₁ ≫ d = c.inl ∧
      Hom.hom i₂ ≫ d = c.inr := by
    obtain ⟨d, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hs c.inl c.inr
    exact ⟨d, h₁, h₂⟩
  have h4 : FEt.restrictι E'.X (complOpens f) (isClosed_complOpens f) ≫ c.inl =
      FEt.restrictι E'.X (complOpens f) (isClosed_complOpens f) ≫ c.inr := by
    have h5 : Hom.hom (complι f) ≫ Hom.hom i₁ = Hom.hom (complι f) ≫ Hom.hom i₂ :=
      congrArg Hom.hom h3
    have h6 := congrArg (· ≫ d) h5
    simp only [Category.assoc] at h6
    rw [hd₁, hd₂] at h6
    exact h6
  refine ⟨fun y ↦ ?_⟩
  by_contra hy
  have h7 := congrArg (fun φ ↦ φ.left (⟨y, hy⟩ : complOpens f)) h4
  change ((complOpens f).ι ≫ coprod.inl) _ = ((complOpens f).ι ≫ coprod.inr) _ at h7
  exact AlgebraicGeometry.inl_ne_inr _ _ _ _ h7

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S')

omit hT in
variable (T) in
/-- IX.5.8: the functor `X' ↦ X'_{a'}` on the equivariant coverings. -/
noncomputable abbrev fiber : EquivariantCovering T ⥤ FintypeCat.{u} :=
  forget T ⋙ FEt.fiber Ω s

variable [ConnectedSpace S']

/-- IX.5.8: the functor `X' ↦ X'_{a'}` is a fibre functor on the category of equivariant
coverings. -/
theorem fiberFunctor_fiber :
    haveI := preGaloisCategory hT
    FiberFunctor (fiber T Ω s) :=
  haveI := preGaloisCategory hT
  { preservesTerminalObjects := by
      have := preservesLimitsOfShape_forget hT (Discrete PEmpty.{1})
      infer_instance
    preservesPullbacks := by
      have := preservesLimitsOfShape_forget hT WalkingCospan
      infer_instance
    preservesFiniteCoproducts := by
      have : PreservesFiniteCoproducts (forget T) :=
        ⟨fun n ↦ preservesColimitsOfShape_forget hT (Discrete (Fin n))⟩
      infer_instance
    preservesEpis := ⟨fun {E E'} f _ ↦ by
      have h : Epi ((geometricPoints s).map (Hom.hom f)) := (epi_iff_surjective _).mpr
        (FEt.surjective_geometricPoints_of_surjective Ω s (Hom.hom f) (surjective_of_epi hT f))
      have : Epi ((FEt.fiber Ω s ⋙ FintypeCat.incl).map (Hom.hom f)) := by
        rw [← NatIso.naturality_2 (FEt.fiberInclIso Ω s) (Hom.hom f)]
        infer_instance
      exact FintypeCat.incl.epi_of_epi_map this⟩
    preservesQuotientsByFiniteGroups := fun G _ _ ↦ by
      have := preservesColimitsOfShape_forget hT (SingleObj G)
      have : PreservesColimitsOfShape (SingleObj G) (FEt.fiber Ω s) :=
        FiberFunctor.preservesQuotientsByFiniteGroups G
      infer_instance
    reflectsIsos := by
      have : (FEt.fiber Ω s).ReflectsIsomorphisms := FiberFunctor.reflectsIsos
      infer_instance }

/-- IX.5.8: the equivariant coverings of a connected scheme form a Galois category. -/
theorem galoisCategory : GaloisCategory (EquivariantCovering T) :=
  haveI := preGaloisCategory hT
  { hasFiberFunctor := by
      obtain ⟨x⟩ : Nonempty S' := inferInstance
      exact ⟨fiber T _ (geometricPointAt S' x), fiberFunctor_fiber hT _ _⟩ }

end Galois

end EquivariantCovering

end SGA.SGA1.ExposeIX
