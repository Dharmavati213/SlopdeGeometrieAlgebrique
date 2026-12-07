/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.GeometricConnectedness
import SGA.Foundations.Etale.LocalAcyclicityComparison
import SGA.Foundations.Etale.LocalAcyclicityConstant

/-!
# From the base-change form to the Milnor-fibre form of local `0`-acyclicity

Let `f : X ⟶ S` be a morphism of schemes. Its *Milnor fibres* are the schemes
`X̃ ×_{S̃} t̄`, where `X̃ = Spec 𝒪^{sh}_{X,x̄}` is the strict localization at a geometric point
`x̄` of `X`, `S̃ = Spec 𝒪^{sh}_{S,f(x̄)}` and `t̄ : Spec K ⟶ S̃` is a geometric point
(SGA 4 XV 1.7; `AlgebraicGeometry.Scheme.Hom.IsLocallyAcyclicFor`). We prove that if base change
along `f` holds for the direct images of étale sheaves of sets along quasi-compact
quasi-separated morphisms (the base-change form of universal local `0`-acyclicity, Stacks,
Section 59.87), then all Milnor fibres of all base changes of `f` are connected and nonempty, at
all geometric points `t̄` (algebraic or not):
`AlgebraicGeometry.Scheme.Hom.isUniversallyLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap`.
For flat `f` the converse holds
(`AlgebraicGeometry.Scheme.Hom.IsUniversallyLocallyZeroAcyclic.isIso_etaleBaseChangeMap`), so the
two forms agree (`AlgebraicGeometry.Scheme.Hom.isUniversallyLocallyZeroAcyclic_iff`); and the
base-change form with no hypothesis on `g`
(`AlgebraicGeometry.Scheme.Hom.IsUniversallyZeroAcyclicBaseChange`) implies the Milnor-fibre form
(`AlgebraicGeometry.Scheme.Hom.IsUniversallyZeroAcyclicBaseChange.isUniversallyLocallyZeroAcyclic`).

## The argument

Let `σ : S̃ ⟶ S` be the strict localization at `f(x̄)`, `f' : X' = X ×_S S̃ ⟶ S̃` the base change,
`x̄'` the geometric point `(x̄, s̄)` of `X'` and `Y = X' ×_{S̃} Spec K`. The stalk at `x̄'` of the
base change morphism `f'^* t̄_* F ⟶ h_* e^* F` (`F` a sheaf of sets on `Spec K`) is, through
SGA 4 VIII 5.2 on both sides, the restriction `Γ(P, F) ⟶ Γ(P', F)` along
`P' = X̃' ×_{X'} Y ⟶ P = S̃' ×_{S̃} Spec K`, where `X̃'` and `S̃'` are the strict localizations of
`X'` at `x̄'` and of `S̃` at its closed point
(`AlgebraicGeometry.Scheme.bijective_etaleSquareRestrict_of_bijective_sheafFiber`). Now:

* `S̃' ⟶ S̃` is an isomorphism: a strictly local scheme is its own strict localization at the
  closed point
  (`AlgebraicGeometry.Scheme.Hom.isIso_fromSpecStrictLocalization_toSpecStrictLocalization`),
  so `P = Spec K` and `Γ(P, E) = E` for the constant sheaf `E`;
* hence `Γ(P', E) ≃ E` for every set `E`, so `P'` is connected and nonempty
  (`AlgebraicGeometry.Scheme.connectedSpace_of_forall_nonempty_equiv`);
* `P' = X̃' ×_{S̃} Spec K` maps onto the Milnor fibre `X̃ ×_{S̃} Spec K`: it is its base change
  along `X̃' ⟶ X̃`, which is flat and local, hence surjective.

## References

* [SGA 4, Exposé XV, 1.7, 1.11][sga4]
* [Stacks Project, Section 59.87 (Tag 0EYQ)][stacks]
-/

universe u

open CategoryTheory Limits Opposite IsLocalRing

-- As in `SGA.Foundations.StrictLocalizationFunctorial`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace Hom

section StrictlyLocal

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ S)

attribute [local instance] residueFieldAlgebra stalkAlgebra isScalarTower_stalkAlgebra

/-- Let `A` be a local ring and `β : 𝒪_{Spec A, x} → Ω` a point of the stalk at the closed point
`x` whose composite with `Spec 𝒪_{Spec A, x} ⟶ Spec A` is `Spec α`. Then `β` takes values in the
image of `α` (the stalk at the closed point is `A`). -/
private lemma mem_range_of_SpecMap_comp_fromSpecStalk {A : CommRingCat.{u}} [IsLocalRing A]
    (α : A ⟶ .of Ω) {x : Spec A} (hx : x = closedPoint A)
    (β : (Spec A).presheaf.stalk x ⟶ .of Ω)
    (h : Spec.map β ≫ (Spec A).fromSpecStalk x = Spec.map α)
    (r : (Spec A).presheaf.stalk x) : β r ∈ Set.range α := by
  subst hx
  rw [← Spec_stalkClosedPointIso, ← Spec.map_comp] at h
  have h := Spec.map_injective h
  refine ⟨(stalkClosedPointIso A).hom r, ?_⟩
  rw [← h, CategoryTheory.comp_apply, Iso.hom_inv_id_apply]

/-- The values of the point of the strict localization of `S̃ = Spec 𝒪^{sh}_{S,ξ}` at its closed
geometric point are values of the point of `𝒪^{sh}_{S,ξ}`: they are separable over the residue
field of the closed point of `S̃`, which is the separable closure of `κ(s)` in `Ω`. -/
lemma strictLocalizationToField_toSpecStrictLocalization_mem_range
    (z : ξ.toSpecStrictLocalization.strictLocalization) :
    ξ.toSpecStrictLocalization.strictLocalizationToField z ∈
      Set.range ξ.strictLocalizationToField := by
  let R := S.presheaf.stalk ξ.imagePoint
  let R' := (Spec ξ.strictLocalization).presheaf.stalk ξ.toSpecStrictLocalization.imagePoint
  let E := separableClosure (ResidueField R) Ω
  have hE : Set.range ξ.strictLocalizationToField = (E : Set Ω) :=
    IsLocalRing.StrictHenselization.range_pointHom R Ω
  have hx : ξ.toSpecStrictLocalization.imagePoint = closedPoint ξ.strictLocalization := by
    rw [← ξ.toSpecStrictLocalization.apply_eq_imagePoint (closedPoint Ω),
      toSpecStrictLocalization_apply]
  have hR' (r : R') : algebraMap R' Ω r ∈ (E : Set Ω) := by
    rw [← hE]
    exact mem_range_of_SpecMap_comp_fromSpecStalk ξ.strictLocalizationToField hx
      (CommRingCat.ofHom (algebraMap R' Ω))
      (SpecMap_algebraMap_fromSpecStalk ξ.toSpecStrictLocalization) r
  have hres (k : ResidueField R') : algebraMap (ResidueField R') Ω k ∈ E := by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective k
    exact hR' r
  have hz :
      IsSeparable (ResidueField R') (ξ.toSpecStrictLocalization.strictLocalizationToField z) :=
    mem_separableClosure_iff.mp
      (IsLocalRing.StrictHenselization.pointHom_mem_separableClosure R' Ω z)
  let _ : Algebra (ResidueField R') E :=
    ((algebraMap (ResidueField R') Ω).codRestrict E hres).toAlgebra
  have : IsScalarTower (ResidueField R') E Ω := .of_algebraMap_eq' rfl
  have h₁ : IsSeparable E (ξ.toSpecStrictLocalization.strictLocalizationToField z) :=
    hz.tower_top E
  have h₂ : IsSeparable (ResidueField R) (ξ.toSpecStrictLocalization.strictLocalizationToField z) :=
    IsSeparable.of_algebra_isSeparable_of_isSeparable (ResidueField R) h₁
  rw [hE]
  exact mem_separableClosure_iff.mpr h₂

/-- **A strictly local scheme is its own strict localization** (EGA IV 18.8): the strict
localization of `S̃ = Spec 𝒪^{sh}_{S,ξ}` at its closed geometric point `Spec Ω ⟶ S̃` is `S̃`. -/
instance isIso_fromSpecStrictLocalization_toSpecStrictLocalization :
    IsIso ξ.toSpecStrictLocalization.fromSpecStrictLocalization := by
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := ξ.toSpecStrictLocalization.existsUnique_lift_strictLocalization
    ξ.strictLocalizationToField (𝟙 _) (Category.comp_id _)
    (strictLocalizationToField_toSpecStrictLocalization_mem_range ξ)
  refine ⟨ψ, ?_, hψ₁⟩
  refine ξ.toSpecStrictLocalization.eq_id_of_strictLocalization ?_ ?_
  · rw [Category.assoc, hψ₁, Category.comp_id]
  · rw [toSpecStrictLocalization_fromSpecStrictLocalization_assoc]
    exact hψ₂

end StrictlyLocal

/-- A flat morphism of local schemes which sends the closed point to the closed point is
surjective: its image contains the closed point and is stable under generization. -/
lemma surjective_of_flat_of_apply_closedPoint {A B : CommRingCat.{u}} [IsLocalRing A]
    [IsLocalRing B] (φ : Spec A ⟶ Spec B) [Flat φ] (h : φ (closedPoint A) = closedPoint B) :
    Surjective φ := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, -, hx⟩ := Flat.generalizingMap φ
    (show y ⤳ φ (closedPoint A) by rw [h]; exact IsLocalRing.specializes_closedPoint y)
  exact ⟨x, hx⟩

end Hom

section ConstantSections

variable (Z : Scheme.{u})

/-- A nonempty scheme `Z` such that every section of the constant `Z`-scheme `∐_{b ∈ Bool} Z` is
one of the two constant ones is connected (the converse half of
`Scheme.connectedSpace_iff_bijective_constantSchemeSection`, from the case `E = Bool` only). -/
private lemma connectedSpace_of_surjective_constantSchemeSection [hne : Nonempty Z]
    (h : Function.Surjective (constantSchemeSection Z (ULift.{u} Bool))) : ConnectedSpace Z := by
  refine @ConnectedSpace.mk _ _ (preconnectedSpace_iff_clopen.mpr fun U hU ↦ ?_) hne
  let W : Bool → Z.Opens := fun b ↦ if b then ⟨U, hU.isOpen⟩ else ⟨Uᶜ, hU.isClosed.isOpen_compl⟩
  have hW : TopologicalSpace.IsOpenCover W := by
    refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun z _ ↦ ?_)
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hz : z ∈ U
    · exact ⟨true, by simpa [W] using hz⟩
    · exact ⟨false, by simpa [W] using hz⟩
  let 𝒰 := Z.openCoverOfIsOpenCover W hW
  let E := ULift.{u} Bool
  let f : ∀ b, 𝒰.X b ⟶ constantScheme Z E := fun b ↦ (W b).ι ≫ constantSchemeι Z E ⟨b⟩
  have hf : ∀ a b, pullback.fst (𝒰.f a) (𝒰.f b) ≫ f a = pullback.snd _ _ ≫ f b := by
    intro (a : Bool) (b : Bool)
    by_cases hab : a = b
    · subst hab
      change pullback.fst (𝒰.f a) (𝒰.f a) ≫ 𝒰.f a ≫ _ = pullback.snd _ _ ≫ 𝒰.f a ≫ _
      rw [pullback.condition_assoc]
    · have : IsEmpty ↥(pullback (𝒰.f a) (𝒰.f b) : Scheme.{u}) := by
        refine ⟨fun y ↦ ?_⟩
        have hy := congrArg (fun g ↦ g y) (pullback.condition (f := 𝒰.f a) (g := 𝒰.f b))
        simp only [Scheme.Hom.comp_apply] at hy
        change (W a).ι _ = (W b).ι _ at hy
        have ha : (W a).ι (pullback.fst (𝒰.f a) (𝒰.f b) y) ∈ (W a : Set Z) := by
          rw [← Scheme.Opens.range_ι]
          exact ⟨_, rfl⟩
        have hb : (W b).ι (pullback.snd (𝒰.f a) (𝒰.f b) y) ∈ (W b : Set Z) := by
          rw [← Scheme.Opens.range_ι]
          exact ⟨_, rfl⟩
        rw [hy] at ha
        cases a <;> cases b
        · exact hab rfl
        · exact (show _ ∉ U from ha) hb
        · exact (show _ ∉ U from hb) ha
        · exact hab rfl
      exact isInitialOfIsEmpty.hom_ext _ _
  have hgl (b : 𝒰.I₀) : 𝒰.f b ≫ 𝒰.glueMorphisms f hf = f b :=
    Scheme.Cover.ι_glueMorphisms 𝒰 f hf b
  have hs : 𝒰.glueMorphisms f hf ≫ constantSchemeHom Z E = 𝟙 Z := by
    refine 𝒰.hom_ext _ _ fun b ↦ ?_
    rw [Category.comp_id, ← Category.assoc, hgl]
    change ((W b).ι ≫ constantSchemeι Z E ⟨b⟩) ≫ _ = (W b).ι
    rw [Category.assoc, constantSchemeι_hom, Category.comp_id]
  obtain ⟨⟨e⟩, he⟩ := h ⟨𝒰.glueMorphisms f hf, hs⟩
  have he' : constantSchemeι Z E ⟨e⟩ = 𝒰.glueMorphisms f hf := congrArg Subtype.val he
  have hb (b : Bool) :
      (W b).ι ≫ constantSchemeι Z E ⟨e⟩ = (W b).ι ≫ constantSchemeι Z E ⟨b⟩ := by
    rw [he']
    exact hgl b
  cases e
  · left
    have : IsEmpty (W true) := isEmpty_of_comp_constantSchemeι_eq Z E (W true).ι
      (fun h ↦ absurd (congrArg ULift.down h) (by decide)) (hb true)
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hz ↦ this.false ⟨z, hz⟩
  · right
    have : IsEmpty (W false) := isEmpty_of_comp_constantSchemeι_eq Z E (W false).ι
      (fun h ↦ absurd (congrArg ULift.down h) (by decide)) (hb false)
    ext z
    simp only [Set.mem_univ, iff_true]
    by_contra hz
    exact this.false ⟨z, hz⟩

/-- The global sections of an étale sheaf, as a function of the sheaf, send isomorphisms to
bijections. -/
def etaleSectionsEquivOfIso {G G' : Sheaf Z.smallEtaleTopology (Type u)} (i : G ≅ G') :
    G.obj.obj (op (Etale.top Z)) ≃ G'.obj.obj (op (Etale.top Z)) :=
  (((sheafSections Z.smallEtaleTopology (Type u)).obj (op (Etale.top Z))).mapIso i).toEquiv

/-- The global sections of the constant sheaf with value `E` are the sections of the constant
`Z`-scheme `∐_{e ∈ E} Z` (`Scheme.constantSheafIsoYoneda`). -/
def etaleConstantSheafSectionsEquiv (E : Type u) :
    ((constantSheaf Z.smallEtaleTopology (Type u)).obj E).obj.obj (op (Etale.top Z)) ≃
      {s : Z ⟶ constantScheme Z E // s ≫ constantSchemeHom Z E = 𝟙 Z} :=
  (etaleSectionsEquivOfIso Z (constantSheafIsoYoneda Z E)).trans
    { toFun φ := ⟨φ.left, by simpa [Etale.top] using MorphismProperty.Over.w φ⟩
      invFun s := MorphismProperty.Over.homMk s.1 (by simpa [Etale.top] using s.2) trivial
      left_inv φ := MorphismProperty.Over.Hom.ext rfl
      right_inv s := rfl }

/-- **Connectedness from the cardinality of `H⁰`**: if for every set `E` the global sections of
the constant étale sheaf with value `E` on `Z` are in bijection with `E` (by any bijection), then
`Z` is nonempty and connected. (Only `E = ∅` and `E = Bool` are used.) -/
theorem connectedSpace_of_forall_nonempty_equiv
    (h : ∀ E : Type u, Nonempty
      (((constantSheaf Z.smallEtaleTopology (Type u)).obj E).obj.obj (op (Etale.top Z)) ≃ E)) :
    ConnectedSpace Z := by
  have hsec (E : Type u) :
      Nonempty ({s : Z ⟶ constantScheme Z E // s ≫ constantSchemeHom Z E = 𝟙 Z} ≃ E) := by
    obtain ⟨e⟩ := h E
    exact ⟨(etaleConstantSheafSectionsEquiv Z E).symm.trans e⟩
  have hne : Nonempty Z := by
    by_contra hZ
    rw [not_nonempty_iff] at hZ
    obtain ⟨e⟩ := hsec PEmpty
    exact (e ⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _⟩).elim
  have hinj : Function.Injective (constantSchemeSection Z (ULift.{u} Bool)) := by
    intro a b hab
    by_contra hab'
    obtain ⟨z⟩ := hne
    have := isEmpty_of_comp_constantSchemeι_eq Z _ (𝟙 Z) hab'
      (by simpa [constantSchemeSection] using congrArg Subtype.val hab)
    exact this.false z
  obtain ⟨e⟩ := hsec (ULift.{u} Bool)
  have : Finite {s : Z ⟶ constantScheme Z (ULift.{u} Bool) //
      s ≫ constantSchemeHom Z (ULift.{u} Bool) = 𝟙 Z} := Finite.of_equiv _ e.symm
  exact connectedSpace_of_surjective_constantSchemeSection Z
    (hinj.bijective_of_nat_card_le (Nat.card_congr e).le).2

end ConstantSections

section StalkConverse

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
  (w : h ≫ f = f' ≫ g) (F : Sheaf X.smallEtaleTopology (Type u)) {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y')

/-- **Restriction to the strict localizations from the stalk of the base change morphism**
(converse of `Scheme.bijective_sheafFiber_etaleBaseChangeMap_of_bijective`): for a commutative
square `h ≫ f = f' ≫ g` with `f` and `f'` quasi-compact and quasi-separated, if the stalk at `ȳ'`
of the base change morphism `g^* f_* F ⟶ f'_* h^* F` is bijective, so is the restriction
`Γ(Ỹ ×_Y X, F) ⟶ Γ(Ỹ' ×_{Y'} X', h^* F)`: both sides are the stalks, by SGA 4 VIII 5.2
(`Scheme.Hom.bijective_pushforwardStalkToStrictLocalization`). -/
theorem bijective_etaleSquareRestrict_of_bijective_sheafFiber [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (hb : Function.Bijective ((pointSmallEtale y).sheafFiber.map ((etaleBaseChangeMap w).app F))) :
    Function.Bijective (etaleSquareRestrict F (pullback.snd _ _) (pullback.snd _ _) h
      (strictLocalizationPullbackMap w y) (strictLocalizationPullbackMap_snd w y)) := by
  have hm := f.bijective_pushforwardStalkToStrictLocalization (y ≫ g) F
  have hm' := f'.bijective_pushforwardStalkToStrictLocalization y ((etalePullback h).obj F)
  let e₁ := (sheafFiberEtalePullbackIso g y).app ((etalePushforward f).obj F)
  have he₁ : Function.Bijective e₁.hom := (isIso_iff_bijective _).mp inferInstance
  have key : etaleSquareRestrict F (pullback.snd _ _) (pullback.snd _ _) h
      (strictLocalizationPullbackMap w y) (strictLocalizationPullbackMap_snd w y) ∘
        f.pushforwardStalkToStrictLocalization (y ≫ g) F =
      f'.pushforwardStalkToStrictLocalization y ((etalePullback h).obj F) ∘
        (pointSmallEtale y).sheafFiber.map ((etaleBaseChangeMap w).app F) ∘ e₁.hom := by
    funext a
    obtain ⟨V, v, t, rfl⟩ := (pointSmallEtale (y ≫ g)).toPresheafFiber_jointly_surjective
      (P := ((etalePushforward f).obj F).obj) a
    exact (pushforwardStalkToStrictLocalization_sheafFiber_etaleBaseChangeMap w F y V v t).symm
  rw [← Function.Bijective.of_comp_iff _ hm, key]
  exact hm'.comp (hb.comp he₁)

end StalkConverse

section Milnor

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- **The Milnor fibres of a morphism satisfying base change are connected.** Suppose that for
every base change `f' : X' ⟶ S'` of `f`, every quasi-compact quasi-separated `g : T ⟶ S'` and
every étale sheaf of sets `F` on `T`, the base change morphism `f'^* g_* F ⟶ h_* e^* F` of the
square `X' ×_{S'} T` is an isomorphism. Then for every geometric point `x̄` of `X` and every
geometric point `t̄ : Spec K ⟶ S̃` (`K` separably closed, not necessarily algebraic over the
residue field) of the strict localization `S̃` of `S` at `f(x̄)`, the Milnor fibre
`X̃ ×_{S̃} t̄` is nonempty and connected. Only the base change to `S̃` and `g = t̄` are used. -/
theorem Hom.connectedSpace_milnorFibre_of_forall_isIso_etaleBaseChangeMap
    (hf : ∀ ⦃S' X' : Scheme.{u}⦄ (s : S' ⟶ S) (s' : X' ⟶ X) (f' : X' ⟶ S'),
      IsPullback s' f' f s → ∀ ⦃T Y : Scheme.{u}⦄ (g : T ⟶ S') [QuasiCompact g] [QuasiSeparated g]
        (h : Y ⟶ X') (e : Y ⟶ T) (hsq : IsPullback h e f' g)
        (F : Sheaf T.smallEtaleTopology (Type u)), IsIso ((etaleBaseChangeMap hsq.flip.w).app F))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) {K : Type u} [Field K]
    [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (x ≫ f).strictLocalization) :
    ConnectedSpace ↥(pullback (f.strictLocalizationMap x) t) := by
  -- the base change `f' : X' = X ×_S S̃ ⟶ S̃` and the geometric point `x̄' = (x̄, s̄)` of `X'`
  let σ := (x ≫ f).fromSpecStrictLocalization
  let p := pullback.fst f σ
  let f' := pullback.snd f σ
  let x' : Spec (.of Ω) ⟶ pullback f σ :=
    pullback.lift x (x ≫ f).toSpecStrictLocalization (by simp [σ])
  have hx'p : x' ≫ p = x := pullback.lift_fst _ _ _
  have hx'f' : x' ≫ f' = (x ≫ f).toSpecStrictLocalization := pullback.lift_snd _ _ _
  -- the cartesian square `Y = X' ×_{S̃} Spec K`
  let h := pullback.fst f' t
  let e := pullback.snd f' t
  have hsq : IsPullback h e f' t := IsPullback.of_hasPullback f' t
  -- `P = S̃' ×_{S̃} Spec K` is `Spec K`, hence connected
  have : IsIso (x' ≫ f').fromSpecStrictLocalization := by
    rw [hx'f']
    infer_instance
  have hP : ConnectedSpace ↥(pullback (x' ≫ f').fromSpecStrictLocalization t) :=
    (pullback.snd (x' ≫ f').fromSpecStrictLocalization t).homeomorph.connectedSpace_iff.mpr
      inferInstance
  -- `Γ(P', E) ≃ E` for every set `E`, so `P' = X̃' ×_{X'} Y` is connected
  have hP' : ConnectedSpace ↥(pullback x'.fromSpecStrictLocalization h) := by
    refine connectedSpace_of_forall_nonempty_equiv _ fun E ↦ ?_
    let F := (constantSheaf (Spec (.of K)).smallEtaleTopology (Type u)).obj E
    have hb : Function.Bijective ((pointSmallEtale x').sheafFiber.map
        ((etaleBaseChangeMap hsq.flip.w).app F)) := by
      have := hf σ p f' (IsPullback.of_hasPullback f σ) t h e hsq F
      exact (isIso_iff_bijective _).mp inferInstance
    have hρ := bijective_etaleSquareRestrict_of_bijective_sheafFiber hsq.flip.w F x' hb
    let iP := (etalePullbackConstantSheafIso
      (pullback.snd (x' ≫ f').fromSpecStrictLocalization t)).app E
    let iP' := (etalePullback (pullback.snd x'.fromSpecStrictLocalization h)).mapIso
        ((etalePullbackConstantSheafIso e).app E) ≪≫
      (etalePullbackConstantSheafIso (pullback.snd x'.fromSpecStrictLocalization h)).app E
    exact ⟨(etaleSectionsEquivOfIso _ iP'.symm).trans <| (Equiv.ofBijective _ hρ).symm.trans <|
      (etaleSectionsEquivOfIso _ iP).trans
        (Equiv.ofBijective _ (bijective_constantSheafAdj_unit_app _ E)).symm⟩
  -- the morphism `c : X̃' ⟶ X̃` of strict localizations is flat and local, hence surjective
  have : Flat σ := by
    have : Flat (Spec.map (x ≫ f).toStrictLocalization) := by
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    exact inferInstanceAs (Flat (Spec.map _ ≫ _))
  have : Flat p := MorphismProperty.pullback_fst _ _ inferInstance
  let c := p.strictLocalizationMap x' ≫ (strictLocalizationIsoOfEq hx'p).hom
  have hcx : x'.toSpecStrictLocalization ≫ c = x.toSpecStrictLocalization := by
    simp [c]
  have hc_surj : Surjective c := by
    refine Hom.surjective_of_flat_of_apply_closedPoint c ?_
    rw [← x'.toSpecStrictLocalization_apply (closedPoint Ω), ← Scheme.Hom.comp_apply, hcx,
      toSpecStrictLocalization_apply]
  -- `c` lies over `S̃`
  have hc : c ≫ f.strictLocalizationMap x = x'.fromSpecStrictLocalization ≫ f' := by
    have hpf : x' ≫ p ≫ f = x ≫ f := by rw [← Category.assoc, hx'p]
    have hα := x'.strictLocalizationToField_mem_range (p ≫ f)
    rw [hpf] at hα
    obtain ⟨_, _, huniq⟩ := (x ≫ f).existsUnique_lift_strictLocalization
      x'.strictLocalizationToField (x'.fromSpecStrictLocalization ≫ p ≫ f)
      (by
        change x'.toSpecStrictLocalization ≫ _ = _
        rw [toSpecStrictLocalization_fromSpecStrictLocalization_assoc, hpf]) hα
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨?_, ?_⟩).symm
    · simp [c]
    · change x'.toSpecStrictLocalization ≫ _ = _
      rw [← Category.assoc, hcx, toSpecStrictLocalization_strictLocalizationMap]
    · rw [Category.assoc, ← pullback.condition]
    · change x'.toSpecStrictLocalization ≫ _ = _
      rw [toSpecStrictLocalization_fromSpecStrictLocalization_assoc, hx'f']
  -- `P' ⟶ X̃ ×_{S̃} Spec K` is the base change of `c`, hence surjective
  have houter : IsPullback (pullback.fst x'.fromSpecStrictLocalization h)
      (pullback.snd x'.fromSpecStrictLocalization h ≫ e) (c ≫ f.strictLocalizationMap x) t := by
    rw [hc]
    exact (IsPullback.of_hasPullback x'.fromSpecStrictLocalization h).paste_vert hsq
  let π : pullback x'.fromSpecStrictLocalization h ⟶ pullback (f.strictLocalizationMap x) t :=
    pullback.lift (pullback.fst _ _ ≫ c) (pullback.snd _ _ ≫ e) (by simpa using houter.w)
  have hπ : IsPullback (pullback.fst x'.fromSpecStrictLocalization h) π c
      (pullback.fst (f.strictLocalizationMap x) t) :=
    IsPullback.of_bot (by simpa only [π, pullback.lift_snd] using houter)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ t)
  have : Surjective π := MorphismProperty.of_isPullback (P := @Surjective) hπ hc_surj
  exact π.surjective.connectedSpace π.continuous

/-- **Base-change form ⇒ Milnor-fibre form** (SGA 4 XV 1.11, degree `0`): if base change along
every base change of `f` holds for the direct images of étale sheaves of sets along
quasi-compact quasi-separated morphisms, then `f` is locally `0`-acyclic. -/
theorem Hom.isLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap
    (hf : ∀ ⦃S' X' : Scheme.{u}⦄ (s : S' ⟶ S) (s' : X' ⟶ X) (f' : X' ⟶ S'),
      IsPullback s' f' f s → ∀ ⦃T Y : Scheme.{u}⦄ (g : T ⟶ S') [QuasiCompact g] [QuasiSeparated g]
        (h : Y ⟶ X') (e : Y ⟶ T) (hsq : IsPullback h e f' g)
        (F : Sheaf T.smallEtaleTopology (Type u)), IsIso ((etaleBaseChangeMap hsq.flip.w).app F)) :
    f.IsLocallyZeroAcyclic :=
  fun _ _ _ x _ _ _ t _ ↦ connectedSpace_milnorFibre_of_forall_isIso_etaleBaseChangeMap hf x t

/-- **Base-change form ⇒ Milnor-fibre form, universal version**: under the hypothesis of
`Scheme.Hom.isLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap`, `f` is universally locally
`0`-acyclic (the hypothesis is inherited by the base changes of `f`). -/
theorem Hom.isUniversallyLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap
    (hf : ∀ ⦃S' X' : Scheme.{u}⦄ (s : S' ⟶ S) (s' : X' ⟶ X) (f' : X' ⟶ S'),
      IsPullback s' f' f s → ∀ ⦃T Y : Scheme.{u}⦄ (g : T ⟶ S') [QuasiCompact g] [QuasiSeparated g]
        (h : Y ⟶ X') (e : Y ⟶ T) (hsq : IsPullback h e f' g)
        (F : Sheaf T.smallEtaleTopology (Type u)), IsIso ((etaleBaseChangeMap hsq.flip.w).app F)) :
    f.IsUniversallyLocallyZeroAcyclic := by
  intro S₁ X₁ g₁ g₁' f₁ hsq₁
  refine isLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap ?_
  intro S' X' s s' f' hsq T Y g _ _ h e hsq' F
  exact hf (s ≫ g₁) (s' ≫ g₁') f' (hsq.paste_horiz hsq₁) g h e hsq' F

/-- The base-change form of universal local `0`-acyclicity
(`Scheme.Hom.IsUniversallyZeroAcyclicBaseChange`, no hypothesis on `g`) implies the Milnor-fibre
form (`Scheme.Hom.IsUniversallyLocallyZeroAcyclic`). -/
theorem Hom.IsUniversallyZeroAcyclicBaseChange.isUniversallyLocallyZeroAcyclic
    (hf : f.IsUniversallyZeroAcyclicBaseChange) : f.IsUniversallyLocallyZeroAcyclic :=
  isUniversallyLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap
    fun _ _ s s' f' h₁ _ _ g _ _ h e hsq F ↦ hf s s' f' h₁ g h e hsq F

/-- **The Milnor-fibre and base-change forms of universal local `0`-acyclicity agree** (for flat
`f`, with `g` quasi-compact and quasi-separated in the base-change form): `f` is universally
locally `0`-acyclic if and only if for every base change `f' : X' ⟶ S'` of `f`, every
quasi-compact quasi-separated `g : T ⟶ S'` and every étale sheaf of sets `F` on `T`, the base
change morphism `f'^* g_* F ⟶ h_* e^* F` is an isomorphism. The forward direction is
`Scheme.Hom.IsUniversallyLocallyZeroAcyclic.isIso_etaleBaseChangeMap` (it uses the flatness of
`f`); the converse holds for every `f`. -/
theorem Hom.isUniversallyLocallyZeroAcyclic_iff [Flat f] :
    f.IsUniversallyLocallyZeroAcyclic ↔
      ∀ ⦃S' X' : Scheme.{u}⦄ (s : S' ⟶ S) (s' : X' ⟶ X) (f' : X' ⟶ S'),
        IsPullback s' f' f s → ∀ ⦃T Y : Scheme.{u}⦄ (g : T ⟶ S') [QuasiCompact g]
          [QuasiSeparated g] (h : Y ⟶ X') (e : Y ⟶ T) (hsq : IsPullback h e f' g)
          (F : Sheaf T.smallEtaleTopology (Type u)),
          IsIso ((etaleBaseChangeMap hsq.flip.w).app F) :=
  ⟨fun hf _ _ s s' f' h₁ _ _ g _ _ h e hsq F ↦ hf.isIso_etaleBaseChangeMap s s' f' h₁ g h e hsq F,
    isUniversallyLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap⟩

end Milnor

end AlgebraicGeometry.Scheme
