/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Comma
import SGA.Foundations.Topos.ConservativeExactness
import SGA.Foundations.Topos.LocallyPresentable
import SGA.SGA4.ExposeIV.EpimorphicFamilies
import SGA.SGA4.ExposeIV.Gluing

/-!
# SGA 4, Exposé IV, 9.5.1, 9.5.4 b), 9.5.5, 9.5.8: the topos glued from two topoi

Let `U` and `F` be two topoi and `ρ : U ⥤ F` a functor that keeps finite limits and is accessible.
The triples `(X, Y, X → ρ(Y))`, with `X` in `F` and `Y` in `U`, form a category. It is mathlib's
comma category `Comma (𝟭 F) ρ`. It is a topos (`isGrothendieckTopos_glued`), and it is glued from
`U` and `F`:

* 9.5.8.4, 9.5.8.6: `j^*(X, Y, u) = Y` and `j_*(Y) = (ρ(Y), Y, 1)` (`gluedOpen`);
* 9.5.8.1, 9.5.8.2: `i^*(X, Y, u) = X` and `i_*(X) = (X, 1, X → ρ(1))` (`gluedClosed`);
* 9.5.8.5: `j_!(Y) = (0, Y, 0 → ρ(Y))` (`gluedShriekAdj`);
* `i^* j_* = ρ` (`gluedOpen_gluedClosed`);
* `isGluing_glued`: the conditions of the gluing theorem 9.5.4 a) hold;
* `isEquivalence_gluedOpenFunctor`, `essImage_gluedClosed_iff`: the two parts of the glued topos.

## How the proof goes

The two functors `i^*` and `j^*` keep finite limits and all colimits, and they detect isomorphisms
together. So Giraud's exactness conditions pass from `F` and `U` to the triples. For the small
generating family: every object of `U` is a filtered colimit of objects from a small set, and `ρ`
keeps these colimits if the filtered categories are large enough.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

variable {U : Type max u w} [Category.{w} U] {F : Type max u w} [Category.{w} F] (ρ : U ⥤ F)

/-- IV.9.5.1: the category of triples `(X, Y, X → ρ(Y))`. -/
abbrev Glued : Type (max u w) := Comma (𝟭 F) ρ

section Limits

variable [HasFiniteLimits U] [HasFiniteLimits F] [PreservesFiniteLimits ρ]

instance : PreservesFiniteLimits (Comma.fst (𝟭 F) ρ) where
  preservesFiniteLimits _ _ _ :=
    { preservesLimit := preservesLimit_of_preserves_limit_cone
        (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _) }

instance : PreservesFiniteLimits (Comma.snd (𝟭 F) ρ) where
  preservesFiniteLimits _ _ _ :=
    { preservesLimit := preservesLimit_of_preserves_limit_cone
        (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _) }

end Limits

theorem detectIso_glued : Giraud.DetectIso (Comma.fst (𝟭 F) ρ) (Comma.snd (𝟭 F) ρ) := by
  intro X Y f h₁ h₂
  have : IsIso f.left := h₁
  have : IsIso f.right := h₂
  have e : f = (Comma.isoMk (asIso f.left) (asIso f.right) f.w).hom := by
    ext <;> rfl
  rw [e]
  infer_instance

section Topos

variable [hU : IsTopos U] [hF : IsTopos F]

section Exactness

variable [PreservesFiniteLimits ρ]

/-- IV.9.5.4 b), steps a), b), c) of the proof: the triples satisfy Giraud's exactness conditions.
-/
theorem exactness_glued : Giraud.Exactness.{w} (Glued ρ) :=
  have : PreservesColimitsOfSize.{w, w} (Comma.fst (𝟭 F) ρ) := ⟨inferInstance⟩
  have : PreservesColimitsOfSize.{w, w} (Comma.snd (𝟭 F) ρ) := ⟨inferInstance⟩
  Giraud.Exactness.of_conservative (detectIso_glued ρ) (IsTopos.exactness F) (IsTopos.exactness U)

end Exactness

/-- IV.9.5.4 b), step d) of the proof: if `ρ` is accessible, the triples have a small generating
family. -/
theorem exists_isSeparating_glued [Functor.IsAccessible.{w} ρ] :
    ∃ (ι : Type w) (G : ι → Glued ρ), (ObjectProperty.ofObj G).IsSeparating := by
  -- a regular cardinal that is large enough
  obtain ⟨κ₁, hκ₁⟩ := hU.isGrothendieckTopos.exists_isCardinalLocallyPresentable
  obtain ⟨κ₂, hκ₂⟩ := hF.isGrothendieckTopos.exists_isCardinalLocallyPresentable
  obtain ⟨κ₃, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} ρ
  obtain ⟨κ, hκr, hκ⟩ : ∃ κ : Cardinal.{w}, κ.IsRegular ∧ max (max κ₁ κ₂) κ₃ ≤ κ := by
    refine ⟨Order.succ (max (max (max κ₁ κ₂) κ₃) Cardinal.aleph0),
      Cardinal.isRegular_succ (le_max_right _ _), ?_⟩
    exact (le_max_left _ _).trans (Order.le_succ _)
  have : Fact κ.IsRegular := ⟨hκr⟩
  have := hκ₁ κ (((le_max_left _ _).trans (le_max_left _ _)).trans hκ)
  have := hκ₂ κ (((le_max_right _ _).trans (le_max_left _ _)).trans hκ)
  have : ρ.IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le ρ ((le_max_right _ _).trans hκ)
  have hsmall (A : Type max u w) [Category.{w} A] [HasCardinalFilteredGenerator A κ] :
      ∃ (P : ObjectProperty A) (_ : ObjectProperty.Small.{w} P),
        P.IsCardinalFilteredGenerator κ := by
    obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator A κ
    obtain ⟨Q, hQ, hQP, hPQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
    exact ⟨Q, hQ, hP.of_le_isoClosure hPQ (hQP.trans hP.le_isCardinalPresentable)⟩
  obtain ⟨PU, _, hPU⟩ := hsmall U
  obtain ⟨PF, _, hPF⟩ := hsmall F
  have hsU : PU.IsSeparating := hPU.isStrongGenerator.isSeparating
  have hsF : PF.IsSeparating := hPF.isStrongGenerator.isSeparating
  let IU := Shrink.{w} (Subtype PU)
  let IF := Shrink.{w} (Subtype PF)
  let AU (a : IU) : U := ((equivShrink _).symm a).1
  let AF (a : IF) : F := ((equivShrink _).symm a).1
  have hAU (X : U) (hX : PU X) : ∃ a, AU a = X :=
    ⟨equivShrink _ ⟨X, hX⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩
  have hAF (X : F) (hX : PF X) : ∃ a, AF a = X :=
    ⟨equivShrink _ ⟨X, hX⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩
  let G : IU ⊕ (Σ s : IF × IU, AF s.1 ⟶ ρ.obj (AU s.2)) → Glued ρ
    | Sum.inl a => ⟨⊥_ F, AU a, initial.to _⟩
    | Sum.inr s => ⟨AF s.1.1, AU s.1.2, s.2⟩
  refine ⟨_, G, fun X Y a b hab => ?_⟩
  ext
  · -- the first component
    refine hsF _ _ fun Z hZ t => ?_
    obtain ⟨z, rfl⟩ := hAF Z hZ
    obtain ⟨J, _, _, ⟨pr⟩⟩ := hPU.exists_colimitsOfShape X.right
    have : PreservesColimitsOfShape J ρ := ρ.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have hz : IsCardinalPresentable (AF z) κ := (isCardinalPresentable_iff _ _).1
      (hPF.le_isCardinalPresentable _ hZ)
    obtain ⟨j, v, hv⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
      (isColimitOfPreserves ρ pr.isColimit) (t ≫ X.hom)
    obtain ⟨y, hy⟩ := hAU _ (pr.prop_diag_obj j)
    let v' : AF z ⟶ ρ.obj (AU y) := v ≫ ρ.map (eqToHom hy.symm)
    let m : G (Sum.inr ⟨(z, y), v'⟩) ⟶ X :=
      { left := t
        right := eqToHom hy ≫ pr.ι.app j
        w := by
          change t ≫ X.hom = (v ≫ ρ.map (eqToHom hy.symm)) ≫ ρ.map (eqToHom hy ≫ pr.ι.app j)
          rw [← hv, Category.assoc, ← ρ.map_comp, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
          rfl }
    exact congrArg CommaMorphism.left (hab _ (ObjectProperty.ofObj_apply G (Sum.inr _)) m)
  · -- the second component
    refine hsU _ _ fun Z hZ t => ?_
    obtain ⟨z, rfl⟩ := hAU Z hZ
    let m : G (Sum.inl z) ⟶ X :=
      { left := initial.to _
        right := t
        w := initialIsInitial.hom_ext _ _ }
    exact congrArg CommaMorphism.right (hab _ (ObjectProperty.ofObj_apply G (Sum.inl z)) m)

/-- IV.9.5.4 b) and 9.5.5: let `ρ` be a functor between two topoi that keeps finite limits and is
accessible. The triples `(X, Y, X → ρ(Y))` form a topos. -/
theorem isGrothendieckTopos_glued [PreservesFiniteLimits ρ] [Functor.IsAccessible.{w} ρ] :
    IsGrothendieckTopos.{w} (Glued ρ) := by
  have h := exactness_glued ρ
  exact isGrothendieckTopos_of_giraudConditions
    { hasFiniteLimits := h.hasFiniteLimits
      hasCoproducts := h.hasCoproducts
      coproductsDisjoint := fun _ => ⟨fun X => h.disjoint X⟩
      coproductsUniversal := fun _ X c hc => h.universal X c hc
      equivalenceRelationsUniversallyEffective := fun _ _ p₁ p₂ hp => h.effective p₁ p₂ hp
      exists_isSeparating := exists_isSeparating_glued ρ }

instance [PreservesFiniteLimits ρ] [Functor.IsAccessible.{w} ρ] : IsTopos (Glued ρ) :=
  ⟨isGrothendieckTopos_glued ρ⟩

end Topos

section Functors

/-- IV.9.5.8.6: the functor `j_*`, `Y ↦ (ρ(Y), Y, 1)`. -/
@[simps]
def gluedOpenPushforward : U ⥤ Glued ρ where
  obj Y := ⟨ρ.obj Y, Y, 𝟙 _⟩
  map f := ⟨ρ.map f, f, by simp⟩

/-- `j^*` is left adjoint to `j_*`. -/
def gluedOpenAdj : Comma.snd (𝟭 F) ρ ⊣ gluedOpenPushforward ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun t => ⟨X.hom ≫ ρ.map t, t, Category.comp_id _⟩
          invFun := fun t => t.right
          left_inv := fun _ => rfl
          right_inv := fun t => by
            ext
            · exact t.w.symm.trans (Category.comp_id _)
            · rfl }
      homEquiv_naturality_right := fun {X _ _} f g => by
        ext
        · exact (congrArg (fun t => X.hom ≫ t) (ρ.map_comp f g)).trans (Category.assoc _ _ _).symm
        · rfl }

variable [HasTerminal U]

/-- IV.9.5.8.2: the functor `i_*`, `X ↦ (X, 1, X → ρ(1))`. -/
@[simps]
noncomputable def gluedClosedPushforward [HasTerminal F] [PreservesLimit (Functor.empty.{0} U) ρ] :
    F ⥤ Glued ρ where
  obj X := ⟨X, ⊤_ U, (terminalIsTerminal.isTerminalObj ρ _).from X⟩
  map f := ⟨f, 𝟙 _, (terminalIsTerminal.isTerminalObj ρ _).hom_ext _ _⟩

/-- `i^*` is left adjoint to `i_*`. -/
noncomputable def gluedClosedAdj [HasTerminal F] [PreservesLimit (Functor.empty.{0} U) ρ] :
    Comma.fst (𝟭 F) ρ ⊣ gluedClosedPushforward ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun t => ⟨t, terminal.from _, (terminalIsTerminal.isTerminalObj ρ _).hom_ext _ _⟩
          invFun := fun t => t.left
          left_inv := fun _ => rfl
          right_inv := fun t => by
            ext
            · rfl
            · exact terminalIsTerminal.hom_ext _ _ }
      homEquiv_naturality_right := fun f g => by
        ext
        · rfl
        · exact terminalIsTerminal.hom_ext _ _ }

omit [HasTerminal U] in
/-- IV.9.5.8.5: the functor `j_!`, `Y ↦ (0, Y, 0 → ρ(Y))`. -/
@[simps]
noncomputable def gluedShriek [HasInitial F] : U ⥤ Glued ρ where
  obj Y := ⟨⊥_ F, Y, initial.to _⟩
  map f := ⟨𝟙 _, f, initialIsInitial.hom_ext _ _⟩

omit [HasTerminal U] in
/-- `j_!` is left adjoint to `j^*`. -/
noncomputable def gluedShriekAdj [HasInitial F] : gluedShriek ρ ⊣ Comma.snd (𝟭 F) ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun t => t.right
          invFun := fun t => ⟨initial.to _, t, initialIsInitial.hom_ext _ _⟩
          left_inv := fun t => by
            ext
            · exact initialIsInitial.hom_ext _ _
            · rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun f g => by
        ext
        · exact initialIsInitial.hom_ext _ _
        · rfl }

end Functors

section Morphisms

variable [IsTopos U] [IsTopos F] [PreservesFiniteLimits ρ]

/-- IV.9.5.8.4 and 9.5.8.6: the morphism `j : U → Glued ρ`. -/
noncomputable def gluedOpen : MorphismOfTopoi U (Glued ρ) where
  pushforward := gluedOpenPushforward ρ
  inverseImage := Comma.snd (𝟭 F) ρ
  adj := gluedOpenAdj ρ
  preservesFiniteLimits := inferInstance

/-- IV.9.5.8.1 and 9.5.8.2: the morphism `i : F → Glued ρ`. -/
noncomputable def gluedClosed : MorphismOfTopoi F (Glued ρ) where
  pushforward := gluedClosedPushforward ρ
  inverseImage := Comma.fst (𝟭 F) ρ
  adj := gluedClosedAdj ρ
  preservesFiniteLimits := inferInstance

/-- IV.9.5.4 b): the gluing functor `i^* j_*` of the glued topos is `ρ`. -/
theorem gluedOpen_gluedClosed :
    (gluedOpen ρ).pushforward ⋙ (gluedClosed ρ).inverseImage = ρ := rfl

/-- IV.9.5.4 b): the functors `j_*` and `i_*` are fully faithful, `j^* i_*` sends everything to the
final object, and `i^*`, `j^*` detect isomorphisms together. These are the conditions that give the
gluing theorem 9.5.4 a). -/
theorem isGluing_glued : IsGluing (gluedOpen ρ) (gluedClosed ρ) where
  isIso_counit_i A := inferInstanceAs (IsIso (𝟙 A))
  isIso_counit_j B := inferInstanceAs (IsIso (𝟙 B))
  isIso_map _ := inferInstanceAs (IsIso (𝟙 (⊤_ U)))
  isIso_of_isIso f h₁ h₂ := detectIso_glued ρ f h₁ h₂

/-- IV.9.5.4 b): `j^* i_*` is constant with value the final object. -/
theorem gluedClosed_gluedOpen (X : F) :
    (gluedOpen ρ).inverseImage.obj ((gluedClosed ρ).pushforward.obj X) = ⊤_ U := rfl

/-- IV.9.5.4 b): `j` and `i` are embeddings. -/
theorem isEmbedding_glued : (gluedOpen ρ).IsEmbedding ∧ (gluedClosed ρ).IsEmbedding := by
  constructor
  · refine ⟨⟨fun {X Y} t => ⟨t.right, ?_⟩⟩, ⟨fun {X Y a b} h => congrArg CommaMorphism.right h⟩⟩
    ext
    · exact (Category.id_comp _).symm.trans (t.w.symm.trans (Category.comp_id _))
    · rfl
  · refine ⟨⟨fun {X Y} t => ⟨t.left, ?_⟩⟩, ⟨fun {X Y a b} h => congrArg CommaMorphism.left h⟩⟩
    ext
    · rfl
    · exact terminalIsTerminal.hom_ext _ _

/-- The open of the glued topos: `(0, 1, 0 → ρ(1))`. -/
noncomputable def gluedOpenObject : Glued ρ := (gluedShriek ρ).obj (⊤_ U)

omit [PreservesFiniteLimits ρ] in
/-- IV.9.5.4 b): `(0, 1, 0 → ρ(1))` is an open: all arrows out of it are monomorphisms. -/
theorem mono_gluedOpenObject {T : Glued ρ} (f : gluedOpenObject ρ ⟶ T) : Mono f := ⟨fun a b _ => by
  have hE := IsTopos.exactness F
  ext
  · obtain ⟨hI⟩ := hE.nonempty_isInitial_of_hom (initialIsInitial (C := F)) a.left
    exact hI.hom_ext _ _
  · exact terminalIsTerminal.hom_ext (X := ⊤_ U) _ _⟩

omit [PreservesFiniteLimits ρ] in
/-- IV.9.5.4 b): the functor `Y ↦ (0, Y, 0 → ρ(Y))` to the objects over the open `(0, 1, 0 → ρ(1))`.
-/
noncomputable def gluedOpenFunctor : U ⥤ Over (gluedOpenObject ρ) where
  obj Y := Over.mk ((gluedShriek ρ).map (terminal.from Y))
  map f := Over.homMk ((gluedShriek ρ).map f) (by
    change (gluedShriek ρ).map f ≫ (gluedShriek ρ).map (terminal.from _) = _
    rw [← Functor.map_comp, Subsingleton.elim (f ≫ terminal.from _) (terminal.from _)]
    rfl)

omit [PreservesFiniteLimits ρ] in
/-- IV.9.5.4 b): this functor is an equivalence of `U` with the open subtopos of `(0, 1, 0 → ρ(1))`.
-/
theorem isEquivalence_gluedOpenFunctor : (gluedOpenFunctor ρ).IsEquivalence := by
  have hE := IsTopos.exactness F
  have h₁ : (gluedOpenFunctor ρ).Faithful := ⟨fun {X Y a b} h =>
    congrArg (fun t => t.left.right) h⟩
  have h₂ : (gluedOpenFunctor ρ).Full := ⟨fun {X Y} t => ⟨t.left.right, by
    refine Over.OverMorphism.ext (CommaMorphism.ext ?_ rfl)
    exact (initialIsInitial (C := F)).hom_ext _ _⟩⟩
  have h₃ : (gluedOpenFunctor ρ).EssSurj := ⟨fun (T : Over (gluedOpenObject ρ)) => by
    obtain ⟨hI⟩ := hE.nonempty_isInitial_of_hom (initialIsInitial (C := F)) T.hom.left
    let e : (gluedShriek ρ).obj T.left.right ≅ T.left :=
      Comma.isoMk (initialIsInitial.uniqueUpToIso hI) (Iso.refl _)
        (initialIsInitial.hom_ext _ _)
    refine ⟨T.left.right, ⟨(Over.isoMk e ?_ : (gluedOpenFunctor ρ).obj T.left.right ≅ T)⟩⟩
    ext
    · exact (initialIsInitial (C := F)).hom_ext _ _
    · exact (terminalIsTerminal (C := U)).hom_ext _ _⟩
  exact { }

/-- IV.9.5.4 b): the image of `i_*` consists of the triples `(X, Y, u)` with `Y` final, that is, of
the objects whose restriction to the open is final. So `F` is the closed subtopos that is
complementary to the open (9.3.4). -/
theorem essImage_gluedClosed_iff (T : Glued ρ) : (gluedClosed ρ).pushforward.essImage T ↔
    Nonempty (IsTerminal ((gluedOpen ρ).inverseImage.obj T)) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨terminalIsTerminal.ofIso ((gluedOpen ρ).inverseImage.mapIso e)⟩
  · rintro ⟨hT⟩
    have hT' : IsTerminal T.right := hT
    let e : (gluedClosedPushforward ρ).obj T.left ≅ T :=
      Comma.isoMk (Iso.refl T.left) ((terminalIsTerminal (C := U)).uniqueUpToIso hT')
        ((hT'.isTerminalObj ρ _).hom_ext _ _)
    exact ⟨T.left, ⟨e⟩⟩

end Morphisms

end SGA.SGA4.ExposeIV
