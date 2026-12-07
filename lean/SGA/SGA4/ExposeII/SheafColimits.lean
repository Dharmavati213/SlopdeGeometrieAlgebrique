/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Limits
import SGA.SGA4.ExposeI.SetLimits

/-!
# SGA 4, Exposé II, 4.3 and 4.5.1: colimits and equivalence relations of sheaves of sets

Let `(C, J)` be a site on which presheaves of sets can be made into sheaves.

* 4.3 (1): every colimit of sheaves is universal, that is, stable under base change.
* 4.3 (2): every epimorphic family of sheaves is universal effective epimorphic. We treat families
  through their sum, so the statement is about one epimorphism.
* 4.3 (3): every equivalence relation of sheaves is universally effective.
* 4.5.1: sums of sheaves are disjoint. This is for families of any small size.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

section Presheaves

variable {C : Type u} [Category.{v} C] {R X : Cᵒᵖ ⥤ Type w} (p₁ p₂ : R ⟶ X)

/-- The quotient of a presheaf of sets by a relation, object by object. -/
def presheafQuotient : Cᵒᵖ ⥤ Type w where
  obj U := Quot (TypeCat.Rel.ofPair (p₁.app U) (p₂.app U))
  map f := ↾Quot.map (X.map f) fun _ _ ⟨r, h₁, h₂⟩ => ⟨R.map f r, by
    rw [← h₁]; exact congrArg (fun t => t r) (p₁.naturality f), by
    rw [← h₂]; exact congrArg (fun t => t r) (p₂.naturality f)⟩
  map_id _ := by
    ext x
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    change Quot.mk _ (X.map (𝟙 _) x) = Quot.mk _ x
    rw [X.map_id]
    rfl
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    change Quot.mk _ (X.map (f ≫ g) x) = Quot.mk _ (X.map g (X.map f x))
    rw [X.map_comp]
    rfl

/-- The map to the quotient. -/
def presheafQuotientπ : X ⟶ presheafQuotient p₁ p₂ where
  app _ := ↾Quot.mk _
  naturality _ _ _ := rfl

theorem presheafQuotient_w : p₁ ≫ presheafQuotientπ p₁ p₂ = p₂ ≫ presheafQuotientπ p₁ p₂ := by
  ext U r
  exact Quot.sound ⟨r, rfl, rfl⟩

/-- An element of the relation is known from its two projections. -/
theorem ext_of_jointlyMono [JointlyMono₂ p₁ p₂] {U : Cᵒᵖ} {r r' : R.obj U}
    (h₁ : p₁.app U r = p₁.app U r') (h₂ : p₂.app U r = p₂.app U r') : r = r' := by
  have hm : Mono (FunctorToTypes.prod.lift p₁ p₂) := ⟨fun a b hab =>
    JointlyMono₂.right_cancellation (p₁ := p₁) (p₂ := p₂) a b
      (congrArg (fun t => t ≫ FunctorToTypes.prod.fst) hab)
      (congrArg (fun t => t ≫ FunctorToTypes.prod.snd) hab)⟩
  have := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm U)
  exact this (Prod.ext h₁ h₂)

/-- An equivalence relation of presheaves is an equivalence relation at every object. -/
theorem equivalence_app [he : IsEquivalenceRelation p₁ p₂] (U : Cᵒᵖ) :
    Equivalence (TypeCat.Rel.ofPair (p₁.app U) (p₂.app U)) := by
  obtain ⟨⟨e⟩⟩ := he
  refine ⟨fun x => ⟨e.r.app U x, ?_, ?_⟩, ?_, ?_⟩
  · exact congrArg (fun t => t.app U x) e.reflexivity₁
  · exact congrArg (fun t => t.app U x) e.reflexivity₂
  · rintro x y ⟨r, rfl, rfl⟩
    exact ⟨e.s.app U r, congrArg (fun t => t.app U r) e.symmetry₁,
      congrArg (fun t => t.app U r) e.symmetry₂⟩
  · rintro x y z ⟨r, rfl, hr⟩ ⟨r', hr', rfl⟩
    have hp : IsPullback (e.c.fst) (e.c.snd) p₂ p₁ := ⟨⟨e.c.condition⟩, ⟨e.isLimit.ofIsoLimit
      (PullbackCone.eta e.c)⟩⟩
    obtain ⟨q, hq₁, hq₂⟩ := Types.exists_of_isPullback (hp.map ((evaluation _ _).obj U)) r r'
      (hr.trans hr'.symm)
    refine ⟨e.t.app U q, ?_, ?_⟩
    · exact (congrArg (fun t => t.app U q) e.transitivity₁).trans (congrArg (p₁.app U) hq₁)
    · exact (congrArg (fun t => t.app U q) e.transitivity₂).trans (congrArg (p₂.app U) hq₂)

/-- The quotient of a presheaf by an equivalence relation is the cokernel of the two
projections. -/
theorem isPushout_presheafQuotient [he : IsEquivalenceRelation p₁ p₂] :
    IsPushout p₁ p₂ (presheafQuotientπ p₁ p₂) (presheafQuotientπ p₁ p₂) := by
  obtain ⟨⟨e⟩⟩ := he
  have hdiag {Z : Cᵒᵖ ⥤ Type w} (a b : X ⟶ Z) (h : p₁ ≫ a = p₂ ≫ b) : a = b := by
    rw [← Category.id_comp a, ← e.reflexivity₁, Category.assoc, h, ← Category.assoc,
      e.reflexivity₂, Category.id_comp]
  refine ⟨⟨presheafQuotient_w p₁ p₂⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => { app := fun U => ↾Quot.lift (s.inl.app U) ?_, naturality := ?_ }) ?_ ?_ ?_⟩⟩
  · rintro x y ⟨r, rfl, rfl⟩
    have h := s.condition
    rw [← hdiag _ _ h] at h
    exact congrArg (fun t => t.app U r) h
  · intro U V f
    ext x
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    exact congrArg (fun t => t x) (s.inl.naturality f)
  · intro s
    rfl
  · intro s
    exact Eq.trans (b := s.inl) rfl (hdiag _ _ s.condition)
  · intro s m h₁ h₂
    ext U x
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    exact congrArg (fun t => t.app U x) h₁

/-- A presheaf of sets with an equivalence relation: the relation is the kernel pair of the map to
the quotient. -/
theorem isKernelPair_presheafQuotient [IsEquivalenceRelation p₁ p₂] :
    IsKernelPair (presheafQuotientπ p₁ p₂) p₁ p₂ := by
  have he : IsEquivalenceRelation p₁ p₂ := inferInstance
  have hm : JointlyMono₂ p₁ p₂ := he.1.some.toReflexiveRelation.toJointlyMono₂
  refine ⟨⟨presheafQuotient_w p₁ p₂⟩, ⟨evaluationJointlyReflectsLimits _ fun U =>
    (isLimitMapConePullbackConeEquiv _ _).symm ?_⟩⟩
  refine ((Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩).isLimit
  · exact congrArg (fun t => t.app U) (presheafQuotient_w p₁ p₂)
  · intro r r' h
    exact ext_of_jointlyMono p₁ p₂ h.1 h.2
  · intro x y h
    exact ((equivalence_app p₁ p₂ U).quot_mk_eq_iff x y).1 h

end Presheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J (Type w)]

/-- II.4.3 (1): every colimit of sheaves of sets is universal, that is, stable under base change.
(The index category `I` is one over which sets have colimits, for example a small category.) -/
theorem sheaf_isUniversalColimit {I : Type u'} [Category.{v'} I] [HasColimitsOfShape I (Type w)]
    {F : I ⥤ Sheaf J (Type w)} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c := by
  let F' : I ⥤ Cᵒᵖ ⥤ Type w := F ⋙ sheafToPresheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  have h := IsUniversalColimit.map_reflective adj
    (ExposeI.presheaf_isUniversalColimit (colimit.isColimit F'))
  -- `F` is the sheaf associated with its presheaf
  let e : F ≅ F' ⋙ presheafToSheaf J (Type w) :=
    (Functor.rightUnitor F).symm ≪≫
      Functor.isoWhiskerLeft F (asIso adj.counit).symm ≪≫ (Functor.associator _ _ _).symm
  have h' := h.precompose_isIso e.hom
  exact h'.of_iso (h'.isColimit.uniqueUpToIso hc)

/-- Epimorphisms of sheaves of sets are stable under base change. -/
theorem sheaf_epi_of_isPullback {P X Y Z : Sheaf J (Type w)} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [hf : Epi f] : Epi snd := by
  rw [← Sheaf.isLocallySurjective_iff_epi] at hf ⊢
  refine ⟨fun {U} y => ?_⟩
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J f.hom (g.hom.app (op U) y))
  rintro V i ⟨x, hx⟩
  have hp := (h.map (sheafToPresheaf J (Type w))).map ((evaluation _ _).obj (op V))
  obtain ⟨q, -, hq⟩ := Types.exists_of_isPullback hp x (Y.obj.map i.op y)
    (hx.trans (congrArg (fun t => t y) (g.hom.naturality i.op)).symm)
  exact ⟨q, hq⟩

/-- II.4.3 (2), for one epimorphism: every epimorphism of sheaves of sets is effective, and stays so
after any base change. For a family, apply this to the sum of the family: a family of arrows is
epimorphic if and only if the arrow from its sum is an epimorphism. -/
theorem sheaf_universally_effectiveEpi {X Y : Sheaf J (Type w)} (f : X ⟶ Y) [Epi f] :
    MorphismProperty.universally (fun _ _ f => EffectiveEpi f) f := by
  intro X' Y' g' g f' h
  have : Epi f' := sheaf_epi_of_isPullback J h.flip
  exact (isRegularEpi_iff_effectiveEpi f').1 (IsRegularEpiCategory.regularEpiOfEpi f')

/-- Sheafification does not change sheaves, as a natural isomorphism. -/
noncomputable def sheafifyIso (F : Sheaf J (Type w)) :
    (presheafToSheaf J (Type w)).obj F.obj ≅ F :=
  asIso ((sheafificationAdjunction J (Type w)).counit.app F)

theorem sheafifyIso_naturality {F G : Sheaf J (Type w)} (f : F ⟶ G) :
    (presheafToSheaf J (Type w)).map f.hom ≫ (sheafifyIso J G).hom =
      (sheafifyIso J F).hom ≫ f :=
  (sheafificationAdjunction J (Type w)).counit.naturality f

omit [HasSheafify J (Type w)] in
/-- An equivalence relation of sheaves is one of presheaves. -/
theorem isEquivalenceRelation_presheaf {R X : Sheaf J (Type w)} (p₁ p₂ : R ⟶ X)
    [he : IsEquivalenceRelation p₁ p₂] : IsEquivalenceRelation p₁.hom p₂.hom := by
  obtain ⟨⟨e⟩⟩ := he
  have hj : JointlyMono₂ p₁ p₂ := e.toReflexiveRelation.toJointlyMono₂
  have hm : Mono (prod.lift p₁ p₂) := ⟨fun a b hab => hj.right_cancellation a b
    (by simpa using congrArg (fun t => t ≫ prod.fst) hab)
    (by simpa using congrArg (fun t => t ≫ prod.snd) hab)⟩
  let F := sheafToPresheaf J (Type w)
  have hj' : JointlyMono₂ (F.map p₁) (F.map p₂) := ⟨fun Y a b h₁ h₂ => by
    have hm' : Mono (F.map (prod.lift p₁ p₂)) := inferInstance
    rw [← cancel_mono (F.map (prod.lift p₁ p₂))]
    have hl := isLimitOfHasBinaryProductOfPreservesLimit F X X
    refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
    · change (a ≫ F.map _) ≫ F.map prod.fst = (b ≫ F.map _) ≫ F.map prod.fst
      rw [Category.assoc, Category.assoc, ← F.map_comp, prod.lift_fst, h₁]
    · change (a ≫ F.map _) ≫ F.map prod.snd = (b ≫ F.map _) ≫ F.map prod.snd
      rw [Category.assoc, Category.assoc, ← F.map_comp, prod.lift_snd, h₂]⟩
  exact ⟨⟨{ __ := e.toReflexiveRelation.map F
            __ := e.toSymmetricRelation.map F
            __ := e.toTransitiveRelation.map F }⟩⟩

/-- II.4.3 (3): every equivalence relation of sheaves of sets is universally effective: it is the
kernel pair of an effective epimorphism, which stays one after any base change. -/
theorem sheaf_isUniversallyEffectiveEquivalenceRelation {R X : Sheaf J (Type w)} (p₁ p₂ : R ⟶ X)
    [he : IsEquivalenceRelation p₁ p₂] : IsUniversallyEffectiveEquivalenceRelation p₁ p₂ := by
  have he' := isEquivalenceRelation_presheaf J p₁ p₂
  let a := presheafToSheaf J (Type w)
  let π := presheafQuotientπ p₁.hom p₂.hom
  let eR := sheafifyIso J R
  let eX := sheafifyIso J X
  let q : X ⟶ a.obj (presheafQuotient p₁.hom p₂.hom) := eX.inv ≫ a.map π
  have h₁ : a.map p₁.hom ≫ eX.hom = eR.hom ≫ p₁ := sheafifyIso_naturality J p₁
  have h₂ : a.map p₂.hom ≫ eX.hom = eR.hom ≫ p₂ := sheafifyIso_naturality J p₂
  have hq : a.map π ≫ 𝟙 _ = eX.hom ≫ q := by simp [q]
  have hk : IsKernelPair q p₁ p₂ :=
    ((isKernelPair_presheafQuotient p₁.hom p₂.hom).map a).of_iso eR eX eX (Iso.refl _) h₁ h₂ hq hq
  have hp : IsPushout p₁ p₂ q q :=
    ((isPushout_presheafQuotient p₁.hom p₂.hom).map a).of_iso eR eX eX (Iso.refl _) h₁ h₂ hq hq
  obtain ⟨⟨e⟩⟩ := he
  let e' : EffectiveEquivalenceRelation p₁ p₂ :=
    { e with B := _, π := q, isKernelPair := hk, isPushout := hp }
  have : IsRegularEpi e'.π := ⟨⟨Cofork.IsColimit.regularEpi e'.isCoequalizer⟩⟩
  have : Epi e'.π := inferInstance
  exact ⟨⟨{ e' with universally_effectiveEpi_π := sheaf_universally_effectiveEpi J e'.π }⟩⟩

section Sums

variable {ι : Type w} (X : ι → Cᵒᵖ ⥤ Type w)

/-- The sum of a family of presheaves of sets. -/
def presheafSigma : Cᵒᵖ ⥤ Type w where
  obj U := Σ i, (X i).obj U
  map f := ↾fun x => ⟨x.1, (X x.1).map f x.2⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (X x.1).map (𝟙 U) x.2⟩ : Σ i, (X i).obj U) = x
    rw [(X x.1).map_id]
    rfl
  map_comp {U V W} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (X x.1).map (f ≫ g) x.2⟩ : Σ i, (X i).obj W) = ⟨x.1, _⟩
    rw [(X x.1).map_comp]
    rfl

/-- The inclusion of a summand. -/
def presheafSigmaι (i : ι) : X i ⟶ presheafSigma X where
  app _ := ↾fun x => ⟨i, x⟩
  naturality _ _ _ := rfl

variable {X} in
/-- A map out of a sum of presheaves. -/
def presheafSigmaDesc {Y : Cᵒᵖ ⥤ Type w} (f : ∀ i, X i ⟶ Y) : presheafSigma X ⟶ Y where
  app U := ↾fun x => (f x.1).app U x.2
  naturality _ _ g := by
    ext x
    exact congrArg (fun t => t x.2) ((f x.1).naturality g)

theorem presheafSigma_hom_ext {Y : Cᵒᵖ ⥤ Type w} {f g : presheafSigma X ⟶ Y}
    (h : ∀ i, presheafSigmaι X i ≫ f = presheafSigmaι X i ≫ g) : f = g := by
  ext U x
  exact congrArg (fun t => t.app U x.2) (h x.1)

instance mono_presheafSigmaι (i : ι) : Mono (presheafSigmaι X i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y h
  have h' : (⟨i, x⟩ : Σ i, (X i).obj U) = ⟨i, y⟩ := h
  exact eq_of_heq (Sigma.mk.inj h').2

/-- The empty presheaf. -/
def emptyPresheaf (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ Type w :=
  (Functor.const _).obj PEmpty

/-- The empty presheaf is initial. -/
def isInitialEmptyPresheaf : IsInitial (emptyPresheaf.{w} C) :=
  IsInitial.ofUniqueHom (fun Y => { app := fun U => ↾fun x => x.elim
                                    naturality := fun _ _ _ => by ext x; exact x.elim })
    fun Y m => by
      ext U x
      exact (show PEmpty from x).elim

/-- Two different summands do not meet. -/
theorem isPullback_presheafSigmaι {i j : ι} (hij : i ≠ j) :
    IsPullback (isInitialEmptyPresheaf.to (X i)) (isInitialEmptyPresheaf.to (X j))
      (presheafSigmaι X i) (presheafSigmaι X j) := by
  refine ⟨⟨isInitialEmptyPresheaf.hom_ext _ _⟩, ⟨evaluationJointlyReflectsLimits _ fun U =>
    (isLimitMapConePullbackConeEquiv _ _).symm ?_⟩⟩
  refine ((Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩).isLimit
  · ext x
    exact (show PEmpty from x).elim
  · intro x
    exact (show PEmpty from x).elim
  · intro x y h
    exact (hij (congrArg Sigma.fst h)).elim

variable {J} (F : ι → Sheaf J (Type w))

/-- The sum of a family of sheaves. -/
noncomputable abbrev sheafSigmaPt : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (presheafSigma fun i => (F i).obj)

/-- The inclusion of a summand in the sum of a family of sheaves. -/
noncomputable def sheafSigmaι (i : ι) : F i ⟶ sheafSigmaPt F :=
  (sheafifyIso J (F i)).inv ≫
    (presheafToSheaf J (Type w)).map (presheafSigmaι (fun i => (F i).obj) i)

variable {F} in
/-- A map out of a sum of sheaves. -/
noncomputable def sheafSigmaDesc {G : Sheaf J (Type w)} (f : ∀ i, F i ⟶ G) : sheafSigmaPt F ⟶ G :=
  (presheafToSheaf J (Type w)).map (presheafSigmaDesc fun i => (f i).hom) ≫ (sheafifyIso J G).hom

theorem sheafSigmaι_desc {G : Sheaf J (Type w)} (f : ∀ i, F i ⟶ G) (i : ι) :
    sheafSigmaι F i ≫ sheafSigmaDesc f = f i := by
  have h : presheafSigmaι (fun i => (F i).obj) i ≫
    presheafSigmaDesc (fun i => (f i).hom) = (f i).hom := rfl
  rw [sheafSigmaι, sheafSigmaDesc, Category.assoc, ← Functor.map_comp_assoc, h,
    sheafifyIso_naturality, Iso.inv_hom_id_assoc]

theorem sheafSigma_hom_ext {G : Sheaf J (Type w)} {f g : sheafSigmaPt F ⟶ G}
    (h : ∀ i, sheafSigmaι F i ≫ f = sheafSigmaι F i ≫ g) : f = g := by
  refine ((sheafificationAdjunction J (Type w)).homEquiv _ _).injective ?_
  refine presheafSigma_hom_ext _ fun i => ?_
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  congr 1
  have hi := h i
  rw [sheafSigmaι, Category.assoc, Category.assoc, cancel_epi] at hi
  exact hi

/-- The sum of a family of sheaves is a sum. -/
noncomputable def isColimitSheafSigma :
    IsColimit (Cofan.mk (sheafSigmaPt F) (sheafSigmaι F)) :=
  Cofan.IsColimit.mk _ (fun s => sheafSigmaDesc s.inj) (fun s i => sheafSigmaι_desc F s.inj i)
    fun s _ hm => sheafSigma_hom_ext F fun i => (hm i).trans (sheafSigmaι_desc F s.inj i).symm

end Sums

/-- II.4.5.1: small sums of sheaves of sets are disjoint. (They are universal by 4.3 (1).) -/
theorem sheaf_coproductDisjoint {ι : Type w} (F : ι → Sheaf J (Type w)) : CoproductDisjoint F := by
  let a := presheafToSheaf J (Type w)
  have hmono (i : ι) : Mono ((Cofan.mk (sheafSigmaPt F) (sheafSigmaι F)).inj i) := by
    change Mono ((sheafifyIso J (F i)).inv ≫ a.map (presheafSigmaι (fun i => (F i).obj) i))
    infer_instance
  have hpb {i j : ι} (hij : i ≠ j) : IsPullback
      (a.map (isInitialEmptyPresheaf.to (F i).obj) ≫ (sheafifyIso J (F i)).hom)
      (a.map (isInitialEmptyPresheaf.to (F j).obj) ≫ (sheafifyIso J (F j)).hom)
      (sheafSigmaι F i) (sheafSigmaι F j) := by
    refine ((isPullback_presheafSigmaι (fun i => (F i).obj) hij).map a).of_iso (Iso.refl _)
      (sheafifyIso J (F i)) (sheafifyIso J (F j)) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · rw [sheafSigmaι, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · rw [sheafSigmaι, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  exact CoproductDisjoint.of_cofan (isColimitSheafSigma F) (fun hij => (hpb hij).cone)
    (fun hij => (hpb hij).isLimit) fun hij => isInitialEmptyPresheaf.isInitialObj a _

end SGA.SGA4.ExposeII
