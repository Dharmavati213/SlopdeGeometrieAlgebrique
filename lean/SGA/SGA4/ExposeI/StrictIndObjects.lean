/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Limits.Preserves.Presheaf
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Subfunctor.Image
import SGA.SGA4.ExposeI.GeneratingFamilies

/-!
# SGA 4 I 8.3.1, 8.3.3, 8.12.1–8.12.5: strict ind-objects

A presheaf `F` is strictly ind-representable if it is the colimit of representable presheaves `X_i`
over a small directed ordered set, with monomorphisms `X_i → X_j`.

* I 8.3.1: ind-representable functors are left exact; 8.3.3 (iii), (iii bis).
* I 8.12.1: the maps `X_i → X_j` are monomorphisms if and only if the maps `X_i → F` are.
* I 8.12.2, 8.12.2.3: the criterion with all representable subfunctors.
* I 8.12.3, 8.12.4: minimal pairs.
* I 8.12.5: left exact functors with enough minimal pairs.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type u} [Category.{v} C]

/-! ### 8.12.1: strict ind-objects -/

/-- I.8.12.1: the map `X_i → F` is a monomorphism for all `i` if and only if the maps `X_i → X_j`
are monomorphisms. -/
theorem mono_ι_iff_mono_map {I : Type v} [SmallCategory I] [IsFiltered I] {K : I ⥤ C}
    {F : Cᵒᵖ ⥤ Type v} {ι : K ⋙ yoneda ⟶ (Functor.const I).obj F}
    (h : IsColimit (Cocone.mk F ι)) :
    (∀ i, Mono (ι.app i)) ↔ ∀ ⦃i j : I⦄ (t : i ⟶ j), Mono (K.map t) := by
  constructor
  · intro hι i j t
    have e : yoneda.map (K.map t) ≫ ι.app j = ι.app i :=
      (ι.naturality t).trans (Category.comp_id _)
    have : Mono (yoneda.map (K.map t) ≫ ι.app j) := by rw [e]; exact hι i
    have : Mono (yoneda.map (K.map t)) := mono_of_mono _ (ι.app j)
    exact yoneda.mono_of_mono_map this
  · intro hK i
    rw [NatTrans.mono_iff_mono_app]
    intro X
    rw [mono_iff_injective]
    intro a b hab
    obtain ⟨j, s, t, hst⟩ := (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves ((evaluation _ _).obj X) h)).1 hab
    have hst' : (a : unop X ⟶ K.obj i) ≫ K.map s = b ≫ K.map t := hst
    have := hK (s ≫ IsFiltered.coeqHom s t)
    rw [← cancel_mono (K.map (s ≫ IsFiltered.coeqHom s t))]
    conv_rhs => rw [IsFiltered.coeq_condition]
    rw [K.map_comp, K.map_comp, reassoc_of% hst']

/-- I.8.12.1: `F` is strictly ind-representable if it is ind-represented by a strict ind-object: a
system `(X_i)` indexed by a small directed ordered set (here: a preorder), with monomorphisms
`X_i → X_j`. -/
def IsStrictlyIndRepresentable (F : Cᵒᵖ ⥤ Type v) : Prop :=
  ∃ (I : Type v) (_ : Preorder I) (_ : IsFiltered I) (K : I ⥤ C)
    (ι : K ⋙ yoneda ⟶ (Functor.const I).obj F),
    (∀ ⦃i j : I⦄ (t : i ⟶ j), Mono (K.map t)) ∧ Nonempty (IsColimit (Cocone.mk F ι))

/-! ### 8.12.2: representable subfunctors -/

/-- I.8.12.1.1: the arrows `X → F` that are monomorphisms. -/
def isMonoProperty (F : Cᵒᵖ ⥤ Type v) : ObjectProperty (CostructuredArrow yoneda F) :=
  fun x ↦ Mono x.hom

/-- I.8.12.1.1: the category of representable subfunctors of `F`. -/
abbrev RepresentableSubfunctors (F : Cᵒᵖ ⥤ Type v) : Type (max u v) :=
  (isMonoProperty F).FullSubcategory

variable {F : Cᵒᵖ ⥤ Type v}

instance : Quiver.IsThin (RepresentableSubfunctors F) := fun x y ↦ ⟨fun a b ↦ by
  refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (yoneda.map_injective ?_))
  have := y.property
  have : Mono y.obj.hom := this
  rw [← cancel_mono y.obj.hom]
  exact (CostructuredArrow.w a.hom).trans (CostructuredArrow.w b.hom).symm⟩

variable (F) in
/-- The cocone of all representable subfunctors. -/
def subfunctorsCocone :
    Cocone ((isMonoProperty F).ι ⋙ CostructuredArrow.proj yoneda F ⋙ yoneda) where
  pt := F
  ι := { app := fun x ↦ x.obj.hom
         naturality := fun _ _ t ↦
          (CostructuredArrow.w t.hom).trans (Category.comp_id _).symm }

/-- A small directed ordered set that is cofinal in the representable subfunctors. -/
theorem exists_preorder_final (E : Type u) [Category.{v} E] [Quiver.IsThin E] [IsFiltered E]
    [FinallySmall.{v} E] : ∃ (I : Type v) (_ : Preorder I) (_ : IsFiltered I) (G : I ⥤ E),
      G.Final := by
  obtain ⟨s, hs, h⟩ := (finallySmall_iff_exists_small_weakly_terminal_set E).1 inferInstance
  let I := Shrink.{v} s
  let g (i : I) : E := ((equivShrink s).symm i).1
  let _ : Preorder I :=
    { le := fun a b ↦ Nonempty (g a ⟶ g b)
      le_refl := fun a ↦ ⟨𝟙 _⟩
      le_trans := fun a b c ⟨f⟩ ⟨k⟩ ↦ ⟨f ≫ k⟩ }
  let G : I ⥤ E :=
    { obj := g
      map := fun t ↦ (leOfHom t).some
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hg (x : E) : ∃ i, Nonempty (x ⟶ g i) := by
    obtain ⟨j, hj, hx⟩ := h x
    exact ⟨equivShrink s ⟨j, hj⟩, by simpa [g] using hx⟩
  have : Nonempty I := ⟨(hg IsFiltered.nonempty.some).choose⟩
  have : IsDirectedOrder I := ⟨fun a b ↦ by
    obtain ⟨i, ⟨t⟩⟩ := hg (IsFiltered.max (g a) (g b))
    exact ⟨i, ⟨IsFiltered.leftToMax _ _ ≫ t⟩, ⟨IsFiltered.rightToMax _ _ ≫ t⟩⟩⟩
  exact ⟨I, inferInstance, inferInstance, G, Functor.final_of_exists_of_isFiltered _ hg
    fun {d c} s s' ↦ ⟨c, 𝟙 c, by rw [Subsingleton.elim s s']⟩⟩

/-- I.8.12.2: `F` is strictly ind-representable if and only if the category of its representable
subfunctors is filtered and cofinally small (SGA: "essentially small", see I 8.1.8), and `F` is its
colimit. -/
theorem isStrictlyIndRepresentable_iff : IsStrictlyIndRepresentable F ↔
    IsFiltered (RepresentableSubfunctors F) ∧ FinallySmall.{v} (RepresentableSubfunctors F) ∧
      Nonempty (IsColimit (subfunctorsCocone F)) := by
  constructor
  · rintro ⟨I, _, _, K, ι, hK, ⟨h⟩⟩
    have hι := (mono_ι_iff_mono_map h).2 hK
    let G : I ⥤ RepresentableSubfunctors F :=
      (isMonoProperty F).lift ((Cocone.mk F ι).toCostructuredArrow ⋙ CostructuredArrow.pre K _ _)
        hι
    have hG : G.Final := by
      refine Functor.final_of_exists_of_isFiltered _ (fun x ↦ ?_)
        (fun {d c} s s' ↦ ⟨c, 𝟙 c, by rw [Subsingleton.elim s s']⟩)
      obtain ⟨i, a, ha⟩ := Types.jointly_surjective _
        (isColimitOfPreserves ((evaluation _ _).obj (op x.obj.left)) h) (yonedaEquiv x.obj.hom)
      refine ⟨i, ⟨ObjectProperty.homMk (CostructuredArrow.homMk a ?_)⟩⟩
      refine yonedaEquiv.injective (Eq.trans ?_ ha)
      change (ι.app i).app (op x.obj.left) (𝟙 x.obj.left ≫ a) = _
      rw [Category.id_comp]
      rfl
    exact ⟨IsFiltered.of_final G, FinallySmall.mk' G,
      ⟨Functor.Final.isColimitWhiskerEquiv G _ h⟩⟩
  · rintro ⟨_, _, ⟨h⟩⟩
    obtain ⟨I, _, _, G, _⟩ := exists_preorder_final (RepresentableSubfunctors F)
    let K : I ⥤ C := G ⋙ (isMonoProperty F).ι ⋙ CostructuredArrow.proj yoneda F
    let ι : K ⋙ yoneda ⟶ (Functor.const I).obj F := ((subfunctorsCocone F).whisker G).ι
    have hι : IsColimit (Cocone.mk F ι) :=
      (Functor.Final.isColimitWhiskerEquiv G (subfunctorsCocone F)).symm h
    exact ⟨I, inferInstance, inferInstance, K, ι,
      (mono_ι_iff_mono_map hι).1 fun i ↦ (G.obj i).property, ⟨hι⟩⟩

/-- A category without parallel arrows is essentially small if every object is isomorphic to a
member of a small family. -/
theorem essentiallySmall_of_thin {E : Type u} [Category.{v} E] [Quiver.IsThin E] {ι : Type w}
    [Small.{v} ι] (g : ι → E) (h : ∀ x, ∃ i, Nonempty (g i ≅ x)) : EssentiallySmall.{v} E := by
  rw [essentiallySmall_iff_of_thin]
  refine small_of_surjective (f := fun i ↦ toSkeleton (g i)) fun x ↦ ?_
  obtain ⟨i, ⟨e⟩⟩ := h ((fromSkeleton E).obj x)
  exact ⟨i, (congr_toSkeleton_of_iso e).trans (toSkeleton_fromSkeleton_obj x)⟩

/-- I.8.12.2, last assertion: if the subobjects of every object of `C` form a small set, and `F` is
strictly ind-representable, then its representable subfunctors form a small set. -/
theorem IsStrictlyIndRepresentable.essentiallySmall [WellPowered.{v} C]
    (hF : IsStrictlyIndRepresentable F) : EssentiallySmall.{v} (RepresentableSubfunctors F) := by
  obtain ⟨_, _, -⟩ := isStrictlyIndRepresentable_iff.1 hF
  obtain ⟨I, _, _, G, hG⟩ := exists_preorder_final (RepresentableSubfunctors F)
  have hm (p : Σ i : I, Subobject (G.obj i).obj.left) :
      Mono (yoneda.map p.2.arrow ≫ (G.obj p.1).obj.hom) :=
    have : Mono (G.obj p.1).obj.hom := (G.obj p.1).property
    mono_comp _ _
  refine essentiallySmall_of_thin (ι := Σ i : I, Subobject (G.obj i).obj.left)
    (fun p ↦ ⟨CostructuredArrow.mk (yoneda.map p.2.arrow ≫ (G.obj p.1).obj.hom), hm p⟩) fun x ↦ ?_
  obtain ⟨i, ⟨t⟩⟩ := (G.final_iff_of_isFiltered.1 hG).1 x
  have ht : yoneda.map t.hom.left ≫ (G.obj i).obj.hom = x.obj.hom := CostructuredArrow.w t.hom
  have : Mono t.hom.left := by
    have hx : Mono x.obj.hom := x.property
    have : Mono (yoneda.map t.hom.left ≫ (G.obj i).obj.hom) := by rwa [ht]
    have : Mono (yoneda.map t.hom.left) := mono_of_mono _ (G.obj i).obj.hom
    exact yoneda.mono_of_mono_map this
  refine ⟨⟨i, Subobject.mk t.hom.left⟩, ⟨(isMonoProperty F).isoMk
    (CostructuredArrow.isoMk (Subobject.underlyingIso t.hom.left) ?_)⟩⟩
  change yoneda.map _ ≫ x.obj.hom = yoneda.map _ ≫ (G.obj i).obj.hom
  rw [← ht, ← Category.assoc, ← Functor.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

/-- Let `F` be the colimit of presheaves `K_i`, over any category of indices, small or not. Every
element of `F(X)` comes from some `K_i(X)`. -/
theorem exists_app_eq_of_isColimit {E : Type*} [Category* E] {K : E ⥤ Cᵒᵖ ⥤ Type v} {c : Cocone K}
    (hc : IsColimit c) {X : Cᵒᵖ} (x : c.pt.obj X) : ∃ (i : E) (y : (K.obj i).obj X),
      (c.ι.app i).app X y = x := by
  let G : Subfunctor c.pt := ⨆ i, Subfunctor.range (c.ι.app i)
  have hG (i : E) : Subfunctor.range (c.ι.app i) ≤ G :=
    le_iSup (fun i ↦ Subfunctor.range (c.ι.app i)) i
  let d : Cocone K :=
    { pt := G.toFunctor
      ι := { app := fun i ↦ Subfunctor.lift (c.ι.app i) (hG i)
             naturality := fun i j t ↦ by
              rw [← cancel_mono G.ι]
              simp } }
  have h : hc.desc d ≫ G.ι = 𝟙 c.pt := hc.hom_ext fun i ↦ by
    rw [hc.fac_assoc, Category.comp_id]
    exact Subfunctor.lift_ι _ (hG i)
  have hx : x ∈ G.obj X := by
    have := ((hc.desc d).app X x).2
    have e : ((hc.desc d).app X x).1 = x := congr_arg (fun f : c.pt ⟶ c.pt ↦ f.app X x) h
    rwa [e] at this
  simpa [G] using hx

/-- I.8.12.2.3: in I.8.12.2 it is not necessary to ask that the category of representable
subfunctors is cofinally small, if `C/F` has a small cofinal set of objects. -/
theorem isStrictlyIndRepresentable_of_finallySmall [IsFiltered (RepresentableSubfunctors F)]
    (h : IsColimit (subfunctorsCocone F))
    (hs : ∃ (s : Set (CostructuredArrow yoneda F)) (_ : Small.{v} s),
      ∀ x, ∃ y ∈ s, Nonempty (x ⟶ y)) : IsStrictlyIndRepresentable F := by
  refine isStrictlyIndRepresentable_iff.2 ⟨inferInstance, ?_, ⟨h⟩⟩
  obtain ⟨s, _, hs⟩ := hs
  have key (x : CostructuredArrow yoneda F) : ∃ y : RepresentableSubfunctors F,
      Nonempty (x ⟶ y.obj) := by
    obtain ⟨y, a, ha⟩ := exists_app_eq_of_isColimit h (yonedaEquiv x.hom)
    refine ⟨y, ⟨CostructuredArrow.homMk a (yonedaEquiv.injective (Eq.trans ?_ ha))⟩⟩
    change y.obj.hom.app (op x.left) (𝟙 x.left ≫ a) = _
    rw [Category.id_comp]
    rfl
  choose g hg using key
  refine (finallySmall_iff_exists_small_weakly_terminal_set _).2
    ⟨Set.range fun x : s ↦ g x.1, inferInstance, fun x ↦ ?_⟩
  obtain ⟨y, hy, ⟨t⟩⟩ := hs x.obj
  exact ⟨g y, ⟨⟨y, hy⟩, rfl⟩, ⟨ObjectProperty.homMk (t ≫ (hg y).some)⟩⟩

/-! ### 8.12.3, 8.12.4: minimal pairs -/

/-- I.8.12.3: a map `u : X → F` is minimal if every strict epimorphism `X → X'` through which `u`
factors is an isomorphism. (Strict epimorphisms are mathlib's effective epimorphisms.) -/
def IsMinimalPair {X : C} (u : yoneda.obj X ⟶ F) : Prop :=
  ∀ ⦃X' : C⦄ (p : X ⟶ X') (u' : yoneda.obj X' ⟶ F), EffectiveEpi p → yoneda.map p ≫ u' = u →
    IsIso p

/-- A presheaf that turns cokernels into kernels: a map `X → F` that agrees on two arrows `Y → X`
factors through their cokernel. -/
theorem exists_fac_coequalizer [HasCoequalizers C] [PreservesLimitsOfShape WalkingParallelPair F]
    {X Y : C} (u : yoneda.obj X ⟶ F) (a b : Y ⟶ X) (h : yoneda.map a ≫ u = yoneda.map b ≫ u) :
    ∃ u' : yoneda.obj (coequalizer a b) ⟶ F, yoneda.map (coequalizer.π a b) ≫ u' = u := by
  have w : (coequalizer.π a b).op ≫ a.op = (coequalizer.π a b).op ≫ b.op := by
    rw [← op_comp, ← op_comp, coequalizer.condition]
  have hl : IsLimit (Fork.ofι (coequalizer.π a b).op w) :=
    Cofork.isColimitOfπEquivIsLimitOp _ _ _ w rfl (coequalizerIsCoequalizer a b)
  have hab : F.map a.op (yonedaEquiv u) = F.map b.op (yonedaEquiv u) := by
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, h]
  obtain ⟨x, hx, -⟩ := Types.unique_of_type_equalizer _ _ (isLimitForkMapOfIsLimit F w hl)
    (yonedaEquiv u) hab
  refine ⟨yonedaEquiv.symm x, yonedaEquiv.injective ?_⟩
  rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact hx

/-- I.8.12.4 a): suppose that `C` has cokernels of pairs of arrows and that `F` turns them into
kernels. Then a minimal map `X → F` is a monomorphism. -/
theorem IsMinimalPair.mono [HasCoequalizers C] [PreservesLimitsOfShape WalkingParallelPair F]
    {X : C} {u : yoneda.obj X ⟶ F} (hu : IsMinimalPair u) : Mono u := by
  rw [NatTrans.mono_iff_mono_app]
  intro Y
  rw [mono_iff_injective]
  intro a b hab
  have h : yoneda.map (a : unop Y ⟶ X) ≫ u = yoneda.map (b : unop Y ⟶ X) ≫ u := by
    refine yonedaEquiv.injective ?_
    change u.app Y (𝟙 (unop Y) ≫ a) = u.app Y (𝟙 (unop Y) ≫ b)
    rwa [Category.id_comp, Category.id_comp]
  obtain ⟨u', hu'⟩ := exists_fac_coequalizer u a b h
  have := hu (coequalizer.π a b) u' inferInstance hu'
  exact (cancel_mono (coequalizer.π (a : unop Y ⟶ X) b)).1 (coequalizer.condition _ _)

/-- I.8.12.4 a), converse: if `C` has fibre products, a monomorphism `X → F` is minimal. -/
theorem isMinimalPair_of_mono [HasPullbacks C] {X : C} (u : yoneda.obj X ⟶ F) [Mono u] :
    IsMinimalPair u := by
  intro X' p u' hp hu
  have h : pullback.fst p p = pullback.snd p p := by
    refine yoneda.map_injective ((cancel_mono u).1 ?_)
    rw [← hu, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      pullback.condition]
  have : Mono p := ⟨fun {Z} a b hab ↦ by
    rw [← pullback.lift_fst a b hab, h, pullback.lift_snd]⟩
  exact isIso_of_mono_of_strongEpi p

variable (F) in
/-- The condition of I.8.12.4 b) and I.8.12.5 b): every map `X → F` factors through a minimal
one. -/
def HasEnoughMinimalPairs : Prop :=
  ∀ ⦃X : C⦄ (u : yoneda.obj X ⟶ F), ∃ (X' : C) (f : X ⟶ X') (u' : yoneda.obj X' ⟶ F),
    IsMinimalPair u' ∧ yoneda.map f ≫ u' = u

/-- If every map `X → F` factors through a representable subfunctor, the representable subfunctors
are cofinal in `C/F`. -/
theorem final_ι_of_exists [IsFiltered (CostructuredArrow yoneda F)]
    (h : ∀ x : CostructuredArrow yoneda F, ∃ y, isMonoProperty F y ∧ Nonempty (x ⟶ y)) :
    IsFiltered (RepresentableSubfunctors F) ∧ (isMonoProperty F).ι.Final := by
  have h' (x : CostructuredArrow yoneda F) : ∃ y : RepresentableSubfunctors F,
      Nonempty (x ⟶ (isMonoProperty F).ι.obj y) := by
    obtain ⟨y, hy, ht⟩ := h x
    exact ⟨⟨y, hy⟩, ht⟩
  exact ⟨IsFiltered.of_exists_of_isFiltered_of_fullyFaithful _ h',
    Functor.final_of_exists_of_isFiltered_of_fullyFaithful _ h'⟩

/-- I.8.12.4 b): suppose that `C` has finite colimits. If `F` is left exact and every map `X → F`
factors through a minimal one, then the representable subfunctors of `F` form a filtered category,
and `F` is their colimit. -/
theorem isFiltered_representableSubfunctors [HasFiniteColimits C] [PreservesFiniteLimits F]
    (hF : HasEnoughMinimalPairs F) : IsFiltered (RepresentableSubfunctors F) ∧
      Nonempty (IsColimit (subfunctorsCocone F)) := by
  have := isFiltered_costructuredArrow_yoneda_of_preservesFiniteLimits F
  obtain ⟨h₁, h₂⟩ := final_ι_of_exists (F := F) fun x ↦ by
    obtain ⟨X', f, u', hu', hf⟩ := hF x.hom
    exact ⟨CostructuredArrow.mk u', hu'.mono, ⟨CostructuredArrow.homMk f hf⟩⟩
  exact ⟨h₁, ⟨(Functor.Final.isColimitWhiskerEquiv (isMonoProperty F).ι _).symm
    (Presheaf.isColimitTautologicalCocone F)⟩⟩

/-- A presheaf `F` is left exact if `C/F` is filtered. The category `C` need not be small. -/
theorem preservesFiniteLimits_of_isFiltered [IsFiltered (CostructuredArrow yoneda F)] :
    PreservesFiniteLimits F := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ (Types.isLimit_iff _).2 fun s hs ↦ ?_⟩⟩⟩
  have hw {x y : CostructuredArrow yoneda F} (t : x ⟶ y) :
      F.map t.left.op (yonedaEquiv y.hom) = yonedaEquiv x.hom := by
    rw [yonedaEquiv_naturality, CostructuredArrow.w t]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · let D : Jᵒᵖ ⥤ CostructuredArrow yoneda F :=
      { obj := fun j ↦ CostructuredArrow.mk (yonedaEquiv.symm (s j.unop))
        map := fun {i j} f ↦ CostructuredArrow.homMk (K.map f.unop).unop
          (yonedaEquiv.injective (by
            rw [← yonedaEquiv_naturality]
            change F.map (K.map f.unop) (yonedaEquiv (yonedaEquiv.symm (s j.unop))) =
              yonedaEquiv (yonedaEquiv.symm (s i.unop))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hs f.unop))
        map_id := fun j ↦ CostructuredArrow.hom_ext _ _ (by simp)
        map_comp := fun f g ↦ CostructuredArrow.hom_ext _ _ (by simp) }
    let t := IsFiltered.cocone D
    let d : Cone K :=
      { pt := op t.pt.left
        π := { app := fun j ↦ (t.ι.app (op j)).left.op
               naturality := fun i j f ↦ by
                have := congrArg CommaMorphism.left (t.w f.op)
                have h : (K.map f).unop ≫ (t.ι.app (op i)).left = (t.ι.app (op j)).left := this
                change 𝟙 _ ≫ _ = _ ≫ _
                rw [Category.id_comp, ← h]
                rfl } }
    refine ⟨F.map (hc.lift d) (yonedaEquiv t.pt.hom), fun j ↦ ?_⟩
    change F.map (c.π.app j) (F.map (hc.lift d) _) = _
    rw [← Functor.map_comp_apply, hc.fac]
    exact (hw (t.ι.app (op j))).trans (Equiv.apply_symm_apply _ _)
  · intro z z' hz hz'
    let A : CostructuredArrow yoneda F := CostructuredArrow.mk (yonedaEquiv.symm z)
    let B : CostructuredArrow yoneda F := CostructuredArrow.mk (yonedaEquiv.symm z')
    let X (j : J) : CostructuredArrow yoneda F := CostructuredArrow.mk (yonedaEquiv.symm (s j))
    let a (j : J) : X j ⟶ A := CostructuredArrow.homMk (c.π.app j).unop (yonedaEquiv.injective (by
      rw [← yonedaEquiv_naturality]
      change F.map (c.π.app j) (yonedaEquiv (yonedaEquiv.symm z)) =
        yonedaEquiv (yonedaEquiv.symm (s j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hz j))
    let b (j : J) : X j ⟶ B := CostructuredArrow.homMk (c.π.app j).unop (yonedaEquiv.injective (by
      rw [← yonedaEquiv_naturality]
      change F.map (c.π.app j) (yonedaEquiv (yonedaEquiv.symm z')) =
        yonedaEquiv (yonedaEquiv.symm (s j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hz' j))
    obtain ⟨l, r, t, ht⟩ := IsFiltered.wideSpan fun j ↦
      IsFiltered.coeqHom (a j ≫ IsFiltered.leftToMax A B) (b j ≫ IsFiltered.rightToMax A B)
    let α : A ⟶ l := IsFiltered.leftToMax A B ≫ r
    let β : B ⟶ l := IsFiltered.rightToMax A B ≫ r
    have h (j : J) : a j ≫ α = b j ≫ β := by
      simp only [α, β]
      rw [← ht j, ← Category.assoc, IsFiltered.coeq_condition_assoc, Category.assoc]
    have hl : α.left.op = β.left.op := by
      refine hc.hom_ext fun j ↦ ?_
      exact congrArg (fun f ↦ f.left.op) (h j)
    have e₁ : F.map α.left.op (yonedaEquiv l.hom) = z := (hw α).trans (Equiv.apply_symm_apply _ _)
    have e₂ : F.map β.left.op (yonedaEquiv l.hom) = z' := (hw β).trans (Equiv.apply_symm_apply _ _)
    rw [← e₁, ← e₂, hl]

/-- I.8.12.4 b), converse: suppose that `C` has finite colimits and fibre products. If the
representable subfunctors of `F` form a filtered category, and `F` is their colimit, then `F` is
left exact and every map `X → F` factors through a minimal one. -/
theorem hasEnoughMinimalPairs_of_isColimit [HasPullbacks C] [HasFiniteColimits C]
    [IsFiltered (RepresentableSubfunctors F)] (h : IsColimit (subfunctorsCocone F)) :
    PreservesFiniteLimits F ∧ HasEnoughMinimalPairs F := by
  have key (x : CostructuredArrow yoneda F) : ∃ y : RepresentableSubfunctors F,
      Nonempty (x ⟶ y.obj) := by
    obtain ⟨y, a, ha⟩ := exists_app_eq_of_isColimit h (yonedaEquiv x.hom)
    refine ⟨y, ⟨CostructuredArrow.homMk a (yonedaEquiv.injective (Eq.trans ?_ ha))⟩⟩
    change y.obj.hom.app (op x.left) (𝟙 x.left ≫ a) = _
    rw [Category.id_comp]
    rfl
  constructor
  · have : (isMonoProperty F).ι.Final := by
      refine Functor.final_of_exists_of_isFiltered _ key fun {d c} s s' ↦ ⟨c, 𝟙 c, ?_⟩
      refine CostructuredArrow.hom_ext _ _ (congrArg (· ≫ 𝟙 _) (yoneda.map_injective ?_))
      have : Mono c.obj.hom := c.property
      rw [← cancel_mono c.obj.hom]
      exact (CostructuredArrow.w s).trans (CostructuredArrow.w s').symm
    have := IsFiltered.of_final (isMonoProperty F).ι
    exact preservesFiniteLimits_of_isFiltered
  · intro X u
    obtain ⟨y, ⟨t⟩⟩ := key (CostructuredArrow.mk u)
    have : Mono y.obj.hom := y.property
    exact ⟨y.obj.left, t.left, y.obj.hom, isMinimalPair_of_mono _, CostructuredArrow.w t⟩

/-- I.8.12.4 c): suppose that `C` has a small subcategory that generates by strict epimorphisms. If
the representable subfunctors of `F` form a filtered category, they form a small set. (SGA says
"generating"; its proof needs more when `C` has no fibre products.) -/
theorem essentiallySmall_representableSubfunctors {P : ObjectProperty C}
    [ObjectProperty.Small.{v} P] (hP : GeneratesByStrictEpi P)
    [IsFiltered (RepresentableSubfunctors F)] :
    EssentiallySmall.{v} (RepresentableSubfunctors F) := by
  let S (x : RepresentableSubfunctors F) : Set (Σ T : Subtype P, F.obj (op T.1)) :=
    {p | ∃ g : p.1.1 ⟶ x.obj.left, yoneda.map g ≫ x.obj.hom = yonedaEquiv.symm p.2}
  have key (x y : RepresentableSubfunctors F) (hxy : S x ⊆ S y) : Nonempty (x ⟶ y) := by
    have hx : Mono x.obj.hom := x.property
    have hy : Mono y.obj.hom := y.property
    have h (G : C) (hG : P G) (f : G ⟶ x.obj.left) : ∃ g : G ⟶ y.obj.left,
        yoneda.map g ≫ y.obj.hom = yoneda.map f ≫ x.obj.hom := by
      obtain ⟨g, hg⟩ := hxy (a := ⟨⟨G, hG⟩, yonedaEquiv (yoneda.map f ≫ x.obj.hom)⟩)
        ⟨f, (Equiv.symm_apply_apply _ _).symm⟩
      exact ⟨g, hg.trans (Equiv.symm_apply_apply _ _)⟩
    choose g hg using h
    have huniq {G : C} (a b : G ⟶ y.obj.left)
        (hab : yoneda.map a ≫ y.obj.hom = yoneda.map b ≫ y.obj.hom) : a = b :=
      yoneda.map_injective ((cancel_mono y.obj.hom).1 hab)
    obtain ⟨t, ht, -⟩ := hP.existsUnique_desc (X := x.obj.left) (Y := y.obj.left)
      (fun G hG f ↦ g G hG f) fun G G' hG hG' a f ↦ huniq _ _ (by
        rw [hg, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hg])
    let z := IsFiltered.max x y
    let a : x ⟶ z := IsFiltered.leftToMax x y
    let b : y ⟶ z := IsFiltered.rightToMax x y
    have hz : Mono z.obj.hom := z.property
    have hab : t ≫ b.hom.left = a.hom.left := by
      refine hP.isSeparating _ _ fun G hG f ↦ ?_
      rw [reassoc_of% ht hG f]
      refine yoneda.map_injective ((cancel_mono z.obj.hom).1 ?_)
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        CostructuredArrow.w a.hom, CostructuredArrow.w b.hom, hg]
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk t ?_)⟩
    rw [← CostructuredArrow.w b.hom, ← Category.assoc, ← Functor.map_comp, hab,
      CostructuredArrow.w a.hom]
  rw [essentiallySmall_iff_of_thin]
  refine small_of_injective (f := fun x ↦ S ((fromSkeleton _).obj x)) fun x y hxy ↦ ?_
  obtain ⟨a⟩ := key _ _ hxy.le
  obtain ⟨b⟩ := key _ _ hxy.ge
  have := congr_toSkeleton_of_iso (X := (fromSkeleton (RepresentableSubfunctors F)).obj x)
    (Y := (fromSkeleton _).obj y) ⟨a, b, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at this

/-- I.8.12.5, sufficiency: suppose that `C` has finite colimits and a small subcategory that
generates by strict epimorphisms. If `F` is left exact and every map `X → F` factors through a
minimal one, then `F` is strictly ind-representable. -/
theorem isStrictlyIndRepresentable_of_hasEnoughMinimalPairs [HasFiniteColimits C]
    {P : ObjectProperty C} [ObjectProperty.Small.{v} P] (hP : GeneratesByStrictEpi P)
    [PreservesFiniteLimits F] (hF : HasEnoughMinimalPairs F) : IsStrictlyIndRepresentable F := by
  obtain ⟨_, h⟩ := isFiltered_representableSubfunctors hF
  have := essentiallySmall_representableSubfunctors (F := F) hP
  exact isStrictlyIndRepresentable_iff.2 ⟨inferInstance, finallySmall_of_essentiallySmall _, h⟩

/-- I.8.12.5, necessity: suppose that `C` has finite colimits and fibre products. If `F` is strictly
ind-representable, it is left exact and every map `X → F` factors through a minimal one. -/
theorem IsStrictlyIndRepresentable.hasEnoughMinimalPairs [HasFiniteColimits C] [HasPullbacks C]
    (hF : IsStrictlyIndRepresentable F) : PreservesFiniteLimits F ∧ HasEnoughMinimalPairs F := by
  obtain ⟨_, _, ⟨h⟩⟩ := isStrictlyIndRepresentable_iff.1 hF
  exact hasEnoughMinimalPairs_of_isColimit h

/-! ### 8.3.1, 8.3.3: ind-representable and left exact functors -/

/-- I.8.3.1: an ind-representable presheaf is left exact. -/
theorem preservesFiniteLimits_of_isIndObject (hF : IsIndObject F) : PreservesFiniteLimits F := by
  obtain ⟨_, -⟩ := (Limits.isIndObject_iff F).1 hF
  exact preservesFiniteLimits_of_isFiltered

/-- I.8.3.3, (i) ⇔ (iii): if `C` has finite colimits, `F` is ind-representable if and only if it is
left exact and `C/F` has a small cofinal set of objects. -/
theorem isIndObject_iff_of_hasFiniteColimits [HasFiniteColimits C] : IsIndObject F ↔
    PreservesFiniteLimits F ∧ ∃ (s : Set (CostructuredArrow yoneda F)) (_ : Small.{v} s),
      ∀ x, ∃ y ∈ s, Nonempty (x ⟶ y) := by
  constructor
  · intro hF
    obtain ⟨_, hs⟩ := (Limits.isIndObject_iff F).1 hF
    exact ⟨preservesFiniteLimits_of_isFiltered,
      (finallySmall_iff_exists_small_weakly_terminal_set _).1 hs⟩
  · rintro ⟨_, hs⟩
    have := isFiltered_costructuredArrow_yoneda_of_preservesFiniteLimits F
    exact (Limits.isIndObject_iff F).2
      ⟨inferInstance, (finallySmall_iff_exists_small_weakly_terminal_set _).2 hs⟩

/-- A presheaf that turns sums of two objects into products: two maps `X → F`, `Y → F` come from
one map `X ⨿ Y → F`. -/
theorem exists_fac_coprod [HasBinaryCoproducts C] [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {X Y : C} (u : yoneda.obj X ⟶ F) (v : yoneda.obj Y ⟶ F) :
    ∃ w : yoneda.obj (X ⨿ Y) ⟶ F,
      yoneda.map coprod.inl ≫ w = u ∧ yoneda.map coprod.inr ≫ w = v := by
  have hl : IsLimit (BinaryFan.mk (coprod.inl : X ⟶ X ⨿ Y).op (coprod.inr : Y ⟶ X ⨿ Y).op) :=
    BinaryFan.IsLimit.mk _ (fun f g ↦ (coprod.desc f.unop g.unop).op)
      (fun f g ↦ Quiver.Hom.unop_inj (coprod.inl_desc _ _))
      (fun f g ↦ Quiver.Hom.unop_inj (coprod.inr_desc _ _)) fun f g m h₁ h₂ ↦
      Quiver.Hom.unop_inj (coprod.hom_ext
        ((congrArg Quiver.Hom.unop h₁).trans (coprod.inl_desc _ _).symm)
        ((congrArg Quiver.Hom.unop h₂).trans (coprod.inr_desc _ _).symm))
  let s : ∀ j, (pair (op X) (op Y) ⋙ F).obj j := fun j ↦ match j with
    | ⟨.left⟩ => yonedaEquiv u
    | ⟨.right⟩ => yonedaEquiv v
  have hs : s ∈ (pair (op X) (op Y) ⋙ F).sections := by
    rintro ⟨i⟩ ⟨j⟩ ⟨⟨h⟩⟩
    exact congr_arg (fun f : (pair (op X) (op Y) ⋙ F).obj ⟨i⟩ ⟶ (pair (op X) (op Y) ⋙ F).obj ⟨i⟩ ↦
      f (s ⟨i⟩)) ((pair (op X) (op Y) ⋙ F).map_id ⟨i⟩)
  obtain ⟨x, hx, -⟩ := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves F hl⟩ s hs
  refine ⟨yonedaEquiv.symm x, yonedaEquiv.injective ?_, yonedaEquiv.injective ?_⟩
  · rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact hx ⟨.left⟩
  · rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact hx ⟨.right⟩

/-- I.8.3.3, (iii bis) ⇒ (i): suppose that `C` has sums of two objects and cokernels of pairs of
arrows. If `F` turns them into products and kernels, `C/F` is not empty and has a small cofinal set
of objects, then `F` is ind-representable. (The converse follows from I.8.3.1.) -/
theorem isIndObject_of_preserves [HasBinaryCoproducts C] [HasCoequalizers C]
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [PreservesLimitsOfShape WalkingParallelPair F] [Nonempty (CostructuredArrow yoneda F)]
    (hs : ∃ (s : Set (CostructuredArrow yoneda F)) (_ : Small.{v} s),
      ∀ x, ∃ y ∈ s, Nonempty (x ⟶ y)) : IsIndObject F := by
  have : IsFiltered (CostructuredArrow yoneda F) :=
    { cocone_objs := fun x y ↦ by
        obtain ⟨w, hl, hr⟩ := exists_fac_coprod x.hom y.hom
        exact ⟨CostructuredArrow.mk w, CostructuredArrow.homMk coprod.inl hl,
          CostructuredArrow.homMk coprod.inr hr, trivial⟩
      cocone_maps := fun x y a b ↦ by
        obtain ⟨w, hw⟩ := exists_fac_coequalizer y.hom a.left b.left
          ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
        exact ⟨CostructuredArrow.mk w, CostructuredArrow.homMk (coequalizer.π _ _) hw,
          CostructuredArrow.hom_ext _ _ (coequalizer.condition a.left b.left)⟩ }
  exact (Limits.isIndObject_iff F).2
    ⟨inferInstance, (finallySmall_iff_exists_small_weakly_terminal_set _).2 hs⟩

end SGA.SGA4.ExposeI
