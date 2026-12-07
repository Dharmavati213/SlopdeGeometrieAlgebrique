/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIII.Functoriality
import SGA.SGA4.ExposeIV.CanonicalTopology
import SGA.SGA4.ExposeVI.SitesOfCoherentTopoi

/-!
# SGA 4, Exposé III, 1.2, 1.4, 1.6, 1.9.3, 3.3–3.6 and 4.1: continuous functors, induced topologies

* 1.2, (i) ⇔ (ii) ⇔ (iii), for one arrow in (iii). 1.4: `u^s(ε(X)) = ε(u(X))`.
* 1.6: if `u` keeps fibre products, it is continuous if and only if it keeps covering families.
* 1.9.3: a functor that keeps covering families and is not continuous.
* 3.3, 3.4: the induced topology, if `u` keeps fibre products.
* 3.5: the topology of a small site is induced by its topos of sheaves.
* 3.6, 3.6.1: the coarsest topology for which given functors are continuous.
* 4.1, (ii) ⇒ (i): if restriction to a full subcategory is an equivalence on sheaves, then every
  object is covered by objects of the subcategory.
-/

universe t w v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

section Continuous

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- III.1.2, (i) ⇔ (ii): `u` is continuous if and only if, for every covering sieve `R` of an object
`X`, the map `u_! R → u(X)` is bicovering. -/
theorem isContinuous_iff_W [LocallySmall.{max u₁ v₁ u₂ v₂} C] (u : C ⥤ D)
    (G : (Cᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂)) ⥤ Dᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂))
    (adj : G ⊣ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max u₁ v₁ u₂ v₂))).obj u.op) :
    u.IsContinuous J K ↔ ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X →
      K.W (G.map (Sieve.shrinkFunctor.{max u₁ v₁ u₂ v₂} S).ι) := by
  rw [← Functor.le_inducedTopology_iff]
  constructor
  · intro h X S hS
    have := (Functor.mem_inducedTopology_iff X S G adj).1 (h X hS) (𝟙 X)
    rwa [Sieve.pullback_id] at this
  · intro h X S hS
    exact (Functor.mem_inducedTopology_iff X S G adj).2 fun Y f =>
      h _ (J.pullback_stable f hS)

/-- III.1.2, (i) ⇔ (iii), for one arrow: `u` is continuous if and only if `u_!` sends bicovering
arrows to bicovering arrows. (SGA has families of arrows in (iii).) -/
theorem isContinuous_iff_forall_W [LocallySmall.{max u₁ v₁ u₂ v₂} C] (u : C ⥤ D)
    (G : (Cᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂)) ⥤ Dᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂))
    (adj : G ⊣ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max u₁ v₁ u₂ v₂))).obj u.op) :
    u.IsContinuous J K ↔ ∀ ⦃F F' : Cᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂)⦄ (f : F ⟶ F'), J.W f →
      K.W (G.map f) := by
  constructor
  · intro _ F F' f hf
    exact W_map_of_isContinuous J K u G adj f hf
  · intro h
    exact (isContinuous_iff_W J K u G adj).2 fun X S hS =>
      h _ (Sieve.W_shrinkFunctor_ι_of_mem J S hS)

variable {J K}

/-- Suppose that `u` keeps fibre products, and that a sieve `S` of `X` is sent to a covering family
of `u(X)`. Then `F ∘ u` satisfies the sheaf condition for `S`, for every sheaf `F`. -/
theorem isSheafFor_of_functorPushforward_mem [HasPullbacks C] {u : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan u] {X : C} {S : Sieve X}
    (hS : S.functorPushforward u ∈ K (u.obj X)) {F : Dᵒᵖ ⥤ Type t} (hF : Presieve.IsSheaf K F) :
    Presieve.IsSheafFor (u.op ⋙ F) S.arrows := by
  intro x hx
  let I := Σ Y, {f : Y ⟶ X // S f}
  have hS' : Sieve.generate (Presieve.ofArrows (fun i : I => u.obj i.1) fun i => u.map i.2.1) ∈
      K (u.obj X) := by
    refine K.superset_covering ?_ hS
    rintro Z _ ⟨Y, f, g, hf, rfl⟩
    exact ⟨_, g, u.map f, Presieve.ofArrows.mk (⟨Y, f, hf⟩ : I), rfl⟩
  have h := (Presieve.isSheafFor_iff_generate _).2 (hF _ hS')
  obtain ⟨y, hy, hu⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 h (fun i : I => x i.2.1 i.2.2) (by
    intro i j Z gi gj hg
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l, l ≫ u.map (pullback.fst i.2.1 j.2.1) = gi ∧
        l ≫ u.map (pullback.snd i.2.1 j.2.1) = gj :=
      have sq := (IsPullback.of_hasPullback i.2.1 j.2.1).map u
      ⟨sq.lift gi gj hg, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
    have := hx (pullback.fst i.2.1 j.2.1) (pullback.snd i.2.1 j.2.1) i.2.2 j.2.2 pullback.condition
    rw [← hl₁, ← hl₂, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (F.map l.op) this)
  exact ⟨y, fun Y f hf => hy ⟨Y, f, hf⟩, fun y' hy' => hu y' fun i => hy' _ i.2.2⟩

/-- If `u` keeps fibre products, the sieves that are sent to covering families are stable under base
change. -/
theorem functorPushforward_pullback_mem [HasPullbacks C] {u : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan u] {X Y : C} {S : Sieve X}
    (hS : S.functorPushforward u ∈ K (u.obj X)) (f : Y ⟶ X) :
    (S.pullback f).functorPushforward u ∈ K (u.obj Y) := by
  refine K.superset_covering ?_ (K.pullback_stable (u.map f) hS)
  rintro Z g ⟨W, a, b, ha, hw⟩
  have sq := (IsPullback.of_hasPullback a f).map u
  refine ⟨pullback a f, pullback.snd a f, sq.lift b g hw.symm, ?_, (sq.lift_snd _ _ _).symm⟩
  change S (pullback.snd a f ≫ f)
  rw [← pullback.condition]
  exact S.downward_closed ha _

/-- III.1.6, (i) ⇔ (ii): if `u` keeps fibre products, then `u` is continuous if and only if it keeps
covering sieves. (In SGA the topology of `C` comes from a pretopology; here `C` has all fibre
products.) -/
theorem isContinuous_iff_coverPreserving_of_preservesPullbacks [HasPullbacks C] (u : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan u] :
    u.IsContinuous J K ↔ CoverPreserving J K u := by
  refine ⟨fun _ => coverPreserving_of_isContinuous J K u, fun h => ⟨fun G X S hS => ?_⟩⟩
  exact isSheafFor_of_functorPushforward_mem (h.cover_preserve hS)
    ((isSheaf_iff_isSheaf_of_type _ _).1 G.property)

/-- III.3.3: if `u` keeps fibre products, a sieve covers for the induced topology if and only if its
image covers. -/
theorem mem_inducedTopology_iff_functorPushforward [HasPullbacks C] (u : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan u] {X : C} (S : Sieve X) :
    S ∈ u.inducedTopology K X ↔ S.functorPushforward u ∈ K (u.obj X) := by
  refine ⟨fun h => (coverPreserving_of_isContinuous (u.inducedTopology K) K u).cover_preserve h,
    fun h => ?_⟩
  refine (ExposeII.mem_finestTopology_iff _ S).2 ?_
  rintro _ ⟨G, rfl⟩ Y f
  exact isSheafFor_of_functorPushforward_mem (functorPushforward_pullback_mem h f)
    ((isSheaf_iff_isSheaf_of_type _ _).1 G.property)

/-- III.3.3, with families of arrows. -/
theorem ofArrows_mem_inducedTopology_iff [HasPullbacks C] (u : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan u] {X : C} {ι : Type*} (Y : ι → C) (f : ∀ i, Y i ⟶ X) :
    Sieve.ofArrows Y f ∈ (u.inducedTopology K) X ↔
      Sieve.ofArrows (fun i => u.obj (Y i)) (fun i => u.map (f i)) ∈ K (u.obj X) := by
  rw [mem_inducedTopology_iff_functorPushforward]
  have e : (Sieve.ofArrows Y f).functorPushforward u =
      Sieve.ofArrows (fun i => u.obj (Y i)) fun i => u.map (f i) := by
    apply le_antisymm
    · rintro Z _ ⟨W, a, b, ⟨V, c, _, ⟨i⟩, rfl⟩, rfl⟩
      exact ⟨_, b ≫ u.map c, u.map (f i),
        Presieve.ofArrows.mk (f := fun i => u.map (f i)) i, by
          rw [Category.assoc, ← u.map_comp]⟩
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨j⟩
      exact Sieve.image_mem_functorPushforward u _ (Sieve.ofArrows_mk _ f j)
  rw [e]

/-- III.3.4, without the conditions on sizes: let `C` be a full subcategory of `D` that has fibre
products, kept by the inclusion `u`. The inclusion is cocontinuous for the induced topology if and
only if every covering sieve `T` of an object `X` of `C` contains a covering family of objects of
`C`. (It is always continuous.) -/
theorem isCocontinuous_inducedTopology_iff [HasPullbacks C] (u : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan u] : u.IsCocontinuous (u.inducedTopology K) K ↔
      ∀ ⦃X : C⦄ (T : Sieve (u.obj X)), T ∈ K (u.obj X) →
        (T.functorPullback u).functorPushforward u ∈ K (u.obj X) := by
  constructor
  · intro h X T hT
    exact (mem_inducedTopology_iff_functorPushforward u _).1 (h.cover_lift hT)
  · intro h
    exact ⟨fun {X T} hT => (mem_inducedTopology_iff_functorPushforward u _).2 (h T hT)⟩

end Continuous

section Coarsest

variable {D : Type u₂} [Category.{v₂} D]

/-- III.3.6.1, first case: there is a coarsest topology for which given arrows of presheaves are
covering. -/
theorem exists_coarsest_isLocallySurjective {I : Type*} {F G : I → Dᵒᵖ ⥤ Type t}
    (f : ∀ i, F i ⟶ G i) : ∃ K : GrothendieckTopology D,
      (∀ i, Presheaf.IsLocallySurjective K (f i)) ∧
      ∀ K' : GrothendieckTopology D, (∀ i, Presheaf.IsLocallySurjective K' (f i)) → K ≤ K' := by
  refine ⟨sInf {K' | ∀ i, Presheaf.IsLocallySurjective K' (f i)}, fun i => ⟨fun {U} s => ?_⟩,
    fun K' hK' => sInf_le hK'⟩
  rw [GrothendieckTopology.mem_sInf]
  intro K' hK'
  exact (hK' i).imageSieve_mem s

/-- III.3.6.1, second case: there is a coarsest topology for which given arrows of presheaves are
bicovering, that is, locally injective and locally surjective. -/
theorem exists_coarsest_isLocallyBijective {I : Type*} {F G : I → Dᵒᵖ ⥤ Type t}
    (f : ∀ i, F i ⟶ G i) : ∃ K : GrothendieckTopology D,
      (∀ i, Presheaf.IsLocallyInjective K (f i) ∧ Presheaf.IsLocallySurjective K (f i)) ∧
      ∀ K' : GrothendieckTopology D, (∀ i, Presheaf.IsLocallyInjective K' (f i) ∧
        Presheaf.IsLocallySurjective K' (f i)) → K ≤ K' := by
  refine ⟨sInf {K' | ∀ i, Presheaf.IsLocallyInjective K' (f i) ∧
    Presheaf.IsLocallySurjective K' (f i)}, fun i => ⟨⟨fun {U} a b hab => ?_⟩, ⟨fun {U} s => ?_⟩⟩,
    fun K' hK' => sInf_le hK'⟩
  · rw [GrothendieckTopology.mem_sInf]
    intro K' hK'
    exact (hK' i).1.equalizerSieve_mem a b hab
  · rw [GrothendieckTopology.mem_sInf]
    intro K' hK'
    exact (hK' i).2.imageSieve_mem s

/-- III.3.6: let `u i : C i ⥤ D` be functors from small sites to a small category. There is a
coarsest topology on `D` for which all `u i` are continuous. -/
theorem exists_coarsest_isContinuous {D : Type w} [SmallCategory D] {I : Type*} {C : I → Type w}
    [∀ i, SmallCategory (C i)] (J : ∀ i, GrothendieckTopology (C i)) (u : ∀ i, C i ⥤ D) :
    ∃ K : GrothendieckTopology D, (∀ i, (u i).IsContinuous (J i) K) ∧
      ∀ K' : GrothendieckTopology D, (∀ i, (u i).IsContinuous (J i) K') → K ≤ K' := by
  -- the arrows that must be bicovering
  let A := Σ i, Σ X : C i, (J i) X
  let G (i : I) : ((C i)ᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w := (u i).op.lan
  let adj (i : I) : G i ⊣ (Functor.whiskeringLeft (C i)ᵒᵖ Dᵒᵖ (Type w)).obj (u i).op :=
    (u i).op.lanAdjunction (Type w)
  have key (K : GrothendieckTopology D) : (∀ i, (u i).IsContinuous (J i) K) ↔
      ∀ a : A, Presheaf.IsLocallyInjective K ((G a.1).map (Sieve.shrinkFunctor.{w} a.2.2.1).ι) ∧
        Presheaf.IsLocallySurjective K ((G a.1).map (Sieve.shrinkFunctor.{w} a.2.2.1).ι) := by
    constructor
    · intro h a
      have := (isContinuous_iff_W (J a.1) K (u a.1) (G a.1) (adj a.1)).1 (h a.1) a.2.2.1 a.2.2.2
      exact (ExposeII.W_iff_isLocallyInjective_and_isLocallySurjective K _).1 this
    · intro h i
      exact (isContinuous_iff_W (J i) K (u i) (G i) (adj i)).2 fun X S hS =>
        (ExposeII.W_iff_isLocallyInjective_and_isLocallySurjective K _).2 (h ⟨i, X, S, hS⟩)
  obtain ⟨K, hK, hK'⟩ := exists_coarsest_isLocallyBijective
    fun a : A => (G a.1).map (Sieve.shrinkFunctor.{w} a.2.2.1).ι
  exact ⟨K, (key K).2 hK, fun K' h => hK' K' ((key K').1 h)⟩

end Coarsest

section Comparison

/-- III.4.1, (ii) ⇒ (i): let `u : C ⥤ D` be fully faithful, and suppose that the representable
presheaves of `D` are sheaves. If the restriction of sheaves of sets along `u` detects isomorphisms
(for example, if it is an equivalence), then every object of `D` is covered by objects of `C`. -/
theorem isCoverDense_of_reflectsIsomorphisms {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{w} D] (K : GrothendieckTopology D) [K.Subcanonical] (u : C ⥤ D)
    [(u.sheafPushforwardContinuous (Type w) (u.inducedTopology K) K).ReflectsIsomorphisms] :
    u.IsCoverDense K := ⟨fun Y => by
  -- the maps to `Y` that locally factor through objects of `C`
  let T {Z : D} (z : Z ⟶ Y) : Sieve Z := (Sieve.coverByImage u Y).pullback z
  let P : Dᵒᵖ ⥤ Type w :=
    { obj := fun Z => {z : unop Z ⟶ Y // T z ∈ K (unop Z)}
      map := fun f => ↾fun z => ⟨f.unop ≫ z.1, by
        have := K.pullback_stable f.unop z.2
        rwa [← Sieve.pullback_comp] at this⟩
      map_id := fun Z => by
        ext z
        exact Category.id_comp z.1
      map_comp := fun f g => by
        ext z
        exact Category.assoc g.unop f.unop z.1 }
  have hY : Presieve.IsSheaf K (yoneda.obj Y) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y)
  have hP : Presieve.IsSheaf K P := by
    intro X S hS x hx
    obtain ⟨y, hy, hu⟩ := hY S hS (fun Z f hf => (x f hf).1)
      (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e => congrArg Subtype.val (hx g₁ g₂ h₁ h₂ e))
    have hT : T y ∈ K X := K.transitive hS _ fun Z f hf => by
      have h₁ : f ≫ y = (x f hf).1 := hy f hf
      have h₂ : T (f ≫ y) ∈ K Z := by
        rw [h₁]
        exact (x f hf).2
      rwa [← Sieve.pullback_comp]
    exact ⟨⟨y, hT⟩, fun Z f hf => Subtype.ext (hy f hf),
      fun y' hy' => Subtype.ext (hu y'.1 fun Z f hf => congrArg Subtype.val (hy' f hf))⟩
  let A : Sheaf K (Type w) := ⟨P, (isSheaf_iff_isSheaf_of_type _ _).2 hP⟩
  let B : Sheaf K (Type w) := ⟨yoneda.obj Y, (isSheaf_iff_isSheaf_of_type _ _).2 hY⟩
  let i : A ⟶ B := ⟨{ app := fun Z => ↾fun z => z.1, naturality := fun Z Z' f => rfl }⟩
  -- its restriction to `C` is an isomorphism
  let R := u.sheafPushforwardContinuous (Type w) (u.inducedTopology K) K
  have hR : IsIso (R.map i) := by
    have h : ∀ X, IsIso ((R.map i).hom.app X) := fun X => by
      rw [isIso_iff_bijective]
      refine ⟨fun a b hab => Subtype.ext hab, fun z => ?_⟩
      refine ⟨⟨z, ?_⟩, rfl⟩
      have : T (Z := u.obj (unop X)) z = ⊤ := Sieve.id_mem_iff_eq_top.1
        (Presieve.in_coverByImage u (𝟙 (u.obj (unop X)) ≫ z))
      rw [this]
      exact K.top_mem _
    have h' : IsIso ((sheafToPresheaf _ _).map (R.map i)) :=
      (NatTrans.isIso_iff_isIso_app _).2 h
    exact isIso_of_reflects_iso (R.map i) (sheafToPresheaf _ _)
  have hi : IsIso i := isIso_of_reflects_iso i R
  have hb : Function.Bijective (i.hom.app (op Y)) := by
    rw [← isIso_iff_bijective]
    exact inferInstanceAs (IsIso (((sheafToPresheaf K (Type w)).map i).app (op Y)))
  obtain ⟨z, hz⟩ := hb.surjective (𝟙 Y)
  have hz' : z.1 = 𝟙 Y := hz
  have h₁ : (Sieve.coverByImage u Y).pullback z.1 ∈ K Y := z.2
  rwa [hz', Sieve.pullback_id] at h₁⟩

/-- III.4.1, (i) ⇔ (ii), for a small full subcategory `C` of a site `D` whose representable
presheaves are sheaves: restriction of sheaves of sets is an equivalence if and only if every object
of `D` is covered by objects of `C`. -/
theorem isEquivalence_sheafPushforward_iff {C : Type w} [SmallCategory C] {D : Type u₂}
    [Category.{w} D] (K : GrothendieckTopology D) [K.Subcanonical] (u : C ⥤ D) [u.Full]
    [u.Faithful] : (u.sheafPushforwardContinuous (Type w) (u.inducedTopology K) K).IsEquivalence ↔
      u.IsCoverDense K := by
  constructor
  · intro h
    exact isCoverDense_of_reflectsIsomorphisms K u
  · intro h
    exact inferInstance

end Comparison

section Topos

open ExposeII ExposeIV ExposeVI.Topos

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- If two arrows of a small site become equal in the topos, they are equal locally. -/
theorem equalizer_mem_of_epsilon_eq {X Y : C} (a b : Y ⟶ X)
    (h : (epsilon J).map a = (epsilon J).map b) : ∃ S ∈ J Y, ∀ ⦃Z⦄ (g : Z ⟶ Y), S g →
      g ≫ a = g ≫ b := by
  have e : (toSheafify J (yoneda.obj X)).app (op Y) a =
      (toSheafify J (yoneda.obj X)).app (op Y) b := by
    rw [← sheafOfEquiv_map, ← sheafOfEquiv_map, h]
  refine ⟨_, Presheaf.equalizerSieve_mem J (toSheafify J (yoneda.obj X)) (X := op Y) a b e, ?_⟩
  intro Z g hg
  exact hg

/-- The functor `ε` from a small site to its topos is continuous for the canonical topology. -/
instance isContinuous_epsilon :
    (epsilon J).IsContinuous J (Sheaf.canonicalTopology (Sheaf J (Type w))) where
  op_comp_isSheaf_of_types G := by
    intro X S hS x hx
    have hG := (isSheaf_iff_isSheaf_of_type _ _).1 G.property
    obtain ⟨y, hy, hu⟩ := existsUnique_of_isSheaf hG (epimorphicFamily_of_mem hS)
      (fun i => x i.2.1 i.2.2) (by
        intro i j Z gi gj hg
        -- it is enough to look at maps `ε(W) → Z` whose composites come from `C`
        obtain ⟨κ, W, p, hp, hv⟩ := exists_epimorphicFamily_epsilon gi
        refine ext_of_isSheaf hG hp fun k => ?_
        obtain ⟨v, hv⟩ := hv k
        refine ext_of_isSheaf hG (epimorphicFamily_of_hom (p k ≫ gj)) fun l => ?_
        obtain ⟨v', hv'⟩ := l.2.2
        -- the two composites to `X` agree locally
        have hε : (epsilon J).map ((l.2.1 ≫ v) ≫ i.2.1) = (epsilon J).map (v' ≫ j.2.1) := by
          have hg' : gi ≫ (epsilon J).map i.2.1 = gj ≫ (epsilon J).map j.2.1 := hg
          rw [Functor.map_comp, Functor.map_comp, ← hv, Functor.map_comp, ← hv']
          simp only [Category.assoc]
          rw [hg']
        obtain ⟨R, hR, hR'⟩ := equalizer_mem_of_epsilon_eq J _ _ hε
        refine ext_of_isSheaf hG (epimorphicFamily_of_mem hR) fun r => ?_
        have hc := hx (r.2.1 ≫ l.2.1 ≫ v) (r.2.1 ≫ v') i.2.2 j.2.2 (by
          have := hR' r.2.1 r.2.2
          simpa only [Category.assoc] using this)
        have e₁ : (epsilon J).map (r.2.1 ≫ l.2.1 ≫ v) =
            (epsilon J).map r.2.1 ≫ (epsilon J).map l.2.1 ≫ p k ≫ gi := by
          rw [Functor.map_comp, Functor.map_comp, hv]
        have e₂ : (epsilon J).map (r.2.1 ≫ v') =
            (epsilon J).map r.2.1 ≫ (epsilon J).map l.2.1 ≫ p k ≫ gj := by
          rw [Functor.map_comp, ← hv']
        have hc' : G.obj.map ((epsilon J).map (r.2.1 ≫ l.2.1 ≫ v)).op (x i.2.1 i.2.2) =
            G.obj.map ((epsilon J).map (r.2.1 ≫ v')).op (x j.2.1 j.2.2) := hc
        rw [e₁, e₂] at hc'
        simpa only [op_comp, Functor.map_comp_apply] using hc')
    exact ⟨y, fun Y f hf => hy ⟨Y, f, hf⟩, fun y' hy' => hu y' fun i => hy' _ i.2.2⟩

/-- III.3.5: the topology of a small site `C` is induced, by the functor `ε : C → C~`, from the
canonical topology of its topos of sheaves. -/
theorem inducedTopology_epsilon :
    (epsilon J).inducedTopology (Sheaf.canonicalTopology (Sheaf J (Type w))) = J := by
  apply le_antisymm
  · intro X S hS
    have h := (coverPreserving_of_isContinuous _ (Sheaf.canonicalTopology (Sheaf J (Type w)))
      (epsilon J)).cover_preserve hS
    rw [mem_canonicalTopology_iff_epimorphic] at h
    have hm := (ofArrows_mem_iff_jointly_epi J (fun i : Σ Y, {f : Y ⟶ X // S f} => i.1)
      (fun i => i.2.1)).2 fun F a b hab => h a b fun Z g hg => by
        obtain ⟨Y, f, l, hf, rfl⟩ := hg
        rw [Category.assoc, Category.assoc]
        exact congrArg (fun r => l ≫ r) (hab ⟨Y, f, hf⟩)
    refine J.superset_covering ?_ hm
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact i.2.2
  · exact Functor.le_inducedTopology_iff.2 inferInstance

/-- III.1.4: for a continuous functor `u` between small sites, `u^s(ε(X))` is isomorphic to
`ε(u(X))`. -/
theorem nonempty_sheafPullback_epsilon_iso {D : Type w} [SmallCategory D]
    (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsContinuous J K]
    (L : Sheaf J (Type w) ⥤ Sheaf K (Type w))
    (adj : L ⊣ u.sheafPushforwardContinuous (Type w) J K) (X : C) :
    Nonempty (L.obj ((epsilon J).obj X) ≅ (epsilon K).obj (u.obj X)) := by
  let R := u.sheafPushforwardContinuous (Type w) J K
  -- both objects represent `G ↦ G(u(X))`
  let S : Sheaf K (Type w) ⥤ Type w :=
    sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op (u.obj X))
  let r₁ : S.CorepresentableBy (L.obj ((epsilon J).obj X)) :=
    { homEquiv := fun {G} => (adj.homEquiv _ G).trans (sheafOfEquiv J X (R.obj G))
      homEquiv_comp := fun {G G'} g f => by
        change sheafOfEquiv J X _ (adj.homEquiv _ _ (f ≫ g)) = _
        rw [adj.homEquiv_naturality_right, sheafOfEquiv_comp]
        rfl }
  let r₂ : S.CorepresentableBy ((epsilon K).obj (u.obj X)) :=
    { homEquiv := fun {G} => sheafOfEquiv K (u.obj X) G
      homEquiv_comp := fun {G G'} g f => sheafOfEquiv_comp K f g }
  exact ⟨r₁.uniqueUpToIso r₂⟩

end Topos

section Counterexample

/-- The category of nonempty sets. -/
abbrev NonemptySets : Type 1 := ObjectProperty.FullSubcategory fun X : Type => Nonempty X

namespace NonemptySets

/-- The one-point set. -/
def point : NonemptySets := ⟨Unit, ⟨()⟩⟩

/-- The set with two elements. -/
def two : NonemptySets := ⟨Bool, ⟨true⟩⟩

/-- The map from the one-point set with a given value. -/
def pointMap {X : NonemptySets} (x : X.obj) : point ⟶ X := ObjectProperty.homMk (↾fun _ => x)

theorem hom_ext {X Y : NonemptySets} {f g : X ⟶ Y} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  ext x
  exact h x

/-- A sieve that contains all maps from the one-point set covers for the canonical topology. -/
theorem mem_canonicalTopology {X : NonemptySets} (S : Sieve X) (hS : ∀ x, S (pointMap x)) :
    S ∈ Sheaf.canonicalTopology NonemptySets X := by
  rw [ExposeII.mem_canonicalTopology_iff]
  intro Y f Z
  have hT (y : Y.obj) : (S.pullback f) (pointMap y) := by
    change S (pointMap y ≫ f)
    have e : pointMap y ≫ f = pointMap (f.hom y) := rfl
    rw [e]
    exact hS _
  intro x hx
  refine ⟨ObjectProperty.homMk (↾fun y => (x (pointMap y) (hT y)).hom ()), fun W g hg => ?_,
    fun h hh => ?_⟩
  · refine hom_ext fun w => ?_
    have e := hx (𝟙 point) (pointMap w) (hT (g.hom w)) hg rfl
    exact congrArg (fun t => t.hom ()) e
  · refine hom_ext fun y => ?_
    exact congrArg (fun t => t.hom ()) (hh (pointMap y) (hT y))

/-- A covering sieve for the canonical topology is not empty. -/
theorem exists_mem {X : NonemptySets} {S : Sieve X}
    (hS : S ∈ Sheaf.canonicalTopology NonemptySets X) : ∃ (Y : NonemptySets) (f : Y ⟶ X), S f := by
  by_contra h
  push Not at h
  have hsep := (Sheaf.isSheaf_yoneda_obj two S hS).isSeparatedFor
  let a : X ⟶ two := ObjectProperty.homMk (↾fun _ => true)
  let b : X ⟶ two := ObjectProperty.homMk (↾fun _ => false)
  have hab : a = b := hsep.ext fun Y f hf => (h Y f hf).elim
  obtain ⟨x⟩ := X.property
  exact Bool.noConfusion (congrArg (fun t => t.hom x) hab : true = false)

/-- III.1.9.3: a functor that sends covering sieves to covering sieves need not be continuous. The
example is a constant functor of the category of nonempty sets, with the canonical topology. (SGA
takes the finite nonempty subsets of an infinite set.) -/
theorem not_isContinuous_const : CoverPreserving (Sheaf.canonicalTopology NonemptySets)
      (Sheaf.canonicalTopology NonemptySets) ((Functor.const NonemptySets).obj point) ∧
    ¬ ((Functor.const NonemptySets).obj point).IsContinuous
      (Sheaf.canonicalTopology NonemptySets) (Sheaf.canonicalTopology NonemptySets) := by
  constructor
  · refine ⟨fun {X S} hS => ?_⟩
    obtain ⟨Y, f, hf⟩ := exists_mem hS
    have : S.functorPushforward ((Functor.const NonemptySets).obj point) = ⊤ :=
      Sieve.id_mem_iff_eq_top.1 ⟨Y, f, 𝟙 point, hf, rfl⟩
    rw [this]
    exact (Sheaf.canonicalTopology NonemptySets).top_mem _
  · intro h
    have hs := Functor.op_comp_isSheaf_of_isSheaf_type ((Functor.const NonemptySets).obj point)
      (Sheaf.canonicalTopology NonemptySets) (Sheaf.isSheaf_yoneda_obj two)
    -- the two points cover the set with two elements
    let q (b : Bool) : point ⟶ two := pointMap (X := two) b
    let S : Sieve two := Sieve.generate (Presieve.ofArrows (fun _ : Bool => point) q)
    have hS : S ∈ Sheaf.canonicalTopology NonemptySets two := mem_canonicalTopology S fun x =>
      ⟨_, 𝟙 _, q x, Presieve.ofArrows.mk x, Category.id_comp _⟩
    have hf := (Presieve.isSheafFor_iff_generate _).2 (hs S hS)
    obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hf
      q (by
        intro b b' Z g g' hg
        have hbb' : b = b' := by
          obtain ⟨z⟩ := Z.property
          exact congrArg (fun t => t.hom z) hg
        subst hbb'
        rfl)
    have h₁ : t = q true := ht true
    have h₂ : t = q false := ht false
    exact Bool.noConfusion (congrArg (fun t => t.hom ()) (h₁.symm.trans h₂) : true = false)

end NonemptySets

end Counterexample

end SGA.SGA4.ExposeIII
