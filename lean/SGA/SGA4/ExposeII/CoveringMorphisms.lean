/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeII.CoveringFamilies

/-!
# SGA 4, Exposé II, 5.1 and 5.4: a topology on the category of presheaves

Let `(C, J)` be a site, and let `Ĉ` be the category of presheaves of sets on `C`.

* 5.1: three descriptions of the covering morphisms of `Ĉ` (`coveringMorphism_tfae`).
* 5.4: the covering families of `Ĉ` are those of a topology (`presheafTopology`). It is the coarsest topology on `Ĉ` that contains
  the epimorphic families of `Ĉ` and the covering families of `C`.
* 5.4.1 and 5.4.2: the topologies on `C` are the same as the topologies on `Ĉ` that are finer than the canonical topology
  (`presheafTopologyEquiv`).
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

section Morphisms

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- II.5.1: three descriptions of a covering morphism `f : H → K` of presheaves of sets on a small site.
(i) For every section `x` of `K` over `X`, the arrows `Y → X` along which `x` comes from `H` form a covering sieve.
(ii) `f` becomes an epimorphism of sheaves.
(ii bis) For every sheaf `F`, the map `Hom(K, F) → Hom(H, F)` is injective. -/
theorem coveringMorphism_tfae {H K : Cᵒᵖ ⥤ Type w} (f : H ⟶ K) : List.TFAE [
    ∀ (X : C) (x : K.obj (op X)), Presheaf.imageSieve f x ∈ J X,
    Epi ((presheafToSheaf J (Type w)).map f),
    ∀ (F : Sheaf J (Type w)) (a b : K ⟶ F.obj), f ≫ a = f ≫ b → a = b] := by
  tfae_have 1 ↔ 2 := by
    rw [← Sheaf.isLocallySurjective_iff_epi, Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
    exact ⟨fun h => ⟨fun x => h _ x⟩, fun h X x => Presheaf.imageSieve_mem J f x⟩
  tfae_have 2 ↔ 3 := by
    let adj := sheafificationAdjunction J (Type w)
    constructor
    · intro h F a b hab
      refine (adj.homEquiv K F).symm.injective ?_
      rw [← cancel_epi ((presheafToSheaf J (Type w)).map f), ← adj.homEquiv_naturality_left_symm,
        ← adj.homEquiv_naturality_left_symm, hab]
    · intro h
      refine ⟨fun {F} a b hab => (adj.homEquiv K F).injective (h F _ _ ?_)⟩
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hab]
  tfae_finish

end Morphisms

section Topology

variable {C : Type u} [Category.{v} C]

/-- The arrows `Y → X` such that the arrow `Y → X → K` belongs to a sieve `S` on the presheaf `K`. -/
abbrev elementSieve {K : Cᵒᵖ ⥤ Type v} (S : Sieve K) {X : C} (x : yoneda.obj X ⟶ K) : Sieve X :=
  (S.pullback x).functorPullback yoneda

theorem mem_elementSieve {K : Cᵒᵖ ⥤ Type v} (S : Sieve K) {X Y : C} (x : yoneda.obj X ⟶ K) (g : Y ⟶ X) :
    elementSieve S x g ↔ S (yoneda.map g ≫ x) :=
  Iff.rfl

theorem elementSieve_pullback {K H : Cᵒᵖ ⥤ Type v} (S : Sieve K) (f : H ⟶ K) {X : C} (x : yoneda.obj X ⟶ H) :
    elementSieve (S.pullback f) x = elementSieve S (x ≫ f) := by
  ext Y g
  change S ((yoneda.map g ≫ x) ≫ f) ↔ S (yoneda.map g ≫ x ≫ f)
  rw [Category.assoc]

theorem pullback_elementSieve {K : Cᵒᵖ ⥤ Type v} (S : Sieve K) {X Y : C} (x : yoneda.obj X ⟶ K) (g : Y ⟶ X) :
    (elementSieve S x).pullback g = elementSieve S (yoneda.map g ≫ x) := by
  ext Z h
  change S (yoneda.map (h ≫ g) ≫ x) ↔ S (yoneda.map h ≫ yoneda.map g ≫ x)
  rw [Functor.map_comp, Category.assoc]

/-- II.5.4: the topology on the category of presheaves of sets. A sieve on `K` covers if, for every object `X → K` of `C` over
`K`, the arrows `Y → X` such that `Y → X → K` is in the sieve cover `X`. -/
def presheafTopology (J : GrothendieckTopology C) : GrothendieckTopology (Cᵒᵖ ⥤ Type v) where
  sieves K := {S | ∀ ⦃X : C⦄ (x : yoneda.obj X ⟶ K), elementSieve S x ∈ J X}
  top_mem' K X x := J.superset_covering (fun _ _ _ => trivial) (J.top_mem X)
  pullback_stable' K H S f hS X x := by
    rw [elementSieve_pullback]
    exact hS _
  transitive' K S hS R hR X x := by
    refine J.transitive (hS x) _ fun Y g hg => ?_
    have h := hR (f := yoneda.map g ≫ x) hg (𝟙 _)
    rw [elementSieve_pullback, Category.id_comp] at h
    rwa [pullback_elementSieve]

variable (J : GrothendieckTopology C)

theorem mem_presheafTopology_iff {K : Cᵒᵖ ⥤ Type v} (S : Sieve K) :
    S ∈ presheafTopology J K ↔ ∀ ⦃X : C⦄ (x : yoneda.obj X ⟶ K), elementSieve S x ∈ J X :=
  Iff.rfl

/-- II.5.4: a family `H_i → K` of presheaves covers iff it covers in the sense of 5.2: for every section `x` of `K` over `X`, the arrows
`Y → X` along which `x` comes from one of the `H_i` form a covering sieve. -/
theorem ofArrows_mem_presheafTopology_iff {K : Cᵒᵖ ⥤ Type v} {ι : Type*} (H : ι → Cᵒᵖ ⥤ Type v) (f : ∀ i, H i ⟶ K) :
    Sieve.ofArrows H f ∈ presheafTopology J K ↔ ∀ (X : C) (x : K.obj (op X)),
      ∃ R ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g → ∃ (i : ι) (h : (H i).obj (op Y)), (f i).app _ h = K.map g.op x := by
  have key : ∀ {X Y : C} (x : yoneda.obj X ⟶ K) (g : Y ⟶ X), elementSieve (Sieve.ofArrows H f) x g ↔
      ∃ (i : ι) (h : (H i).obj (op Y)), (f i).app _ h = K.map g.op (yonedaEquiv x) := by
    intro X Y x g
    rw [mem_elementSieve, Sieve.mem_ofArrows_iff]
    refine exists_congr fun i => ?_
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨yonedaEquiv a, ?_⟩
      rw [← yonedaEquiv_comp, ← ha, ← yonedaEquiv_naturality]
    · rintro ⟨h, hh⟩
      refine ⟨yonedaEquiv.symm h, yonedaEquiv.injective ?_⟩
      rw [← yonedaEquiv_naturality, yonedaEquiv_comp, Equiv.apply_symm_apply, hh]
  rw [mem_presheafTopology_iff]
  constructor
  · intro h X x
    refine ⟨_, h (yonedaEquiv.symm x), fun Y g hg => ?_⟩
    have := (key _ _).1 hg
    rwa [Equiv.apply_symm_apply] at this
  · intro h X x
    obtain ⟨R, hR, hg⟩ := h X (yonedaEquiv x)
    exact J.superset_covering (fun Y g hgR => (key _ _).2 (hg g hgR)) hR

/-! ### The canonical topology of the category of presheaves -/

/-- The covering sieves of the canonical topology of `Ĉ` are the sieves that contain all arrows from the objects of `C`. -/
theorem mem_canonicalTopology_presheaf_iff {K : Cᵒᵖ ⥤ Type v} (S : Sieve K) :
    S ∈ Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) K ↔ ∀ ⦃X : C⦄ (x : yoneda.obj X ⟶ K), S x := by
  rw [mem_canonicalTopology_iff]
  constructor
  · intro hS X x
    -- The arrows to `X` that are in the sieve, as a subpresheaf.
    let R : Sieve X := elementSieve S x
    have hfac : ∀ ⦃H : Cᵒᵖ ⥤ Type v⦄ (h : H ⟶ yoneda.obj X), (S.pullback x).arrows h →
        ∃ l : H ⟶ R.functor, l ≫ R.functorInclusion = h := by
      intro H h hh
      have hmem : ∀ (Y : Cᵒᵖ) (t : H.obj Y), R (h.app Y t) := by
        intro Y t
        change S (yoneda.map (h.app Y t) ≫ x)
        have e : yoneda.map (h.app Y t) = yonedaEquiv.symm t ≫ h := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact Category.id_comp _
        rw [e]
        exact (S.pullback x).downward_closed hh _
      refine ⟨{ app := fun Y => ↾fun t => ⟨h.app Y t, hmem Y t⟩, naturality := fun Y Z g => ?_ }, ?_⟩
      · ext t
        refine Subtype.ext ?_
        exact congrArg (fun k => k t) (h.naturality g)
      · ext Y t
        rfl
    choose l hl using hfac
    have hmono : Mono R.functorInclusion := R.functorInclusion_is_mono
    let y : Presieve.FamilyOfElements (yoneda.obj R.functor) (S.pullback x).arrows := fun H h hh => l h hh
    have hy : y.Compatible := by
      intro H₁ H₂ Z a₁ a₂ h₁ h₂ hh₁ hh₂ e
      change a₁ ≫ l h₁ hh₁ = a₂ ≫ l h₂ hh₂
      rw [← cancel_mono R.functorInclusion, Category.assoc, Category.assoc, hl, hl, e]
    obtain ⟨t, ht, -⟩ := hS x R.functor y hy
    have ht' : t ≫ R.functorInclusion = 𝟙 (yoneda.obj X) := by
      refine (hS x (yoneda.obj X)).isSeparatedFor.ext fun H h hh => ?_
      change h ≫ t ≫ R.functorInclusion = h ≫ 𝟙 _
      have h1 : h ≫ t = l h hh := ht h hh
      rw [← Category.assoc, h1, hl, Category.comp_id]
    have h2 : R (yonedaEquiv t).1 := (yonedaEquiv t).2
    have h3 : (yonedaEquiv t).1 = 𝟙 X := congrArg yonedaEquiv ht'
    rw [h3, mem_elementSieve, CategoryTheory.Functor.map_id, Category.id_comp] at h2
    exact h2
  · intro hS H f W
    have hS' : ∀ ⦃X : C⦄ (x : yoneda.obj X ⟶ H), S.pullback f x := fun X x => hS (x ≫ f)
    intro y₀ hy₀
    let y {Z : Cᵒᵖ ⥤ Type v} (h : Z ⟶ H) (hh : (S.pullback f).arrows h) : Z ⟶ W := y₀ h hh
    have hy : ∀ {Z Z' : Cᵒᵖ ⥤ Type v} (a : Z' ⟶ Z) (h : Z ⟶ H) (hh : (S.pullback f).arrows h) (h' : Z' ⟶ H)
        (hh' : (S.pullback f).arrows h'), a ≫ h = h' → a ≫ y h hh = y h' hh' := by
      rintro Z Z' a h hh _ hh' rfl
      have h1 : a ≫ y h hh = 𝟙 _ ≫ y (a ≫ h) hh' := hy₀ a (𝟙 _) hh hh' (Category.id_comp _).symm
      rw [h1, Category.id_comp]
    -- The value of the glued map at a section.
    let φ (Y : Cᵒᵖ) (t : H.obj Y) : W.obj Y := yonedaEquiv (y (yonedaEquiv.symm t) (hS' (X := Y.unop) _))
    have hφ : ∀ {Y Z : Cᵒᵖ} (g : Y ⟶ Z) (t : H.obj Y), φ Z (H.map g t) = W.map g (φ Y t) := by
      intro Y Z g t
      have e : yoneda.map g.unop ≫ yonedaEquiv.symm t = yonedaEquiv.symm (H.map g t) := by
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rfl
      have h2 := hy (yoneda.map g.unop) _ (hS' (X := Y.unop) (yonedaEquiv.symm t)) _
        (hS' (X := Z.unop) (yonedaEquiv.symm (H.map g t))) e
      exact (congrArg yonedaEquiv h2).symm.trans (yonedaEquiv_naturality _ g.unop).symm
    let s : H ⟶ W :=
      { app := fun Y => ↾fun t => φ Y t
        naturality := fun Y Z g => ConcreteCategory.hom_ext _ _ fun t => hφ g t }
    refine ⟨s, fun Z h hh => ?_, fun s' hs' => ?_⟩
    · change h ≫ s = y h hh
      refine NatTrans.ext (funext fun Y => ConcreteCategory.hom_ext _ _ fun t => ?_)
      have e : yonedaEquiv.symm t ≫ h = yonedaEquiv.symm (h.app Y t) := by
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
      have h2 := hy (yonedaEquiv.symm t) h hh _ (hS' (X := Y.unop) (yonedaEquiv.symm (h.app Y t))) e
      refine (congrArg yonedaEquiv h2).symm.trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    · refine NatTrans.ext (funext fun Y => ConcreteCategory.hom_ext _ _ fun t => ?_)
      have h1 : yonedaEquiv.symm t ≫ s' = y _ (hS' (X := Y.unop) (yonedaEquiv.symm t)) := hs' _ _
      have h2 := congrArg yonedaEquiv h1
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      exact h2

/-- II.5.4 a): the topology on presheaves is finer than the canonical topology. -/
theorem canonicalTopology_le_presheafTopology : Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) ≤ presheafTopology J := by
  intro K S hS X x
  have h : elementSieve S x = ⊤ := top_unique fun Y g _ => (mem_canonicalTopology_presheaf_iff S).1 hS _
  rw [h]
  exact J.top_mem X

/-- The sieve on the presheaf of `X` generated by a sieve on `X`. -/
abbrev yonedaSieve {X : C} (R : Sieve X) : Sieve (yoneda.obj X) := R.functorPushforward yoneda

theorem elementSieve_yonedaSieve {X Y : C} (R : Sieve X) (g : Y ⟶ X) :
    elementSieve (yonedaSieve R) (yoneda.map g) = R.pullback g := by
  ext Z h
  constructor
  · rintro ⟨W, r, a, hr, e⟩
    obtain ⟨a, rfl⟩ := yoneda.map_surjective a
    have e' : h ≫ g = a ≫ r := yoneda.map_injective (by rw [Functor.map_comp, Functor.map_comp]; exact e)
    change R (h ≫ g)
    rw [e']
    exact R.downward_closed hr a
  · intro hh
    refine ⟨Z, h ≫ g, 𝟙 _, hh, ?_⟩
    rw [Category.id_comp, Functor.map_comp]

/-- II.5.4 b): a sieve on an object of `C` covers in `C` iff the sieve that it generates covers for the topology on presheaves. -/
theorem yonedaSieve_mem_presheafTopology_iff {X : C} (R : Sieve X) : yonedaSieve R ∈ presheafTopology J (yoneda.obj X) ↔ R ∈ J X := by
  constructor
  · intro h
    have h1 := h (yoneda.map (𝟙 X))
    rwa [elementSieve_yonedaSieve, Sieve.pullback_id] at h1
  · intro h Y x
    obtain ⟨g, rfl⟩ := yoneda.map_surjective x
    rw [elementSieve_yonedaSieve]
    exact J.pullback_stable g h

/-- II.5.4.1: let `T'` and `T` be topologies on `Ĉ`, finer than the canonical topology. If every family of objects of `C` that covers for `T'`
covers for `T`, then `T` is finer than `T'`. -/
theorem le_of_yonedaSieve {T' T : GrothendieckTopology (Cᵒᵖ ⥤ Type v)} (hT' : Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) ≤ T')
    (hT : Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) ≤ T)
    (h : ∀ ⦃X : C⦄ (R : Sieve X), yonedaSieve R ∈ T' (yoneda.obj X) → yonedaSieve R ∈ T (yoneda.obj X)) : T' ≤ T := by
  intro K S hS
  -- The arrows from the objects of `C` cover `K`.
  let R₀ : Sieve K :=
    { arrows := fun Z f => ∃ (X : C) (a : Z ⟶ yoneda.obj X) (x : yoneda.obj X ⟶ K), a ≫ x = f
      downward_closed := by
        rintro Y Z _ ⟨X, a, x, rfl⟩ b
        exact ⟨X, b ≫ a, x, Category.assoc _ _ _⟩ }
  have hR₀ : R₀ ∈ T K := hT K ((mem_canonicalTopology_presheaf_iff R₀).2 fun X x => ⟨X, 𝟙 _, x, Category.id_comp _⟩)
  refine T.transitive hR₀ S fun H f hf => ?_
  obtain ⟨X, a, x, rfl⟩ := hf
  rw [Sieve.pullback_comp]
  refine T.pullback_stable a ?_
  -- On an object of `C`.
  have h1 : yonedaSieve (elementSieve S x) ∈ T' (yoneda.obj X) := by
    refine T'.transitive (T'.pullback_stable x hS) _ fun H h hh => ?_
    refine hT' _ ((mem_canonicalTopology_presheaf_iff _).2 fun Y y => ?_)
    obtain ⟨g, hg⟩ := yoneda.map_surjective (y ≫ h)
    change (yonedaSieve (elementSieve S x)) (y ≫ h)
    rw [← hg]
    refine ⟨Y, g, 𝟙 _, ?_, by rw [Category.id_comp]⟩
    change S (yoneda.map g ≫ x)
    rw [hg, Category.assoc]
    exact S.downward_closed hh y
  refine T.superset_covering ?_ (h _ h1)
  rintro H f ⟨Y, g, a, hg, rfl⟩
  exact (S.pullback x).downward_closed hg a

/-- II.5.4: the topology on presheaves is the coarsest topology that contains the canonical topology and the covering families of `C`. -/
theorem presheafTopology_le {T : GrothendieckTopology (Cᵒᵖ ⥤ Type v)} (hT : Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) ≤ T)
    (h : ∀ ⦃X : C⦄ (R : Sieve X), R ∈ J X → yonedaSieve R ∈ T (yoneda.obj X)) : presheafTopology J ≤ T :=
  le_of_yonedaSieve (canonicalTopology_le_presheafTopology J) hT fun _ R hR =>
    h R ((yonedaSieve_mem_presheafTopology_iff J R).1 hR)

/-- II.5.4.2: a topology on `Ĉ` finer than the canonical topology gives a topology on `C`. -/
def restrictedTopology (T : GrothendieckTopology (Cᵒᵖ ⥤ Type v)) (hT : Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) ≤ T) :
    GrothendieckTopology C where
  sieves X := {R | yonedaSieve R ∈ T (yoneda.obj X)}
  top_mem' X := by
    refine T.superset_covering (fun Y f _ => ?_) (T.top_mem _)
    exact ⟨X, 𝟙 X, f, trivial, by rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩
  pullback_stable' X Y R f hR := by
    refine T.transitive (T.pullback_stable (yoneda.map f) hR) _ fun H h hh => ?_
    refine hT _ ((mem_canonicalTopology_presheaf_iff _).2 fun Z z => ?_)
    obtain ⟨g, hg⟩ := yoneda.map_surjective (z ≫ h)
    change (yonedaSieve (R.pullback f)) (z ≫ h)
    rw [← hg]
    have h1 : yonedaSieve R (yoneda.map g ≫ yoneda.map f) := by
      rw [hg, Category.assoc]
      exact (yonedaSieve R).downward_closed hh z
    have h2 : elementSieve (yonedaSieve R) (yoneda.map f) g := h1
    rw [elementSieve_yonedaSieve] at h2
    exact Sieve.image_mem_functorPushforward yoneda _ h2
  transitive' X S hS R hR := by
    refine T.transitive hS _ ?_
    rintro H f ⟨Y, g, a, hg, rfl⟩
    rw [Sieve.pullback_comp]
    refine T.pullback_stable a (T.superset_covering ?_ (hR hg))
    rintro Z f ⟨W, r, b, hr, rfl⟩
    refine (Sieve.pullback _ _).downward_closed ?_ b
    change yonedaSieve R (yoneda.map r ≫ yoneda.map g)
    rw [← Functor.map_comp]
    exact Sieve.image_mem_functorPushforward yoneda _ hr

/-- II.5.4.2: the topologies on `C` are the topologies on `Ĉ` that are finer than the canonical topology. -/
def presheafTopologyEquiv : GrothendieckTopology C ≃o
    {T : GrothendieckTopology (Cᵒᵖ ⥤ Type v) // Sheaf.canonicalTopology (Cᵒᵖ ⥤ Type v) ≤ T} where
  toFun J := ⟨presheafTopology J, canonicalTopology_le_presheafTopology J⟩
  invFun T := restrictedTopology T.1 T.2
  left_inv J := by
    ext X R
    exact yonedaSieve_mem_presheafTopology_iff J R
  right_inv T := by
    refine Subtype.ext (le_antisymm ?_ ?_)
    · exact presheafTopology_le _ T.2 fun X R hR => hR
    · refine le_of_yonedaSieve T.2 (canonicalTopology_le_presheafTopology _) fun X R hR => ?_
      exact (yonedaSieve_mem_presheafTopology_iff _ R).2 hR
  map_rel_iff' {J J'} := by
    constructor
    · intro h X R hR
      exact (yonedaSieve_mem_presheafTopology_iff J' R).1 (h _ ((yonedaSieve_mem_presheafTopology_iff J R).2 hR))
    · intro h K S hS X x
      exact h _ (hS x)

end Topology

end SGA.SGA4.ExposeII
