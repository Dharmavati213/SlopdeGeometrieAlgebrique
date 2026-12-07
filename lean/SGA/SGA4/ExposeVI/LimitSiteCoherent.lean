/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.CoherentSiteMorphisms
import SGA.SGA4.ExposeVI.LimitSite

/-!
# SGA 4 VI 8.3: the limit of coherent sites

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `L` (see `LimitSite`).

* 8.3.4: if the fibres have finite limits and the functors `f^*` keep them, then `L` has fibre products and a final
  object, and the functors from the fibres to `L` keep finite limits.
* 8.3.6: if every covering sieve of a fibre contains a finite covering family, then this is true for `L`.
* 8.3.13: then the topos of `L` is coherent, and the morphisms from it to the topoi of the fibres are coherent.
* 8.3.14: the morphism of limits defined by a cartesian morphism of fibred sites is coherent.

SGA's 8.3.13 is about fibred topoi. It is reduced to the sites of coherent objects of the fibres, which have the properties
asked here.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Limits Functor SGA.SGA1.ExposeVI

namespace CategoryTheory

/-- For the coarsest topology, "locally" means: for the identity. -/
theorem GrothendieckTopology.HoldsLocally.of_bot {D : Type u₂} [Category.{v₂} D] {V : D}
    {P : ∀ ⦃W : D⦄, (W ⟶ V) → Prop} (h : (⊥ : GrothendieckTopology D).HoldsLocally P) : P (𝟙 V) := by
  obtain ⟨S, hS, hP⟩ := h
  have : S = ⊤ := GrothendieckTopology.trivial_covering.1 hS
  exact hP _ (by rw [this]; trivial)

/-- A functor that is covering-flat for the coarsest topology is flat. -/
theorem Functor.IsCoveringFlat.representablyFlat {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {u : C ⥤ D} (hu : u.IsCoveringFlat ⊥) : RepresentablyFlat u where
  cofiltered V := by
    obtain ⟨X, ⟨a⟩⟩ := (hu.nonempty V).of_bot
    have hne : Nonempty (StructuredArrow V u) := ⟨StructuredArrow.mk a⟩
    suffices h : IsCofilteredOrEmpty (StructuredArrow V u) from { h with nonempty := hne }
    constructor
    · intro x y
      obtain ⟨Z, p, q, c, h1, h2⟩ := (hu.pair x.hom y.hom).of_bot
      refine ⟨StructuredArrow.mk c, StructuredArrow.homMk p ?_, StructuredArrow.homMk q ?_, trivial⟩
      · simpa using h1
      · simpa using h2
    · intro x y f g
      have e : x.hom ≫ u.map f.right = x.hom ≫ u.map g.right := by
        rw [StructuredArrow.w f, StructuredArrow.w g]
      obtain ⟨Z, i, c, h1, h2⟩ := (hu.parallel x.hom f.right g.right e).of_bot
      refine ⟨StructuredArrow.mk c, StructuredArrow.homMk i ?_, ?_⟩
      · simpa using h2
      · ext
        exact h1

end CategoryTheory

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} {C : Type u₂} [Category.{v₁} I] [Category.{v₂} C] {p : C ⥤ I}

/-! ### Finite limits -/

section Limits

/-- A cleavage, with the coarsest topologies on the fibres. -/
def trivialFibredSite (K : Cleavage p) (hK : ∀ ⦃i j : I⦄ (f : i ⟶ j), RepresentablyFlat (K.pullback f)) :
    FibredSite p where
  cleavage := K
  topology _ := ⊥
  isContinuous f := by
    have := hK f
    refine (Functor.isCoveringFlat_of_representablyFlat (K.pullback f) _).isContinuous ⟨fun {X S} hS => ?_⟩
    obtain rfl : S = ⊤ := GrothendieckTopology.trivial_covering.1 hS
    refine GrothendieckTopology.trivial_covering.2 (top_unique fun Y g _ => ?_)
    exact ⟨X, 𝟙 X, g, trivial, by simp⟩

variable [p.IsFibered] [IsCofiltered I] {L : Type u₃} [Category.{v₃} L] (Q : C ⥤ L)
  [Q.IsLocalization (cartesianArrows p)] (K : Cleavage p)
  (hK : ∀ ⦃i j : I⦄ (f : i ⟶ j), RepresentablyFlat (K.pullback f))

include Q K hK

/-- If the inverse image functors are flat, the functors from the fibres to the limit are flat. -/
theorem representablyFlat_fibre (i : I) : RepresentablyFlat ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q) := by
  let A := trivialFibredSite K hK
  have h := (A.isSiteFunctor_fibre Q (fun i j f => by
    have := hK f
    exact Functor.isCoveringFlat_of_representablyFlat (K.pullback f) _) i).flat
  refine Functor.IsCoveringFlat.representablyFlat ?_
  have hL : A.limitTopology Q ≤ ⊥ := by
    intro X S hS
    refine hS ⊥ ⟨fun {X S} hS => ?_⟩
    let X₀ : Fiber p (p.obj X) := ⟨X, rfl⟩
    have h1 : FibredSite.trace X₀ S = (⊤ : Sieve X₀) := GrothendieckTopology.trivial_covering.1 hS
    have h2 : S (𝟙 X) := by
      have h3 : (FibredSite.trace X₀ S).arrows (𝟙 X₀) := by
        rw [h1]
        trivial
      exact h3
    refine GrothendieckTopology.trivial_covering.2 (top_unique fun Y g _ => ?_)
    exact ⟨X, 𝟙 X, g, h2, by simp⟩
  have hmono : ∀ {V : L} {P : ∀ ⦃W : L⦄, (W ⟶ V) → Prop}, (A.limitTopology Q).HoldsLocally P →
      (⊥ : GrothendieckTopology L).HoldsLocally P := by
    rintro V P ⟨S, hS, hP⟩
    exact ⟨S, hL V hS, hP⟩
  exact ⟨fun V => hmono (h.nonempty V), fun a b => hmono (h.pair a b), fun a u v e => hmono (h.parallel a u v e)⟩

/-- VI.8.3.4: the functors from the fibres to the limit keep the finite limits that exist. -/
theorem preservesFiniteLimits_fibre (i : I) :
    PreservesFiniteLimits ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q) := by
  have := representablyFlat_fibre Q K hK i
  exact preservesFiniteLimits_of_flat _

omit hK in
/-- A pair of arrows with the same target in the limit comes from a fibre. -/
theorem exists_cospan_fibre {x y z : L} (f : x ⟶ z) (g : y ⟶ z) :
    ∃ (k : I) (X Y Z : Fiber p k) (a : X ⟶ Z) (b : Y ⟶ Z) (ex : Q.obj X.val ≅ x) (ey : Q.obj Y.val ≅ y)
      (ez : Q.obj Z.val ≅ z), Q.map a.val ≫ ez.hom = ex.hom ≫ f ∧ Q.map b.val ≫ ez.hom = ey.hom ≫ g := by
  have := Localization.essSurj Q (cartesianArrows p)
  -- Write `f` and `g` as fractions.
  have key : ∀ {x z : L} (f : x ⟶ z) (Z₀ : C) (e : Q.obj Z₀ ≅ z), ∃ (X₁ : C) (a : X₁ ⟶ Z₀) (ex : Q.obj X₁ ≅ x),
      Q.map a ≫ e.hom = ex.hom ≫ f := by
    intro x z f Z₀ e
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p)
      ((Q.objObjPreimageIso x).hom ≫ f ≫ e.inv)
    have h1 : Q.map φ.s ≫ (Q.objObjPreimageIso x).hom ≫ f ≫ e.inv = Q.map φ.f := by
      rw [hφ]
      exact φ.map_s_comp_map Q _
    have hs : IsIso (Q.map φ.s) := Localization.inverts Q (cartesianArrows p) φ.s φ.hs
    refine ⟨φ.X', φ.f, asIso (Q.map φ.s) ≪≫ Q.objObjPreimageIso x, ?_⟩
    rw [← h1]
    simp
  obtain ⟨X₁, a, ex, ha⟩ := key f (Q.objPreimage z) (Q.objObjPreimageIso z)
  obtain ⟨Y₁, b, ey, hb⟩ := key g (Q.objPreimage z) (Q.objObjPreimageIso z)
  generalize Q.objPreimage z = Z₀, Q.objObjPreimageIso z = ez at a b ha hb
  obtain ⟨k, γ, δ, hγδ⟩ := IsCofiltered.cospan (p.map a) (p.map b)
  obtain ⟨X₂, t, htc, ht⟩ := FibredSite.exists_fibre_lift K γ
  obtain ⟨Y₂, s, hsc, hs⟩ := FibredSite.exists_fibre_lift K δ
  obtain ⟨Z₂, r, hrc, hr⟩ := FibredSite.exists_fibre_lift K (γ ≫ p.map a)
  have hal : p.IsHomLift (p.map a) a := IsHomLift.map p a
  have hbl : p.IsHomLift (p.map b) b := IsHomLift.map p b
  have htl : p.IsHomLift γ t := htc.toIsHomLift
  have hsl : p.IsHomLift δ s := hsc.toIsHomLift
  obtain ⟨a', ha'⟩ := FibredSite.exists_vertical _ r hrc (t ≫ a) inferInstance
  obtain ⟨b', hb'⟩ := FibredSite.exists_vertical _ r hrc (s ≫ b) (by rw [hγδ]; infer_instance)
  have ht' : IsIso (Q.map t) := Localization.inverts Q (cartesianArrows p) t ht
  have hs' : IsIso (Q.map s) := Localization.inverts Q (cartesianArrows p) s hs
  have hr' : IsIso (Q.map r) := Localization.inverts Q (cartesianArrows p) r hr
  refine ⟨k, X₂, Y₂, Z₂, a', b', asIso (Q.map t) ≪≫ ex, asIso (Q.map s) ≪≫ ey, asIso (Q.map r) ≪≫ ez, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, ← Category.assoc, ← Q.map_comp, ha', Q.map_comp,
      Category.assoc, ha, Category.assoc]
  · rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, ← Category.assoc, ← Q.map_comp, hb', Q.map_comp,
      Category.assoc, hb, Category.assoc]

/-- VI.8.3.4: the limit has fibre products. -/
theorem hasPullbacks_limit [∀ i, HasPullbacks (Fiber p i)] : HasPullbacks L := by
  refine @hasPullbacks_of_hasLimit_cospan _ _ fun {x y z} {f} {g} => ?_
  obtain ⟨k, X, Y, Z, a, b, ex, ey, ez, ha, hb⟩ := exists_cospan_fibre Q K f g
  have := preservesFiniteLimits_fibre Q K hK k
  have sq := (IsPullback.of_hasPullback a b).map ((Fiber.fiberInclusion : Fiber p k ⥤ C) ⋙ Q)
  have sq' : IsPullback (((Fiber.fiberInclusion : Fiber p k ⥤ C) ⋙ Q).map (pullback.fst a b) ≫ ex.hom)
      (((Fiber.fiberInclusion : Fiber p k ⥤ C) ⋙ Q).map (pullback.snd a b) ≫ ey.hom) f g :=
    sq.of_iso (Iso.refl _) ex ey ez (Category.id_comp _).symm (Category.id_comp _).symm ha hb
  exact sq'.hasPullback

/-- VI.8.3.13, the note in its proof: the limit has a final object. -/
theorem hasTerminal_limit [∀ i, HasTerminal (Fiber p i)] : HasTerminal L := by
  obtain ⟨i⟩ : Nonempty I := IsCofiltered.nonempty
  have := preservesFiniteLimits_fibre Q K hK i
  exact (terminalIsTerminal.isTerminalObj ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q) _).hasTerminal

end Limits

/-! ### Finite coverings -/

/-- Every covering sieve contains a finite covering family. -/
def HasFiniteCoverings {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → ∃ (ι : Type) (_ : Finite ι) (Y : ι → C) (g : ∀ k, Y k ⟶ X),
    Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J X

/-- The sieves of a topology all of whose inverse images contain finite covering families. -/
def finiteSubtopology {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) : GrothendieckTopology C where
  sieves X := {S | ∀ ⦃Z : C⦄ (h : Z ⟶ X), ∃ (ι : Type) (_ : Finite ι) (Y : ι → C) (g : ∀ k, Y k ⟶ Z),
    Sieve.ofArrows Y g ≤ S.pullback h ∧ Sieve.ofArrows Y g ∈ J Z}
  top_mem' X Z h := ⟨Unit, inferInstance, fun _ => Z, fun _ => 𝟙 Z, fun _ _ _ => trivial,
    J.superset_covering (S := ⊤) (fun W k _ => ⟨Z, k, 𝟙 Z, ⟨()⟩, Category.comp_id k⟩) (J.top_mem Z)⟩
  pullback_stable' X Y S f hS Z h := by
    rw [← Sieve.pullback_comp]
    exact hS (h ≫ f)
  transitive' X S hS R hR Z h := by
    obtain ⟨ι, _, Y, g, hle, hmem⟩ := hS h
    have hg : ∀ k, S (g k ≫ h) := fun k => hle _ (Sieve.ofArrows_mk Y g k)
    choose κ hκ W l hl hlm using fun k => hR (hg k) (𝟙 (Y k))
    refine ⟨Σ k, κ k, inferInstance, fun s => W s.1 s.2, fun s => l s.1 s.2 ≫ g s.1, ?_, ?_⟩
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨s⟩
      have h1 : R ((l s.1 s.2 ≫ 𝟙 _) ≫ g s.1 ≫ h) := hl s.1 _ (Sieve.ofArrows_mk (W s.1) (l s.1) s.2)
      change R ((l s.1 s.2 ≫ g s.1) ≫ h)
      simpa using h1
    · refine J.transitive hmem _ ?_
      rintro V _ ⟨V', a, _, ⟨k⟩, rfl⟩
      rw [Sieve.pullback_comp]
      refine J.pullback_stable a (J.superset_covering ?_ (hlm k))
      rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨s⟩
      exact Sieve.ofArrows_mk (fun s : Σ k, κ k => W s.1 s.2) (fun s => l s.1 s.2 ≫ g s.1) ⟨k, s⟩

namespace FibredSite

variable (A : FibredSite p) [p.IsFibered] [IsCofiltered I]

/-- VI.8.3.6: if every covering sieve of a fibre contains a finite covering family, then this is true for the limit
site. -/
theorem hasFiniteCoverings_limit (hA : ∀ i, HasFiniteCoverings (A.topology i)) {L : Type u₃} [Category.{v₃} L] (Q : C ⥤ L)
    [Q.IsLocalization (cartesianArrows p)] : HasFiniteCoverings (A.limitTopology Q) := by
  have hcov := A.coverPreserving_limitTopology Q
  have h : CoverPreserving A.totalTopology (finiteSubtopology (A.limitTopology Q)) Q := by
    refine ⟨fun {X S} hS Z h => ?_⟩
    -- Write the arrow to `Q(X)` as a fraction.
    have := Localization.essSurj Q (cartesianArrows p)
    let e := Q.objObjPreimageIso Z
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) (e.hom ≫ h)
    have h1 : Q.map φ.s ≫ e.hom ≫ h = Q.map φ.f := by
      rw [hφ]
      exact φ.map_s_comp_map Q _
    have hs : IsIso (Q.map φ.s) := Localization.inverts Q (cartesianArrows p) φ.s φ.hs
    have h2 := (A.mem_totalTopology_iff (⟨φ.X', rfl⟩ : Fiber p (p.obj φ.X')) _).1
      (A.totalTopology.pullback_stable φ.f hS)
    obtain ⟨ι, hι, Y, g, hle, hmem⟩ := hA _ _ h2
    refine ⟨ι, hι, fun k => Q.obj (Y k).val, fun k => Q.map (g k).val ≫ Q.map φ.s ≫ e.hom, ?_, ?_⟩
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨k⟩
      have h3 : S ((g k).val ≫ φ.f) := hle (g k) ⟨_, 𝟙 _, _, ⟨k⟩, Category.id_comp _⟩
      change (S.functorPushforward Q) ((Q.map (g k).val ≫ Q.map φ.s ≫ e.hom) ≫ h)
      rw [Category.assoc, Category.assoc, h1, ← Q.map_comp]
      exact Sieve.image_mem_functorPushforward _ _ h3
    · -- The image of the finite covering family, transported by an isomorphism.
      have h3 := hcov.cover_preserve ((A.coverPreserving_fiberInclusion (p.obj φ.X')).cover_preserve hmem)
      have h4 := (A.limitTopology Q).pullback_stable (inv (Q.map φ.s ≫ e.hom)) h3
      refine (A.limitTopology Q).superset_covering ?_ h4
      rintro W l ⟨V, v, a, ⟨V', v', b, ⟨V'', c, _, ⟨k⟩, rfl⟩, rfl⟩, hl⟩
      have hl' : l = (a ≫ Q.map (b ≫ c.val)) ≫ Q.map (g k).val ≫ Q.map φ.s ≫ e.hom := by
        have h5 : l ≫ inv (Q.map φ.s ≫ e.hom) = a ≫ Q.map (b ≫ (c ≫ g k).val) := hl
        have h6 : Q.map (b ≫ (c ≫ g k).val) = Q.map (b ≫ c.val) ≫ Q.map (g k).val := by
          rw [← Q.map_comp]
          exact congrArg Q.map (Category.assoc _ _ _).symm
        rw [IsIso.comp_inv_eq, h6] at h5
        rw [h5]
        simp only [Category.assoc]
      rw [hl']
      exact Sieve.downward_closed _ (Sieve.ofArrows_mk _ _ k) _
  intro X S hS
  have := hS _ h (𝟙 X)
  rwa [Sieve.pullback_id] at this

end FibredSite

/-! ### Coherent topoi -/

namespace FibredSite

variable {C : Type w} [SmallCategory C] {p : C ⥤ I} [p.IsFibered] [IsCofiltered I] (A : FibredSite p)
  [∀ i, HasFiniteLimits (Fiber p i)]
  (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsMorphismOfSites (A.topology j) (A.topology i))
  (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesFiniteLimits (A.cleavage.pullback f))
  (hfin : ∀ i, HasFiniteCoverings (A.topology i))

omit [p.IsFibered] [IsCofiltered I] in
include hlex in
theorem representablyFlat_pullback ⦃i j : I⦄ (f : i ⟶ j) : RepresentablyFlat (A.cleavage.pullback f) := by
  have := hlex f
  exact flat_of_preservesFiniteLimits _

include hlex hfin in
/-- VI.8.3.13, first part, in terms of sites: `p` is a fibred site over a cofiltered category. The fibres have finite limits,
the functors `f^*` keep them, and every covering sieve of a fibre contains a finite covering family. Then the topos of
the limit site is coherent. -/
theorem isCoherentTopos_limit :
    Topos.IsCoherentTopos (Sheaf (A.limitTopology (cartesianArrows p).Q) (Type w)) := by
  have h := A.representablyFlat_pullback hlex
  have := hasPullbacks_limit (cartesianArrows p).Q A.cleavage h
  have := hasTerminal_limit (cartesianArrows p).Q A.cleavage h
  exact Topos.isCoherentTopos_sheaf (A.hasFiniteCoverings_limit hfin (cartesianArrows p).Q)

include hlex hfin in
/-- VI.8.3.13, second part, in terms of sites: the morphism from the topos of the limit site to the topos of a fibre is
coherent. -/
theorem isCoherentMorphism_limit (i : I) :
    Topos.IsCoherentMorphism (A.isMorphismOfSites_fibre hA i).morphismOfTopoi := by
  have h := A.representablyFlat_pullback hlex
  have := hasPullbacks_limit (cartesianArrows p).Q A.cleavage h
  exact Topos.isCoherentMorphism_of_isMorphismOfSites (hfin i)
    (A.hasFiniteCoverings_limit hfin (cartesianArrows p).Q) (A.isMorphismOfSites_fibre hA i)

/-! ### Functoriality -/

section Map

variable {C' : Type w} [SmallCategory C'] {q : C' ⥤ I} [q.IsFibered] (B : FibredSite q)
  (m : C ⥤ C') (hm : (cartesianArrows p).IsInvertedBy (m ⋙ (cartesianArrows q).Q))
  (mi : ∀ i, Fiber p i ⥤ Fiber q i) (e : ∀ i, (Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m ≅ mi i ⋙ Fiber.fiberInclusion)

include hA e in
omit [∀ i, HasFiniteLimits (Fiber p i)] in
/-- VI.8.1.4 in terms of sites: let `m` be a cartesian functor between two fibred sites, which is a morphism of sites on each
fibre. Then the functor between the limit sites is a morphism of sites. ("Cartesian" is used in the form: the arrows `m(f)`,
for `f` cartesian, become isomorphisms in the limit.) -/
theorem isMorphismOfSites_lift
    (hB : ∀ ⦃i j : I⦄ (f : i ⟶ j), (B.cleavage.pullback f).IsMorphismOfSites (B.topology j) (B.topology i))
    (hmi : ∀ i, (mi i).IsMorphismOfSites (A.topology i) (B.topology i)) :
    (Localization.lift (m ⋙ (cartesianArrows q).Q) hm (cartesianArrows p).Q).IsMorphismOfSites
      (A.limitTopology (cartesianArrows p).Q) (B.limitTopology (cartesianArrows q).Q) := by
  rw [← isSiteFunctor_iff_isMorphismOfSites, A.isSiteFunctor_limit_iff _ _ (A.isCoveringFlat_pullback hA)]
  intro i
  have h1 : IsSiteFunctor (mi i) (A.topology i) (B.topology i) := (isSiteFunctor_iff_isMorphismOfSites _ _ _).2 (hmi i)
  have h2 := h1.comp (B.isSiteFunctor_fibre (cartesianArrows q).Q (B.isCoveringFlat_pullback hB) i)
  refine h2.of_iso ?_
  let fac : (cartesianArrows p).Q ⋙ Localization.lift (m ⋙ (cartesianArrows q).Q) hm (cartesianArrows p).Q ≅
    m ⋙ (cartesianArrows q).Q := Localization.fac _ hm _
  exact (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (e i).symm (cartesianArrows q).Q ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ fac.symm

include hlex hfin in
/-- VI.8.3.14, in terms of sites: under the hypotheses of 8.3.13 for both fibred sites, the morphism between the topoi of
the limit sites is coherent. -/
theorem isCoherentMorphism_lift [∀ i, HasFiniteLimits (Fiber q i)]
    (hB : ∀ ⦃i j : I⦄ (f : i ⟶ j), (B.cleavage.pullback f).IsMorphismOfSites (B.topology j) (B.topology i))
    (hBlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesFiniteLimits (B.cleavage.pullback f))
    (hBfin : ∀ i, HasFiniteCoverings (B.topology i))
    (hmi : ∀ i, (mi i).IsMorphismOfSites (A.topology i) (B.topology i)) :
    Topos.IsCoherentMorphism (A.isMorphismOfSites_lift hA B m hm mi e hB hmi).morphismOfTopoi := by
  have := hasPullbacks_limit (cartesianArrows p).Q A.cleavage (A.representablyFlat_pullback hlex)
  have := hasPullbacks_limit (cartesianArrows q).Q B.cleavage (B.representablyFlat_pullback hBlex)
  exact Topos.isCoherentMorphism_of_isMorphismOfSites (A.hasFiniteCoverings_limit hfin (cartesianArrows p).Q)
    (B.hasFiniteCoverings_limit hBfin (cartesianArrows q).Q) (A.isMorphismOfSites_lift hA B m hm mi e hB hmi)

end Map

end FibredSite

end SGA.SGA4.ExposeVI
