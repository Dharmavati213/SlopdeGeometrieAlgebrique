/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Sites.LocallyInjective
import SGA.SGA1.ExposeVI.Cleavage

/-!
# SGA 4 VI 7.4.1–7.4.4: the total topology of a fibred site

Let `p : C ⥤ I` be a fibred category, with a topology on each fibre, such that the inverse image functors `f^*` between
the fibres are continuous. SGA 7.2.1 asks in addition that `f^*` is a morphism of sites. This is not used here.

The total topology on `C` is defined by the rule of 7.4.2 1): a sieve on `X` covers iff its arrows in the fibre of `X`
cover `X`. Then it is proved that this is the coarsest topology for which the inclusions of the fibres are continuous.
-/

universe v₁ u₁ v₂ u₂ t w' w

open CategoryTheory Limits Functor SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} {C : Type u₂} [Category.{v₁} I] [Category.{v₂} C] {p : C ⥤ I}

/-- A fibred site (VI.7.2.1), in the weak form used here: a fibred category `p` with a cleavage `K`, with a topology on each
fibre, such that all the inverse image functors `f^*` are continuous. (SGA asks that `f^*` is a morphism of sites.) -/
structure FibredSite (p : C ⥤ I) where
  /-- A choice of inverse image functors. -/
  cleavage : Cleavage p
  /-- The topologies of the fibres. -/
  topology (i : I) : GrothendieckTopology (Fiber p i)
  /-- The inverse image functors are continuous. -/
  isContinuous {i j : I} (f : i ⟶ j) : (cleavage.pullback f).IsContinuous (topology j) (topology i)

namespace FibredSite

/-- An arrow between objects of two fibres lies over an arrow of the base. -/
theorem exists_isHomLift {i k : I} (Z : Fiber p k) (X : Fiber p i) (f : Z.val ⟶ X.val) :
    ∃ b : k ⟶ i, p.IsHomLift b f := by
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨X, rfl⟩ := X
  exact ⟨p.map f, IsHomLift.map p f⟩

theorem eq_of_isHomLift {i k : I} {Z : Fiber p k} {X : Fiber p i} (f : Z.val ⟶ X.val) {b b' : k ⟶ i}
    (h : p.IsHomLift b f) (h' : p.IsHomLift b' f) : b = b' :=
  (IsHomLift.fac p b f).trans (IsHomLift.fac p b' f).symm

/-- An arrow `f` over `b` goes through the inverse image: this is the vertical part. -/
noncomputable def vertical (K : Cleavage p) {i k : I} {Z : Fiber p k} {X : Fiber p i} (b : k ⟶ i)
    (f : Z.val ⟶ X.val) [p.IsHomLift b f] : Z ⟶ (K.pullback b).obj X :=
  ⟨IsCartesian.map p b (K.transport b X) f, inferInstance⟩

theorem vertical_transport (K : Cleavage p) {i k : I} {Z : Fiber p k} {X : Fiber p i} (b : k ⟶ i)
    (f : Z.val ⟶ X.val) [p.IsHomLift b f] : (vertical K b f).val ≫ K.transport b X = f :=
  IsCartesian.fac p b (K.transport b X) f

theorem vertical_comp (K : Cleavage p) {i k : I} {Z : Fiber p k} {Y X : Fiber p i} (b : k ⟶ i)
    (f : Z.val ⟶ Y.val) [p.IsHomLift b f] (u : Y ⟶ X) [p.IsHomLift b (f ≫ u.val)] :
    vertical K b (f ≫ u.val) = vertical K b f ≫ (K.pullback b).map u := by
  refine Subtype.ext ?_
  have h : p.IsHomLift (𝟙 k) (vertical K b (f ≫ u.val)).val := (vertical K b (f ≫ u.val)).2
  have h' : p.IsHomLift (𝟙 k) (vertical K b f ≫ (K.pullback b).map u).val :=
    (vertical K b f ≫ (K.pullback b).map u).2
  refine IsCartesian.ext p b (K.transport b X) _ _ ?_
  rw [vertical_transport, fiber_comp_val, Category.assoc, K.transport_natural, ← Category.assoc,
    vertical_transport]

theorem isHomLift_comp_val {i k : I} {Z : Fiber p k} {Y X : Fiber p i} (b : k ⟶ i)
    (f : Z.val ⟶ Y.val) [p.IsHomLift b f] (u : Y ⟶ X) : p.IsHomLift b (f ≫ u.val) := by
  have : p.IsHomLift (𝟙 i) u.val := u.2
  have h : p.IsHomLift (b ≫ 𝟙 i) (f ≫ u.val) := inferInstance
  rwa [Category.comp_id] at h

theorem presheaf_map_map (G : Cᵒᵖ ⥤ Type t) {W Z Y : C} (a : W ⟶ Z) (h : Z ⟶ Y) (c : G.obj (Opposite.op Y)) :
    G.map a.op (G.map h.op c) = G.map (a ≫ h).op c := by
  rw [← Functor.map_comp_apply, ← op_comp]

variable (A : FibredSite p)

theorem coverPreserving {i j : I} (f : i ⟶ j) :
    CoverPreserving (A.topology j) (A.topology i) (A.cleavage.pullback f) := by
  have := A.isContinuous f
  exact CoverPreserving.of_isContinuous _ _ _

/-- The trace of a sieve on the fibre. -/
abbrev trace {i : I} (X : Fiber p i) (S : Sieve X.val) : Sieve X :=
  Sieve.functorPullback (Fiber.fiberInclusion : Fiber p i ⥤ C) (X := X) S

/-- The inverse image of a sieve with covering trace has a covering trace. -/
theorem trace_pullback_mem {i k : I} {X : Fiber p i} {Z : Fiber p k} (S : Sieve X.val)
    (hS : trace X S ∈ A.topology i X) (g : Z.val ⟶ X.val) : trace Z (S.pullback g) ∈ A.topology k Z := by
  obtain ⟨b, hb⟩ := exists_isHomLift Z X g
  refine (A.topology k).superset_covering ?_
    ((A.topology k).pullback_stable (vertical A.cleavage b g) ((A.coverPreserving b).cover_preserve hS))
  rintro W w ⟨X', s, a, hs, hw⟩
  change S.arrows (w.val ≫ g)
  have h1 : w.val ≫ (vertical A.cleavage b g).val = a.val ≫ ((A.cleavage.pullback b).map s).val :=
    congrArg (fun r => r.val) hw
  rw [← vertical_transport A.cleavage b g, reassoc_of% h1, A.cleavage.transport_natural]
  exact S.downward_closed (S.downward_closed hs _) _

/-- VI.7.4.1: the total topology. It is defined by the rule of 7.4.2 1). See `totalTopology_le` and
`isContinuous_fiberInclusion` for SGA's definition. -/
def totalTopology : GrothendieckTopology C where
  sieves X := {S | trace (⟨X, rfl⟩ : Fiber p (p.obj X)) S ∈ A.topology (p.obj X) ⟨X, rfl⟩}
  top_mem' X := (A.topology _).top_mem _
  pullback_stable' X Y S f hS :=
    A.trace_pullback_mem (X := ⟨X, rfl⟩) (Z := ⟨Y, rfl⟩) S hS f
  transitive' X S hS R hR := by
    refine (A.topology _).transitive hS _ fun Y f hf => ?_
    obtain ⟨Y, hY⟩ := Y
    have h := hR (Y := Y) (f := f.val) hf
    have key : ∀ (i : I) (e : p.obj Y = i) (T : Sieve Y),
        trace (⟨Y, rfl⟩ : Fiber p (p.obj Y)) T ∈ A.topology _ ⟨Y, rfl⟩ →
          trace (⟨Y, e⟩ : Fiber p i) T ∈ A.topology i ⟨Y, e⟩ := by
      rintro i rfl T hT
      exact hT
    refine (A.topology _).superset_covering ?_ (key _ hY _ h)
    exact fun W w hw => hw

theorem mem_totalTopology_iff {i : I} (X : Fiber p i) (S : Sieve X.val) :
    S ∈ A.totalTopology X.val ↔ trace X S ∈ A.topology i X := by
  obtain ⟨X, rfl⟩ := X
  exact Iff.rfl

/-- VI.7.4.2 1): a sieve on `X` covers for the total topology iff it contains a covering sieve of the fibre. -/
theorem mem_totalTopology_iff_exists {i : I} (X : Fiber p i) (S : Sieve X.val) :
    S ∈ A.totalTopology X.val ↔
      ∃ R ∈ A.topology i X, ∀ ⦃Y : Fiber p i⦄ (f : Y ⟶ X), R f → S f.val := by
  rw [mem_totalTopology_iff]
  exact ⟨fun h => ⟨_, h, fun _ _ hf => hf⟩, fun ⟨R, hR, h⟩ => (A.topology i).superset_covering h hR⟩

/-- A covering sieve of a fibre generates a covering sieve. -/
theorem coverPreserving_fiberInclusion (i : I) :
    CoverPreserving (A.topology i) A.totalTopology (Fiber.fiberInclusion : Fiber p i ⥤ C) where
  cover_preserve {X S} hS :=
    (A.mem_totalTopology_iff_exists X _).2 ⟨S, hS, fun _ _ hf => Sieve.image_mem_functorPushforward _ _ hf⟩

/-- VI.7.4.2 3): the inclusions of the fibres are cocontinuous. -/
theorem isCocontinuous_fiberInclusion (i : I) :
    (Fiber.fiberInclusion : Fiber p i ⥤ C).IsCocontinuous (A.topology i) A.totalTopology where
  cover_lift {X S} hS := (A.mem_totalTopology_iff X S).1 hS

/-- The key point: let `G` be a sheaf for the total topology, and let `x` be a compatible family on a covering sieve of a
fibre. Two arrows from an object of any fibre give the same element. -/
theorem map_eq_of_compatible {G : Cᵒᵖ ⥤ Type (max u₂ v₂)} (hG : Presieve.IsSheaf A.totalTopology G) {i : I}
    {X : Fiber p i} {R : Sieve X} (hR : R ∈ A.topology i X)
    {x : Presieve.FamilyOfElements ((Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ G) R.arrows}
    (hx : x.Compatible) {k : I} (Z : Fiber p k) {Y Y' : Fiber p i} (h : Z.val ⟶ Y.val) (h' : Z.val ⟶ Y'.val)
    {g : Y ⟶ X} {g' : Y' ⟶ X} (hg : R g) (hg' : R g') (e : h ≫ g.val = h' ≫ g'.val) :
    G.map h.op (x g hg) = G.map h'.op (x g' hg') := by
  -- All arrows lie over the same arrow `b` of the base.
  obtain ⟨b, hb⟩ := exists_isHomLift Z Y h
  obtain ⟨b', hb'⟩ := exists_isHomLift Z Y' h'
  have hc : p.IsHomLift b (h ≫ g.val) := isHomLift_comp_val b h g
  have hc' : p.IsHomLift b' (h' ≫ g'.val) := isHomLift_comp_val b' h' g'
  obtain rfl : b = b' := eq_of_isHomLift (h ≫ g.val) hc (by rw [e]; exact hc')
  have hcon := A.isContinuous b
  -- The sheaf on the fibre over `k` generated by `G`.
  let F : (Fiber p k)ᵒᵖ ⥤ Type (max u₂ v₂) := (Fiber.fiberInclusion : Fiber p k ⥤ C).op ⋙ G
  let H : (Fiber p k)ᵒᵖ ⥤ Type (max u₂ v₂) := (A.topology k).sheafify F
  let η : F ⟶ H := (A.topology k).toSheafify F
  have hH : Presieve.IsSheaf (A.topology k) H :=
    (isSheaf_iff_isSheaf_of_type _ _).1 ((A.topology k).sheafify_isSheaf F)
  have hinj : ∀ (W : Fiber p k) (a a' : F.obj (Opposite.op W)), η.app _ a = η.app _ a' → a = a' := by
    intro W a a' haa
    have hl : Presheaf.IsLocallyInjective (A.topology k) η := inferInstance
    have hm := Presheaf.equalizerSieve_mem (A.topology k) η a a' haa
    have hm' := (A.coverPreserving_fiberInclusion k).cover_preserve hm
    refine (hG _ hm').isSeparatedFor.ext ?_
    rintro V f ⟨W', f', q, hf', rfl⟩
    have h1 : G.map (Fiber.fiberInclusion.map f').op a = G.map (Fiber.fiberInclusion.map f').op a' := hf'
    rw [op_comp, G.map_comp]
    exact congrArg (G.map q.op) h1
  -- The family on the inverse image.
  let z : Presieve.FamilyOfElements ((A.cleavage.pullback b).op ⋙ H) R.arrows := fun Y u hu =>
    η.app (Opposite.op ((A.cleavage.pullback b).obj Y)) (G.map (A.cleavage.transport b Y).op (x u hu))
  have hz : z.Compatible := by
    intro Y₁ Y₂ W a₁ a₂ u₁ u₂ hu₁ hu₂ hau
    have hcomp := hx a₁ a₂ hu₁ hu₂ hau
    have key : ∀ {Y₁ : Fiber p i} (a₁ : W ⟶ Y₁) (c : G.obj (Opposite.op Y₁.val)),
        H.map ((A.cleavage.pullback b).map a₁).op (η.app (Opposite.op ((A.cleavage.pullback b).obj Y₁))
          (G.map (A.cleavage.transport b Y₁).op c)) =
        η.app (Opposite.op ((A.cleavage.pullback b).obj W)) (G.map (A.cleavage.transport b W).op
          (G.map a₁.val.op c)) := by
      intro Y₁ a₁ c
      have h1 := congrArg (fun r => (ConcreteCategory.hom r) (G.map (A.cleavage.transport b Y₁).op c))
        (η.naturality ((A.cleavage.pullback b).map a₁).op)
      refine h1.symm.trans (congrArg (η.app _) ?_)
      change G.map ((A.cleavage.pullback b).map a₁).val.op (G.map (A.cleavage.transport b Y₁).op c) = _
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        A.cleavage.transport_natural]
    exact (key a₁ _).trans ((congrArg _ (congrArg _ hcomp)).trans (key a₂ _).symm)
  obtain ⟨τ, hτ, -⟩ := Functor.op_comp_isSheaf_of_isSheaf_type (A.cleavage.pullback b) (A.topology i) hH R hR z hz
  -- The image of both elements in `H` comes from `τ`.
  have key2 : ∀ {Y : Fiber p i} (h : Z.val ⟶ Y.val) [p.IsHomLift b h] {g : Y ⟶ X} (hg : R g)
      [p.IsHomLift b (h ≫ g.val)],
      η.app (Opposite.op Z) (G.map h.op (x g hg)) = H.map (vertical A.cleavage b (h ≫ g.val)).op τ := by
    intro Y h _ g hg _
    rw [vertical_comp, op_comp, Functor.map_comp_apply]
    have h1 : H.map ((A.cleavage.pullback b).map g).op τ = _ := hτ g hg
    rw [h1]
    have h2 := congrArg (fun r => (ConcreteCategory.hom r) (G.map (A.cleavage.transport b Y).op (x g hg)))
      (η.naturality (vertical A.cleavage b h).op)
    refine Eq.trans (congrArg (η.app _) ?_) h2
    have h3 : ∀ c : G.obj (Opposite.op Y.val), G.map h.op c =
        G.map (vertical A.cleavage b h).val.op (G.map (A.cleavage.transport b Y).op c) := fun c => by
      rw [← Functor.map_comp_apply, ← op_comp, vertical_transport]
    exact h3 _
  refine hinj Z _ _ ((key2 h hg).trans (Eq.trans ?_ (key2 h' hg').symm))
  have key3 : ∀ (f f' : Z.val ⟶ X.val) [p.IsHomLift b f] [p.IsHomLift b f'], f = f' →
      vertical A.cleavage b f = vertical A.cleavage b f' := by
    rintro f f' _ _ rfl
    rfl
  rw [key3 _ _ e]

/-- VI.7.4.4 1), one half: a sheaf for the total topology gives a sheaf on each fibre. -/
theorem isSheaf_fiberInclusion {G : Cᵒᵖ ⥤ Type (max u₂ v₂)} (hG : Presieve.IsSheaf A.totalTopology G) (i : I) :
    Presieve.IsSheaf (A.topology i) ((Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ G) := by
  intro X R hR x hx
  have hS := (A.coverPreserving_fiberInclusion i).cover_preserve hR
  -- Extend the family to the sieve generated by `R`.
  let y : Presieve.FamilyOfElements G (R.functorPushforward (Fiber.fiberInclusion : Fiber p i ⥤ C)).arrows :=
    fun Z f hf => G.map hf.choose_spec.choose_spec.choose.op
      (x hf.choose_spec.choose hf.choose_spec.choose_spec.choose_spec.1)
  have hy : ∀ {Z : C} (f : Z ⟶ X.val) (hf : (R.functorPushforward
      (Fiber.fiberInclusion : Fiber p i ⥤ C)).arrows f) {Y : Fiber p i} (g : Y ⟶ X) (hg : R g) (h : Z ⟶ Y.val),
      f = h ≫ g.val → y f hf = G.map h.op (x g hg) := by
    intro Z f hf Y g hg h e
    refine A.map_eq_of_compatible hG hR hx (⟨Z, rfl⟩ : Fiber p (p.obj Z)) _ _ _ _ ?_
    exact hf.choose_spec.choose_spec.choose_spec.2.symm.trans e
  have hyc : y.Compatible := by
    intro Z₁ Z₂ W a₁ a₂ f₁ f₂ hf₁ hf₂ haf
    obtain ⟨Y₁, g₁, h₁, hg₁, e₁⟩ := id hf₁
    obtain ⟨Y₂, g₂, h₂, hg₂, e₂⟩ := id hf₂
    rw [hy f₁ hf₁ g₁ hg₁ h₁ e₁, hy f₂ hf₂ g₂ hg₂ h₂ e₂]
    refine (presheaf_map_map G a₁ h₁ _).trans (Eq.trans ?_ (presheaf_map_map G a₂ h₂ _).symm)
    refine A.map_eq_of_compatible hG hR hx (⟨W, rfl⟩ : Fiber p (p.obj W)) _ _ _ _ ?_
    rw [e₁, e₂] at haf
    exact (Category.assoc _ _ _).trans (haf.trans (Category.assoc _ _ _).symm)
  obtain ⟨s, hs, hu⟩ := hG _ hS y hyc
  refine ⟨s, fun Y g hg => ?_, fun s' hs' => hu s' fun Z f hf => ?_⟩
  · have h1 := hs g.val (Sieve.image_mem_functorPushforward _ _ hg)
    refine h1.trans ((hy g.val _ g hg (𝟙 _) (Category.id_comp _).symm).trans ?_)
    rw [op_id]
    exact Functor.map_id_apply G _ _
  · obtain ⟨Y, g, h, hg, e⟩ := id hf
    rw [hy f hf g hg h e, ← hs' g hg, e, op_comp, Functor.map_comp_apply]
    rfl

/-- VI.7.4.1: the inclusions of the fibres are continuous for the total topology. -/
theorem isContinuous_fiberInclusion (i : I) :
    (Fiber.fiberInclusion : Fiber p i ⥤ C).IsContinuous (A.topology i) A.totalTopology where
  op_comp_isSheaf_of_types G := by
    have e : Presieve.IsSheaf A.totalTopology (G.obj) := (isSheaf_iff_isSheaf_of_type _ _).1 G.property
    exact A.isSheaf_fiberInclusion e i

/-- VI.7.4.1: the total topology is the coarsest topology for which the inclusions of the fibres are continuous. -/
theorem totalTopology_le (T : GrothendieckTopology C)
    (hT : ∀ i, (Fiber.fiberInclusion : Fiber p i ⥤ C).IsContinuous (A.topology i) T) :
    A.totalTopology ≤ T := by
  intro X S hS
  have := hT (p.obj X)
  have h := (CoverPreserving.of_isContinuous (Fiber.fiberInclusion : Fiber p (p.obj X) ⥤ C)
    (A.topology (p.obj X)) T).cover_preserve
      ((A.mem_totalTopology_iff (⟨X, rfl⟩ : Fiber p (p.obj X)) S).1 hS)
  refine T.superset_covering ?_ h
  rintro Y f ⟨Z, g, k, hg, rfl⟩
  exact S.downward_closed hg k

/-- VI.7.4.4 1): a presheaf of sets on `C` is a sheaf for the total topology iff its restriction to each fibre is a
sheaf. -/
theorem isSheaf_totalTopology_iff (G : Cᵒᵖ ⥤ Type t) :
    Presieve.IsSheaf A.totalTopology G ↔
      ∀ i, Presieve.IsSheaf (A.topology i) ((Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ G) := by
  constructor
  · intro hG i
    have := A.isContinuous_fiberInclusion i
    exact Functor.op_comp_isSheaf_of_isSheaf_type _ _ hG
  · intro hG X S hS x hx
    let X₀ : Fiber p (p.obj X) := ⟨X, rfl⟩
    have hS' : trace X₀ S ∈ A.topology _ X₀ := (A.mem_totalTopology_iff X₀ S).1 hS
    let x' : Presieve.FamilyOfElements ((Fiber.fiberInclusion : Fiber p (p.obj X) ⥤ C).op ⋙ G)
      (trace X₀ S).arrows := fun Y f hf => x f.val hf
    have hx' : x'.Compatible := fun Y₁ Y₂ Z a₁ a₂ f₁ f₂ h₁ h₂ e =>
      hx a₁.val a₂.val h₁ h₂ (congrArg (fun r => r.val) e)
    obtain ⟨s, hs, hu⟩ := hG _ _ hS' x' hx'
    refine ⟨s, fun Z f hf => ?_, fun s' hs' => hu s' fun Y f hf => hs' f.val hf⟩
    -- Check the equality on a covering of `Z` in its fibre.
    let Z₀ : Fiber p (p.obj Z) := ⟨Z, rfl⟩
    obtain ⟨b, hb⟩ := exists_isHomLift Z₀ X₀ f
    have hcov := (A.topology _).pullback_stable (vertical A.cleavage b (Z := Z₀) (X := X₀) f)
      ((A.coverPreserving b).cover_preserve hS')
    refine (hG _ _ hcov).isSeparatedFor.ext ?_
    rintro W w ⟨X', g, a, hg, hw⟩
    have hw' : w.val ≫ f = (a.val ≫ A.cleavage.transport b X') ≫ g.val := by
      have h1 : w.val ≫ (vertical A.cleavage b (Z := Z₀) (X := X₀) f).val =
        a.val ≫ ((A.cleavage.pullback b).map g).val := congrArg (fun r => r.val) hw
      have h2 := vertical_transport A.cleavage b (Z := Z₀) (X := X₀) f
      calc w.val ≫ f = w.val ≫ (vertical A.cleavage b (Z := Z₀) (X := X₀) f).val ≫
              A.cleavage.transport b X₀ := by rw [h2]
        _ = a.val ≫ ((A.cleavage.pullback b).map g).val ≫ A.cleavage.transport b X₀ := by
              rw [reassoc_of% h1]
        _ = _ := by rw [A.cleavage.transport_natural, Category.assoc]
    have e1 : G.map w.val.op (G.map f.op s) = G.map (a.val ≫ A.cleavage.transport b X').op
        (G.map g.val.op s) := by
      refine (presheaf_map_map G w.val f s).trans (Eq.trans ?_ (presheaf_map_map G _ g.val s).symm)
      exact congrArg (fun r : W.val ⟶ X => G.map r.op s) hw'
    have e2 : G.map w.val.op (x f hf) = G.map (a.val ≫ A.cleavage.transport b X').op (x g.val hg) :=
      hx w.val (a.val ≫ A.cleavage.transport b X') hf hg hw'
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg _ (hs g hg)

/-- VI.7.4.4 2): a functor from `C` to a site is continuous for the total topology iff its restriction to each fibre is
continuous. -/
theorem isContinuous_totalTopology_iff {D : Type w} [Category.{w'} D] (T : GrothendieckTopology D) (m : C ⥤ D) :
    m.IsContinuous A.totalTopology T ↔
      ∀ i, ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m).IsContinuous (A.topology i) T := by
  constructor
  · intro h i
    have := A.isContinuous_fiberInclusion i
    exact Functor.isContinuous_comp _ _ (A.topology i) A.totalTopology T
  · intro h
    refine ⟨fun G => (A.isSheaf_totalTopology_iff _).2 fun i => ?_⟩
    have := h i
    exact Functor.op_comp_isSheaf_of_isSheaf_type ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m) (A.topology i)
      ((isSheaf_iff_isSheaf_of_type _ _).1 G.property)

/-- VI.7.4.2 2): the total topology induces on each fibre its topology. -/
theorem inducedTopology_totalTopology (i : I) :
    (Fiber.fiberInclusion : Fiber p i ⥤ C).inducedTopology A.totalTopology = A.topology i := by
  refine le_antisymm ?_ (Functor.le_inducedTopology_iff.2 (A.isContinuous_fiberInclusion i))
  intro X S hS
  have hcon : (Fiber.fiberInclusion : Fiber p i ⥤ C).IsContinuous
      ((Fiber.fiberInclusion : Fiber p i ⥤ C).inducedTopology A.totalTopology) A.totalTopology :=
    Functor.le_inducedTopology_iff.1 le_rfl
  have h := (CoverPreserving.of_isContinuous (Fiber.fiberInclusion : Fiber p i ⥤ C) _ A.totalTopology).cover_preserve hS
  refine (A.topology i).superset_covering ?_ ((A.mem_totalTopology_iff X _).1 h)
  rintro Z f ⟨Y, g, k, hg, e⟩
  -- The arrow `k` is vertical.
  have hf : p.IsHomLift (𝟙 i) f.val := f.2
  have hgl : p.IsHomLift (𝟙 i) g.val := g.2
  obtain ⟨b, hb⟩ := exists_isHomLift Z Y k
  have hk : p.IsHomLift (𝟙 i) k := by
    have h1 : p.IsHomLift b (k ≫ g.val) := isHomLift_comp_val (Z := Z) (Y := Y) b k g
    have h2 : b = 𝟙 i := eq_of_isHomLift (Z := Z) (X := X) (k ≫ g.val) h1 (by
      have e3 : f.val = k ≫ g.val := e
      exact e3 ▸ hf)
    rwa [h2] at hb
  have e3 : f = (⟨k, hk⟩ : Z ⟶ Y) ≫ g := Subtype.ext e
  rw [e3]
  exact S.downward_closed hg _

end FibredSite

end SGA.SGA4.ExposeVI
