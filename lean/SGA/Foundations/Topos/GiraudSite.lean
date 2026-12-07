/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LeftExact
import SGA.Foundations.Topos.GiraudExactness

/-!
# Giraud's theorem: the site of generators

Let `E` be a category with Giraud's exactness conditions (`GiraudExactness.lean`). Let `C` be a
small category and `F : C ⥤ E` a fully faithful functor whose objects generate `E`. A sieve on `c`
covers `c` if its arrows, seen in `E`, are jointly epimorphic. We show that this is a topology on
`C`, and that `E` is equivalent to the category of sheaves of sets on `C`: an object `X` of `E` goes
to the sheaf `c ↦ Hom(F c, X)`. (SGA 4 IV 1.2, (ii) ⇒ (i), and 1.2.1.)

## Main results

* `Giraud.Generating`: the objects of `C` generate `E`.
* `Giraud.topology`: the topology on `C`.
* `Giraud.sheafFunctor`: the functor from `E` to the sheaves on `C`.
* `Giraud.isEquivalence_sheafFunctor`: it is an equivalence.
-/

universe w u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Giraud

variable {E : Type u} [Category.{w} E] {C : Type w} [SmallCategory C] (F : C ⥤ E)

/-- The objects of `C` generate `E`: two arrows that agree on all the objects of `C` are equal. -/
def Generating : Prop :=
  ∀ ⦃X Y : E⦄ (a b : X ⟶ Y), (∀ (c : C) (t : F.obj c ⟶ X), t ≫ a = t ≫ b) → a = b

variable {F} (hE : Exactness.{w} E) (hF : Generating F)

include hE hF

/-- Two maps out of `Z` are equal if they agree on the maps `F c → Z` that land in one piece of a
given sum. -/
theorem hom_ext_of_sigma {ι : Type w} (A : ι → E) [HasCoproduct A] {Z X : E} (g : Z ⟶ ∐ A)
    {h h' : Z ⟶ X} (H : ∀ (c : C) (t : F.obj c ⟶ Z) (i : ι) (s : F.obj c ⟶ A i),
      t ≫ g = s ≫ Sigma.ι A i → t ≫ h = t ≫ h') : h = h' :=
  hE.hom_ext_of_sigma A g fun i W t s hts => hF _ _ fun c t' => by
    rw [← Category.assoc, ← Category.assoc]
    exact H c (t' ≫ t) i (t' ≫ s) (by rw [Category.assoc, hts, Category.assoc])

/-- Two maps out of `Z` are equal if they agree on the maps `F c → Z` that land in one piece of each
of two given sums. -/
theorem hom_ext_of_sigma₂ {ι ι' : Type w} (A : ι → E) [HasCoproduct A] (B : ι' → E)
    [HasCoproduct B] {Z X : E} (g : Z ⟶ ∐ A) (g' : Z ⟶ ∐ B) {h h' : Z ⟶ X}
    (H : ∀ (c : C) (t : F.obj c ⟶ Z) (i : ι) (s : F.obj c ⟶ A i) (j : ι') (s' : F.obj c ⟶ B j),
      t ≫ g = s ≫ Sigma.ι A i → t ≫ g' = s' ≫ Sigma.ι B j → t ≫ h = t ≫ h') : h = h' := by
  refine hom_ext_of_sigma hE hF A g fun c t i s hs => ?_
  refine hom_ext_of_sigma hE hF B (t ≫ g') fun c' t' j s' hs' => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact H c' (t' ≫ t) i (t' ≫ s) j s' (by rw [Category.assoc, hs, Category.assoc])
    (by rw [Category.assoc, hs'])

omit [SmallCategory C] hE hF in
/-- A family of maps `a i : A i → X` is jointly epimorphic if and only if the map from its sum is an
epimorphism. -/
theorem epi_desc_iff {ι : Type w} (A : ι → E) [HasCoproduct A] {X : E} (a : ∀ i, A i ⟶ X) :
    Epi (Sigma.desc a) ↔ ∀ ⦃Y : E⦄ (h h' : X ⟶ Y), (∀ i, a i ≫ h = a i ≫ h') → h = h' := by
  refine ⟨fun _ Y h h' H => ?_, fun H => ⟨fun h h' hh => H _ _ fun i => ?_⟩⟩
  · rw [← cancel_epi (Sigma.desc a)]
    exact Sigma.hom_ext _ _ fun i => by simpa using H i
  · simpa using congrArg (fun t => Sigma.ι A i ≫ t) hh

/-- Descent: let `a i : F (c i) → X` be a jointly epimorphic family. A family of maps
`x i : F (c i) → Y` that agree wherever the `a i` agree comes from a unique map `X → Y`. -/
theorem existsUnique_desc {ι : Type w} (c : ι → C) {X Y : E} (a : ∀ i, F.obj (c i) ⟶ X)
    (ha : ∀ ⦃Z : E⦄ (h h' : X ⟶ Z), (∀ i, a i ≫ h = a i ≫ h') → h = h')
    (x : ∀ i, F.obj (c i) ⟶ Y)
    (hx : ∀ (i j : ι) (d : C) (s : F.obj d ⟶ F.obj (c i)) (s' : F.obj d ⟶ F.obj (c j)),
      s ≫ a i = s' ≫ a j → s ≫ x i = s' ≫ x j) :
    ∃! y : X ⟶ Y, ∀ i, a i ≫ y = x i := by
  have := hE.hasCoproducts
  have hepi : Epi (Sigma.desc a) := (epi_desc_iff _ a).2 ha
  have heff : EffectiveEpi (Sigma.desc a) := hE.effectiveEpi _
  have hdesc : ∀ {Z : E} (g₁ g₂ : Z ⟶ ∐ fun i => F.obj (c i)),
      g₁ ≫ Sigma.desc a = g₂ ≫ Sigma.desc a → g₁ ≫ Sigma.desc x = g₂ ≫ Sigma.desc x := by
    intro Z g₁ g₂ hg
    refine hom_ext_of_sigma₂ hE hF _ _ g₁ g₂ fun d t i s j s' hs hs' => ?_
    rw [reassoc_of% hs, reassoc_of% hs', Sigma.ι_desc, Sigma.ι_desc]
    refine hx i j d s s' ?_
    have h : t ≫ g₁ ≫ Sigma.desc a = t ≫ g₂ ≫ Sigma.desc a := by rw [hg]
    rw [reassoc_of% hs, reassoc_of% hs', Sigma.ι_desc, Sigma.ι_desc] at h
    exact h
  have hfac : Sigma.desc a ≫ EffectiveEpi.desc (Sigma.desc a) (Sigma.desc x) hdesc =
    Sigma.desc x := EffectiveEpi.fac _ _ _
  have hy (i : ι) : a i ≫ EffectiveEpi.desc (Sigma.desc a) (Sigma.desc x) hdesc = x i := by
    rw [← Sigma.ι_desc a i, Category.assoc, hfac, Sigma.ι_desc]
  exact ⟨_, hy, fun y hy' => ha _ _ fun i => (hy' i).trans (hy i).symm⟩

/-- A map `h : Z → Y` lifts through a monomorphism if all the `F c → Z → Y` do. -/
theorem exists_lift {M Y Z : E} (m : M ⟶ Y) [Mono m] (h : Z ⟶ Y)
    (H : ∀ (c : C) (t : F.obj c ⟶ Z), ∃ l : F.obj c ⟶ M, l ≫ m = t ≫ h) :
    ∃ l : Z ⟶ M, l ≫ m = h := by
  choose l hl using H
  obtain ⟨y, hy, -⟩ := existsUnique_desc hE hF (ι := Σ c, F.obj c ⟶ Z) (fun i => i.1)
    (fun i => i.2) (fun Y a b h => hF _ _ fun c t => h ⟨c, t⟩) (fun i => l i.1 i.2)
    fun i j d s s' hs => by
      rw [← cancel_mono m, Category.assoc, Category.assoc, hl, hl, reassoc_of% hs]
  refine ⟨y, hF _ _ fun c t => ?_⟩
  rw [← Category.assoc, hy ⟨c, t⟩, hl]

omit hE hF in
variable (F) in
/-- A sieve on `c` is covering if its arrows are jointly epimorphic in `E`. -/
def IsCovering {c : C} (S : Sieve c) : Prop :=
  ∀ ⦃Y : E⦄ (a b : F.obj c ⟶ Y), (∀ ⦃d : C⦄ (f : d ⟶ c), S f → F.map f ≫ a = F.map f ≫ b) → a = b

/-- Covering sieves are stable under base change. -/
theorem isCovering_pullback [F.Full] [F.Faithful] {c d : C} {S : Sieve c} (hS : IsCovering F S)
    (g : d ⟶ c) : IsCovering F (S.pullback g) := by
  intro Y a b hab
  have := hE.hasFiniteLimits
  have := hE.hasCoproducts
  let ι := Σ e : C, {f : e ⟶ c // S f}
  let A : ι → E := fun i => F.obj i.1
  let p : ∐ A ⟶ F.obj c := Sigma.desc fun i => F.map i.2.1
  have hp : Epi p := (epi_desc_iff _ _).2 fun Z h h' H => hS h h' fun e f hf => H ⟨e, f, hf⟩
  have hp' : Epi (pullback.snd p (F.map g)) := hE.epi_of_isPullback (IsPullback.of_hasPullback _ _)
  rw [← cancel_epi (pullback.snd p (F.map g))]
  refine hom_ext_of_sigma hE hF A (pullback.fst p (F.map g)) fun e t i s hs => ?_
  obtain ⟨k, hk⟩ := F.map_surjective (t ≫ pullback.snd p (F.map g))
  obtain ⟨l, hl⟩ := F.map_surjective s
  have hkl : k ≫ g = l ≫ i.2.1 := F.map_injective (by
    rw [F.map_comp, F.map_comp, hk, hl, Category.assoc, ← pullback.condition, reassoc_of% hs,
      Sigma.ι_desc])
  have hkS : S (k ≫ g) := by
    rw [hkl]
    exact S.downward_closed i.2.2 l
  rw [← Category.assoc, ← Category.assoc, ← hk]
  exact hab k hkS

/-- The topology on the category of generators: a sieve is covering if its arrows are jointly
epimorphic in `E`. -/
def topology [F.Full] [F.Faithful] : GrothendieckTopology C where
  sieves c := {S | IsCovering F S}
  top_mem' c := by
    intro Y a b h
    simpa using h (𝟙 c) trivial
  pullback_stable' _ _ _ g hS := isCovering_pullback hE hF hS g
  transitive' c S hS R hR := by
    intro Y a b h
    refine hS a b fun d f hf => hR hf _ _ fun e g hg => ?_
    rw [← Category.assoc, ← Category.assoc, ← F.map_comp]
    exact h _ hg

variable [F.Full] [F.Faithful]

omit hE hF in
variable (F) in
/-- The presheaf on the category of generators defined by an object of `E`. -/
def presheaf : E ⥤ Cᵒᵖ ⥤ Type w := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op

/-- The presheaf defined by an object of `E` is a sheaf. -/
theorem isSheaf_presheaf (X : E) : Presheaf.IsSheaf (topology hE hF) ((presheaf F).obj X) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro c S hS x hx
  obtain ⟨y, hy, huniq⟩ := existsUnique_desc hE hF (ι := Σ d : C, {f : d ⟶ c // S f})
    (fun i => i.1) (X := F.obj c) (Y := X) (fun i => F.map i.2.1)
    (fun Z h h' H => hS h h' fun d f hf => H ⟨d, f, hf⟩) (fun i => x i.2.1 i.2.2)
    (by
      intro i j d s s' hs
      obtain ⟨k, rfl⟩ := F.map_surjective s
      obtain ⟨l, rfl⟩ := F.map_surjective s'
      exact hx k l i.2.2 j.2.2 (F.map_injective (by rw [F.map_comp, F.map_comp, hs])))
  exact ⟨y, fun d f hf => hy ⟨d, f, hf⟩, fun y' hy' => huniq y' fun i => hy' i.2.1 i.2.2⟩

/-- The functor from `E` to the sheaves on the category of generators. -/
def sheafFunctor : E ⥤ Sheaf (topology hE hF) (Type w) :=
  ObjectProperty.lift _ (presheaf F) (isSheaf_presheaf hE hF)

omit hE [F.Full] [F.Faithful] in
/-- The functor from `E` to the presheaves on the category of generators is faithful. -/
theorem faithful_presheaf : (presheaf F).Faithful where
  map_injective h := hF _ _ fun c t => congrArg (fun s => s.app (op c) t) h

omit [F.Faithful] in
/-- The functor from `E` to the presheaves on the category of generators is full. -/
theorem full_presheaf : (presheaf F).Full where
  map_surjective {X Y} φ := by
    obtain ⟨y, hy, -⟩ := existsUnique_desc hE hF (ι := Σ c, F.obj c ⟶ X) (fun i => i.1)
      (fun i => i.2) (fun Z a b h => hF _ _ fun c t => h ⟨c, t⟩) (fun i => φ.app (op i.1) i.2)
      (by
        intro i j d s s' hs
        obtain ⟨k, rfl⟩ := F.map_surjective s
        obtain ⟨l, rfl⟩ := F.map_surjective s'
        have h₁ : φ.app (op d) (F.map k ≫ i.2) = F.map k ≫ φ.app (op i.1) i.2 :=
          congrArg (fun t => t i.2) (φ.naturality k.op)
        have h₂ : φ.app (op d) (F.map l ≫ j.2) = F.map l ≫ φ.app (op j.1) j.2 :=
          congrArg (fun t => t j.2) (φ.naturality l.op)
        rw [← h₁, ← h₂, hs])
    refine ⟨y, ?_⟩
    ext c t
    exact hy ⟨c.unop, t⟩

section EssSurj

/-- The index set: all the sections of `G`. -/
abbrev Sections (G : Cᵒᵖ ⥤ Type w) : Type w := Σ c : C, G.obj (op c)

/-- The sum, as a presheaf, of the presheaves of the objects `c`, one for each section of `G`. -/
def sectionsPresheaf (G : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj d := Σ i : Sections G, (d.unop ⟶ i.1)
  map f := ↾fun x => ⟨x.1, f.unop ≫ x.2⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, 𝟙 _ ≫ x.2⟩ : Σ i : Sections G, (d.unop ⟶ i.1)) = x
    rw [Category.id_comp]
  map_comp {d d' d''} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (g.unop ≫ f.unop) ≫ x.2⟩ : Σ i : Sections G, (d''.unop ⟶ i.1)) =
      ⟨x.1, g.unop ≫ f.unop ≫ x.2⟩
    rw [Category.assoc]

/-- The map from the sum of the presheaves of the objects `c` to `G`. -/
def sectionsPresheafDesc (G : Cᵒᵖ ⥤ Type w) : sectionsPresheaf G ⟶ G where
  app d := ↾fun x => G.map x.2.op x.1.2
  naturality {d d'} f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change G.map (f.unop ≫ x.2).op x.1.2 = G.map f (G.map x.2.op x.1.2)
    rw [op_comp, G.map_comp]
    rfl

variable [HasCoproducts.{w} E]

variable (F) in
/-- The sum in `E` of the objects `F c`, one for each section of `G`. -/
noncomputable abbrev sectionsSum (G : Cᵒᵖ ⥤ Type w) : E := ∐ fun i : Sections G => F.obj i.1

variable (F) in
/-- The inclusion of a summand. -/
noncomputable abbrev sectionsι {G : Cᵒᵖ ⥤ Type w} (i : Sections G) :
    F.obj i.1 ⟶ sectionsSum F G :=
  Sigma.ι (fun i : Sections G => F.obj i.1) i

variable (F) in
/-- The map from the sum as presheaves to the sum in `E`. -/
noncomputable def sectionsComparison (G : Cᵒᵖ ⥤ Type w) :
    sectionsPresheaf G ⟶ (presheaf F).obj (sectionsSum F G) where
  app d := ↾fun x => F.map x.2 ≫ sectionsι F x.1
  naturality {d d'} f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change F.map (f.unop ≫ x.2) ≫ sectionsι F x.1 = F.map f.unop ≫ F.map x.2 ≫ sectionsι F x.1
    rw [F.map_comp, Category.assoc]

/-- The comparison map becomes an isomorphism of sheaves. -/
theorem W_sectionsComparison (G : Cᵒᵖ ⥤ Type w) :
    (topology hE hF).W (sectionsComparison F G) := by
  have hdisj := hE.disjoint fun i : Sections G => F.obj i.1
  have : Presheaf.IsLocallyInjective (topology hE hF) (sectionsComparison F G) := by
    refine ⟨fun {d} x y hxy => ?_⟩
    obtain ⟨i, f⟩ := x
    obtain ⟨j, g⟩ := y
    have h : F.map f ≫ sectionsι F i = F.map g ≫ sectionsι F j := hxy
    by_cases hij : i = j
    · subst hij
      have hfg : f = g := by
        rw [cancel_mono] at h
        exact F.map_injective h
      subst hfg
      exact (topology hE hF).superset_covering (fun _ _ _ => rfl) ((topology hE hF).top_mem _)
    · obtain ⟨hI⟩ := hE.nonempty_isInitial_of_ne (fun i : Sections G => F.obj i.1) hij
        (F.map f) (F.map g) h
      intro Y a b _
      exact hI.hom_ext _ _
  have : Presheaf.IsLocallySurjective (topology hE hF) (sectionsComparison F G) := by
    refine ⟨fun {c} t => ?_⟩
    intro Y a b hab
    refine hom_ext_of_sigma hE hF (fun i : Sections G => F.obj i.1) (show F.obj c ⟶ _ from t)
      fun d t₁ i s hs => ?_
    obtain ⟨k, rfl⟩ := F.map_surjective t₁
    obtain ⟨l, rfl⟩ := F.map_surjective s
    exact hab k ⟨⟨i, l⟩, hs.symm⟩
  exact GrothendieckTopology.W_of_isLocallyBijective _ _

/-- Every sheaf on the category of generators comes from an object of `E`. -/
theorem mem_essImage (G : Sheaf (topology hE hF) (Type w)) :
    (sheafFunctor hE hF).essImage G := by
  have := hE.hasFiniteLimits
  -- the map from the sum to `G`
  obtain ⟨ε, hε⟩ := ((W_sectionsComparison hE hF G.obj) G.obj G.property).2
    (sectionsPresheafDesc G.obj)
  have hε' {c d : C} (i : G.obj.obj (op d)) (f : c ⟶ d) :
      ε.app (op c) (F.map f ≫ sectionsι F ⟨d, i⟩) = G.obj.map f.op i :=
    congrArg (fun t => t.app (op c) ⟨⟨d, i⟩, f⟩) hε
  have hε₁ {c : C} (i : G.obj.obj (op c)) : ε.app (op c) (sectionsι F ⟨c, i⟩) = i := by
    have h : F.map (𝟙 c) ≫ sectionsι F (⟨c, i⟩ : Sections G.obj) = sectionsι F ⟨c, i⟩ := by
      rw [F.map_id, Category.id_comp]
    rw [← h, hε', op_id, G.obj.map_id]
    rfl
  have hεn {c d : C} (f : d ⟶ c) (t : F.obj c ⟶ sectionsSum F G.obj) :
      ε.app (op d) (F.map f ≫ t) = G.obj.map f.op (ε.app (op c) t) :=
    congrArg (fun s => s t) (ε.naturality f.op)
  -- the relation
  let P := sectionsSum F G.obj
  let K := Σ c : C, {p : (F.obj c ⟶ P) × (F.obj c ⟶ P) // ε.app (op c) p.1 = ε.app (op c) p.2}
  let q₀ : (∐ fun k : K => F.obj k.1) ⟶ P ⨯ P := Sigma.desc fun k => prod.lift k.2.1.1 k.2.1.2
  obtain ⟨R, π, m, hπ, hm, hπm⟩ := hE.exists_factorization q₀
  have hπe : Epi π := by
    have : EffectiveEpi π := hπ _ _ _ (IsPullback.id_vert π)
    infer_instance
  have claim {c : C} (a b : F.obj c ⟶ P) :
      (∃ l, l ≫ m = prod.lift a b) ↔ ε.app (op c) a = ε.app (op c) b := by
    constructor
    · rintro ⟨l, hl⟩
      let T : Sieve c := Presheaf.equalizerSieve (F := G.obj) (ε.app (op c) a) (ε.app (op c) b)
      have hT : T ∈ topology hE hF c := by
        intro Y a' b' hab
        have : Epi (pullback.snd π l) := hE.epi_of_isPullback (IsPullback.of_hasPullback _ _)
        rw [← cancel_epi (pullback.snd π l)]
        refine hom_ext_of_sigma hE hF _ (pullback.fst π l) fun d t k s hs => ?_
        obtain ⟨f, hf⟩ := F.map_surjective (t ≫ pullback.snd π l)
        obtain ⟨g, rfl⟩ := F.map_surjective s
        have hlm : F.map f ≫ prod.lift a b = F.map g ≫ prod.lift k.2.1.1 k.2.1.2 := by
          rw [← hl, hf, Category.assoc, ← pullback.condition_assoc, hπm, reassoc_of% hs,
            Sigma.ι_desc]
        have hla : F.map f ≫ a = F.map g ≫ k.2.1.1 := by
          simpa using congrArg (fun t => t ≫ prod.fst) hlm
        have hlb : F.map f ≫ b = F.map g ≫ k.2.1.2 := by
          simpa using congrArg (fun t => t ≫ prod.snd) hlm
        have hfT : T f := by
          change G.obj.map f.op (ε.app (op c) a) = G.obj.map f.op (ε.app (op c) b)
          rw [← hεn, ← hεn, hla, hlb, hεn, hεn, k.2.2]
        rw [← Category.assoc, ← Category.assoc, ← hf]
        exact hab f hfT
      exact ((isSheaf_iff_isSheaf_of_type _ _).1 G.property T hT).isSeparatedFor.ext
        fun d f hf => hf
    · intro h
      refine ⟨Sigma.ι (fun k : K => F.obj k.1) ⟨c, (a, b), h⟩ ≫ π, ?_⟩
      rw [Category.assoc, hπm, Sigma.ι_desc]
  let p₁ : R ⟶ P := m ≫ prod.fst
  let p₂ : R ⟶ P := m ≫ prod.snd
  have hlift {c : C} (t : F.obj c ⟶ R) : t ≫ m = prod.lift (t ≫ p₁) (t ≫ p₂) := by
    ext <;> simp [p₁, p₂]
  have hR {c : C} (t : F.obj c ⟶ R) : ε.app (op c) (t ≫ p₁) = ε.app (op c) (t ≫ p₂) :=
    (claim _ _).1 ⟨t, hlift t⟩
  -- it is an equivalence relation
  have hjoint : JointlyMono₂ p₁ p₂ := ⟨fun W a b h₁ h₂ => by
    rw [← cancel_mono m]
    ext
    · simpa [p₁] using h₁
    · simpa [p₂] using h₂⟩
  obtain ⟨r, hr⟩ : ∃ r : P ⟶ R, r ≫ m = prod.lift (𝟙 P) (𝟙 P) :=
    exists_lift hE hF m _ fun c t => by
      obtain ⟨l, hl⟩ := (claim t t).2 rfl
      exact ⟨l, by rw [hl, prod.comp_lift, Category.comp_id]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : R ⟶ R, σ ≫ m = prod.lift p₂ p₁ :=
    exists_lift hE hF m _ fun c t => by
      obtain ⟨l, hl⟩ := (claim (t ≫ p₂) (t ≫ p₁)).2 (hR t).symm
      exact ⟨l, by rw [hl, prod.comp_lift]⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : pullback p₂ p₁ ⟶ R,
      τ ≫ m = prod.lift (pullback.fst p₂ p₁ ≫ p₁) (pullback.snd p₂ p₁ ≫ p₂) :=
    exists_lift hE hF m _ fun c t => by
      obtain ⟨l, hl⟩ := (claim (t ≫ pullback.fst p₂ p₁ ≫ p₁) (t ≫ pullback.snd p₂ p₁ ≫ p₂)).2 (by
        have h₁ := hR (t ≫ pullback.fst p₂ p₁)
        have h₂ := hR (t ≫ pullback.snd p₂ p₁)
        rw [Category.assoc, Category.assoc] at h₁ h₂
        rw [h₁, pullback.condition, h₂])
      exact ⟨l, by rw [hl, prod.comp_lift]⟩
  have he : EquivalenceRelation p₁ p₂ :=
    { hjoint with
      r := r
      reflexivity₁ := by simpa using congrArg (fun t => t ≫ prod.fst) hr
      reflexivity₂ := by simpa using congrArg (fun t => t ≫ prod.snd) hr
      s := σ
      symmetry₁ := by simpa using congrArg (fun t => t ≫ prod.fst) hσ
      symmetry₂ := by simpa using congrArg (fun t => t ≫ prod.snd) hσ
      c := pullback.cone p₂ p₁
      isLimit := pullback.isLimit p₂ p₁
      t := τ
      transitivity₁ := show τ ≫ p₁ = pullback.fst p₂ p₁ ≫ p₁ by
        simpa using congrArg (fun t => t ≫ prod.fst) hτ
      transitivity₂ := show τ ≫ p₂ = pullback.snd p₂ p₁ ≫ p₂ by
        simpa using congrArg (fun t => t ≫ prod.snd) hτ }
  obtain ⟨⟨e⟩⟩ := hE.effective p₁ p₂ he.isEquivalenceRelation
  have hee : Epi e.π := by
    have : EffectiveEpi e.π := e.universally_effectiveEpi_π _ _ _ (IsPullback.id_vert e.π)
    infer_instance
  have claim₂ {c : C} (a b : F.obj c ⟶ P) :
      a ≫ e.π = b ≫ e.π ↔ ε.app (op c) a = ε.app (op c) b := by
    rw [← claim]
    constructor
    · intro h
      refine ⟨e.isKernelPair.lift a b h, ?_⟩
      rw [hlift, e.isKernelPair.lift_fst, e.isKernelPair.lift_snd]
    · rintro ⟨l, hl⟩
      have h₁ : l ≫ p₁ = a := by simpa using congrArg (fun t => t ≫ prod.fst) hl
      have h₂ : l ≫ p₂ = b := by simpa using congrArg (fun t => t ≫ prod.snd) hl
      have hw : p₁ ≫ e.π = p₂ ≫ e.π := e.isPushout.w
      calc a ≫ e.π = l ≫ p₁ ≫ e.π := by rw [← h₁]; exact Category.assoc _ _ _
        _ = l ≫ p₂ ≫ e.π := by rw [hw]
        _ = b ≫ e.π := by rw [← h₂]; exact (Category.assoc _ _ _).symm
  -- the quotient gives back `G`
  let θ : G.obj ⟶ (presheaf F).obj e.B :=
    { app := fun c => ↾fun x => sectionsι F (⟨c.unop, x⟩ : Sections G.obj) ≫ e.π
      naturality := fun {c d} f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        change sectionsι F (⟨d.unop, G.obj.map f x⟩ : Sections G.obj) ≫ e.π =
          F.map f.unop ≫ sectionsι F (⟨c.unop, x⟩ : Sections G.obj) ≫ e.π
        rw [← Category.assoc, claim₂]
        exact (hε₁ _).trans (hε' x f.unop).symm }
  let θ' : G ⟶ (sheafFunctor hE hF).obj e.B := ⟨θ⟩
  have hinj : Presheaf.IsLocallyInjective (topology hE hF) θ := by
    refine ⟨fun {c} x y hxy => ?_⟩
    have h : sectionsι F (⟨c.unop, x⟩ : Sections G.obj) ≫ e.π =
      sectionsι F (⟨c.unop, y⟩ : Sections G.obj) ≫ e.π := hxy
    rw [claim₂] at h
    have hxy' : x = y := (hε₁ x).symm.trans (h.trans (hε₁ y))
    subst hxy'
    rw [Presheaf.equalizerSieve_self_eq_top]
    exact (topology hE hF).top_mem _
  have hsurj : Presheaf.IsLocallySurjective (topology hE hF) θ := by
    refine ⟨fun {c} b => ?_⟩
    let b' : F.obj c ⟶ e.B := b
    intro Y a a' ha
    have : Epi (pullback.snd e.π b') := hE.epi_of_isPullback (IsPullback.of_hasPullback _ _)
    rw [← cancel_epi (pullback.snd e.π b')]
    refine hF _ _ fun d t => ?_
    obtain ⟨k, hk⟩ := F.map_surjective (t ≫ pullback.snd e.π b')
    rw [← Category.assoc, ← Category.assoc, ← hk]
    refine ha k ⟨ε.app (op d) (t ≫ pullback.fst e.π b'), ?_⟩
    change sectionsι F (⟨d, ε.app (op d) (t ≫ pullback.fst e.π b')⟩ : Sections G.obj) ≫ e.π =
      F.map k ≫ b'
    rw [hk, Category.assoc, ← pullback.condition, ← Category.assoc, claim₂]
    exact hε₁ _
  have : IsIso θ' := (Sheaf.isLocallyBijective_iff_isIso θ').1 ⟨hinj, hsurj⟩
  exact ⟨e.B, ⟨(asIso θ').symm⟩⟩

end EssSurj

/-- **Giraud's theorem**, (ii) ⇒ (i): a category with Giraud's exactness conditions is equivalent to
the sheaves on any small full subcategory whose objects generate. -/
theorem isEquivalence_sheafFunctor : (sheafFunctor hE hF).IsEquivalence := by
  have := hE.hasCoproducts
  have := faithful_presheaf hF
  have := full_presheaf hE hF
  have h₁ : (sheafFunctor hE hF).Faithful := ⟨fun {X Y a b} h => (presheaf F).map_injective
    (congrArg (fun t => (sheafToPresheaf _ _).map t) h)⟩
  have h₂ : (sheafFunctor hE hF).Full := ⟨fun {X Y} φ => by
    obtain ⟨a, ha⟩ := (presheaf F).map_surjective φ.hom
    exact ⟨a, (sheafToPresheaf _ _).map_injective ha⟩⟩
  have h₃ : (sheafFunctor hE hF).EssSurj := ⟨mem_essImage hE hF⟩
  exact { }

end CategoryTheory.Giraud
