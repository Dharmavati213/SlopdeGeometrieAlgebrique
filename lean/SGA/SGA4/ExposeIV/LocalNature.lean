/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.WellPowered
import SGA.SGA4.ExposeIV.CanonicalTopology

/-!
# SGA 4, Exposé IV, 8.1–8.5: relations of local nature and opens of a topos

An open of a topos is a subobject of the final object (8.3).

* 8.2: a relation `T(X)` on the objects of a topos is of local nature if and only if there is an
  open `U` such that `T(X)` means "there is a map `X → U`". The open is unique.
* 8.4.2: the opens form a small set, with all sups and finite infs, a least and a greatest element.
* 8.4.4: the opens of `Ĉ` are the sieves of `C`, as ordered sets.
* 8.5.1, 8.5.2: "`u` becomes a monomorphism (an epimorphism, an isomorphism) over `X`" and "`u` and
  `v` become equal over `X`" are of local nature.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Local

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- IV.8.1 and 8.2, in a topos: a relation on objects is of local nature if it is stable under base
change and under descent along epimorphic families. -/
structure IsLocalNature (T : E → Prop) : Prop where
  baseChange : ∀ ⦃X' X : E⦄ (_ : X' ⟶ X), T X → T X'
  descent : ∀ {ι : Type w} {X : ι → E} {Y : E} (f : ∀ i, X i ⟶ Y), EpimorphicFamily f →
    (∀ i, T (X i)) → T Y

/-- IV.8.2: the relation "there is a map `X → U`", for an open `U`, is of local nature. -/
theorem isLocalNature_of_mono {U : E} [hU : Mono (terminal.from U)] :
    IsLocalNature fun X : E => Nonempty (X ⟶ U) where
  baseChange _ _ f := fun ⟨g⟩ => ⟨f ≫ g⟩
  descent {ι X Y} f hf h := by
    let g (i : ι) : X i ⟶ U := (h i).some
    obtain ⟨y, -, -⟩ := existsUnique_of_isSheaf (P := yoneda.obj U)
      (Sheaf.isSheaf_yoneda_obj U) hf g
      fun i j Z a b _ => by
        change a ≫ g i = b ≫ g j
        rw [← cancel_mono (terminal.from U)]
        exact Subsingleton.elim _ _
    exact ⟨y⟩

/-- IV.8.2: a relation of local nature is the relation "there is a map `X → U`" for an open `U`. -/
theorem IsLocalNature.exists_open {T : E → Prop} (hT : IsLocalNature T) :
    ∃ U : E, Mono (terminal.from U) ∧ ∀ X, T X ↔ Nonempty (X ⟶ U) := by
  -- the relation, as a presheaf of sets with at most one element
  let P : Eᵒᵖ ⥤ Type w :=
    { obj := fun X => {_x : PUnit.{w + 1} // T (unop X)}
      map := fun f => ↾fun x => ⟨x.1, hT.baseChange f.unop x.2⟩
      map_id := fun X => rfl
      map_comp := fun f g => rfl }
  have hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P := isSheaf_of_existsUnique
    fun {ι X Y f} hf x _ => ⟨⟨⟨⟩, hT.descent f hf fun i => (x i).2⟩, fun i => Subtype.ext rfl,
      fun y _ => Subtype.ext rfl⟩
  obtain ⟨U, ⟨r⟩⟩ := isRepresentable_of_isSheaf P hP
  refine ⟨U, ⟨fun a b _ => r.homEquiv.injective (Subtype.ext rfl)⟩, fun X => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨r.homEquiv.symm ⟨⟨⟩, h⟩⟩
  · rintro ⟨f⟩
    exact (r.homEquiv f).2

omit hE in
/-- IV.8.2: the open of a relation of local nature is unique up to isomorphism. -/
theorem nonempty_iso_of_open [HasTerminal E] {U V : E} [Mono (terminal.from U)]
    [Mono (terminal.from V)] (h : ∀ X : E, Nonempty (X ⟶ U) ↔ Nonempty (X ⟶ V)) :
    Nonempty (U ≅ V) := by
  obtain ⟨f⟩ := (h U).1 ⟨𝟙 U⟩
  obtain ⟨g⟩ := (h V).2 ⟨𝟙 V⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · rw [← cancel_mono (terminal.from U)]
    exact Subsingleton.elim _ _
  · rw [← cancel_mono (terminal.from V)]
    exact Subsingleton.elim _ _

end Local

section Lattice

/-- A topos is well-powered: the subobjects of an object form a small set (I.7.4). -/
theorem wellPowered_topos (E : Type u) [Category.{w} E] [hE : IsTopos E] : WellPowered.{w} E := by
  obtain ⟨P, _, hP⟩ := exists_small_isSeparating E
  exact wellPowered_of_isDetecting hP.isDetecting

/-- IV.8.4.2: the opens of a topos form a small set. -/
theorem small_opens (E : Type u) [Category.{w} E] [hE : IsTopos E] :
    Small.{w} (Subobject (⊤_ E)) :=
  have := wellPowered_topos E
  inferInstance

/-- IV.8.4.2, for the subobjects of any object: every family of subobjects has a least upper bound.
-/
theorem exists_isLUB_subobject {E : Type u} [Category.{w} E] [IsTopos E] {X : E} {ι : Type w}
    (S : ι → Subobject X) : ∃ T : Subobject X, IsLUB (Set.range S) T := by
  -- the image of the sum
  obtain ⟨Q, π, m, hπ, hm, hfac⟩ : ∃ (Q : E) (π : (∐ fun i => (S i : E)) ⟶ Q) (m : Q ⟶ X),
      Epi π ∧ Mono m ∧ π ≫ m = Sigma.desc fun i => (S i).arrow := by
    obtain ⟨Q, π, m, hπ, hm, h⟩ :=
      (IsTopos.exactness E).exists_factorization (Sigma.desc fun i => (S i).arrow)
    have : EffectiveEpi π := hπ (𝟙 _) (𝟙 _) π (IsPullback.id_vert π)
    exact ⟨Q, π, m, inferInstance, hm, h⟩
  refine ⟨Subobject.mk m, ?_, fun T hT => ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine Subobject.le_mk_of_comm (Sigma.ι (fun i => (S i : E)) i ≫ π) ?_
    rw [Category.assoc, hfac, Sigma.ι_desc]
  · have : EffectiveEpi π := (IsTopos.exactness E).effectiveEpi π
    have : StrongEpi π := inferInstance
    have hle (i : ι) : S i ≤ T := hT (Set.mem_range_self i)
    have sq : CommSq (Sigma.desc fun i => Subobject.ofLE _ _ (hle i)) π T.arrow m := ⟨by
      rw [hfac]
      refine Sigma.hom_ext _ _ fun i => ?_
      rw [Sigma.ι_desc_assoc, Subobject.ofLE_arrow, Sigma.ι_desc]⟩
    exact Subobject.mk_le_of_comm sq.lift sq.fac_right

/-- IV.8.4.2, for the subobjects of any object: two subobjects have a greatest lower bound, and
there are a greatest and a least subobject. -/
theorem exists_isGLB_subobject {E : Type u} [Category.{w} E] [IsTopos E] {X : E}
    (S T : Subobject X) : (∃ R : Subobject X, IsGLB {S, T} R) ∧
      (∃ R : Subobject X, IsTop R) ∧ ∃ R : Subobject X, IsBot R := by
  refine ⟨⟨S ⊓ T, isGLB_pair⟩, ⟨⊤, fun _ => le_top⟩, ?_⟩
  obtain ⟨R, hR⟩ := exists_isLUB_subobject (X := X) fun i : PEmpty.{w + 1} => i.elim
  exact ⟨R, fun R' => hR.2 fun _ ⟨i, _⟩ => i.elim⟩

end Lattice

section Presheaves

variable {C : Type w} [SmallCategory C]

/-- The sieves of a category, as full subcategories: classes of objects that are stable under
passage to the source of an arrow (I.4.1). -/
def sievesOfCategory (C : Type w) [SmallCategory C] : Type w :=
  {R : Set C // ∀ ⦃X Y : C⦄ (_ : X ⟶ Y), Y ∈ R → X ∈ R}

instance : PartialOrder (sievesOfCategory C) := inferInstanceAs (PartialOrder (Subtype _))

/-- IV.8.4.4: the opens of the topos of presheaves on `C` correspond to the sieves of `C`: an open
`U` is sent to the objects `X` with `U(X)` nonempty. -/
theorem presheaf_open_iff (U V : Cᵒᵖ ⥤ Type w) [Mono (terminal.from U)] [Mono (terminal.from V)] :
    Nonempty (U ⟶ V) ↔ ∀ X, Nonempty (U.obj X) → Nonempty (V.obj X) := by
  constructor
  · rintro ⟨f⟩ X ⟨x⟩
    exact ⟨f.app X x⟩
  · intro h
    have hV (X : Cᵒᵖ) : Subsingleton (V.obj X) := by
      have hm := (NatTrans.mono_iff_mono_app (terminal.from V)).1 inferInstance X
      refine ⟨fun a b => (mono_iff_injective _).1 hm ?_⟩
      have : Subsingleton ((⊤_ (Cᵒᵖ ⥤ Type w)).obj X) := by
        have hT : IsTerminal ((⊤_ (Cᵒᵖ ⥤ Type w)).obj X) :=
          terminalIsTerminal.isTerminalObj ((evaluation _ _).obj X) _
        refine ⟨fun a b => ?_⟩
        have := hT.hom_ext (↾fun _ : PUnit.{w + 1} => a) (↾fun _ => b)
        exact congrArg (fun t => t PUnit.unit) this
      exact Subsingleton.elim _ _
    exact ⟨{ app := fun X => ↾fun x => (h X ⟨x⟩).some
             naturality := fun X Y f => by
               ext x
               exact Subsingleton.elim (α := V.obj Y) _ _ }⟩

/-- IV.8.4.4: every sieve of `C` comes from an open of the topos of presheaves. -/
theorem exists_presheaf_open (R : sievesOfCategory C) : ∃ U : Cᵒᵖ ⥤ Type w,
    Mono (terminal.from U) ∧ ∀ X, Nonempty (U.obj (op X)) ↔ X ∈ R.1 := by
  let U : Cᵒᵖ ⥤ Type w :=
    { obj := fun X => {_x : PUnit.{w + 1} // unop X ∈ R.1}
      map := fun f => ↾fun x => ⟨x.1, R.2 f.unop x.2⟩
      map_id := fun X => rfl
      map_comp := fun f g => rfl }
  refine ⟨U, ⟨fun a b _ => ?_⟩, fun X => ⟨fun ⟨x⟩ => x.2, fun h => ⟨⟨⟨⟩, h⟩⟩⟩⟩
  ext X x

end Presheaves

section Examples

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- "Monomorphism" is local on the target. -/
theorem mono_of_cover {A B : E} (f : A ⟶ B) {ι : Type w} {B' : ι → E} {g : ∀ i, B' i ⟶ B}
    (hg : EpimorphicFamily g) (h : ∀ i, Mono (pullback.snd f (g i))) : Mono f := by
  refine ⟨fun {W} p q hpq => hg.pullback_snd (p ≫ f) _ _ fun i => ?_⟩
  let s := pullback.snd (g i) (p ≫ f)
  have hs : pullback.fst (g i) (p ≫ f) ≫ g i = s ≫ p ≫ f := pullback.condition
  let a : pullback (g i) (p ≫ f) ⟶ pullback f (g i) :=
    pullback.lift (s ≫ p) (pullback.fst _ _) (by rw [hs, Category.assoc])
  let b : pullback (g i) (p ≫ f) ⟶ pullback f (g i) :=
    pullback.lift (s ≫ q) (pullback.fst _ _) (by
      rw [Category.assoc, ← hpq]
      exact hs.symm)
  have ha : a ≫ pullback.fst f (g i) = s ≫ p := pullback.lift_fst _ _ _
  have hb : b ≫ pullback.fst f (g i) = s ≫ q := pullback.lift_fst _ _ _
  have hab : a = b := by
    rw [← cancel_mono (pullback.snd f (g i)), pullback.lift_snd, pullback.lift_snd]
  change s ≫ p = s ≫ q
  rw [← ha, ← hb, hab]

omit hE in
/-- "Epimorphism" is local on the target. -/
theorem epi_of_cover [HasPullbacks E] {A B : E} (f : A ⟶ B) {ι : Type*} {B' : ι → E}
    {g : ∀ i, B' i ⟶ B} (hg : EpimorphicFamily g) (h : ∀ i, Epi (pullback.snd f (g i))) :
    Epi f := by
  refine ⟨fun p q hpq => hg _ _ fun i => ?_⟩
  rw [← cancel_epi (pullback.snd f (g i)), ← pullback.condition_assoc, ← pullback.condition_assoc,
    hpq]

variable {F G : E}

theorem isPullback_map_id (u : F ⟶ G) {X' X : E} (f : X' ⟶ X) :
    IsPullback (prod.map (𝟙 F) f) (prod.map u (𝟙 X')) (prod.map u (𝟙 X)) (prod.map (𝟙 G) f) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => prod.lift (s.fst ≫ prod.fst) (s.snd ≫ prod.snd)) (fun s => ?_) (fun s => ?_)
    fun s m h₁ h₂ => ?_⟩⟩
  · have h := congrArg (fun t => t ≫ prod.snd) s.condition
    simp only [Category.assoc, prod.map_snd, Category.comp_id] at h
    ext
    · simp
    · simp [h]
  · have h := congrArg (fun t => t ≫ prod.fst) s.condition
    simp only [Category.assoc, prod.map_fst, Category.comp_id] at h
    ext
    · simp [h]
    · simp
  · ext
    · simpa using congrArg (fun t => t ≫ prod.fst) h₁
    · simpa using congrArg (fun t => t ≫ prod.snd) h₂

theorem EpimorphicFamily.prod_map {ι : Type w} {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y}
    (hf : EpimorphicFamily f) (G : E) : EpimorphicFamily fun i => prod.map (𝟙 G) (f i) :=
  hf.of_isPullback (g := prod.snd) (t := fun _ => prod.snd) fun i =>
    { w := by simp
      isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s => prod.lift (s.snd ≫ prod.fst) s.fst)
        (fun s => by simp) (fun s => by
          ext
          · simp
          · simp [s.condition]) fun s m h₁ h₂ => by
          ext
          · simpa using congrArg (fun t => t ≫ prod.fst) h₂
          · simpa using h₁⟩ }

/-- A property of arrows that is stable under base change and local on the target gives a relation
of local nature: "`u` has the property over `X`". -/
theorem isLocalNature_of_property (W : MorphismProperty E) [W.IsStableUnderBaseChange]
    (hW : ∀ {A B : E} (f : A ⟶ B) {ι : Type w} {B' : ι → E} {g : ∀ i, B' i ⟶ B},
      EpimorphicFamily g → (∀ i, W (pullback.snd f (g i))) → W f) (u : F ⟶ G) :
    IsLocalNature fun X : E => W (prod.map u (𝟙 X)) where
  baseChange _ _ f h := MorphismProperty.of_isPullback (isPullback_map_id u f) h
  descent {ι X Y} f hf h := by
    refine hW _ (hf.prod_map G) fun i => ?_
    have sq := isPullback_map_id u (f i)
    have e : sq.isoPullback.hom ≫ pullback.snd (prod.map u (𝟙 Y)) (prod.map (𝟙 G) (f i)) =
      prod.map u (𝟙 (X i)) := sq.isoPullback_hom_snd
    have h' := h i
    rw [← e] at h'
    exact (MorphismProperty.cancel_left_of_respectsIso W _ _).1 h'

/-- IV.8.5.1: the relation "`u` is a monomorphism over `X`" is of local nature. -/
theorem isLocalNature_mono (u : F ⟶ G) : IsLocalNature fun X : E => Mono (prod.map u (𝟙 X)) :=
  isLocalNature_of_property (MorphismProperty.monomorphisms E)
    (fun f _ _ _ hg h => mono_of_cover f hg h) u

/-- IV.8.5.1: the relation "`u` is an epimorphism over `X`" is of local nature. -/
theorem isLocalNature_epi (u : F ⟶ G) : IsLocalNature fun X : E => Epi (prod.map u (𝟙 X)) :=
  have : (MorphismProperty.epimorphisms E).IsStableUnderBaseChange :=
    ⟨fun sq (h : Epi _) => have := h; (IsTopos.exactness E).epi_of_isPullback sq.flip.flip⟩
  isLocalNature_of_property (MorphismProperty.epimorphisms E)
    (fun f _ _ _ hg h => epi_of_cover f hg h) u

/-- IV.8.5.1: the relation "`u` is an isomorphism over `X`" is of local nature. -/
theorem isLocalNature_isIso (u : F ⟶ G) :
    IsLocalNature fun X : E => IsIso (prod.map u (𝟙 X)) :=
  isLocalNature_of_property (MorphismProperty.isomorphisms E) (fun f _ _ _ hg h => by
    have h' : ∀ i, IsIso (pullback.snd f _) := h
    have := mono_of_cover f hg fun i => inferInstance
    have := epi_of_cover f hg fun i => inferInstance
    exact (IsTopos.exactness E).isIso f) u

/-- IV.8.5.2: the relation "`u` and `v` are equal over `X`" is of local nature. -/
theorem isLocalNature_eq (u v : F ⟶ G) :
    IsLocalNature fun X : E => prod.map u (𝟙 X) = prod.map v (𝟙 X) where
  baseChange X' X f h := by
    ext
    · have := congrArg (fun t => prod.map (𝟙 F) f ≫ t ≫ prod.fst) h
      simpa using this
    · simp
  descent {ι X Y} f hf h := by
    refine hf.prod_map F _ _ fun i => ?_
    have := congrArg (fun t => t ≫ prod.map (𝟙 G) (f i)) (h i)
    simpa using this

end Examples

end SGA.SGA4.ExposeIV
