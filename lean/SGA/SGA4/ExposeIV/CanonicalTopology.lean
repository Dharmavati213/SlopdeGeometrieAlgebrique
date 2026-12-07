/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.InducedTopology
import SGA.SGA4.ExposeII.CoveringFamilies
import SGA.SGA4.ExposeIV.EpimorphicFamilies
import SGA.SGA4.ExposeIV.RightAdjoints

/-!
# SGA 4, Exposé IV, 1.2 (iii), 1.2.1, 1.4, 1.6 (iii), 1.7: the canonical topology of a topos

Let `E` be a topos with its canonical topology.

* `mem_canonicalTopology_iff_epimorphic`: a sieve covers if and only if it is epimorphic.
* 1.2, (i) ⇔ (iii): the sheaves of sets on `E` are representable, and this characterizes topoi.
* 1.2.1: for a full subcategory `C`, the functor `E → C~` is an equivalence if and only if `C`
  generates.
* 1.4: a presheaf on `E`, with values in any category, is a sheaf if and only if it turns small
  colimits into limits.
* 1.6, (i) ⇔ (iii): a functor between topoi keeps small colimits if and only if it is continuous.
* 1.7: a functor is an inverse image if and only if it keeps finite limits and epimorphic families.
-/

universe t w v u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Sieves

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- A sieve on `X` is epimorphic if two arrows out of `X` that agree on it are equal. -/
def EpimorphicSieve {E : Type u} [Category.{v} E] {X : E} (S : Sieve X) : Prop :=
  ∀ ⦃Z : E⦄ (a b : X ⟶ Z), (∀ ⦃Y : E⦄ (f : Y ⟶ X), S f → f ≫ a = f ≫ b) → a = b

/-- A small full subcategory of generators of a topos. -/
theorem exists_generating (E : Type u) [Category.{w} E] [hE : IsTopos E] :
    ∃ (C : Type w) (_ : SmallCategory C) (F : C ⥤ E),
      F.Full ∧ F.Faithful ∧ Giraud.Generating F := by
  obtain ⟨ι, G, hG⟩ :=
    (giraudConditions_of_isGrothendieckTopos hE.isGrothendieckTopos).exists_isSeparating
  refine ⟨InducedCategory E G, inferInstance, inducedFunctor G, inferInstance, inferInstance,
    fun X Y a b hab => hG a b fun Z hZ t => ?_⟩
  obtain ⟨i⟩ := hZ
  exact hab i t

omit hE in
/-- A sieve is epimorphic if and only if its arrows from generators form an epimorphic family. -/
theorem epimorphicSieve_iff_generators {C : Type w} [SmallCategory C] {F : C ⥤ E}
    (hF : Giraud.Generating F) {X : E} (S : Sieve X) : EpimorphicSieve S ↔
      EpimorphicFamily fun i : Σ c, {f : F.obj c ⟶ X // S f} => i.2.1 := by
  constructor
  · intro hS Z a b hab
    refine hS a b fun Y f hf => hF _ _ fun c s => ?_
    have := hab ⟨c, s ≫ f, S.downward_closed hf s⟩
    simpa using this
  · intro h Z a b hab
    exact h a b fun i => hab _ i.2.2

theorem EpimorphicSieve.pullback {X Y : E} {S : Sieve X} (hS : EpimorphicSieve S) (g : Y ⟶ X) :
    EpimorphicSieve (S.pullback g) := by
  obtain ⟨C, _, F, _, _, hF⟩ := exists_generating E
  have h := ((epimorphicSieve_iff_generators hF S).1 hS).pullback_snd g
  intro Z a b hab
  refine h a b fun i => hab _ ?_
  change S (pullback.snd i.2.1 g ≫ g)
  rw [← pullback.condition]
  exact S.downward_closed i.2.2 _

/-- Descent for an epimorphic sieve: representable presheaves satisfy the sheaf condition. -/
theorem EpimorphicSieve.isSheafFor_yoneda {X : E} {S : Sieve X} (hS : EpimorphicSieve S) (Z : E) :
    Presieve.IsSheafFor (yoneda.obj Z) S.arrows := by
  obtain ⟨C, _, F, _, _, hF⟩ := exists_generating E
  intro x hx
  obtain ⟨y, hy, hu⟩ := Giraud.existsUnique_desc (IsTopos.exactness E) hF
    (ι := Σ c, {f : F.obj c ⟶ X // S f}) (fun i => i.1) (X := X) (Y := Z) (fun i => i.2.1)
    ((epimorphicSieve_iff_generators hF S).1 hS) (fun i => x i.2.1 i.2.2)
    (fun i j d s s' h => hx s s' i.2.2 j.2.2 h)
  have hy' : (Presieve.FamilyOfElements.IsAmalgamation x y) := by
    intro Y f hf
    refine hF _ _ fun c s => ?_
    have h₁ : (s ≫ f) ≫ y = x (s ≫ f) (S.downward_closed hf s) :=
      hy ⟨c, s ≫ f, S.downward_closed hf s⟩
    have h₂ : x (s ≫ f) (S.downward_closed hf s) = s ≫ x f hf := by
      have := hx (𝟙 _) s (S.downward_closed hf s) hf (Category.id_comp _)
      simpa using this
    change s ≫ f ≫ y = s ≫ x f hf
    rw [← Category.assoc, h₁, h₂]
  exact ⟨y, hy', fun y' h' => hu y' fun i => h' _ i.2.2⟩

/-- In a topos, a sieve covers for the canonical topology if and only if it is epimorphic. -/
theorem mem_canonicalTopology_iff_epimorphic {X : E} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology E X ↔ EpimorphicSieve S := by
  rw [ExposeII.mem_canonicalTopology_iff]
  constructor
  · intro h Z a b hab
    have h₁ := h (𝟙 X) Z
    rw [Sieve.pullback_id] at h₁
    exact h₁.isSeparatedFor.ext fun Y f hf => hab f hf
  · exact fun h Y f Z => (h.pullback f).isSheafFor_yoneda Z

/-- An epimorphic family generates a covering sieve. -/
theorem EpimorphicFamily.generate_mem {ι : Type*} {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y}
    (hf : EpimorphicFamily f) :
    Sieve.generate (Presieve.ofArrows X f) ∈ Sheaf.canonicalTopology E Y :=
  (mem_canonicalTopology_iff_epimorphic _).2 fun _ a b hab =>
    hf a b fun i => hab _ ⟨_, 𝟙 _, f i, Presieve.ofArrows.mk i, Category.id_comp _⟩

end Sieves

section Presheaves

variable {E : Type u} [Category.{w} E] [hE : IsTopos E] {P : Eᵒᵖ ⥤ Type t}

/-- The sheaf condition for an epimorphic family. -/
theorem existsUnique_of_isSheaf (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) {ι : Type*}
    {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y} (hf : EpimorphicFamily f) (x : ∀ i, P.obj (op (X i)))
    (hx : Presieve.Arrows.Compatible P f x) : ∃! y, ∀ i, P.map (f i).op y = x i := by
  have h := (Presieve.isSheafFor_iff_generate _).2 (hP _ hf.generate_mem)
  exact (Presieve.isSheafFor_arrows_iff P f).1 h x hx

theorem ext_of_isSheaf (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) {ι : Type*}
    {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y} (hf : EpimorphicFamily f) {y y' : P.obj (op Y)}
    (h : ∀ i, P.map (f i).op y = P.map (f i).op y') : y = y' := by
  obtain ⟨z, -, hz⟩ := existsUnique_of_isSheaf hP hf (fun i => P.map (f i).op y)
    (fun i j Z gi gj hg => by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hg])
  rw [hz y fun i => rfl, hz y' fun i => (h i).symm]

/-- A presheaf is a sheaf for the canonical topology if it satisfies the sheaf condition for small
epimorphic families. -/
theorem isSheaf_of_existsUnique (h : ∀ {ι : Type w} {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y},
    EpimorphicFamily f → ∀ x : ∀ i, P.obj (op (X i)), Presieve.Arrows.Compatible P f x →
      ∃! y, ∀ i, P.map (f i).op y = x i) :
    Presieve.IsSheaf (Sheaf.canonicalTopology E) P := by
  obtain ⟨C, _, F, _, _, hF⟩ := exists_generating E
  intro X S hS x hx
  rw [mem_canonicalTopology_iff_epimorphic] at hS
  obtain ⟨y, hy, hu⟩ := h ((epimorphicSieve_iff_generators hF S).1 hS) (fun i => x i.2.1 i.2.2)
    (fun i j Z gi gj hg => hx gi gj i.2.2 j.2.2 hg)
  refine ⟨y, fun Y f hf => ?_, fun y' hy' => hu y' fun i => hy' _ i.2.2⟩
  -- two sections over `Y` that agree on the generators over `Y` are equal
  have hY : EpimorphicFamily fun i : Σ c, F.obj c ⟶ Y => i.2 :=
    fun Z a b hab => hF _ _ fun c s => hab ⟨c, s⟩
  obtain ⟨z, -, hz⟩ := h hY (fun i => P.map i.2.op (x f hf)) (fun i j Z gi gj hg => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hg])
  rw [hz (x f hf) fun i => rfl, hz (P.map f.op y) fun i => ?_]
  have h₁ := hy ⟨i.1, i.2 ≫ f, S.downward_closed hf i.2⟩
  have h₂ := hx (𝟙 _) i.2 (S.downward_closed hf i.2) hf (Category.id_comp _)
  rw [op_id, P.map_id] at h₂
  rw [← Functor.map_comp_apply, ← op_comp]
  exact h₁.trans h₂

end Presheaves

section Representable

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- A functor whose objects generate is cover-dense for the canonical topology. -/
theorem isCoverDense_of_generating {C : Type*} [Category* C] {F : C ⥤ E}
    (hF : ∀ ⦃X Y : E⦄ (a b : X ⟶ Y), (∀ (c : C) (s : F.obj c ⟶ X), s ≫ a = s ≫ b) → a = b) :
    F.IsCoverDense (Sheaf.canonicalTopology E) where
  is_cover _ := (mem_canonicalTopology_iff_epimorphic _).2 fun _ a b hab =>
    hF a b fun _ s => hab s (Presieve.in_coverByImage F s)

/-- IV.1.2, (i) ⇒ (iii): a sheaf of sets on a topos, for the canonical topology, is representable.
-/
theorem isRepresentable_of_isSheaf (P : Eᵒᵖ ⥤ Type w)
    (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) : P.IsRepresentable := by
  obtain ⟨C, _, F, _, _, hF⟩ := exists_generating E
  have hG := IsTopos.exactness E
  have hdense : F.IsCoverDense (Sheaf.canonicalTopology E) := isCoverDense_of_generating hF
  have hcont : F.IsContinuous (Giraud.topology hG hF) (Sheaf.canonicalTopology E) :=
    Functor.IsCoverDense.isContinuous _ _ F ⟨fun {_ S} hS =>
      (mem_canonicalTopology_iff_epimorphic _).2 fun Z a b hab =>
        hS a b fun _ f hf => hab _ (Sieve.image_mem_functorPushforward F S hf)⟩
  let H : Sheaf (Giraud.topology hG hF) (Type w) :=
    ⟨F.op ⋙ P, (isSheaf_iff_isSheaf_of_type _ _).2
      (Functor.op_comp_isSheaf_of_isSheaf_type F _ hP)⟩
  have := Giraud.isEquivalence_sheafFunctor hG hF
  let X := (Giraud.sheafFunctor hG hF).objPreimage H
  let e : F.op ⋙ yoneda.obj X ≅ F.op ⋙ P :=
    (sheafToPresheaf _ _).mapIso ((Giraud.sheafFunctor hG hF).objObjPreimageIso H)
  let A : Sheaf (Sheaf.canonicalTopology E) (Type w) := ⟨yoneda.obj X,
    (isSheaf_iff_isSheaf_of_type _ _).2 (Sheaf.isSheaf_yoneda_obj X)⟩
  let B : Sheaf (Sheaf.canonicalTopology E) (Type w) :=
    ⟨P, (isSheaf_iff_isSheaf_of_type _ _).2 hP⟩
  let i : A ≅ B := Functor.IsCoverDense.Types.sheafIso (G := F) (ℱ := A) (ℱ' := B) e
  exact ⟨X, ⟨Functor.representableByEquiv.symm ((sheafToPresheaf _ _).mapIso i)⟩⟩

end Representable

section Colimits

variable {E : Type u} [Category.{w} E] [hE : IsTopos E] {P : Eᵒᵖ ⥤ Type t}

/-- A sheaf on a topos, for the canonical topology, sends an initial object to a one-point set. -/
theorem subsingleton_of_isInitial (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) {X : E}
    (hX : IsInitial X) (x y : P.obj (op X)) : x = y :=
  ext_of_isSheaf hP (ι := PEmpty.{1}) (X := fun i => i.elim) (f := fun i => i.elim)
    (fun _ _ _ _ => hX.hom_ext _ _) fun i => i.elim

/-- A sheaf on a topos, for the canonical topology, turns small sums into products. -/
theorem existsUnique_sigma (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) {ι : Type w}
    (X : ι → E) (x : ∀ i, P.obj (op (X i))) :
    ∃! y : P.obj (op (∐ X)), ∀ i, P.map (Sigma.ι X i).op y = x i := by
  have hG := IsTopos.exactness E
  refine existsUnique_of_isSheaf hP EpimorphicFamily.sigma_ι x fun i j Z gi gj h => ?_
  by_cases hij : i = j
  · subst hij
    have : Mono (Sigma.ι X i) := by
      have := hG.disjoint X
      exact Mono.ι_of_coproductDisjoint (X := X) i
    rw [(cancel_mono (Sigma.ι X i)).1 h]
  · obtain ⟨hI⟩ := hG.nonempty_isInitial_of_ne X hij gi gj h
    exact subsingleton_of_isInitial hP hI _ _

/-- Let `σ` be a section of a sheaf over `A`. There is an epimorphism `A → Q` whose kernel pair is
the relation "the two restrictions of `σ` agree". -/
theorem exists_quotient (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) {A : E}
    (σ : P.obj (op A)) : ∃ (Q : E) (π : A ⟶ Q), ∀ ⦃Z : E⦄ (a b : Z ⟶ A),
      a ≫ π = b ≫ π ↔ P.map a.op σ = P.map b.op σ := by
  -- the relation, as a presheaf
  let D : Eᵒᵖ ⥤ Type w :=
    { obj := fun Z => {p : (unop Z ⟶ A) × (unop Z ⟶ A) // P.map p.1.op σ = P.map p.2.op σ}
      map := fun f => ↾fun p => ⟨(f.unop ≫ p.1.1, f.unop ≫ p.1.2), by
        rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, p.2]⟩
      map_id := fun Z => by
        ext p
        · exact Category.id_comp p.1.1
        · exact Category.id_comp p.1.2
      map_comp := fun f g => by
        ext p
        · exact Category.assoc g.unop f.unop p.1.1
        · exact Category.assoc g.unop f.unop p.1.2 }
  have hD : Presieve.IsSheaf (Sheaf.canonicalTopology E) D := by
    intro X S hS x hx
    obtain ⟨y, hy, hu⟩ := Sheaf.isSheaf_yoneda_obj A S hS (fun Y f hf => (x f hf).1.1)
      (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e => congrArg (fun s => s.1.1) (hx g₁ g₂ h₁ h₂ e))
    obtain ⟨y', hy', hu'⟩ := Sheaf.isSheaf_yoneda_obj A S hS (fun Y f hf => (x f hf).1.2)
      (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e => congrArg (fun s => s.1.2) (hx g₁ g₂ h₁ h₂ e))
    have hyy' : P.map y.op σ = P.map y'.op σ := (hP S hS).isSeparatedFor.ext fun Y f hf => by
      have e₁ : f ≫ y = (x f hf).1.1 := hy f hf
      have e₂ : f ≫ y' = (x f hf).1.2 := hy' f hf
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e₁, e₂]
      exact (x f hf).2
    exact ⟨⟨(y, y'), hyy'⟩, fun Y f hf => Subtype.ext (Prod.ext (hy f hf) (hy' f hf)),
      fun z hz => Subtype.ext (Prod.ext
        (hu z.1.1 fun Y f hf => congrArg (fun s => s.1.1) (hz f hf))
        (hu' z.1.2 fun Y f hf => congrArg (fun s => s.1.2) (hz f hf)))⟩
  obtain ⟨R, ⟨r⟩⟩ := isRepresentable_of_isSheaf D hD
  let p₁ : R ⟶ A := (r.homEquiv (𝟙 R)).1.1
  let p₂ : R ⟶ A := (r.homEquiv (𝟙 R)).1.2
  have hr₁ {Z : E} (g : Z ⟶ R) : (r.homEquiv g).1.1 = g ≫ p₁ := by
    have := congrArg (fun s => s.1.1) (r.homEquiv_comp g (𝟙 R))
    rwa [Category.comp_id] at this
  have hr₂ {Z : E} (g : Z ⟶ R) : (r.homEquiv g).1.2 = g ≫ p₂ := by
    have := congrArg (fun s => s.1.2) (r.homEquiv_comp g (𝟙 R))
    rwa [Category.comp_id] at this
  have hR {Z : E} (g : Z ⟶ R) : P.map (g ≫ p₁).op σ = P.map (g ≫ p₂).op σ := by
    rw [← hr₁, ← hr₂]
    exact (r.homEquiv g).2
  have hl {Z : E} (a b : Z ⟶ A) (h : P.map a.op σ = P.map b.op σ) :
      ∃ g : Z ⟶ R, g ≫ p₁ = a ∧ g ≫ p₂ = b := by
    refine ⟨r.homEquiv.symm ⟨(a, b), h⟩, ?_, ?_⟩
    · rw [← hr₁, Equiv.apply_symm_apply]
    · rw [← hr₂, Equiv.apply_symm_apply]
  have hj : JointlyMono₂ p₁ p₂ := ⟨fun Z a b h₁ h₂ => r.homEquiv.injective
    (Subtype.ext (Prod.ext (by rw [hr₁, hr₁, h₁]) (by rw [hr₂, hr₂, h₂])))⟩
  -- it is an equivalence relation
  choose l hl₁ hl₂ using fun Z : E => hl (Z := Z)
  have hsymm : P.map p₂.op σ = P.map p₁.op σ := by
    have := hR (𝟙 R)
    rw [Category.id_comp, Category.id_comp] at this
    exact this.symm
  have htrans : P.map (pullback.fst p₂ p₁ ≫ p₁).op σ = P.map (pullback.snd p₂ p₁ ≫ p₂).op σ := by
    rw [hR, pullback.condition, hR]
  have he : EquivalenceRelation p₁ p₂ :=
    { hj with
      r := l A (𝟙 A) (𝟙 A) rfl
      reflexivity₁ := hl₁ _ _ _ _
      reflexivity₂ := hl₂ _ _ _ _
      s := l R p₂ p₁ hsymm
      symmetry₁ := hl₁ _ _ _ _
      symmetry₂ := hl₂ _ _ _ _
      c := pullback.cone p₂ p₁
      isLimit := pullback.isLimit p₂ p₁
      t := l _ _ _ htrans
      transitivity₁ := hl₁ _ _ _ _
      transitivity₂ := hl₂ _ _ _ _ }
  obtain ⟨⟨e⟩⟩ := (IsTopos.exactness E).effective p₁ p₂ he.isEquivalenceRelation
  refine ⟨e.B, e.π, fun Z a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h₁ := hR (e.isKernelPair.lift a b h)
    rwa [e.isKernelPair.lift_fst, e.isKernelPair.lift_snd] at h₁
  · obtain ⟨g, rfl, rfl⟩ := hl a b h
    rw [Category.assoc, Category.assoc, e.isPushout.w]

/-- IV.1.4, for sets, "only if": a sheaf of sets on a topos, in any universe, turns small colimits
into limits. -/
theorem preservesLimits_of_isSheaf (hP : Presieve.IsSheaf (Sheaf.canonicalTopology E) P) :
    PreservesLimitsOfSize.{w, w} P where
  preservesLimitsOfShape {J _} :=
    { preservesLimit := fun {K} =>
        { preserves := fun {c} hc => (Types.isLimit_iff _).2 fun s hs => by
            have hc' := isColimitCoconeLeftOpOfCone K hc
            let X : J → E := fun j => unop (K.obj j)
            let q (j : J) : X j ⟶ unop c.pt := (c.π.app j).unop
            have hq (Z : E) (a b : unop c.pt ⟶ Z) (h : ∀ j, q j ≫ a = q j ≫ b) : a = b :=
              hc'.hom_ext fun j => h (unop j)
            -- the sections `s j` give one section over the sum
            obtain ⟨σ, hσ, -⟩ := existsUnique_sigma hP X s
            obtain ⟨Q, π, hπ⟩ := exists_quotient hP σ
            -- the quotient by the relation of `σ` is a cocone
            let d : Cocone K.leftOp :=
              { pt := Q
                ι := { app := fun j => Sigma.ι X (unop j) ≫ π
                       naturality := fun i j f => by
                         change (K.map f.unop).unop ≫ Sigma.ι X (unop j) ≫ π =
                           (Sigma.ι X (unop i) ≫ π) ≫ 𝟙 _
                         rw [Category.comp_id, ← Category.assoc, hπ, op_comp,
                           Functor.map_comp_apply, hσ, hσ]
                         exact hs f.unop } }
            have hd (j : J) : q j ≫ hc'.desc d = Sigma.ι X j ≫ π := hc'.fac d (op j)
            refine existsUnique_of_isSheaf hP (f := q) hq s fun i j Z gi gj h => ?_
            have h₁ : (gi ≫ Sigma.ι X i) ≫ π = (gj ≫ Sigma.ι X j) ≫ π := by
              rw [Category.assoc, Category.assoc, ← hd, ← hd, reassoc_of% h]
            rw [hπ, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hσ, hσ] at h₁
            exact h₁ } }

/-- IV.1.4, for sets, "if": a presheaf of sets on a topos, in any universe, that turns small
colimits into limits is a sheaf. -/
theorem isSheaf_of_preservesLimits (P : Eᵒᵖ ⥤ Type t) [PreservesLimitsOfSize.{w, w} P] :
    Presieve.IsSheaf (Sheaf.canonicalTopology E) P := by
  obtain ⟨C, _, F, _, _, hF⟩ := exists_generating E
  have hE' := IsTopos.exactness E
  -- an epimorphic sieve makes `X` a colimit of the generators over `X`
  have key {X : E} {S : Sieve X} (hS : EpimorphicSieve S)
      (x : ∀ c (f : F.obj c ⟶ X), S f → P.obj (op (F.obj c)))
      (hx : ∀ c d (g : c ⟶ d) (f : F.obj d ⟶ X) (hf : S f) (hf' : S (F.map g ≫ f)),
        P.map (F.map g).op (x d f hf) = x c _ hf') :
      ∃! y, ∀ c (f : F.obj c ⟶ X) (hf : S f), P.map f.op y = x c f hf := by
    let O : ObjectProperty (CostructuredArrow F X) := fun i => S i.hom
    let D : O.FullSubcategory ⥤ E := O.ι ⋙ CostructuredArrow.proj F X ⋙ F
    let c : Cocone D :=
      { pt := X
        ι := { app := fun i => i.obj.hom
               naturality := fun i j f => by
                 change F.map f.hom.left ≫ j.obj.hom = i.obj.hom ≫ 𝟙 X
                 rw [Category.comp_id, CostructuredArrow.w] } }
    have hdesc (s : Cocone D) : ∃! y : X ⟶ s.pt, ∀ i : Σ c, {f : F.obj c ⟶ X // S f},
        i.2.1 ≫ y = s.ι.app ⟨CostructuredArrow.mk i.2.1, i.2.2⟩ := by
      refine Giraud.existsUnique_desc hE' hF (ι := Σ c, {f : F.obj c ⟶ X // S f})
        (fun i => i.1) (X := X) (Y := s.pt) (fun i => i.2.1)
        ((epimorphicSieve_iff_generators hF S).1 hS) _ fun i j d a b hab => ?_
      obtain ⟨a, rfl⟩ := F.map_surjective a
      obtain ⟨b, rfl⟩ := F.map_surjective b
      have hd : S (F.map a ≫ i.2.1) := S.downward_closed i.2.2 _
      let o : O.FullSubcategory := ⟨CostructuredArrow.mk (F.map a ≫ i.2.1), hd⟩
      let u : o ⟶ ⟨CostructuredArrow.mk i.2.1, i.2.2⟩ :=
        ObjectProperty.homMk (CostructuredArrow.homMk a rfl)
      let v : o ⟶ ⟨CostructuredArrow.mk j.2.1, j.2.2⟩ :=
        ObjectProperty.homMk (CostructuredArrow.homMk b hab.symm)
      exact (s.w u).trans (s.w v).symm
    choose y hy hu using fun s => (hdesc s)
    have hc : IsColimit c :=
      { desc := y
        fac := fun s j => hy s ⟨j.obj.left, j.obj.hom, j.property⟩
        uniq := fun s m hm => hu s m fun i => hm ⟨CostructuredArrow.mk i.2.1, i.2.2⟩ }
    have hl := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves P hc.op⟩
    obtain ⟨z, hz, hzu⟩ := hl (fun j => x _ (unop j).obj.hom (unop j).property) (by
      intro i j f
      have hw : F.map f.unop.hom.left ≫ (unop i).obj.hom = (unop j).obj.hom :=
        CostructuredArrow.w f.unop.hom
      have h₁ := hx _ _ f.unop.hom.left (unop i).obj.hom (unop i).property
        (hw ▸ (unop j).property)
      refine h₁.trans ?_
      congr 1)
    exact ⟨z, fun c f hf => hz (op ⟨CostructuredArrow.mk f, hf⟩),
      fun z' hz' => hzu z' fun j => hz' _ _ _⟩
  intro X S hS x hx
  rw [mem_canonicalTopology_iff_epimorphic] at hS
  have hx' {Y Z : E} (f : Y ⟶ X) (hf : S f) (g : Z ⟶ Y) (hg : S (g ≫ f)) :
      P.map g.op (x f hf) = x (g ≫ f) hg := by
    have := hx g (𝟙 _) hf hg (Category.id_comp _).symm
    rw [op_id, P.map_id] at this
    exact this
  obtain ⟨y, hy, hu⟩ := key hS (fun c f hf => x f hf) fun c d g f hf hf' => hx' f hf _ hf'
  refine ⟨y, fun Y f hf => ?_, fun y' hy' => hu y' fun c f hf => hy' f hf⟩
  obtain ⟨z, -, hz⟩ := key (X := Y) (S := ⊤) (fun Z a b h => by simpa using h (𝟙 Y) trivial)
    (fun c s _ => P.map s.op (x f hf)) fun c d g s _ _ => by
      rw [← Functor.map_comp_apply, ← op_comp]
  rw [hz (x f hf) fun _ _ _ => rfl, hz (P.map f.op y) fun c s _ => ?_]
  rw [← Functor.map_comp_apply, ← op_comp, hy c (s ≫ f) (S.downward_closed hf s), hx']

/-- IV.1.4: let `E` be a topos and `A` any category. A presheaf `F` on `E` with values in `A` is a
sheaf for the canonical topology if and only if it turns small colimits into limits. This is said on
`F` as a functor out of the opposite category of `E`. -/
theorem isSheaf_iff_preservesLimits {A : Type u'} [Category.{v} A] (F : Eᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (Sheaf.canonicalTopology E) F ↔ PreservesLimitsOfSize.{w, w} F := by
  constructor
  · intro h
    refine ⟨fun {J _} => ⟨fun {K} => ⟨fun {c} hc =>
      ⟨coyonedaJointlyReflectsLimits _ _ fun X => ?_⟩⟩⟩⟩
    have := preservesLimits_of_isSheaf (h (unop X))
    exact isLimitOfPreserves (F ⋙ coyoneda.obj X) hc
  · intro h X
    have : PreservesLimitsOfSize.{w, w} (F ⋙ coyoneda.obj (op X)) := inferInstance
    exact isSheaf_of_preservesLimits (F ⋙ coyoneda.obj (op X))

end Colimits

section Functors

variable {E : Type u} [Category.{w} E] [hE : IsTopos E] {E' : Type u'} [Category.{w} E']
  [hE' : IsTopos E']

omit hE' in
/-- A functor `f` between topoi keeps small colimits if, for all `Z`, the presheaf `Hom(f(-), Z)` is
a sheaf for the canonical topology. -/
theorem preservesColimits_of_isSheaf (f : E ⥤ E')
    (h : ∀ Z : E', Presieve.IsSheaf (Sheaf.canonicalTopology E) (f.op ⋙ yoneda.obj Z)) :
    PreservesColimitsOfSize.{w, w} f where
  preservesColimitsOfShape {J _} :=
    { preservesColimit := fun {K} =>
        { preserves := fun {c} hc => by
            have key (s : Cocone (K ⋙ f)) : ∃! x : f.obj c.pt ⟶ s.pt, ∀ j,
                f.map (c.ι.app j) ≫ x = s.ι.app j := by
              have := preservesLimits_of_isSheaf (h s.pt)
              obtain ⟨x, hx, hu⟩ := (Types.isLimit_iff _).1
                ⟨isLimitOfPreserves (f.op ⋙ yoneda.obj s.pt) hc.op⟩ (fun j => s.ι.app (unop j))
                (fun {i j} u => s.w u.unop)
              exact ⟨x, fun j => hx (op j), fun x' hx' => hu x' fun j => hx' (unop j)⟩
            choose d hd hu using fun s => (key s)
            exact ⟨{ desc := d, fac := hd, uniq := fun s m hm => hu s m hm }⟩ } }

/-- IV.1.6, (i) ⇔ (iii): a functor between two topoi keeps small colimits if and only if it is
continuous for the canonical topologies. -/
theorem preservesColimits_iff_isContinuous (f : E ⥤ E') : PreservesColimitsOfSize.{w, w} f ↔
    f.IsContinuous (Sheaf.canonicalTopology E) (Sheaf.canonicalTopology E') := by
  constructor
  · intro h
    refine ⟨fun G => ?_⟩
    have h₁ := preservesLimits_of_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).1 G.property)
    have h₂ : PreservesLimitsOfSize.{w, w} f.op := preservesLimitsOfSize_op f
    have : PreservesLimitsOfSize.{w, w} (f.op ⋙ G.obj) := comp_preservesLimits _ _
    exact isSheaf_of_preservesLimits _
  · intro h
    exact preservesColimits_of_isSheaf f fun Z =>
      Functor.op_comp_isSheaf_of_isSheaf_type f _ (Sheaf.isSheaf_yoneda_obj Z)

/-- IV.1.6, (i) ⇔ (ii) ⇔ (iii). -/
theorem functor_tfae (f : E ⥤ E') : List.TFAE [PreservesColimitsOfSize.{w, w} f, f.IsLeftAdjoint,
    f.IsContinuous (Sheaf.canonicalTopology E) (Sheaf.canonicalTopology E')] := by
  tfae_have 1 ↔ 2 := (isLeftAdjoint_iff_preservesColimits hE.isGrothendieckTopos f).symm
  tfae_have 1 ↔ 3 := preservesColimits_iff_isContinuous f
  tfae_finish

/-- A functor between topoi that keeps fibre products and epimorphic families keeps small colimits.
-/
theorem preservesColimits_of_epimorphicFamily (f : E ⥤ E')
    [PreservesLimitsOfShape WalkingCospan f]
    (h : ∀ {ι : Type w} {X : ι → E} {Y : E} {a : ∀ i, X i ⟶ Y}, EpimorphicFamily a →
      EpimorphicFamily fun i => f.map (a i)) : PreservesColimitsOfSize.{w, w} f := by
  refine preservesColimits_of_isSheaf f fun Z => isSheaf_of_existsUnique
    fun {ι X Y a} ha x hx => ?_
  refine existsUnique_of_isSheaf (P := yoneda.obj Z) (Sheaf.isSheaf_yoneda_obj Z) (h ha) x ?_
  intro i j W gi gj hg
  -- the fibre product is the image of a fibre product of `E`
  have sq := (IsPullback.of_hasPullback (a i) (a j)).map f
  have h₁ : f.map (pullback.fst (a i) (a j)) ≫ x i = f.map (pullback.snd (a i) (a j)) ≫ x j :=
    hx i j _ _ _ pullback.condition
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l, l ≫ f.map (pullback.fst (a i) (a j)) = gi ∧
      l ≫ f.map (pullback.snd (a i) (a j)) = gj :=
    ⟨sq.lift gi gj hg, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  change gi ≫ x i = gj ≫ x j
  rw [← hl₁, ← hl₂, Category.assoc, Category.assoc, h₁]

/-- IV.1.7: a functor between two topoi is the inverse image of a morphism of topoi if and only if
it keeps finite limits and epimorphic families. -/
theorem exists_morphismOfTopoi_iff_epimorphicFamily {E' : Type u} [Category.{w} E'] [IsTopos E']
    (f : E ⥤ E') : (∃ g : MorphismOfTopoi E' E, g.inverseImage = f) ↔
      PreservesFiniteLimits f ∧ ∀ {ι : Type w} {X : ι → E} {Y : E} {a : ∀ i, X i ⟶ Y},
        EpimorphicFamily a → EpimorphicFamily fun i => f.map (a i) := by
  rw [exists_morphismOfTopoi_iff hE.isGrothendieckTopos]
  refine and_congr_right fun hf => ⟨fun h => ?_, fun h => preservesColimits_of_epimorphicFamily f h⟩
  have := (isLeftAdjoint_iff_preservesColimits hE.isGrothendieckTopos f).2 h
  exact fun {_ _ _ _} ha => ha.map f

end Functors

section Subcategories

variable {E : Type u} [Category.{w} E] [hE : IsTopos E] (Q : ObjectProperty E)

variable (E) in
/-- The functor from `E` to its sheaves for the canonical topology. -/
noncomputable abbrev toCanonicalSheaf : E ⥤ Sheaf (Sheaf.canonicalTopology E) (Type w) :=
  (Sheaf.canonicalTopology E).yoneda

/-- IV.1.2, (iii): the functor from a topos `E` to its sheaves for the canonical topology is an
equivalence. -/
theorem isEquivalence_toCanonicalSheaf : (toCanonicalSheaf E).IsEquivalence := by
  let K := Sheaf.canonicalTopology E
  have hess : K.yoneda.EssSurj := ⟨fun P => by
    obtain ⟨X, ⟨r⟩⟩ := isRepresentable_of_isSheaf P.obj
      ((isSheaf_iff_isSheaf_of_type _ _).1 P.property)
    exact ⟨X, ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.representableByEquiv r)⟩⟩⟩
  have hfull : K.yoneda.Full := K.yonedaFullyFaithful.full
  have hfaithful : K.yoneda.Faithful := K.yonedaFullyFaithful.faithful
  exact { }

/-- The topology on a full subcategory of a topos, induced by the canonical topology (III.3.1). -/
noncomputable abbrev inducedCanonicalTopology : GrothendieckTopology Q.FullSubcategory :=
  Q.ι.inducedTopology (Sheaf.canonicalTopology E)

/-- IV.1.2.1: the functor that sends `X` to the restriction to a full subcategory of the functor
represented by `X`. -/
noncomputable abbrev restrictionFunctor : E ⥤ Sheaf (inducedCanonicalTopology Q) (Type w) :=
  toCanonicalSheaf E ⋙ Q.ι.sheafPushforwardContinuous (Type w) (inducedCanonicalTopology Q)
    (Sheaf.canonicalTopology E)

/-- IV.1.2.1: let `C` be a full subcategory of a topos `E`, with the topology induced by `E`. The
functor from `E` to the sheaves on `C` is an equivalence if and only if `C` generates `E`. -/
theorem isEquivalence_restrictionFunctor_iff :
    (restrictionFunctor Q).IsEquivalence ↔ Q.IsSeparating := by
  constructor
  · intro h X Y a b hab
    refine (restrictionFunctor Q).map_injective ?_
    refine (sheafToPresheaf _ _).map_injective ?_
    ext G s
    exact hab _ (unop G).property s
  · intro hQ
    let K := Sheaf.canonicalTopology E
    have hdense : Q.ι.IsCoverDense K := isCoverDense_of_generating fun X Y a b h =>
      hQ a b fun G hG s => h ⟨G, hG⟩ s
    have hfull : (toCanonicalSheaf E).IsEquivalence := isEquivalence_toCanonicalSheaf
    have hess : (restrictionFunctor Q).EssSurj := ⟨fun H => by
      -- a small generating subcategory of `C`
      obtain ⟨Q₀, hQ₀, _, hsep⟩ := exists_small_isSeparating_le hQ
      let C₀ := Shrink.{w} (Subtype Q₀)
      let G₀ : C₀ → Q.FullSubcategory := fun i =>
        ⟨((equivShrink _).symm i).1, hQ₀ _ ((equivShrink _).symm i).2⟩
      let F : InducedCategory Q.FullSubcategory G₀ ⥤ Q.FullSubcategory := inducedFunctor G₀
      let F' : InducedCategory Q.FullSubcategory G₀ ⥤ E := F ⋙ Q.ι
      have hF' : Giraud.Generating F' := fun X Y a b hab => hsep _ _ fun Z hZ s => by
        have e : ((equivShrink (Subtype Q₀)).symm (equivShrink _ ⟨Z, hZ⟩)) = ⟨Z, hZ⟩ :=
          Equiv.symm_apply_apply _ _
        have h := hab (equivShrink _ ⟨Z, hZ⟩) (eqToHom (congrArg Subtype.val e) ≫ s)
        rw [Category.assoc, Category.assoc, cancel_epi] at h
        exact h
      have hG := IsTopos.exactness E
      let J₀ := Giraud.topology hG hF'
      have hdense' : F.IsCoverDense (inducedCanonicalTopology Q) := ⟨fun U => by
        rw [Functor.mem_inducedTopology_iff_of_isCoverDense,
          mem_canonicalTopology_iff_epimorphic]
        refine fun Z a b hab => hF' a b fun c s => ?_
        let s' : F.obj c ⟶ U := ObjectProperty.homMk s
        exact hab (Q.ι.map s') (Sieve.image_mem_functorPushforward Q.ι _
          (Presieve.in_coverByImage F s'))⟩
      have hcont : F.IsContinuous J₀ (inducedCanonicalTopology Q) :=
        Functor.IsCoverDense.isContinuous _ _ F ⟨fun {_ S} hS => by
          rw [Functor.mem_inducedTopology_iff_of_isCoverDense,
            mem_canonicalTopology_iff_epimorphic]
          exact fun Z a b hab => hS a b fun d f hf => hab _
            (Sieve.image_mem_functorPushforward Q.ι _ (Sieve.image_mem_functorPushforward F S hf))⟩
      let H₀ : Sheaf J₀ (Type w) := ⟨F.op ⋙ H.obj, F.op_comp_isSheaf_of_isSheaf _ _ _ H.property⟩
      have := Giraud.isEquivalence_sheafFunctor hG hF'
      let X := (Giraud.sheafFunctor hG hF').objPreimage H₀
      let e : F.op ⋙ ((restrictionFunctor Q).obj X).obj ≅ F.op ⋙ H.obj :=
        (sheafToPresheaf _ _).mapIso ((Giraud.sheafFunctor hG hF').objObjPreimageIso H₀)
      exact ⟨X, ⟨Functor.IsCoverDense.Types.sheafIso (G := F)
        (ℱ := (restrictionFunctor Q).obj X) (ℱ' := H) e⟩⟩⟩
    have h₁ : (restrictionFunctor Q).Full := Functor.Full.comp _ _
    have h₂ : (restrictionFunctor Q).Faithful := Functor.Faithful.comp _ _
    exact { }

end Subcategories

section Giraud

variable {E : Type u} [Category.{w} E]

/-- IV.1.2, (iii) ⇒ (i): if all sheaves of sets on `E`, for the canonical topology, are
representable, and `E` has a small generating family, then `E` is a topos. ("Generating" is I 7.1.)
-/
theorem isGrothendieckTopos_of_isRepresentable (hrep : ∀ P : Eᵒᵖ ⥤ Type w,
    Presieve.IsSheaf (Sheaf.canonicalTopology E) P → P.IsRepresentable) {ι : Type w} (G : ι → E)
    (hG : (ObjectProperty.ofObj G).IsDetecting) : IsGrothendieckTopos.{w} E := by
  let K := Sheaf.canonicalTopology E
  let F : InducedCategory E G ⥤ E := inducedFunctor G
  -- every object is covered by the generators
  have hdense : F.IsCoverDense K := ⟨fun H => by
    -- the maps to `H` that locally come from the generators
    let T {Y : E} (y : Y ⟶ H) : Sieve Y := (Sieve.coverByImage F H).pullback y
    let D : Eᵒᵖ ⥤ Type w :=
      { obj := fun Y => {y : unop Y ⟶ H // T y ∈ K (unop Y)}
        map := fun f => ↾fun y => ⟨f.unop ≫ y.1, by
          have := K.pullback_stable f.unop y.2
          rwa [← Sieve.pullback_comp] at this⟩
        map_id := fun Y => by
          ext y
          exact Category.id_comp y.1
        map_comp := fun f g => by
          ext y
          exact Category.assoc g.unop f.unop y.1 }
    have hD : Presieve.IsSheaf K D := by
      intro X S hS x hx
      have hH := Sheaf.isSheaf_yoneda_obj H S hS
      obtain ⟨y, hy, hu⟩ := hH (fun Y f hf => (x f hf).1)
        (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e => congrArg Subtype.val (hx g₁ g₂ h₁ h₂ e))
      have hT : T y ∈ K X := K.transitive hS _ fun Y f hf => by
        have h₁ : f ≫ y = (x f hf).1 := hy f hf
        have h₂ : T (f ≫ y) ∈ K Y := by
          rw [h₁]
          exact (x f hf).2
        rwa [← Sieve.pullback_comp]
      exact ⟨⟨y, hT⟩, fun Y f hf => Subtype.ext (hy f hf),
        fun y' hy' => Subtype.ext (hu y'.1 fun Y f hf => congrArg Subtype.val (hy' f hf))⟩
    obtain ⟨H', ⟨r⟩⟩ := hrep D hD
    let m : H' ⟶ H := (r.homEquiv (𝟙 H')).1
    have hm {Y : E} (g : Y ⟶ H') : (r.homEquiv g).1 = g ≫ m := by
      have := congrArg Subtype.val (r.homEquiv_comp g (𝟙 H'))
      rwa [Category.comp_id] at this
    have hiso : IsIso m := hG m fun Z hZ h => by
      obtain ⟨i⟩ := hZ
      have hh : T h ∈ K (G i) := by
        have : T h = ⊤ := Sieve.id_mem_iff_eq_top.1
          (Presieve.in_coverByImage F (Y := i) (𝟙 (G i) ≫ h))
        rw [this]
        exact K.top_mem _
      refine ⟨r.homEquiv.symm ⟨h, hh⟩, ?_, fun g hg => ?_⟩
      · exact (hm _).symm.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
      · rw [Equiv.eq_symm_apply]
        exact Subtype.ext ((hm g).trans hg)
    have h₁ := (r.homEquiv (inv m)).2
    rw [hm, IsIso.inv_hom_id] at h₁
    change (Sieve.coverByImage F H).pullback (𝟙 H) ∈ K H at h₁
    rwa [Sieve.pullback_id] at h₁⟩
  -- the comparison lemma
  let e₁ : Sheaf (F.inducedTopology K) (Type w) ≌ Sheaf K (Type w) :=
    F.sheafInducedTopologyEquivOfIsCoverDense K (Type w)
  have hess : K.yoneda.EssSurj := ⟨fun P => by
    obtain ⟨X, ⟨r⟩⟩ := hrep P.obj ((isSheaf_iff_isSheaf_of_type _ _).1 P.property)
    exact ⟨X, ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.representableByEquiv r)⟩⟩⟩
  have hfull : K.yoneda.Full := K.yonedaFullyFaithful.full
  have hfaithful : K.yoneda.Faithful := K.yonedaFullyFaithful.faithful
  have : K.yoneda.IsEquivalence := { }
  exact (isGrothendieckTopos_sheaf (F.inducedTopology K)).of_equivalence
    (K.yoneda.asEquivalence.trans e₁.symm)

/-- IV.1.2, (i) ⇔ (iii): `E` is a topos if and only if all sheaves of sets on `E`, for the canonical
topology, are representable, and `E` has a small generating family (I 7.1). -/
theorem isGrothendieckTopos_iff_isRepresentable : IsGrothendieckTopos.{w} E ↔
    (∀ P : Eᵒᵖ ⥤ Type w, Presieve.IsSheaf (Sheaf.canonicalTopology E) P → P.IsRepresentable) ∧
      ∃ (ι : Type w) (G : ι → E), (ObjectProperty.ofObj G).IsDetecting := by
  constructor
  · intro h
    have : IsTopos E := ⟨h⟩
    obtain ⟨ι, G, hG⟩ := (giraudConditions_of_isGrothendieckTopos h).exists_isSeparating
    exact ⟨isRepresentable_of_isSheaf, ι, G, hG.isDetecting⟩
  · rintro ⟨h, ι, G, hG⟩
    exact isGrothendieckTopos_of_isRepresentable h G hG

end Giraud

end SGA.SGA4.ExposeIV
