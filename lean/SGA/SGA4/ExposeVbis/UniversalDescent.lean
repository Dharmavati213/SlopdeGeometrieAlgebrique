/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DescentComplex
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# SGA 4 Vbis 3.2.1, 3.3.1, 3.3.2: morphisms of universal cohomological descent

SGA starts from a fibred category of topoi over `C`, with modules `G_S` over each object `S`. An
object `F` of `G_S` (or a complex) gives, for each `x : X → S`, the complex `R x_* x^* F`. Taken with
a resolution on the whole of `C/S`, this is a presheaf of complexes on `C/S`, and `F` satisfies
descent for `X_• → S` iff the map from its value at `S` to the total complex of its values at the
`X_n` is a quasi-isomorphism (Vbis 2.3.7). This is the only thing that the proofs in §3 use. So here

* a system of coefficients (`Coefficients`) is a class of presheaves of complexes of abelian groups
  on each `C/S`, stable under restriction along `T → S`;
* a simplicial object of `C/S` is of descent if every coefficient on `S` satisfies descent for it
  (`IsDescent`), and of universal descent if this holds after each base change `T → S`
  (`IsUniversalDescent`, Vbis 2.4.16).

The differences from SGA: presheaves of complexes of abelian groups in place of objects of `D⁺_G(S)`;
`1`-descent only (effective descent is a statement about categories, see SGA 1 VIII).

In 3.2.1 and 3.3.1 b) SGA says that `Y → S` (or `g`) is of descent. The proof needs universal
descent, since it uses the base changes `X_m → S`: with `f = g` the printed form would say that each
morphism of descent is of universal descent, because the base change of `g` along `g` has a section.
-/

universe w v u

open CategoryTheory Limits Opposite CategoryTheory.CohomologicalDescent

namespace SGA.SGA4.ExposeVbis

section Aug

variable {D : Type u} [Category.{v} D]

/-- A simplicial object, augmented to a final object. -/
def terminalAug {T : D} (hT : IsTerminal T) (Z : SimplicialObject D) :
    SimplicialObject.Augmented D :=
  ⟨Z, T, { app := fun _ => hT.from _, naturality := fun _ _ _ => hT.hom_ext _ _ }⟩

/-- Augmented simplicial objects over final objects are isomorphic if the simplicial objects are. -/
def isoOfTerminal {A A' : SimplicialObject.Augmented D} (h : IsTerminal A.right)
    (h' : IsTerminal A'.right) (e : A.left ≅ A'.left) : A ≅ A' :=
  Comma.isoMk e (h.uniqueUpToIso h') (by
    ext
    exact h'.hom_ext _ _)

theorem hasDescent_iff_of_terminal {L : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ}
    {A A' : SimplicialObject.Augmented D} (h : IsTerminal A.right) (h' : IsTerminal A'.right)
    (e : A.left ≅ A'.left) : HasDescent L A ↔ HasDescent L A' :=
  hasDescent_iff_of_iso (isoOfTerminal h h' e)

end Aug

variable {C : Type u} [Category.{v} C]

/-- A system of coefficients on `C`: for each `S` a class of presheaves of complexes of abelian
groups on `C/S`, stable under restriction along each `T → S`. -/
structure Coefficients (C : Type u) [Category.{v} C] where
  /-- the coefficients on `S` -/
  prop (S : C) : ObjectProperty ((Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ)
  restrict {T S : C} (f : T ⟶ S) {K : (Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ}
    (hK : prop S K) : prop T ((Over.map f).op ⋙ K)

variable (G : Coefficients.{w} C)

/-- Vbis.2.4.8, 2.4.9: the simplicial object `Z` of `C/S`, augmented to `S`, is of cohomological
`1`-descent for the coefficients `G`. -/
def IsDescent {S : C} (Z : SimplicialObject (Over S)) : Prop :=
  ∀ K, G.prop S K → HasDescent K (terminalAug Over.mkIdTerminal Z)

theorem isDescent_iff_of_iso {S : C} {Z Z' : SimplicialObject (Over S)} (e : Z ≅ Z') :
    IsDescent G Z ↔ IsDescent G Z' :=
  forall₂_congr fun _ _ => hasDescent_iff_of_terminal Over.mkIdTerminal Over.mkIdTerminal e

variable [HasPullbacks C]

/-- The base change of a simplicial object of `C/S` along `t : T → S`. -/
noncomputable abbrev baseChange {S T : C} (t : T ⟶ S) (Z : SimplicialObject (Over S)) :
    SimplicialObject (Over T) :=
  ((SimplicialObject.whiskering _ _).obj (Over.pullback t)).obj Z

/-- Vbis.2.4.16: `Z` is of universal cohomological `1`-descent. -/
def IsUniversalDescent {S : C} (Z : SimplicialObject (Over S)) : Prop :=
  ∀ ⦃T : C⦄ (t : T ⟶ S), IsDescent G (baseChange t Z)

theorem isUniversalDescent_iff_of_iso {S : C} {Z Z' : SimplicialObject (Over S)} (e : Z ≅ Z') :
    IsUniversalDescent G Z ↔ IsUniversalDescent G Z' :=
  forall₂_congr fun _ t => isDescent_iff_of_iso G
    (((SimplicialObject.whiskering _ _).obj (Over.pullback t)).mapIso e)

/-- Base change along a composite. -/
noncomputable def baseChangeComp {S T U : C} (t : T ⟶ S) (t' : U ⟶ T)
    (Z : SimplicialObject (Over S)) : baseChange (t' ≫ t) Z ≅ baseChange t' (baseChange t Z) :=
  Functor.isoWhiskerLeft Z (Over.pullbackComp t' t)

/-- Base change along an equal morphism. -/
noncomputable def baseChangeCongr {S T : C} {t t' : T ⟶ S} (h : t = t')
    (Z : SimplicialObject (Over S)) : baseChange t Z ≅ baseChange t' Z :=
  eqToIso (by rw [h])

/-- Base change along the identity. -/
noncomputable def baseChangeId {S : C} (Z : SimplicialObject (Over S)) : baseChange (𝟙 S) Z ≅ Z :=
  Functor.isoWhiskerLeft Z Over.pullbackId ≪≫ Z.rightUnitor

variable {G}

theorem IsUniversalDescent.baseChange {S T : C} {Z : SimplicialObject (Over S)}
    (h : IsUniversalDescent G Z) (t : T ⟶ S) : IsUniversalDescent G (baseChange t Z) :=
  fun _ t' => (isDescent_iff_of_iso G (baseChangeComp t t' Z)).1 (h (t' ≫ t))

theorem IsUniversalDescent.isDescent {S : C} {Z : SimplicialObject (Over S)}
    (h : IsUniversalDescent G Z) : IsDescent G Z :=
  (isDescent_iff_of_iso G (baseChangeId Z)).1 (h (𝟙 S))

/-! ### Products over `S` -/

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The product of two objects of `C/S`, as a functor in both. -/
noncomputable def overProd (S : C) : Over S ⥤ Over S ⥤ Over S where
  obj a := Over.pullback a.hom ⋙ Over.map a.hom
  map {a a'} α :=
    { app := fun b => Over.homMk (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ α.left)
        (by simp [pullback.condition])) (by simp)
      naturality := fun b b' β => by
        ext
        apply pullback.hom_ext <;> simp }
  map_id a := by
    ext b
    apply pullback.hom_ext <;> simp
  map_comp α β := by
    ext b
    apply pullback.hom_ext <;> simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The product is symmetric. -/
noncomputable def overProdSymm {S : C} (b : Over S) :
    (overProd S).flip.obj b ≅ (overProd S).obj b :=
  NatIso.ofComponents (fun a => Over.isoMk (pullbackSymmetry b.hom a.hom)
    (by simp [overProd, ← pullback.condition])) (fun α => by
      ext
      apply pullback.hom_ext <;> simp [overProd])

/-- The product with the final object. -/
noncomputable def overProdOne (S : C) : (overProd S).obj (Over.mk (𝟙 S)) ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (Over.mapId S) ≪≫ Functor.rightUnitor _ ≪≫ Over.pullbackId

/-- The final object of `C/S` stays final after base change. -/
noncomputable def isTerminalPullback {S T : C} (t : T ⟶ S) :
    IsTerminal ((Over.pullback t).obj (Over.mk (𝟙 S))) :=
  Over.mkIdTerminal.isTerminalObj (Over.pullback t)

/-- Descent for the restriction of `K` to `C/T`, and descent for the direct image. -/
theorem hasDescent_pullback_iff {S T : C} (t : T ⟶ S)
    (K : (Over T)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ) (Z : SimplicialObject (Over S)) :
    HasDescent ((Over.pullback t).op ⋙ K) (terminalAug Over.mkIdTerminal Z) ↔
      HasDescent K (terminalAug Over.mkIdTerminal (baseChange t Z)) :=
  (hasDescent_comp_iff (Over.pullback t) _).trans
    (hasDescent_iff_of_terminal (isTerminalPullback t) Over.mkIdTerminal (Iso.refl _))

/-- The presheaf `K(a × b)` on `C/S`, in two variables. -/
noncomputable def biPresheaf {S : C} (K : (Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ) :
    (Over S)ᵒᵖ ⥤ (Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ where
  obj a := ((overProd S).obj a.unop).op ⋙ K
  map α := Functor.whiskerRight (NatTrans.op ((overProd S).map α.unop)) K
  map_id a := by
    ext b : 2
    simp
  map_comp α β := by
    ext b : 2
    simp

/-- `K(a × b)` as a presheaf in `a`. -/
noncomputable def biPresheafFlipIso {S : C}
    (K : (Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ) (b : Over S) :
    (biPresheaf K).flip.obj (op b) ≅ ((overProd S).obj b).op ⋙ K :=
  (NatIso.ofComponents (fun a => K.mapIso ((overProdSymm b).app a.unop).symm.op) (fun {a a'} f => by
    refine (K.map_comp _ _).symm.trans (Eq.trans ?_ (K.map_comp _ _))
    refine congrArg K.map ?_
    exact congrArg Quiver.Hom.op ((overProdSymm b).inv.naturality f.unop).symm))

theorem hasDescent_biPresheaf {S : C} {K : (Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ}
    (hK : G.prop S K) (a : Over S) {Z : SimplicialObject (Over S)}
    (hZ : IsDescent G (baseChange a.hom Z)) :
    HasDescent ((biPresheaf K).obj (op a)) (terminalAug Over.mkIdTerminal Z) :=
  (hasDescent_pullback_iff a.hom ((Over.map a.hom).op ⋙ K) Z).2 (hZ _ (G.restrict a.hom hK))

/-- Vbis.3.2.1, for universal descent: let `Y → S` be of universal descent. If `Z → S` becomes of
descent after the base changes `Y_n → S`, then it is of descent. -/
theorem isDescent_of_baseChange {S : C} {Y Z : SimplicialObject (Over S)}
    (hY : IsUniversalDescent G Y)
    (hZ : ∀ n : ℕ, IsDescent G (baseChange (Y.obj (op (SimplexCategory.mk n))).hom Z)) :
    IsDescent G Z := by
  intro K hK
  have h := hasDescent_of_bifunctor (biPresheaf K) (terminalAug Over.mkIdTerminal Z)
    (terminalAug Over.mkIdTerminal Y) (hasDescent_biPresheaf hK _ (hY _))
    (fun n => hasDescent_biPresheaf hK _ (hY _))
    (fun n => (hasDescent_iff_of_presheafIso (biPresheafFlipIso K _)).2
      (hasDescent_biPresheaf hK _ (hZ n)))
  exact (hasDescent_iff_of_presheafIso (biPresheafFlipIso K _ ≪≫
    Functor.isoWhiskerRight (NatIso.op (overProdOne S)).symm K)).1 h

/-- Vbis.3.2.1: the universal form. -/
theorem isUniversalDescent_of_baseChange {S : C} {Y Z : SimplicialObject (Over S)}
    (hY : IsUniversalDescent G Y)
    (hZ : ∀ n : ℕ, IsUniversalDescent G (baseChange (Y.obj (op (SimplexCategory.mk n))).hom Z)) :
    IsUniversalDescent G Z := by
  intro T t
  refine isDescent_of_baseChange (hY.baseChange t) fun n => ?_
  let y := Y.obj (op (SimplexCategory.mk n))
  have e : baseChange ((Over.pullback t).obj y).hom (SGA.SGA4.ExposeVbis.baseChange t Z) ≅
      SGA.SGA4.ExposeVbis.baseChange (pullback.fst y.hom t)
        (SGA.SGA4.ExposeVbis.baseChange y.hom Z) :=
    (baseChangeComp t _ Z).symm ≪≫ baseChangeCongr pullback.condition.symm Z ≪≫
      baseChangeComp y.hom _ Z
  exact (isDescent_iff_of_iso G e).2 (hZ n _)

/-! ### Čech nerves -/

instance hasFiniteLimits_over (S : C) : HasFiniteLimits (Over S) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- Vbis.1.2.7: the simplicial object `[X | S]` of a morphism `f : X → S`, as an object of `C/S`. -/
noncomputable def cech {X S : C} (f : X ⟶ S) : SimplicialObject (Over S) :=
  cechNerveTerminalFrom (Over.mk f)

theorem cech_map_π {X S : C} (f : X ⟶ S) {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (i : Fin (m.unop.len + 1)) : (cech f).map g ≫ Pi.π (fun _ => Over.mk f) i =
      Pi.π (fun _ => Over.mk f) (g.unop.toOrderHom i) := by
  simp [cech, cechNerveTerminalFrom]

/-- The base change of the Čech nerve is the Čech nerve of the base change. -/
noncomputable def baseChangeCech {X S T : C} (f : X ⟶ S) (t : T ⟶ S) :
    baseChange t (cech f) ≅ cech (pullback.snd f t) :=
  NatIso.ofComponents (fun n => PreservesProduct.iso (Over.pullback t)
    (fun _ : Fin (n.unop.len + 1) => Over.mk f)) (fun {n m} g => by
      refine Pi.hom_ext _ _ fun i => ?_
      have h (k : SimplexCategoryᵒᵖ) (j : Fin (k.unop.len + 1)) :
          (PreservesProduct.iso (Over.pullback t) (fun _ : Fin (k.unop.len + 1) => Over.mk f)).hom ≫
            Pi.π (fun _ => (Over.pullback t).obj (Over.mk f)) j =
          (Over.pullback t).map (Pi.π (fun _ => Over.mk f) j) := by
        rw [PreservesProduct.iso_hom, piComparison_comp_π]
      refine (Category.assoc _ _ _).trans ((congrArg _ (h m i)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine ((Over.pullback t).map_comp _ _).symm.trans ?_
      refine (congrArg (Over.pullback t).map (cech_map_π f g i)).trans ?_
      refine Eq.trans (h n (g.unop.toOrderHom i)).symm ?_
      exact congrArg _ (cech_map_π (pullback.snd f t) g i).symm)

/-- Vbis.2.4.15: `f` is a morphism of cohomological `1`-descent. -/
def IsDescentMorphism {X S : C} (G : Coefficients.{w} C) (f : X ⟶ S) : Prop :=
  IsDescent G (cech f)

/-- Vbis.2.4.16: the morphisms of universal cohomological `1`-descent. -/
def universalDescent (G : Coefficients.{w} C) : MorphismProperty C :=
  fun _ _ f => IsUniversalDescent G (cech f)

variable {X S T : C} {f : X ⟶ S}

/-- Vbis.2.4.16: `f` is of universal descent iff each base change of `f` is of descent. -/
theorem universalDescent_iff : universalDescent G f ↔
    ∀ ⦃T : C⦄ (t : T ⟶ S), IsDescentMorphism G (pullback.snd f t) :=
  forall₂_congr fun _ t => isDescent_iff_of_iso G (baseChangeCech f t)

theorem universalDescent_snd (hf : universalDescent G f) (t : T ⟶ S) :
    universalDescent G (pullback.snd f t) :=
  (isUniversalDescent_iff_of_iso G (baseChangeCech f t)).1 (IsUniversalDescent.baseChange hf t)

theorem universalDescent_iff_of_iso {X' : C} {f' : X' ⟶ S} (e : Over.mk f ≅ Over.mk f') :
    universalDescent G f ↔ universalDescent G f' := by
  refine isUniversalDescent_iff_of_iso G (NatIso.ofComponents (fun n =>
    Pi.mapIso fun _ => e) fun {n m} g => ?_)
  refine Pi.hom_ext _ _ fun i => ?_
  simp [cech, cechNerveTerminalFrom]

/-- An augmented Čech nerve `[X | S]` with a section of `X → S` has an extra degeneracy. -/
noncomputable def extraDegeneracyCech (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    SimplicialObject.Augmented.ExtraDegeneracy (terminalAug Over.mkIdTerminal (cech f)) :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso
    (isoOfTerminal (A := (Arrow.mk (terminal.from (Over.mk f))).augmentedCechNerve)
      terminalIsTerminal Over.mkIdTerminal (CechNerveTerminalFrom.iso (Over.mk f)))
    (Arrow.AugmentedCechNerve.extraDegeneracy _
      ⟨Over.mkIdTerminal.from (⊤_ Over S) ≫ Over.homMk s hs, terminal.hom_ext _ _⟩)

/-- Vbis.3.3.1 a): a morphism with a section is of descent. -/
theorem isDescentMorphism_of_section (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) : IsDescentMorphism G f :=
  fun _ _ => hasDescent_of_extraDegeneracy (extraDegeneracyCech s hs)

/-- Vbis.3.3.1 a): a morphism with a section is of universal descent. -/
theorem universalDescent_of_section (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) : universalDescent G f :=
  universalDescent_iff.2 fun _ t => isDescentMorphism_of_section
    (pullback.lift (t ≫ s) (𝟙 _) (by simp [hs])) (pullback.lift_snd _ _ _)

/-- Vbis.3.3.1 b): let `g : S' → S` be of universal descent. Then `f : X → S` is of universal
descent iff its base change `X ×_S S' → S'` is. (SGA says that `g` is of descent. The proof, and the
statement, need universal descent.) -/
theorem universalDescent_iff_snd {S' : C} {g : S' ⟶ S} (hg : universalDescent G g) :
    universalDescent G f ↔ universalDescent G (pullback.snd f g) := by
  refine ⟨fun hf => universalDescent_snd hf g, fun hf => ?_⟩
  refine isUniversalDescent_of_baseChange hg fun n => ?_
  let y : Over S := (cech g).obj (op (SimplexCategory.mk n))
  let p : y ⟶ Over.mk g := Pi.π (fun _ : Fin (n + 1) => Over.mk g) 0
  have h : p.left ≫ g = y.hom := Over.w p
  have e : baseChange y.hom (cech f) ≅ baseChange p.left (cech (pullback.snd f g)) :=
    baseChangeCongr h.symm _ ≪≫ baseChangeComp g p.left _ ≪≫
      ((SimplicialObject.whiskering _ _).obj (Over.pullback p.left)).mapIso (baseChangeCech f g)
  exact (isUniversalDescent_iff_of_iso G e).2 (IsUniversalDescent.baseChange hf p.left)

/-- Vbis.3.3.1 c): if `f ≫ g` is of universal descent, then so is `g`. -/
theorem universalDescent_of_comp {Y : C} {f : X ⟶ Y} {g : Y ⟶ S}
    (h : universalDescent G (f ≫ g)) : universalDescent G g :=
  (universalDescent_iff_snd h).2
    (universalDescent_of_section (pullback.lift f (𝟙 _) (by simp)) (pullback.lift_snd _ _ _))

/-- Vbis.3.3.1 d): the composite of two morphisms of universal descent is of universal descent. -/
theorem universalDescent_comp {Y : C} {f : X ⟶ Y} {g : Y ⟶ S} (hf : universalDescent G f)
    (hg : universalDescent G g) : universalDescent G (f ≫ g) := by
  refine (universalDescent_iff_snd hg).2 ?_
  refine universalDescent_of_comp (f := pullback.lift (𝟙 X) f (by simp)) ?_
  rwa [pullback.lift_snd]

instance : (universalDescent G).IsMultiplicative where
  id_mem _ := universalDescent_of_section (𝟙 _) (by simp)
  comp_mem _ _ hf hg := universalDescent_comp hf hg

instance : (universalDescent G).IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hg := by
    have e : Over.mk (pullback.snd g f) ≅ Over.mk g' :=
      Over.isoMk sq.isoPullback.symm (by simp)
    exact (universalDescent_iff_of_iso e).1 (universalDescent_snd hg f)

/-- Vbis.3.3.1 e): the fibre product over `T` of two morphisms of universal descent is of universal
descent. -/
theorem universalDescent_pullbackMap {X X' Y Y' T : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : X' ⟶ T)
    (b : Y' ⟶ T) (hf : universalDescent G f) (hg : universalDescent G g) :
    universalDescent G (pullback.map (f ≫ a) (g ≫ b) a b f g (𝟙 T) (by simp) (by simp)) :=
  MorphismProperty.pullbackMap hf hg rfl rfl

/-- Vbis.3.3.2: the topology of cohomological `1`-descent. A sieve covers `S` when it contains a
morphism of universal descent. -/
def descentTopology (G : Coefficients.{w} C) : GrothendieckTopology C where
  sieves S := { R | ∃ (X : C) (f : X ⟶ S), universalDescent G f ∧ R f }
  top_mem' S := ⟨S, 𝟙 S, MorphismProperty.id_mem _ S, trivial⟩
  pullback_stable' := by
    rintro S T R t ⟨X, f, hf, hR⟩
    refine ⟨_, pullback.snd f t, universalDescent_snd hf t, ?_⟩
    change R (pullback.snd f t ≫ t)
    rw [← pullback.condition]
    exact R.downward_closed hR _
  transitive' := by
    rintro S R ⟨X, f, hf, hR⟩ R' h
    obtain ⟨Y, g, hg, hg'⟩ := h hR
    exact ⟨Y, g ≫ f, universalDescent_comp hg hf, hg'⟩

/-- Vbis.3.3.2: the covering morphisms for the topology of descent are exactly the morphisms of
universal descent. -/
theorem generate_singleton_mem_descentTopology_iff :
    Sieve.generate (Presieve.singleton f) ∈ descentTopology G S ↔ universalDescent G f := by
  refine ⟨?_, fun hf => ⟨X, f, hf, Sieve.le_generate _ _ _ (Presieve.singleton_self f)⟩⟩
  rintro ⟨Y, g, hg, Z, k, _, ⟨⟩, rfl⟩
  exact universalDescent_of_comp hg

/-- Vbis.3.3.2: a sieve covers for the topology of descent iff it contains a morphism of universal
descent. -/
theorem mem_descentTopology_iff (R : Sieve S) : R ∈ descentTopology G S ↔
    ∃ (X : C) (f : X ⟶ S), universalDescent G f ∧ R f := Iff.rfl

end SGA.SGA4.ExposeVbis
