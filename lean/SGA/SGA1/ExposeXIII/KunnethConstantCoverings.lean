/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KunnethSurjective
import SGA.SGA1.ExposeXIII.HomotopySequenceGeneral
import SGA.SGA1.ExposeXIII.FundamentalGroupNames
import SGA.SGA1.ExposeXIII.RetractionDescent

/-!
# SGA 1, Exposé XIII, 4.6: the Künneth formula in terms of coverings

Let `X` and `Y` be connected schemes over an algebraically closed field `k`.

* `IsConstantAfter`: a covering `E` of `X × Y` comes from a covering of `X`, after the change of base by an étale covering `Y' ⟶ Y`.
* `injective_map_prod_of_isConstantAfter`: if every covering of `X × Y` is of this kind, `π₁(X × Y) → π₁(X) × π₁(Y)` is injective.
* `exists_isConstantAfter_of_injective`: the converse.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (finiteEtaleHom)

section Lift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {T S R : Scheme.{u}} [ConnectedSpace T] [ConnectedSpace S] [ConnectedSpace R]

omit [ConnectedSpace S] in
/-- Let `t : T ⟶ V` be a lift of `g : T ⟶ S` to a covering `V` of `S`. Then `π₁(T)` fixes the point of the fibre of `V` given by `t`. -/
lemma map_smul_eq_of_lift (g : T ⟶ S) (x : Spec (.of Ω) ⟶ T) (V : FEt S) (t : T ⟶ V.left) (ht : t ≫ V.hom = g) (v : (ExposeV.FEt.fiber Ω (x ≫ g)).obj V)
    (hv : ExposeV.FEt.fiberPoint Ω v = x ≫ t) (σ : FundamentalGroup x) : FundamentalGroup.map g x σ • v = v := by
  let H := ExposeV.FEt.pullback g
  let D : FEt T := MorphismProperty.Over.mk ⊤ (𝟙 T) (finiteEtaleHom.id_mem _)
  let d : D ⟶ H.obj V := MorphismProperty.Over.homMk (pullback.lift t (𝟙 T) (ht.trans (Category.id_comp g).symm)) (pullback.lift_snd _ _ _) trivial
  obtain ⟨p₀, hp₀⟩ := exists_fiberPoint_mk_eq (finiteEtaleHom.id_mem T) x (Category.comp_id x)
  let F := ExposeV.FEt.fiber Ω x
  have hD : IsTerminal D := @ExposeV.FEt.isTerminalOfIsIso _ D (inferInstanceAs (IsIso (𝟙 T)))
  have : Subsingleton (F.obj D) := subsingleton_fiber_of_isTerminal F hD
  let v₀ : F.obj (H.obj V) := F.map d p₀
  have hfix : σ • v₀ = v₀ := by
    have h₁ : σ • p₀ = p₀ := Subsingleton.elim _ _
    exact (mulAction_naturality F σ d p₀).trans (congrArg (F.map d) h₁)
  have hv₀ : fiberEquiv H (fiberPullbackIso g x) V v₀ = v := by
    refine ExposeV.FEt.fiber_ext_point Ω ?_
    have h₁ := ExposeV.FEt.fiberPoint_pullbackFiberIso Ω g x V v₀
    refine h₁.trans ?_
    rw [hv]
    have h₂ : ExposeV.FEt.fiberPoint Ω v₀ = x ≫ d.left := (ExposeV.FEt.fiberPoint_map Ω d p₀).trans (congrArg (· ≫ d.left) hp₀)
    rw [h₂, Category.assoc]
    exact congrArg (x ≫ ·) (pullback.lift_fst _ _ _)
  rw [← hv₀]
  exact (fiberEquiv_smul H (fiberPullbackIso g x) σ v₀).symm.trans (congrArg _ hfix)

omit [ConnectedSpace R] [ConnectedSpace S] in
/-- The same for a composite of two morphisms. -/
lemma map_map_smul_eq_of_lift (g₁ : T ⟶ S) (g₂ : S ⟶ R) (x : Spec (.of Ω) ⟶ T) (V : FEt R) (t : T ⟶ V.left) (ht : t ≫ V.hom = g₁ ≫ g₂)
    (v : (ExposeV.FEt.fiber Ω ((x ≫ g₁) ≫ g₂)).obj V) (hv : ExposeV.FEt.fiberPoint Ω v = x ≫ t) (σ : FundamentalGroup x) :
    FundamentalGroup.map g₂ (x ≫ g₁) (FundamentalGroup.map g₁ x σ) • v = v := by
  let H := ExposeV.FEt.pullback g₂
  let t₁ : T ⟶ (H.obj V).left := pullback.lift t g₁ ht
  obtain ⟨v₁, hv₁⟩ := exists_fiberPoint_eq (x := x ≫ g₁) (E := H.obj V) (x ≫ t₁) (by
    rw [Category.assoc]
    exact congrArg (x ≫ ·) (pullback.lift_snd _ _ _))
  have hv' : fiberEquiv H (fiberPullbackIso g₂ (x ≫ g₁)) V v₁ = v := by
    refine ExposeV.FEt.fiber_ext_point Ω ?_
    refine (ExposeV.FEt.fiberPoint_pullbackFiberIso Ω g₂ (x ≫ g₁) V v₁).trans ?_
    rw [hv₁, hv, Category.assoc]
    exact congrArg (x ≫ ·) (pullback.lift_fst _ _ _)
  have hfix := map_smul_eq_of_lift g₁ x (H.obj V) t₁ (pullback.lift_snd _ _ _) v₁ hv₁ σ
  rw [← hv']
  exact (fiberEquiv_smul H (fiberPullbackIso g₂ (x ≫ g₁)) _ v₁).symm.trans (congrArg _ hfix)

/-- A map of coverings to an inverse image `g^* V`, given by a map to `V`. -/
noncomputable def homToPullback (g : T ⟶ S) (V : FEt S) (Z : FEt T) (ρ : Z.left ⟶ V.left) (hρ : ρ ≫ V.hom = Z.hom ≫ g) :
    Z ⟶ (ExposeV.FEt.pullback g).obj V :=
  MorphismProperty.Over.homMk (pullback.lift ρ Z.hom hρ) (pullback.lift_snd _ _ _) trivial

omit [IsSepClosed Ω] [ConnectedSpace T] [ConnectedSpace S] in
/-- Two points of `Z` with the same image in `g^* V` have the same image in `V`. -/
lemma fiberPoint_comp_eq_of_homToPullback (g : T ⟶ S) (V : FEt S) (Z : FEt T) (ρ : Z.left ⟶ V.left) (hρ : ρ ≫ V.hom = Z.hom ≫ g)
    {x : Spec (.of Ω) ⟶ T} {z z' : (ExposeV.FEt.fiber Ω x).obj Z}
    (h : (ExposeV.FEt.fiber Ω x).map (homToPullback g V Z ρ hρ) z = (ExposeV.FEt.fiber Ω x).map (homToPullback g V Z ρ hρ) z') :
    ExposeV.FEt.fiberPoint Ω z ≫ ρ = ExposeV.FEt.fiberPoint Ω z' ≫ ρ := by
  have h₁ := congrArg (ExposeV.FEt.fiberPoint Ω) h
  rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map] at h₁
  have h₂ : (homToPullback g V Z ρ hρ).left ≫ ExposeV.FEt.proj g V = ρ := pullback.lift_fst _ _ _
  rw [← h₂, ← Category.assoc, ← Category.assoc, h₁]

end Lift

section Fixed

variable {C : Type*} [Category C] {F : C ⥤ FintypeCat.{u}}

/-- An automorphism of a fibre functor which fixes the points of `A` and `B` fixes the points of `E`, if there is an object `Z` whose points are separated by
maps to `A` and `B`, with a surjective map to `E`. -/
lemma smul_eq_of_separating (σ : Aut F) {Z E A B : C} (zE : Z ⟶ E) (zA : Z ⟶ A) (zB : Z ⟶ B)
    (hsep : ∀ z z' : F.obj Z, F.map zA z = F.map zA z' → F.map zB z = F.map zB z' → z = z') (hE : ∀ x : F.obj E, ∃ z, F.map zE z = x)
    (hA : ∀ a : F.obj A, σ • a = a) (hB : ∀ b : F.obj B, σ • b = b) (x : F.obj E) : σ • x = x := by
  obtain ⟨z, rfl⟩ := hE x
  have hz : σ • z = z := hsep _ _ ((mulAction_naturality F σ zA z).symm.trans (hA _)) ((mulAction_naturality F σ zB z).symm.trans (hB _))
  exact (mulAction_naturality F σ zE z).trans (congrArg (F.map zE) hz)

end Fixed

variable {k : Type u} [Field k] {X Y Y' : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))

/-- The map `X × Y' ⟶ X × Y` given by `b : Y' ⟶ Y`. -/
noncomputable abbrev prodMap (b : Y' ⟶ Y) : pullback sX (b ≫ sY) ⟶ pullback sX sY :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b) (by rw [Category.assoc, pullback.condition])

lemma isPullback_prodMap (b : Y' ⟶ Y) : IsPullback (prodMap sX sY b) (pullback.snd sX (b ≫ sY)) (pullback.snd sX sY) b := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback sX sY)
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback sX (b ≫ sY)

/-- A covering `E` of `X × Y` comes from a covering of `X`, after the change of base by `b : Y' ⟶ Y`. -/
def IsConstantAfter {E : Scheme.{u}} (e : E ⟶ pullback sX sY) (b : Y' ⟶ Y) : Prop :=
  ∃ (A : FEt X) (E' : Scheme.{u}) (ε : E' ⟶ E) (e' : E' ⟶ pullback sX (b ≫ sY)) (ρ : E' ⟶ A.left),
    IsPullback ε e' e (prodMap sX sY b) ∧ IsPullback ρ e' A.hom (pullback.fst sX (b ≫ sY))

variable {sX sY} in
/-- One can replace `Y'` by a scheme over `Y'`. -/
lemma IsConstantAfter.comp {E : Scheme.{u}} {e : E ⟶ pullback sX sY} {b : Y' ⟶ Y} (h : IsConstantAfter sX sY e b) {Y'' : Scheme.{u}} (d : Y'' ⟶ Y') :
    IsConstantAfter sX sY e (d ≫ b) := by
  obtain ⟨A, E', ε, e', ρ, h₁, h₂⟩ := h
  let κ : pullback sX ((d ≫ b) ≫ sY) ⟶ pullback sX (b ≫ sY) := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ d) (by
    rw [pullback.condition]
    simp only [Category.assoc])
  have hκ₁ : κ ≫ pullback.fst sX (b ≫ sY) = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hκ₂ : κ ≫ pullback.snd sX (b ≫ sY) = pullback.snd _ _ ≫ d := pullback.lift_snd _ _ _
  have hκ : κ ≫ prodMap sX sY b = prodMap sX sY (d ≫ b) := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (((congrArg (κ ≫ ·) (pullback.lift_fst _ _ _)).trans hκ₁).trans (pullback.lift_fst _ _ _).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      rw [reassoc_of% hκ₂]
  refine ⟨A, pullback e' κ, pullback.fst e' κ ≫ ε, pullback.snd e' κ, pullback.fst e' κ ≫ ρ, ?_, ?_⟩
  · rw [← hκ]
    exact (IsPullback.of_hasPullback e' κ).paste_horiz h₁
  · rw [← hκ₁]
    exact (IsPullback.of_hasPullback e' κ).paste_horiz h₂

section Injective

variable [IsAlgClosed k] [ConnectedSpace X] [ConnectedSpace Y]

omit [IsAlgClosed k] [ConnectedSpace X] [ConnectedSpace Y] in
/-- The argument of `injective_map_prod_of_isConstantAfter` for one covering, for any two morphisms `f₁ : P ⟶ X` and `f₂ : P ⟶ Y`. -/
lemma fixed_of_separating {P : Scheme.{u}} [ConnectedSpace P] [ConnectedSpace X] [ConnectedSpace Y] {f₁ : P ⟶ X} {f₂ : P ⟶ Y} (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (c : Spec (.of Ω) ⟶ P) (σ : FundamentalGroup c) (hσ₁ : σ ∈ (FundamentalGroup.map f₁ c).ker) (hσ₂ : σ ∈ (FundamentalGroup.map f₂ c).ker)
    (E : FEt P) (V : FEt Y) (A : FEt X) {E' : Scheme.{u}} {z : E' ⟶ P} (hz : finiteEtaleHom z) {ρ : E' ⟶ A.left} (hρ : ρ ≫ A.hom = z ≫ f₁)
    {η : E' ⟶ V.left} (hη : η ≫ V.hom = z ≫ f₂) {ε : E' ⟶ E.left} (hε : ε ≫ E.hom = z) (y₀ : V.left)
    (hsep : ∀ p p' : Spec (.of Ω) ⟶ E', p ≫ ρ = p' ≫ ρ → p ≫ η = p' ≫ η → p ≫ z = p' ≫ z → p = p')
    (hlift : ∀ (t : Spec (.of Ω) ⟶ E.left) (y : Spec (.of Ω) ⟶ V.left), y ≫ V.hom = (t ≫ E.hom) ≫ f₂ →
      ∃ t' : Spec (.of Ω) ⟶ E', t' ≫ ε = t ∧ t' ≫ z = t ≫ E.hom) (x : (ExposeV.FEt.fiber Ω c).obj E) : σ • x = x := by
  let Z : FEt P := MorphismProperty.Over.mk ⊤ z hz
  let zE : Z ⟶ E := MorphismProperty.Over.homMk ε hε trivial
  refine smul_eq_of_separating σ zE (homToPullback f₁ A Z ρ hρ) (homToPullback f₂ V Z η hη) (fun p p' hA hV ↦ ?_) (fun x ↦ ?_)
    (fun a ↦ smul_eq_of_mem_ker (ExposeV.FEt.pullback f₁) (fiberPullbackIso f₁ c) hσ₁ a)
    (fun a ↦ smul_eq_of_mem_ker (ExposeV.FEt.pullback f₂) (fiberPullbackIso f₂ c) hσ₂ a) x
  · refine ExposeV.FEt.fiber_ext_point Ω (hsep _ _ (fiberPoint_comp_eq_of_homToPullback f₁ A Z ρ hρ hA)
      (fiberPoint_comp_eq_of_homToPullback f₂ V Z η hη hV) ?_)
    exact (ExposeV.FEt.fiberPoint_comp Ω p).trans (ExposeV.FEt.fiberPoint_comp Ω p').symm
  · obtain ⟨y'⟩ : Nonempty ((ExposeV.FEt.fiber Ω (c ≫ f₂)).obj V) := (not_initial_iff_fiber_nonempty _ V).mp
      ((ExposeV.FEt.nonempty_left_iff_not_isInitial V).mp ⟨y₀⟩)
    have ht : ExposeV.FEt.fiberPoint Ω x ≫ E.hom = c := ExposeV.FEt.fiberPoint_comp Ω x
    obtain ⟨t', ht'₁, ht'₂⟩ := hlift (ExposeV.FEt.fiberPoint Ω x) (ExposeV.FEt.fiberPoint Ω y') (by
      rw [ht]
      exact ExposeV.FEt.fiberPoint_comp Ω y')
    obtain ⟨p, hp⟩ := exists_fiberPoint_mk_eq hz (x := c) t' (ht'₂.trans ht)
    refine ⟨p, ExposeV.FEt.fiber_ext_point Ω ?_⟩
    refine (ExposeV.FEt.fiberPoint_map Ω zE p).trans ?_
    rw [hp]
    exact ht'₁

/-- If every covering of `X × Y` becomes constant along `Y` over some nonempty étale covering `Y'` of `Y`, the map `π₁(X × Y) → π₁(X) × π₁(Y)` is injective. -/
theorem injective_map_prod_of_isConstantAfter
    (h : ∀ E : FEt (pullback sX sY), ∃ Y' : FEt Y, Nonempty Y'.left ∧ IsConstantAfter sX sY E.hom Y'.hom) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (c : Spec (.of Ω) ⟶ pullback sX sY) :
    Function.Injective ((FundamentalGroup.map (pullback.fst sX sY) c).prod (FundamentalGroup.map (pullback.snd sX sY) c)) := by
  have hP : ConnectedSpace ↥(pullback sX sY) := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sX sY
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hσ₁ : σ ∈ (FundamentalGroup.map (pullback.fst sX sY) c).ker := (Prod.ext_iff.1 hσ).1
  have hσ₂ : σ ∈ (FundamentalGroup.map (pullback.snd sX sY) c).ker := (Prod.ext_iff.1 hσ).2
  let F := ExposeV.FEt.fiber Ω c
  refine Iso.ext (NatTrans.ext (funext fun E ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  change σ • x = x
  obtain ⟨Y', ⟨y₀⟩, A, E', ε, e', ρ, h₁, h₂⟩ := h E
  let b := Y'.hom
  have hb : finiteEtaleHom b := Y'.prop
  have hm : finiteEtaleHom (prodMap sX sY b) := MorphismProperty.of_isPullback (isPullback_prodMap sX sY b).flip hb
  have he' : finiteEtaleHom e' := MorphismProperty.of_isPullback h₁ E.prop
  let m := prodMap sX sY b
  have hm₁ : m ≫ pullback.fst sX sY = pullback.fst sX (b ≫ sY) := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd sX sY = pullback.snd sX (b ≫ sY) ≫ b := pullback.lift_snd _ _ _
  have hZ : finiteEtaleHom (e' ≫ m) := MorphismProperty.comp_mem _ _ _ he' hm
  have hρ : ρ ≫ A.hom = (e' ≫ m) ≫ pullback.fst sX sY := by rw [h₂.w, Category.assoc, hm₁]
  have hη : (e' ≫ pullback.snd sX (b ≫ sY)) ≫ Y'.hom = (e' ≫ m) ≫ pullback.snd sX sY := by rw [Category.assoc, Category.assoc, hm₂]
  have hε : ε ≫ E.hom = e' ≫ m := h₁.w
  -- the points of `E'` are separated by the two maps
  have hE' {W : Scheme.{u}} (p p' : W ⟶ E') (g₁ : p ≫ ρ = p' ≫ ρ) (g₂ : p ≫ e' ≫ pullback.snd sX (b ≫ sY) = p' ≫ e' ≫ pullback.snd sX (b ≫ sY))
      (g₃ : p ≫ e' ≫ m = p' ≫ e' ≫ m) : p = p' := by
    refine h₂.hom_ext g₁ ?_
    have g₄ : p ≫ e' ≫ pullback.fst sX (b ≫ sY) = p' ≫ e' ≫ pullback.fst sX (b ≫ sY) := by
      have g₅ := congrArg (· ≫ pullback.fst sX sY) g₃
      simpa only [Category.assoc, hm₁] using g₅
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, g₄]
    · rw [Category.assoc, Category.assoc, g₂]
  have hlift {W : Scheme.{u}} (t : W ⟶ E.left) (y₁ : W ⟶ Y'.left) (h : y₁ ≫ Y'.hom = (t ≫ E.hom) ≫ pullback.snd sX sY) :
      ∃ t' : W ⟶ E', t' ≫ ε = t ∧ t' ≫ e' ≫ m = t ≫ E.hom := by
    let w : W ⟶ pullback sX (b ≫ sY) := (isPullback_prodMap sX sY b).lift (t ≫ E.hom) y₁ h.symm
    have hw : w ≫ m = t ≫ E.hom := (isPullback_prodMap sX sY b).lift_fst _ _ _
    exact ⟨h₁.lift t w hw.symm, h₁.lift_fst _ _ _, (h₁.lift_snd_assoc _ _ _ _).trans hw⟩
  exact fixed_of_separating Ω c σ hσ₁ hσ₂ E Y' A hZ hρ hη hε y₀ (fun p p' ↦ hE' p p') (fun t y₁ h ↦ hlift t y₁ h) x

/-- If `π₁(X × Y) → π₁(X) × π₁(Y)` is injective, every covering of `X × Y` becomes constant along `Y` over some connected étale covering of `Y`. -/
theorem exists_isConstantAfter_of_injective (hinj : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (c : Spec (.of Ω) ⟶ pullback sX sY),
      Function.Injective ((FundamentalGroup.map (pullback.fst sX sY) c).prod (FundamentalGroup.map (pullback.snd sX sY) c)))
    (E : FEt (pullback sX sY)) : ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY E.hom Y'.hom := by
  have hP : ConnectedSpace ↥(pullback sX sY) := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sX sY
  obtain ⟨c₀⟩ : Nonempty ↥(pullback sX sY) := inferInstance
  let Ω := AlgebraicClosure ((pullback sX sY).residueField c₀)
  obtain ⟨c, -⟩ : ∃ c : Spec (.of Ω) ⟶ pullback sX sY, c = ExposeX.geometricPoint _ c₀ := ⟨_, rfl⟩
  -- an open subgroup of `π₁(Y)`
  obtain ⟨Y', y', hY', hN⟩ : ∃ (Y' : FEt Y) (y' : (ExposeV.FEt.fiber Ω (c ≫ pullback.snd sX sY)).obj Y'), IsConnected Y' ∧
      ∀ τ : FundamentalGroup c, FundamentalGroup.map (pullback.fst sX sY) c τ = 1 → FundamentalGroup.map (pullback.snd sX sY) c τ • y' = y' →
        ∀ w : (ExposeV.FEt.fiber Ω c).obj E, τ • w = w := by
    let F := ExposeV.FEt.fiber Ω c
    let φ := (FundamentalGroup.map (pullback.fst sX sY) c).prod (FundamentalGroup.map (pullback.snd sX sY) c)
    have hφb : Function.Bijective φ := ⟨hinj Ω c, surjective_map_prod_of_isAlgClosed sX sY Ω c⟩
    have hφc : Continuous φ := (FundamentalGroup.continuous_map _ _).prodMk (FundamentalGroup.continuous_map _ _)
    have hφo : IsOpenMap φ := (hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)).isOpenMap
    let U : Subgroup (FundamentalGroup c) := ⨅ w : F.obj E, MulAction.stabilizer (FundamentalGroup c) w
    have hU : IsOpen (U : Set (FundamentalGroup c)) := by
      simp only [U, Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun w ↦ stabilizer_isOpen (Aut F) w
    let N : Subgroup (FundamentalGroup (c ≫ pullback.snd sX sY)) := (U.map φ).comap (MonoidHom.inr _ _)
    have hNo : IsOpen (N : Set (FundamentalGroup (c ≫ pullback.snd sX sY))) := by
      have h₁ : IsOpen ((U.map φ : Subgroup _) : Set (FundamentalGroup (c ≫ pullback.fst sX sY) × FundamentalGroup (c ≫ pullback.snd sX sY))) := by
        rw [Subgroup.coe_map]
        exact hφo _ hU
      exact h₁.preimage (Continuous.prodMk_right (1 : FundamentalGroup (c ≫ pullback.fst sX sY)))
    obtain ⟨Y', y', hY', hy'⟩ := exists_isConnected_stabilizer_eq (ExposeV.FEt.fiber Ω (c ≫ pullback.snd sX sY)) ⟨N, hNo⟩
    refine ⟨Y', y', hY', fun τ h₁ h₂ w ↦ ?_⟩
    have h₃ : FundamentalGroup.map (pullback.snd sX sY) c τ ∈ N := by
      have h₄ : FundamentalGroup.map (pullback.snd sX sY) c τ ∈ MulAction.stabilizer (FundamentalGroup (c ≫ pullback.snd sX sY)) y' := h₂
      rw [hy'] at h₄
      exact h₄
    obtain ⟨τ', hτ', hττ'⟩ := h₃
    have h₅ : τ' = τ := hφb.1 (hττ'.trans (Prod.ext h₁.symm rfl))
    rw [← h₅]
    exact (Subgroup.mem_iInf.1 hτ') w
  have hY'c : ConnectedSpace Y'.left := ExposeV.FEt.connectedSpace_of_isConnected Y'
  have hY'c' : ConnectedSpace ↥((𝟭 Scheme.{u}).obj Y'.left) := hY'c
  refine ⟨Y', hY'c, ?_⟩
  let b := Y'.hom
  let P' := pullback sX (b ≫ sY)
  have hP' : ConnectedSpace ↥P' := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sX (b ≫ sY)
  let m : P' ⟶ pullback sX sY := prodMap sX sY b
  let q : P' ⟶ X := pullback.fst sX (b ≫ sY)
  have hm₁ : m ≫ pullback.fst sX sY = q := pullback.lift_fst _ _ _
  have hm₂ : pullback.snd sX (b ≫ sY) ≫ b = m ≫ pullback.snd sX sY := (pullback.lift_snd _ _ _).symm
  obtain ⟨c', hc', hc''⟩ : ∃ c' : Spec (.of Ω) ⟶ P', c' ≫ m = c ∧ c' ≫ pullback.snd sX (b ≫ sY) = ExposeV.FEt.fiberPoint Ω y' :=
    ⟨(isPullback_prodMap sX sY b).lift c (ExposeV.FEt.fiberPoint Ω y') (ExposeV.FEt.fiberPoint_comp Ω y').symm,
      (isPullback_prodMap sX sY b).lift_fst _ _ _, (isPullback_prodMap sX sY b).lift_snd _ _ _⟩
  subst hc'
  let H := ExposeV.FEt.pullback q
  let H' := ExposeV.FEt.pullback m
  have hs : Function.Surjective (autHom H (fiberPullbackIso q c')) := fun τ ↦ by
    obtain ⟨σ, hσ⟩ := surjective_map_prod_of_isAlgClosed sX (b ≫ sY) Ω c' (τ, 1)
    exact ⟨σ, (Prod.ext_iff.1 hσ).1⟩
  obtain ⟨A, ⟨i⟩⟩ := exists_iso_of_forall_mem_ker_smul_eq H (fiberPullbackIso q c') hs (H'.obj E) fun σ hσ z ↦ by
    have hσ' : FundamentalGroup.map q c' σ = 1 := hσ
    refine (fiberEquiv H' (fiberPullbackIso m c') E).injective ?_
    refine (fiberEquiv_smul H' (fiberPullbackIso m c') σ z).trans ?_
    refine hN (FundamentalGroup.map m c' σ) ?_ ?_ _
    · rw [FundamentalGroup.map_comp_map, map_congr hm₁.symm, hσ', map_one, map_one]
    · exact map_map_smul_eq_of_lift m (pullback.snd sX sY) c' Y' (pullback.snd sX (b ≫ sY)) hm₂ y' hc''.symm σ
  refine ⟨A, pullback E.hom m, pullback.fst E.hom m, pullback.snd E.hom m, i.inv.left ≫ pullback.fst A.hom q, IsPullback.of_hasPullback _ _, ?_⟩
  let j : pullback E.hom m ≅ pullback A.hom q := ((MorphismProperty.Over.forget _ _ P' ⋙ Over.forget P').mapIso i).symm
  have hj : j.hom ≫ pullback.snd A.hom q = pullback.snd E.hom m := MorphismProperty.Over.w i.inv
  refine IsPullback.of_iso_pullback ⟨?_⟩ j rfl hj
  rw [← hj, Category.assoc, pullback.condition]
  rfl

end Injective

end SGA.SGA1.ExposeXIII
