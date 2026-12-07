/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# SGA 4 V 0.5: a fully faithful exact functor into an abelian category of a larger universe

`A` is a Grothendieck abelian category for the universe `w`, `B` is one for the larger universe `max w w'`, and `ε : A ⥤ B` is exact and fully faithful.

* `imagesGenerate_iff`: V 0.5, 1) ⇔ 1').
* `preservesLimit_of_imagesGenerate`: V 0.5, 1) ⇒ 2).
* `subobjectsDescend_tfae`: V 0.5, a) ⇔ a') ⇔ b) ⇔ c), under 1).
* `preservesInjectiveObjects_of_subobjectsDescend`: V 0.5, d).
* `isEquivalence_of_subobjectsDescend`: V 0.5.1.

A generating family of SGA is given here by a class of objects (`ObjectProperty.IsSeparating`), so it may have any size. SGA does not say that it is small.
-/

universe w w' z v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

attribute [local instance] IsFiltered.isConnected

section Generators

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [IsGrothendieckAbelian.{z} B]

/-- A generating class of objects of any size gives, for each object `Z`, a family of size `z` whose sum maps onto `Z`. -/
theorem exists_epi_of_isSeparating {P : ObjectProperty B} (hP : P.IsSeparating) (Z : B) :
    ∃ (ι : Type z) (Y : ι → B) (_ : ∀ i, P (Y i)) (p : ∐ Y ⟶ Z), Epi p := by
  have hex (S : {S : Subobject Z // S ≠ ⊤}) : ∃ (Y : B) (_ : P Y) (h : Y ⟶ Z), ¬ S.1.Factors h := by
    by_contra hcon
    push Not at hcon
    refine S.2 ((Subobject.isIso_arrow_iff_eq_top _).1 (hP.isDetecting S.1.arrow fun G hG h => ?_))
    exact ⟨S.1.factorThru h (hcon G hG h), Subobject.factorThru_arrow _ _ _, fun y hy => by
      rw [← cancel_mono S.1.arrow, hy, Subobject.factorThru_arrow]⟩
  choose Y hY h hh using hex
  let e := equivShrink.{z} {S : Subobject Z // S ≠ ⊤}
  refine ⟨Shrink.{z} {S : Subobject Z // S ≠ ⊤}, fun i => Y (e.symm i), fun i => hY _, Sigma.desc fun i => h (e.symm i), ?_⟩
  by_contra hne
  have hT : imageSubobject (Sigma.desc fun i => h (e.symm i)) ≠ ⊤ := fun htop => hne (by
    have : IsIso (imageSubobject (Sigma.desc fun i => h (e.symm i))).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 htop
    rw [← imageSubobject_arrow_comp (Sigma.desc fun i => h (e.symm i))]
    exact epi_comp _ _)
  obtain ⟨j, hj⟩ := e.symm.surjective ⟨_, hT⟩
  have hj' : (e.symm j).1 = imageSubobject (Sigma.desc fun i => h (e.symm i)) := congrArg Subtype.val hj
  have key := hh (e.symm j)
  rw [hj'] at key
  have hfac : h (e.symm j) = (Sigma.ι (fun i => Y (e.symm i)) j ≫ factorThruImageSubobject _) ≫
      (imageSubobject (Sigma.desc fun i => h (e.symm i))).arrow := by
    rw [Category.assoc, imageSubobject_arrow_comp, Sigma.ι_desc]
  rw [hfac] at key
  exact key (Subobject.factors_comp_arrow _)

/-- A cogenerating class of objects of any size gives, for each object `Z`, a family of size `z` such that `Z` embeds into its product. -/
theorem exists_mono_of_isCoseparating {P : ObjectProperty B} (hP : P.IsCoseparating) (Z : B) :
    ∃ (ι : Type z) (Y : ι → B) (_ : ∀ i, P (Y i)) (p : Z ⟶ ∏ᶜ Y), Mono p := by
  have hex (S : {S : Subobject Z // S.arrow ≠ 0}) : ∃ (Y : B) (_ : P Y) (h : Z ⟶ Y), S.1.arrow ≫ h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact S.2 (hP _ _ fun G hG h => by rw [hcon G hG h, zero_comp])
  choose Y hY h hh using hex
  let e := equivShrink.{z} {S : Subobject Z // S.arrow ≠ 0}
  refine ⟨Shrink.{z} {S : Subobject Z // S.arrow ≠ 0}, fun i => Y (e.symm i), fun i => hY _, Pi.lift fun i => h (e.symm i), ?_⟩
  by_contra hne
  have hT : (kernelSubobject (Pi.lift fun i => h (e.symm i))).arrow ≠ 0 := fun hzero => hne <|
    Preadditive.mono_of_cancel_zero _ fun t ht => by
      rw [← factorThruKernelSubobject_comp_arrow _ t ht, hzero, comp_zero]
  obtain ⟨j, hj⟩ := e.symm.surjective ⟨_, hT⟩
  have hj' : (e.symm j).1 = kernelSubobject (Pi.lift fun i => h (e.symm i)) := congrArg Subtype.val hj
  have key := hh (e.symm j)
  rw [hj'] at key
  refine key ?_
  have h₀ := (kernelSubobject (Pi.lift fun i => h (e.symm i))).arrow ≫= Pi.lift_π (fun i => h (e.symm i)) j
  rw [← h₀, ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]

/-- In a Grothendieck abelian category, the union of a chain of subobjects which do not meet the kernel of `π` does not meet this kernel. -/
theorem exists_upperBound_of_mono_comp {E Q : B} (π : E ⟶ Q) (c : Set (Subobject E)) (hc : ∀ C ∈ c, Mono (C.arrow ≫ π))
    (hchain : IsChain (· ≤ ·) c) (hne : c.Nonempty) : ∃ C : Subobject E, Mono (C.arrow ≫ π) ∧ ∀ D ∈ c, D ≤ C := by
  have : Nonempty c := hne.to_subtype
  have : IsDirectedOrder c := ⟨fun a b => (hchain.total a.2 b.2).elim (fun h => ⟨b, h, le_rfl⟩) fun h => ⟨a, le_rfl, h⟩⟩
  have : IsFiltered c := inferInstance
  have : EssentiallySmall.{z} c := inferInstance
  let J := SmallModel.{z} c
  have : IsFiltered J := IsFiltered.of_equivalence (equivSmallModel.{z} c)
  let G : c ⥤ MonoOver E := Monotone.functor (f := fun x : c => x.1) (fun _ _ h => h) ⋙ Subobject.representative
  let F : J ⥤ MonoOver E := (equivSmallModel.{z} c).inverse ⋙ G
  let D : J ⥤ B := F ⋙ MonoOver.forget _ ⋙ Over.forget _
  let s : Cocone D := Cocone.mk E { app := fun j => (F.obj j).obj.hom, naturality := fun j j' f => by simp [D] }
  have hfac (j : J) : (colimit.cocone D).ι.app j ≫ colimit.desc D s = (F.obj j).obj.hom := colimit.ι_desc s j
  have hmono : Mono (colimit.desc D s) := IsGrothendieckAbelian.mono_of_isColimit_monoOver F (colimit.isColimit D) _ hfac
  have hF (j : J) : Mono ((F.obj j).obj.hom ≫ π) := hc _ ((equivSmallModel.{z} c).inverse.obj j).2
  have hmono' : Mono (colimit.desc D s ≫ π) := by
    let α : D ⟶ (Functor.const _).obj Q :=
      { app := fun j => (F.obj j).obj.hom ≫ π
        naturality := fun j j' f => by
          have := s.w f
          dsimp at this ⊢
          rw [Category.comp_id, ← Category.assoc]
          exact congrArg (· ≫ π) this }
    have (j : J) : Mono (α.app j) := hF j
    have := NatTrans.mono_of_mono_app α
    exact colim.map_mono' α (colimit.isColimit D) (isColimitConstCocone J Q) _ fun j =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) (hfac j)).trans (Category.comp_id _).symm)
  refine ⟨Subobject.mk (colimit.desc D s), ?_, fun D' hD' => ?_⟩
  · rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]
    exact mono_comp _ _
  · let j : J := (equivSmallModel.{z} c).functor.obj ⟨D', hD'⟩
    let e : (equivSmallModel.{z} c).inverse.obj j ≅ ⟨D', hD'⟩ := ((equivSmallModel.{z} c).unitIso.app ⟨D', hD'⟩).symm
    have hle : D' ≤ ((equivSmallModel.{z} c).inverse.obj j).1 := leOfHom e.inv
    let ρ : (((equivSmallModel.{z} c).inverse.obj j).1 : B) ⟶ colimit D := colimit.ι D j
    have hρ : ρ ≫ colimit.desc D s = ((equivSmallModel.{z} c).inverse.obj j).1.arrow := hfac j
    exact hle.trans (Subobject.le_mk_of_comm ρ hρ)

/-- V.0.5, the criterion used for d): let `P` be a generating class of objects. If every arrow to `M` from a subobject of an object of `P` extends to the
whole object, then `M` is injective. -/
theorem injective_of_extends {P : ObjectProperty B} (hP : P.IsSeparating) (M : B)
    (h : ∀ ⦃X U : B⦄ (_ : P X) (i : U ⟶ X) [Mono i] (f : U ⟶ M), ∃ g : X ⟶ M, i ≫ g = f) : Injective M := by
  let ι : M ⟶ Injective.under M := Injective.ι M
  let π : Injective.under M ⟶ cokernel ι := cokernel.π ι
  obtain ⟨C, hC⟩ : ∃ C : Subobject (Injective.under M), Maximal (· ∈ {C : Subobject (Injective.under M) | Mono (C.arrow ≫ π)}) C := by
    refine zorn_le₀ _ fun c hc hchain => ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⊥, ?_, fun D hD => hD.elim⟩
      change Mono _
      rw [Subobject.bot_arrow, zero_comp]
      exact (IsZero.of_iso (isZero_zero B) Subobject.botCoeIsoZero).mono _
    · exact exists_upperBound_of_mono_comp π c hc hchain hne
  have hmem : Mono (C.arrow ≫ π) := hC.prop
  let p : Injective.under M ⟶ cokernel C.arrow := cokernel.π C.arrow
  have hker {T : B} (t : T ⟶ Injective.under M) (ht : t ≫ p = 0) : ∃ s : T ⟶ (C : B), s ≫ C.arrow = t :=
    ⟨Abelian.monoLift C.arrow t ht, Abelian.monoLift_comp _ _ _⟩
  have hker' {T : B} (t : T ⟶ Injective.under M) (ht : t ≫ π = 0) : ∃ s : T ⟶ M, s ≫ ι = t :=
    ⟨Abelian.monoLift ι t ht, Abelian.monoLift_comp _ _ _⟩
  let m : M ⟶ cokernel C.arrow := ι ≫ p
  have hm : Mono m := Preadditive.mono_of_cancel_zero _ fun t ht => by
    obtain ⟨s, hs⟩ := hker (t ≫ ι) (by rw [Category.assoc]; exact ht)
    have hs0 : s = 0 := by
      rw [← cancel_mono (C.arrow ≫ π), ← Category.assoc, hs, zero_comp, Category.assoc, cokernel.condition, comp_zero]
    rw [← cancel_mono ι, zero_comp, ← hs, hs0, zero_comp]
  have hiso : IsIso m := hP.isDetecting m fun X hX f => by
    obtain ⟨g, hg⟩ := h hX (pullback.fst f m) (pullback.snd f m)
    let d : X ⟶ cokernel C.arrow := f - g ≫ m
    have hd : d = 0 := by
      let D : Subobject (Injective.under M) := Subobject.mk (pullback.fst p (image.ι d))
      have hDmem : Mono (D.arrow ≫ π) := by
        suffices Mono (pullback.fst p (image.ι d) ≫ π) by
          rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]
          exact mono_comp _ _
        refine Preadditive.mono_of_cancel_zero _ fun t ht => ?_
        obtain ⟨s, hs⟩ := hker' (t ≫ pullback.fst p (image.ι d)) (by rw [Category.assoc]; exact ht)
        let t' := t ≫ pullback.snd p (image.ι d)
        let x := pullback.fst (factorThruImage d) t'
        let e := pullback.snd (factorThruImage d) t'
        have h₁ : x ≫ d = e ≫ s ≫ m := by
          calc x ≫ d = x ≫ factorThruImage d ≫ image.ι d := by rw [image.fac]
            _ = e ≫ t' ≫ image.ι d := by rw [← Category.assoc, pullback.condition, Category.assoc]
            _ = e ≫ t ≫ pullback.fst p (image.ι d) ≫ p := by rw [Category.assoc, pullback.condition]
            _ = e ≫ s ≫ m := by rw [← Category.assoc t, ← hs, Category.assoc]
        have h₂ : x ≫ f = (x ≫ g + e ≫ s) ≫ m := by
          rw [Preadditive.comp_sub] at h₁
          rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← h₁]
          abel
        have h₃ : x ≫ g + e ≫ s = x ≫ g := by
          have h₄ := pullback.lift_snd _ _ h₂
          rw [← hg, ← Category.assoc, pullback.lift_fst] at h₄
          exact h₄.symm
        have h₅ : e ≫ s = 0 := by simpa using h₃
        have h₆ : s = 0 := by rw [← cancel_epi e, h₅, comp_zero]
        rw [← cancel_mono (pullback.fst p (image.ι d)), ← hs, h₆, zero_comp, zero_comp]
      have hCD : C ≤ D := Subobject.le_mk_of_comm (pullback.lift C.arrow 0 (by rw [zero_comp]; exact cokernel.condition _))
        (pullback.lift_fst _ _ _)
      have hDC : D ≤ C := hC.le_of_ge hDmem hCD
      have h₀ : pullback.fst p (image.ι d) ≫ p = 0 := by
        have hfac : pullback.fst p (image.ι d) = (Subobject.underlyingIso _).inv ≫ Subobject.ofLE D C hDC ≫ C.arrow := by
          rw [Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
        rw [hfac, Category.assoc, Category.assoc, cokernel.condition, comp_zero, comp_zero]
      have h₁ : image.ι d = 0 := by
        rw [← cancel_epi (pullback.snd p (image.ι d)), ← pullback.condition, h₀, comp_zero]
      rw [← image.fac d, h₁, comp_zero]
    refine ⟨g, (sub_eq_zero.1 hd).symm, fun y hy => ?_⟩
    rw [← cancel_mono m, hy]
    exact sub_eq_zero.1 hd
  exact Injective.of_iso (asIso m).symm (Injective.mk fun {X Y} k i _ => ⟨Injective.factorThru (k ≫ inv m ≫ ι) i ≫ p, by
    rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩)

end Generators

section Limits

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [Abelian B] (F : A ⥤ B) [F.Full] [F.Faithful]

/-- A fully faithful functor `F` keeps all limits that exist, if each object of the target is a quotient of a sum of objects `F(Y)`. -/
theorem preservesLimit_of_exists_epi
    (hF : ∀ Z : B, ∃ (ι : Type z) (Y : ι → A) (_ : HasCoproduct fun i => F.obj (Y i)) (p : ∐ (fun i => F.obj (Y i)) ⟶ Z), Epi p)
    {K : Type u₃} [Category.{v₃} K] (D : K ⥤ A) : PreservesLimit D F where
  preserves {c} hc := by
    have hext₀ {Y : A} (a b : F.obj Y ⟶ F.obj c.pt) (hab : ∀ j, a ≫ F.map (c.π.app j) = b ≫ F.map (c.π.app j)) : a = b := by
      obtain ⟨a, rfl⟩ := F.map_surjective a
      obtain ⟨b, rfl⟩ := F.map_surjective b
      refine congrArg F.map (hc.hom_ext fun j => F.map_injective ?_)
      rw [F.map_comp, F.map_comp, hab]
    have hext {Z : B} (a b : Z ⟶ F.obj c.pt) (hab : ∀ j, a ≫ F.map (c.π.app j) = b ≫ F.map (c.π.app j)) : a = b := by
      obtain ⟨ι, Y, _, p, _⟩ := hF Z
      rw [← cancel_epi p]
      refine Sigma.hom_ext _ _ fun i => hext₀ _ _ fun j => ?_
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hab]
    have hlift₀ {Y : A} (s : ∀ j, F.obj Y ⟶ F.obj (D.obj j)) (hs : ∀ {j j'} (f : j ⟶ j'), s j ≫ F.map (D.map f) = s j') :
        ∃ l : F.obj Y ⟶ F.obj c.pt, ∀ j, l ≫ F.map (c.π.app j) = s j := by
      refine ⟨F.map (hc.lift (Cone.mk Y { app := fun j => F.preimage (s j), naturality := fun j j' f => ?_ })), fun j => ?_⟩
      · refine F.map_injective ?_
        simp [hs]
      · rw [← F.map_comp, hc.fac]
        exact F.map_preimage _
    refine ⟨IsLimit.ofExistsUnique fun s => ?_⟩
    obtain ⟨ι, Y, _, p, _⟩ := hF s.pt
    have hs {j j' : K} (f : j ⟶ j') : s.π.app j ≫ F.map (D.map f) = s.π.app j' := s.w f
    choose l hl using fun i => hlift₀ (Y := Y i) (fun j => Sigma.ι (fun i => F.obj (Y i)) i ≫ p ≫ s.π.app j) fun f => by
      rw [Category.assoc, Category.assoc, hs]
    have hq (j : K) : Sigma.desc l ≫ F.map (c.π.app j) = p ≫ s.π.app j := Sigma.hom_ext _ _ fun i => by
      rw [← Category.assoc, Sigma.ι_desc, hl]
    have hker : kernel.ι p ≫ Sigma.desc l = 0 := hext _ _ fun j => by
      rw [Category.assoc, hq, ← Category.assoc, kernel.condition, zero_comp, zero_comp]
    refine ⟨Abelian.epiDesc p (Sigma.desc l) hker, fun j => ?_, fun m hm => ?_⟩
    · change _ ≫ F.map (c.π.app j) = _
      rw [← cancel_epi p, ← Category.assoc, Abelian.comp_epiDesc]
      exact hq j
    · refine hext _ _ fun j => (hm j).trans ?_
      rw [← cancel_epi p, ← Category.assoc, Abelian.comp_epiDesc]
      exact (hq j).symm

/-- A fully faithful functor `F` keeps all colimits that exist, if each object of the target is a subobject of a product of objects `F(Y)`. -/
theorem preservesColimit_of_exists_mono
    (hF : ∀ Z : B, ∃ (ι : Type z) (Y : ι → A) (_ : HasProduct fun i => F.obj (Y i)) (p : Z ⟶ ∏ᶜ (fun i => F.obj (Y i))), Mono p)
    {K : Type u₃} [Category.{v₃} K] (D : K ⥤ A) : PreservesColimit D F := by
  have : PreservesLimit D.op F.op := by
    refine preservesLimit_of_exists_epi.{z} F.op (fun Z => ?_) D.op
    obtain ⟨ι, Y, _, p, _⟩ := hF Z.unop
    have : HasCoproduct fun i => Opposite.op (F.obj (Y i)) := inferInstance
    exact ⟨ι, fun i => Opposite.op (Y i), this, (opProductIsoCoproduct fun i => F.obj (Y i)).inv ≫ p.op, inferInstance⟩
  exact preservesColimit_of_op _ _

end Limits

section Enlarging

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (ε : A ⥤ B)

/-- V.0.5, 1): there is a generating class of objects of `A` whose images generate `B`. -/
def ImagesGenerate : Prop :=
  ∃ P : ObjectProperty A, P.IsSeparating ∧ (P.strictMap ε).IsSeparating

/-- V.0.5, a), for one object `Y`: every subobject of `ε(Y)` is isomorphic to the image of a subobject of `Y`. -/
def SubobjectsDescendAt (Y : A) : Prop :=
  ∀ ⦃Z : B⦄ (i : Z ⟶ ε.obj Y) [Mono i], ∃ (Y' : A) (j : Y' ⟶ Y) (e : ε.obj Y' ≅ Z), Mono j ∧ e.hom ≫ i = ε.map j

/-- V.0.5, a): for every object `Y` of `A`, every subobject of `ε(Y)` is isomorphic to the image of a subobject of `Y`. -/
def SubobjectsDescend : Prop :=
  ∀ Y : A, SubobjectsDescendAt ε Y

/-- If some class of objects of `A` has images which generate `B`, then all objects of `A` have this property. -/
theorem ImagesGenerate.all {ε : A ⥤ B} (h : ImagesGenerate ε) : ((⊤ : ObjectProperty A).strictMap ε).IsSeparating := by
  obtain ⟨P, -, hP⟩ := h
  exact hP.of_le (ObjectProperty.strictMap_monotone le_top ε)

variable [Abelian B] [IsGrothendieckAbelian.{z} B]

/-- V.0.5, 1) ⇔ 1'): the images of a generating class generate `B` iff every object of `B` is a quotient of a sum of objects `ε(Y)`. -/
theorem imagesGenerate_iff : ImagesGenerate ε ↔
    ∀ Z : B, ∃ (ι : Type z) (Y : ι → A) (p : ∐ (fun i => ε.obj (Y i)) ⟶ Z), Epi p := by
  refine ⟨fun h Z => ?_, fun h => ⟨⊤, fun X Y f g hfg => ?_, fun X Y f g hfg => ?_⟩⟩
  · obtain ⟨ι, Y, hY, p, hp⟩ := exists_epi_of_isSeparating.{z} h.all Z
    choose Y₀ _ hY₀ using fun i => (ObjectProperty.strictMap_iff _ _ _).1 (hY i)
    obtain rfl : (fun i => ε.obj (Y₀ i)) = Y := funext hY₀
    exact ⟨ι, Y₀, p, hp⟩
  · simpa using hfg X trivial (𝟙 X)
  · obtain ⟨ι, Y, p, _⟩ := h X
    rw [← cancel_epi p]
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, ← Category.assoc]
    exact hfg _ (ObjectProperty.strictMap_obj (P := ⊤) ε trivial) _

/-- V.0.5, 1) ⇒ 2): `ε` keeps all limits that exist in `A` (so all products of size `w`, and all limits of size `w`). `B` is any Grothendieck abelian
category, for some universe. -/
theorem preservesLimit_of_imagesGenerate [ε.Full] [ε.Faithful] (h : ImagesGenerate ε) {K : Type u₃} [Category.{v₃} K] (D : K ⥤ A) :
    PreservesLimit D ε :=
  preservesLimit_of_exists_epi.{z} ε (fun Z => by
    obtain ⟨ι, Y, p, hp⟩ := (imagesGenerate_iff.{z} ε).1 h Z
    exact ⟨ι, Y, inferInstance, p, hp⟩) D

/-- V.0.5, d): under 1) and a'), `ε` sends injective objects to injective objects. -/
theorem injective_obj_of_subobjectsDescendAt [ε.Full] [ε.Faithful] {P : ObjectProperty A}
    (hP : (P.strictMap ε).IsSeparating) (hsub : ∀ X, P X → SubobjectsDescendAt ε X) (M : A) [Injective M] : Injective (ε.obj M) := by
  refine injective_of_extends.{z} hP _ fun X U hX i _ f => ?_
  obtain ⟨X₀, hX₀⟩ := hX
  obtain ⟨U₀, j, e, _, he⟩ := hsub X₀ hX₀ i
  refine ⟨ε.map (Injective.factorThru (ε.preimage (e.hom ≫ f)) j), ?_⟩
  rw [← cancel_epi e.hom, ← Category.assoc, he, ← ε.map_comp, Injective.comp_factorThru, ε.map_preimage]

/-- V.0.5, d): under 1) and a), `ε` sends injective objects to injective objects. -/
theorem preservesInjectiveObjects_of_subobjectsDescend [ε.Full] [ε.Faithful] (h : ImagesGenerate ε) (hsub : SubobjectsDescend ε) :
    ε.PreservesInjectiveObjects where
  injective_obj {X} _ := injective_obj_of_subobjectsDescendAt.{z} ε h.all (fun X _ => hsub X) X

variable [Abelian A] [IsGrothendieckAbelian.{w} A] [PreservesFiniteLimits ε] [PreservesFiniteColimits ε]

/-- V.0.5, a') ⇒ b), first step: the images of the injective objects cogenerate `B`. -/
theorem isCoseparating_injective [ε.Full] [ε.Faithful] {P : ObjectProperty A}
    (hP : (P.strictMap ε).IsSeparating) (hsub : ∀ X, P X → SubobjectsDescendAt ε X) :
    ((⊤ : ObjectProperty A).strictMap ε).IsCoseparating := by
  intro Z W f g hfg
  by_contra hne
  have hd : f - g ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨X, hX, h, hh⟩ : ∃ (X : A) (_ : P X) (h : ε.obj X ⟶ Z), h ≫ (f - g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hd (hP _ _ fun G hG h => ?_)
    obtain ⟨X, hX⟩ := hG
    rw [hcon X hX h, comp_zero]
  obtain ⟨K, j, e, _, he⟩ := hsub X hX (kernel.ι (h ≫ (f - g)))
  let q : X ⟶ cokernel j := cokernel.π j
  have hjq : ε.map j ≫ (h ≫ (f - g)) = 0 := by rw [← he, Category.assoc, kernel.condition, comp_zero]
  have hsurj : Epi (ε.map q) := inferInstance
  have hkerq : kernel.ι (ε.map q) ≫ (h ≫ (f - g)) = 0 := by
    have hex : (ShortComplex.mk j q (cokernel.condition j)).Exact := ShortComplex.exact_cokernel j
    have hex' := hex.map ε
    have hjq' : ε.map j ≫ ε.map q = 0 := by rw [← ε.map_comp, cokernel.condition]; exact ε.map_zero _ _
    have : Epi (kernel.lift (ε.map q) (ε.map j) hjq') :=
      (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk (ε.map j) (ε.map q) _)).1 hex'
    refine (cancel_epi (kernel.lift (ε.map q) (ε.map j) hjq')).1 ?_
    rw [← Category.assoc, kernel.lift_ι, hjq, comp_zero]
  let m : ε.obj (cokernel j) ⟶ W := Abelian.epiDesc (ε.map q) (h ≫ (f - g)) hkerq
  have hm : ε.map q ≫ m = h ≫ (f - g) := Abelian.comp_epiDesc _ _ _
  have hmono : Mono m := Preadditive.mono_of_cancel_zero _ fun t ht => by
    let x := pullback.fst (ε.map q) t
    have h₁ : x ≫ (h ≫ (f - g)) = 0 := by rw [← hm, ← Category.assoc, pullback.condition, Category.assoc, ht, comp_zero]
    have h₂ : x = kernel.lift _ x h₁ ≫ e.inv ≫ ε.map j := by rw [← he, e.inv_hom_id_assoc, kernel.lift_ι]
    have h₃ : pullback.snd (ε.map q) t ≫ t = 0 := by
      rw [← pullback.condition]
      change x ≫ _ = 0
      rw [h₂, Category.assoc, Category.assoc, ← ε.map_comp, cokernel.condition, ε.map_zero, comp_zero, comp_zero]
    rw [← cancel_epi (pullback.snd (ε.map q) t), h₃, comp_zero]
  have hinj : Injective (ε.obj (Injective.under (cokernel j))) := injective_obj_of_subobjectsDescendAt.{z} ε hP hsub _
  let k : W ⟶ ε.obj (Injective.under (cokernel j)) := Injective.factorThru (ε.map (Injective.ι (cokernel j))) m
  have hk : m ≫ k = ε.map (Injective.ι (cokernel j)) := Injective.comp_factorThru _ _
  have h₁ : (f - g) ≫ k = 0 := by
    rw [Preadditive.sub_comp, hfg _ (ObjectProperty.strictMap_obj (P := ⊤) ε trivial) k, sub_self]
  have h₂ : ε.map q ≫ ε.map (Injective.ι (cokernel j)) = 0 := by
    rw [← hk, ← Category.assoc, hm, Category.assoc, h₁, comp_zero]
  have h₃ : ε.map q = 0 := by rw [← cancel_mono (ε.map (Injective.ι (cokernel j))), h₂, zero_comp]
  exact hh (by rw [← hm, h₃, zero_comp])

end Enlarging

section LargerUniverse

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (ε : A ⥤ B) [Abelian B] [IsGrothendieckAbelian.{max w w'} B]
  [Abelian A] [IsGrothendieckAbelian.{w} A] [PreservesFiniteLimits ε] [PreservesFiniteColimits ε]

/-- V.0.5: under 1), the conditions a), a'), b), c) are equivalent. In c), `ε` keeps the sums of size `w`. -/
theorem subobjectsDescend_tfae [ε.Full] [ε.Faithful] (h : ImagesGenerate ε) : List.TFAE
    [SubobjectsDescend ε,
      ∃ P : ObjectProperty A, P.IsSeparating ∧ (P.strictMap ε).IsSeparating ∧ ∀ X, P X → SubobjectsDescendAt ε X,
      ∀ Z : B, ∃ (ι : Type (max w w')) (Y : ι → A) (i : Z ⟶ ∏ᶜ (fun k => ε.obj (Y k))), Mono i,
      ∀ ι : Type w, PreservesColimitsOfShape (Discrete ι) ε] := by
  tfae_have 1 → 2 := fun hsub => by
    obtain ⟨P, hP, hP'⟩ := h
    exact ⟨P, hP, hP', fun X _ => hsub X⟩
  tfae_have 2 → 3 := by
    rintro ⟨P, -, hP, hsub⟩ Z
    obtain ⟨ι, Y, hY, p, hp⟩ := exists_mono_of_isCoseparating.{max w w'} (isCoseparating_injective.{w, max w w'} ε hP hsub) Z
    choose Y₀ _ hY₀ using fun i => (ObjectProperty.strictMap_iff _ _ _).1 (hY i)
    obtain rfl : (fun i => ε.obj (Y₀ i)) = Y := funext hY₀
    exact ⟨ι, Y₀, p, hp⟩
  tfae_have 3 → 4 := fun hb ι => ⟨fun {D} => preservesColimit_of_exists_mono.{max w w'} ε (fun Z => by
    obtain ⟨ι, Y, p, hp⟩ := hb Z
    exact ⟨ι, Y, inferInstance, p, hp⟩) D⟩
  tfae_have 4 → 1 := by
    intro hc Y Z i _
    let T := {S : Subobject Y // ∃ k : ε.obj (S : A) ⟶ Z, k ≫ i = ε.map S.arrow}
    let e := equivShrink.{w} T
    let Y₁ : Shrink.{w} T → A := fun t => ((e.symm t).1 : A)
    let u : ∐ Y₁ ⟶ Y := Sigma.desc fun t => (e.symm t).1.arrow
    choose k hk using fun t : Shrink.{w} T => (e.symm t).2
    have := hc (Shrink.{w} T)
    have : HasColimitsOfSize.{w, w} B := hasColimitsOfSizeShrink.{w, w, max w w', max w w'} B
    let φ := sigmaComparison ε Y₁
    have hφ : φ ≫ ε.map u = Sigma.desc k ≫ i := Sigma.hom_ext _ _ fun t => by
      rw [← Category.assoc, ← Category.assoc, ι_comp_sigmaComparison, Sigma.ι_desc, ← ε.map_comp, Sigma.ι_desc]
      exact (hk t).symm
    obtain ⟨v, hv⟩ : ∃ v : ε.obj (∐ Y₁) ⟶ Z, v ≫ i = ε.map u :=
      ⟨inv φ ≫ Sigma.desc k, by rw [Category.assoc, ← hφ, IsIso.inv_hom_id_assoc]⟩
    have hkv (τ : Shrink.{w} T) : ε.map (Sigma.ι Y₁ τ) ≫ v = k τ := by
      rw [← cancel_mono i, Category.assoc, hv, ← ε.map_comp, Sigma.ι_desc, hk]
    have hepi : Epi v := by
      refine ⟨fun g g' hg => h.all _ _ fun G hG t => ?_⟩
      obtain ⟨Y', -⟩ := hG
      let t₀ : Y' ⟶ Y := ε.preimage (t ≫ i)
      have ht₀ : ε.map t₀ = t ≫ i := ε.map_preimage _
      have hfac : ε.map (factorThruImageSubobject t₀) ≫ ε.map (imageSubobject t₀).arrow = t ≫ i := by
        rw [← ε.map_comp, imageSubobject_arrow_comp, ht₀]
      have hker : kernel.ι (ε.map (factorThruImageSubobject t₀)) ≫ t = 0 := by
        rw [← cancel_mono i, Category.assoc, ← hfac, ← Category.assoc, kernel.condition, zero_comp, zero_comp]
      have hmem : ∃ k : ε.obj (imageSubobject t₀ : A) ⟶ Z, k ≫ i = ε.map (imageSubobject t₀).arrow :=
        ⟨Abelian.epiDesc _ t hker, by rw [← cancel_epi (ε.map (factorThruImageSubobject t₀)), ← Category.assoc,
          Abelian.comp_epiDesc, hfac]⟩
      obtain ⟨τ, hτ⟩ := e.symm.surjective ⟨_, hmem⟩
      have hτ' : (e.symm τ).1 = imageSubobject t₀ := congrArg Subtype.val hτ
      have hfacτ : (e.symm τ).1.Factors t₀ := by
        have := Subobject.factors_comp_arrow (P := imageSubobject t₀) (factorThruImageSubobject t₀)
        rwa [imageSubobject_arrow_comp, ← hτ'] at this
      have ht : t = ε.map ((e.symm τ).1.factorThru t₀ hfacτ) ≫ k τ := by
        rw [← cancel_mono i, Category.assoc, hk, ← ε.map_comp, Subobject.factorThru_arrow, ht₀]
      rw [ht, ← hkv, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hg]
    have hfacu : ε.map (factorThruImage u) ≫ ε.map (image.ι u) = v ≫ i := by rw [← ε.map_comp, image.fac, hv]
    have hkeru : kernel.ι (ε.map (factorThruImage u)) ≫ v = 0 := by
      rw [← cancel_mono i, Category.assoc, ← hfacu, ← Category.assoc, kernel.condition, zero_comp, zero_comp]
    let a : ε.obj (image u) ⟶ Z := Abelian.epiDesc (ε.map (factorThruImage u)) v hkeru
    have ha : ε.map (factorThruImage u) ≫ a = v := Abelian.comp_epiDesc _ _ _
    have hai : a ≫ i = ε.map (image.ι u) := by
      rw [← cancel_epi (ε.map (factorThruImage u)), ← Category.assoc, ha, hfacu]
    have : Epi a := epi_of_epi_fac ha
    have : Mono a := mono_of_mono_fac hai
    have : IsIso a := isIso_of_mono_of_epi a
    exact ⟨image u, image.ι u, asIso a, inferInstance, hai⟩
  tfae_finish

/-- V.0.5, c): under 1) and a), `ε` keeps all colimits that exist in `A`. -/
theorem preservesColimit_of_subobjectsDescend [ε.Full] [ε.Faithful] (h : ImagesGenerate ε) (hsub : SubobjectsDescend ε)
    {K : Type u₃} [Category.{v₃} K] (D : K ⥤ A) : PreservesColimit D ε :=
  preservesColimit_of_exists_mono.{max w w'} ε (fun Z => by
    have hb : ∀ Z : B, ∃ (ι : Type (max w w')) (Y : ι → A) (i : Z ⟶ ∏ᶜ (fun k => ε.obj (Y k))), Mono i :=
      ((subobjectsDescend_tfae.{w, w'} ε h).out 1 3).1 hsub
    obtain ⟨ι, Y, p, hp⟩ := hb Z
    exact ⟨ι, Y, inferInstance, p, hp⟩) D

end LargerUniverse

section SameUniverse

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (ε : A ⥤ B) [Abelian A] [IsGrothendieckAbelian.{w} A]
  [Abelian B] [IsGrothendieckAbelian.{w} B] [PreservesFiniteLimits ε] [PreservesFiniteColimits ε]

/-- V.0.5.1: if both universes are equal, then 1) and a) imply that `ε` is an equivalence. -/
theorem isEquivalence_of_subobjectsDescend [ε.Full] [ε.Faithful] (h : ImagesGenerate ε) (hsub : SubobjectsDescend ε) : ε.IsEquivalence where
  essSurj := ⟨fun Z => by
    have hb : ∀ Z : B, ∃ (ι : Type w) (Y : ι → A) (i : Z ⟶ ∏ᶜ (fun k => ε.obj (Y k))), Mono i :=
      ((subobjectsDescend_tfae.{w, w} ε h).out 1 3).1 hsub
    obtain ⟨ι, Y, p, hp⟩ := hb Z
    have : PreservesLimit (Discrete.functor Y) ε := preservesLimit_of_imagesGenerate.{w} ε h _
    obtain ⟨Y', j, e, -, -⟩ := hsub (∏ᶜ Y) (p ≫ (PreservesProduct.iso ε Y).inv)
    exact ⟨Y', ⟨e⟩⟩⟩

end SameUniverse

end SGA.SGA4.ExposeV
