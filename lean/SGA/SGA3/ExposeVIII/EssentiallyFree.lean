/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.ClosedCondition
import SGA.SGA3.ExposeVIII.LocalRepresentability
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent

/-!
# SGA 3, Exposé VIII, §6: essentially free morphisms

* `IsEssentiallyFree`, `IsEssentiallyProjective`: VIII.6.1, with "free", and with "projective"
  (VIII.6.8 says that 6.4 holds for both).
* `exists_closed_factors_iff`: VIII.6.4. For `f : Z ⟶ S` essentially projective and a closed
  subscheme `Y` of `Z`, there is a closed subscheme `T` of `S` such that `S' ⟶ S` factors through
  `T` iff `Z ×_S S' ⟶ Z` factors through `Y`.
* `exists_closed_factors_iff_of_isEssentiallyQuasiFree`: the same for essentially quasi-free `f`
  (`IsEssentiallyQuasiFree`, VIII.6.8).

6.2 a) is in `QuasiFree` (direct half) and `ArtinianEssentiallyFree` (converse).

The converse in 6.2 c), for "projective", is in `EssentiallyProjectiveDescent`.

6.8 for quasi-free modules is `exists_closed_factors_iff_of_isEssentiallyQuasiFree`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}}

/-- The scheme `Z` over `Spec A` is covered by affine open subsets whose rings are free over `A`. -/
def IsCoveredByFree {A : CommRingCat.{u}} {Z : Scheme.{u}} (f : Z ⟶ Spec A) : Prop :=
  ∀ z : Z, ∃ (B : CommRingCat.{u}) (φ : A ⟶ B) (v : Spec B ⟶ Z), IsOpenImmersion v ∧
    z ∈ Set.range v ∧ v ≫ f = Spec.map φ ∧ letI := φ.hom.toAlgebra; Module.Free A B

/-- VIII.6.1: a morphism `f : Z ⟶ S` is essentially free if every point of `S` has an affine open
neighbourhood `V` and a faithfully flat morphism `Spec A ⟶ V` such that `Z ×_S Spec A` is covered by
affine open subsets whose rings are free `A`-modules. -/
def IsEssentiallyFree {Z : Scheme.{u}} (f : Z ⟶ S) : Prop :=
  ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ IsAffineOpen V ∧ ∃ (A : CommRingCat.{u})
    (p : Spec A ⟶ (V : Scheme.{u})), Flat p ∧ Surjective p ∧
      IsCoveredByFree (pullback.snd f (p ≫ V.ι))

/-- VIII.6.8: the condition of VIII.6.1 with "projective" in place of "free". -/
def IsEssentiallyProjective {Z : Scheme.{u}} (f : Z ⟶ S) : Prop :=
  ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ IsAffineOpen V ∧ ∃ (A : CommRingCat.{u})
    (p : Spec A ⟶ (V : Scheme.{u})), Flat p ∧ Surjective p ∧
      IsCoveredByProjective (pullback.snd f (p ≫ V.ι))

/-- VIII.6.8: the condition of VIII.6.1 with "quasi-free" in place of "free". -/
def IsEssentiallyQuasiFree {Z : Scheme.{u}} (f : Z ⟶ S) : Prop :=
  ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ IsAffineOpen V ∧ ∃ (A : CommRingCat.{u})
    (p : Spec A ⟶ (V : Scheme.{u})), Flat p ∧ Surjective p ∧
      IsCoveredByQuasiFree (pullback.snd f (p ≫ V.ι))

/-- An essentially projective morphism is essentially quasi-free. -/
lemma IsEssentiallyProjective.isEssentiallyQuasiFree {Z : Scheme.{u}} {f : Z ⟶ S}
    (h : IsEssentiallyProjective f) : IsEssentiallyQuasiFree f := by
  intro s
  obtain ⟨V, hs, hV, A, p, h₁, h₂, h₃⟩ := h s
  exact ⟨V, hs, hV, A, p, h₁, h₂, h₃.isCoveredByQuasiFree⟩

lemma IsCoveredByFree.isCoveredByProjective {A : CommRingCat.{u}} {Z : Scheme.{u}}
    {f : Z ⟶ Spec A} (h : IsCoveredByFree f) : IsCoveredByProjective f := by
  intro z
  obtain ⟨B, φ, v, h₁, h₂, h₃, h₄⟩ := h z
  refine ⟨B, φ, v, h₁, h₂, h₃, ?_⟩
  let := φ.hom.toAlgebra
  have : Module.Free A B := h₄
  exact (inferInstance : Module.Projective A B)

/-- An essentially free morphism is essentially projective. -/
lemma IsEssentiallyFree.isEssentiallyProjective {Z : Scheme.{u}} {f : Z ⟶ S}
    (h : IsEssentiallyFree f) : IsEssentiallyProjective f := by
  intro s
  obtain ⟨V, hs, hV, A, p, h₁, h₂, h₃⟩ := h s
  exact ⟨V, hs, hV, A, p, h₁, h₂, h₃.isCoveredByProjective⟩

section Functor

variable {Y Z : Over S} (i : Y ⟶ Z)

/-- VIII.6.4: the functor `F = ∏_{Z/S} Y/Z`: its points over `T` are the sections of
`Y ×_S T ⟶ Z ×_S T`. Here they are written as the morphisms `Z ×_S T ⟶ Y` whose composite with
`i` is the projection. -/
noncomputable def sectionsFunctor : Subfunctor (relativeHom Z Y) where
  obj T := {σ : (Z ⨯ T.unop) ⟶ Y | σ ≫ i = prod.fst}
  map {T T'} g σ hσ := by
    have hσ' : (show (Z ⨯ T.unop) ⟶ Y from σ) ≫ i = prod.fst := hσ
    change (prod.map (𝟙 Z) g.unop ≫ (show (Z ⨯ T.unop) ⟶ Y from σ)) ≫ i = prod.fst
    rw [Category.assoc, hσ', prod.map_fst, Category.comp_id]

/-- The functor of VIII.6.4 is a sheaf for the fpqc topology. -/
lemma isSheaf_sectionsFunctor : Presieve.IsSheaf (fpqc S) (sectionsFunctor i).toFunctor := by
  rw [Subfunctor.isSheaf_iff _
    ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_relativeHom_fpqc Z Y))]
  intro T σ hσ
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_relativeHom_fpqc Z Z) _
    hσ).isSeparatedFor
  refine hsep.ext (t₁ := (show (Z ⨯ T.unop) ⟶ Y from σ) ≫ i) (t₂ := prod.fst) ?_
  intro T' g hg
  have hg' : (prod.map (𝟙 Z) g ≫ (show (Z ⨯ T.unop) ⟶ Y from σ)) ≫ i = prod.fst := hg
  change prod.map (𝟙 Z) g ≫ (show (Z ⨯ T.unop) ⟶ Y from σ) ≫ i = prod.map (𝟙 Z) g ≫ prod.fst
  rw [← Category.assoc, hg', prod.map_fst, Category.comp_id]

/-- The functor of VIII.6.4 has a point over `T` iff the projection `Z ×_S T ⟶ Z` factors through
`Y`. -/
lemma nonempty_sectionsFunctor_iff (T : Over S) :
    Nonempty ((sectionsFunctor i).toFunctor.obj (op T)) ↔
      ∃ l : pullback Z.hom T.hom ⟶ Y.left, l ≫ i.left = pullback.fst Z.hom T.hom := by
  constructor
  · rintro ⟨⟨σ, hσ⟩⟩
    have hσ' : (show (Z ⨯ T) ⟶ Y from σ) ≫ i = prod.fst := hσ
    refine ⟨(Over.prodLeftIsoPullback Z T).inv ≫ (show (Z ⨯ T) ⟶ Y from σ).left, ?_⟩
    rw [Category.assoc, ← Over.comp_left, hσ', Over.prodLeftIsoPullback_inv_fst]
  · rintro ⟨l, hl⟩
    have hw : ((Over.prodLeftIsoPullback Z T).hom ≫ l) ≫ Y.hom = (Z ⨯ T).hom := by
      rw [← Over.w i, Category.assoc, reassoc_of% hl, ← Over.w (prod.fst : Z ⨯ T ⟶ Z),
        Over.prodLeftIsoPullback_hom_fst_assoc]
    refine ⟨⟨Over.homMk ((Over.prodLeftIsoPullback Z T).hom ≫ l) hw, ?_⟩⟩
    change (Over.homMk ((Over.prodLeftIsoPullback Z T).hom ≫ l) hw : (Z ⨯ T) ⟶ Y) ≫ i = prod.fst
    ext1
    change ((Over.prodLeftIsoPullback Z T).hom ≫ l) ≫ i.left = (prod.fst : Z ⨯ T ⟶ Z).left
    rw [Category.assoc, hl, Over.prodLeftIsoPullback_hom_fst]

lemma subsingleton_sectionsFunctor [Mono i] (T : (Over S)ᵒᵖ) :
    Subsingleton ((sectionsFunctor i).toFunctor.obj T) := by
  refine ⟨fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ Subtype.ext ?_⟩
  have hσ' : (show (Z ⨯ T.unop) ⟶ Y from σ) ≫ i = prod.fst := hσ
  have hτ' : (show (Z ⨯ T.unop) ⟶ Y from τ) ≫ i = prod.fst := hτ
  exact (cancel_mono i).mp (hσ'.trans hτ'.symm)

end Functor

section Main

variable {Y Z : Scheme.{u}} {f : Z ⟶ S} (i : Y ⟶ Z) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
/-- For `b : T ⟶ S'` and `g : S' ⟶ S`, the projection `Z ×_S T ⟶ Z` factors through `Y` iff the
projection `(Z ×_S S') ×_{S'} T ⟶ Z ×_S S'` factors through `Y ×_S S'`. -/
lemma exists_lift_iff_baseChange {S' T : Scheme.{u}} (g : S' ⟶ S) (b : T ⟶ S') :
    (∃ l : pullback f (b ≫ g) ⟶ Y, l ≫ i = pullback.fst f (b ≫ g)) ↔
      ∃ l : pullback (pullback.snd f g) b ⟶ pullback i (pullback.fst f g),
        l ≫ pullback.snd i (pullback.fst f g) = pullback.fst (pullback.snd f g) b := by
  let e := pullbackLeftPullbackSndIso f g b
  have he : e.hom ≫ pullback.fst f (b ≫ g) = pullback.fst _ _ ≫ pullback.fst f g :=
    pullbackLeftPullbackSndIso_hom_fst f g b
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨pullback.lift (e.hom ≫ l) (pullback.fst _ _) (by rw [Category.assoc, hl, he]),
      pullback.lift_snd _ _ _⟩
  · rintro ⟨l, hl⟩
    refine ⟨e.inv ≫ l ≫ pullback.fst _ _, ?_⟩
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hl, ← he,
      e.inv_hom_id_assoc]

/-- The closed subscheme of `Spec A` in VIII.6.4, as a local representation of the functor
`sectionsFunctor`. -/
lemma exists_localRepresentation {V : S.Opens} (hV : IsAffineOpen V) {A : CommRingCat.{u}}
    (p : Spec A ⟶ (V : Scheme.{u})) (h₁ : Flat p) (h₂ : Surjective p)
    (h₃ : IsCoveredByQuasiFree (pullback.snd f (p ≫ V.ι))) :
    ∃ L : LocalRepresentation (sectionsFunctor
      (Over.homMk i : Over.mk (i ≫ f) ⟶ Over.mk f)).toFunctor V, IsClosedImmersion L.proj.left := by
  let iO : Over.mk (i ≫ f) ⟶ Over.mk f := Over.homMk i
  have hiO : Mono iO := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i))
  obtain ⟨K, hK⟩ := exists_ideal_factors_iff_of_isCoveredByQuasiFree h₃
    (pullback.snd i (pullback.fst f (p ≫ V.ι)))
  let k : Spec (.of (A ⧸ K)) ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))
  have hk : IsClosedImmersion k :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let B : Over S := Over.mk (p ≫ V.ι)
  let X' : Over S := Over.mk (k ≫ p ≫ V.ι)
  let a : X' ⟶ B := Over.homMk k
  have hfac (T : Over S) (t : T ⟶ B) :
      Nonempty ((sectionsFunctor iO).toFunctor.obj (op T)) ↔ ∃ l, l ≫ k = t.left := by
    rw [nonempty_sectionsFunctor_iff, ← hK, ← exists_lift_iff_baseChange]
    have hT : T.hom = t.left ≫ p ≫ V.ι := (Over.w t).symm
    change (∃ l : pullback f T.hom ⟶ Y, l ≫ i = pullback.fst f T.hom) ↔ _
    rw [hT]
  have hX' : Nonempty ((sectionsFunctor iO).toFunctor.obj (op X')) :=
    (hfac X' a).mpr ⟨𝟙 _, Category.id_comp _⟩
  have hVa : IsAffine (V : Scheme.{u}) := hV
  have hqc : QuasiCompact p := inferInstance
  have haff : IsAffineHom k := inferInstance
  refine ⟨⟨B, Over.homMk p, h₁, h₂, hqc, X', a, haff, hX'.some, fun T t ↦ ⟨?_, ?_⟩⟩, hk⟩
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ -
    refine Subtype.ext (Over.OverMorphism.ext ?_)
    rw [← cancel_mono k]
    exact congrArg CommaMorphism.left (hφ.trans hψ.symm)
  · intro s
    obtain ⟨l, hl⟩ := (hfac T t).mp ⟨s⟩
    have hw : l ≫ X'.hom = T.hom := by
      rw [← Over.w t, ← hl, Category.assoc]
      rfl
    refine ⟨⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩, ?_⟩
    have := subsingleton_sectionsFunctor iO (op T)
    exact Subsingleton.elim _ _

/-- VIII.6.4 for quasi-free modules (VIII.6.8): let `f : Z ⟶ S` be essentially quasi-free and
`i : Y ⟶ Z` a closed immersion. There is a closed subscheme `T` of `S` such that a morphism
`g : S' ⟶ S` factors through `T` iff the projection `Z ×_S S' ⟶ Z` factors through `Y`, that is to
say, iff `Y ×_S S' ⟶ Z ×_S S'` is an isomorphism. SGA's statement is that the functor
`∏_{Z/S} Y/Z`, with one point over such `S'` and none over the others, is represented by `T`. -/
theorem exists_closed_factors_iff_of_isEssentiallyQuasiFree (hf : IsEssentiallyQuasiFree f) :
    ∃ (T : Scheme.{u}) (t : T ⟶ S), IsClosedImmersion t ∧ ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
      (∃ l : pullback f g ⟶ Y, l ≫ i = pullback.fst f g) ↔ ∃ l : S' ⟶ T, l ≫ t = g := by
  let iO : Over.mk (i ≫ f) ⟶ Over.mk f := Over.homMk i
  have hiO : Mono iO := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i))
  have H : ∀ s : S, ∃ V : S.Opens, s ∈ V ∧
      ∃ L : LocalRepresentation (sectionsFunctor iO).toFunctor V,
        IsClosedImmersion L.proj.left := by
    intro s
    obtain ⟨V, hs, hV, A, p, h₁, h₂, h₃⟩ := hf s
    exact ⟨V, hs, exists_localRepresentation i hV p h₁ h₂ h₃⟩
  obtain ⟨X, -, ⟨r⟩⟩ := exists_representableBy_of_localRepresentation
    (isSheaf_sectionsFunctor iO) fun s ↦ (H s).imp fun _ h ↦ ⟨h.1, ⟨h.2.choose⟩⟩
  refine ⟨X.left, X.hom, isClosedImmersion_of_localRepresentation r H, fun S' g ↦ ?_⟩
  refine (nonempty_sectionsFunctor_iff iO (Over.mk g)).symm.trans ?_
  constructor
  · rintro ⟨s⟩
    exact ⟨(r.homEquiv.symm s).left, Over.w (r.homEquiv.symm s)⟩
  · rintro ⟨l, hl⟩
    exact ⟨r.homEquiv (Over.homMk l hl : Over.mk g ⟶ X)⟩

/-- VIII.6.4 (and VIII.6.8 for "projective"): let `f : Z ⟶ S` be essentially projective and `i : Y ⟶
Z` a closed immersion. There is a closed subscheme `T` of `S` such that a morphism `g : S' ⟶ S`
factors through `T` iff the projection `Z ×_S S' ⟶ Z` factors through `Y`. -/
theorem exists_closed_factors_iff (hf : IsEssentiallyProjective f) :
    ∃ (T : Scheme.{u}) (t : T ⟶ S), IsClosedImmersion t ∧ ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
      (∃ l : pullback f g ⟶ Y, l ≫ i = pullback.fst f g) ↔ ∃ l : S' ⟶ T, l ≫ t = g :=
  exists_closed_factors_iff_of_isEssentiallyQuasiFree i hf.isEssentiallyQuasiFree

end Main

end SGA.SGA3.ExposeVIII
