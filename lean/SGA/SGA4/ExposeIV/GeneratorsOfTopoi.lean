/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.GeneratingFamiliesCounts
import SGA.SGA4.ExposeIV.CanonicalTopology
import SGA.SGA4.ExposeIV.RingedTopoi

/-!
# SGA 4, Exposé II, 4.3 (2), 4.3.1 (2), 4.4.0 and 4.9

* 4.3 (2): in a topos, every epimorphic family is strictly epimorphic, and stays so after base
  change.
* 4.3.1 (2): in a topos, every arrow is an effective epimorphism followed by a strict monomorphism.
  This is unique up to one isomorphism.
* 4.4.0: the functor `ε` from a site to its sheaves keeps finite limits.
* 4.9: in a topos, the five notions of "generating family" (I.7.1) agree.
-/

universe w v u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Topos

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- II.4.3 (2): in a topos, an epimorphic family is strictly epimorphic. The family is given by a
presieve `R`. -/
theorem effectiveEpimorphic_of_epimorphic {X : E} (R : Presieve X)
    (hR : ∀ ⦃Z : E⦄ (a b : X ⟶ Z), (∀ ⦃Y : E⦄ (f : Y ⟶ X), R f → f ≫ a = f ≫ b) → a = b) :
    R.EffectiveEpimorphic := by
  rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Z
  rw [Presieve.isSheafFor_iff_generate]
  refine EpimorphicSieve.isSheafFor_yoneda (fun Z a b h => hR a b fun Y f hf => ?_) Z
  exact h f ⟨Y, 𝟙 Y, f, hf, Category.id_comp f⟩

/-- II.4.3 (2): in a topos, an epimorphic family stays epimorphic after base change. Here as a
sieve. -/
theorem effectiveEpimorphic_pullback {X Y : E} {S : Sieve X} (hS : EpimorphicSieve S) (g : Y ⟶ X) :
    (S.pullback g).arrows.EffectiveEpimorphic :=
  effectiveEpimorphic_of_epimorphic _ (hS.pullback g)

/-- II.4.9: in a topos, the five notions of "generating" of I.7.1 agree. -/
theorem generating_tfae_topos (P : ObjectProperty E) : List.TFAE
    [ExposeI.GeneratesByStrictEpi P, P.IsSeparating, P.IsDetecting, ExposeI.DetectsMono P,
      ExposeI.DetectsStrictMono P] :=
  ExposeI.generating_tfae fun _ R hR => effectiveEpimorphic_of_epimorphic R hR

/-- In a topos, every monomorphism is strict (I.10.5): it is the kernel of the pairs of arrows that
agree on it. -/
theorem isStrictMono_of_mono {X Y : E} (m : X ⟶ Y) [Mono m] : ExposeI.IsStrictMono m := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE.isGrothendieckTopos
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  have : HasSubobjectClassifier (Sheaf J (Type w)) := sheaf_hasSubobjectClassifier J
  have : Mono (e.functor.map m) := inferInstance
  obtain ⟨⟨r⟩⟩ := IsRegularMonoCategory.regularMonoOfMono (e.functor.map m)
  intro T t ht
  -- the two arrows out of `Y` of which `m` is the kernel, seen in `E`
  let a : Y ⟶ e.inverse.obj r.Z := e.toAdjunction.homEquiv _ _ r.left
  let b : Y ⟶ e.inverse.obj r.Z := e.toAdjunction.homEquiv _ _ r.right
  have hab : m ≫ a = m ≫ b := by
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, r.w]
  have h := ht a b hab
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left] at h
  have h' : e.functor.map t ≫ r.left = e.functor.map t ≫ r.right :=
    (e.toAdjunction.homEquiv _ _).injective h
  obtain ⟨s, hs⟩ := Fork.IsLimit.lift' r.isLimit (e.functor.map t) h'
  obtain ⟨s, rfl⟩ := e.functor.map_surjective s
  have hs' : s ≫ m = t := e.functor.map_injective ((e.functor.map_comp _ _).trans hs)
  exact ⟨s, hs', fun s' hs'' => (cancel_mono m).1 (hs''.trans hs'.symm)⟩

/-- II.4.3.1 (2): in a topos, every arrow is an effective epimorphism (which stays one after base
change), followed by a strict monomorphism. -/
theorem exists_effectiveEpi_strictMono {X Y : E} (f : X ⟶ Y) : ∃ (Q : E) (π : X ⟶ Q) (m : Q ⟶ Y),
    MorphismProperty.universally (fun _ _ f => EffectiveEpi f) π ∧ ExposeI.IsStrictMono m ∧
      π ≫ m = f := by
  obtain ⟨Q, π, m, hπ, _, h⟩ := (IsTopos.exactness E).exists_factorization f
  exact ⟨Q, π, m, hπ, isStrictMono_of_mono m, h⟩

/-- II.4.3.1 (2): the factorization is unique: two of them are related by exactly one
isomorphism. -/
theorem existsUnique_iso_of_factorizations {X Y Q Q' : E} (π : X ⟶ Q) (m : Q ⟶ Y) (π' : X ⟶ Q')
    (m' : Q' ⟶ Y) [Epi π] [Mono m] [Epi π'] [Mono m'] (h : π ≫ m = π' ≫ m') :
    ∃! e : Q ≅ Q', π ≫ e.hom = π' ∧ e.hom ≫ m' = m := by
  have := (IsTopos.exactness E).effectiveEpi π
  have := (IsTopos.exactness E).effectiveEpi π'
  have h₁ : ∀ {Z : E} (a b : Z ⟶ X), a ≫ π = b ≫ π → a ≫ π' = b ≫ π' := fun a b hab => by
    rw [← cancel_mono m', Category.assoc, Category.assoc, ← h, reassoc_of% hab]
  have h₂ : ∀ {Z : E} (a b : Z ⟶ X), a ≫ π' = b ≫ π' → a ≫ π = b ≫ π := fun a b hab => by
    rw [← cancel_mono m, Category.assoc, Category.assoc, h, reassoc_of% hab]
  have e₁ := EffectiveEpi.fac π π' h₁
  have e₂ := EffectiveEpi.fac π' π h₂
  refine ⟨⟨EffectiveEpi.desc π π' h₁, EffectiveEpi.desc π' π h₂, ?_, ?_⟩, ⟨e₁, ?_⟩, ?_⟩
  · rw [← cancel_epi π, reassoc_of% e₁, e₂, Category.comp_id]
  · rw [← cancel_epi π', reassoc_of% e₂, e₁, Category.comp_id]
  · rw [← cancel_epi π, reassoc_of% e₁, h]
  · rintro e ⟨he, -⟩
    refine Iso.ext ?_
    rw [← cancel_epi π, he]
    exact e₁.symm

end Topos

section Sites

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- II.4.4.0: the functor `ε` from a site to its sheaves keeps finite limits. -/
theorem preservesFiniteLimits_yoneda_presheafToSheaf [HasSheafify J (Type v)] :
    PreservesFiniteLimits (yoneda ⋙ presheafToSheaf J (Type v)) :=
  inferInstance

variable [J.Subcanonical]

/-- II.4.4.0: if the topology is coarser than the canonical one, then `ε` is fully faithful. -/
theorem full_faithful_yoneda_of_subcanonical : J.yoneda.Full ∧ J.yoneda.Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- II.4.4.0: if the topology is coarser than the canonical one, then `ε` keeps all limits that
exist. -/
theorem preservesLimits_yoneda_of_subcanonical {I : Type*} [Category* I] :
    PreservesLimitsOfShape I J.yoneda := by
  have : PreservesLimitsOfShape I (J.yoneda ⋙ sheafToPresheaf J (Type v)) :=
    inferInstanceAs (PreservesLimitsOfShape I (yoneda : C ⥤ _))
  have : ReflectsLimitsOfShape I (sheafToPresheaf J (Type v)) := inferInstance
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J (Type v))

end Sites

end SGA.SGA4.ExposeIV
