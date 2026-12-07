/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.QuotientHasQuotients
import SGA.SGA1.ExposeV.FundamentalGroupFunctoriality
import SGA.SGA3.ExposeX.ClassificationPrincipal

/-!
# Galois coverings are principal coverings

Let `S` be a connected scheme and `A` a Galois object of the category of étale coverings of `S`.

* `exists_opens_comp_eq`: two maps to a scheme unramified over `S` are equal over an open subset.
* `isPrincipalAction_of_isGalois`: the action of `Aut A` on `A` is principal.
* `exists_isGalois_split`: a group of isotrivial multiplicative type becomes diagonalizable over some Galois object.

## References

* SGA 3, Exposé X, §1; SGA 1, Exposé V.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeV PreGaloisCategory

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}}

/-- Two maps to a scheme unramified over `S` are equal over an open subset. -/
lemma exists_opens_comp_eq {A Z : Over S} [LocallyOfFiniteType A.hom] [FormallyUnramified A.hom] (a b : Z ⟶ A) :
    ∃ U : Z.left.Opens, ∀ ⦃Z' : Over S⦄ (h : Z' ⟶ Z), h ≫ a = h ≫ b ↔ ∀ z, h.left z ∈ U := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : A ⟶ A ⊗ A, δ = lift (𝟙 A) (𝟙 A) ∧ IsOpenImmersion δ.left :=
    ⟨_, rfl, inferInstanceAs (IsOpenImmersion (pullback.diagonal A.hom))⟩
  have h1 : δ ≫ fst A A = 𝟙 A := by rw [hδ, lift_fst]
  have h2 : δ ≫ snd A A = 𝟙 A := by rw [hδ, lift_snd]
  refine ⟨(lift a b).left ⁻¹ᵁ δ.left.opensRange, fun Z' h ↦ ⟨fun e z ↦ ?_, fun hz ↦ ?_⟩⟩
  · have e1 : h ≫ lift a b = (h ≫ a) ≫ δ := by
      rw [hδ, comp_lift, comp_lift, Category.comp_id, e]
    refine ⟨(h ≫ a).left z, ?_⟩
    have e2 : (h ≫ lift a b).left z = ((h ≫ a) ≫ δ).left z := by rw [e1]
    rw [Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e2
    exact e2.symm
  · have hr : Set.range (h ≫ lift a b).left ⊆ Set.range δ.left := by
      rintro _ ⟨z, rfl⟩
      exact hz z
    have hm := IsOpenImmersion.lift_fac δ.left (h ≫ lift a b).left hr
    have hw : IsOpenImmersion.lift δ.left (h ≫ lift a b).left hr ≫ A.hom = Z'.hom := by
      rw [← Over.w δ, ← Category.assoc, hm, Over.w]
    have e1 : Over.homMk (IsOpenImmersion.lift δ.left (h ≫ lift a b).left hr) hw ≫ δ = h ≫ lift a b :=
      Over.OverMorphism.ext hm
    have e2 : h ≫ a = h ≫ lift a b ≫ fst A A := by rw [lift_fst]
    have e3 : h ≫ b = h ≫ lift a b ≫ snd A A := by rw [lift_snd]
    rw [e2, e3, ← Category.assoc, ← Category.assoc, ← e1, Category.assoc, Category.assoc, h1, h2]

/-- An étale covering, as an `S`-scheme. -/
noncomputable abbrev toOver (X : FEt S) : Over S := (MorphismProperty.Over.forget _ ⊤ S).obj X

/-- A map of étale coverings, as a map of `S`-schemes. -/
noncomputable abbrev toOverMap {X Y : FEt S} (f : X ⟶ Y) : toOver X ⟶ toOver Y := (MorphismProperty.Over.forget _ ⊤ S).map f

instance (X : FEt S) : IsFinite (toOver X).hom := X.prop.1
instance (X : FEt S) : Etale (toOver X).hom := X.prop.2

/-- The action of the automorphisms of an étale covering. -/
noncomputable abbrev autAct (X : FEt S) : Aut X →* Aut (toOver X) := (MorphismProperty.Over.forget _ ⊤ S).mapAut X

lemma autAct_hom (X : FEt S) (σ : Aut X) : (autAct X σ).hom = toOverMap σ.hom := rfl

section Points

variable {Ω : Type u} [Field Ω] {s : Spec (CommRingCat.of Ω) ⟶ S}

/-- A point of the fibre, as a map of `S`-schemes. -/
noncomputable def ptHom {X : FEt S} (x : (FEt.fiber Ω s).obj X) : Over.mk s ⟶ toOver X := FEt.fiberEquiv Ω s X x

lemma ptHom_injective {X : FEt S} : Function.Injective (ptHom (s := s) (X := X)) := (FEt.fiberEquiv Ω s X).injective

lemma ptHom_map_left {X Y : FEt S} (f : X ⟶ Y) (x : (FEt.fiber Ω s).obj X) :
    (ptHom ((FEt.fiber Ω s).map f x)).left = (ptHom x).left ≫ f.left := FEt.fiberEquiv_map_left (s := s) Ω f x

lemma ptHom_map {X Y : FEt S} (f : X ⟶ Y) (x : (FEt.fiber Ω s).obj X) :
    ptHom ((FEt.fiber Ω s).map f x) = ptHom x ≫ toOverMap f := by
  have h := ptHom_map_left f x
  ext1
  rw [Over.comp_left]
  exact h

lemma exists_ptHom_eq {X : FEt S} (x : Over.mk s ⟶ toOver X) : ∃ y : (FEt.fiber Ω s).obj X, ptHom y = x :=
  (FEt.fiberEquiv Ω s X).surjective x

end Points

variable [ConnectedSpace S]

/-- X.1.1: over a connected scheme, the action of the automorphisms of a Galois object of the category of étale coverings is
principal. -/
theorem isPrincipalAction_of_isGalois (A : FEt S) [IsGalois A] : IsPrincipalAction (autAct A) := by
  -- geometric points
  have key (K : Type u) [Field K] [IsSepClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (a b : Over.mk t ⟶ toOver A) :
      ∃! σ : Aut A, b = a ≫ (autAct A σ).hom := by
    obtain ⟨a, rfl⟩ := exists_ptHom_eq a
    obtain ⟨b, rfl⟩ := exists_ptHom_eq b
    obtain ⟨h1, h2⟩ := evaluation_aut_bijective_of_isGalois (FEt.fiber K t) A a
    obtain ⟨σ, hσ⟩ := h2 b
    refine ⟨σ, ?_, fun τ hτ ↦ h1 (ptHom_injective ?_)⟩
    · dsimp only
      rw [autAct_hom, ← ptHom_map]
      exact congrArg ptHom hσ.symm
    · dsimp only at hτ hσ ⊢
      rw [hσ, hτ, ptHom_map]
      rfl
  -- points of a scheme
  have hpt (Z : Over S) (a b : Z ⟶ toOver A) (z : Z.left) : ∃! σ : Aut A, ptι Z z ≫ b = ptι Z z ≫ a ≫ (autAct A σ).hom := by
    let k := Z.left.residueField z
    let K := SeparableClosure k
    let j : Spec (CommRingCat.of K) ⟶ Spec k := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let W : Over S := Over.mk (j ≫ (ptOver Z z).hom)
    let jj : W ⟶ ptOver Z z := Over.homMk j
    have hj : Epi jj := by
      have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      have : Surjective j := ⟨fun y ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := Spec k) _ _⟩⟩
      have : EffectiveEpi j := inferInstance
      exact ⟨fun u v huv ↦ Over.OverMorphism.ext ((cancel_epi j).mp congr(($huv).left))⟩
    obtain ⟨σ, hσ, hu⟩ := key K W.hom (jj ≫ ptι Z z ≫ a) (jj ≫ ptι Z z ≫ b)
    refine ⟨σ, (cancel_epi jj).mp ?_, fun τ hτ ↦ hu τ ?_⟩
    · simpa only [Category.assoc] using hσ
    · dsimp only at hτ ⊢
      rw [hτ]
      simp only [Category.assoc]
  refine ⟨fun Z a b ↦ ?_, fun Z _ a σ ha ↦ ?_⟩
  · choose g hg hu using hpt Z a b
    choose U hU using fun σ : Aut A ↦ exists_opens_comp_eq b (a ≫ (autAct A σ).hom)
    have hloc (σ : Aut A) : g ⁻¹' {σ} = U σ := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have h1 := (hU σ (ptι Z z)).mp (by
          have := hg z
          rwa [show g z = σ from hz] at this) (Classical.arbitrary _)
        rwa [ptι_apply] at h1
      · exact (hu z σ ((hU σ (ptι Z z)).mpr fun y ↦ by rw [ptι_apply]; exact hz)).symm
    refine ⟨⟨g, IsLocallyConstant.iff_isOpen_fiber.mpr fun σ ↦ ?_⟩, fun Z' h σ hσ ↦ (hU σ h).mpr fun z ↦ ?_⟩
    · rw [hloc]
      exact (U σ).isOpen
    · have : h.left z ∈ g ⁻¹' {σ} := hσ z
      rwa [hloc] at this
  · obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
    refine (hpt Z a a z).unique ?_ ?_
    · rw [ha]
    · rw [act_one_hom, Category.comp_id]

/-- A nonempty étale covering of a connected scheme has sections locally for the fpqc topology. -/
lemma hasLocalSections_toOver (X : FEt S) [Nonempty X.left] : HasLocalSections (toOver X) := fun s ↦ by
  have : Surjective (toOver X).hom := ⟨fun t ↦ by
    have := FEt.range_eq_univ X
    exact this.ge (Set.mem_univ t)⟩
  have h1 : Surjective ((toOver X).hom ∣_ (⊤ : S.Opens)) :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict (toOver X).hom ⊤).flip inferInstance
  exact ⟨⊤, _, (toOver X).hom ∣_ ⊤, ((toOver X).hom ⁻¹ᵁ ⊤).ι, trivial, inferInstance, h1, inferInstance,
    (morphismRestrict_ι _ _).symm⟩

lemma nonempty_left_of_isGalois (A : FEt S) [IsGalois A] : Nonempty A.left :=
  have := FEt.connectedSpace_of_isConnected A
  inferInstance

/-- X.1.2: a group of isotrivial multiplicative type over a connected scheme becomes diagonalizable over some Galois object. -/
theorem exists_isGalois_split {H : Grp (Over S)} (hH : IsIsotrivial H) :
    ∃ A : FEt S, IsGalois A ∧ splitOver (toOver A) H := by
  obtain ⟨T, f, _, _, _, hT⟩ := hH
  let X : FEt S := MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩
  have hne : Nonempty X.left := by
    obtain ⟨t⟩ := (inferInstance : Nonempty S)
    obtain ⟨y, -⟩ := f.surjective t
    exact ⟨y⟩
  let F := CategoryTheory.GaloisCategory.getFiberFunctor (FEt S)
  obtain ⟨x⟩ := (not_initial_iff_fiber_nonempty F X).mp fun h ↦ (FEt.isEmpty_left_of_isInitial h).false hne.some
  obtain ⟨A, g, a, hA, -⟩ := exists_hom_from_galois_of_fiber F X x
  exact ⟨A, hA, hT.of_comp g.left (Over.w (toOverMap g))⟩

end SGA.SGA3.ExposeX
