/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.ConstructibleSets
import SGA.SGA4.ExposeIX.ConstructibleSetsFunctoriality
import SGA.Foundations.Cohomology.SteinFactorization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubmersiveSections
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres

/-!
# SGA 4, Exposé XIV, 1.1 for sheaves of sets

Let `f : X ⟶ Y` be proper, with `Y` noetherian. If `F` is a constructible sheaf of sets on `X`, then `f_* F` is constructible
(`isConstructible_directImage`). SGA has any base `Y`, and `f` of finite presentation.

How it works.

* If `F` is constant and finite, use the Stein factorization `f = π ∘ g`, with `π` finite and the fibres of `g` geometrically
  connected. Then `g_* F` is constant (`directImageConstantIso`), and `π_*` of a constructible sheaf is constructible (IX 2.14 (i)).
* In general `F` embeds in a finite product `G` of direct images, by finite morphisms, of finite constant sheaves (IX 2.14 (ii)).
  The same is true for the amalgamated sum of two copies of `G` along `F`. So `F` is the kernel of two maps between such products.
  As `f_*` commutes with finite limits, we are in the first case.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXIV

attribute [local instance 10000] SGA.SGA4.ExposeIX.hasSheafify_smallEtale_type_succ

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Global sections of a direct image. -/
noncomputable def directImageCompΓIso : smallEtalePushforward f (Type (u + 1)) ⋙ Sheaf.Γ Y.smallEtaleTopology (Type (u + 1)) ≅
    Sheaf.Γ X.smallEtaleTopology (Type (u + 1)) :=
  Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology (Type (u + 1)) terminalIsTerminal) ≪≫
    (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology (Type (u + 1))
      (isTerminalSmallEtaleBaseChangeObj f terminalIsTerminal)).symm

/-- The inverse image of a constant sheaf is constant. -/
noncomputable def inverseImageConstantIso (E : Type (u + 1)) :
    (smallEtaleInverseImage.{u, 0} f).obj ((constantSheaf Y.smallEtaleTopology (Type (u + 1))).obj E) ≅
      (constantSheaf X.smallEtaleTopology (Type (u + 1))).obj E :=
  (((constantSheafΓAdj Y.smallEtaleTopology (Type (u + 1))).comp (smallEtaleInverseImageAdjunction.{u, 0} f)).leftAdjointUniq
    ((constantSheafΓAdj X.smallEtaleTopology (Type (u + 1))).ofNatIsoRight (directImageCompΓIso f).symm)).app E

/-- For a proper morphism with geometrically connected fibres, a sheaf of sets is the direct image of its inverse image. -/
theorem isIso_unit_of_geometricallyConnected [IsProper f] [Surjective f] [GeometricallyConnected f]
    (G : Sheaf Y.smallEtaleTopology (Type (u + 1))) : IsIso ((smallEtaleInverseImageAdjunction.{u, 0} f).unit.app G) := by
  have key (V : Y.Etale) : IsIso (((smallEtaleInverseImageAdjunction.{u, 0} f).unit.app G).hom.app (op V)) := by
    let a : (smallEtaleBaseChange f).obj V ⟶ (smallEtaleBaseChange f).obj V := 𝟙 _
    have ha : a.left ≫ pullback.fst V.hom f = pullback.fst V.hom f := Category.id_comp _
    have hsq := (IsPullback.of_hasPullback V.hom f).flip
    have hp : IsProper (pullback.fst V.hom f) := MorphismProperty.of_isPullback hsq inferInstance
    have hs : Surjective (pullback.fst V.hom f) := MorphismProperty.of_isPullback hsq inferInstance
    have hg : GeometricallyConnected (pullback.fst V.hom f) := MorphismProperty.of_isPullback hsq inferInstance
    have h₁ : IsIso (smallEtaleInverseImageSections.{u, 0} f G a) := by
      refine isIso_smallEtaleInverseImageSections.{u, 0} f G a ?_ ?_
      · rw [ha]
        intro X' Y' i₁ i₂ f' h
        have hp' : IsProper f' := MorphismProperty.of_isPullback h.flip hp
        have hs' : Surjective f' := MorphismProperty.of_isPullback h.flip hs
        exact f'.isClosedMap.isQuotientMap f'.continuous hs'.1
      · rw [ha]
        exact hg
    have h₂ : smallEtaleInverseImageSections.{u, 0} f G a =
        ((smallEtaleInverseImageAdjunction.{u, 0} f).unit.app G).hom.app (op V) := by
      refine Eq.trans ?_ (Category.comp_id _)
      exact congrArg (smallEtaleUnitApp f G V ≫ ·) (((smallEtaleInverseImage.{u, 0} f).obj G).obj.map_id _)
    rwa [h₂] at h₁
  have h₃ : IsIso ((smallEtaleInverseImageAdjunction.{u, 0} f).unit.app G).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun V ↦ key V.unop
  exact (isIso_iff_of_reflects_iso _ (sheafToPresheaf _ (Type (u + 1)))).1 h₃

/-- The direct image of a constant sheaf, by a proper surjective morphism with geometrically connected fibres, is constant. -/
noncomputable def directImageConstantIso [IsProper f] [Surjective f] [GeometricallyConnected f] (E : Type (u + 1)) :
    (smallEtalePushforward f (Type (u + 1))).obj ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj E) ≅
      (constantSheaf Y.smallEtaleTopology (Type (u + 1))).obj E :=
  have := isIso_unit_of_geometricallyConnected f ((constantSheaf Y.smallEtaleTopology (Type (u + 1))).obj E)
  (smallEtalePushforward f (Type (u + 1))).mapIso (inverseImageConstantIso f E).symm ≪≫
    (asIso ((smallEtaleInverseImageAdjunction.{u, 0} f).unit.app ((constantSheaf Y.smallEtaleTopology (Type (u + 1))).obj E))).symm

open SGA.SGA4.ExposeIX

/-- The constant sheaf with one element is the final sheaf. -/
noncomputable def isTerminalConstantPUnit (X : Scheme.{u}) :
    IsTerminal ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj PUnit) :=
  IsTerminal.isTerminalObj (presheafToSheaf X.smallEtaleTopology (Type (u + 1))) _
    (IsTerminal.ofUniqueHom (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl })
      fun _ _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

/-- A finite limit of constructible sheaves of sets is constructible, for any limit cone. -/
theorem isConstructible_of_isLimit {X : Scheme.{u}} {I : Type} [SmallCategory I] [FinCategory I]
    {D : I ⥤ Sheaf X.smallEtaleTopology (Type (u + 1))} (hD : ∀ i, IsConstructibleEtaleSetSheaf (D.obj i)) (c : Cone D)
    (hc : IsLimit c) : IsConstructibleEtaleSetSheaf c.pt :=
  isConstructibleEtaleSetSheaf_congr ((limit.isLimit D).conePointUniqueUpToIso hc) (isConstructibleEtaleSetSheaf_limit D hD)

/-- A finite colimit of constructible sheaves of sets is constructible, for any colimit cocone. -/
theorem isConstructible_of_isColimit {X : Scheme.{u}} {I : Type} [SmallCategory I] [FinCategory I]
    {D : I ⥤ Sheaf X.smallEtaleTopology (Type (u + 1))} (hD : ∀ i, IsConstructibleEtaleSetSheaf (D.obj i)) (c : Cocone D)
    (hc : IsColimit c) : IsConstructibleEtaleSetSheaf c.pt :=
  isConstructibleEtaleSetSheaf_congr ((colimit.isColimit D).coconePointUniqueUpToIso hc)
    (isConstructibleEtaleSetSheaf_colimit D hD)

/-- A constant sheaf of finite sets is constructible. -/
theorem isConstructible_constantSheaf (X : Scheme.{u}) (E : Type (u + 1)) [Finite E] :
    IsConstructibleEtaleSetSheaf ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj E) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E
  have h₁ : IsConstructibleEtaleSetSheaf ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj PUnit) :=
    isConstructible_of_isLimit (D := Functor.empty.{0} _) (fun i ↦ i.as.elim) _ (isTerminalConstantPUnit X)
  let D : Discrete (Fin n) ⥤ Type (u + 1) := Discrete.functor fun _ ↦ PUnit
  have h₂ := isConstructibleEtaleSetSheaf_colimit (D ⋙ constantSheaf X.smallEtaleTopology (Type (u + 1))) fun _ ↦ h₁
  let i : colimit D ≅ E := Types.coproductIso (fun _ : Fin n ↦ (PUnit : Type (u + 1))) ≪≫
    Equiv.toIso ((Equiv.sigmaPUnit (Fin n)).trans e.symm)
  have : (constantSheaf X.smallEtaleTopology (Type (u + 1))).IsLeftAdjoint :=
    (constantSheafΓAdj X.smallEtaleTopology (Type (u + 1))).isLeftAdjoint
  exact isConstructibleEtaleSetSheaf_congr ((preservesColimitIso (constantSheaf X.smallEtaleTopology (Type (u + 1))) D).symm ≪≫
    (constantSheaf X.smallEtaleTopology (Type (u + 1))).mapIso i) h₂

/-- The direct image of a constant sheaf of finite sets, by a proper morphism to a locally noetherian scheme, is constructible. -/
theorem isConstructible_directImage_constantSheaf [IsProper f] [IsLocallyNoetherian Y] (E : Type (u + 1)) [Finite E] :
    IsConstructibleEtaleSetSheaf
      ((smallEtalePushforward f (Type (u + 1))).obj ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj E)) := by
  have hfin : IsFinite f.fromNormalization := CohomologyAux.isFinite_fromNormalization f
  have hgc : GeometricallyConnected f.toNormalization :=
    Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper f
  have hp : IsProper f.toNormalization := Stacks.SteinFactorization.isProper_toNormalization f
  have hs : Surjective f.toNormalization := inferInstance
  have hlp : LocallyOfFinitePresentation f.fromNormalization := inferInstance
  have hfp : FinitePresentation f.fromNormalization := ⟨hlp, inferInstance, inferInstance⟩
  have h₁ := isConstructible_directImage_of_isFinite f.fromNormalization hfp _
    (isConstructible_constantSheaf f.normalization E)
  -- `f = π ∘ g` with `g` geometrically connected, so `f_* E = π_* g_* E = π_* E`
  have e : (smallEtalePushforward f (Type (u + 1))).obj ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj E) ≅
      (smallEtalePushforward f.fromNormalization (Type (u + 1))).obj
        ((smallEtalePushforward f.toNormalization (Type (u + 1))).obj
          ((constantSheaf X.smallEtaleTopology (Type (u + 1))).obj E)) :=
    eqToIso (by rw [f.toNormalization_fromNormalization]) ≪≫
      ((smallEtalePushforwardCompIso.{u, 0} f.toNormalization f.fromNormalization).app _).symm
  exact isConstructibleEtaleSetSheaf_congr
    (e ≪≫ (smallEtalePushforward f.fromNormalization (Type (u + 1))).mapIso (directImageConstantIso f.toNormalization E)).symm h₁

/-- A formal step. Let `R` be a functor that preserves finite limits. Suppose that every object of the class `A` embeds in a finite
product of objects of a class `S`, that `A` is stable under finite products of objects of `S` and under pushouts, that `R` carries
`S` to the class `B`, and that `B` is stable under finite limits. Then `R` carries `A` to `B`. -/
theorem of_embedding {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasFiniteProducts 𝒞] [HasPushouts 𝒞] [IsRegularMonoCategory 𝒞]
    (R : 𝒞 ⥤ 𝒟) [PreservesFiniteLimits R] (A S : 𝒞 → Prop) (B : 𝒟 → Prop)
    (hB : ∀ {I : Type} [SmallCategory I] [FinCategory I] {D : I ⥤ 𝒟}, (∀ i, B (D.obj i)) → ∀ (c : Cone D), IsLimit c → B c.pt)
    (hpush : ∀ {F P : 𝒞} (Φ : F ⟶ P), A F → A P → ∀ c : Cocone (span Φ Φ), IsColimit c → A c.pt)
    (hprod : ∀ (n : ℕ) (G : Fin n → 𝒞), (∀ k, S (G k)) → ∀ c : Cone (Discrete.functor G), IsLimit c → A c.pt) (hS : ∀ G, S G → B (R.obj G))
    (hemb : ∀ F, A F → ∃ (n : ℕ) (G : Fin n → 𝒞) (φ : ∀ k, F ⟶ G k), (∀ k, S (G k)) ∧
      ∀ (T : 𝒞) (a b : T ⟶ F), (∀ k, a ≫ φ k = b ≫ φ k) → a = b) (F : 𝒞) (hF : A F) : B (R.obj F) := by
  have hRprod (n : ℕ) (G : Fin n → 𝒞) (hG : ∀ k, S (G k)) : B (R.obj (∏ᶜ G)) :=
    hB (D := Discrete.functor G ⋙ R) (fun i ↦ hS _ (hG i.as)) _ (isLimitOfPreserves R (limit.isLimit (Discrete.functor G)))
  obtain ⟨n, G, φ, hG, hφ⟩ := hemb F hF
  let Φ : F ⟶ ∏ᶜ G := Pi.lift φ
  have hΦ : Mono Φ := ⟨fun a b h ↦ hφ _ a b fun k ↦ by
    have h₁ := congrArg (· ≫ Pi.π G k) h
    simpa [Φ] using h₁⟩
  obtain ⟨m, G', ψ, hG', hψ⟩ := hemb _ (hpush Φ hF (hprod n G hG _ (limit.isLimit (Discrete.functor G))) _ (colimit.isColimit (span Φ Φ)))
  let Ψ : pushout Φ Φ ⟶ ∏ᶜ G' := Pi.lift ψ
  have hΨ : Mono Ψ := ⟨fun a b h ↦ hψ _ a b fun k ↦ by
    have h₁ := congrArg (· ≫ Pi.π G' k) h
    simpa [Ψ] using h₁⟩
  obtain ⟨⟨r⟩⟩ := IsRegularMonoCategory.regularMonoOfMono Φ
  have w : Φ ≫ pushout.inl Φ Φ ≫ Ψ = Φ ≫ pushout.inr Φ Φ ≫ Ψ := by rw [pushout.condition_assoc]
  have hl : IsLimit (Fork.ofι Φ w) := by
    refine Fork.IsLimit.mk' _ fun s ↦ ?_
    have h₁ : s.ι ≫ pushout.inl Φ Φ = s.ι ≫ pushout.inr Φ Φ := by
      rw [← cancel_mono Ψ, Category.assoc, Category.assoc]
      exact s.condition
    have h₂ : s.ι ≫ r.left = s.ι ≫ r.right := by
      have h₃ := congrArg (· ≫ pushout.desc r.left r.right r.w) h₁
      simp only [Category.assoc, pushout.inl_desc, pushout.inr_desc] at h₃
      exact h₃
    obtain ⟨t, ht⟩ := Fork.IsLimit.lift' r.isLimit s.ι h₂
    exact ⟨t, ht, fun {x} hx ↦ (cancel_mono Φ).1 (hx.trans ht.symm)⟩
  refine hB (D := parallelPair (pushout.inl Φ Φ ≫ Ψ) (pushout.inr Φ Φ ≫ Ψ) ⋙ R) ?_ _ (isLimitOfPreserves R hl)
  rintro (_ | _)
  · exact hRprod n G hG
  · exact hRprod m G' hG'

section Instances

variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)

/-- Sheaves have finite products. (Stated for any values, so that Lean finds the instance in the right universe.) -/
theorem hasFiniteProducts_sheafAny [HasFiniteProducts D] : HasFiniteProducts (Sheaf J D) := inferInstance

/-- Sheaves have pushouts. -/
theorem hasPushouts_sheafAny [HasSheafify J D] [HasPushouts D] : HasPushouts (Sheaf J D) :=
  Sheaf.instHasColimitsOfShape

/-- Every monomorphism of sheaves is the kernel of two maps. -/
theorem isRegularMonoCategory_sheafAny [HasSheafify J D] [Adhesive D] [HasPullbacks D] [HasPushouts D] :
    IsRegularMonoCategory (Sheaf J D) :=
  have : Adhesive (Sheaf J D) := inferInstance
  inferInstance

end Instances

/-- XIV.1.1 for sheaves of sets: let `f : X ⟶ Y` be proper, with `Y` noetherian. The direct image of a constructible sheaf of sets is
constructible. -/
theorem isConstructible_directImage [IsProper f] [IsNoetherian Y] (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (hF : IsConstructibleEtaleSetSheaf F) : IsConstructibleEtaleSetSheaf ((smallEtalePushforward f (Type (u + 1))).obj F) := by
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hX' : IsNoetherian X := {}
  have : (smallEtalePushforward f (Type (u + 1))).IsRightAdjoint := (smallEtaleInverseImageAdjunction.{u, 0} f).isRightAdjoint
  have i₁ : HasFiniteProducts (Sheaf X.smallEtaleTopology (Type (u + 1))) := hasFiniteProducts_sheafAny (D := Type (u + 1)) _
  have i₂ : HasPushouts (Sheaf X.smallEtaleTopology (Type (u + 1))) := hasPushouts_sheafAny (D := Type (u + 1)) _
  have i₃ : IsRegularMonoCategory (Sheaf X.smallEtaleTopology (Type (u + 1))) := isRegularMonoCategory_sheafAny (D := Type (u + 1)) _
  refine @of_embedding _ _ _ _ i₁ i₂ i₃ (smallEtalePushforward f (Type (u + 1))) inferInstance (fun G ↦ IsConstructibleEtaleSetSheaf G)
    (fun G ↦ ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (_ : IsFinite p) (E : Type (u + 1)) (_ : Finite E),
      G = (smallEtalePushforward p (Type (u + 1))).obj ((constantSheaf Z.smallEtaleTopology (Type (u + 1))).obj E))
    (fun G ↦ IsConstructibleEtaleSetSheaf G) ?_ ?_ ?_ ?_ ?_ F hF
  · exact fun hD c hc ↦ isConstructible_of_isLimit hD c hc
  · intro G P Φ hG hP c hc
    refine isConstructible_of_isColimit ?_ c hc
    rintro (_ | _ | _)
    exacts [hG, hP, hP]
  · intro n G hG c hc
    refine isConstructible_of_isLimit (D := Discrete.functor G) (fun k ↦ ?_) c hc
    obtain ⟨Z, p, _, E, _, h⟩ := hG k.as
    change IsConstructibleEtaleSetSheaf (G k.as)
    rw [h]
    exact isConstructible_directImage_constantSheaf p E
  · rintro G ⟨Z, p, _, E, _, rfl⟩
    exact isConstructibleEtaleSetSheaf_congr ((smallEtalePushforwardCompIso.{u, 0} p f).app _).symm
      (isConstructible_directImage_constantSheaf (p ≫ f) E)
  · intro G hG
    obtain ⟨n, Z, p, hp, E, hE, φ, hφ⟩ := exists_mono_pi_directImage_constant G hG
    exact ⟨n, _, φ, fun k ↦ ⟨Z k, p k, hp k, E k, hE k, rfl⟩, hφ⟩

end SGA.SGA4.ExposeXIV
