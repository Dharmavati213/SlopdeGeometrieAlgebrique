/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Galois.FullSubcategory
import SGA.SGA1.ExposeV.ExactFunctors
import SGA.SGA1.ExposeIX.FundamentalGroupMap
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TameNearSheaf

/-!
# SGA 1, Exposé XIII, 2.1.3: the Galois category of tame coverings

Let `U = X - Y`, where `Y` is the support of a divisor with normal crossings relative to `S`. Suppose that `U` is connected.

* `tameCoverings`: the étale coverings of `U` which are tamely ramified relative to `S`, as a property of the objects of `FEt U`.
* `isGaloisSubcategory_tameCoverings`: they form a Galois subcategory. So mathlib gives the Galois category `C_t` and its fibre functor `Γ_t`.
* `surjective_toTameFundamentalGroup`, `ker_toTameFundamentalGroup`: the tame fundamental group `π₁^tame(U, a)`, the group of automorphisms of `Γ_t`, is the quotient of `π₁(U, a)` by `tameKernel`.

The main points are two: tameness passes to the target of a family of maps that cover it (`IsTameFEtAt.of_jointly_surjective`), and to the source of a monomorphism (`IsTameFEtAt.of_mono`).
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Epi

variable {C : Type u} [Category.{v} C] [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

include F in
/-- In a Galois category, the two maps `Y ⟶ Y ⨿ Y` are equal only on the initial object. -/
lemma nonempty_isInitial_of_comp_coprod {Z Y : C} (g : Z ⟶ Y) (h : g ≫ (coprod.inl : Y ⟶ Y ⨿ Y) = g ≫ coprod.inr) : Nonempty (IsInitial Z) := by
  rw [initial_iff_fiber_empty F]
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨z⟩ := hne
  have h₁ : IsColimit ((F ⋙ FintypeCat.incl).mapCocone (BinaryCofan.mk (coprod.inl : Y ⟶ Y ⨿ Y) coprod.inr)) := isColimitOfPreserves _ (coprodIsCoprod Y Y)
  have h₂ := (isColimitMapCoconeBinaryCofanEquiv (F ⋙ FintypeCat.incl) (coprod.inl : Y ⟶ Y ⨿ Y) coprod.inr) h₁
  obtain ⟨-, -, h₃⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨h₂⟩
  let y : F.obj (Y ⨿ Y) := F.map (g ≫ coprod.inl) z
  have hy₁ : y = F.map (coprod.inl : Y ⟶ Y ⨿ Y) (F.map g z) := by simp [y]
  have hy₂ : y = F.map (coprod.inr : Y ⟶ Y ⨿ Y) (F.map g z) := by simp [y, h]
  exact Set.disjoint_left.1 h₃.disjoint ⟨F.map g z, hy₁.symm⟩ ⟨F.map g z, hy₂.symm⟩

include F in
/-- A full subcategory of a Galois category has the same epimorphisms, if it is closed under subobjects and sums of two objects. -/
theorem preservesEpimorphisms_of_isClosedUnderSubobjects (P : ObjectProperty C) [P.IsClosedUnderSubobjects]
    (hP : ∀ X Y : C, P X → P Y → P (X ⨿ Y)) : P.ι.PreservesEpimorphisms where
  preserves {X Y} f hf := ⟨fun {Z} g h hgh ↦ by
    change f.hom ≫ g = f.hom ≫ h at hgh
    let e := equalizer.ι g h
    let l : X.obj ⟶ equalizer g h := equalizer.lift f.hom hgh
    have hl : l ≫ e = f.hom := equalizer.lift_ι _ _
    obtain ⟨W, u, ⟨hc⟩⟩ := monoInducesIsoOnDirectSummand e
    let B : P.FullSubcategory := ⟨Y.obj ⨿ Y.obj, hP _ _ Y.property Y.property⟩
    obtain ⟨a, ha₁, ha₂⟩ := BinaryCofan.IsColimit.desc' hc (e ≫ (coprod.inl : Y.obj ⟶ Y.obj ⨿ Y.obj)) (u ≫ coprod.inr)
    change e ≫ a = _ at ha₁
    change u ≫ a = _ at ha₂
    have h₁ : f ≫ (ObjectProperty.homMk a : Y ⟶ B) = f ≫ ObjectProperty.homMk (coprod.inl : Y.obj ⟶ Y.obj ⨿ Y.obj) := by
      refine ObjectProperty.hom_ext _ ?_
      change f.hom ≫ a = f.hom ≫ coprod.inl
      rw [← hl, Category.assoc, Category.assoc, ha₁]
    have h₂ : a = coprod.inl := congrArg (fun q ↦ q.hom) ((cancel_epi f).1 h₁)
    rw [h₂] at ha₂
    obtain ⟨hW⟩ := nonempty_isInitial_of_comp_coprod F u ha₂
    refine BinaryCofan.IsColimit.hom_ext hc ?_ (hW.hom_ext _ _)
    exact equalizer.condition g h⟩

end Epi

section Tame

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- If tame coverings `V i` of `U` together cover the covering `W`, then `W` is tame. -/
theorem IsTameFEtAt.of_jointly_surjective
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {ι : Type*} {V : ι → FEt (U : Scheme.{u})} {W : FEt (U : Scheme.{u})} (φ : ∀ i, V i ⟶ W) (hφ : ∀ w : W.left, ∃ i, w ∈ Set.range (φ i).left)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S} (hV : ∀ i, IsTameFEtAt p Y (V i) Ω s) : IsTameFEtAt p Y W Ω s := by
  simp only [isTameFEtAt_iff] at hV ⊢
  intro y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  let D := (pullback p s).presheaf.stalk y
  obtain ⟨L, _, _, _, b, hb⟩ := exists_etale_isPullback_fEt W K κ
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have hst : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, fun m hm ↦ ?_, b, hb⟩
  -- a covering `V i` over the point `m`
  let z : Spec (.of L) := ⟨m, hm.isPrime⟩
  obtain ⟨i, v, hv⟩ := hφ (b z)
  obtain ⟨M, _, _, _, _, _, hM, a, ha⟩ := hV i y hy K κ hκ
  have hφw : (φ i).left ≫ W.hom = (V i).hom := MorphismProperty.Over.w (φ i)
  let c : Spec (.of M) ⟶ Spec (.of L) := hb.lift (a ≫ (φ i).left) (Spec.map (CommRingCat.ofHom (algebraMap K M))) (by
    rw [Category.assoc, hφw, ha.w])
  have hc₁ : c ≫ b = a ≫ (φ i).left := hb.lift_fst _ _ _
  have hc₂ : c ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map (CommRingCat.ofHom (algebraMap K M)) := hb.lift_snd _ _ _
  have hcsq : IsPullback a c (φ i).left b := IsPullback.of_bot (by rw [hc₂, hφw]; exact ha) hc₁.symm hb
  obtain ⟨z', -, hz'⟩ := Scheme.exists_preimage_of_isPullback hcsq v z hv
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of L ⟶ CommRingCat.of M, Spec.map ψ = c := ⟨Spec.preimage c, Spec.map_preimage _⟩
  have hψ' : CommRingCat.ofHom (algebraMap K L) ≫ ψ = CommRingCat.ofHom (algebraMap K M) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hc₂]
  let θ : L →ₐ[K] M := { ψ.hom with commutes' := fun x ↦ congr($hψ' x) }
  have hfin : Module.Finite K M := Algebra.FormallyUnramified.finite_of_free K M
  have hart : IsArtinianRing M := IsArtinianRing.of_finite K M
  let n : Ideal M := PrimeSpectrum.asIdeal z'
  have hnp : n.IsPrime := PrimeSpectrum.isPrime z'
  have hn : n.IsMaximal := inferInstance
  have hmn : m = n.comap θ := by
    have h₃ : Spec.map ψ z' = z := by rw [hψ]; exact hz'
    exact (congrArg PrimeSpectrum.asIdeal h₃).symm
  let := Ideal.Quotient.field m
  let := Ideal.Quotient.field n
  have : Module.Finite K (M ⧸ n) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K n).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable K (M ⧸ n) := (Algebra.FormallyUnramified.iff_isSeparable K (M ⧸ n)).1 inferInstance
  exact IsTameExtension.of_algHom D (Ideal.quotientMapₐ n θ hmn.le) (hM n hn)

/-- If `V ⟶ W` is a monomorphism of étale coverings of `U` and `W` is tame, so is `V`. -/
theorem IsTameFEtAt.of_mono
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {V W : FEt (U : Scheme.{u})} (φ : V ⟶ W) [Mono φ] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S} (hW : IsTameFEtAt p Y W Ω s) :
    IsTameFEtAt p Y V Ω s := by
  simp only [isTameFEtAt_iff] at hW ⊢
  intro y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  let D := (pullback p s).presheaf.stalk y
  obtain ⟨M, _, _, _, _, _, hM, b, hb⟩ := hW y hy K κ hκ
  obtain ⟨L, _, _, _, a, ha⟩ := exists_etale_isPullback_fEt V K κ
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have hst : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  -- the map of schemes is a closed immersion
  have hφw : φ.left ≫ W.hom = V.hom := MorphismProperty.Over.w φ
  have hmono : Mono φ.left := inferInstanceAs (Mono ((MorphismProperty.Over.forget _ ⊤ (U : Scheme.{u}) ⋙ Over.forget (U : Scheme.{u})).map φ))
  have hfin : IsFinite φ.left := by
    have h₁ : IsFinite (φ.left ≫ W.hom) := by rw [hφw]; exact V.prop.1
    have h₂ : IsFinite W.hom := W.prop.1
    exact IsFinite.of_comp φ.left W.hom
  have hcl : IsClosedImmersion φ.left := (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨hfin, hmono⟩
  let c : Spec (.of L) ⟶ Spec (.of M) := hb.lift (a ≫ φ.left) (Spec.map (CommRingCat.ofHom (algebraMap K L))) (by
    rw [Category.assoc, hφw, ha.w])
  have hc₁ : c ≫ b = a ≫ φ.left := hb.lift_fst _ _ _
  have hc₂ : c ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) = Spec.map (CommRingCat.ofHom (algebraMap K L)) := hb.lift_snd _ _ _
  have hcsq : IsPullback a c φ.left b := IsPullback.of_bot (by rw [hc₂, hφw]; exact ha) hc₁.symm hb
  have hcc : IsClosedImmersion c := MorphismProperty.of_isPullback hcsq hcl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of M ⟶ CommRingCat.of L, Spec.map ψ = c := ⟨Spec.preimage c, Spec.map_preimage _⟩
  have hψ' : CommRingCat.ofHom (algebraMap K M) ≫ ψ = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hc₂]
  let θ : M →ₐ[K] L := { ψ.hom with commutes' := fun x ↦ congr($hψ' x) }
  have hθ : Function.Surjective θ := fun l ↦ by
    have hcc' : IsClosedImmersion (Spec.map ψ) := by rwa [hψ]
    obtain ⟨x, hx⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map ψ)).2 ((Scheme.ΓSpecIso (.of L)).inv l)
    refine ⟨(Scheme.ΓSpecIso (.of M)).hom x, ?_⟩
    have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality ψ) x
    refine (show _ = _ from h₁.symm).trans ?_
    change (Scheme.ΓSpecIso (.of L)).hom ((Spec.map ψ).appTop x) = l
    rw [hx]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).inv_hom_id l
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, IsTameAlgebra.of_surjective θ hθ hM, a, ha⟩

/-- The trivial covering is tame. -/
theorem isTameFEtAt_idCovering {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S} : IsTameFEtAt p Y (idCovering (U : Scheme.{u})) Ω s := by
  simp only [isTameFEtAt_iff]
  intro y hy K _ _ _ κ hκ
  let D := (pullback p s).presheaf.stalk y
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun m hm ↦ ?_, κ, ?_⟩
  · let := Ideal.Quotient.field m
    have hbot : m = ⊥ := (Ideal.eq_bot_or_top m).resolve_right hm.ne_top
    let e : (K ⧸ m) ≃ₐ[K] K := (Ideal.quotientEquivAlgOfEq K hbot).trans (AlgEquiv.quotientBot K K)
    have : IsGalois K (K ⧸ m) := IsGalois.of_algEquiv e.symm
    exact isTameExtension_of_isGalois D (K ⧸ m) (by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.dvd_one]
      exact CharP.ringChar_ne_one)
  · have h₁ : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := Spec.map_id _
    have h₂ : IsIso (idCovering (U : Scheme.{u})).hom := inferInstanceAs (IsIso (𝟙 (U : Scheme.{u})))
    rw [h₁]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]; exact Category.comp_id κ⟩

variable (p Y U) in
/-- The property of the étale coverings of `U` to be tamely ramified relative to `S`. The full subcategory is SGA's `C_t((U, X)/S)`. -/
def tameCoverings : ObjectProperty (FEt (U : Scheme.{u})) := fun V ↦ IsTamelyRamifiedCovering p Y U (fEtToEtale V)

/-- The points of a sum of étale coverings come from the terms. -/
lemma exists_mem_range_of_isColimit_discrete {T : Scheme.{u}} [ConnectedSpace T] {ι : Type} [Finite ι] {D : Discrete ι ⥤ FEt T} {c : Cocone D} (hc : IsColimit c)
    (w : c.pt.left) : ∃ j, w ∈ Set.range (c.ι.app j).left := by
  have := Fintype.ofFinite ι
  let ξ := geometricPointAt c.pt.left w
  let s := ξ ≫ c.pt.hom
  let x : (FEt.fiber _ s).obj c.pt := ExposeIX.fiberMk c.pt ξ rfl
  obtain ⟨j, y, hy⟩ := FintypeCat.jointly_surjective (D ⋙ FEt.fiber _ s) _ (isColimitOfPreserves (FEt.fiber _ s) hc) x
  have h₁ : FEt.fiberPoint _ y ≫ (c.ι.app j).left = ξ := by
    rw [← FEt.fiberPoint_map]
    exact (congrArg (FEt.fiberPoint _) hy).trans (ExposeIX.fiberPoint_fiberMk c.pt ξ rfl)
  refine ⟨j, FEt.fiberPoint _ y (IsLocalRing.closedPoint _), ?_⟩
  rw [← Scheme.Hom.comp_apply, h₁]
  exact imagePoint_geometricPointAt w

variable (hY : IsNormalCrossingsSupport p Y)

include hY in
/-- **XIII 2.1.3**: the tame coverings of a connected `U` form a Galois subcategory of the category of étale coverings. So `C_t` satisfies the axioms (G 1)–(G 3), and with the
fibre functor `Γ_t` the axioms (G 4)–(G 6): see `galoisCategory_tameCoverings`. -/
theorem isGaloisSubcategory_tameCoverings [ConnectedSpace (U : Scheme.{u})] : (tameCoverings p Y U).IsGaloisSubcategory := by
  let P := tameCoverings p Y U
  have hdvr := fun (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)) (hy : IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y) ↦
    normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2
  have hsub : P.IsClosedUnderSubobjects := ⟨fun f _ h Ω _ _ s ↦ IsTameFEtAt.of_mono hdvr f (h Ω s)⟩
  have hprod {V W : FEt (U : Scheme.{u})} (hV : P V) (hW : P W) : P (fEtProd V W) := fun Ω _ _ s ↦ IsTameFEtAt.prod hdvr (hV Ω s) (hW Ω s)
  have hdisc (ι : Type) [Finite ι] : P.IsClosedUnderColimitsOfShape (Discrete ι) := ⟨fun W ⟨h⟩ Ω _ _ s ↦
    IsTameFEtAt.of_jointly_surjective hdvr (fun j ↦ h.ι.app j) (fun w ↦ exists_mem_range_of_isColimit_discrete h.isColimit w) fun j ↦ h.prop_diag_obj j Ω s⟩
  obtain ⟨u₀⟩ : Nonempty (U : Scheme.{u}) := inferInstance
  have hepi : P.ι.PreservesEpimorphisms := preservesEpimorphisms_of_isClosedUnderSubobjects (FEt.fiber _ (geometricPointAt (U : Scheme.{u}) u₀)) P
    fun V W hV hW ↦ P.prop_colimit _ fun j ↦ by
      rcases j with ⟨_ | _⟩
      · exact hV
      · exact hW
  refine
    { isClosedUnderLimitsOfShape_discrete_pEmpty := ⟨fun W ⟨h⟩ ↦ ?_⟩
      isClosedUnderLimitsOfShape_walkingCospan := ⟨fun W ⟨h⟩ ↦ ?_⟩
      isClosedUnderColimitsOfShape_discrete := hdisc
      isClosedUnderColimitsOfShape_singleObj := fun G _ _ ↦ ⟨fun W ⟨h⟩ Ω _ _ s ↦ ?_⟩
      isClosedUnderSubobjects := hsub
      preservesEpimorphisms := hepi }
  · -- the final object is a subobject of `U`
    let f : W ⟶ idCovering (U : Scheme.{u}) := MorphismProperty.Over.homMk W.hom (Category.comp_id _)
    have : Mono f := ⟨fun a b _ ↦ h.isLimit.hom_ext fun j ↦ j.as.elim⟩
    exact P.prop_of_mono f fun Ω _ _ s ↦ isTameFEtAt_idCovering
  · -- a fibre product is a subobject of a product
    let a : W ⟶ h.diag.obj WalkingCospan.left := h.π.app WalkingCospan.left
    let b : W ⟶ h.diag.obj WalkingCospan.right := h.π.app WalkingCospan.right
    let f : W ⟶ fEtProd (h.diag.obj WalkingCospan.left) (h.diag.obj WalkingCospan.right) :=
      MorphismProperty.Over.homMk (pullback.lift a.left b.left ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)) (by
        change pullback.lift a.left b.left _ ≫ pullback.fst _ _ ≫ (h.diag.obj WalkingCospan.left).hom = _
        rw [pullback.lift_fst_assoc]
        exact MorphismProperty.Over.w a)
    have hf₁ : f ≫ fEtFst _ _ = a := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
    have hf₂ : f ≫ fEtSnd _ _ = b := MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
    have : Mono f := ⟨fun {Z} g₁ g₂ hg ↦ by
      have e₁ : g₁ ≫ a = g₂ ≫ a := by rw [← hf₁, reassoc_of% hg]
      have e₂ : g₁ ≫ b = g₂ ≫ b := by rw [← hf₂, reassoc_of% hg]
      refine h.isLimit.hom_ext fun j ↦ ?_
      have e₃ : h.π.app WalkingCospan.one = a ≫ h.diag.map WalkingCospan.Hom.inl := by
        exact (Category.id_comp _).symm.trans (h.π.naturality WalkingCospan.Hom.inl)
      rcases j with _ | _ | _
      · change g₁ ≫ h.π.app WalkingCospan.one = g₂ ≫ h.π.app WalkingCospan.one
        rw [e₃, reassoc_of% e₁]
      · exact e₁
      · exact e₂⟩
    exact P.prop_of_mono f (hprod (h.prop_diag_obj _) (h.prop_diag_obj _))
  · -- a quotient by a finite group
    let q : h.diag.obj (SingleObj.star G) ⟶ W := h.ι.app (SingleObj.star G)
    have : Epi q := ⟨fun a b hab ↦ h.isColimit.hom_ext fun j ↦ hab⟩
    have hq : Surjective q.left := FEt.surjective_of_epi q
    exact IsTameFEtAt.of_jointly_surjective hdvr (fun _ : Unit ↦ q) (fun w ↦ ⟨(), hq.surj w⟩) fun _ ↦ h.prop_diag_obj _ Ω s

include hY in
/-- **XIII 2.1.3**: the category `C_t((U, X)/S)` of tame coverings of a connected `U` is a Galois category. -/
theorem galoisCategory_tameCoverings [ConnectedSpace (U : Scheme.{u})] : GaloisCategory (tameCoverings p Y U).FullSubcategory := by
  have := isGaloisSubcategory_tameCoverings (U := U) hY
  infer_instance

section Group

variable [ConnectedSpace (U : Scheme.{u})] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ U)

variable (p Y U) in
/-- **XIII 2.1.3**: the fibre functor `Γ_t`, which sends a tame covering to its geometric points over `a`. -/
noncomputable abbrev tameFiber : (tameCoverings p Y U).FullSubcategory ⥤ FintypeCat.{u} := (tameCoverings p Y U).ι ⋙ FEt.fiber Ω a

include hY in
/-- **XIII 2.1.3**: `Γ_t` is a fibre functor, that is, (G 4)–(G 6) hold. -/
theorem fiberFunctor_tameFiber : haveI := isGaloisSubcategory_tameCoverings (U := U) hY
    FiberFunctor (tameFiber p Y U a) := by
  have := isGaloisSubcategory_tameCoverings (U := U) hY
  infer_instance

variable (p Y U) in
/-- **XIII 2.1.3**: the map from `π₁(U, a)` to the tame fundamental group `π₁^tame(U, a) = Aut Γ_t`. -/
noncomputable def toTameFundamentalGroup : etaleFundamentalGroup Ω a →* Aut (tameFiber p Y U a) := autWhiskerLeft (tameCoverings p Y U).ι (FEt.fiber Ω a)

include hY in
/-- **XIII 2.1.3**: the tame fundamental group is a quotient of `π₁(U, a)`. -/
theorem surjective_toTameFundamentalGroup : Function.Surjective (toTameFundamentalGroup p Y U a) := by
  have := isGaloisSubcategory_tameCoverings (U := U) hY
  have h : ((tameCoverings p Y U).ι.Full ∧ (tameCoverings p Y U).ι.Faithful) ↔ Function.Surjective (autWhiskerLeft (tameCoverings p Y U).ι (FEt.fiber Ω a)) :=
    (surjective_autWhiskerLeft_tfae (tameCoverings p Y U).ι (FEt.fiber Ω a)).out 3 1
  exact h.1 ⟨inferInstance, inferInstance⟩

omit [ConnectedSpace (U : Scheme.{u})] in
/-- **XIII 2.1.3**: the kernel of `π₁(U, a) ⟶ π₁^tame(U, a)` is `tameKernel`. (This holds for the notation `Y = X - U`.) -/
theorem ker_toTameFundamentalGroup : (toTameFundamentalGroup p ((U : Set X)ᶜ) U a).ker = tameKernel p U a := by
  ext σ
  simp only [MonoidHom.mem_ker, tameKernel, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  constructor
  · intro h E hE x
    have h₁ := congrArg (fun τ : Aut (tameFiber p ((U : Set X)ᶜ) U a) ↦ τ.hom.app ⟨E, hE⟩ x) h
    exact h₁
  · intro h
    refine Iso.ext (NatTrans.ext (funext fun E ↦ ?_))
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact h E.obj E.property x

end Group

end Tame

end SGA.SGA1.ExposeXIII
