/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.CommSq
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import SGA.SGA4.ExposeV.AcyclicSheaves

/-!
# SGA 4 V 4.1, 4.6, 4.7, 4.9, 5.2: flasque sheaves

`(C, J)` is a small site, and `E` is the topos of sheaves of sets on it. Sheaves of coefficients are
sheaves of abelian groups. For a sheaf of sets `K`, `ℤ[K]` is the free abelian sheaf on `K`, and
`H^q(K, F) = Ext^q(ℤ[K], F)` (2.1.2); this is Stacks' `cohomologyOverSheaf`.

* 4.1, 4.6: `S`-acyclic sheaves; flasque sheaves are `S`-acyclic for every `S`.
* 4.7: sections of a flasque sheaf extend from a subobject.
* 4.9 (1), (2): direct images of flasque (`S`-acyclic) sheaves.
* 5.2: such sheaves are acyclic for the direct image.
-/

universe w w₁ w₂

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- Let `X₁ → X₂` be a monomorphism in an abelian category, and `X₄` the gluing of two copies of
`X₂` along `X₁`. If `Ext¹(X₄, F) = 0`, every map `X₁ → F` extends to `X₂`. -/
theorem exists_extension_of_isPushout {A : Type*} [Category* A] [Abelian A] [HasExt.{w₂} A]
    {X₁ X₂ X₄ F : A} {f : X₁ ⟶ X₂} {inl inr : X₂ ⟶ X₄} (h : IsPushout f f inl inr) [Mono f]
    (hF : Subsingleton (Ext.{w₂} X₄ F 1)) (s : X₁ ⟶ F) : ∃ t : X₂ ⟶ F, f ≫ t = s := by
  have hfst : h.shortComplex.f ≫ (biprod.fst : X₂ ⊞ X₂ ⟶ X₂) = f := biprod.lift_fst _ _
  have hmono : Mono h.shortComplex.f := by
    have : Mono (h.shortComplex.f ≫ (biprod.fst : X₂ ⊞ X₂ ⟶ X₂)) := hfst.symm ▸ ‹Mono f›
    exact mono_of_mono _ (biprod.fst : X₂ ⊞ X₂ ⟶ X₂)
  have hS : h.shortComplex.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ h.isColimitCokernelCofork
      mono_f := hmono
      epi_g := h.epi_shortComplex_g }
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS F (Ext.mk₀ s) (n₁ := 1) rfl
    (hF.elim _ _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  rw [Ext.mk₀_comp_mk₀] at hb
  change X₂ ⊞ X₂ ⟶ F at b
  have hb' : (biprod.lift f (-f) : X₁ ⟶ X₂ ⊞ X₂) ≫ b = s := (Ext.mk₀_bijective _ _).1 hb
  refine ⟨biprod.inl ≫ b - biprod.inr ≫ b, ?_⟩
  rw [← hb', biprod.lift_eq, Preadditive.comp_sub, Preadditive.add_comp, Category.assoc,
    Category.assoc, Preadditive.neg_comp, sub_eq_add_neg]

/-- The functor `K ↦ ℤ[K]` from sheaves of sets to sheaves of abelian groups. -/
noncomputable abbrev freeSheaf : Sheaf J (Type w) ⥤ Sheaf J AddCommGrpCat.{w} :=
  Sheaf.composeAndSheafify J AddCommGrpCat.free.{w}

/-- `K ↦ ℤ[K]` is left adjoint to the functor that forgets the group structure. -/
noncomputable abbrev freeSheafAdj :
    freeSheaf J ⊣ sheafCompose J (forget AddCommGrpCat.{w}) :=
  Sheaf.adjunction J AddCommGrpCat.adj.{w}

instance : (sheafCompose J (forget AddCommGrpCat.{w})).Faithful where
  map_injective {F G} a b h := by
    ext X x
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (sheafToPresheaf J (Type w)).map h) X) x

/-- If `S` is a generating class of sheaves of sets, then the sheaves `ℤ[K]`, `K ∈ S`, generate the
abelian sheaves. -/
theorem freeSheaf_isSeparating {S : ObjectProperty (Sheaf J (Type w))} (hS : S.IsSeparating) :
    (S.map (freeSheaf J)).IsSeparating :=
  isSeparating_map_of_adjunction (freeSheafAdj J) hS

instance mono_freeSheaf_map {K K' : Sheaf J (Type w)} (f : K ⟶ K') [Mono f] :
    Mono ((freeSheaf J).map f) := by
  have : Mono f.hom := inferInstanceAs (Mono ((sheafToPresheaf J _).map f))
  exact inferInstanceAs (Mono ((presheafToSheaf J AddCommGrpCat.{w}).map
    (Functor.whiskerRight f.hom AddCommGrpCat.free.{w})))

variable [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})]

/-- V.4.1: let `S` be a class of sheaves of sets. An abelian sheaf `F` is `S`-acyclic if `H^q(K, F)
= 0` for all `K` in `S` and `q ≥ 1`. (SGA asks that `S` is a topologically generating family.) -/
def IsAcyclicOn (S : ObjectProperty (Sheaf J (Type w))) (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  ∀ K : Sheaf J (Type w), S K → ∀ q : ℕ, 1 ≤ q → Subsingleton (cohomologyOverSheaf.{w₂} J K F q)

/-- V.4.1: flasque means `S`-acyclic for the class `S` of all objects. -/
theorem isTotallyAcyclic_iff_isAcyclicOn (F : Sheaf J AddCommGrpCat.{w}) :
    IsTotallyAcyclic.{w₂} J F ↔ IsAcyclicOn.{w, w₂} J ⊤ F :=
  ⟨fun h K _ q hq ↦ h K q hq, fun h K q hq ↦ h K trivial q hq⟩

/-- V.4.6: flasque sheaves are `S`-acyclic. -/
theorem isAcyclicOn_of_isTotallyAcyclic {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsTotallyAcyclic.{w₂} J F) (S : ObjectProperty (Sheaf J (Type w))) :
    IsAcyclicOn.{w, w₂} J S F :=
  fun K _ q hq ↦ hF K q hq

/-- V.4.6: injective sheaves are flasque. -/
theorem isTotallyAcyclic_of_injective (F : Sheaf J AddCommGrpCat.{w}) [Injective F] :
    IsTotallyAcyclic.{w₂} J F := fun K q hq ↦ by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
  exact Ext.subsingleton_of_injective _ _ _

/-- V.4.7: let `F` be a flasque sheaf and `i : Y → X` a subobject. Every section of `F` over `Y`
extends to `X`. Sections over `K` are written as maps `ℤ[K] → F`. The proof is SGA's: glue two
copies of `X` along `Y`. -/
theorem exists_extension_of_isTotallyAcyclic {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsTotallyAcyclic.{w₂} J F) {X Y : Sheaf J (Type w)} (i : Y ⟶ X) [Mono i]
    (s : (freeSheaf J).obj Y ⟶ F) : ∃ t : (freeSheaf J).obj X ⟶ F, (freeSheaf J).map i ≫ t = s := by
  have : PreservesColimitsOfSize.{0, 0} (freeSheaf J) :=
    (freeSheafAdj J).leftAdjoint_preservesColimits
  have hsq : IsPushout ((freeSheaf J).map i) ((freeSheaf J).map i)
      ((freeSheaf J).map (pushout.inl i i)) ((freeSheaf J).map (pushout.inr i i)) :=
    (IsPushout.of_hasPushout i i).map (freeSheaf J)
  exact exists_extension_of_isPushout hsq (hF (pushout i i) 1 le_rfl) s

/-! ### Direct images -/

section DirectImage

variable {J} {D : Type w} [SmallCategory D] (K : GrothendieckTopology D) (u : D ⥤ C)
  [u.IsContinuous K J]

/-- The free abelian sheaf commutes with inverse images: `u^* ℤ[T] = ℤ[u^* T]`. Both sides are left
adjoint to the same functor. -/
noncomputable def freeSheafCompPullbackIso :
    freeSheaf K ⋙ u.sheafPullback AddCommGrpCat.{w} K J ≅
      u.sheafPullback (Type w) K J ⋙ freeSheaf J :=
  Adjunction.leftAdjointUniq
    ((freeSheafAdj K).comp (u.sheafAdjunctionContinuous AddCommGrpCat.{w} K J))
    (((u.sheafAdjunctionContinuous (Type w) K J).comp (freeSheafAdj J)).ofNatIsoRight
      (NatIso.ofComponents (fun F ↦ Iso.refl _)))

variable {K} {S : ObjectProperty (Sheaf J (Type w))} {S' : ObjectProperty (Sheaf K (Type w))}
  (hu : ∀ T, S' T → S ((u.sheafPullback (Type w) K J).obj T))

include hu in
/-- If `u^*` sends `S'` into `S`, an `S`-acyclic sheaf is acyclic for the inverse images of the
sheaves `ℤ[T]`, `T ∈ S'`. -/
theorem IsAcyclicOn.isAcyclicFor {F : Sheaf J AddCommGrpCat.{w}} (hF : IsAcyclicOn.{w, w₂} J S F) :
    Adjunction.IsAcyclicFor.{w₂} (u.sheafPullback AddCommGrpCat.{w} K J)
      (S'.map (freeSheaf K)) F := by
  rintro G ⟨T, hT, ⟨e⟩⟩ q hq
  let e' : (freeSheaf J).obj ((u.sheafPullback (Type w) K J).obj T) ≅
      (u.sheafPullback AddCommGrpCat.{w} K J).obj G :=
    ((freeSheafCompPullbackIso K u).app T).symm ≪≫ (u.sheafPullback AddCommGrpCat.{w} K J).mapIso e
  have hsub : Subsingleton
      (Ext.{w₂} ((freeSheaf J).obj ((u.sheafPullback (Type w) K J).obj T)) F q) :=
    hF _ (hu T hT) q hq
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h₁ : x = (Ext.mk₀ e'.inv).comp ((Ext.mk₀ e'.hom).comp x (zero_add q)) (zero_add q) := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e'.inv_hom_id, Ext.mk₀_id_comp]
  rw [h₁, hsub.elim ((Ext.mk₀ e'.hom).comp x (zero_add q)) 0, Ext.comp_zero]

variable [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} K J)]
  [HasExt.{w₁} (Sheaf K AddCommGrpCat.{w})]

include hu in
/-- V.4.9 (2), for abelian sheaves and a continuous functor `u` between small sites whose inverse
image is exact (a morphism of sites). Let `S'` be a generating class with `u^*(S') ⊂ S`. If `F` is
`S`-acyclic then `u_* F` is `S'`-acyclic. -/
theorem IsAcyclicOn.pushforward (hS' : S'.IsSeparating) {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsAcyclicOn.{w, w₂} J S F) :
    IsAcyclicOn.{w, w₁} K S' ((u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).obj F) := by
  intro T hT q hq
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{w} K J
  have : PreservesColimitsOfSize.{0, 0} (u.sheafPullback AddCommGrpCat.{w} K J) :=
    adj.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (u.sheafPullback AddCommGrpCat.{w} K J) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesBinaryBiproducts (u.sheafPullback AddCommGrpCat.{w} K J) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (u.sheafPullback AddCommGrpCat.{w} K J).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  have hacy := hF.isAcyclicFor u hu
  have hb := adj.extMap_bijective (freeSheaf_isSeparating K hS') hacy ((freeSheaf K).obj T) q
  have := hacy (S'.prop_map_obj (freeSheaf K) hT) q hq
  exact hb.1.subsingleton

/-- V.4.9 (1), for abelian sheaves and a continuous functor `u` between small sites whose inverse
image is exact: the direct image of a flasque sheaf is flasque. -/
theorem isTotallyAcyclic_pushforward {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsTotallyAcyclic.{w₂} J F) :
    IsTotallyAcyclic.{w₁} K ((u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).obj F) := by
  rw [isTotallyAcyclic_iff_isAcyclicOn] at hF ⊢
  refine hF.pushforward u (fun _ _ ↦ trivial) ?_
  intro X Y a b hab
  simpa using hab X trivial (𝟙 X)

include hu in
omit [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} K J)]
  [HasExt.{w₁} (Sheaf K AddCommGrpCat.{w})] in
/-- V.5.2, for abelian sheaves and a continuous functor between small sites: let `S'` be a
generating class of the target. A sheaf `F` with `H^q(u^* T, F) = 0` for `T ∈ S'` and `q ≥ 1` is
acyclic for `u_*`. -/
theorem IsAcyclicOn.isZero_rightDerived (hS' : S'.IsSeparating) {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsAcyclicOn.{w, w₂} J S F) (q : ℕ)
    [(u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).Additive] :
    IsZero (((u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).rightDerived (q + 1)).obj F) :=
  (u.sheafAdjunctionContinuous AddCommGrpCat.{w} K J).isZero_rightDerived
    (freeSheaf_isSeparating K hS') (hF.isAcyclicFor u hu) q

end DirectImage

end SGA.SGA4.ExposeV
