/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelTame
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGeneric

/-!
# SGA 1, Exposé XIII, 5.5: the hypothesis at a maximal point, over any base

XIII 5.5 assumes that `V₁` is tamely ramified on the geometric fibres `X₁ ×_S Spec K` over the maximal
points of `S`. Let `O = 𝒪^{sh}_{S,s̄}` and `O → K`. The fibre product over `S` is not `Spec (A ⊗_O K)`, but
`Spec (A ⊗_O K)` is a closed subscheme of it with the same local rings: `Spec O ⟶ S` is weakly étale, so
its diagonal is a flat immersion (`isIso_stalkMap_of_flat_of_surjectiveOnStalks`).

* `exists_isTameAtLocalRing_of_isTamelyRamifiedSheafAt`: if `V₁` comes from a covering `V₀` of an open
  subset of `Spec B₀`, then `Γ(V₀)` is tamely ramified over the local rings of `A ⊗_O K` at the primes
  which are minimal over `∏ aᵢ`.
* `isMaximalPointOf_of_flat`: a minimal prime of `O` gives a maximal point of `S`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Flat

/-- A flat morphism which is surjective on local rings is bijective on local rings. -/
lemma isIso_stalkMap_of_flat_of_surjectiveOnStalks {X Z : Scheme.{u}} (f : X ⟶ Z) [Flat f]
    [SurjectiveOnStalks f] (x : X) : IsIso (f.stalkMap x) := by
  let _ : Algebra (Z.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have h₁ : Module.Flat (Z.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have h₂ : IsLocalHom (algebraMap (Z.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have h₃ : Module.FaithfullyFlat (Z.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x) :=
    FaithfulSMul.algebraMap_injective (Z.presheaf.stalk (f x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective (f.stalkMap x)).mpr ⟨hinj, f.stalkMap_surjective x⟩

/-- A flat morphism sends points without strict generization to points without strict generization. -/
lemma isMaximalPointOf_of_flat {X S : Scheme.{u}} (m : X ⟶ S) [Flat m] {x : X}
    (hx : IsMaximalPointOf Set.univ x) : IsMaximalPointOf Set.univ (m x) := by
  refine ⟨trivial, fun z _ hz ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := Flat.generalizingMap m hz
  rw [hx.2 x' trivial hx']

instance flat_mapDesc {X Y S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (i : S ⟶ T) [WeaklyEtale i] :
    Flat (pullback.mapDesc f g i) :=
  MorphismProperty.of_isPullback (P := @Flat) (pullback_map_diagonal_isPullback f g i) inferInstance

end Flat

section Fibre

variable {O A K : Type u} [CommRing O] [CommRing A] [Field K] [IsAlgClosed K] [Algebra O A]
  [Algebra O K] {S : Scheme.{u}} (m : Spec (.of O) ⟶ S) [WeaklyEtale m]

/-- The morphism `Spec (A ⊗_O K) ⟶ Spec A ×_S Spec K`. -/
noncomputable def specTensorToPullback : Spec (.of (A ⊗[O] K)) ⟶
    pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)) ≫ m)
      (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ m) :=
  (pullbackSpecIso O A K).inv ≫ pullback.mapDesc _ _ m

omit [IsAlgClosed K] [WeaklyEtale m] in
lemma specTensorToPullback_fst : specTensorToPullback (A := A) (K := K) m ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[O] K))) := by
  rw [specTensorToPullback, Category.assoc, pullback.lift_fst, Category.comp_id]
  exact pullbackSpecIso_inv_fst O A K

instance : Flat (specTensorToPullback (A := A) (K := K) m) := by
  rw [specTensorToPullback]
  infer_instance

instance : SurjectiveOnStalks (specTensorToPullback (A := A) (K := K) m) := by
  rw [specTensorToPullback]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- **The hypothesis of XIII 5.5 at a geometric point.** Let `V₁` be an étale covering of
`U₁ = D(∏ aᵢ) ⊆ Spec A`, tamely ramified along the complement of `U₁` at the geometric point
`Spec K ⟶ Spec O ⟶ S` (XIII 2.1.1), `O → S` weakly étale, and suppose that `V₁` is the inverse image of
an étale covering `V₀` of an open subset of `Spec B₀`. Let `𝔶` be a prime of `A ⊗_O K` which is minimal
over `∏ aᵢ`, and suppose that its local ring is a discrete valuation ring in which `∏ aᵢ ≠ 0`. Then `Γ(V₀)` is tamely
ramified over it. -/
theorem exists_isTameAtLocalRing_of_isTamelyRamifiedSheafAt {a : A} {U₁ : (Spec (.of A)).Opens}
    (hU : U₁ = PrimeSpectrum.basicOpen a) (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (Spec.map (CommRingCat.ofHom (algebraMap O A)) ≫ m)
        (U₁ : Set (Spec (.of A)))ᶜ U₁ ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
        (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ m))
    (𝔶 : Ideal (A ⊗[O] K)) [𝔶.IsPrime] (h𝔶 : a ⊗ₜ 1 ∈ 𝔶)
    (hmin : ∀ z : Ideal (A ⊗[O] K), z.IsPrime → a ⊗ₜ 1 ∈ z → z ≤ 𝔶 → z = 𝔶) {B₀ : Type u}
    [CommRing B₀] (β : B₀ →+* A) {b₀ : B₀} {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen b₀) (V₀ : FEt (U₀ : Scheme.{u})) (u : (U₁ : Scheme.{u}) ⟶ U₀)
    (hu : u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β)) (eV : V₁ ≅ (FEt.pullback u).obj V₀) :
    letI : Algebra B₀ Γ(V₀.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (V₀.hom ≫ U₀.ι).appTop).hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : IsLocalRing D) (_ : Algebra (A ⊗[O] K) D)
      (_ : IsLocalization.AtPrime D 𝔶), ∀ [IsDomain D] [IsDiscreteValuationRing D],
        algebraMap (A ⊗[O] K) D (a ⊗ₜ 1) ≠ 0 →
        IsTameAtLocalRing Γ(V₀.left, ⊤)
          (((algebraMap (A ⊗[O] K) D).comp (algebraMap A (A ⊗[O] K))).comp β) := by
  let W := Γ(V₀.left, ⊤)
  let _ : Algebra B₀ W :=
    ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (V₀.hom ≫ U₀.ι).appTop).hom.toAlgebra
  have hWet : Algebra.Etale B₀ W := etale_algebra_fEt b₀ hU₀ V₀
  have : Etale V₁.hom := V₁.prop.2
  let T := A ⊗[O] K
  let P : Spec (.of T) := ⟨𝔶, inferInstance⟩
  let Z := pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)) ≫ m)
    (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ m)
  let w : Spec (.of T) ⟶ Z := specTensorToPullback m
  let y : Z := w P
  let D := Z.presheaf.stalk y
  have hiso : IsIso (w.stalkMap P) := isIso_stalkMap_of_flat_of_surjectiveOnStalks w P
  let Ψ : D ≅ CommRingCat.of (Localization.AtPrime 𝔶) :=
    asIso (w.stalkMap P) ≪≫ Spec.stalkIso (.of T) P
  let _ : Algebra T D := (Ψ.inv.hom.comp (algebraMap T (Localization.AtPrime 𝔶))).toAlgebra
  let ΨT : Localization.AtPrime 𝔶 ≃ₐ[T] D :=
    AlgEquiv.ofRingEquiv (f := Ψ.symm.commRingCatIsoToRingEquiv) fun _ ↦ rfl
  have hloc : IsLocalization.AtPrime D 𝔶 :=
    IsLocalization.isLocalization_of_algEquiv 𝔶.primeCompl ΨT
  refine ⟨D, inferInstance, inferInstance, inferInstance, hloc, fun {_ _} ha ↦ ?_⟩
  let δ : A →+* D := (algebraMap T D).comp (algebraMap A T)
  let K' := FractionRing D
  -- `Spec D ⟶ Z ⟶ Spec A`
  have hD : Z.fromSpecStalk y ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom δ) := by
    have h1 : Spec.map (w.stalkMap P) ≫ Z.fromSpecStalk y = (Spec (.of T)).fromSpecStalk P ≫ w :=
      Scheme.SpecMap_stalkMap_fromSpecStalk _
    have h2 : Z.fromSpecStalk y = Spec.map (inv (w.stalkMap P)) ≫ (Spec (.of T)).fromSpecStalk P ≫ w := by
      rw [← h1, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
    have h3 : CommRingCat.ofHom (algebraMap T (Localization.AtPrime 𝔶)) ≫
        (Spec.stalkIso (.of T) P).inv =
          (Scheme.ΓSpecIso (.of T)).inv ≫ (Spec (.of T)).presheaf.germ ⊤ P trivial :=
      Spec.algebraMap_stalkIso_inv (R := .of T) P
    have h4 : CommRingCat.ofHom δ = CommRingCat.ofHom (algebraMap A T) ≫
        (CommRingCat.ofHom (algebraMap T (Localization.AtPrime 𝔶)) ≫
          (Spec.stalkIso (.of T) P).inv) ≫ inv (w.stalkMap P) := by
      ext x
      change Ψ.inv.hom _ = _
      rw [Iso.trans_inv, asIso_inv]
      rfl
    rw [h2, h4, h3, Spec.map_comp, Spec.map_comp, ← Spec.fromSpecStalk_eq, Category.assoc,
      Category.assoc, Category.assoc, specTensorToPullback_fst]
  -- `Spec K' ⟶ U₁`
  have hrange : Set.range (Spec.map (CommRingCat.ofHom ((algebraMap D K').comp δ))) ⊆
      Set.range U₁.ι := by
    rw [Scheme.Opens.range_ι, hU]
    rintro _ ⟨x, rfl⟩
    rw [Spec.map_apply]
    change a ∉ Ideal.comap ((algebraMap D K').comp δ) x.asIdeal
    have : x.asIdeal.IsPrime := x.isPrime
    rw [Ideal.mem_comap, Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot, RingHom.comp_apply,
      map_eq_zero_iff _ (IsFractionRing.injective D K')]
    exact ha
  let κ : Spec (.of K') ⟶ (U₁ : Scheme.{u}) := IsOpenImmersion.lift U₁.ι _ hrange
  have hκ : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom ((algebraMap D K').comp δ)) :=
    IsOpenImmersion.lift_fac _ _ _
  have hκ' : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap D K')) ≫
      Z.fromSpecStalk y ≫ pullback.fst _ _ := by
    rw [hκ, hD, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  -- `y` is a maximal point of the inverse image of the complement of `U₁`
  let π : Z ⟶ Spec (.of A) := pullback.fst _ _
  have hfst (t : Spec (.of T)) : π (w t) =
      Spec.map (CommRingCat.ofHom (algebraMap A T)) t := by
    rw [← specTensorToPullback_fst m]
    rfl
  have hmem (t : Spec (.of T)) : π (w t) ∈ (U₁ : Set (Spec (.of A)))ᶜ ↔
      a ⊗ₜ 1 ∈ t.asIdeal := by
    rw [hfst, hU]
    exact not_not
  have hmax : IsMaximalPointOf ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap O A)) ≫ m)
      (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ m)) ⁻¹' (U₁ : Set (Spec (.of A)))ᶜ) y := by
    refine ⟨(hmem P).mpr h𝔶, fun z hz hzy ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := Flat.generalizingMap w hzy
    have h₁ : t.asIdeal ≤ 𝔶 := (PrimeSpectrum.le_iff_specializes t P).mpr ht
    have h₂ : t.asIdeal = 𝔶 := hmin _ t.isPrime ((hmem t).mp hz) h₁
    have h₃ : t = P := PrimeSpectrum.ext h₂
    rw [h₃]
  -- the hypothesis at `y`
  obtain ⟨L, _, _, _, _, _, hLt, ⟨φL⟩⟩ := hV y hmax K' κ hκ'
  let i₁ : etaleSpec K' L ≅ (Scheme.Etale.pullback κ).obj (Scheme.Etale.mk V₁.hom) :=
    Yoneda.fullyFaithful.preimageIso (φL.symm ≪≫
      (sheafToPresheaf _ _).mapIso (Scheme.etalePullbackYonedaIso κ (Scheme.Etale.mk V₁.hom)))
  let i₁' : Spec (.of L) ≅ pullback V₁.hom κ :=
    (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso i₁
  have hi₁ : i₁'.hom ≫ pullback.snd V₁.hom κ = Spec.map (CommRingCat.ofHom (algebraMap K' L)) :=
    Over.w ((MorphismProperty.Over.forget _ _ _).map i₁.hom)
  let E : (FEt.pullback (κ ≫ u)).obj V₀ ≅ (FEt.pullback κ).obj V₁ :=
    (MorphismProperty.Over.pullbackComp κ u).app V₀ ≪≫ (FEt.pullback κ).mapIso eV.symm
  let E' : pullback V₀.hom (κ ≫ u) ≅ pullback V₁.hom κ :=
    (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso E
  have hE : E'.hom ≫ pullback.snd V₁.hom κ = pullback.snd V₀.hom (κ ≫ u) :=
    Over.w ((MorphismProperty.Over.forget _ _ _).map E.hom)
  let _ : Algebra B₀ K' := ((algebraMap D K').comp (δ.comp β)).toAlgebra
  have hbase : (κ ≫ u) ≫ U₀.ι = Spec.map (CommRingCat.ofHom (algebraMap B₀ K')) := by
    rw [Category.assoc, hu, ← Category.assoc, hκ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hP : IsPullback (pullback.fst V₀.hom (κ ≫ u)) (pullback.snd V₀.hom (κ ≫ u)) (V₀.hom ≫ U₀.ι)
      (Spec.map (CommRingCat.ofHom (algebraMap B₀ K'))) := by
    rw [← hbase]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono V₀.hom (κ ≫ u) U₀.ι)
  have hA₀ : IsAffine V₀.left := isAffine_fEt_left b₀ hU₀ V₀
  have : IsAffine ((𝟭 Scheme.{u}).obj V₀.left) := hA₀
  obtain ⟨ε⟩ := nonempty_algEquiv_tensorProduct_of_isPullback (A' := K') (N := L) (V₀.hom ≫ U₀.ι) hP
    (E' ≪≫ i₁'.symm) (by
      rw [← hi₁, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
      exact hE.symm)
  exact IsTameAlgebra.of_surjective (R := D) ε.toAlgHom ε.surjective hLt

end Fibre

end SGA.SGA1.ExposeXIII
