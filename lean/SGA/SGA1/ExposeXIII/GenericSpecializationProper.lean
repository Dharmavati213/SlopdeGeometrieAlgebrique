/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CoinvariantsFundamentalGroup
import SGA.SGA1.ExposeXIII.CurveTameLiftFibre
import SGA.SGA1.ExposeXIII.DesingularizationCurves
import SGA.SGA1.ExposeXIII.GenericLocalAsphericityStatement

/-!
# SGA 1, Exposé XIII, 3.5 for proper morphisms, and relative curves

* `bijective_proLMap_geometricFibre_of_isProper`: let `A` be strictly henselian, and `f : X ⟶ Spec A` proper with connected geometric fibres. If `f` is locally
  `1`-aspherical for `L`, then `π₁^L(X_t) → π₁^L(X)` is bijective for every geometric point `t` of `Spec A`.
* `exists_bijective_proLMap_geometricFibre_of_isProper`: XIII 3.5 for a proper morphism `f : X ⟶ S` with connected geometric fibres.
* `exists_isUniversallyLocallyOneAspherical_of_dim_le_one`, `isUniversallyLocallyOneAspherical_of_field_of_dim_le_one`: XIII 3.3 and 3.4 a) for curves. Here no hypothesis
  on resolution of singularities is needed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup locConstConstantGroup RestrictsBijectively SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Curves

/-- **XIII 3.3 for relative curves**, without a hypothesis on resolution: let `S` be irreducible and `f : X ⟶ S` of finite presentation, with generic fibre of dimension at most
`1`. Then `f` is universally locally `1`-aspherical over a nonempty open subset of `S`, for the primes which are invertible on `S`. -/
theorem exists_isUniversallyLocallyOneAspherical_of_dim_le_one {X S : Scheme.{u}} [IrreducibleSpace S] (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] (hX : topologicalKrullDim ↥(pullback f (S.fromSpecResidueField (genericPoint S)) : Scheme.{u}) ≤ 1) :
    ∃ S₁ : S.Opens, (S₁ : Set S).Nonempty ∧ IsUniversallyLocallyOneAspherical (primesInvertibleOn S) (pullback.snd f S₁.ι) :=
  exists_isUniversallyLocallyOneAspherical_of_genericLocalAsphericityStatement_of_dim_le_one genericLocalAsphericityStatement f hX

/-- **XIII 3.4 a) for curves**, without a hypothesis on resolution: a scheme of finite type over a field `k`, of dimension at most `1`, is universally locally `1`-aspherical
over `k`, for the primes which are invertible in `k`. -/
theorem isUniversallyLocallyOneAspherical_of_field_of_dim_le_one {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [QuasiSeparated f] (hX : topologicalKrullDim X ≤ 1) : IsUniversallyLocallyOneAspherical (primesInvertibleOn (Spec (.of k))) f :=
  isUniversallyLocallyOneAspherical_of_field f ((desingularizableUpTo_one (AlgebraicClosure k)).mono hX)

end Curves

section Connected

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {K : Type u} [Field K] [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A}

/-- Let `E` be connected, proper and locally `0`-acyclic over a strictly henselian local ring. Its geometric fibres are connected. -/
theorem connectedSpace_fibre_of_isProper {E Et : Scheme.{u}} {e : E ⟶ Spec A} [IsProper e] (he : e.IsLocallyZeroAcyclic) [ConnectedSpace E] {m : Et ⟶ E}
    {eK : Et ⟶ Spec (.of K)} (hK : IsPullback m eK e t) : ConnectedSpace Et := by
  let C : Type u := ULift.{u} (Multiplicative (ZMod 2))
  have hCn : Nontrivial C := inferInstanceAs (Nontrivial (ULift (Multiplicative (ZMod 2))))
  have hC : IsLGroup Set.univ C := ⟨inferInstanceAs (Finite (ULift (Multiplicative (ZMod 2)))), fun _ _ _ ↦ trivial⟩
  let G := groupSheaf (isSheaf_locConstGroup E C)
  have hG : Scheme.IsLocallyConstantSheaf G :=
    ((isLocallyConstantLGroup_locConstGroup E hC).isLocallyConstantFiniteSheaf (isSheaf_locConstGroup E C)).isLocallyConstantSheaf
  let W : E.Etale := Scheme.Etale.top E
  let V : Et.Etale := (Scheme.Etale.pullback m).obj W
  have hW : Etale W.hom := W.prop
  have hV : Etale V.hom := V.prop
  have hWc : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace E)
  let k : V.left ⟶ W.left := pullback.fst (𝟙 E) m
  have hk : IsPullback k (pullback.snd (𝟙 E) m ≫ eK) e t := by
    have h₁ := (IsPullback.of_hasPullback (𝟙 E) m).paste_vert hK
    rwa [Category.id_comp] at h₁
  have hid : IsPullback (𝟙 E) e e (𝟙 (Spec A)) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have ha : Scheme.Hom.IsLocallyIntegral (𝟙 (Spec A)) := Scheme.Hom.isLocallyIntegral_of_isIntegralHom _
  have h₁ : RestrictsBijectively k ((Scheme.etalePullback W.hom).obj G) :=
    restrictsBijectively_specialization_of_isLocallyZeroAcyclic hG (isCohomologicallyProperLEZero_of_isProper e G) he ha hid hk
  have h₂ : Function.Bijective ((lcMap C m).app (W := W) (V := V) k pullback.condition) :=
    (SectionMap.bijective_app_iff (A := G) (A' := groupSheaf (isSheaf_locConstGroup Et C)) (isInverseImage_lcMap C m) k pullback.condition).2 h₁
  have h₃ : ConnectedSpace V.left := connectedSpace_of_bijective_constantRestrict (j := m) (C := C) (W := W) h₂
  have h₄ : ConnectedSpace ↥(pullback (𝟙 E) m) := h₃
  have hi : IsIso (pullback.snd (𝟙 E) m) := inferInstance
  exact (asIso (pullback.snd (𝟙 E) m)).hom.surjective.connectedSpace (asIso (pullback.snd (𝟙 E) m)).hom.continuous

end Connected

section Main

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X : Scheme.{u}} {f : X ⟶ Spec A} {L : Set ℕ} {K : Type u} [Field K] [IsSepClosed K]
  {t : Spec (.of K) ⟶ Spec A} {XK : Scheme.{u}} {m : XK ⟶ X} {fK : XK ⟶ Spec (.of K)} (hK : IsPullback m fK f t)

include hK in
/-- **XIII 2.10 and 3.5, over a strictly local base**: let `A` be strictly henselian, and `f : X ⟶ Spec A` proper and locally `1`-aspherical for a set `L` of primes. If `X` is
connected, then `π₁^L(X_t) → π₁^L(X)` is bijective for every geometric point `t` of `Spec A`. -/
theorem bijective_proLMap_geometricFibre_of_isProper [IsProper f] (hf : IsLocallyOneAspherical L f) [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (a : Spec (.of Ω) ⟶ XK) : Function.Bijective (proLMap L (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a)) := by
  have hXK : ConnectedSpace XK := connectedSpace_fibre_of_isProper hf.isLocallyZeroAcyclic hK
  -- connected coverings of `X` stay connected on the fibre
  have hs : Function.Surjective (FundamentalGroup.map m a) := by
    refine ExposeV.autMap_surjective _ _ fun E hE ↦ ?_
    have hEc : ConnectedSpace E.left := ExposeV.FEt.connectedSpace_of_isConnected E
    have hEc' : ConnectedSpace ((𝟭 Scheme.{u}).obj E.left) := hEc
    have hEf : IsFinite E.hom := E.prop.1
    have hEe : Etale E.hom := E.prop.2
    rw [ExposeV.FEt.isConnected_iff_connectedSpace]
    have hsq : IsPullback (pullback.fst E.hom m) (pullback.snd E.hom m ≫ fK) (E.hom ≫ f) t := (IsPullback.of_hasPullback E.hom m).paste_vert hK
    exact connectedSpace_fibre_of_isProper (hf.isLocallyZeroAcyclic.comp_etale E.hom) hsq
  have htriv : ∀ σ : FundamentalGroup ((a ≫ m) ≫ f), σ = 1 := fun σ ↦ fundamentalGroup_eq_one_of_isStrictlyHenselian _ σ
  have hex : IsProLExact L (FundamentalGroup.map m a) (FundamentalGroup.map f (a ≫ m)) := by
    refine ⟨MonoidHom.ext fun _ ↦ htriv _, fun σ ↦ ⟨1, by rw [map_one, htriv σ]⟩, fun σ _ ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := hs σ
    exact Subgroup.mem_sup_left ⟨τ, rfl⟩
  refine bijective_proLMap_of_isProLShortExact _ ⟨hex, ?_⟩ htriv
  exact comap_primeKernel_le_proLKernel_geometricFibre hK hf
    (fun C _ hC ↦
      have hCf : Finite C := hC.1
      isCohomologicallyProperLEOneGroup_of_isProper_of_constantGroup (isSheaf_locConstGroup X C) (𝟙 _) f (locConstConstantGroup X C)) a

end Main

section Generic

/-- The conclusion of XIII 3.5 over an open subset `V` of `S`: for every strictly henselian `A` over `V`, for instance the strict localization of `S` at a geometric point of `V`,
and every geometric point `t` of `Spec A`, the map `π₁^L(X_t) → π₁^L(X ×_S Spec A)` is bijective, at every geometric point. -/
def HasBijectiveSpecialization {X S : Scheme.{u}} (L : Set ℕ) (f : X ⟶ S) (V : S.Opens) : Prop :=
  ∀ ⦃A : CommRingCat.{u}⦄ [IsStrictlyHenselian A] (s : Spec A ⟶ S), Set.range s ⊆ V →
    ∀ ⦃K : Type u⦄ [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec A) ⦃Ω : Type u⦄ [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback (pullback.snd f s) t),
      Function.Bijective (proLMap L (FundamentalGroup.map (pullback.fst (pullback.snd f s) t) a)
        (FundamentalGroup.continuous_map (pullback.fst (pullback.snd f s) t) a))

/-- If `f` is proper with connected geometric fibres, and locally `1`-aspherical over `V`, then the specialization maps over `V` are bijective. -/
theorem hasBijectiveSpecialization_of_isProper {X S : Scheme.{u}} {L : Set ℕ} (f : X ⟶ S) [IsProper f] [GeometricallyConnected f] [Surjective f] (V : S.Opens)
    (hV : IsUniversallyLocallyOneAspherical L (pullback.snd f V.ι)) : HasBijectiveSpecialization L f V := by
  intro A _ s hs K _ _ t Ω _ _ a
  have hAc : ConnectedSpace ↥(Spec A) := connectedSpace_spec_of_isLocalRing A
  have hcl : IsClosedMap (pullback.snd f s) := (pullback.snd f s).isClosedMap
  have hgc : GeometricallyConnected (pullback.snd f s) := inferInstance
  have hsu : Surjective (pullback.snd f s) := inferInstance
  have hsub : ExposeIX.Submersive (pullback.snd f s) := inferInstance
  have hXc : ConnectedSpace ↥(pullback f s) := ExposeIX.connectedSpace_of_submersive (pullback.snd f s)
  -- the base change of `f` is locally `1`-aspherical
  let s' : Spec A ⟶ V := IsOpenImmersion.lift V.ι s (by simpa using hs)
  have hs' : s' ≫ V.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hVsq : IsPullback (pullback.fst f V.ι) (pullback.snd f V.ι) f V.ι := IsPullback.of_hasPullback _ _
  let l : pullback f s ⟶ pullback f V.ι := hVsq.lift (pullback.fst f s) (pullback.snd f s ≫ s') (by rw [Category.assoc, hs', pullback.condition])
  have hl₁ : l ≫ pullback.fst f V.ι = pullback.fst f s := hVsq.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd f V.ι = pullback.snd f s ≫ s' := hVsq.lift_snd _ _ _
  have hl : IsPullback l (pullback.snd f s) (pullback.snd f V.ι) s' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f V.ι) (h₂₂ := V.ι) (v₁₃ := f) ?_ hl₂ hVsq
    rw [hl₁, hs']
    exact IsPullback.of_hasPullback _ _
  exact bijective_proLMap_geometricFibre_of_isProper (IsPullback.of_hasPullback (pullback.snd f s) t) (hV s' l _ hl) a

/-- **XIII 3.5 for proper morphisms**: let `S` be irreducible and `f : X ⟶ S` proper of finite presentation with connected geometric fibres. Suppose that the integral schemes of
finite type over an algebraic closure of the residue field of the generic point, of dimension at most the dimension of the generic fibre, can be desingularized. Let `L` be the set
of the primes which are invertible on `S`. There is a nonempty open subset of `S` over which the specialization maps of `π₁^L` are bijective.

SGA does not ask that `f` is proper, but asks for strong desingularizations. The connected geometric fibres are part of the definition of the specialization map (2.10). -/
theorem exists_hasBijectiveSpecialization_of_isProper {X S : Scheme.{u}} [IrreducibleSpace S] (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f]
    [GeometricallyConnected f] [Surjective f]
    (hres : DesingularizableUpTo (AlgebraicClosure (S.residueField (genericPoint S)))
      (topologicalKrullDim ↥(pullback f (S.fromSpecResidueField (genericPoint S)) : Scheme.{u}))) :
    ∃ V : S.Opens, (V : Set S).Nonempty ∧ HasBijectiveSpecialization (primesInvertibleOn S) f V := by
  obtain ⟨V, hV, h⟩ := genericLocalAsphericityStatement f hres
  exact ⟨V, hV, hasBijectiveSpecialization_of_isProper f V h⟩

/-- **XIII 3.5 for proper relative curves**, without a hypothesis on resolution. -/
theorem exists_hasBijectiveSpecialization_of_isProper_of_dim_le_one {X S : Scheme.{u}} [IrreducibleSpace S] (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f]
    [GeometricallyConnected f] [Surjective f] (hX : topologicalKrullDim ↥(pullback f (S.fromSpecResidueField (genericPoint S)) : Scheme.{u}) ≤ 1) :
    ∃ V : S.Opens, (V : Set S).Nonempty ∧ HasBijectiveSpecialization (primesInvertibleOn S) f V := by
  obtain ⟨V, hV, h⟩ := exists_isUniversallyLocallyOneAspherical_of_dim_le_one f hX
  exact ⟨V, hV, hasBijectiveSpecialization_of_isProper f V h⟩

end Generic

end SGA.SGA1.ExposeXIII
