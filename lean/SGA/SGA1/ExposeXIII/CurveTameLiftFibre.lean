/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence
import SGA.SGA1.ExposeXIII.SpecializationProL

/-!
# SGA 1, Exposé XIII, 2.10: the geometric fibres over a strictly local base

Let `A` be a strictly henselian local ring, and `f : X ⟶ Spec A` a morphism which is locally `1`-aspherical for a set `L` of primes, such that the constant sheaves of
`L`-groups on `X` are cohomologically proper in dimension `≤ 1`.

* `comap_primeKernel_le_proLKernel_geometricFibre`: for each connected geometric fibre `X_t`, the map `π₁^L(X_t) → π'₁(X)` is injective. The reason is that each torsor under
  an `L`-group on `X_t` comes from `X` (XIII 1.14).
* `bijective_proLMap_geometricFibre_of_isNormalCrossingsSupport`: let `A` be noetherian, `X` the complement of a divisor with normal crossings in a proper smooth scheme over
  `A` with connected geometric fibres, and `L` the set of the primes which are invertible in `A`. Then `π₁^L(X_t) → π₁^L(X)` is an isomorphism for each geometric fibre, not
  only for the closed one (compare `bijective_proLMap_of_isNormalCrossingsSupport`).

So the specialization map of XIII 2.10, for `π₁^L`, is an isomorphism in this situation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Injective

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X : Scheme.{u}} {f : X ⟶ Spec A} {L : Set ℕ} {K : Type u} [Field K] [IsSepClosed K]
  {t : Spec (.of K) ⟶ Spec A} {XK : Scheme.{u}} {m : XK ⟶ X} {fK : XK ⟶ Spec (.of K)} (hK : IsPullback m fK f t)

include hK in
/-- XIII 1.14, over a strictly local base: each torsor under an `L`-group on a geometric fibre comes from `X`. Here the base change of `X` along the identity of `Spec A` is
written `overEtale f (top)`. -/
theorem exists_isInverseTorsor_geometricFibre (hf : IsLocallyOneAspherical L f) {C : Type u} [Group C] (hC : IsLGroup L C)
    (hF : IsCohomologicallyProperLEOneGroup (𝟙 (Spec A)) f (isSheaf_locConstGroup X C)) (k : Spec (.of K) ⟶ (Scheme.Etale.top (Spec A)).left)
    (hk : k ≫ (Scheme.Etale.top (Spec A)).hom = t) (Q : Torsor XK.smallEtaleTopology (locConstGroup XK C)) :
    ∃ P : Torsor (overEtale f (Scheme.Etale.top (Spec A))).smallEtaleTopology (locConstGroup (overEtale f (Scheme.Etale.top (Spec A))) C),
      IsInverseTorsor (F := locConstGroup X C) (lcMap C m) (fibreToOver hK.w k hk) (fibreToOver_proj hK.w k hk) P Q := by
  let S₁ := Scheme.Etale.top (Spec A)
  have hA : IsPullback (overProj f S₁) (overBase f S₁) f (𝟙 (Spec A)) := isPullback_over f S₁
  have hkt : k = t := (Category.comp_id k).symm.trans hk
  subst hkt
  let n : XK ⟶ overEtale f S₁ := fibreToOver hK.w k hk
  have hn : n ≫ overProj f S₁ = m := fibreToOver_proj hK.w k hk
  have hnb : n ≫ overBase f S₁ = fK ≫ k := fibreToOver_base hK.w k hk
  have hKn : IsPullback n fK (overBase f S₁) k := by
    refine IsPullback.of_right (h₁₂ := overProj f S₁) (h₂₂ := 𝟙 (Spec A)) (v₁₃ := f) ?_ hnb hA
    rw [hn, Category.comp_id]
    exact hK
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_specialization_of_isLocallyOneAspherical (hF := isSheaf_locConstGroup X C) hA hKn
    (isSheaf_locConstGroup (overEtale f S₁) C) (isSheaf_locConstGroup XK C) (isInverseImage_lcMap C (overProj f S₁)) (isGroupMap_lcMap C (overProj f S₁))
    (isInverseImage_lcMap C n) (isGroupMap_lcMap C n) (Scheme.Hom.isLocallyIntegral_of_weaklyEtale (𝟙 (Spec A)))
    (isLocallyConstantIndLGroup_locConstGroup hC) hF.2 hf Q
  exact ⟨P, Θ, hΘ⟩

include hK in
/-- **XIII 2.10, 4.3, injectivity over a strictly local base**: let `A` be a strictly henselian local ring and `f : X ⟶ Spec A` locally `1`-aspherical for a set `L` of primes,
such that the constant sheaves of `L`-groups on `X` are cohomologically proper in dimension `≤ 1`. Let `X_t` be a connected geometric fibre. Then `π₁^L(X_t) → π'₁(X)` is
injective. There is no finiteness hypothesis, and no section. -/
theorem comap_primeKernel_le_proLKernel_geometricFibre [ConnectedSpace XK] (hf : IsLocallyOneAspherical L f)
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 (Spec A)) f (isSheaf_locConstGroup X C)) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ XK) :
    (primeKernel L (FundamentalGroup.map f (a ≫ m))).comap (FundamentalGroup.map m a) ≤ proLKernel L (FundamentalGroup a) := by
  refine comap_primeKernel_le_proLKernel_of_exists_covering (f := f) (s := t) (fs := fK) hK.w (fun C _ hC Q ↦ ?_) a
  have hfin : IsFinite (Scheme.Etale.top (Spec A)).hom := inferInstanceAs (IsFinite (𝟙 (Spec A)))
  obtain ⟨P, hP⟩ := exists_isInverseTorsor_geometricFibre hK hf hC (hF C hC) t (Category.comp_id t) Q
  exact ⟨Scheme.Etale.top (Spec A), hfin, t, Category.comp_id t, P, hP⟩

end Injective

section NormalCrossings

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] [IsNoetherianRing A] {Z : Scheme.{u}} {p : Z ⟶ Spec A} [IsProper p] [Smooth p] [GeometricallyConnected p]
  {X : Z.Opens} (hY : IsNormalCrossingsSupport p (X : Set Z)ᶜ)

include hY in
/-- **XIII 2.10** for the complement of a divisor with normal crossings: let `A` be a noetherian strictly henselian local ring, `p : Z ⟶ Spec A` proper and smooth with
connected geometric fibres, `X` the complement of a divisor with normal crossings relative to `A`, and `L` the set of the primes which are invertible in `A`. For each geometric
point `t` of `Spec A`, the map `π₁^L(X_t) → π₁^L(X)` is an isomorphism. -/
theorem bijective_proLMap_geometricFibre_of_isNormalCrossingsSupport {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec A) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback (X.ι ≫ p) t) :
    Function.Bijective (proLMap (primesInvertibleOn (Spec A)) (FundamentalGroup.map (pullback.fst (X.ι ≫ p) t) a)
      (FundamentalGroup.continuous_map (pullback.fst (X.ι ≫ p) t) a)) := by
  have hX : (X : Set Z) = ((X : Set Z)ᶜ)ᶜ := (compl_compl _).symm
  have hnoeth : IsLocallyNoetherian (Spec A) := inferInstance
  have hconnA : ConnectedSpace ↥(Spec A) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian p
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hXt : ConnectedSpace ↥(pullback (X.ι ≫ p) t) :=
    GeometricallyConnected.geometrically_connectedSpace (f := X.ι ≫ p) t _ _ (IsPullback.of_hasPullback _ _)
  have hex : IsProLExact (primesInvertibleOn (Spec A)) (FundamentalGroup.map (pullback.fst (X.ι ≫ p) t) a)
      (FundamentalGroup.map (X.ι ≫ p) (a ≫ pullback.fst (X.ι ≫ p) t)) := normalCrossingsHomotopyExactSequence p X hY K t Ω a
  have hasph : IsLocallyOneAspherical (primesInvertibleOn (Spec A)) (X.ι ≫ p) := (localAsphericitySmoothStatement (X.ι ≫ p)).isLocallyAcyclicFor
  refine bijective_proLMap_of_isProLShortExact _ ⟨hex, ?_⟩ fun σ ↦ fundamentalGroup_eq_one_of_isStrictlyHenselian _ σ
  exact comap_primeKernel_le_proLKernel_geometricFibre (IsPullback.of_hasPullback (X.ι ≫ p) t) hasph
    (fun C _ hC ↦ isCohomologicallyProperLEOneGroup_locConstGroup hY hX C hC) a

end NormalCrossings

end SGA.SGA1.ExposeXIII
