/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleMorphismDescent
import SGA.SGA1.ExposeX.HomotopySequenceComponents
import SGA.SGA1.ExposeX.SteinEtale
import SGA.SGA1.ExposeXI.Geometry

/-!
# Étale coverings along a morphism with simply connected fibres

Let `f : X ⟶ T` be proper and separable with simply connected geometric fibres, `T` locally
noetherian, and let `z` be a section of `f`. If `E` is an étale covering of `X`, then every section
of `E` over `z(T)` extends to a section of `E` over `X` (`exists_section_extending`).

For `T` connected this is a consequence of X.1.4. Here `T` is not supposed connected. The proof
uses the Stein factorization `E ⟶ T' ⟶ T` (X.1.2).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

open ExposeX ExposeIX

variable {X T E : Scheme.{u}} (f : X ⟶ T) (p : E ⟶ X)

/-- Let `q : E ⟶ X` be finite étale and `f : X ⟶ T`. If `q` is an isomorphism over every geometric
fibre of `f`, then `q` is an isomorphism. -/
theorem isIso_of_forall_geometricFibre [Etale p]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      IsIso (pullback.snd p (pullback.fst f t))) : IsIso p := by
  have key (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ X) :
      ∃ x' : Spec (.of K) ⟶ pullback f (x ≫ f), x' ≫ pullback.fst f (x ≫ f) = x :=
    ⟨pullback.lift x (𝟙 _) (Category.id_comp _).symm, pullback.lift_fst _ _ _⟩
  have hs : Surjective p := by
    refine ⟨fun x ↦ ?_⟩
    let K := AlgebraicClosure (X.residueField x)
    let xK : Spec (.of K) ⟶ X :=
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K)) ≫ X.fromSpecResidueField x
    obtain ⟨x', hx'⟩ := key K xK
    have := h K (xK ≫ f)
    let l : Spec (.of K) ⟶ E := x' ≫ inv (pullback.snd p (pullback.fst f (xK ≫ f))) ≫
      pullback.fst p _
    have hl : l ≫ p = xK := by
      simp only [l, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, hx']
    let c : Spec (.of K) := IsLocalRing.closedPoint K
    have hxK : xK c = x := X.fromSpecResidueField_apply x _
    exact ⟨l c, by rw [← Scheme.Hom.comp_apply, hl, hxK]⟩
  have hi : UniversallyInjective p := by
    have hiff : UniversallyInjective p ↔
        ∀ (K : Type u) [Field K], Function.Injective (fun g : Spec (.of K) ⟶ E ↦ g ≫ p) :=
      (tfae_universallyInjective p).out 1 2
    rw [hiff]
    intro K _ a b hab
    let K' := AlgebraicClosure K
    let ι : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
    have : Epi ι := by
      have : Flat ι := inferInstance
      have : Surjective ι := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K', Subsingleton.elim _ _⟩⟩
      exact Flat.epi_of_flat_of_surjective ι
    rw [← cancel_epi ι]
    obtain ⟨x', hx'⟩ := key K' (ι ≫ a ≫ p)
    have := h K' ((ι ≫ a ≫ p) ≫ f)
    have hab' : (ι ≫ b) ≫ p = ι ≫ a ≫ p := by
      rw [Category.assoc]; exact congrArg (ι ≫ ·) hab.symm
    let a' : Spec (.of K') ⟶ pullback p (pullback.fst f ((ι ≫ a ≫ p) ≫ f)) :=
      pullback.lift (ι ≫ a) x' (by rw [hx', Category.assoc])
    let b' : Spec (.of K') ⟶ pullback p (pullback.fst f ((ι ≫ a ≫ p) ≫ f)) :=
      pullback.lift (ι ≫ b) x' (by rw [hx', hab'])
    have hab'' : a' = b' := by
      rw [← cancel_mono (pullback.snd p (pullback.fst f ((ι ≫ a ≫ p) ≫ f)))]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    exact (pullback.lift_fst _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst p _) hab'').trans (pullback.lift_fst _ _ _))
  exact isIso_of_etale_of_universallyInjective_of_surjective p

/-- X.1.3, without connectedness: let `f : X ⟶ T` be proper and separable with simply connected
geometric fibres, `T` locally noetherian, `z` a section of `f` and `p : E ⟶ X` an étale covering.
A lift `e : T ⟶ E` of `z` extends to a section of `E` over `X`. -/
theorem exists_section_extending [IsProper f] [IsSeparable f] [IsLocallyNoetherian T]
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      IsSimplyConnected (pullback f t)) [IsFinite p] [Etale p]
    (z : T ⟶ X) (hz : z ≫ f = 𝟙 T) (e : T ⟶ E) (he : e ≫ p = z) :
    ∃ s : X ⟶ E, s ≫ p = 𝟙 X ∧ z ≫ s = e := by
  have : IsSeparable (p ≫ f) := isSeparable_comp f p
  let F := p ≫ f
  have : Etale F.fromNormalization := ExposeX.etale_fromNormalization F
  let g := F.toNormalization
  let π := F.fromNormalization
  have hgπ : g ≫ π = F := F.toNormalization_fromNormalization
  let σ := e ≫ g
  have hσ : σ ≫ π = 𝟙 T := by
    simp only [σ, Category.assoc, hgπ, F]
    rw [reassoc_of% he, hz]
  have : IsOpenImmersion σ := isOpenImmersion_of_section π hσ
  have : IsClosedImmersion σ := isClosedImmersion_of_section π hσ
  let i := pullback.fst g σ
  let q := pullback.snd g σ
  have : GeometricallyConnected q := by
    have : GeometricallyConnected g := geometricallyConnected_toNormalization (f := F)
    exact inferInstanceAs (GeometricallyConnected (pullback.snd g σ))
  have hq : (i ≫ p) ≫ f = q := by
    calc (i ≫ p) ≫ f = i ≫ g ≫ π := by rw [hgπ, Category.assoc]
      _ = q ≫ σ ≫ π := pullback.condition_assoc _
      _ = q := by rw [hσ, Category.comp_id]
  have hiso : IsIso (i ≫ p) := by
    refine isIso_of_forall_geometricFibre f (i ≫ p) fun K _ _ t ↦ ?_
    refine (hf K t).2 (pullback.snd (i ≫ p) (pullback.fst f t)) ?_
    have H : IsPullback (pullback.fst (i ≫ p) (pullback.fst f t))
        (pullback.snd (i ≫ p) (pullback.fst f t) ≫ pullback.snd f t) q t := by
      have := (IsPullback.of_hasPullback (i ≫ p) (pullback.fst f t)).flip.paste_horiz
        (IsPullback.of_hasPullback f t).flip
      rw [hq] at this
      exact this.flip
    exact GeometricallyConnected.geometrically_connectedSpace t _ _ H
  refine ⟨inv (i ≫ p) ≫ i, by simp, ?_⟩
  let l : T ⟶ pullback g σ := pullback.lift e (𝟙 T) (by simp [σ])
  have hl : l ≫ i = e := pullback.lift_fst _ _ _
  calc z ≫ inv (i ≫ p) ≫ i = l ≫ (i ≫ p) ≫ inv (i ≫ p) ≫ i := by
        rw [← he, ← hl]; simp only [Category.assoc]
    _ = e := by rw [IsIso.hom_inv_id_assoc, hl]

/-- Let `f : X ⟶ T` have connected geometric fibres and a section `z`, with `f` universally
submersive. Two lifts of a morphism `g : X ⟶ S` to a separated unramified `S`-scheme `E` agree if
they agree on `z(T)`. -/
theorem hom_ext_of_section [GeometricallyConnected f] {S : Scheme.{u}} (q : E ⟶ S) [Etale q]
    (z : T ⟶ X) (hz : z ≫ f = 𝟙 T) {u v : X ⟶ E} (h : u ≫ q = v ≫ q) (huv : z ≫ u = z ≫ v)
    [IsSeparated q] : u = v := by
  apply eq_of_range_lift_subset q h
  set c := pullback.lift _ _ h
  have hclopen : IsClopen (c ⁻¹' Set.range (pullback.diagonal q)) :=
    IsClopen.preimage ⟨(pullback.diagonal q).isClosedEmbedding.isClosed_range,
      (pullback.diagonal q).isOpenEmbedding.isOpen_range⟩ c.continuous
  rintro _ ⟨x, rfl⟩
  have hconn := f.isConnected_preimage_singleton (f x)
  have hzx : z (f x) ∈ f ⁻¹' {f x} := by
    change f (z (f x)) = f x
    rw [← Scheme.Hom.comp_apply, hz]
    rfl
  have hz' : z (f x) ∈ c ⁻¹' Set.range (pullback.diagonal q) := by
    have : z ≫ c = (z ≫ u) ≫ pullback.diagonal q := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        exact congrArg (z ≫ ·) (pullback.lift_fst _ _ _)
      · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, huv]
        exact congrArg (z ≫ ·) (pullback.lift_snd _ _ _)
    refine ⟨(z ≫ u) (f x), ?_⟩
    rw [← Scheme.Hom.comp_apply z c, this, Scheme.Hom.comp_apply _ (pullback.diagonal q)]
  exact hconn.isPreconnected.subset_isClopen hclopen ⟨_, hzx, hz'⟩ rfl

end SGA.SGA1.ExposeXI
