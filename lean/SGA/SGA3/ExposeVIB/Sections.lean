/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.Fibres
import StacksFrontier.AlgebraicGeometry.Groupoids.More.UnramifiedLocus

/-!
# SGA 3, Exposé VI_B, 2.9–2.12: schemes with a section, and fibres

* 2.9 (i): a morphism with a section which is injective is integral.
* 2.9 (ii): a morphism locally of finite type with a section, whose fibres are isomorphisms, is an
  isomorphism.
* 2.10: a group scheme locally of finite type whose fibres are trivial is trivial.
* 2.11: a morphism of `S`-schemes locally of finite type is a monomorphism iff its fibres over `S` are.
* 2.12: if `π` is closed, and the fibre at `s` is trivial, then `π` is an isomorphism over an open
  neighbourhood of `s`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

/-- VI_B 2.9 (i): let `π : X ⟶ S` be a morphism with a section `ε`. If `π` is injective, it is
integral. -/
theorem isIntegralHom_of_injective {X S : Scheme.{u}} (π : X ⟶ S) (ε : S ⟶ X) (h : ε ≫ π = 𝟙 S)
    (hπ : Function.Injective π) : IsIntegralHom π := by
  have hπε : ∀ s, π (ε s) = s := fun s ↦ by
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  have hεπ : ∀ x, ε (π x) = x := fun x ↦ hπ (hπε _)
  have hs : Surjective ε := ⟨fun x ↦ ⟨π x, hεπ x⟩⟩
  have h1 : UniversallyClosed (ε ≫ π) := by
    rw [h]
    infer_instance
  have huc : UniversallyClosed π := UniversallyClosed.of_comp_surjective ε π
  let e : X ≃ₜ S := ⟨⟨π, ε, hεπ, hπε⟩, π.continuous, ε.continuous⟩
  have haff : IsAffineHom π :=
    isAffineHom_of_isInducing π e.isInducing e.isClosedEmbedding.isClosed_range
  exact IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨huc, haff⟩

/-- A morphism locally of finite type whose fibres are isomorphisms is unramified. -/
lemma unramified_of_isIso_fibres {X S : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π]
    (h : ∀ s, IsIso (pullback.snd π (S.fromSpecResidueField s))) : Unramified π := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_fibreFst_eq (Over.mk π) x
  have h0 := h (π x)
  have h1 : UnramifiedAt (pullback.snd π (S.fromSpecResidueField (π x))) y := by
    have : Unramified (pullback.snd π (S.fromSpecResidueField (π x))) :=
      (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr ⟨inferInstance, inferInstance⟩
    exact Unramified.unramifiedAt y
  have h2 := (unramifiedAt_iff_of_isPullback
    (IsPullback.of_hasPullback π (S.fromSpecResidueField (π x))) y).mpr h1
  rwa [show (pullback.fst π (S.fromSpecResidueField (π x))).base y = x from hy] at h2

/-- VI_B 2.9 (ii): let `π : X ⟶ S` be a morphism locally of finite type, with a section. If its fibres
are isomorphisms, `π` is an isomorphism. -/
theorem isIso_of_isIso_fibres {X S : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] (ε : S ⟶ X)
    (h : ε ≫ π = 𝟙 S) (hπ : ∀ s, IsIso (pullback.snd π (S.fromSpecResidueField s))) : IsIso π := by
  have h1 := unramified_of_isIso_fibres π hπ
  obtain ⟨h2, h3⟩ := (unramified_iff_locallyOfFiniteType_and_formallyUnramified π).mp h1
  have h4 : IsOpenImmersion ε := isOpenImmersion_of_section π ε h
  have h5 : Surjective ε := by
    refine ⟨fun x ↦ ?_⟩
    have hs : π (ε (π x)) = π x := by
      rw [← Scheme.Hom.comp_apply, h]
      rfl
    obtain ⟨y, hy⟩ := exists_fibreFst_eq (Over.mk π) x
    obtain ⟨z, hz, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := π) (g := S.fromSpecResidueField (π x)) (ε (π x))
      (⊥ : PrimeSpectrum (S.residueField (π x)))
      (hs.trans (S.fromSpecResidueField_apply _ _).symm)
    have hiso := hπ (π x)
    have hinj : Function.Injective (pullback.snd π (S.fromSpecResidueField (π x))) :=
      (pullback.snd π (S.fromSpecResidueField (π x))).homeomorph.injective
    have hsub : Subsingleton (Spec (S.residueField (π x))) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum _))
    have hzy : z = y := hinj (Subsingleton.elim _ _)
    refine ⟨π x, ?_⟩
    rw [← hz, hzy]
    exact hy
  have h6 : IsIso ε := (isIso_iff_isOpenImmersion_and_surjective ε).mpr ⟨h4, h5⟩
  have h7 : π = inv ε := by
    rw [← cancel_epi ε, h, IsIso.hom_inv_id]
  rw [h7]
  infer_instance

/-- VI_B 2.10: let `G` be a group scheme locally of finite type over `S`. If the fibres of `G` are
trivial, then `G` is trivial. -/
theorem isIso_hom_of_fibres {S : Scheme.{u}} (G : Over S) [GrpObj G] [LocallyOfFiniteType G.hom]
    (h : ∀ s, IsIso (fibre G s).hom) : IsIso G.hom :=
  isIso_of_isIso_fibres G.hom (η[G] : 𝟙_ (Over S) ⟶ G).left (Over.w η[G]) h

/-- VI_B 2.11: a morphism of `S`-schemes, locally of finite type, is a monomorphism iff its fibres over
the points of `S` are monomorphisms. -/
theorem mono_iff_fibres {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [LocallyOfFiniteType f.left] :
    Mono f ↔ ∀ s, Mono (fibreMap f s) := by
  refine ⟨fun _ s ↦ inferInstance, fun h ↦ ?_⟩
  let p : pullback f f ⟶ X := pullback.fst f f
  have hsq : IsPullback (pullback.fst f f) (pullback.snd f f) f f := IsPullback.of_hasPullback f f
  have hsql : IsPullback (pullback.fst f f).left (pullback.snd f f).left f.left f.left :=
    hsq.map (Over.forget S)
  have hp : LocallyOfFiniteType p.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsql.flip ‹_›
  -- the fibres of `p` over `S` are isomorphisms
  have hps : ∀ s, IsIso (fibreMap p s).left := by
    intro s
    have := h s
    have h1 : IsPullback (fibreMap (pullback.fst f f) s) (fibreMap (pullback.snd f f) s)
        (fibreMap f s) (fibreMap f s) := hsq.map (Over.pullback (S.fromSpecResidueField s))
    have h2 : IsIso (fibreMap (pullback.fst f f) s) := h1.isIso_fst_of_mono
    exact (Over.forget _).map_isIso (fibreMap (pullback.fst f f) s)
  have hiso : IsIso p.left := by
    refine isIso_of_isIso_fibres p.left (pullback.diagonal f).left ?_ fun x ↦ ?_
    · rw [← Over.comp_left, pullback.diagonal_fst]
      rfl
    · have h1 : IsPullback (fibreFst (pullback f f) (X.hom x)) (fibreMap p (X.hom x)).left p.left
          (fibreFst X (X.hom x)) := isPullback_fibreMap p (X.hom x)
      let l : Spec (X.left.residueField x) ⟶ (fibre X (X.hom x)).left :=
        pullback.lift (X.left.fromSpecResidueField x) (Spec.map (X.hom.residueFieldMap x))
          (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _).symm
      have hl : X.left.fromSpecResidueField x = l ≫ fibreFst X (X.hom x) :=
        (pullback.lift_fst _ _ _).symm
      have h2 := IsPullback.of_hasPullback p.left (X.left.fromSpecResidueField x)
      have h3 : IsPullback (pullback.fst p.left (X.left.fromSpecResidueField x))
          (pullback.snd p.left (X.left.fromSpecResidueField x)) p.left
          (l ≫ fibreFst X (X.hom x)) := by rwa [← hl]
      have h4 := IsPullback.of_right' h3 h1
      have h5 := hps (X.hom x)
      exact h4.isIso_snd_of_isIso
  have : IsIso p := by
    have : IsIso ((Over.forget S).map p) := hiso
    exact isIso_of_reflects_iso p (Over.forget S)
  exact IsKernelPair.mono_of_isIso_fst (f := f) (a := pullback.fst f f) (b := pullback.snd f f) hsq

/-- A morphism which is unramified at a point is unramified on an open neighbourhood of the point. -/
lemma holdsAt_unramified {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (h : UnramifiedAt f x) :
    HoldsAt @Unramified f x := by
  have hP : HasRingHomProperty (@Unramified.{u})
      (fun {R T : Type u} [CommRing R] [CommRing T] (g : R →+* T) =>
        g.FormallyUnramified ∧ g.FiniteType) := hasRingHomProperty_unramified
  have hP' : MorphismProperty.RespectsRight (@Unramified.{u}) @IsOpenImmersion :=
    ⟨fun i hi f hf ↦ have := hi; MorphismProperty.comp_mem _ f i hf (unramified_of_etale i)⟩
  obtain ⟨U, hU, hxU, V, hV, e, halg⟩ := h
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have halg' : Algebra.Unramified Γ(S, V) Γ(X, U) := halg
  exact ⟨U, hxU, comp_ι_of_appLE (@Unramified.{u}) f hU hV e
    ⟨RingHom.formallyUnramified_algebraMap.mpr halg'.formallyUnramified,
      RingHom.finiteType_algebraMap.mpr halg'.finiteType⟩⟩

/-- VI_B 2.12: let `π : X ⟶ S` be a closed morphism with a section `ε`, and `s` a point of `S`. Suppose
that `π` is locally of finite type near `ε(s)` (SGA: of finite presentation), and that the fibre of `π`
at `s` is an isomorphism. Then `π` is an isomorphism over an open neighbourhood of `s`. -/
theorem exists_isIso_morphismRestrict {X S : Scheme.{u}} (π : X ⟶ S) (ε : S ⟶ X) (h : ε ≫ π = 𝟙 S)
    (hπ : IsClosedMap π) (s : S) (hs : HoldsAt @LocallyOfFiniteType π (ε s))
    (hiso : IsIso (pullback.snd π (S.fromSpecResidueField s))) :
    ∃ U : S.Opens, s ∈ U ∧ IsIso (π ∣_ U) := by
  have hπε : ∀ s, π (ε s) = s := fun s ↦ by
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  -- an open neighbourhood of `ε(s)` which is unramified over `S`
  have hunr : HoldsAt @Unramified π (ε s) := by
    obtain ⟨W, hsW, hW⟩ := hs
    have h1 : IsOpenImmersion (pullback.snd (W.ι ≫ π) (S.fromSpecResidueField s)) := by
      rw [← pullbackRightPullbackFstIso_inv_snd_snd]
      infer_instance
    have h2 : Unramified (pullback.snd (W.ι ≫ π) (S.fromSpecResidueField s)) :=
      (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr ⟨inferInstance, inferInstance⟩
    obtain ⟨y, hy, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := W.ι ≫ π) (g := S.fromSpecResidueField s) ⟨ε s, hsW⟩
      (⊥ : PrimeSpectrum (S.residueField s))
      ((hπε s).trans (S.fromSpecResidueField_apply _ _).symm)
    have h3 := (unramifiedAt_iff_of_isPullback
      (IsPullback.of_hasPullback (W.ι ≫ π) (S.fromSpecResidueField s)) y).mpr
      (Unramified.unramifiedAt y)
    rw [show (pullback.fst (W.ι ≫ π) (S.fromSpecResidueField s)).base y = ⟨ε s, hsW⟩ from hy] at h3
    exact HoldsAt.of_comp_isOpenImmersion (g := W.ι) (holdsAt_unramified _ _ h3)
  obtain ⟨V, hsV, hV⟩ := hunr
  obtain ⟨hV1, hV2⟩ := (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mp hV
  let S₁ : S.Opens := ε ⁻¹ᵁ V
  -- the complement of the section
  have hopi : IsOpenImmersion (S₁.ι ≫ ε) := by
    let V₁ : X.Opens := V ⊓ π ⁻¹ᵁ S₁
    have hle : V₁ ≤ V := inf_le_left
    let q : V₁.toScheme ⟶ S₁ := IsOpenImmersion.lift S₁.ι (V₁.ι ≫ π) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact z.2.2)
    have hq : q ≫ S₁.ι = V₁.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
    have hqV : V₁.ι ≫ π = X.homOfLE hle ≫ V.ι ≫ π := by rw [Scheme.homOfLE_ι_assoc]
    have hq1 : LocallyOfFiniteType q := by
      have : LocallyOfFiniteType (q ≫ S₁.ι) := by
        rw [hq, hqV]
        infer_instance
      exact locallyOfFiniteType_of_comp q S₁.ι
    have hq2 : FormallyUnramified q := by
      have : FormallyUnramified (q ≫ S₁.ι) := by
        rw [hq, hqV]
        exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance hV2
      exact FormallyUnramified.of_comp q S₁.ι
    let e : S₁.toScheme ⟶ V₁ := IsOpenImmersion.lift V₁.ι (S₁.ι ≫ ε) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      refine ⟨z.2, ?_⟩
      change π (ε z.1) ∈ S₁
      rw [hπε]
      exact z.2)
    have he : e ≫ V₁.ι = S₁.ι ≫ ε := IsOpenImmersion.lift_fac _ _ _
    have heq : e ≫ q = 𝟙 _ := by
      rw [← cancel_mono S₁.ι, Category.assoc, hq, reassoc_of% he, h, Category.comp_id,
        Category.id_comp]
    have heo : IsOpenImmersion e := isOpenImmersion_of_section q e heq
    rw [← he]
    infer_instance
  have hop : IsOpen (ε '' S₁) := by
    have h1 : ε '' S₁ = Set.range (S₁.ι ≫ ε) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z.1, z.2, rfl⟩
    rw [h1]
    exact (S₁.ι ≫ ε).isOpenEmbedding.isOpen_range
  have hcl : IsClosed (π '' (ε '' S₁)ᶜ) := hπ _ hop.isClosed_compl
  let U : S.Opens := ⟨(π '' (ε '' S₁)ᶜ)ᶜ, hcl.isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨x, hx, hxs⟩
    refine hx ⟨s, hsV, ?_⟩
    -- the fibre at `s` has one point
    obtain ⟨y, hy, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := π) (g := S.fromSpecResidueField s) x (⊥ : PrimeSpectrum (S.residueField s))
      (hxs.trans (S.fromSpecResidueField_apply _ _).symm)
    obtain ⟨z, hz, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := π) (g := S.fromSpecResidueField s) (ε s) (⊥ : PrimeSpectrum (S.residueField s))
      ((hπε s).trans (S.fromSpecResidueField_apply _ _).symm)
    have hinj : Function.Injective (pullback.snd π (S.fromSpecResidueField s)) :=
      (pullback.snd π (S.fromSpecResidueField s)).homeomorph.injective
    have hsub : Subsingleton (Spec (S.residueField s)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum _))
    have hzy : z = y := hinj (Subsingleton.elim _ _)
    rw [← hz, hzy, hy]
  · have hinjε : Function.Injective ε := fun a b hab ↦ by rw [← hπε a, hab, hπε]
    have hUS : U ≤ S₁ := by
      intro t ht
      by_contra htS
      refine ht ⟨ε t, ?_, hπε t⟩
      rintro ⟨t', ht', htt⟩
      exact htS (hinjε htt ▸ ht')
    let σ : U.toScheme ⟶ π ⁻¹ᵁ U := IsOpenImmersion.lift (π ⁻¹ᵁ U).ι (U.ι ≫ ε) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change π (ε z.1) ∈ U
      rw [hπε]
      exact z.2)
    have hσ : σ ≫ (π ⁻¹ᵁ U).ι = U.ι ≫ ε := IsOpenImmersion.lift_fac _ _ _
    have hσo : IsOpenImmersion σ := by
      have h1 : IsOpenImmersion (σ ≫ (π ⁻¹ᵁ U).ι) := by
        have h2 : U.ι ≫ ε = S.homOfLE hUS ≫ S₁.ι ≫ ε := by rw [Scheme.homOfLE_ι_assoc]
        rw [hσ, h2]
        infer_instance
      exact IsOpenImmersion.of_comp σ (π ⁻¹ᵁ U).ι
    have hσs : Surjective σ := by
      refine ⟨fun x ↦ ?_⟩
      have hx : x.1 ∈ ε '' S₁ := by
        by_contra hx
        exact x.2 ⟨x.1, hx, rfl⟩
      obtain ⟨t, -, ht⟩ := hx
      have htU : t ∈ U := by
        have : π x.1 ∈ U := x.2
        rwa [← ht, hπε] at this
      refine ⟨⟨t, htU⟩, (π ⁻¹ᵁ U).ι.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hσ]
      exact ht
    have hσi : IsIso σ := (isIso_iff_isOpenImmersion_and_surjective σ).mpr ⟨hσo, hσs⟩
    have hσπ : σ ≫ π ∣_ U = 𝟙 _ := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hσ, h,
        Category.comp_id, Category.id_comp]
    have : π ∣_ U = inv σ := by
      rw [← cancel_epi σ, hσπ, IsIso.hom_inv_id]
    rw [this]
    infer_instance

end SGA.SGA3.ExposeVIB
