/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.OverField
import SGA.SGA3.ExposeVIA.ArtinianImmersions
import SGA.Foundations.GroupScheme.Quotient
import SGA.SGA3.ExposeVIA.DenseOpen
import SGA.SGA3.ExposeVIA.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Separation
import StacksFrontier.AlgebraicGeometry.GroupScheme.BaseChange
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.Reduction
import StacksFrontier.AlgebraicGeometry.ResidueFieldClosedImmersion


/-!
# SGA 3, Exposé VI_A, §§0, 2 over an artinian local ring

SGA states §0 over an artinian local ring `A` with residue field `k`; `OverField` has the case of a
field. As in SGA, the general case follows because `G` and `G ⊗_A k` have the same underlying space.

* `isHomeomorph_pullback_fst_residue`: for every `A`-scheme `X`, `X ⊗_A k ⟶ X` is a homeomorphism
  (`Spec k ⟶ Spec A` is a surjective closed immersion, `Spec A` having one point).
* `isClosed_singleton_of_section_of_isArtinianRing`: **0.4**, a strictly rational point (the image
  of a section `Spec A ⟶ X`) is closed, with residue field `k`; the section is a closed immersion.
* `comp_residue_eq_of_section`: **0.4**, second part: two sections with the same point agree over
  `k`, so translations on the underlying space depend only on the point.
* `existsUnique_fst_eq_of_section`: **0.4.1**, after a base change `A → A'` to an artinian local
  ring there is exactly one point over a strictly rational point.
* `exists_fac_residue_of_isReduced`: **0.2**, first sentence, a reduced `A`-scheme lies over `k`.
* `exists_reducedSubgroup_of_isArtinianRing`: **0.2**, for `k` perfect, `G_red` is a `k`-group: it
  is the reduced subgroup of `G ⊗_A k`.
* `isSeparated_of_isArtinianRing`, `isSeparated_left_of_isArtinianRing`: **0.3**, a group scheme
  over `A` is separated. Its unit section is closed (Stacks 047L), since `Spec A` has one point
  and its image is closed in `G ⊗_A k`.
* `exists_mul_eq_of_dense_of_isArtinianRing`: **0.5**, the product of two dense open subsets is
  everything. The multiplication of `G ⊗_A k` lies over that of `G` (`pointsMulEquiv`).
* `compactSpace_of_irreducibleSpace_of_isArtinianRing`: **0.5.1**, an irreducible group scheme over
  `A` is quasi-compact.
* `isClosedImmersion_of_isImmersion_of_isArtinianRing`: **0.5.2**, a subgroup scheme over `A` (a
  homomorphism which is an immersion) is closed.
* `preimage_connectedComponent_of_isArtinianRing`: **2.1.1**, the component of the unit is
  geometrically connected: its inverse image in `(G ⊗_A k) ⊗_k K` is the component of the unit.
* `isIrreducible_preimage_connectedComponent_of_isArtinianRing`: **2.4 (i)**, `G⁰ ⊗_A k` is
  geometrically irreducible.
* `isIrreducible_connectedComponent_of_isArtinianRing`,
  `isCompact_connectedComponent_of_isArtinianRing`: **2.4.1**, for `G` locally of finite type,
  every connected component is irreducible and quasi-compact.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace

namespace SGA.SGA3.ExposeVIA

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]

/-- The spectrum of an artinian local ring has one point. -/
lemma subsingleton_spec_of_isArtinianRing_of_isLocalRing : Subsingleton (Spec (.of A)) := by
  refine ⟨fun x y ↦ PrimeSpectrum.ext ?_⟩
  have := x.isPrime
  have := y.isPrime
  have hx : x.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  have hy : y.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  rw [IsLocalRing.eq_maximalIdeal hx, IsLocalRing.eq_maximalIdeal hy]

/-- Over an artinian local ring `A` with residue field `k`, `X ⊗_A k ⟶ X` is a homeomorphism. -/
lemma isHomeomorph_pullback_fst_residue {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    IsHomeomorph (pullback.fst f (Spec.map (CommRingCat.ofHom (residue A)))) := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : Surjective q := by
    have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  rw [isHomeomorph_iff_isEmbedding_surjective]
  exact ⟨(pullback.fst f q).isClosedEmbedding.isEmbedding, (pullback.fst f q).surjective⟩

/-- **VI_A 0.4**: let `X` be a scheme over an artinian local ring `A`, and `g` a strictly rational
point of `X`, the image of a section `s : Spec A ⟶ X`. Then `s` is a closed immersion, so `g` is a
closed point, and its residue field is that of `Spec A` (`κ(g) = k`). -/
theorem isClosed_singleton_of_section_of_isArtinianRing {X : Scheme.{u}} (p : X ⟶ Spec (.of A))
    (s : Spec (.of A) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    IsClosedImmersion s ∧ IsClosed {s (closedPoint A)} ∧
      IsIso (s.residueFieldMap (closedPoint A)) := by
  have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have hs' : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id p s hs
  refine ⟨hs', ?_, residueFieldMap_isIso_of_isClosedImmersion s _⟩
  have h := s.isClosedEmbedding.isClosed_range
  have e : Set.range s = {s (closedPoint A)} := by
    ext y
    exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, Subsingleton.elim t (closedPoint A)]; rfl,
      fun hy ↦ ⟨closedPoint A, hy.symm⟩⟩
  rwa [e] at h

/-- Over an artinian local ring, the structure morphism `p` of an `A`-scheme induces an isomorphism
`k ⟶ κ(g)` on the residue field at a strictly rational point `g = s(c)`. -/
lemma isIso_residueFieldMap_of_section {X : Scheme.{u}} (p : X ⟶ Spec (.of A))
    (s : Spec (.of A) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    IsIso (p.residueFieldMap (s (closedPoint A : Spec (.of A)))) := by
  let c : Spec (.of A) := closedPoint A
  obtain ⟨-, -, hsi⟩ := isClosed_singleton_of_section_of_isArtinianRing p s hs
  have h1 := Scheme.residueFieldMap_comp s p c
  have key : ∀ f : Spec (.of A) ⟶ Spec (.of A), f = 𝟙 _ → IsIso (f.residueFieldMap c) := by
    rintro f rfl
    rw [Scheme.residueFieldMap_id]
    exact IsIso.id _
  have h2 : IsIso ((s ≫ p).residueFieldMap c) := key _ hs
  rw [h1] at h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hsi h2

/-- Two morphisms from the spectrum of a field `K` to `X` with the same image point, whose
composites with `p : X ⟶ Y` agree, are equal if `p` induces an isomorphism on the residue field at
that point. -/
lemma eq_of_comp_eq_of_isIso_residueFieldMap {K : Type u} [Field K] {X Y : Scheme.{u}} (p : X ⟶ Y)
    (t t' : Spec (.of K) ⟶ X) (ht : t (closedPoint K) = t' (closedPoint K))
    (hp : t ≫ p = t' ≫ p) [IsIso (p.residueFieldMap (t (closedPoint K)))] : t = t' := by
  apply (Scheme.SpecToEquivOfField K X).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  refine ⟨ht, ?_⟩
  have h1 := Scheme.descResidueField_stalkClosedPointTo_comp p t
  have h2 := Scheme.descResidueField_stalkClosedPointTo_comp p t'
  have key : ∀ (u u' : Spec (.of K) ⟶ Y) (h : u = u'),
      Scheme.descResidueField (Scheme.stalkClosedPointTo u) =
        (Y.residueFieldCongr (congrArg (fun v : Spec (.of K) ⟶ Y ↦ v (closedPoint K)) h)).hom ≫
          Scheme.descResidueField (Scheme.stalkClosedPointTo u') := by
    rintro u _ rfl
    simp [Scheme.residueFieldCongr_refl]
  change Scheme.descResidueField (Scheme.stalkClosedPointTo t) =
    (X.residueFieldCongr ht).hom ≫ Scheme.descResidueField (Scheme.stalkClosedPointTo t')
  rw [← cancel_epi (p.residueFieldMap (t (closedPoint K))), ← h1,
    Scheme.Hom.residueFieldMap_congr'_assoc, ← h2]
  exact key _ _ hp

/-- **VI_A 0.4**, second part: over an artinian local ring `A` with residue field `k`, two
sections `s`, `s'` of an `A`-scheme with the same image point agree after restriction to `Spec k`.
So `s ⊗_A k = s' ⊗_A k`, and (SGA) the translations by `s` and `s'` of a group, which are those of
`G ⊗_A k` on the same underlying space, depend only on the point. -/
theorem comp_residue_eq_of_section {X : Scheme.{u}} (p : X ⟶ Spec (.of A))
    (s s' : Spec (.of A) ⟶ X) (hs : s ≫ p = 𝟙 _) (hs' : s' ≫ p = 𝟙 _)
    (h : s (closedPoint A) = s' (closedPoint A)) :
    Spec.map (CommRingCat.ofHom (residue A)) ≫ s =
      Spec.map (CommRingCat.ofHom (residue A)) ≫ s' := by
  have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hq : q (closedPoint (ResidueField A)) = (closedPoint A : Spec (.of A)) :=
    Subsingleton.elim _ _
  have e : (q ≫ s) (closedPoint (ResidueField A)) = s (closedPoint A) := congrArg s hq
  have : IsIso (p.residueFieldMap ((q ≫ s) (closedPoint (ResidueField A)))) :=
    e.symm ▸ isIso_residueFieldMap_of_section p s hs
  refine eq_of_comp_eq_of_isIso_residueFieldMap p _ _ ?_ ?_
  · exact e.trans (h.trans (congrArg s' hq).symm)
  · rw [Category.assoc, Category.assoc, hs, hs']

/-- **VI_A 0.4.1**: let `X` be a scheme over an artinian local ring `A`, `g` a strictly rational
point (the image of a section `s`), and `A → A'` a homomorphism to an artinian local ring. Then
`X ⊗_A A'` has exactly one point over `g` (its residue field over `g` is `κ(g) ⊗_k κ' = κ'`). -/
theorem existsUnique_fst_eq_of_section {A' : Type u} [CommRing A'] [IsArtinianRing A']
    [IsLocalRing A'] (φ : A →+* A') {X : Scheme.{u}} (p : X ⟶ Spec (.of A))
    (s : Spec (.of A) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    ∃! z : ↥(pullback p (Spec.map (CommRingCat.ofHom φ))),
      pullback.fst p (Spec.map (CommRingCat.ofHom φ)) z = s (closedPoint A) := by
  have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A')
  let q := Spec.map (CommRingCat.ofHom φ)
  let c : Spec (.of A) := closedPoint A
  have hpi : IsIso (p.residueFieldMap (s c)) := isIso_residueFieldMap_of_section p s hs
  -- for a triplet over `s c`, the tensor product `κ(s c) ⊗ κ(y)` has one prime
  have hsub (T : Scheme.Pullback.Triplet p q) (hT : T.x = s c) : Subsingleton (Spec T.tensor) := by
    have : IsIso (p.residueFieldMap T.x) := hT ▸ hpi
    have : IsIso (Scheme.Pullback.Triplet.tensorInr T) :=
      inferInstanceAs (IsIso (pushout.inr _ _))
    have hinj : Function.Injective (Spec.map (Scheme.Pullback.Triplet.tensorInr T)) :=
      (Spec.map (Scheme.Pullback.Triplet.tensorInr T)).homeomorph.injective
    have : Subsingleton (Spec ((Spec (.of A')).residueField T.y)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum ((Spec (.of A')).residueField T.y)))
    exact ⟨fun a b ↦ hinj (Subsingleton.elim _ _)⟩
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := q) (s c)
    (closedPoint A') (Subsingleton.elim _ _)
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  apply Scheme.Pullback.carrierEquiv.injective
  refine Scheme.Pullback.carrierEquiv_eq_iff.mpr ⟨?_, ?_⟩
  · refine Scheme.Pullback.Triplet.ext ?_ (Subsingleton.elim _ _)
    exact hw.trans hz.symm
  · have := hsub (Scheme.Pullback.carrierEquiv z).1
      (show (Scheme.Pullback.carrierEquiv z).1.x = s c from hz)
    exact Subsingleton.elim _ _

/-- **VI_A 0.2**, first sentence: over an artinian local ring `A` with residue field `k`, a reduced
`A`-scheme is a `k`-scheme: a morphism from a reduced scheme to `Spec A` factors through
`Spec k`. -/
lemma exists_fac_residue_of_isReduced {X : Scheme.{u}} [IsReduced X] (f : X ⟶ Spec (.of A)) :
    ∃ h : X ⟶ Spec (.of (ResidueField A)), h ≫ Spec.map (CommRingCat.ofHom (residue A)) = f := by
  let φ : CommRingCat.of A ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop
  have hφ : ∀ a ∈ maximalIdeal A, φ.hom a = 0 := fun a ha ↦ by
    have hnil : IsNilpotent a := by
      obtain ⟨n, hn⟩ := (isNilpotent_and_fg_maximalIdeal (A := A)).1
      refine ⟨n, ?_⟩
      have : a ^ n ∈ maximalIdeal A ^ n := Ideal.pow_mem_pow ha n
      rw [hn] at this
      exact this
    exact (hnil.map φ.hom).eq_zero
  let ψ : CommRingCat.of (ResidueField A) ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom (Ideal.Quotient.lift (maximalIdeal A) φ.hom hφ)
  refine ⟨X.toSpecΓ ≫ Spec.map ψ, ?_⟩
  have hf : f = X.toSpecΓ ≫ Spec.map φ := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  rw [hf, Category.assoc, ← Spec.map_comp]
  rfl

/-- **VI_A 0.2**: over an artinian local ring `A` whose residue field `k` is perfect, `G_red` is a
`k`-group: it is the reduced subgroup scheme of the `k`-group `G ⊗_A k` (a closed subgroup
scheme `H` of `G ⊗_A k`, with an isomorphism `H ≅ G_red` over `G`). -/
theorem exists_reducedSubgroup_of_isArtinianRing [PerfectField (ResidueField A)]
    (G : Grp (Over (Spec (.of A)))) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds G.X.left)
    let q := Spec.map (CommRingCat.ofHom (residue A))
    ∃ (H : ClosedSubgroupScheme ((GroupScheme.baseChange q).obj G))
      (e : H.carrier.X.left ≅ I.subscheme),
      e.hom ≫ I.subschemeι = H.ι.hom.hom.left ≫ pullback.fst G.X.hom q := by
  intro I q
  let Gk := (GroupScheme.baseChange q).obj G
  let Ik := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds Gk.X.left)
  obtain ⟨H, eH, hH⟩ := exists_closedSubgroupScheme_reduction Gk
  have hH' : Ik.subschemeι = eH.hom.left ≫ H.ι.hom.hom.left := congrArg CommaMorphism.left hH
  let πG : Gk.X.left ⟶ G.X.left := pullback.fst G.X.hom q
  have : IsReduced Ik.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IsReduced I.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  -- `G_red ⊗ k_red ⟶ G_red`
  obtain ⟨a, ha⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support I
    (Ik.subschemeι ≫ πG)).2 (by simp [I])
  -- `G_red ⟶ (G ⊗ k)_red`
  obtain ⟨h', hh'⟩ := exists_fac_residue_of_isReduced (I.subschemeι ≫ G.X.hom)
  let d : I.subscheme ⟶ Gk.X.left := pullback.lift I.subschemeι h' hh'.symm
  have hd₁ : d ≫ πG = I.subschemeι := pullback.lift_fst _ _ _
  obtain ⟨b, hb⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support Ik
    d).2 (by simp [Ik])
  have : Mono πG := inferInstanceAs (Mono (pullback.fst G.X.hom q))
  have key : a ≫ d = Ik.subschemeι :=
    (cancel_mono πG).mp (by rw [Category.assoc, hd₁, ha])
  have key' : b ≫ a = 𝟙 I.subscheme := by
    rw [← cancel_mono I.subschemeι, Category.assoc, ha, ← Category.assoc, hb, Category.id_comp]
    exact hd₁
  let φ : Ik.subscheme ≅ I.subscheme :=
    { hom := a
      inv := b
      hom_inv_id := by
        rw [← cancel_mono Ik.subschemeι, Category.assoc, hb, Category.id_comp]
        exact key
      inv_hom_id := key' }
  refine ⟨H, (Over.forget _).mapIso eH.symm ≪≫ φ, ?_⟩
  have h3 : eH.inv.left ≫ Ik.subschemeι = H.ι.hom.hom.left := by
    refine (congrArg (eH.inv.left ≫ ·) hH').trans ?_
    rw [← Category.assoc, ← Over.comp_left, eH.inv_hom_id, Over.id_left, Category.id_comp]
  change eH.inv.left ≫ a ≫ I.subschemeι = _
  rw [ha, ← Category.assoc, h3]

/-- **VI_A 0.5.1**, over an artinian local ring: an irreducible group scheme is quasi-compact. -/
theorem compactSpace_of_irreducibleSpace_of_isArtinianRing (G : Grp (Over (Spec (.of A))))
    [IrreducibleSpace G.X.left] : CompactSpace G.X.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  let e := (isHomeomorph_pullback_fst_residue G.X.hom).homeomorph
  have : IrreducibleSpace Gk.X.left := (e.irreducibleSpace_iff).mpr inferInstance
  have : CompactSpace ↥(pullback G.X.hom q) := compactSpace_of_irreducibleSpace Gk.X
  exact e.compactSpace


/-- **VI_A 0.5.2**, over an artinian local ring: a subgroup scheme (a homomorphism which is an
immersion) is closed. Its base change to the residue field is closed, by the case of a field, and
`G ⊗_A k ⟶ G` is a homeomorphism. -/
theorem isClosedImmersion_of_isImmersion_of_isArtinianRing {H G : Grp (Over (Spec (.of A)))}
    (i : H ⟶ G) [IsImmersion i.hom.hom.left] : IsClosedImmersion i.hom.hom.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hsq := isPullback_pullback_map_left q i.hom.hom
  have : IsImmersion ((GroupScheme.baseChange q).map i).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) hsq inferInstance
  have hk : IsClosedImmersion ((GroupScheme.baseChange q).map i).hom.hom.left :=
    isClosedImmersion_of_isImmersion ((GroupScheme.baseChange q).map i)
  have hG := isHomeomorph_pullback_fst_residue G.X.hom
  have hH := isHomeomorph_pullback_fst_residue H.X.hom
  have hrange : Set.range i.hom.hom.left =
      pullback.fst G.X.hom q '' Set.range ((Over.pullback q).map i.hom.hom).left := by
    rw [← Set.range_comp, ← hH.surjective.range_comp]
    change Set.range ⇑(pullback.fst H.X.hom q ≫ i.hom.hom.left) =
      Set.range ⇑(((Over.pullback q).map i.hom.hom).left ≫ pullback.fst G.X.hom q)
    rw [hsq.w]
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [hrange]
  exact hG.isClosedMap _
    (((GroupScheme.baseChange q).map i).hom.hom.left.isClosedEmbedding).isClosed_range

/-- **VI_A 0.5**, over an artinian local ring: if `U` and `V` are dense open subsets of a group
scheme `G`, then `U V = G`. -/
theorem exists_mul_eq_of_dense_of_isArtinianRing (G : Over (Spec (.of A))) [GrpObj G]
    {U V : G.left.Opens} (hU : Dense (U : Set G.left)) (hV : Dense (V : Set G.left))
    (g : G.left) :
    ∃ p : (G ⊗ G).left, μ[G].left p = g ∧ (fst G G).left p ∈ U ∧ (snd G G).left p ∈ V := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (Over.pullback q).obj G
  have hG := isHomeomorph_pullback_fst_residue G.hom
  let e := hG.homeomorph
  let π := pullback.fst G.hom q
  have hU' : Dense ((π ⁻¹ᵁ U : Gk.left.Opens) : Set Gk.left) := by
    change Dense (e ⁻¹' (U : Set G.left))
    exact hU.preimage e.isOpenMap
  have hV' : Dense ((π ⁻¹ᵁ V : Gk.left.Opens) : Set Gk.left) := by
    change Dense (e ⁻¹' (V : Set G.left))
    exact hV.preimage e.isOpenMap
  obtain ⟨p', hp', hpU, hpV⟩ := exists_mul_eq_of_dense Gk hU' hV' (e.symm g)
  let φ := lift (pointsMulEquiv q G (Gk ⊗ Gk) (fst Gk Gk))
    (pointsMulEquiv q G (Gk ⊗ Gk) (snd Gk Gk))
  have hμ : μ[Gk].left ≫ π = φ.left ≫ μ[G].left := by
    have h1 : (pointsMulEquiv q G (Gk ⊗ Gk) μ[Gk]).left = μ[Gk].left ≫ π :=
      pointsMulEquiv_apply_left _ _ _ _
    have h2 : pointsMulEquiv q G (Gk ⊗ Gk) μ[Gk] = φ ≫ μ[G] := by
      have : μ[Gk] = fst Gk Gk * snd Gk Gk := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
      rw [this, map_mul, Hom.mul_def]
    rw [← h1, h2, Over.comp_left]
  refine ⟨φ.left p', ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← hμ, Scheme.Hom.comp_apply, hp']
    exact e.apply_symm_apply g
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, pointsMulEquiv_apply_left]
    exact hpU
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, pointsMulEquiv_apply_left]
    exact hpV

/-- A section of a morphism of schemes is a preimmersion. -/
lemma isPreimmersion_of_comp_eq_id {X Y : Scheme.{u}} (s : Y ⟶ X) (f : X ⟶ Y)
    (h : s ≫ f = 𝟙 Y) :
    IsPreimmersion s := by
  have : SurjectiveOnStalks (s ≫ f) := by rw [h]; infer_instance
  have : SurjectiveOnStalks s := SurjectiveOnStalks.of_comp s f
  refine ⟨Function.LeftInverse.isEmbedding (f := f) (fun y ↦ ?_) f.continuous s.continuous⟩
  rw [← Scheme.Hom.comp_apply, h]
  rfl

/-- **VI_A 0.3**, over an artinian local ring: a group scheme is separated. Its unit section is
closed: `Spec A` has one point, whose image is closed because it is so in `G ⊗_A k`. -/
theorem isSeparated_of_isArtinianRing (G : Grp (Over (Spec (.of A)))) : IsSeparated G.X.hom := by
  let : GrpObj (Over.mk G.X.hom) := (inferInstance : GrpObj G.X)
  rw [isSeparated_iff_isClosedImmersion_one]
  let η₀ := (η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left
  have hη : η₀ ≫ G.X.hom = 𝟙 _ := Over.w η[G.X]
  have := isPreimmersion_of_comp_eq_id η₀ G.X.hom hη
  change IsClosedImmersion η₀
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  -- the unit section over the residue field is closed
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  have hsep : IsSeparated Gk.X.hom := by
    have h := isSeparated_of_groupScheme_over_field Gk
    rw [Scheme.isSeparated_iff, ← terminal.comp_from Gk.X.hom] at h
    exact IsSeparated.of_comp (f := Gk.X.hom) (g := terminal.from (Spec (.of (ResidueField A))))
  let ηk := (η[Gk.X] : 𝟙_ (Over (Spec (.of (ResidueField A)))) ⟶ Gk.X).left
  have hηk : IsClosedImmersion ηk := by
    have : IsClosedImmersion (ηk ≫ Gk.X.hom) := by
      rw [show ηk ≫ Gk.X.hom = 𝟙 _ from Over.w η[Gk.X]]
      infer_instance
    exact IsClosedImmersion.of_comp ηk Gk.X.hom
  let πG : Gk.X.left ⟶ G.X.left := pullback.fst G.X.hom q
  have hcomm : ηk ≫ πG = (Functor.LaxMonoidal.ε (Over.pullback q)).left ≫
      pullback.fst (𝟙_ (Over (Spec (.of A)))).hom q ≫ η₀ := by
    have h := (isPullback_pullback_map_left q η[G.X]).w
    change (Functor.LaxMonoidal.ε (Over.pullback q) ≫ (Over.pullback q).map η[G.X]).left ≫
      pullback.fst G.X.hom q = _
    rw [Over.comp_left, Category.assoc, ← h]
  have hG : IsHomeomorph πG := isHomeomorph_pullback_fst_residue G.X.hom
  have hsub := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have hrange : Set.range η₀ = πG '' Set.range ηk := by
    obtain ⟨b⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨ηk b, ⟨b, rfl⟩, ?_⟩
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact congrArg η₀ (@Subsingleton.elim _ hsub _ _)
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
  rw [hrange]
  exact hG.isClosedMap _ hηk.isClosedEmbedding.isClosed_range

/-- **VI_A 0.3**, over an artinian local ring, in absolute form: the underlying scheme of a group
scheme is separated. -/
theorem isSeparated_left_of_isArtinianRing (G : Grp (Over (Spec (.of A)))) :
    G.X.left.IsSeparated := by
  have := isSeparated_of_isArtinianRing G
  rw [Scheme.isSeparated_iff, ← terminal.comp_from G.X.hom]
  infer_instance

section ConnectedComponents

variable (G : Grp (Over (Spec (.of A)))) [LocallyOfFiniteType G.X.hom]

/-- A homeomorphism maps connected components onto connected components. -/
lemma homeomorph_image_connectedComponent {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e '' connectedComponent x = connectedComponent (e x) := by
  rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
    e.image_connectedComponentIn (Set.mem_univ x), Set.image_univ_of_surjective e.surjective]

/-- **VI_A 2.4.1**, over an artinian local ring: every connected component of a group scheme
locally of finite type is irreducible. -/
theorem isIrreducible_connectedComponent_of_isArtinianRing (x : G.X.left) :
    IsIrreducible (connectedComponent x) := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  have : LocallyOfFiniteType Gk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  let e := (isHomeomorph_pullback_fst_residue G.X.hom).homeomorph
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← homeomorph_image_connectedComponent e y]
  exact (isIrreducible_connectedComponent Gk y).image _ e.continuous.continuousOn

/-- **VI_A 2.4.1**, over an artinian local ring: every connected component of a group scheme
locally of finite type is quasi-compact. -/
theorem isCompact_connectedComponent_of_isArtinianRing (x : G.X.left) :
    IsCompact (connectedComponent x) := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  have : LocallyOfFiniteType Gk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  let e := (isHomeomorph_pullback_fst_residue G.X.hom).homeomorph
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← homeomorph_image_connectedComponent e y]
  exact (isCompact_connectedComponent Gk y).image e.continuous

end ConnectedComponents

/-- `G ⊗_A k ⟶ G` sends the unit point to the unit point. -/
lemma pullback_fst_identityPoint (G : Grp (Over (Spec (.of A)))) (s : Spec (.of A)) :
    pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (residue A)))
      (identityPoint (ResidueField A)
        ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (residue A)))).obj G)) =
      (η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  let η₀ := (η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left
  let πG : Gk.X.left ⟶ G.X.left := pullback.fst G.X.hom q
  have hsub := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have hcomm : (η[Gk.X] : 𝟙_ _ ⟶ Gk.X).left ≫ πG =
      (Functor.LaxMonoidal.ε (Over.pullback q)).left ≫
        pullback.fst (𝟙_ (Over (Spec (.of A)))).hom q ≫ η₀ := by
    have h := (isPullback_pullback_map_left q η[G.X]).w
    change (Functor.LaxMonoidal.ε (Over.pullback q) ≫ (Over.pullback q).map η[G.X]).left ≫
      pullback.fst G.X.hom q = _
    rw [Over.comp_left, Category.assoc, ← h]
  change ((η[Gk.X] : 𝟙_ _ ⟶ Gk.X).left ≫ πG) _ = _
  rw [hcomm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact congrArg η₀ (@Subsingleton.elim _ hsub _ _)

/-- `G ⊗_A k ⟶ G` maps the connected component of the unit onto that of `G`. -/
lemma image_connectedComponent_identityPoint (G : Grp (Over (Spec (.of A))))
    (s : Spec (.of A)) :
    pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (residue A))) ''
      connectedComponent (identityPoint (ResidueField A)
        ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (residue A)))).obj G)) =
      connectedComponent ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s) := by
  let e := (isHomeomorph_pullback_fst_residue G.X.hom).homeomorph
  rw [← pullback_fst_identityPoint G s]
  exact homeomorph_image_connectedComponent e _

/-- **VI_A 2.1.1**, over an artinian local ring `A` with residue field `k`: the neutral component
is geometrically connected. For every extension `K` of `k`, the inverse image in
`G ⊗_A K = (G ⊗_A k) ⊗_k K` of the connected component of the unit point of `G` is the connected
component of the unit point of `G ⊗_A K`. -/
theorem preimage_connectedComponent_of_isArtinianRing (G : Grp (Over (Spec (.of A))))
    (s : Spec (.of A)) (K : Type u) [Field K] [Algebra (ResidueField A) K] :
    let Gk := (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (residue A)))).obj G
    extendFst Gk K ⁻¹' (pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (residue A))) ⁻¹'
        connectedComponent ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s)) =
      connectedComponent (identityPoint K (extend Gk K)) := by
  intro Gk
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let η₀ := (η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left
  let πG : Gk.X.left ⟶ G.X.left := pullback.fst G.X.hom q
  have hG : IsHomeomorph πG := isHomeomorph_pullback_fst_residue G.X.hom
  let e := hG.homeomorph
  have hsub := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  -- the projection sends the unit point to the unit point
  have hcomm : (η[Gk.X] : 𝟙_ _ ⟶ Gk.X).left ≫ πG =
      (Functor.LaxMonoidal.ε (Over.pullback q)).left ≫
        pullback.fst (𝟙_ (Over (Spec (.of A)))).hom q ≫ η₀ := by
    have h := (isPullback_pullback_map_left q η[G.X]).w
    change (Functor.LaxMonoidal.ε (Over.pullback q) ≫ (Over.pullback q).map η[G.X]).left ≫
      pullback.fst G.X.hom q = _
    rw [Over.comp_left, Category.assoc, ← h]
  have hpt : πG (identityPoint (ResidueField A) Gk) = η₀ s := by
    change ((η[Gk.X] : 𝟙_ _ ⟶ Gk.X).left ≫ πG) _ = _
    rw [hcomm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg η₀ (@Subsingleton.elim _ hsub _ _)
  have h1 : πG ⁻¹' connectedComponent (η₀ s) =
      connectedComponent (identityPoint (ResidueField A) Gk) := by
    rw [← hpt]
    have h := homeomorph_image_connectedComponent e (identityPoint (ResidueField A) Gk)
    change _ = _ at h
    rw [show (πG : Gk.X.left → G.X.left) = e from rfl, ← h,
      Set.preimage_image_eq _ e.injective]
  change extendFst Gk K ⁻¹' (πG ⁻¹' connectedComponent (η₀ s)) = _
  rw [h1]
  exact preimage_connectedComponent Gk K

/-- **VI_A 2.4 (i)**, over an artinian local ring, for `G` locally of finite type: `G⁰ ⊗_A k` is
geometrically irreducible. For every extension `K` of `k`, the inverse image in
`(G ⊗_A k) ⊗_k K` of the connected component of the unit point is irreducible. (That `G⁰` itself
is irreducible and quasi-compact is 2.4.1.) -/
theorem isIrreducible_preimage_connectedComponent_of_isArtinianRing (G : Grp (Over (Spec (.of A))))
    [LocallyOfFiniteType G.X.hom] (s : Spec (.of A)) (K : Type u) [Field K]
    [Algebra (ResidueField A) K] :
    let Gk := (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (residue A)))).obj G
    IsIrreducible (extendFst Gk K ⁻¹'
      (pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (residue A))) ⁻¹'
        connectedComponent ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s))) := by
  intro Gk
  rw [preimage_connectedComponent_of_isArtinianRing G s K]
  have : LocallyOfFiniteType Gk.X.hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd G.X.hom (Spec.map (CommRingCat.ofHom (residue A)))))
  have : LocallyOfFiniteType (extend Gk K).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Gk.X.hom _))
  exact isIrreducible_connectedComponent (extend Gk K) _

end SGA.SGA3.ExposeVIA
