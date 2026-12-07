/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Picard.IntegralSubscheme
import SGA.SGA2.ExposeXIV.DepthFieldExtension
import SGA.SGA2.ExposeXIV.EtaleDepthOfScheme
import SGA.SGA2.ExposeXIV.RelativeSemiPurity
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.DenseSmoothOpen

/-!
# SGA 2, XIV.1.10: cohomological semi-purity for smooth schemes over a field

Let `X` be a smooth scheme over a field `k`, and `Y` a closed subset of `X` of codimension `≥ c`. This means that the local
rings of `X` at the points of `Y` have dimension `≥ c`.

* `hasEtaleDepthComplex_of_codim`: let `K` be a complex on `Spec k` in degrees `≥ a`, whose cohomology sheaves are torsion,
  of orders which are not zero in `k`. The inverse image of `K` on `X` has étale `Y`-depth `≥ a + 2c`.
* `hasSchemeEtaleDepth_of_codim` (XIV.1.10, the inequality `≥`): `X` has étale `Y`-depth `≥ 2c` for the prime numbers which
  are not zero in `k`.

Proof. First let `k` be perfect. The reduced scheme `Y` contains a nonempty open part which is smooth over `k`. Along this
part the depth is known. Remove it from `Y`, and go on with what is left. For any field, pass to an algebraic closure.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated
open TopologicalSpace (Closeds NoetherianSpace)
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Strata

variable {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}

/-- An inverse image `f^* C` is in degrees `≥ m` if `C` is so near the points of the image of `f`. -/
theorem isGE_inverseImage_of_forall_opens {W : Scheme.{u}} (f : W ⟶ X) {C : EtaleDerived X} {m : ℤ}
    (h : ∀ w : W, ∃ V : X.Opens, f w ∈ V ∧ ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj C).IsGE m) :
    ((etaleAbelianDerivedInverseImage.{u, 0} f).obj C).IsGE m := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  let G := (DerivedCategory.homologyFunctor _ i).obj C
  suffices hG : IsZero ((smallEtalePullbackAb f).obj G) from
    (hG.of_iso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb f).app G)).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} f) i).app C)
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun ξ ↦ ?_
  obtain ⟨V, hV, hC⟩ := h (geomPoint ξ)
  obtain ⟨s', hs'⟩ := exists_lift_opens_of_closedPoint_mem V (ξ.hom ≫ f)
    ((Scheme.Hom.comp_apply ξ.hom f _).symm ▸ hV)
  have h₂ : IsZero ((etaleAbelianInverseImage.{u, 0} V.ι).obj G) :=
    (DerivedCategory.isZero_of_isGE _ m i hi).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} V.ι) i).symm.app C)
  have h₃ : IsZero ((smallEtalePullbackAb V.ι).obj G) :=
    h₂.of_iso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb V.ι).symm.app G)
  have h₄ : IsZero ((smallEtaleStalkAb (s' ≫ V.ι)).obj G) :=
    ((smallEtaleStalkAb s').map_isZero h₃).of_iso ((smallEtaleStalkPullbackAbIso V.ι s').symm.app G)
  rw [hs'] at h₄
  exact h₄.of_iso ((smallEtaleStalkPullbackAbIso f ξ.hom).app G)

/-- Let `Y'` be a closed part of `Y`, with complement `V'`, and let `V` be an open subset which contains `Y - Y'`. If the
depth is `≥ n` along `Y'`, and `≥ n` along `Y ∩ V` on `V`, then it is `≥ n` along `Y`. -/
theorem HasEtaleDepthComplex.of_strata_openCover {V' : X.Opens} (hUV : U ≤ V') {n : ℤ}
    (h₁ : HasEtaleDepthComplex V' K n) (V : X.Opens) (hV : ∀ x ∈ V', x ∉ U → x ∈ V)
    (h₂ : HasEtaleDepthComplex (V.ι ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K) n) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  obtain ⟨κ, g', h', hκ, hT'⟩ := exists_openUnit_fac_cone hUV K hT
  obtain ⟨v', w', hT''⟩ := exists_distTriang_etale hT V.ι
  have hC : ((etaleAbelianDerivedInverseImage.{u, 0} V'.ι).obj C).IsGE (n - 1) := by
    refine isGE_inverseImage_of_forall_opens V'.ι fun x ↦ ?_
    by_cases hx : V'.ι x ∈ U
    · exact ⟨U, hx, DerivedCategory.TStructure.t.isGE_of_isZero (isZero_inverseImage_cone hT) (n - 1)⟩
    · exact ⟨V, hV _ x.2 hx, h₂ _ _ hT''⟩
  have h₃ : IsCoconnected DerivedCategory.TStructure.t κ (n - 1) := isCoconnected_of_distTriang hT'
    (isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} V'.ι _ (n - 1) hC)
  have h₄ := h₁.comp h₃
  rw [hκ] at h₄
  exact h₄

end Strata

/-! ### Perfect fields -/

section Perfect

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}

/-- A nonempty closed subset `Y` of a scheme locally of finite type over a perfect field: there are a scheme `Z` smooth over
`k`, an open subset `V` of `X` which meets `Y`, and a closed immersion of `Z` in `V` with image `Y ∩ V`. -/
theorem exists_smooth_part (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (Y : Closeds X) (hY : (Y : Set X).Nonempty) :
    ∃ (V : X.Opens) (Z : Scheme.{u}) (i : Z ⟶ V.toScheme), ((Y : Set X) ∩ V).Nonempty ∧ IsClosedImmersion i ∧
      Smooth (i ≫ V.ι ≫ p) ∧ Set.range i = V.ι ⁻¹' (Y : Set X) := by
  let T := (vanishingIdeal Y).subscheme
  let j : T ⟶ X := (vanishingIdeal Y).subschemeι
  have hr : Set.range j = Y := Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Y
  have hred : IsReduced T := Scheme.IdealSheafData.isReduced_vanishingIdeal_subscheme Y
  have hji : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (vanishingIdeal Y).subschemeι)
  have hjf : IsFinite j := inferInstance
  have hj : LocallyOfFiniteType j := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType j).1 hjf |>.2
  have hjp : LocallyOfFiniteType (j ≫ p) := MorphismProperty.comp_mem @LocallyOfFiniteType j p hj ‹_›
  obtain ⟨O, hO, hOs⟩ := (geometricallyReduced_iff_exists_dense_open_smooth (j ≫ p)).1
    (geometricallyReduced_of_isReduced (j ≫ p))
  obtain ⟨V, hV, hVO⟩ := j.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.1 O.2
  let V' : X.Opens := ⟨V, hV⟩
  have hjV : j ⁻¹ᵁ V' = O := TopologicalSpace.Opens.ext hVO
  have hT : Nonempty T := by
    obtain ⟨y, hy⟩ := hY
    rw [← hr] at hy
    exact ⟨hy.choose⟩
  refine ⟨V', (j ⁻¹ᵁ V').toScheme, j ∣_ V', ?_, inferInstance, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hO.nonempty
    refine ⟨j t, ?_, ?_⟩
    · rw [← hr]
      exact ⟨t, rfl⟩
    · have h₁ : t ∈ j ⁻¹ᵁ V' := hjV ▸ ht
      exact h₁
  · have h₁ : (j ∣_ V') ≫ V'.ι ≫ p = (j ⁻¹ᵁ V').ι ≫ j ≫ p := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    rw [h₁, hjV]
    exact hOs
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      change V'.ι ((j ∣_ V') t) ∈ (Y : Set X)
      rw [← hr]
      refine ⟨(j ⁻¹ᵁ V').ι t, ?_⟩
      have h₁ := congr($(morphismRestrict_ι j V') t)
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h₁.symm.trans (Scheme.Hom.comp_apply _ _ _))
    · intro hx
      have hx' : V'.ι x ∈ (Y : Set X) := hx
      rw [← hr] at hx'
      obtain ⟨t, ht⟩ := hx'
      have htV : t ∈ j ⁻¹ᵁ V' := by
        change j t ∈ V'
        rw [ht]
        exact x.2
      refine ⟨⟨t, htV⟩, V'.ι.injective ?_⟩
      have h₁ := congr($(morphismRestrict_ι j V') ⟨t, htV⟩)
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h₁.trans ((Scheme.Hom.comp_apply _ _ _).trans ht))

/-- The theorem over a perfect field, for a noetherian `X`. -/
theorem hasEtaleDepthComplex_of_codim_noetherian (p : X ⟶ Spec (.of k)) [Smooth p] [NoetherianSpace X]
    {K : EtaleDerived (Spec (.of k))} {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion (Spec (.of k)) K) (c : ℕ)
    (Y : Closeds X) (hc : ∀ y ∈ Y, (c : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasEtaleDepthComplex Y.compl ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
    rcases (Y : Set X).eq_empty_or_nonempty with hY | hY
    · have hU : (Y.compl : X.Opens) = ⊤ := by
        apply TopologicalSpace.Opens.ext
        change ((Y : Set X))ᶜ = Set.univ
        rw [hY, Set.compl_empty]
      refine hasEtaleDepthComplex_of_openCover fun x hx ↦ ?_
      rw [hU] at hx
      exact absurd trivial hx
    · obtain ⟨V, Z, i, hne, hi, hs, hr⟩ := exists_smooth_part p Y hY
      let Y' : Closeds X := ⟨(Y : Set X) \ V, Y.isClosed.sdiff V.isOpen⟩
      have hlt : Y' < Y := by
        refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun h ↦ ?_
        obtain ⟨x, hxY, hxV⟩ := hne
        have h₁ : x ∈ (Y' : Set X) := by
          rw [h]
          exact hxY
        exact h₁.2 hxV
      have h₁ := ih Y' hlt fun y hy ↦ hc y (hlt.le hy)
      have hUV : (Y.compl : X.Opens) ≤ Y'.compl := fun x hx hx' ↦ hx (hlt.le hx')
      refine HasEtaleDepthComplex.of_strata_openCover hUV h₁ V (fun x hx hx' ↦ ?_) ?_
      · have hxY : x ∈ (Y : Set X) := not_not.1 hx'
        by_contra hxV
        exact hx ⟨hxY, hxV⟩
      · have h₂ := hasEtaleDepthComplex_of_smooth_pair_field (U := V.ι ⁻¹ᵁ Y.compl) (V.ι ≫ p) i c (fun z ↦ by
          rw [ringKrullDim_stalk_opens V (i z)]
          refine hc _ ?_
          have h₃ : i z ∈ V.ι ⁻¹' (Y : Set X) := hr ▸ ⟨z, rfl⟩
          exact h₃) (by
          rw [hr]
          rfl) hK ht
        exact h₂.of_iso ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} V.ι p (V.ι ≫ p) rfl).app K)

/-- The theorem over a perfect field. -/
theorem hasEtaleDepthComplex_of_codim_perfect (p : X ⟶ Spec (.of k)) [Smooth p] {U : X.Opens}
    {K : EtaleDerived (Spec (.of k))} {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion (Spec (.of k)) K) (c : ℕ)
    (hc : ∀ y, y ∉ U → (c : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  have hX : IsLocallyNoetherian X := isLocallyNoetherian_of_smooth_field p
  refine hasEtaleDepthComplex_of_openCover fun x _ ↦ ?_
  obtain ⟨V, hV, hxV⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨V, hV, hxV⟩
  have hVa : IsAffine V.toScheme := hV
  have hVn : IsNoetherian V.toScheme := ⟨⟩
  let Y : Closeds V.toScheme := (V.ι ⁻¹ᵁ U).compl
  have hY : Y.compl = V.ι ⁻¹ᵁ U := TopologicalSpace.Opens.ext (compl_compl _)
  have h₁ := hasEtaleDepthComplex_of_codim_noetherian (V.ι ≫ p) hK ht c Y fun y hy ↦ by
    rw [ringKrullDim_stalk_opens V y]
    exact hc _ hy
  rw [hY] at h₁
  exact ⟨V, hxV, h₁.of_iso ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} V.ι p (V.ι ≫ p) rfl).app K)⟩

end Perfect

/-! ### Any field -/

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **Semi-purity** for complexes: let `p : X ⟶ Spec k` be smooth, and `U` an open subset of `X` with complement `Y`. Suppose
that the local rings of `X` at the points of `Y` have dimension `≥ c`. Let `K` be a complex on `Spec k` in degrees `≥ a`,
whose cohomology sheaves are torsion, of orders which are not zero in `k`. Then the inverse image of `K` on `X` has étale
`Y`-depth `≥ a + 2c`. -/
theorem hasEtaleDepthComplex_of_codim (p : X ⟶ Spec (.of k)) [Smooth p] {U : X.Opens} {K : EtaleDerived (Spec (.of k))}
    {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion (Spec (.of k)) K) (c : ℕ)
    (hc : ∀ y, y ∉ U → (c : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  have hX : IsLocallyNoetherian X := isLocallyNoetherian_of_smooth_field p
  let L := AlgebraicClosure k
  let s : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let X' := pullback s p
  let f : X' ⟶ X := pullback.snd s p
  let p' : X' ⟶ Spec (.of L) := pullback.fst s p
  have sq : IsPullback p' f s p := IsPullback.of_hasPullback s p
  have hs : Flat s := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  have hf : Flat f := MorphismProperty.of_isPullback sq inferInstance
  have hp' : Smooth p' := MorphismProperty.of_isPullback sq.flip inferInstance
  let K' := (etaleAbelianDerivedInverseImage.{u, 0} s).obj K
  have hc' : ∀ y, y ∉ f ⁻¹ᵁ U → (c : WithBot ℕ∞) ≤ ringKrullDim (X'.presheaf.stalk y) := by
    intro y hy
    refine (hc (f y) hy).trans ?_
    let : Algebra (X.presheaf.stalk (f y)) (X'.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
    have h₁ : Module.Flat (X.presheaf.stalk (f y)) (X'.presheaf.stalk y) := Flat.stalkMap f y
    have h₂ : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (X'.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
    have h₃ : Module.FaithfullyFlat (X.presheaf.stalk (f y)) (X'.presheaf.stalk y) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact ringKrullDim_le_of_faithfullyFlat _ _
  have h₁ := hasEtaleDepthComplex_of_codim_perfect p' (isGE_derivedInverseImage s K a hK) (ht.inverseImage s s) c hc'
  have e : (etaleAbelianDerivedInverseImage.{u, 0} p').obj K' ≅
      (etaleAbelianDerivedInverseImage.{u, 0} f).obj ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) :=
    ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} p' s (p' ≫ s) rfl).symm ≪≫
      etaleAbelianDerivedInverseImageCompIso'.{u, 0} f p (p' ≫ s) sq.w).app K
  have hqc : QuasiCompact U.ι := inferInstance
  exact (hasEtaleDepthComplex_inverseImage_iff_of_field sq (isGE_derivedInverseImage p K a hK)
    (ht.inverseImage (𝟙 _) p)).1 (h₁.of_iso e)

/-- An additive functor sends an object killed by `n` to an object killed by `n`. -/
theorem zsmul_id_map_eq_zero {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (Φ : C ⥤ D)
    [Φ.Additive] {A : C} {n : ℤ} (h : n • 𝟙 A = 0) : n • 𝟙 (Φ.obj A) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_zsmul, h, Functor.map_zero]

/-- The constant sheaf `ℤ/ℓ` on a scheme is torsion of order `ℓ`. -/
theorem hasInvertibleTorsion_constComplex (S : Scheme.{u}) (ℓ : ℕ) (hℓ : 0 < ℓ) (hu : IsUnit (ℓ : Γ(S, ⊤))) :
    HasInvertibleTorsion S (constComplex S (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) := by
  intro q
  let A := AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))
  have hA : (ℓ : ℤ) • 𝟙 A = 0 := by
    ext x
    obtain ⟨x⟩ := x
    change (ℓ : ℤ) • x = 0
    simp
  have h₁ : (ℓ : ℤ) • 𝟙 ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_zsmul, hA, Functor.map_zero]
  let F := (DerivedCategory.homologyFunctor _ q).obj (constComplex S A)
  have h₂ : (ℓ : ℤ) • 𝟙 F = 0 :=
    zsmul_id_map_eq_zero (DerivedCategory.singleFunctor _ 0 ⋙ DerivedCategory.homologyFunctor _ q) h₁
  intro V x
  refine ⟨⊤, Scheme.smallEtaleTopology S |>.top_mem V, fun Z g _ ↦ ⟨ℓ, ⟨hℓ, hu⟩, ?_⟩⟩
  have h₄ := (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff F (ℓ : ℤ)).1 h₂ (Opposite.op Z) (F.obj.map g.op x)
  rwa [natCast_zsmul] at h₄

/-- The inverse image of a constant complex. -/
def constComplexInverseImageIso {X S : Scheme.{u}} (f : X ⟶ S) (A : AddCommGrpCat.{u + 1}) :
    (etaleAbelianDerivedInverseImage.{u, 0} f).obj (constComplex S A) ≅ constComplex X A :=
  derivedInverseImageSheafIso f _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso ((smallEtalePullbackAbConstantIso f).app A)

/-- **XIV.1.10**, the inequality `≥`, for `X` smooth over a field `k`: let `U` be an open subset of `X` with complement `Y`.
Suppose that the local rings of `X` at the points of `Y` have dimension `≥ c`; this means `codim(Y, X) ≥ c`. Then `X` has
étale `Y`-depth `≥ 2c` for the set of the prime numbers which are not zero in `k`.

The case of regular excellent schemes of characteristic zero is not treated. -/
theorem hasSchemeEtaleDepth_of_codim (p : X ⟶ Spec (.of k)) [Smooth p] {U : X.Opens} (c : ℕ)
    (hc : ∀ y, y ∉ U → (c : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasSchemeEtaleDepth U {ℓ | (ℓ : k) ≠ 0} (2 * c) := by
  intro ℓ hℓ hp
  have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
    have h₁ := (isUnit_iff_ne_zero.2 hℓ).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    rwa [map_natCast] at h₁
  have hK : (constComplex (Spec (.of k)) (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))).IsGE 0 :=
    inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (Scheme.smallEtaleTopology (Spec (.of k))) AddCommGrpCat.{u + 1}).obj _)) 0)
  have h₁ := hasEtaleDepthComplex_of_codim p hK (hasInvertibleTorsion_constComplex _ ℓ hp.pos hu) c hc
  rw [zero_add] at h₁
  exact h₁.of_iso (constComplexInverseImageIso p _)

end Field

end SGA.SGA2.ExposeXIV
