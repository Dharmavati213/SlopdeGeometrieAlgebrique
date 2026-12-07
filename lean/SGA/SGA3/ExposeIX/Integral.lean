/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.InvariantIntegralCohomology
import SGA.SGA3.ExposeIX.Loci

/-!
# SGA 3, Exposé IX, 3.1: cohomology of groups of multiplicative type over an affine base

* `IsMultiplicativeType.exists_affine_family`: over an affine base, a group of multiplicative type is split by finitely many
  flat affine schemes which cover the base.
* `exists_isInvariantIntegral`: a group of multiplicative type `Spec A` over `Spec R` has an invariant integral.
* 3.1: `isZero_cohomology`. SGA compares the cohomology with that of a faithfully flat base change. We descend the invariant
  integral instead: it is unique, so it exists over `R` if it exists over a faithfully flat `R`-algebra.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme

namespace SGA.SGA3.ExposeIX

section Family

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- Every quasi-compact scheme is covered by an affine scheme which is flat over it. -/
lemma exists_affine_cover (X : Scheme.{u}) [CompactSpace X] : ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X),
    Flat f ∧ Surjective f := by
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  have : IsAffine (∐ 𝒰.X) := inferInstance
  have : Surjective (Sigma.desc 𝒰.f) := inferInstance
  have : Flat (Sigma.desc 𝒰.f) := inferInstance
  exact ⟨Γ(∐ 𝒰.X, ⊤), (∐ 𝒰.X).isoSpec.inv ≫ Sigma.desc 𝒰.f, inferInstance, inferInstance⟩

/-- Over an affine base, a group of multiplicative type is split by finitely many flat affine schemes which cover the
base. -/
theorem IsMultiplicativeType.exists_affine_family [CompactSpace S] (h : IsMultiplicativeType G) :
    ∃ (K : Type u) (_ : Finite K) (R' : K → CommRingCat.{u}) (f : ∀ k, Spec (R' k) ⟶ S) (M : K → Type u)
      (_ : ∀ k, CommGroup (M k)), (∀ k, Flat (f k)) ∧ (∀ s : S, ∃ k, s ∈ Set.range (f k)) ∧
        ∀ k, IsSplitBy ((GroupScheme.baseChange (f k)).obj G) (M k) := by
  have h' (s : S) : ∃ (B : S.Opens) (R' : CommRingCat.{u}) (f : Spec R' ⟶ S) (M : Type u) (_ : CommGroup M), s ∈ B ∧
      Flat f ∧ (B : Set S) ⊆ Set.range f ∧ IsSplitBy ((GroupScheme.baseChange f).obj G) M := by
    obtain ⟨U, S', f, hs, _, _, _, M, _, hM⟩ := h s
    obtain ⟨_, ⟨(B : S.Opens), hB, rfl⟩, hsB, hBU⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hs U.isOpen
    have hBU' : B ≤ U := hBU
    have : IsAffine B := hB
    let p : pullback f (S.homOfLE hBU') ⟶ B := pullback.snd _ _
    have : CompactSpace ↥(pullback f (S.homOfLE hBU')) := QuasiCompact.compactSpace_of_compactSpace p
    obtain ⟨R', g, _, _⟩ := exists_affine_cover (pullback f (S.homOfLE hBU'))
    refine ⟨B, R', g ≫ p ≫ B.ι, M, inferInstance, hsB, inferInstance, ?_, ?_⟩
    · intro b hb
      obtain ⟨y, hy⟩ := (g ≫ p).surjective ⟨b, hb⟩
      refine ⟨y, ?_⟩
      rw [← Category.assoc, Scheme.Hom.comp_apply, hy]
      rfl
    · refine IsSplitBy.of_comp (f := f ≫ U.ι) hM (g ≫ pullback.fst _ _) ?_
      simp only [p, Category.assoc]
      rw [pullback.condition_assoc, Scheme.homOfLE_ι]
  choose B R' f M hM hsB hf hB hG using h'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ (B s : Set S)) (fun s ↦ (B s).isOpen)
    fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hsB s⟩
  refine ⟨t, inferInstance, fun k ↦ R' k, fun k ↦ f k, fun k ↦ M k, fun k ↦ hM k, fun k ↦ hf k, fun s ↦ ?_,
    fun k ↦ hG k⟩
  obtain ⟨x, hx, hxs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
  exact ⟨⟨x, hx⟩, hB x hxs⟩

end Family

section Integral

open TensorProduct

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

variable (R A) in
/-- The affine group scheme of a Hopf algebra, as a bundled group scheme. -/
noncomputable abbrev specGrp : Grp (Over (Spec (.of R))) := Grp.mk ((Spec (.of A)).asOver (Spec (.of R)))

section Points

variable {S : Scheme.{u}}

/-- Isomorphic schemes have the same points with values in a group scheme. -/
noncomputable def precompMulEquiv {T T' : Over S} (i : T ≅ T') (G : Over S) [GrpObj G] : (T' ⟶ G) ≃* (T ⟶ G) where
  toFun x := i.hom ≫ x
  invFun x := i.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := MonObj.comp_mul _ _ _

/-- Isomorphic group schemes have the same points. -/
noncomputable def postcompMulEquiv {G H : Grp (Over S)} (e : G ≅ H) (T : Over S) : (T ⟶ G.X) ≃* (T ⟶ H.X) where
  toFun x := x ≫ e.hom.hom.hom
  invFun x := x ≫ e.inv.hom.hom
  left_inv x := by
    have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h).trans (Category.comp_id _))
  right_inv x := by
    have h : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h).trans (Category.comp_id _))
  map_mul' x y := MonObj.mul_comp _ _ _

end Points

variable {R' : Type u} [CommRing R'] [Algebra R R'] {M : Type u} [CommGroup M]

section Characters

variable (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]

/-- The spectrum of an `R'`-algebra, as a scheme over `Spec R`. -/
noncomputable def specTowerIso : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj
    ((Spec (.of B)).asOver (Spec (.of R'))) ≅ (Spec (.of B)).asOver (Spec (.of R)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R' B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))
    rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq R R' B])

variable (e : (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj (specGrp R A) ≅
  Grp.mk (diagonalizableGroup (Spec (.of R')) M))

/-- The points of `Spec A` with values in an `R'`-algebra, as points of the base change to `R'`. -/
noncomputable def basePoints : WithConv (A →ₐ[R] B) ≃* (((Spec (.of B)).asOver (Spec (.of R'))) ⟶
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj (specGrp R A).X) :=
  (Spec.mapMulEquiv (R := R) (S := A) (T := B)).trans ((precompMulEquiv (specTowerIso (R := R) (R' := R') B)
    ((Spec (.of A)).asOver (Spec (.of R)))).trans (GroupScheme.pointsMulEquiv
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ((Spec (.of A)).asOver (Spec (.of R))) _).symm)

/-- The characters defined by the points of `Spec A` with values in an `R'`-algebra. -/
noncomputable def pointCharacters : WithConv (A →ₐ[R] B) ≃* (M →* Bˣ) :=
  (basePoints B).trans ((postcompMulEquiv e _).trans ((diagonalizableGroupPoints (M := M)
    ((Spec (.of B)).asOver (Spec (.of R')))).trans
      (MulEquiv.monoidHomCongrRight (Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.toMulEquiv))))

variable {B} {B' : Type u} [CommRing B'] [Algebra R' B'] [Algebra R B'] [IsScalarTower R R' B'] (φ : B →ₐ[R'] B')

/-- The morphism of spectra defined by a homomorphism of `R'`-algebras. -/
noncomputable abbrev specAlgHom : (Spec (.of B')).asOver (Spec (.of R')) ⟶ (Spec (.of B)).asOver (Spec (.of R')) :=
  Over.homMk (V := (Spec (.of B)).asOver (Spec (.of R'))) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R' B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R' B'))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap)

lemma basePoints_comp (x : WithConv (A →ₐ[R] B)) :
    basePoints B' (WithConv.toConv ((φ.restrictScalars R).comp x.ofConv)) = specAlgHom φ ≫ basePoints B x := by
  refine (GroupScheme.pointsMulEquiv (Spec.map (CommRingCat.ofHom (algebraMap R R')))
    ((Spec (.of A)).asOver (Spec (.of R))) _).injective ?_
  refine (MulEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (MulEquiv.apply_symm_apply _ _)).symm
  ext1
  change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom ((φ.restrictScalars R).comp x.ofConv).toRingHom) =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ 𝟙 _ ≫ Spec.map (CommRingCat.ofHom x.ofConv.toRingHom)
  rw [Category.id_comp, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma pointCharacters_comp (x : WithConv (A →ₐ[R] B)) (m : M) :
    (pointCharacters B' e (WithConv.toConv ((φ.restrictScalars R).comp x.ofConv)) m : B') =
      φ (pointCharacters B e x m : B) := by
  let y : (Spec (.of B)).asOver (Spec (.of R')) ⟶ diagonalizableGroup (Spec (.of R')) M :=
    basePoints B x ≫ e.hom.hom.hom
  have h1 : pointCharacters B' e (WithConv.toConv ((φ.restrictScalars R).comp x.ofConv)) =
      (MulEquiv.monoidHomCongrRight (Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of B')).commRingCatIsoToRingEquiv.toMulEquiv))
          (diagonalizableGroupPoints _ (specAlgHom φ ≫ y)) := by
    change (MulEquiv.monoidHomCongrRight _) (diagonalizableGroupPoints _
      (basePoints B' (WithConv.toConv ((φ.restrictScalars R).comp x.ofConv)) ≫ e.hom.hom.hom)) = _
    rw [basePoints_comp]
    exact congrArg (fun z : (Spec (.of B')).asOver (Spec (.of R')) ⟶ diagonalizableGroup (Spec (.of R')) M ↦
      (MulEquiv.monoidHomCongrRight (Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of B')).commRingCatIsoToRingEquiv.toMulEquiv))
          (diagonalizableGroupPoints ((Spec (.of B')).asOver (Spec (.of R'))) z)) (Category.assoc _ _ _)
  rw [h1, diagonalizableGroupPoints_comp]
  have h2 := congr(($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom))).hom
    (Units.val (α := Γ(Spec (.of B), ⊤)) (diagonalizableGroupPoints ((Spec (.of B)).asOver (Spec (.of R'))) y m)))
  exact h2

end Characters

/-- If the base change of `Spec A` to `R'` is isomorphic to `D(M)`, there is an invariant integral on `A` with values in
`R'`. -/
theorem exists_isInvariantIntegral_of_isSplitBy
    (h : IsSplitBy ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj (specGrp R A)) M) :
    ∃ J : A →ₗ[R] R', IsInvariantIntegral J := by
  obtain ⟨e⟩ := h
  exact IsInvariantIntegral.exists_of_characters (fun B _ _ _ _ ↦ pointCharacters B e)
    fun B B' _ _ _ _ _ _ _ _ φ x m ↦ pointCharacters_comp e φ x m

/-- An affine group `Spec A` of multiplicative type over `Spec R` has an invariant integral. -/
theorem exists_isInvariantIntegral (h : IsMultiplicativeType (specGrp R A)) :
    ∃ I : A →ₗ[R] R, IsInvariantIntegral I := by
  obtain ⟨K, _, R', f, M, _, hf, hsurj, hM⟩ := h.exists_affine_family
  let φ (k : K) : R →+* R' k := (Spec.preimage (f k)).hom
  have hφ (k : K) : Spec.map (CommRingCat.ofHom (φ k)) = f k := Spec.map_preimage (f k)
  let (k : K) : Algebra R (R' k) := (φ k).toAlgebra
  have hJ (k : K) : ∃ J : A →ₗ[R] R' k, IsInvariantIntegral J :=
    exists_isInvariantIntegral_of_isSplitBy (R' := R' k) (M := M k) (by
      have := hM k
      rw [← hφ k] at this
      exact this)
  choose J hJ using hJ
  have hff : Module.FaithfullyFlat R (∀ k, R' k) := by
    let ψ : CommRingCat.of R ⟶ CommRingCat.of (∀ k, R' k) := CommRingCat.ofHom (algebraMap R (∀ k, R' k))
    have hψ : sigmaSpec R' ≫ Spec.map ψ = Sigma.desc f := by
      refine Sigma.hom_ext _ _ fun k ↦ ?_
      rw [ι_sigmaSpec_assoc, Sigma.ι_desc, ← Spec.map_comp, ← hφ k]
      rfl
    have h1 : Flat (Spec.map ψ) := by
      have : Spec.map ψ = inv (sigmaSpec R') ≫ Sigma.desc f := by rw [← hψ, IsIso.inv_hom_id_assoc]
      rw [this]
      infer_instance
    have h2 : Surjective (Spec.map ψ) := ⟨fun s ↦ by
      obtain ⟨k, y, rfl⟩ := hsurj s
      refine ⟨sigmaSpec R' (Sigma.ι (fun k ↦ Spec (R' k)) k y), ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hψ, Sigma.ι_desc]⟩
    exact (flat_and_surjective_SpecMap_iff ψ).mp ⟨h1, h2⟩
  obtain ⟨I, hI, -⟩ := IsInvariantIntegral.descend (IsInvariantIntegral.pi hJ)
  exact ⟨I, hI⟩

/-- IX.3.1: let `H = Spec A` be a group of multiplicative type over `Spec R`. Its cohomology with values in any comodule (that
is, with values in any quasi-coherent module on which `H` acts) is zero in positive degrees. -/
theorem isZero_cohomology (h : IsMultiplicativeType (specGrp R A)) (F : ComodCat R A) (n : ℕ) :
    IsZero ((ComodCat.cohomology R A (n + 1)).obj F) := by
  obtain ⟨I, hI⟩ := exists_isInvariantIntegral h
  exact ComodCat.isZero_cohomology_of_isInvariantIntegral hI F n

end Integral

end SGA.SGA3.ExposeIX
