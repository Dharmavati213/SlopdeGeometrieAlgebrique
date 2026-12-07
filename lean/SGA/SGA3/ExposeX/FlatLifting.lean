/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GroupLikeLifting
import SGA.SGA3.ExposeIX.AlgebraizationIsotrivial
import SGA.SGA3.ExposeIX.SubgroupLifting
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine

/-!
# SGA 3, Exposé X, 2.3: flat groups which are diagonalizable modulo a nilpotent ideal

Let `J` be a nilpotent ideal of `R` and `H` a flat group scheme over `Spec R`.

* `isSplitBy_of_specBase`: if `H` is affine and isomorphic to `D(M)` over `R / J`, then `H` is isomorphic to `D(M)`. The proof is in
  `SGA.Foundations.CommAlg.GroupLikeLifting`; it does not use Theorem IX 3.6.
* X 2.3, `isQuasiIsotrivial_of_specBase`: if `H` is of quasi-isotrivial multiplicative type over `R / J`, then so is `H`.

Missing: a base which is not affine, with a locally nilpotent ideal.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme GroupPoints GroupLikeLifting
open scoped TensorProduct

namespace SGA.SGA3.ExposeX

/-- Homomorphisms of algebras from a group algebra are equal if they agree on the group. -/
lemma algHom_ext_single {R M D : Type*} [CommRing R] [CommGroup M] [CommRing D] [Algebra R D] {φ ψ : MonoidAlgebra R M →ₐ[R] D}
    (h : ∀ m, φ (MonoidAlgebra.single m 1) = ψ (MonoidAlgebra.single m 1)) : φ = ψ :=
  MonoidAlgebra.algHom_ext h (Subsingleton.elim _ _)

section Hopf

variable {R B M : Type u} [CommRing R] [CommRing B] [HopfAlgebra R B] [CommGroup M]

/-- A Hopf algebra with a basis of group-like elements, indexed by a group, is a group algebra. -/
theorem nonempty_bialgEquiv (χ : Module.Basis M R B) (h1 : χ 1 = 1) (h2 : ∀ m n, χ (m * n) = χ m * χ n)
    (h3 : ∀ m, Coalgebra.comul (R := R) (χ m) = χ m ⊗ₜ χ m) : Nonempty (MonoidAlgebra R M ≃ₐc[R] B) := by
  let f : M →* B := { toFun := χ, map_one' := h1, map_mul' := h2 }
  let Φ : MonoidAlgebra R M →ₐ[R] B := MonoidAlgebra.lift R B M f
  have hΦ (m : M) : Φ (MonoidAlgebra.single m 1) = χ m := (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  have hε (m : M) : Coalgebra.counit (R := R) (χ m) = 1 := by
    have e1 := Coalgebra.rTensor_counit_comul (R := R) (χ m)
    rw [h3, LinearMap.rTensor_tmul] at e1
    have e2 := congrArg (TensorProduct.lid R B) e1
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at e2
    have e3 : algebraMap R B (Coalgebra.counit (R := R) (χ m)) = 1 := by
      have e4 := congrArg (· * χ m⁻¹) e2
      simp only [smul_mul_assoc, ← h2, mul_inv_cancel, h1] at e4
      rwa [Algebra.smul_def, _root_.mul_one] at e4
    have e5 := congrArg (Coalgebra.counit (R := R)) e3
    rwa [Bialgebra.counit_algebraMap, Bialgebra.counit_one] at e5
  let Ψ : MonoidAlgebra R M →ₐc[R] B := BialgHom.ofAlgHom Φ
    (algHom_ext_single fun m ↦ by
      change Coalgebra.counit (R := R) (Φ (MonoidAlgebra.single m 1)) = Coalgebra.counit (R := R) (MonoidAlgebra.single m (1 : R))
      rw [hΦ, hε, MonoidAlgebra.counit_single, Bialgebra.counit_one])
    (algHom_ext_single fun m ↦ by
      change Algebra.TensorProduct.map Φ Φ (Coalgebra.comul (R := R) (MonoidAlgebra.single m (1 : R))) =
        Coalgebra.comul (R := R) (Φ (MonoidAlgebra.single m 1))
      rw [hΦ, h3, MonoidAlgebra.comul_single, Bialgebra.comul_one]
      change Φ (MonoidAlgebra.single m 1) ⊗ₜ Φ (MonoidAlgebra.single m 1) = _
      rw [hΦ])
  refine ⟨BialgEquiv.ofBijective Ψ ?_⟩
  let E : MonoidAlgebra R M ≃ₗ[R] B := (MonoidAlgebra.coeffLinearEquiv R).trans χ.repr.symm
  have hE : ∀ x, Ψ x = E x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single m r =>
      change Φ (MonoidAlgebra.single m r) = χ.repr.symm ((MonoidAlgebra.single m r).coeff)
      rw [MonoidAlgebra.coeff_single, Module.Basis.repr_symm_single]
      exact MonoidAlgebra.lift_single _ _ _
  have : (Ψ : MonoidAlgebra R M → B) = E := funext hE
  rw [this]
  exact E.bijective

end Hopf

section Affine

variable {R : Type u} [CommRing R] {M : Type u} [CommGroup M] {J : Ideal R}

lemma specPt_injective {A : Type u} [CommRing A] [HopfAlgebra R A] {C : Type u} [CommRing C] [Algebra R C] {x y : A →ₐ[R] C}
    (h : specPt x = specPt y) : x = y := by
  have h1 := congrArg ptLeft h
  rw [ptLeft_specPt, ptLeft_specPt] at h1
  exact AlgHom.ext fun a ↦ congr($(Spec.map_injective h1) a)

lemma specPt_mul {A : Type u} [CommRing A] [HopfAlgebra R A] {C : Type u} [CommRing C] [Algebra R C] (x y : A →ₐ[R] C) :
    specPt ((Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R A)) = specPt x * specPt y := by
  have e1 : (Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _).comp Algebra.TensorProduct.includeLeft = x :=
    AlgHom.ext fun a ↦ by simp
  have e2 : (Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _).comp Algebra.TensorProduct.includeRight = y :=
    AlgHom.ext fun a ↦ by simp
  rw [← pt_specPt, specPt_comul, map_mul, pt_specPt, pt_specPt, e1, e2]

variable {B : Type u} [CommRing B] [HopfAlgebra R B]

/-- Let `J` be a nilpotent ideal of `R`, and `B` a flat Hopf algebra over `R`. If the group `Spec B` is isomorphic to `D(M)` over `R / J`,
then it is isomorphic to `D(M)`. -/
theorem nonempty_iso_of_specBase (hJ : IsNilpotent J) [Module.Flat R B]
    (u : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R B) ≅
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R (MonoidAlgebra R M))) :
    Nonempty (specGrp R B ≅ specGrp R (MonoidAlgebra R M)) := by
  have hinj (C : Type u) [CommRing C] [Algebra (R ⧸ J) C] [Algebra R C] [IsScalarTower R (R ⧸ J) C] :
      Function.Injective (pointsMap u.hom C) := fun x y hxy ↦ by
    have h1 := congrArg (groupBasePoints (R' := R ⧸ J) (specGrp R (MonoidAlgebra R M)) C) hxy
    rw [groupBasePoints_pointsMap, groupBasePoints_pointsMap] at h1
    have hu : u.hom.hom.hom ≫ u.inv.hom.hom = 𝟙 _ := congr(($(u.hom_inv_id)).hom.hom)
    refine (groupBasePoints (R' := R ⧸ J) (specGrp R B) C).injective ?_
    have h2 := congrArg (· ≫ u.inv.hom.hom) h1
    simpa only [Category.assoc, hu, Category.comp_id] using h2
  have hsurj (C : Type u) [CommRing C] [Algebra (R ⧸ J) C] [Algebra R C] [IsScalarTower R (R ⧸ J) C]
      (y : Pt (algPoints (specGrp R (MonoidAlgebra R M)).X) C) : pointsMap u.hom C (pointsMap u.inv C y) = y := by
    refine (groupBasePoints (R' := R ⧸ J) (specGrp R (MonoidAlgebra R M)) C).injective ?_
    have hu : u.inv.hom.hom ≫ u.hom.hom.hom = 𝟙 _ := congr(($(u.inv_hom_id)).hom.hom)
    rw [groupBasePoints_pointsMap, groupBasePoints_pointsMap, Category.assoc, hu, Category.comp_id]
  -- the point of `Spec B` which corresponds to the universal character
  let C : Type u := MonoidAlgebra (R ⧸ J) M
  let δ : MonoidAlgebra R M →ₐ[R] C := MonoidAlgebra.lift R C M (MonoidAlgebra.of (R ⧸ J) M)
  have hδ (m : M) : δ (MonoidAlgebra.single m 1) = MonoidAlgebra.single m 1 := (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  obtain ⟨ρ, hρ⟩ := exists_specPt_eq (pointsMap u.inv C (specPt δ))
  have hρ' : pointsMap u.hom C (specPt ρ) = specPt δ := by rw [hρ, hsurj]
  let C' : Type u := B ⧸ extIdeal J B
  obtain ⟨θ', hθ'⟩ := exists_specPt_eq (pointsMap u.hom C' (specPt (red J B)))
  let θ : C →ₐ[R ⧸ J] C' := MonoidAlgebra.lift (R ⧸ J) C' M ((θ' : MonoidAlgebra R M →* C').comp (MonoidAlgebra.of R M))
  have hθδ : (θ.restrictScalars R).comp δ = θ' := algHom_ext_single fun m ↦ by
    change θ (δ (MonoidAlgebra.single m 1)) = θ' (MonoidAlgebra.single m 1)
    rw [hδ]
    exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  have hθρ : (θ.restrictScalars R).comp ρ = red J B := by
    refine specPt_injective (hinj C' ?_)
    rw [← pt_specPt, pointsMap_pt, hρ', pt_specPt, hθδ, hθ']
  let ρbar : C' →ₐ[R ⧸ J] C := liftBase J ρ
  have hρθ : ((ρbar.restrictScalars R).comp θ') = δ := by
    refine specPt_injective ?_
    rw [← pt_specPt, hθ', ← pointsMap_pt, pt_specPt, liftBase_comp_red, hρ']
  have hid : ρbar.comp θ = AlgHom.id (R ⧸ J) C := algHom_ext_single fun m ↦ by
    have e1 : θ (MonoidAlgebra.single m 1) = θ' (MonoidAlgebra.single m 1) := by
      rw [← hθδ, ← hδ]
      rfl
    change ρbar (θ (MonoidAlgebra.single m 1)) = MonoidAlgebra.single m 1
    rw [e1, ← hδ, ← hρθ]
    rfl
  have hs : Function.Surjective ρ := fun z ↦ by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (θ z)
    refine ⟨y, ?_⟩
    have e1 : ρbar (Ideal.Quotient.mk _ y) = ρ y := congr($(liftBase_comp_red J ρ) y)
    rw [← e1, hy]
    exact congr($hid z)
  have hk (y : B) (hy : ρ y = 0) : y ∈ ext J B := by
    have e1 : red J B y = θ (ρ y) := congr($hθρ y).symm
    rw [hy, map_zero] at e1
    exact Ideal.Quotient.eq_zero_iff_mem.mp e1
  -- compatibility with the comultiplications
  let C₂ : Type u := MonoidAlgebra (R ⧸ J) (M × M)
  let t (f : M →* M × M) : C →ₐ[R ⧸ J] C₂ := toProd (R ⧸ J) f
  have ht (f : M →* M × M) (m : M) : t f (MonoidAlgebra.single m 1) = MonoidAlgebra.single (f m) 1 := MonoidAlgebra.mapDomain_single
  have hpt (f : M →* M × M) : pointsMap u.hom C₂ (specPt (((t f).restrictScalars R).comp ρ)) = specPt (((t f).restrictScalars R).comp δ) := by
    rw [← pt_specPt, pointsMap_pt, hρ', pt_specPt]
  have hΔ' : (doubleHom ρ).comp (Bialgebra.comulAlgHom R B) =
      ((t (MonoidHom.prod (MonoidHom.id M) (MonoidHom.id M))).restrictScalars R).comp ρ := by
    refine specPt_injective (hinj C₂ ?_)
    have e1 : specPt ((doubleHom ρ).comp (Bialgebra.comulAlgHom R B)) =
        specPt (((t (MonoidHom.inl M M)).restrictScalars R).comp ρ) * specPt (((t (MonoidHom.inr M M)).restrictScalars R).comp ρ) :=
      specPt_mul _ _
    rw [e1, map_mul, hpt, hpt, hpt, ← specPt_mul]
    congr 1
    refine algHom_ext_single fun m ↦ ?_
    change Algebra.TensorProduct.lift _ _ (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul (R := R) (MonoidAlgebra.single m (1 : R))) =
      t (MonoidHom.prod (MonoidHom.id M) (MonoidHom.id M)) (δ (MonoidAlgebra.single m 1))
    rw [MonoidAlgebra.comul_single, Bialgebra.comul_one]
    change Algebra.TensorProduct.lift _ _ (fun _ _ ↦ Commute.all _ _) (MonoidAlgebra.single m (1 : R) ⊗ₜ[R] MonoidAlgebra.single m (1 : R)) = _
    rw [Algebra.TensorProduct.lift_tmul, hδ, ht]
    change t (MonoidHom.inl M M) (δ (MonoidAlgebra.single m 1)) * t (MonoidHom.inr M M) (δ (MonoidAlgebra.single m 1)) = _
    rw [hδ, ht, ht, MonoidAlgebra.single_mul_single, _root_.mul_one]
    congr 1
    ext <;> simp
  obtain ⟨χ, h1, h2, h3, -⟩ := exists_groupLike_basis_of_hom hJ ρ hs hk fun y ↦ congr($hΔ' y)
  obtain ⟨E⟩ := nonempty_bialgEquiv χ h1 h2 h3
  exact ⟨(hopfSpec (.of R)).mapIso (CommHopfAlgCat.isoMk E).op⟩

/-- X.2.3 for a diagonalizable group over an affine base: let `J` be a nilpotent ideal of `R` and `H` a group scheme, affine and flat over
`Spec R`. If `H` is isomorphic to `D(M)` over `Spec (R / J)`, then `H` is isomorphic to `D(M)`. -/
theorem isSplitBy_of_specBase (hJ : IsNilpotent J) {H : Grp (Over (Spec (.of R)))} [IsAffineHom H.X.hom] [Flat H.X.hom]
    (h : IsSplitBy ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H) M) : IsSplitBy H M := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := exists_specGrp_iso H
  obtain ⟨e₀⟩ := h
  have hflat : Module.Flat R B := by
    have hresp : MorphismProperty.RespectsIso (@Flat.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have h1 : Flat (specGrp R B).X.hom := (hom_iff_of_iso (@Flat.{u} : MorphismProperty Scheme.{u}) e).mp inferInstance
    exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h1)
  let u : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R B) ≅
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R (MonoidAlgebra R M)) :=
    (GroupScheme.baseChange (specBase R (R ⧸ J))).mapIso e.symm ≪≫ e₀ ≪≫
      (baseChangeDiagonalizableGroupIso (M := M) (specBase R (R ⧸ J))).symm ≪≫
      (GroupScheme.baseChange (specBase R (R ⧸ J))).mapIso (diagonalizableGroupSpecIso (M := M) R)
  obtain ⟨E⟩ := nonempty_iso_of_specBase hJ u
  exact ⟨e ≪≫ E ≪≫ (diagonalizableGroupSpecIso (M := M) R).symm⟩

end Affine

section Nilpotent

variable {R : Type u} [CommRing R] {J : Ideal R} {H : Grp (Over (Spec (.of R)))}

/-- A group which is affine modulo a nilpotent ideal is affine. -/
lemma isAffineHom_of_specBase (hJ : IsNilpotent J) (h : IsAffineHom ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H).X.hom) :
    IsAffineHom H.X.hom := by
  have hs := surjective_specBase hJ
  have h0 : IsAffineHom (pullback.snd H.X.hom (specBase R (R ⧸ J))) := h
  have h1 : IsAffine (pullback H.X.hom (specBase R (R ⧸ J))) := isAffine_of_isAffineHom (pullback.snd H.X.hom (specBase R (R ⧸ J)))
  have h2 : IsClosedImmersion (pullback.fst H.X.hom (specBase R (R ⧸ J))) := inferInstance
  have h3 : Surjective (pullback.fst H.X.hom (specBase R (R ⧸ J))) := inferInstance
  have h4 : IsAffine H.X.left := Stacks.AffineFromFiniteSurjective.isAffine_of_finite_surjective (pullback.fst H.X.hom (specBase R (R ⧸ J)))
  exact inferInstanceAs (IsAffineHom (H.X.hom : H.X.left ⟶ Spec (.of R)))

/-- X.2.3 over an affine base `Spec R`, with a nilpotent ideal `J` (SGA: any base, a locally nilpotent ideal): a flat group scheme over `R`
is of quasi-isotrivial multiplicative type as soon as this is true over `R / J`. (The other direction is clear.) -/
theorem isQuasiIsotrivial_of_specBase (hJ : IsNilpotent J) [Flat H.X.hom]
    (h : IsQuasiIsotrivial ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H)) : IsQuasiIsotrivial H := by
  have hs := surjective_specBase hJ
  have haff : IsAffineHom H.X.hom := isAffineHom_of_specBase hJ h.isMultiplicativeType.isAffineHom
  obtain ⟨S₀', f₀, hf₀, hf₀s, hG⟩ := h
  obtain ⟨S', f, g, hf, sq⟩ := liftsEtale_of_isClosedImmersion (specBase R (R ⧸ J)) f₀
  have hgc : IsClosedImmersion g := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have hgs : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hs
  have hfs : Surjective f := ⟨fun s ↦ by
    obtain ⟨s₀, rfl⟩ := (specBase R (R ⧸ J)).surjective s
    obtain ⟨x, rfl⟩ := f₀.surjective s₀
    exact ⟨g x, congr($(sq.w) x)⟩⟩
  refine ⟨S', f, hf, hfs, fun x ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := g.surjective x
  obtain ⟨U₀, hx₀, M, hM, hsplit'⟩ := hG x₀
  have hsplit : IsSplitBy ((GroupScheme.baseChange U₀.ι).obj
      ((GroupScheme.baseChange f₀).obj ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H))) M := hsplit'
  -- an affine open subset of `S'` whose points come from `U₀`
  have hopen : IsOpen (g '' (U₀ : Set S₀')) := by
    have h1 : g '' (U₀ : Set S₀') = (g '' (U₀ : Set S₀')ᶜ)ᶜ := by
      rw [Set.image_compl_eq ⟨g.isClosedEmbedding.injective, g.surjective⟩, compl_compl]
    rw [h1, isOpen_compl_iff]
    exact g.isClosedEmbedding.isClosedMap _ U₀.2.isClosed_compl
  obtain ⟨_, ⟨(W : S'.Opens), hW, rfl⟩, hxW, hWU⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_image_of_mem g hx₀) hopen
  let R' : Type u := Γ(S', W)
  let w : Spec (.of R') ⟶ S' := IsAffineOpen.fromSpec hW
  let α : CommRingCat.of R ⟶ CommRingCat.of R' := Spec.preimage (w ≫ f)
  let _ : Algebra R R' := α.hom.toAlgebra
  have hα : specBase R R' = w ≫ f := Spec.map_preimage _
  let J' : Ideal R' := J.map (algebraMap R R')
  have hJ' : IsNilpotent J' := by
    obtain ⟨n, hn⟩ := hJ
    exact ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
  let β : R ⧸ J →+* R' ⧸ J' := Ideal.quotientMap J' (algebraMap R R') Ideal.le_comap_map
  have hcomm : (specBase R' (R' ⧸ J') ≫ w) ≫ f = Spec.map (CommRingCat.ofHom β) ≫ specBase R (R ⧸ J) := by
    rw [Category.assoc, ← hα, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  let l : Spec (.of (R' ⧸ J')) ⟶ S₀' := sq.lift (specBase R' (R' ⧸ J') ≫ w) (Spec.map (CommRingCat.ofHom β)) hcomm
  have hl1 : l ≫ g = specBase R' (R' ⧸ J') ≫ w := sq.lift_fst _ _ _
  have hl2 : l ≫ f₀ = Spec.map (CommRingCat.ofHom β) := sq.lift_snd _ _ _
  have hlU : Set.range l ⊆ Set.range U₀.ι := by
    rintro _ ⟨y, rfl⟩
    have h1 : g (l y) = w (specBase R' (R' ⧸ J') y) := congr($hl1 y)
    have h2 : w (specBase R' (R' ⧸ J') y) ∈ W := by
      have : w (specBase R' (R' ⧸ J') y) ∈ Set.range hW.fromSpec := ⟨_, rfl⟩
      rwa [hW.range_fromSpec] at this
    obtain ⟨z, hz, hz'⟩ := hWU h2
    have h3 : l y = z := g.isClosedEmbedding.injective (by rw [h1, hz'])
    rw [Scheme.Opens.range_ι, h3]
    exact hz
  let v : Spec (.of (R' ⧸ J')) ⟶ U₀ := IsOpenImmersion.lift U₀.ι l hlU
  have hv : v ≫ U₀.ι = l := IsOpenImmersion.lift_fac _ _ _
  -- the group over `R'`
  have h0 : IsSplitBy ((GroupScheme.baseChange (specBase R' (R' ⧸ J') ≫ w ≫ f)).obj H) M := by
    have h1 : IsSplitBy ((GroupScheme.baseChange ((U₀.ι ≫ f₀) ≫ specBase R (R ⧸ J))).obj H) M := (hsplit.of_comp' rfl).of_comp' rfl
    refine h1.of_comp v ?_
    rw [← Category.assoc, ← Category.assoc, hv, hl2, ← hcomm, Category.assoc]
  have h1 : IsSplitBy ((GroupScheme.baseChange (specBase R' (R' ⧸ J'))).obj ((GroupScheme.baseChange (specBase R R')).obj H)) M :=
    h0.baseChange_of_eq (by rw [hα])
  have hflat : Flat ((GroupScheme.baseChange (specBase R R')).obj H).X.hom := inferInstanceAs (Flat (pullback.snd H.X.hom (specBase R R')))
  have haff' : IsAffineHom ((GroupScheme.baseChange (specBase R R')).obj H).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd H.X.hom (specBase R R')))
  have h2 : IsSplitBy ((GroupScheme.baseChange (specBase R R')).obj H) M := isSplitBy_of_specBase hJ' h1
  refine ⟨W, hxW, M, hM, ?_⟩
  have h3 : IsSplitBy ((GroupScheme.baseChange (W.ι ≫ f)).obj H) M := by
    refine h2.of_comp hW.isoSpec.hom ?_
    rw [hα, ← Category.assoc]
    congr 1
    exact hW.isoSpec_hom_fromSpec
  exact h3.baseChange_of_eq rfl

end Nilpotent

end SGA.SGA3.ExposeX
