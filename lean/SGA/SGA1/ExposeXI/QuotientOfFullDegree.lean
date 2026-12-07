/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FiniteQuotient
import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.NormGroupProductHint

/-!
# A quotient by a finite group, recognized by its degree

Let `π : P ⟶ Q` be finite and locally free of rank `d`, where `P` is integral and `Q` is normal. Suppose that a finite group
with `d` elements acts faithfully on `P` over `Q`. Then `Q` is the quotient of `P` by the group: the functions on `Q` are the
invariant functions on `P` (`sectionsAreInvariant_of_card_eq_rank`).

We use this for the symmetric powers of a curve (IX.5.8).

* `exists_algebraMap_eq_of_forall_eq`: the algebra. The fraction field of `P` is a Galois extension of the fraction field of
  `Q`, and an invariant function is integral over `Q`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXI

open scoped TensorProduct in
/-- Let `R` be an integrally closed domain, and let `B` be a domain, finite and projective over `R`, of rank `d`. If a group
with `d` elements acts faithfully on `B` over `R`, then an invariant element of `B` comes from `R`. -/
theorem exists_algebraMap_eq_of_forall_eq {R B : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing B]
    [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] [Module.Projective R B] {G : Type*} [Group G]
    [Finite G] (ρ : G →* (B ≃ₐ[R] B)) (hρ : Function.Injective ρ)
    (hrank : ∀ p, Module.rankAtStalk (R := R) B p = Nat.card G) (b : B) (hb : ∀ g, ρ g b = b) :
    ∃ r : R, algebraMap R B r = b := by
  let K := FractionRing R
  let L := FractionRing B
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  let e : K ⊗[R] B ≃ₐ[K] L := Algebra.IsPushout.equiv R K B L
  have : Module.Finite K L := Module.Finite.equiv e.toLinearEquiv
  have hfr : Module.finrank K L = Nat.card G := by
    rw [← e.toLinearEquiv.finrank_eq]
    have h1 := Module.rankAtStalk_baseChange (R := R) (M := B) (S := K) (⊥ : PrimeSpectrum K)
    rw [Module.rankAtStalk_eq_finrank_of_free] at h1
    exact h1.trans (hrank _)
  let ρ' : G →* Gal(L/K) := (IsFractionRing.fieldEquivOfAlgEquivHom K L).comp ρ
  have hρ' : Function.Injective ρ' := (IsFractionRing.fieldEquivOfAlgEquivHom_injective R B K L).comp hρ
  have hcardG : Nat.card G ≤ Nat.card Gal(L/K) := Nat.card_le_card_of_injective ρ' hρ'
  have hgal : Nat.card Gal(L/K) = Module.finrank K L :=
    le_antisymm ((Nat.card_congr (algEquivEquivAlgHom K L).toEquiv).le.trans (card_algHom_le_finrank K L L)) (hfr ▸ hcardG)
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L hgal
  have hsurj : Function.Surjective ρ' := by
    have hbij := (Nat.bijective_iff_injective_and_card ρ').2 ⟨hρ', by rw [hgal, hfr]⟩
    exact hbij.2
  -- the image of `b` in `L` is fixed, so it lies in `K`
  have hfix (φ : Gal(L/K)) : φ (algebraMap B L b) = algebraMap B L b := by
    obtain ⟨g, rfl⟩ := hsurj φ
    exact (IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K L L (ρ g) b).trans (by rw [hb])
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hfix)
  -- and it is integral over `R`
  have hint : IsIntegral R c := by
    have h1 : IsIntegral R (algebraMap K L c) := by
      rw [hc]
      exact (Algebra.IsIntegral.isIntegral (R := R) b).algebraMap
    exact isIntegral_algebraMap_iff.1 h1
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨r, IsFractionRing.injective B L ?_⟩
  rw [← hc, ← hr, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The identity acts trivially on functions. -/
lemma appLE_of_eq_id {P : Scheme.{u}} {b : P ⟶ P} (hb : b = 𝟙 P) (U : P.Opens) (e : U ≤ b ⁻¹ᵁ U) (x : Γ(P, U)) :
    (b.appLE U U e).hom x = x := by
  subst hb
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change (P.presheaf.map (𝟙 (Opposite.op U))).hom x = x
  rw [P.presheaf.map_id]
  rfl

/-- A composite acts on functions as the composite of the two actions. -/
lemma appLE_of_eq_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {b : X ⟶ Z} (hb : b = f ≫ g) {U : Z.Opens}
    {V : Y.Opens} {W : X.Opens} (e : W ≤ b ⁻¹ᵁ U) (e₁ : W ≤ f ⁻¹ᵁ V) (e₂ : V ≤ g ⁻¹ᵁ U) (x : Γ(Z, U)) :
    (b.appLE U W e).hom x = (f.appLE V W e₁).hom ((g.appLE U V e₂).hom x) := by
  subst hb
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- Functions on an affine open subset of an integral normal scheme form an integrally closed ring. -/
lemma isIntegrallyClosed_of_isAffineOpen {Q : Scheme.{u}} [IsIntegral Q]
    (hQ : ∀ x : Q, IsIntegrallyClosed (Q.presheaf.stalk x)) {U : Q.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(Q, U) := by
  have : IsDomain Γ(Q, U) := IsIntegral.component_integral U
  refine IsIntegrallyClosed.of_localization_maximal fun P _ hP ↦ ?_
  have : P.IsPrime := hP.isPrime
  let y : PrimeSpectrum Γ(Q, U) := ⟨P, this⟩
  have hx : hU.fromSpec y ∈ U := by
    have h1 : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at h1
  let _ : Algebra Γ(Q, U) (Q.presheaf.stalk (hU.fromSpec y)) := (Q.presheaf.germ U _ hx).hom.toAlgebra
  have h1 : IsLocalization.AtPrime (Q.presheaf.stalk (hU.fromSpec y)) y.asIdeal := hU.isLocalization_stalk' y hx
  have h2 := hQ (hU.fromSpec y)
  let e : Localization.AtPrime P ≃ₐ[Γ(Q, U)] Q.presheaf.stalk (hU.fromSpec y) :=
    IsLocalization.algEquiv P.primeCompl _ _
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

/-- Let `π : P ⟶ Q` be finite locally free of rank `d`, where `P` is integral and `Q` is integral and normal, and let a group
with `d` elements act faithfully on `P` over `Q`. Then `𝒪_Q` is the sheaf of invariant functions on `P` (V.1.3). -/
theorem sectionsAreInvariant_of_card_eq_rank {P Q : Scheme.{u}} {G : Type u} [Group G] [Finite G] (π : P ⟶ Q) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π d] [IsFinite π] [Surjective π] [IsIntegral P] [IsIntegral Q]
    (hQ : ∀ x : Q, IsIntegrallyClosed (Q.presheaf.stalk x)) {T : G → (P ⟶ P)} (hT : ExposeV.IsRightAction T)
    (hTπ : ∀ g, T g ≫ π = π) (hinj : Function.Injective T) (hd : Nat.card G = d) (hpos : 0 < d) (U : Q.Opens) :
    ExposeV.SectionsAreInvariant T π hTπ U := by
  refine ExposeV.sectionsAreInvariant_of_basis (fun y N hyN ↦ ?_) U
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVN⟩ := Q.isBasis_affineOpens.exists_subset_of_mem_open hyN N.2
  replace hV : IsAffineOpen V := hV
  refine ⟨V, hVN, hyV, ?_⟩
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  obtain ⟨z, hz⟩ := π.surjective y
  have hzV : z ∈ π ⁻¹ᵁ V := by change π z ∈ V; rw [hz]; exact hyV
  have hne : (π ⁻¹ᵁ V : Set P).Nonempty := ⟨z, hzV⟩
  have : Nonempty (π ⁻¹ᵁ V) := ⟨⟨z, hzV⟩⟩
  have : IsDomain Γ(Q, V) := IsIntegral.component_integral V
  have : IsDomain Γ(P, π ⁻¹ᵁ V) := IsIntegral.component_integral _
  have : IsIntegrallyClosed Γ(Q, V) := isIntegrallyClosed_of_isAffineOpen hQ hV
  have hlf := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree π d
  let _ : Algebra Γ(Q, V) Γ(P, π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
  have : (Stacks.Morphisms.pushforwardStructureSheaf π).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom π _
  obtain ⟨hfin, hproj⟩ := AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections
    (Stacks.Morphisms.pushforwardStructureSheaf π) ⟨V, hV⟩
  have hrank := AlgebraicGeometry.SheafOfModules.rankAtStalk_sections
    (Stacks.Morphisms.pushforwardStructureSheaf π) d ⟨V, hV⟩
  have : Module.Finite Γ(Q, V) Γ(P, π ⁻¹ᵁ V) := hfin
  have : Module.Projective Γ(Q, V) Γ(P, π ⁻¹ᵁ V) := hproj
  have hinjV : Function.Injective (algebraMap Γ(Q, V) Γ(P, π ⁻¹ᵁ V)) :=
    Module.rankAtStalk_pos_iff_algebraMap_injective.mp fun p ↦ (hrank p).symm ▸ hpos
  have : FaithfulSMul Γ(Q, V) Γ(P, π ⁻¹ᵁ V) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjV
  let e (g : G) : π ⁻¹ᵁ V ≤ T g ⁻¹ᵁ (π ⁻¹ᵁ V) := ExposeV.preimage_le_preimage_of_comp_eq (hTπ g) V
  let φ (g : G) : Γ(P, π ⁻¹ᵁ V) →ₐ[Γ(Q, V)] Γ(P, π ⁻¹ᵁ V) :=
    { ((T g).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (e g)).hom with
      commutes' := fun r ↦ Stacks.Divisors.appLE_app_of_comp_eq (hTπ g) V (e g) r }
  have hφ1 : φ 1 = AlgHom.id _ _ := AlgHom.ext fun x ↦ appLE_of_eq_id hT.map_one _ _ x
  have hφmul (g h : G) : φ (g * h) = (φ g).comp (φ h) :=
    AlgHom.ext fun x ↦ appLE_of_eq_comp (hT.map_mul g h) _ (e g) (e h) x
  have hφinj : Function.Injective φ := fun g h hgh ↦ hinj <|
    Stacks.Divisors.eq_of_appLE_eq (hTπ g) (hTπ h) V (hV.preimage π) (IsOpen.dense (π ⁻¹ᵁ V).isOpen hne)
      (e g) (e h) (by ext x; exact DFunLike.congr_fun hgh x)
  let ρ : G →* (Γ(P, π ⁻¹ᵁ V) ≃ₐ[Γ(Q, V)] Γ(P, π ⁻¹ᵁ V)) :=
    { toFun := fun g ↦ AlgEquiv.ofAlgHom (φ g) (φ g⁻¹) (by rw [← hφmul, mul_inv_cancel, hφ1])
        (by rw [← hφmul, inv_mul_cancel, hφ1])
      map_one' := AlgEquiv.ext fun x ↦ by simp [hφ1]
      map_mul' := fun g h ↦ AlgEquiv.ext fun x ↦ by simp [hφmul] }
  have hρ : Function.Injective ρ := fun g h hgh ↦
    hφinj (AlgHom.ext fun x ↦ congrArg (fun a : Γ(P, π ⁻¹ᵁ V) ≃ₐ[Γ(Q, V)] Γ(P, π ⁻¹ᵁ V) ↦ a x) hgh)
  refine ⟨hinjV, fun s hs ↦ ?_⟩
  exact exists_algebraMap_eq_of_forall_eq ρ hρ (fun p ↦ (hrank p).trans hd.symm) s hs

end SGA.SGA1.ExposeXI
