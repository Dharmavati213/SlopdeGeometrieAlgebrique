/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.PurityStalk
import SGA.SGA1.ExposeI.CompletionCriteria
import SGA.SGA1.ExposeV.InertiaEtale
import SGA.SGA1.ExposeV.InertiaGroups

/-!
# SGA 1, Exposé V, V.2.2 for schemes

Let `Y` be locally noetherian, `p : X ⟶ Y` finite and a quotient of `X` by the right action `T` of
a finite group `G` as in V.1.3 (`p` invariant with `𝒪_Y = p_*(𝒪_X)^G`), `H ≤ G`, and
`p' : X ⟶ X'`, `q : X' ⟶ Y` with `p' ≫ q = p` such that `p'` is a quotient of `X` by `H` as in
V.1.3 (`X' = X/H`; by Cor. V.1.8 one may take `X' = Spec_Y (p_* 𝒪_X)^H`, `quotientScheme`). Let
`x ∈ X` with images `x' = p' x` and `y = p x`.

* V.2.2 (ii) (`exists_etale_of_inertiaGroup_subset`,
  `formallyEtale_stalkMap_of_inertiaGroup_subset`): if `H ⊇ G_i(x)`, then `q` is étale at `x'`
  (on an open neighbourhood of `x'`; equivalently `𝒪_y → 𝒪_{x'}` is formally étale).
* V.2.2 (i) (`bijective_completionMap_of_decompositionGroup_subset`): if `H ⊇ G_d(x)`, then
  `𝒪_y → 𝒪_{x'}` induces an isomorphism on completions. It is deduced by I.4.4 from the form of
  EGA IV 17.6.3 (`exists_etale_and_bijective_of_decompositionGroup_subset`): `q` is étale at `x'`
  and `κ(y) → κ(x')` is bijective.
* The same statements for `X' = Spec_Y (p_* 𝒪_X)^H`:
  `exists_etale_fromQuotient_of_inertiaGroup_subset`,
  `exists_etale_and_bijective_fromQuotient_of_decompositionGroup_subset`.

The proofs reduce to the ring form (`InertiaEtale.lean`) on an affine open `V ∋ y` of `Y`:
`A = Γ(X, p⁻¹ V)` is finite over the noetherian ring `B = Γ(Y, V) = A^G`, and
`C = Γ(X', q⁻¹ V) = A^H`. The decomposition (resp. inertia) group of the prime of `x` in `A` is
contained in `G_d(x)` (resp. `G_i(x)`): `mem_decompositionGroup_of_mem_stabilizer`,
`mem_inertiaGroup_of_mem_inertia`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open scoped Pointwise

namespace SGA.SGA1.ExposeV

section AffineOpen

variable {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W) {x : X} (hx : x ∈ W)

/-- The prime of `Γ(X, W)` at a point `x` of the affine open `W` consists of the sections
vanishing in `κ(x)`. -/
lemma mem_primeIdealOf_iff_evaluation_eq_zero (s : Γ(X, W)) :
    s ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal ↔ X.evaluation W x hx s = 0 := by
  rw [hW.primeIdealOf_eq_map_closedPoint]
  change X.presheaf.germ W x hx s ∈ maximalIdeal _ ↔ _
  rw [← IsLocalRing.residue_eq_zero_iff]
  rfl

/-- `Spec κ(x) ⟶ X` factors through `Spec Γ(X, W)` for an affine open `W ∋ x`. -/
lemma fromSpecResidueField_eq_specMap_evaluation_comp :
    X.fromSpecResidueField x = Spec.map (X.evaluation W x hx) ≫ hW.fromSpec := by
  rw [Scheme.fromSpecResidueField, ← hW.fromSpecStalk_eq_fromSpecStalk hx,
    IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc]
  rfl

variable {G : Type*} [Group G] {T : G → (X ⟶ X)} (hT : IsRightAction T)
  (hWT : ∀ g, W ≤ T g ⁻¹ᵁ W)

/-- V.2, comparison of decomposition groups: for a `G`-stable affine open `W ∋ x`, the
stabilizer of the prime of `x` in `Γ(X, W)` is contained in the decomposition group of `x`. -/
lemma mem_decompositionGroup_of_mem_stabilizer (g : G)
    (hg : letI := sectionsAction hT W hWT
      g ∈ MulAction.stabilizer G (hW.primeIdealOf ⟨x, hx⟩).asIdeal) :
    g ∈ decompositionGroup T x := by
  let _ := sectionsAction hT W hWT
  have hg' : g • (hW.primeIdealOf ⟨x, hx⟩).asIdeal = (hW.primeIdealOf ⟨x, hx⟩).asIdeal := hg
  have h := IsAffineOpen.comap_primeIdealOf_appLE (f := T g) W hW W hW (hWT g) hx
  have h' : (hW.primeIdealOf ⟨x, hx⟩).comap ((T g).appLE W W (hWT g)).hom =
      hW.primeIdealOf ⟨x, hx⟩ := by
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    change g • a ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal ↔ _
    conv_lhs => rw [← hg', Ideal.smul_mem_pointwise_smul_iff]
  have := congr_arg hW.fromSpec (h.symm.trans h')
  rwa [hW.fromSpec_primeIdealOf, hW.fromSpec_primeIdealOf] at this

/-- V.2, comparison of inertia groups: for a `G`-stable affine open `W ∋ x`, the inertia group
(mathlib's `Ideal.inertia`) of the prime of `x` in `Γ(X, W)` is contained in the inertia group of
`x`. -/
lemma mem_inertiaGroup_of_mem_inertia (g : G)
    (hg : letI := sectionsAction hT W hWT
      g ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal.inertia G) :
    g ∈ inertiaGroup T x := by
  let _ := sectionsAction hT W hWT
  change X.fromSpecResidueField x ≫ T g = X.fromSpecResidueField x
  rw [fromSpecResidueField_eq_specMap_evaluation_comp hW hx, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec (T g) hW hW (hWT g), ← Spec.map_comp_assoc]
  congr 2
  ext a
  change X.evaluation W x hx (g • a) = X.evaluation W x hx a
  rw [← sub_eq_zero, ← map_sub, ← mem_primeIdealOf_iff_evaluation_eq_zero hW hx]
  exact hg a

end AffineOpen

section Ring

variable {B A C : Type u} [CommRing B] [CommRing A] [CommRing C] [Algebra B A] [Algebra B C]
  [Algebra C A] [IsScalarTower B C A] {G : Type*} [Group G] [Finite G] [MulSemiringAction G A]
  [SMulCommClass G B A] [Algebra.IsInvariant B A G] [IsNoetherianRing B] [Module.Finite B A]

/-- V.2.2 (ii), for any presentation `C → A` of `A^H`: let `B` be noetherian, `A` finite over
`B = A^G`, `Q` a prime of `A`, `H ≤ G` containing the inertia group `G_i(Q)` and `C → A` an
isomorphism onto `A^H`. Then `C` is étale over `B` at `Q ∩ C`. -/
theorem isEtaleAt_of_range_eq_fixedPoints_of_inertia_le
    (hinj : Function.Injective (algebraMap B A)) (H : Subgroup G)
    (hC : Function.Injective (algebraMap C A))
    (hCH : ∀ a : A, a ∈ Set.range (algebraMap C A) ↔ ∀ h ∈ H, h • a = a)
    (Q : Ideal A) [Q.IsPrime] (hIH : Q.inertia G ≤ H) :
    Algebra.IsEtaleAt B (Q.comap (algebraMap C A)) := by
  let R := FixedPoints.subalgebra B A H
  let φ : C →ₐ[B] R := (IsScalarTower.toAlgHom B C A).codRestrict R fun c h ↦
    (hCH _).mp ⟨c, rfl⟩ h h.2
  have hφ : Function.Bijective φ := ⟨fun x y h ↦ hC (congr_arg Subtype.val h), fun x ↦ by
    obtain ⟨c, hc⟩ := (hCH x).mpr fun g hg ↦ x.2 ⟨g, hg⟩
    exact ⟨c, Subtype.ext hc⟩⟩
  have := isEtaleAt_of_inertia_le hinj H Q hIH
  exact isEtaleAt_comap_algEquiv (AlgEquiv.ofBijective φ hφ) (Q.comap R.val)

omit [Algebra B A] [Algebra C A] [IsScalarTower B C A] [Finite G] [MulSemiringAction G A]
  [SMulCommClass G B A] [Algebra.IsInvariant B A G] [IsNoetherianRing B] [Module.Finite B A] in
/-- If `κ(P) → κ(Q')` is surjective, `P = Q' ∩ B`, every element of `C` is congruent modulo `Q'`
to a fraction `b / s` of elements of `B` with `s ∉ P` (the converse of
`bijective_residueFieldMap_of_forall_exists`). -/
lemma exists_mul_sub_mem_of_surjective_residueFieldMap (Q' : Ideal C) [Q'.IsPrime]
    (h : Function.Surjective (Ideal.ResidueField.map (Q'.comap (algebraMap B C)) Q'
      (algebraMap B C) rfl)) (c : C) :
    ∃ s b : B, s ∉ Q'.comap (algebraMap B C) ∧
      algebraMap B C s * c - algebraMap B C b ∈ Q' := by
  obtain ⟨z, hz⟩ := h (algebraMap C Q'.ResidueField c)
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Q'.comap (algebraMap B C)).primeCompl y
  refine ⟨s, b, s.2, ?_⟩
  have h1 := congr_arg (residue (Localization.AtPrime (Q'.comap (algebraMap B C))))
    (IsLocalization.mk'_spec (Localization.AtPrime (Q'.comap (algebraMap B C))) b s)
  rw [map_mul] at h1
  have h2 := congr_arg (Ideal.ResidueField.map (Q'.comap (algebraMap B C)) Q'
    (algebraMap B C) rfl) h1
  rw [map_mul, hz] at h2
  have h3 : ∀ r : B, Ideal.ResidueField.map (Q'.comap (algebraMap B C)) Q' (algebraMap B C) rfl
      (residue _ (algebraMap B (Localization.AtPrime (Q'.comap (algebraMap B C))) r)) =
      algebraMap C Q'.ResidueField (algebraMap B C r) :=
    fun r ↦ Ideal.ResidueField.map_algebraMap _ _ _ _ r
  rw [h3, h3, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero] at h2
  rwa [mul_comm]

end Ring

section Scheme

variable {G : Type*} [Group G] [Finite G] {X X' Y : Scheme.{u}} {T : G → (X ⟶ X)}
  (hT : IsRightAction T) {p : X ⟶ Y} (hTp : ∀ g, T g ≫ p = p) [IsFinite p]
  [IsLocallyNoetherian Y] (hsec : ∀ U, SectionsAreInvariant T p hTp U)
  (H : Subgroup G) {p' : X ⟶ X'} {q : X' ⟶ Y} (hpq : p' ≫ q = p)
  (hTp' : ∀ h : H, T h ≫ p' = p') [IsAffineHom p']
  (hsec' : ∀ U, SectionsAreInvariant (fun h : H ↦ T h) p' hTp' U)

omit [IsAffineHom p'] in
include hT hsec hpq hsec' in
/-- V.2.2 over an affine open `V ∋ p x` of `Y` with affine preimage in `X'`: the reduction to the
ring form, with `B = Γ(Y, V)`, `A = Γ(X, p⁻¹ V)` and `C = Γ(X', q⁻¹ V)`. -/
lemma formallyEtale_stalkMap_and_surjective_residueFieldMap_of_isAffineOpen [IsAffineHom q]
    (x : X) {V : Y.Opens} (hV : IsAffineOpen V) (hxV : p x ∈ V) :
    (inertiaGroup T x ⊆ H → (q.stalkMap (p' x)).hom.FormallyEtale) ∧
      (decompositionGroup T x ⊆ H → Function.Surjective (q.residueFieldMap (p' x)).hom) := by
  let W := p ⁻¹ᵁ V
  let W' := q ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage p
  have hW' : IsAffineOpen W' := hV.preimage q
  have hE : W = p' ⁻¹ᵁ W' := by rw [← Scheme.Hom.comp_preimage, hpq]
  have hx : x ∈ W := hxV
  have hx' : p' x ∈ W' := by
    have : (p' ≫ q) x ∈ V := by rw [hpq]; exact hxV
    exact this
  let B := Γ(Y, V)
  let A := Γ(X, W)
  let C := Γ(X', W')
  let _ : Algebra B A := (p.app V).hom.toAlgebra
  let _ : Algebra B C := (q.appLE V W' le_rfl).hom.toAlgebra
  let _ : Algebra C A := (p'.appLE W' W hE.le).hom.toAlgebra
  have hcomp : p.app V = q.appLE V W' le_rfl ≫ p'.appLE W' W hE.le := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]
    exact appLE_congr_hom hpq.symm _ _ _ _
  have : IsScalarTower B C A := .of_algebraMap_eq' (by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      hcomp]
    rfl)
  let _ : MulSemiringAction G A :=
    sectionsAction hT W fun g ↦ preimage_le_preimage_of_comp_eq (hTp g) V
  have : SMulCommClass G B A := ⟨fun g r s ↦ by
    change (T g).appLE _ _ _ (p.app V r * s) = p.app V r * (T g).appLE _ _ _ s
    rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE, appLE_congr_hom (hTp g) _ _ _ le_rfl]⟩
  have : Algebra.IsInvariant B A G := ⟨fun s hs ↦ (hsec V).2 s hs⟩
  have hinj : Function.Injective (algebraMap B A) := (hsec V).1
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : Module.Finite B A := IsFinite.finite_app p V hV
  obtain ⟨hC1, hC2⟩ := (sectionsAreInvariant_iff_of_eq hE).mp (hsec' W')
  have hC : Function.Injective (algebraMap C A) := hC1
  have hCH : ∀ a : A, a ∈ Set.range (algebraMap C A) ↔ ∀ h ∈ H, h • a = a := by
    intro a
    constructor
    · rintro ⟨c, rfl⟩ h hh
      change (T h).appLE W W _ (p'.appLE W' W hE.le c) = p'.appLE W' W hE.le c
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      exact congr($(appLE_congr_hom (hTp' ⟨h, hh⟩) W' W _ hE.le) c)
    · intro ha
      exact hC2 a fun h ↦ ha h h.2
  let Q := (hW.primeIdealOf ⟨x, hx⟩).asIdeal
  let Q' := (hW'.primeIdealOf ⟨p' x, hx'⟩).asIdeal
  have hQ' : Q' = Q.comap (algebraMap C A) :=
    congr($(IsAffineOpen.comap_primeIdealOf_appLE W' hW' W hW hE.le hx).1).symm
  have hdec : decompositionGroup T x ⊆ H → MulAction.stabilizer G Q ≤ H := fun hD g hg ↦
    hD (mem_decompositionGroup_of_mem_stabilizer hW hx hT _ g hg)
  constructor
  · intro hI
    have hIH : Q.inertia G ≤ H := fun g hg ↦ hI (mem_inertiaGroup_of_mem_inertia hW hx hT _ g hg)
    have h := isEtaleAt_of_range_eq_fixedPoints_of_inertia_le hinj H hC hCH Q hIH
    have h' : ∀ (J : Ideal C) [J.IsPrime], J = Q.comap (algebraMap C A) →
        Algebra.IsEtaleAt B J := by
      rintro J _ rfl
      exact h
    exact (formallyEtale_stalkMap_iff V hV W' hW' le_rfl hx').mpr (h' Q' hQ')
  · intro hD
    obtain ⟨-, hbij⟩ := isEtaleAt_and_bijective_of_stabilizer_le hinj H hC hCH Q (hdec hD)
    have key : ∀ c : C, ∃ s b : B, algebraMap B C s ∉ Q' ∧
        algebraMap B C s * c - algebraMap B C b ∈ Q' := by
      intro c
      obtain ⟨s, b, hs, hsb⟩ := exists_mul_sub_mem_of_surjective_residueFieldMap _ hbij.2 c
      rw [hQ']
      exact ⟨s, b, hs, hsb⟩
    let φ := (q.residueFieldMap (p' x)).hom
    have hy : q (p' x) ∈ V := hx'
    have hφ : ∀ b : B, φ (Y.evaluation V (q (p' x)) hy b) =
        X'.evaluation W' (p' x) hx' (algebraMap B C b) := by
      intro b
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      exact Scheme.evaluation_naturality_apply q (p' x) hy b
    have hev : ∀ c : C, X'.evaluation W' (p' x) hx' c ∈ Set.range φ := by
      intro c
      obtain ⟨s, b, hs, hsb⟩ := key c
      rw [mem_primeIdealOf_iff_evaluation_eq_zero hW' hx'] at hs hsb
      rw [map_sub, map_mul, sub_eq_zero, ← hφ, ← hφ] at hsb
      rw [← hφ] at hs
      refine ⟨Y.evaluation V (q (p' x)) hy b * (Y.evaluation V (q (p' x)) hy s)⁻¹, ?_⟩
      rw [map_mul, map_inv₀, ← hsb, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    intro z
    obtain ⟨z₀, rfl⟩ := X'.residue_surjective (p' x) z
    let _ := X'.presheaf.algebra_section_stalk ⟨p' x, hx'⟩
    have := hW'.isLocalization_stalk ⟨p' x, hx'⟩
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q'.primeCompl z₀
    have ht : X'.evaluation W' (p' x) hx' t ≠ 0 := by
      rw [Ne, ← mem_primeIdealOf_iff_evaluation_eq_zero hW' hx']
      exact t.2
    have hspec := congr_arg (X'.residue (p' x))
      (IsLocalization.mk'_spec (X'.presheaf.stalk (p' x)) c t)
    rw [map_mul] at hspec
    have hspec' : X'.residue (p' x) (IsLocalization.mk' (X'.presheaf.stalk (p' x)) c t) *
        X'.evaluation W' (p' x) hx' t = X'.evaluation W' (p' x) hx' c := hspec
    obtain ⟨u, hu⟩ := hev c
    obtain ⟨v, hv⟩ := hev t
    refine ⟨u * v⁻¹, ?_⟩
    rw [map_mul, map_inv₀, hu, hv, ← hspec', mul_assoc, mul_inv_cancel₀ ht, mul_one]

include hT hpq hsec' in
/-- V.1.5 for `X' = X/H`: `X'` is affine and locally of finite type over `Y`. -/
lemma isAffineHom_and_locallyOfFiniteType_of_comp_eq :
    IsAffineHom q ∧ LocallyOfFiniteType q := by
  have h1 : IsAffineHom (p' ≫ q) := by rw [hpq]; infer_instance
  have h2 : LocallyOfFiniteType (p' ≫ q) := by rw [hpq]; infer_instance
  exact ⟨(isAffineHom_comp_iff (hT.subgroup H) hTp' (fun U _ ↦ hsec' U) q).mp h1,
    locallyOfFiniteType_of_comp (hT.subgroup H) hTp' (fun U _ ↦ hsec' U) q⟩

include hT hsec hpq hsec' in
/-- V.2.2 (ii), on the local rings: let `Y` be locally noetherian, `p : X ⟶ Y` finite and a
quotient of `X` by `G` as in V.1.3, `H ≤ G`, and `p' : X ⟶ X'`, `q : X' ⟶ Y` with `p' ≫ q = p`,
`p'` a quotient of `X` by `H` as in V.1.3 (so `X' = X/H`). If `H` contains the inertia group of
`x`, then `𝒪_{Y,y} → 𝒪_{X',x'}` is formally étale, `x' = p' x`. The étaleness of `q` in a
neighbourhood of `x'`, as in SGA, is `exists_etale_of_inertiaGroup_subset`. -/
theorem formallyEtale_stalkMap_of_inertiaGroup_subset (x : X) (hI : inertiaGroup T x ⊆ H) :
    (q.stalkMap (p' x)).hom.FormallyEtale := by
  have := (isAffineHom_and_locallyOfFiniteType_of_comp_eq hT H hpq hTp' hsec').1
  obtain ⟨V, hV, hxV⟩ := exists_isAffineOpen_mem (p x)
  exact (formallyEtale_stalkMap_and_surjective_residueFieldMap_of_isAffineOpen hT hTp hsec H hpq
    hTp' hsec' x hV hxV).1 hI

include hT hsec hpq hsec' in
/-- V.2.2 (ii): let `Y` be locally noetherian, `p : X ⟶ Y` finite and a quotient of `X` by the
finite group `G` as in V.1.3 (invariant, with `𝒪_Y = p_*(𝒪_X)^G`), `H ≤ G`, and `p' : X ⟶ X'`,
`q : X' ⟶ Y` with `p' ≫ q = p`, `p'` a quotient of `X` by `H` as in V.1.3 (so `X' = X/H`). If `H`
contains the inertia group of `x ∈ X`, then `X'` is étale over `Y` at `x' = p' x`: `q` is étale on
an open neighbourhood of `x'`. This is SGA's statement; for `X' = Spec_Y (p_* 𝒪_X)^H` see
`exists_etale_fromQuotient_of_inertiaGroup_subset`. -/
theorem exists_etale_of_inertiaGroup_subset (x : X) (hI : inertiaGroup T x ⊆ H) :
    ∃ U : X'.Opens, p' x ∈ U ∧ Etale (U.ι ≫ q) := by
  have := (isAffineHom_and_locallyOfFiniteType_of_comp_eq hT H hpq hTp' hsec').2
  have : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr this
  exact exists_etale_of_formallyEtale_stalkMap q _
    (formallyEtale_stalkMap_of_inertiaGroup_subset hT hTp hsec H hpq hTp' hsec' x hI)

include hT hsec hpq hsec' in
/-- V.2.2 (i), residue fields: in the situation of `exists_etale_of_inertiaGroup_subset`, if `H`
contains the decomposition group of `x`, then `κ(y) → κ(x')` is bijective (`x' = p' x`,
`y = q x' = p x`). -/
theorem bijective_residueFieldMap_of_decompositionGroup_subset (x : X)
    (hD : decompositionGroup T x ⊆ H) : Function.Bijective (q.residueFieldMap (p' x)) := by
  have := (isAffineHom_and_locallyOfFiniteType_of_comp_eq hT H hpq hTp' hsec').1
  obtain ⟨V, hV, hxV⟩ := exists_isAffineOpen_mem (p x)
  exact ⟨(q.residueFieldMap (p' x)).hom.injective,
    (formallyEtale_stalkMap_and_surjective_residueFieldMap_of_isAffineOpen hT hTp hsec H hpq
      hTp' hsec' x hV hxV).2 hD⟩

include hT hsec hpq hsec' in
/-- V.2.2 (i), in the form of EGA IV 17.6.3: let `Y` be locally noetherian, `p : X ⟶ Y` finite
and a quotient of `X` by the finite group `G` as in V.1.3, `H ≤ G`, and `p' : X ⟶ X'`,
`q : X' ⟶ Y` with `p' ≫ q = p`, `p'` a quotient of `X` by `H` as in V.1.3 (so `X' = X/H`). If `H`
contains the decomposition group of `x ∈ X`, then `q` is étale on an open neighbourhood of
`x' = p' x` and `κ(y) → κ(x')` is bijective. SGA's formulation, that `𝒪_y → 𝒪_{x'}` induces an
isomorphism on completions, is `bijective_completionMap_of_decompositionGroup_subset`. -/
theorem exists_etale_and_bijective_of_decompositionGroup_subset (x : X)
    (hD : decompositionGroup T x ⊆ H) :
    (∃ U : X'.Opens, p' x ∈ U ∧ Etale (U.ι ≫ q)) ∧
      Function.Bijective (q.residueFieldMap (p' x)) :=
  ⟨exists_etale_of_inertiaGroup_subset hT hTp hsec H hpq hTp' hsec' x
      ((inertiaGroup_subset_decompositionGroup T x).trans hD),
    bijective_residueFieldMap_of_decompositionGroup_subset hT hTp hsec H hpq hTp' hsec' x hD⟩

omit [Finite G] [IsFinite p] [IsLocallyNoetherian Y] [IsAffineHom p'] in
/-- If `f` is flat on an open neighbourhood `U` of `x`, its stalk map at `x` is flat. -/
lemma flat_stalkMap_of_flat_ι (f : X' ⟶ Y) (U : X'.Opens) {x' : X'} (hx : x' ∈ U)
    [Flat (U.ι ≫ f)] : (f.stalkMap x').hom.Flat := by
  obtain ⟨u, rfl⟩ : ∃ u : U.toScheme, U.ι u = x' := ⟨⟨x', hx⟩, rfl⟩
  have h := Flat.stalkMap (U.ι ≫ f) u
  have h' : (f.stalkMap (U.ι u) ≫ U.ι.stalkMap u).hom.Flat := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact h
  exact (RingHom.Flat.respectsIso.cancel_right_isIso _ _).mp h'

include hT hsec hpq hsec' in
/-- V.2.2 (i): let `Y` be locally noetherian, `p : X ⟶ Y` finite and a quotient of `X` by the
finite group `G` as in V.1.3, `H ≤ G`, and `p' : X ⟶ X'`, `q : X' ⟶ Y` with `p' ≫ q = p`, `p'` a
quotient of `X` by `H` as in V.1.3 (so `X' = X/H`). If `H` contains the decomposition group of
`x ∈ X`, then `𝒪_y → 𝒪_{x'}` induces an isomorphism on the completions (`x' = p' x`,
`y = q x' = p x`; `completionMap` is the map of `𝔪`-adic completions). This is SGA's statement;
it is deduced from `exists_etale_and_bijective_of_decompositionGroup_subset` by I.4.4. -/
theorem bijective_completionMap_of_decompositionGroup_subset (x : X)
    (hD : decompositionGroup T x ⊆ H) :
    letI := (q.stalkMap (p' x)).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (q (p' x))) (X'.presheaf.stalk (p' x))) :=
      inferInstanceAs (IsLocalHom (q.stalkMap (p' x)).hom)
    Function.Bijective
      (ExposeI.completionMap (Y.presheaf.stalk (q (p' x))) (X'.presheaf.stalk (p' x))) := by
  have hft := (isAffineHom_and_locallyOfFiniteType_of_comp_eq hT H hpq hTp' hsec').2
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨⟨U, hxU, hU⟩, hk⟩ :=
    exists_etale_and_bijective_of_decompositionGroup_subset hT hTp hsec H hpq hTp' hsec' x hD
  let _ := (q.stalkMap (p' x)).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (q (p' x))) (X'.presheaf.stalk (p' x))) :=
    inferInstanceAs (IsLocalHom (q.stalkMap (p' x)).hom)
  have hess : Algebra.EssFiniteType (Y.presheaf.stalk (q (p' x))) (X'.presheaf.stalk (p' x)) :=
    LocallyOfFiniteType.stalkMap q (p' x)
  have hfet : Algebra.FormallyEtale (Y.presheaf.stalk (q (p' x))) (X'.presheaf.stalk (p' x)) :=
    formallyEtale_stalkMap_of_etale_ι q U hxU
  have hflat : Module.Flat (Y.presheaf.stalk (q (p' x))) (X'.presheaf.stalk (p' x)) :=
    flat_stalkMap_of_flat_ι q U hxU
  exact (ExposeI.isEtaleLocalHom_iff_bijective_completionMap _ _ hk).mp
    ⟨hflat, ExposeI.isUnramifiedLocalHom_iff_formallyUnramified.mpr inferInstance⟩

end Scheme

section RelativeQuotient

variable {G : Type*} [Group G] [Finite G] {X Y : Scheme.{u}} {T : G → (X ⟶ X)}
  (hT : IsRightAction T) {p : X ⟶ Y} (hTp : ∀ g, T g ≫ p = p) [IsFinite p]
  [IsLocallyNoetherian Y] (hsec : ∀ U, SectionsAreInvariant T p hTp U) (H : Subgroup G)

include hT hsec in
/-- V.2.2 (ii), with `X' = X/H` the quotient `Spec_Y (p_* 𝒪_X)^H` of Cor. V.1.8: let `Y` be
locally noetherian and `p : X ⟶ Y` finite and a quotient of `X` by the finite group `G` as in
V.1.3. If `H ≤ G` contains the inertia group of `x ∈ X`, then `X/H` is étale over `Y` at the image
of `x`. -/
theorem exists_etale_fromQuotient_of_inertiaGroup_subset (x : X) (hI : inertiaGroup T x ⊆ H) :
    let hH : ∀ h : H, T h ≫ p = p := fun h ↦ hTp h
    ∃ U : (quotientScheme hH).Opens, toQuotient hH x ∈ U ∧ Etale (U.ι ≫ fromQuotient hH) :=
  exists_etale_of_inertiaGroup_subset hT hTp hsec H (toQuotient_fromQuotient _)
    (comp_toQuotient _) (sectionsAreInvariant_toQuotient _) x hI

include hT hsec in
/-- V.2.2 (i), with `X' = X/H` the quotient `Spec_Y (p_* 𝒪_X)^H` of Cor. V.1.8: let `Y` be
locally noetherian and `p : X ⟶ Y` finite and a quotient of `X` by the finite group `G` as in
V.1.3. If `H ≤ G` contains the decomposition group of `x ∈ X`, then `X/H` is étale over `Y` at
the image `x'` of `x` and `κ(y) → κ(x')` is bijective; equivalently `𝒪_y → 𝒪_{x'}` induces an
isomorphism on completions (`bijective_completionMap_of_decompositionGroup_subset`). -/
theorem exists_etale_and_bijective_fromQuotient_of_decompositionGroup_subset (x : X)
    (hD : decompositionGroup T x ⊆ H) :
    let hH : ∀ h : H, T h ≫ p = p := fun h ↦ hTp h
    (∃ U : (quotientScheme hH).Opens, toQuotient hH x ∈ U ∧ Etale (U.ι ≫ fromQuotient hH)) ∧
      Function.Bijective ((fromQuotient hH).residueFieldMap (toQuotient hH x)) :=
  exists_etale_and_bijective_of_decompositionGroup_subset hT hTp hsec H (toQuotient_fromQuotient _)
    (comp_toQuotient _) (sectionsAreInvariant_toQuotient _) x hD

end RelativeQuotient

end SGA.SGA1.ExposeV
