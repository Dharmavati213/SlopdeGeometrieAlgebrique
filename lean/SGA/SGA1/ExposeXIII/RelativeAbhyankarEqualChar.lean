/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZero
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGeneric
import SGA.SGA1.ExposeXIII.RelativeAbhyankarReduced

/-!
# SGA 1, Exposé XIII, 5.5 over a regular base of equal characteristic

Let `S` be locally noetherian with regular local rings, `p : X ⟶ S`, `D = Σ div fᵢ` with strictly
normal crossings relative to `S`, `x̄` a geometric point over `x ∈ Supp D`, `s = p(x)`,
`R₀ = 𝒪_{S,s}` (a regular local domain, fraction field `K₀`) and `A = 𝒪^{sh}_{X,x̄}`. Then `A` is
regular and the `fᵢ` (`i ∈ I(x)`) are part of a regular system of parameters (XIII.5.4 over a
regular base), so XIII.5.5 is the absolute lemma XIII.5.2 for `A`, in equal characteristic, as
soon as `V₁` is tamely ramified along the `(fᵢ)` (XIII.2.3 c)).

That tameness is deduced from the hypothesis of XIII.5.5 at the geometric point
`s̄ : Spec Ω ⟶ Spec R₀ ⟶ S`, `Ω = \overline{K₀}`, which lies over the maximal point of `S` through
`s` (`isMaximalPointOf_fromSpecStalk`). Since `Spec R₀ ⟶ S` is a monomorphism, the geometric
fibre is `Spec A ×_S Spec Ω = Spec (A ⊗_{R₀} Ω)`. Over `(a_j)` (which meets `R₀` in `0`) it has a
point `y`, minimal in its fibre, whose local ring is radicial over a local ring `R₁` of
`A_(a_j) ⊗_{K₀} K₀^{sep}` (`exists_indEtale_radicial_localization_tensorProduct`), and
`isTamelyRamifiedAt_of_isTamelyRamifiedSheafAt_of_indEtale` descends the hypothesis at `y`.

* `isMaximalPointOf_fromSpecStalk`: the generic point of `Spec 𝒪_{S,s}` (a domain) maps to a
  maximal point of `S`.
* `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk'` (`A` a domain with
  `A_(a_j)` discrete valuation rings, e.g. normal) and
  `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk` (`A` regular): the hypothesis of
  XIII.5.5 gives XIII.2.3 c), when `Spec A ⟶ S` factors through `Spec R₀`, `R₀ = 𝒪_{S,s}` a
  domain, `(a_j) ∩ R₀ = 0` and `A ⊗_{R₀} \overline{K₀}` is reduced.
* `stalkMap_mem_span_germ_eq_zero`: `(f_I) ∩ 𝒪_{S,s} = 0` in `𝒪_{X,x}` (flatness of `V(f_I)`).
* `relativeAbhyankarOver_of_isRegular_of_equalChar`, `relativeAbhyankarOver_of_isRegular_of_charP`:
  XIII.5.5 over a regular base of equal characteristic, e.g. of characteristic `p`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open ExposeV

/-- If `𝒪_{S,s}` is a domain, the image in `S` of its generic point (through any injective map
to a field `Ω`) is a maximal point of `S`: a generization of it is a generization of `s`, hence
in the image of `Spec 𝒪_{S,s} ⟶ S`, which is an embedding. -/
theorem isMaximalPointOf_fromSpecStalk {S : Scheme.{u}} (s : S) [IsDomain (S.presheaf.stalk s)]
    (Ω : Type u) [Field Ω] (φ : S.presheaf.stalk s ⟶ CommRingCat.of Ω)
    (hφ : Function.Injective φ.hom) :
    IsMaximalPointOf Set.univ ((Spec.map φ ≫ S.fromSpecStalk s) (IsLocalRing.closedPoint Ω)) := by
  let η : Spec (S.presheaf.stalk s) := Spec.map φ (IsLocalRing.closedPoint Ω)
  have hη : η.asIdeal = ⊥ := by
    change Ideal.comap φ.hom (maximalIdeal Ω) = ⊥
    rw [maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hφ]
  refine ⟨trivial, fun z _ hz ↦ ?_⟩
  change z ⤳ S.fromSpecStalk s η at hz
  change z = S.fromSpecStalk s η
  have hzs : z ⤳ s := hz.trans (((IsLocalRing.specializes_closedPoint η).map
    (S.fromSpecStalk s).continuous).trans (specializes_of_eq Scheme.fromSpecStalk_closedPoint))
  obtain ⟨z', rfl⟩ : z ∈ Set.range (S.fromSpecStalk s) := by
    rw [Scheme.range_fromSpecStalk]
    exact hzs
  have hz' : z' ⤳ η := ((S.fromSpecStalk s).isEmbedding.isInducing.specializes_iff).mp hz
  have hle : z'.asIdeal ≤ η.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hz'
  have : z' = η := PrimeSpectrum.ext (le_antisymm hle (by rw [hη]; exact bot_le))
  rw [this]

set_option backward.isDefEq.respectTransparency false in
/-- The stalk map of `Spec S ⟶ Spec R` at `p`, in terms of the localizations: it sends the image
of `x ∈ R` in `R_{φ⁻¹ p}` to the image of `φ x` in `S_p`. -/
lemma stalkMap_specMap_stalkIso_inv_algebraMap {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (p : PrimeSpectrum S) (x : R) :
    (Spec.map φ).stalkMap p ((Spec.stalkIso R (Spec.map φ p)).inv.hom
      (algebraMap R (Localization.AtPrime (Spec.map φ p).asIdeal) x)) =
      (Spec.stalkIso S p).inv.hom (algebraMap S (Localization.AtPrime p.asIdeal) (φ x)) := by
  refine (Scheme.localRingHom_comp_stalkIso_apply φ p _).symm.trans ?_
  have h : (Spec.stalkIso R (PrimeSpectrum.comap φ.hom p)).hom.hom
      ((Spec.stalkIso R (PrimeSpectrum.comap φ.hom p)).inv.hom
        (algebraMap R (Localization.AtPrime (PrimeSpectrum.comap φ.hom p).asIdeal) x)) =
      algebraMap R (Localization.AtPrime (PrimeSpectrum.comap φ.hom p).asIdeal) x :=
    Iso.inv_hom_id_apply _ _
  erw [h, Localization.localRingHom_to_map]

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the hypothesis over a base which is not a field. Let `A` be a domain, `aᵢ`
(`i ∈ I`) nonzero elements with `(a_j)` prime, `A_(a_j)` a discrete valuation ring and
`aᵢ ∉ (a_j)` for `i ≠ j` (e.g. `A` regular and the `aᵢ` part of a regular system of parameters,
or `A` normal and the `div aᵢ` distinct and integral), `U₁ = D(∏ aᵢ) ⊆ Spec A`, `s` a point of a
scheme `S` with `R₀ = 𝒪_{S,s}` a domain, `φ₀ : R₀ → A` with `(a_j) ∩ R₀ = 0` for all `j` and
`A ⊗_{R₀} \overline{K₀}` reduced (`K₀ = Frac R₀`), and `V₁` an étale covering of `U₁` which is
tamely ramified along `Spec A - U₁` (XIII.2.1.1) at every geometric point of `S` over a maximal
point, for `Spec A ⟶ Spec R₀ ⟶ S`. Then `Γ(V₁)` is tamely ramified along `Σ div aᵢ` (XIII.2.3 c)).
Only the geometric point `Spec \overline{K₀} ⟶ S` is used: the geometric generic fibre is
`Spec (A ⊗_{R₀} \overline{K₀})`, and at a point minimal over `(a_j)` its local ring is radicial
over a local ring of `A_(a_j) ⊗_{K₀} K₀^{sep}`. -/
theorem isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk' (A : Type u) [CommRing A]
    [IsDomain A] {I : Type} [Fintype I] (a : I → A) (ha0 : ∀ i, a i ≠ 0)
    (hdvr : ∀ j, ∃ _ : (Ideal.span {a j}).IsPrime,
      IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {a j})))
    (hsep : ∀ i j, i ≠ j → a i ∉ Ideal.span {a j}) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) {S : Scheme.{u}} (s : S)
    [IsDomain (S.presheaf.stalk s)] (φ₀ : S.presheaf.stalk s ⟶ CommRingCat.of A)
    (hP : ∀ j, (Ideal.span {a j}).comap φ₀.hom = ⊥)
    (hred : letI := φ₀.hom.toAlgebra
      IsReduced (A ⊗[S.presheaf.stalk s] AlgebraicClosure (FractionRing (S.presheaf.stalk s))))
    (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s' (IsLocalRing.closedPoint Ω)) →
      haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (Spec.map φ₀ ≫ S.fromSpecStalk s) (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω s') :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong a Γ(V₁.left, ⊤) := by
  classical
  let R₀ := S.presheaf.stalk s
  let _ : Algebra R₀ A := φ₀.hom.toAlgebra
  let K₀ := FractionRing R₀
  let Ω := AlgebraicClosure K₀
  let r := ringExpChar K₀
  let m := S.fromSpecStalk s
  let T := A ⊗[R₀] Ω
  -- the geometric point `sg : Spec Ω ⟶ Spec R₀ ⟶ S`, over a maximal point of `S`
  let sg : Spec (.of Ω) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R₀ Ω)) ≫ m
  have hR₀Ω : Function.Injective (algebraMap R₀ Ω) := by
    rw [IsScalarTower.algebraMap_eq R₀ K₀ Ω]
    exact (algebraMap K₀ Ω).injective.comp (IsFractionRing.injective R₀ K₀)
  -- the geometric fibre `Z = Spec A ×_S Spec Ω ≅ Spec (A ⊗_{R₀} Ω)`
  let q := Spec.map (CommRingCat.ofHom (algebraMap R₀ A)) ≫ m
  have hV' : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω sg :=
    hV Ω sg (isMaximalPointOf_fromSpecStalk s Ω _ hR₀Ω)
  have hpb := IsPullback.of_isLimit (pullbackIsPullbackOfCompMono
    (Spec.map (CommRingCat.ofHom (algebraMap R₀ A))) (Spec.map (CommRingCat.ofHom
      (algebraMap R₀ Ω))) m)
  let f : pullback q sg ⟶ Spec (.of T) := hpb.isoPullback.inv ≫ (pullbackSpecIso R₀ A Ω).hom
  let g : Spec (.of T) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  have hf : f ≫ g = pullback.fst q sg := by
    rw [Category.assoc, pullbackSpecIso_hom_fst]
    exact hpb.isoPullback_inv_fst
  have hfst (z : ↥(pullback q sg)) : pullback.fst q sg z = g (f z) := by
    rw [← hf]
    rfl
  have hinv (z : ↥(pullback q sg)) : (inv f) (f z) = z := by
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  intro j Q _ hQ
  obtain ⟨_, _⟩ := hdvr j
  -- a point `y` of `Z` minimal over `(a_j)`
  obtain ⟨Q₀, hQ₀, hQ₀P, hmin⟩ := exists_isPrime_comap_eq_minimal (Ω := Ω) (Ideal.span {a j})
    (hP j)
  let y : ↥(pullback q sg) := (inv f) ⟨Q₀, hQ₀⟩
  have hfy : f y = ⟨Q₀, hQ₀⟩ := by
    change f ((inv f) _) = _
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hyP : Ideal.span {a j} =
      (f y).asIdeal.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* T) := by
    rw [hfy]
    exact hQ₀P
  have hy : (pullback.fst q sg y).asIdeal = Ideal.span {a j} := by
    rw [hfst, hyP]
    rfl
  have hfib (z : ↥(pullback q sg)) (hz : pullback.fst q sg z = pullback.fst q sg y)
      (hzy : z ⤳ y) : z = y := by
    have h1 : (f z).asIdeal ≤ Q₀ := by
      rw [← show (f y).asIdeal = Q₀ by rw [hfy]]
      exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hzy.map f.continuous)
    have h2 : (f z).asIdeal.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* T) =
        Ideal.span {a j} := by
      rw [← hy, ← hz, hfst]
      rfl
    have h3 : f z = f y := by
      rw [hfy]
      exact PrimeSpectrum.ext (hmin _ (f z).isPrime h2 h1)
    rw [← hinv z, h3, hinv]
  -- the factorization `A_(a_j) → R₁ → T_Q`
  have : ExpChar K₀ r := ringExpChar.expChar K₀
  obtain ⟨R₁, _, _, _, _, _, _, hm, _, χ₀, _, hχ₀inj, hχ₀rad, hχ₀A⟩ :=
    exists_indEtale_radicial_localization_tensorProduct (Ω := Ω) (Ideal.span {a j}) (hP j) r
      (f y).asIdeal hyP
  -- `T_Q ≅ 𝒪_{Z,y}`
  let ι : CommRingCat.of (Localization.AtPrime (f y).asIdeal) ⟶ (pullback q sg).presheaf.stalk y :=
    (Spec.stalkIso (.of T) (f y)).inv ≫ f.stalkMap y
  let eι := (asIso ι).commRingCatIsoToRingEquiv
  have : IsReduced T := hred
  have : IsReduced (Localization.AtPrime (f y).asIdeal) :=
    isReduced_localizationPreserves (f y).asIdeal.primeCompl _ ‹_›
  have : IsDomain (Localization.AtPrime (f y).asIdeal) :=
    isDomain_of_injective_of_pow_mem_range χ₀ hχ₀inj r (expChar_pos K₀ r) hχ₀rad
  have : IsDomain ((pullback q sg).presheaf.stalk y) :=
    Function.Injective.isDomain eι.symm.toRingHom eι.symm.injective
  let χ : R₁ →+* (pullback q sg).presheaf.stalk y := eι.toRingHom.comp χ₀
  have : IsLocalHom eι.toRingHom := ⟨fun _ ha ↦ (MulEquiv.isUnit_map eι.toMulEquiv).mp ha⟩
  have hχinj : Function.Injective χ := eι.injective.comp hχ₀inj
  have hχrad (t : (pullback q sg).presheaf.stalk y) : ∃ n : ℕ, t ^ r ^ n ∈ χ.range := by
    obtain ⟨n, c, hc⟩ := hχ₀rad (eι.symm t)
    refine ⟨n, c, ?_⟩
    change eι (χ₀ c) = _
    rw [hc, map_pow, RingEquiv.apply_symm_apply]
  have hχ (x : A) : χ (algebraMap _ R₁ (algebraMap A (Localization.AtPrime (Ideal.span {a j})) x)) =
      (pullback.fst q sg).stalkMap y ((Spec.stalkIso (.of A) (pullback.fst q sg y)).inv.hom
        (algebraMap A (Localization.AtPrime (pullback.fst q sg y).asIdeal) x)) := by
    change eι (χ₀ _) = _
    rw [hχ₀A, ← hf, Scheme.Hom.stalkMap_comp, CommRingCat.comp_apply]
    have key := stalkMap_specMap_stalkIso_inv_algebraMap
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* T)) (f y) x
    exact congrArg (f.stalkMap y).hom key.symm
  exact isTamelyRamifiedAt_of_isTamelyRamifiedSheafAt_of_indEtale A a ha0 j
    (fun i hi ↦ hsep i j hi) U₁ hU q Ω sg V₁ hV' y hy hfib R₁ hm χ hχinj r hχrad hχ Q hQ

/-- XIII.5.5, the hypothesis over a base which is not a field, for a regular local ring `A` and
`aᵢ` part of a regular system of parameters
(`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk'`). -/
theorem isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk (A : Type u) [CommRing A]
    [IsRegularLocalRing A] {I : Type} [Fintype I] (a : I → A)
    (ha : IsPartOfRegularSystemOfParameters a) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) {S : Scheme.{u}} (s : S)
    [IsDomain (S.presheaf.stalk s)] (φ₀ : S.presheaf.stalk s ⟶ CommRingCat.of A)
    (hP : ∀ j, (Ideal.span {a j}).comap φ₀.hom = ⊥)
    (hred : letI := φ₀.hom.toAlgebra
      IsReduced (A ⊗[S.presheaf.stalk s] AlgebraicClosure (FractionRing (S.presheaf.stalk s))))
    (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s' (IsLocalRing.closedPoint Ω)) →
      haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (Spec.map φ₀ ≫ S.fromSpecStalk s) (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω s') :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong a Γ(V₁.left, ⊤) :=
  isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk' A a ha.ne_zero
    ha.isDiscreteValuationRing_localization (fun _ _ hij ↦ ha.notMem_span_singleton hij) U₁ hU s
    φ₀ hP hred V₁ hV

section Main

/-- Equal characteristic passes along a local homomorphism out of a local domain: if
`ringChar R₀ = ringChar κ(R₀)`, then `ringChar A = ringChar κ(A)`. -/
lemma ringChar_eq_ringChar_residueField_of_isLocalHom {R₀ A : Type*} [CommRing R₀] [IsDomain R₀]
    [IsLocalRing R₀] [CommRing A] [IsLocalRing A] (φ : R₀ →+* A) [IsLocalHom φ]
    (h : ringChar R₀ = ringChar (ResidueField R₀)) : ringChar A = ringChar (ResidueField A) := by
  rcases CharP.char_is_prime_or_zero R₀ (ringChar R₀) with hp | h0
  · have : Fact (ringChar R₀).Prime := ⟨hp⟩
    let ψ : ZMod (ringChar R₀) →+* R₀ := ZMod.castHom (dvd_refl _) R₀
    rw [ringChar_eq_of_ringHom (φ.comp ψ), ringChar_eq_of_ringHom ((residue A).comp (φ.comp ψ))]
  · rw [h0] at h
    have : CharP (ResidueField R₀) 0 := ringChar.of_eq h.symm
    have : CharZero (ResidueField R₀) := CharP.charP_to_charZero _
    have : CharZero (ResidueField A) :=
      (RingHom.charZero_iff (ResidueField.map φ).injective).mp inferInstance
    have : CharZero A := (residue A).charZero
    rw [ringChar.eq_zero, ringChar.eq_zero]

/-- The stalk map at `x` of a morphism `g` which is flat near `x` (smooth on an open
neighbourhood) is injective, when the stalks are local (it is faithfully flat). -/
lemma stalkMap_injective_of_smooth {Z S : Scheme.{u}} (g : Z ⟶ S) {W : Z.Opens} {v : Z}
    (hvW : v ∈ W) [Smooth (W.ι ≫ g)] : Function.Injective (g.stalkMap v).hom := by
  obtain ⟨w, rfl⟩ : ∃ w : W.toScheme, W.ι w = v := ⟨⟨v, hvW⟩, rfl⟩
  have h₁ : ((W.ι ≫ g).stalkMap w).hom.Flat := Flat.stalkMap _ w
  have h₂ : (g.stalkMap (W.ι w) ≫ W.ι.stalkMap w).hom.Flat := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact h₁
  have hflat : (g.stalkMap (W.ι w)).hom.Flat :=
    (RingHom.Flat.respectsIso.cancel_right_isIso _ _).mp h₂
  algebraize [(g.stalkMap (W.ι w)).hom]
  have : IsLocalHom (algebraMap (S.presheaf.stalk (g (W.ι w))) (Z.presheaf.stalk (W.ι w))) :=
    inferInstanceAs (IsLocalHom (g.stalkMap (W.ι w)).hom)
  have : Module.FaithfullyFlat (S.presheaf.stalk (g (W.ι w))) (Z.presheaf.stalk (W.ι w)) :=
    .of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective _ _

/-- XIII.5.4, consequence: for `D = Σ div fᵢ` with strictly normal crossings relative to `S` and
`x ∈ Supp D` over `s ∈ S`, the ideal `(f_I)` of `𝒪_{X,x}` (`I = I(x)`) meets `𝒪_{S,s}` in `0`:
`𝒪_{X,x}/(f_I) = 𝒪_{V(f_I),x}` is flat, hence faithfully flat, over `𝒪_{S,s}`. -/
lemma stalkMap_mem_span_germ_eq_zero {X S : Scheme.{u}} (p : X ⟶ S) {ι : Type} [Finite ι]
    (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f) (x : X)
    (hx : x ∈ ⋃ i, X.zeroLocus {f i}) (c : S.presheaf.stalk (p x))
    (hc : p.stalkMap x c ∈ Ideal.span (Set.range fun i : {i | x ∈ X.zeroLocus {f i}} ↦
      X.presheaf.germ ⊤ x trivial (f i))) : c = 0 := by
  obtain ⟨n, m, -, -, v, hv, hZ⟩ := hf x hx
  obtain ⟨W, hvW, hW⟩ := hZ
  have : Smooth (W.ι ≫ (zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι ≫ p) :=
    SmoothOfRelativeDimension.smooth m _
  have hinj := stalkMap_injective_of_smooth
    ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι ≫ p) hvW
  have hker := Scheme.IdealSheafData.ker_stalkMap_subschemeι_ofIdealTop
    (Ideal.span (f '' {i | x ∈ X.zeroLocus {f i}})) v
  -- transport along `ι v = x`
  revert c hc
  generalize hI : {i | x ∈ X.zeroLocus {f i}} = I at *
  subst hv
  intro c hc
  apply hinj
  have hcomp : ((zeroSubscheme f I).subschemeι ≫ p).stalkMap v =
      p.stalkMap _ ≫ (zeroSubscheme f I).subschemeι.stalkMap v :=
    Scheme.Hom.stalkMap_comp _ _ _
  have hker' : RingHom.ker ((zeroSubscheme f I).subschemeι.stalkMap v).hom =
      (Ideal.span (f '' I)).map
        (X.presheaf.germ ⊤ ((zeroSubscheme f I).subschemeι v) trivial).hom :=
    hker
  have h0 : ((zeroSubscheme f I).subschemeι.stalkMap v).hom ((p.stalkMap _).hom c) = 0 := by
    rw [← RingHom.mem_ker, hker', Ideal.map_span, Set.image_image]
    convert hc using 2
    ext y
    simp
  exact (congrArg (fun φ ↦ φ.hom c) hcomp).trans
    (h0.trans (map_zero (((zeroSubscheme f I).subschemeι ≫ p).stalkMap v).hom).symm)

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5 (relative Abhyankar lemma, existence part) over a locally noetherian base `S` whose
local rings are regular and of equal characteristic (`ringChar 𝒪_{S,s} = ringChar κ(s)` for all
`s`; e.g. `S` regular over a field, such as `𝔸ⁿ_k`). `A = 𝒪^{sh}_{X,x̄}` is regular with the `fᵢ`
(`i ∈ I(x)`) part of a regular system of parameters (XIII.5.4 over a regular base), it has equal
characteristic, and XIII.5.2 applies (`relativeAbhyankar_of_isTamelyRamifiedAlong`) once the
tameness along the `(fᵢ)` is deduced from the hypothesis of XIII.5.5 at the geometric generic
point of `Spec 𝒪_{S,s}` (`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk`). Here
`(fⱼ) ∩ 𝒪_{S,s} = 0` because `V(f_I)` is flat over `S` (`stalkMap_mem_span_germ_eq_zero`), and
`A ⊗_{𝒪_{S,s}} \overline{K₀}` is reduced because `X` is smooth over `S` near `x`
(`isReduced_strictLocalization_tensorProduct_algebraicClosure`). -/
theorem relativeAbhyankarOver_of_isRegular_of_equalChar {S : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s))
    (hchar : ∀ s : S, ringChar (S.presheaf.stalk s) = ringChar (S.residueField s)) :
    RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ hV
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  -- XIII.5.4: `𝒪_{X,x}` and `A = 𝒪^{sh}_{X,x̄}` are regular, the `fᵢ` part of a r.s.p.
  obtain ⟨hreg, hrsp⟩ :=
    isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular
      hS p f hf ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  obtain ⟨hregA, hrspA⟩ := hrsp.map_of_flat (map_maximalIdeal_strictLocalization ξ)
  have ha : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i) := by
    convert hrspA using 2 with i
    exact toStrictLocalizationTop_eq ξ (f i)
  -- `R₀ = 𝒪_{S,s}` and `φ₀ : R₀ → A`
  let s := p ξ.imagePoint
  have : IsRegularLocalRing (S.presheaf.stalk s) := hS s
  let φ₀ : S.presheaf.stalk s ⟶ CommRingCat.of ξ.strictLocalization :=
    p.stalkMap ξ.imagePoint ≫ ξ.toStrictLocalization
  have : IsLocalHom φ₀.hom := by
    change IsLocalHom (ξ.toStrictLocalization.hom.comp (p.stalkMap ξ.imagePoint).hom)
    infer_instance
  have hq : ξ.fromSpecStrictLocalization ≫ p = Spec.map φ₀ ≫ S.fromSpecStalk s := by
    simp only [φ₀, Scheme.Hom.fromSpecStrictLocalization, Spec.map_comp, Category.assoc]
    congr 1
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk p).symm
  -- equal characteristic
  have hcharA : ringChar ξ.strictLocalization = ringChar (ResidueField ξ.strictLocalization) :=
    ringChar_eq_ringChar_residueField_of_isLocalHom φ₀.hom (hchar s)
  -- `(fⱼ) ∩ R₀ = 0`
  have hP (j : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
      (Ideal.span {toStrictLocalizationTop ξ (f j)}).comap φ₀.hom = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Ideal.mem_bot]
    apply stalkMap_mem_span_germ_eq_zero p f hf ξ.imagePoint hξ c
    have key := Ideal.comap_map_eq_self_of_faithfullyFlat (B := ξ.strictLocalization)
      (Ideal.span (Set.range fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
        X.presheaf.germ ⊤ ξ.imagePoint trivial (f i)))
    rw [← key, Ideal.mem_comap]
    refine (Ideal.span_le.mpr ?_) hc
    rintro _ rfl
    rw [SetLike.mem_coe, toStrictLocalizationTop_eq]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  -- `A ⊗_{R₀} \overline{K₀}` is reduced
  have hred : letI := φ₀.hom.toAlgebra
      IsReduced (ξ.strictLocalization ⊗[S.presheaf.stalk s]
        AlgebraicClosure (FractionRing (S.presheaf.stalk s))) := by
    obtain ⟨n, -, ⟨V, hxV, hVs⟩, -⟩ := hf ξ.imagePoint hξ
    have : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
    exact isReduced_strictLocalization_tensorProduct_algebraicClosure p ξ hxV
  have hT := isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk ξ.strictLocalization
    (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) ha _
    (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) s φ₀ hP hred V₁
    fun Ω' _ _ s' hs' ↦ by
      have := hV Ω' s' hs'
      rw [fromSpecStrictLocalization_preimage_iUnion_zeroLocus, hq] at this
      exact this
  exact relativeAbhyankar_of_isTamelyRamifiedAlong f ξ hcharA ha V₁ hT

/-- XIII.5.5 (relative Abhyankar lemma, existence part) over a locally noetherian base `S` of
characteristic `p` (all local rings of characteristic `p`, e.g. `S` over `𝔽_p`) whose local rings
are regular, e.g. `𝔸ⁿ_k` or `Spec k⟦t⟧` for a field `k` of characteristic `p`
(`relativeAbhyankarOver_of_isRegular_of_equalChar`). -/
theorem relativeAbhyankarOver_of_isRegular_of_charP {S : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ s : S, CharP (S.presheaf.stalk s) p) : RelativeAbhyankarOver S :=
  relativeAbhyankarOver_of_isRegular_of_equalChar hS fun s ↦ by
    have := hp s
    let ψ : ZMod p →+* S.presheaf.stalk s := ZMod.castHom (dvd_refl p) _
    change ringChar _ = ringChar (ResidueField (S.presheaf.stalk s))
    rw [ringChar_eq_of_ringHom ψ, ringChar_eq_of_ringHom ((residue _).comp ψ)]

end Main

end SGA.SGA1.ExposeXIII
