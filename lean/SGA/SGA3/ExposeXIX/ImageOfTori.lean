/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.AffineMonoid.UniqueSums
import SGA.SGA3.ExposeXIX.CharactersAndTori

/-!
# SGA 3, Exposé XIX, for 1.5: the image of a maximal torus

Let `k` be an algebraically closed field, and `q : G ⟶ G'` a surjective homomorphism of smooth connected affine groups over `k`. Let `K` be a maximal torus of `G`.

* `injective_of_torus`: for the algebras of functions. If a torus of `G'` contains the image of `K`, its characters are determined by their values on `K`.
* `exists_point_of_torus`: every rational point of a torus of `G'` that contains the image of `K` is the image of a rational point of `K`.
* `maximal_of_image`: every torus of `G'` that contains the image of `K` is maximal.

The proof. Let `K'` be a torus that contains the image. Let `H` be the reduced identity component of the inverse image of `K'` in `G`. Then `K` is a maximal torus of `H`. A character of
`K'` that is trivial on `K` is trivial on `H` (`counit_eq_of_torus`). And `H` maps onto `K'`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res faithfullyFlat_of_injective)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- Composition of homomorphisms of Hopf algebras and of groups. -/
lemma grpHom_comp_hom {B C D : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] (g : C →ₐc[k] D) (f : B →ₐc[k] C) :
    (grpHom (g.comp f)).hom.hom = (grpHom g).hom.hom ≫ (grpHom f).hom.hom := by
  ext1
  change Spec.map (CommRingCat.ofHom ((g.comp f : B →ₐc[k] D) : B →+* D)) = Spec.map (CommRingCat.ofHom (g : C →+* D)) ≫ Spec.map (CommRingCat.ofHom (f : B →+* C))
  rw [← Spec.map_comp]
  rfl

/-- The affine group with an algebra of finite type that is a domain is smooth and connected, over an algebraically closed field. -/
lemma smooth_specGrp [IsAlgClosed k] (D : Type u) [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D] [IsDomain D] :
    IsAffineHom (specGrp k D).X.hom ∧ Smooth (specGrp k D).X.hom ∧ ConnectedSpace (specGrp k D).X.left := by
  have hlft := locallyOfFiniteType_specGrp (k := k) D
  have hred : IsReduced (specGrp k D).X.left := inferInstanceAs (IsReduced (Spec (.of D)))
  have hirr : IrreducibleSpace (specGrp k D).X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum D))
  exact ⟨inferInstanceAs (IsAffineHom (Spec.map _)), ExposeVIA.smooth_of_isReduced (specGrp k D).X, inferInstance⟩

variable [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [Smooth G.X.hom]

omit [Smooth G.X.hom] in
/-- A subtorus over an algebraically closed field is defined by a surjective homomorphism from the functions on the group to `k[ℤ^r]`. -/
lemma exists_hopfAlgebra_of_torus {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))}
    (hK : IsTorusSubgroup K) : ∃ (r : ℕ) (ρ : C →ₐc[k] MonoidAlgebra k (TorusChar.{u} r)), Function.Surjective ρ ∧
      (∀ (A : Type u) [CommRing A] [Algebra k A] (p : Pt k C A) (t : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Over.mk (𝟙 (Spec (.of k)))),
        ptEquiv A p ≫ eG.inv.hom.hom ∈ K.carrier t ↔ ∀ c, ρ c = 0 → p c = 0) ∧
      (∀ (T : Over (Spec (.of k))) (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (x : T ⟶ G.X), x ∈ K.carrier t ↔
        ∃ y : T ⟶ (specGrp k (MonoidAlgebra k (TorusChar.{u} r))).X, y ≫ (grpHom ρ).hom.hom = x ≫ eG.hom.hom.hom) ∧
      HasRankAt K (IsLocalRing.closedPoint k) r := by
  obtain ⟨r, φ, hφ, rfl⟩ := exists_torusSections_mono hK
  have hrank : HasRankAt (imageSections φ) (IsLocalRing.closedPoint k) r :=
    hasTypeAt_of_imageSections (𝟙 _) hφ (SubgroupSections.res_id _) _
  let D : Grp (Over (Spec (.of k))) := Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r))
  let t : D.X ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk D.X.hom (Category.comp_id _)
  let j₀ : D.X ⟶ G.X := φ.app t (𝟙 D.X)
  have hj₀ {Z : Over (Spec (.of k))} (f : Z ⟶ Over.mk (𝟙 (Spec (.of k)))) (y : Z ⟶ D.X) : y ≫ j₀ = φ.app f y := by
    have h1 := φ.app_comp t y (𝟙 D.X)
    rw [Category.comp_id, hom_baseObj_ext (y ≫ t) f] at h1
    exact h1.symm
  have hj₀m : IsMonHom j₀ := ExposeXVII.isMonHom_of_points (H := D) (G := G) j₀ fun T x y ↦ by
    let f : T ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk T.hom (Category.comp_id _)
    rw [hj₀ f, hj₀ f, hj₀ f, φ.app_mul]
  have hj₀mono : Mono j₀ := ⟨fun {Z} x y hxy ↦ by
    let f : Z ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk Z.hom (Category.comp_id _)
    rw [hj₀ f, hj₀ f] at hxy
    exact hφ f hxy⟩
  let j : D ⟶ G := Grp.ofHom (A := D.X) (B := G.X) j₀
  let dI : D ≅ specGrp k (MonoidAlgebra k (TorusChar.{u} r)) := diagonalizableGroupSpecIso (M := TorusChar.{u} r) k
  obtain ⟨ρ, hρ⟩ := exists_grpHom_eq (dI.inv ≫ j ≫ eG.hom)
  have hρ' : (grpHom ρ).hom.hom = dI.inv.hom.hom ≫ j₀ ≫ eG.hom.hom.hom := congr(($hρ).hom.hom)
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hcompG' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hcompD : dI.hom.hom.hom ≫ dI.inv.hom.hom = 𝟙 _ := congr(($(dI.hom_inv_id)).hom.hom)
  have i1 : IsIso dI.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso dI).inv)
  have i2 : IsIso eG.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).hom)
  have hρm : Mono (grpHom ρ).hom.hom := by
    rw [hρ']
    infer_instance
  have aff (A : Type u) [CommRing A] [HopfAlgebra k A] : IsAffineHom (specGrp k A).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hcl : IsClosedImmersion (grpHom ρ).hom.hom.left := by
    have := aff C
    have := aff (MonoidAlgebra k (TorusChar.{u} r))
    exact ExposeVIB.isClosedImmersion_of_mono (grpHom ρ)
  have hsurj : Function.Surjective ρ := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (ρ : C →+* MonoidAlgebra k (TorusChar.{u} r)))) := hcl
    exact SGA.SGA3.ExposeVIA.surjective_of_isClosedImmersion (CommRingCat.ofHom (ρ : C →+* MonoidAlgebra k (TorusChar.{u} r)))
  have hmem (T : Over (Spec (.of k))) (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (x : T ⟶ G.X) : x ∈ (imageSections φ).carrier t ↔
      ∃ y : T ⟶ (specGrp k (MonoidAlgebra k (TorusChar.{u} r))).X, y ≫ (grpHom ρ).hom.hom = x ≫ eG.hom.hom.hom := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y ≫ dI.hom.hom.hom, by rw [hρ', Category.assoc, reassoc_of% hcompD, ← hy, ← hj₀, Category.assoc]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ dI.inv.hom.hom, ?_⟩
      rw [← hj₀, ← cancel_mono eG.hom.hom.hom, Category.assoc, Category.assoc, ← hρ']
      exact hy
  refine ⟨r, ρ, hsurj, fun A _ _ p f ↦ ?_, hmem, hrank⟩
  rw [hmem]
  have e : (ptEquiv A p ≫ eG.inv.hom.hom) ≫ eG.hom.hom.hom = ptEquiv A p := by rw [Category.assoc, hcompG, Category.comp_id]
  rw [e]
  constructor
  · rintro ⟨y, hy⟩ c hc
    obtain ⟨ψ, rfl⟩ := (ptEquiv (k := k) (C := MonoidAlgebra k (TorusChar.{u} r)) A).surjective y
    rw [ptEquiv_res] at hy
    rw [← (ptEquiv (k := k) (C := C) A).injective hy, res_apply, hc, map_zero]
  · intro h
    let ψ : Pt k (MonoidAlgebra k (TorusChar.{u} r)) A :=
      WithConv.toConv (AlgHom.liftOfSurjective (ρ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r)) hsurj p.ofConv fun c hc ↦ h c hc)
    have hψ : res ρ ψ = p :=
      pt_ext fun c ↦ AlgHom.liftOfSurjective_apply (ρ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r)) hsurj p.ofConv (fun c hc ↦ h c hc) c
    exact ⟨ptEquiv A ψ, by rw [ptEquiv_res, hψ]⟩

/-- The image of a maximal torus, for the algebras of functions. Let `B ⊆ C` be Hopf algebras, where `C` is the algebra of a smooth connected affine group `G`. Let
`ρ : C → k[M]` be a maximal torus of `G`, and `ρ' : B → k[M']` a torus of the quotient that contains the image of the first one. Then `M' → M` is injective. -/
theorem injective_of_torus {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C]
    [HopfAlgebra k C] (eG : G ≅ specGrp k C) {f : B →ₐc[k] C} (hf : Function.Injective f) {M M' : Type u} [CommGroup M] [CommGroup M'] [IsDomain (MonoidAlgebra k M)]
    [IsDomain (MonoidAlgebra k M')] {ρ : C →ₐc[k] MonoidAlgebra k M} (hρ : Function.Surjective ρ)
    (hKρ : ∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → ∀ c, ρ c = 0 → p c = 0)
    (hρK : ∀ (T : Over (Spec (.of k))) (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (x : T ⟶ G.X), x ∈ K.carrier t →
      ∃ y : T ⟶ (specGrp k (MonoidAlgebra k M)).X, y ≫ (grpHom ρ).hom.hom = x ≫ eG.hom.hom.hom)
    {ρ' : B →ₐc[k] MonoidAlgebra k M'} (hρ' : Function.Surjective ρ') {v : M' →* M} (hv : ∀ b, MonoidAlgebra.mapDomainBialgHom k v (ρ' b) = ρ (f b)) :
    Function.Injective v := by
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  -- the inverse image `W` of the torus, and its reduced identity component
  have hI := HopfCommutative.isHopfIdeal_span f
  let π : C →ₐc[k] C ⧸ Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) := Bialgebra.Quotient.mkBialgHom _
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : C →+* C ⧸ Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0})) = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) := Ideal.mk_ker
  obtain ⟨W, _, _, σ, f', hσ, hf'inj, hf'ρ, -, -, -, hlift⟩ := exists_preimage hf hπ hker hρ'
  have hftW : Algebra.FiniteType k W := Algebra.FiniteType.of_surjective (σ : C →ₐ[k] W) hσ
  have hff' := faithfullyFlat_of_injective f' hf'inj
  obtain ⟨Q, hQ, hQh⟩ := HopfRadical.exists_identityPrime k W
  let τ : W →ₐc[k] W ⧸ Q := Bialgebra.Quotient.mkBialgHom Q
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  have hQp : Q.IsPrime := hQ.1.1.1
  have hQd : IsDomain (W ⧸ Q) := Ideal.Quotient.isDomain Q
  have hftQ : Algebra.FiniteType k (W ⧸ Q) := Algebra.FiniteType.of_surjective (τ : W →ₐ[k] W ⧸ Q) hτ
  -- the torus `K` is in `W`, and in its reduced identity component
  obtain ⟨w, hw⟩ := hlift (MonoidAlgebra k M) (res ρ (gen k (MonoidAlgebra k M))) (res (MonoidAlgebra.mapDomainBialgHom k v) (gen k (MonoidAlgebra k M)))
    (pt_ext fun b ↦ (hv b).symm)
  have hwσ (c : C) : w.ofConv (σ c) = ρ c := congr($hw c)
  have hQw : ∀ x, x ∈ Q → w.ofConv x = 0 := by
    have hprime : (RingHom.ker (w.ofConv : W →+* MonoidAlgebra k M)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨Q', hQ', hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker (w.ofConv : W →+* MonoidAlgebra k M)) bot_le
    have hQ'id : HopfRadical.IsIdentityPrime (k := k) Q' := ⟨hQ', fun x hx ↦ by
      obtain ⟨c, rfl⟩ := hσ x
      have h1 : w.ofConv (σ c) = 0 := hle hx
      rw [hwσ] at h1
      change Coalgebra.counit (R := k) (σ c) = 0
      rw [CoalgHomClass.counit_comp_apply, ← CoalgHomClass.counit_comp_apply ρ c, h1, map_zero]⟩
    rw [hQ.eq hQ'id]
    exact fun x hx ↦ hle hx
  have hker' (c : C) (hc : (τ.comp σ) c = 0) : ρ c = 0 := by
    rw [← hwσ]
    exact hQw _ (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  obtain ⟨ρ₀, hρ₀⟩ := HopfRadical.exists_bialgHom_factor (τ.comp σ) (hτ.comp hσ) ρ hker'
  have hρ₀' (c : C) : ρ₀ (τ (σ c)) = ρ c := congr($hρ₀ c)
  -- the group `H`
  obtain ⟨a1, a2, a3⟩ := smooth_specGrp (k := k) (W ⧸ Q)
  let c : specGrp k (W ⧸ Q) ⟶ G := grpHom (τ.comp σ) ≫ eG.inv
  have i2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have hcl₀ : IsClosedImmersion (grpHom (τ.comp σ)).hom.hom.left := IsClosedImmersion.spec_of_surjective _ (hτ.comp hσ)
  have hcl : IsClosedImmersion c.hom.hom.left := inferInstanceAs (IsClosedImmersion ((grpHom (τ.comp σ)).hom.hom.left ≫ eG.inv.hom.hom.left))
  have hcm : Mono c.hom.hom := mono_of_isClosedImmersion c.hom.hom
  have hcG : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hle : K ≤ rangeSections c (Over.mk (𝟙 (Spec (.of k)))) := fun T t x hx ↦ by
    obtain ⟨y, hy⟩ := hρK T t x hx
    refine ⟨y ≫ (grpHom ρ₀).hom.hom, ?_⟩
    change (y ≫ (grpHom ρ₀).hom.hom) ≫ (grpHom (τ.comp σ)).hom.hom ≫ eG.inv.hom.hom = x
    have h1 : (grpHom ρ₀).hom.hom ≫ (grpHom (τ.comp σ)).hom.hom = (grpHom ρ).hom.hom := by
      rw [← grpHom_comp_hom, hρ₀]
    rw [Category.assoc, reassoc_of% h1, reassoc_of% hy, hcG, Category.comp_id]
  have hK₀ : Maximal IsTorusSubgroup (comapSections c K) := maximal_comapSections c hK hle
  -- a character of the torus `K'` that is trivial on `K` is trivial
  rw [injective_iff_map_eq_one]
  intro m hm
  let E : Type u := MonoidAlgebra k (Subgroup.zpowers m)
  have hEfg : Group.FG (Subgroup.zpowers m) := (Group.fg_iff_subgroup_fg _).mpr ⟨{m}, by rw [Finset.coe_singleton, Subgroup.zpowers_eq_closure]⟩
  have hEft : Algebra.FiniteType k E := by
    have : Monoid.FG (Subgroup.zpowers m) := Group.fg_iff_monoid_fg.mp hEfg
    exact MonoidAlgebra.finiteType_of_fg
  have hEm : IsMultiplicativeType (specGrp k E) :=
    isMultiplicativeType_of_isDiagonalizable ⟨Subgroup.zpowers m, inferInstance, ⟨(diagonalizableGroupSpecIso (M := Subgroup.zpowers m) k).symm⟩⟩
  let f₀ : E →ₐc[k] MonoidAlgebra k M' := MonoidAlgebra.mapDomainBialgHom k (Subgroup.zpowers m).subtype
  have hφ (y : MonoidAlgebra k M') : ρ₀ (τ (f' y)) = MonoidAlgebra.mapDomainBialgHom k v y := by
    obtain ⟨b, rfl⟩ := hρ' y
    rw [hf'ρ, hρ₀', hv]
  have htriv := counit_eq_of_torus hK₀ (Iso.refl (specGrp k (W ⧸ Q))) hEm ((τ.comp f').comp f₀) (fun p hp ↦ by
    have hp' : ptPoints eG (res (τ.comp σ) p) ∈ K.carrier (𝟙 _) := by
      have h1 := ptPoints_comp eG (Iso.refl (specGrp k (W ⧸ Q))) (i := c) (π := τ.comp σ) (by
        change _ = 𝟙 _ ≫ (grpHom (τ.comp σ) ≫ eG.inv) ≫ eG.hom
        rw [Category.id_comp, Category.assoc, eG.inv_hom_id, Category.comp_id]) p
      rw [← h1]
      exact hp
    have h2 := hKρ _ hp'
    -- the point comes from a point of `k[M]`
    have h3 (x : W ⧸ Q) (hx : ρ₀ x = 0) : p.ofConv x = 0 := by
      obtain ⟨y, rfl⟩ := hτ x
      obtain ⟨y, rfl⟩ := hσ y
      rw [hρ₀'] at hx
      exact h2 _ hx
    have h4 : Function.Surjective ρ₀ := fun z ↦ by
      obtain ⟨y, rfl⟩ := hρ z
      exact ⟨τ (σ y), hρ₀' y⟩
    let x : MonoidAlgebra k M →ₐ[k] k := AlgHom.liftOfSurjective (ρ₀ : W ⧸ Q →ₐ[k] MonoidAlgebra k M) h4 p.ofConv h3
    have hx (y : W ⧸ Q) : x (ρ₀ y) = p.ofConv y := AlgHom.liftOfSurjective_apply (ρ₀ : W ⧸ Q →ₐ[k] MonoidAlgebra k M) h4 p.ofConv h3 y
    refine WithConv.ofConv_injective (MonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim (α := k →ₐ[k] k) _ _))
    change p.ofConv (τ (f' (f₀ (MonoidAlgebra.single n 1)))) = algebraMap k k (Coalgebra.counit (R := k) (MonoidAlgebra.single n (1 : k)))
    obtain ⟨j, hj⟩ := n.2
    have h5 : MonoidAlgebra.mapDomainBialgHom k v (f₀ (MonoidAlgebra.single n (1 : k))) = 1 := by
      change MonoidAlgebra.mapDomainBialgHom k v (MonoidAlgebra.mapDomainBialgHom k (Subgroup.zpowers m).subtype (MonoidAlgebra.single n (1 : k))) = 1
      rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.mapDomainBialgHom_single]
      have h6 : v ((Subgroup.zpowers m).subtype n) = 1 := by
        change v n.1 = 1
        rw [← hj]
        change v (m ^ j) = 1
        rw [map_zpow, hm, one_zpow]
      rw [h6, MonoidAlgebra.one_def]
    rw [← hx, hφ, h5, map_one, MonoidAlgebra.counit_single]
    simp) (MonoidAlgebra.single ⟨m, Subgroup.mem_zpowers m⟩ (1 : k))
  have h1 : τ (f' (MonoidAlgebra.single m (1 : k))) = 1 := by
    have h2 : f₀ (MonoidAlgebra.single ⟨m, Subgroup.mem_zpowers m⟩ (1 : k)) = MonoidAlgebra.single m (1 : k) := MonoidAlgebra.mapDomainBialgHom_single _ _ _
    have h3 : τ (f' (f₀ (MonoidAlgebra.single ⟨m, Subgroup.mem_zpowers m⟩ (1 : k)))) =
        algebraMap k (W ⧸ Q) (Coalgebra.counit (R := k) (MonoidAlgebra.single (⟨m, Subgroup.mem_zpowers m⟩ : Subgroup.zpowers m) (1 : k))) := htriv
    rw [h2, MonoidAlgebra.counit_single] at h3
    rw [h3]
    simp
  -- so it is equal to `1`
  by_contra hne
  have hne' : MonoidAlgebra.single m (1 : k) - 1 ≠ 0 := by
    intro h0
    rw [sub_eq_zero, MonoidAlgebra.one_def] at h0
    exact hne (MonoidAlgebra.of_injective (R := k) h0)
  have h5 : f' (MonoidAlgebra.single m (1 : k) - 1) ∈ Q := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    change τ (f' (MonoidAlgebra.single m (1 : k) - 1)) = 0
    rw [map_sub, map_sub, h1, map_one, map_one, sub_self]
  let := (f' : MonoidAlgebra k M' →+* W).toAlgebra
  have hflm : Module.Flat (MonoidAlgebra k M') W := hff'.flat
  have h6 : IsSMulRegular W (f' (MonoidAlgebra.single m (1 : k) - 1)) :=
    IsSMulRegular.of_flat (R := MonoidAlgebra k M') (S := W) (IsSMulRegular.of_ne_zero hne')
  refine Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ.1) h5 ?_
  refine mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ h6 ?_
  change f' _ * z = f' _ * 0
  rw [mul_zero, mul_comm, hz]

section Schemes

variable {G' : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [Smooth G'.X.hom] [ConnectedSpace G'.X.left] (q : G ⟶ G')
  [Surjective q.hom.hom.left] {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} {K' K'' : SubgroupSections G' (Over.mk (𝟙 (Spec (.of k))))}

/-- The subgroup `K'` of `G'` contains the image of the subgroup `K` of `G`. -/
def ContainsImage (K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))) (K' : SubgroupSections G' (Over.mk (𝟙 (Spec (.of k))))) : Prop :=
  ∀ ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (x : T ⟶ G.X), x ∈ K.carrier t → x ≫ q.hom.hom ∈ K'.carrier t

/-- The data for a torus of `G'` that contains the image of a maximal torus of `G`: its group of characters is contained in the characters of the maximal torus. -/
lemma exists_injective_of_containsImage (hK : Maximal IsTorusSubgroup K) {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]
    (eG : G ≅ specGrp k C) (eB : G' ≅ specGrp k B) {f : B →ₐc[k] C} (hf : grpHom f = eG.inv ≫ q ≫ eB.hom) {r r' : ℕ}
    {ρ : C →ₐc[k] MonoidAlgebra k (TorusChar.{u} r)} (hρ : Function.Surjective ρ)
    (hρA : ∀ (A : Type u) [CommRing A] [Algebra k A] (p : Pt k C A) (t : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Over.mk (𝟙 (Spec (.of k)))),
      ptEquiv A p ≫ eG.inv.hom.hom ∈ K.carrier t ↔ ∀ c, ρ c = 0 → p c = 0)
    (hρT : ∀ (T : Over (Spec (.of k))) (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (x : T ⟶ G.X), x ∈ K.carrier t ↔
      ∃ y : T ⟶ (specGrp k (MonoidAlgebra k (TorusChar.{u} r))).X, y ≫ (grpHom ρ).hom.hom = x ≫ eG.hom.hom.hom)
    {ρ' : B →ₐc[k] MonoidAlgebra k (TorusChar.{u} r')} (hρ' : Function.Surjective ρ')
    (hρ'A : ∀ (A : Type u) [CommRing A] [Algebra k A] (p : Pt k B A) (t : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Over.mk (𝟙 (Spec (.of k)))),
      ptEquiv A p ≫ eB.inv.hom.hom ∈ K'.carrier t ↔ ∀ c, ρ' c = 0 → p c = 0)
    (h : ContainsImage q K K') : ∃ v : TorusChar.{u} r' →* TorusChar.{u} r, Function.Injective v ∧ ∀ b, MonoidAlgebra.mapDomainBialgHom k v (ρ' b) = ρ (f b) := by
  have hdomB : IsDomain B := isDomain_of_specGrp_iso eB
  have hsurj : Surjective (grpHom f).hom.hom.left := by
    have i1 := isIso_left_of_grpIso eB
    have i2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
    rw [hf]
    exact inferInstanceAs (Surjective (eG.inv.hom.hom.left ≫ q.hom.hom.left ≫ eB.hom.hom.hom.left))
  have hinj : Function.Injective f := injective_of_surjective
  have hcompB : eB.hom.hom.hom ≫ eB.inv.hom.hom = 𝟙 _ := congr(($(eB.hom_inv_id)).hom.hom)
  have hcompG' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hf' : (grpHom f).hom.hom = eG.inv.hom.hom ≫ q.hom.hom ≫ eB.hom.hom.hom := congr(($hf).hom.hom)
  -- the general point of `K`
  let A : Type u := MonoidAlgebra k (TorusChar.{u} r)
  let t : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk ((Spec (.of A)).asOver (Spec (.of k))).hom (Category.comp_id _)
  have h1 : ptEquiv A (res ρ (gen k A)) ≫ eG.inv.hom.hom ∈ K.carrier t := (hρA A _ t).mpr fun c hc ↦ by
    rw [res_apply, hc, map_zero]
  have h2 := h t _ h1
  have h3 : (ptEquiv A (res ρ (gen k A)) ≫ eG.inv.hom.hom) ≫ q.hom.hom = ptEquiv A (res f (res ρ (gen k A))) ≫ eB.inv.hom.hom := by
    rw [← ptEquiv_res f, hf', Category.assoc, Category.assoc, Category.assoc, Category.assoc, hcompB, Category.comp_id]
  rw [h3] at h2
  have h4 := (hρ'A A _ t).mp h2
  obtain ⟨g, hg⟩ := HopfRadical.exists_bialgHom_factor ρ' hρ' (ρ.comp f) fun b hb ↦ h4 b hb
  obtain ⟨v, rfl⟩ := (MonoidAlgebra.mapDomainBialgHomEquiv (R := k)).surjective g
  have hv (b : B) : MonoidAlgebra.mapDomainBialgHom k v (ρ' b) = ρ (f b) := congr($hg b)
  refine ⟨v, injective_of_torus hK eG hinj hρ (fun p hp c hc ↦ ?_) (fun T t x hx ↦ (hρT T t x).mp hx) hρ' hv, hv⟩
  -- rational points
  let s : ExposeXI.specOver k k ⟶ Over.mk (𝟙 (Spec (.of k))) := fieldOverIso.hom
  have h7 : s ≫ ptPoints eG p = ptEquiv k p ≫ eG.inv.hom.hom := by
    rw [ptPoints_eq, fieldPointsHom_apply, Iso.hom_inv_id_assoc]
    rfl
  have h8 := K.comp_mem (𝟙 _) s _ hp
  rw [h7] at h8
  exact (hρA k p (s ≫ 𝟙 _)).mp h8 c hc

/-- XIX, for 1.5 (SGA quotes this from the Chevalley seminar): let `q : G ⟶ G'` be a surjective homomorphism of affine groups over an algebraically closed field, with `G` smooth, and `G'` smooth and
connected. Let `K` be a maximal torus of `G`. Every torus of `G'` that contains the image of `K` is a maximal torus. (`G` need not be connected.) -/
theorem maximal_of_containsImage (hK : Maximal IsTorusSubgroup K) (hK' : IsTorusSubgroup K') (h : ContainsImage q K K') : Maximal IsTorusSubgroup K' := by
  refine ⟨hK', fun K'' hK'' hle ↦ ?_⟩
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eB⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G'
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ q ≫ eB.hom)
  obtain ⟨r, ρ, hρ, hρA, hρT, -⟩ := exists_hopfAlgebra_of_torus eG hK.1
  obtain ⟨r', ρ', hρ', hρ'A, hρ'T, -⟩ := exists_hopfAlgebra_of_torus eB hK'
  obtain ⟨r'', ρ'', hρ'', hρ''A, hρ''T, -⟩ := exists_hopfAlgebra_of_torus eB hK''
  obtain ⟨v, hvi, hv⟩ := exists_injective_of_containsImage q hK eG eB hf hρ hρA hρT hρ' hρ'A h
  obtain ⟨w, hwi, hw⟩ := exists_injective_of_containsImage q hK eG eB hf hρ hρA hρT hρ'' hρ''A fun T t x hx ↦ hle t (h t x hx)
  -- functions that are zero on `K'` are zero on `K''`
  have hker (b : B) (hb : ρ' b = 0) : ρ'' b = 0 := by
    have h1 : MonoidAlgebra.mapDomainBialgHom k w (ρ'' b) = 0 := by rw [hw, ← hv, hb, map_zero]
    have h2 : Function.Injective (MonoidAlgebra.mapDomainBialgHom k w) := MonoidAlgebra.mapDomain_injective hwi
    exact h2 (h1.trans (map_zero _).symm)
  obtain ⟨g, hg⟩ := HopfRadical.exists_bialgHom_factor ρ' hρ' ρ'' hker
  intro T t x hx
  obtain ⟨y, hy⟩ := (hρ''T T t x).mp hx
  refine (hρ'T T t x).mpr ⟨y ≫ (grpHom g).hom.hom, ?_⟩
  rw [Category.assoc, ← grpHom_comp_hom, hg, hy]

/-- With the same conditions: every rational point of a torus of `G'` that contains the image of the maximal torus `K` is the image of a rational point of `K`. -/
theorem exists_point_of_containsImage (hK : Maximal IsTorusSubgroup K) (hK' : IsTorusSubgroup K') (h : ContainsImage q K K') (y : Over.mk (𝟙 (Spec (.of k))) ⟶ G'.X)
    (hy : y ∈ K'.carrier (𝟙 _)) : ∃ x ∈ K.carrier (𝟙 (Over.mk (𝟙 (Spec (.of k))))), x ≫ q.hom.hom = y := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eB⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G'
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ q ≫ eB.hom)
  obtain ⟨r, ρ, hρ, hρA, hρT, -⟩ := exists_hopfAlgebra_of_torus eG hK.1
  obtain ⟨r', ρ', hρ', hρ'A, hρ'T, -⟩ := exists_hopfAlgebra_of_torus eB hK'
  obtain ⟨v, hvi, hv⟩ := exists_injective_of_containsImage q hK eG eB hf hρ hρA hρT hρ' hρ'A h
  obtain ⟨p, rfl⟩ := (ptPoints eB).surjective y
  let s : ExposeXI.specOver k k ⟶ Over.mk (𝟙 (Spec (.of k))) := fieldOverIso.hom
  have hs {H : Grp (Over (Spec (.of k)))} {E : Type u} [CommRing E] [HopfAlgebra k E] (eH : H ≅ specGrp k E) (p : Pt k E k) :
      s ≫ ptPoints eH p = ptEquiv k p ≫ eH.inv.hom.hom := by
    rw [ptPoints_eq, fieldPointsHom_apply, Iso.hom_inv_id_assoc]
    rfl
  -- the point of `K'`, as a homomorphism of rings
  have h1 := K'.comp_mem (𝟙 _) s _ hy
  rw [hs] at h1
  have h2 := (hρ'A k p (s ≫ 𝟙 _)).mp h1
  let x' : MonoidAlgebra k (TorusChar.{u} r') →ₐ[k] k := AlgHom.liftOfSurjective (ρ' : B →ₐ[k] MonoidAlgebra k (TorusChar.{u} r')) hρ' p.ofConv h2
  have hx' (b : B) : x' (ρ' b) = p.ofConv b := AlgHom.liftOfSurjective_apply (ρ' : B →ₐ[k] MonoidAlgebra k (TorusChar.{u} r')) hρ' p.ofConv h2 b
  -- it extends to `K`: the ring `k[M]` is faithfully flat over `k[M']`
  let m : MonoidAlgebra k (TorusChar.{u} r') →ₐc[k] MonoidAlgebra k (TorusChar.{u} r) := MonoidAlgebra.mapDomainBialgHom k v
  have hm : Function.Injective m := MonoidAlgebra.mapDomain_injective hvi
  have hftA : Algebra.FiniteType k (MonoidAlgebra k (TorusChar.{u} r)) := by
    have hft : Algebra.FiniteType k C := finiteType_of_iso eG
    exact Algebra.FiniteType.of_surjective (ρ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r)) hρ
  obtain ⟨x, hx⟩ := exists_point_lift hm (WithConv.toConv x')
  refine ⟨ptPoints eG (res ρ x), ?_, ?_⟩
  · have h3 : ptEquiv k (res ρ x) ≫ eG.inv.hom.hom ∈ K.carrier (s ≫ 𝟙 _) := (hρA k _ (s ≫ 𝟙 _)).mpr fun c hc ↦ by
      rw [res_apply, hc, map_zero]
    rw [← hs] at h3
    have h4 := K.comp_mem (s ≫ 𝟙 _) (inv s) _ h3
    rw [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at h4
    exact h4
  · have h5 : ptPoints eG (res ρ x) ≫ q.hom.hom = ptPoints eB (res f (res ρ x)) := ptPoints_comp eB eG hf (res ρ x)
    rw [h5]
    congr 1
    refine pt_ext fun b ↦ ?_
    rw [res_apply, res_apply, ← hv]
    have h6 := congr(($hx).ofConv (ρ' b))
    exact h6.trans (hx' b)

end Schemes

end SGA.SGA3.ExposeXIX
