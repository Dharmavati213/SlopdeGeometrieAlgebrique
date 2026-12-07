/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Field
import SGA.SGA3.ExposeIX.Infinitesimal
import SGA.SGA3.ExposeX.SeparablyClosed

/-!
# SGA 3, Exposé X, 1.4: groups of multiplicative type over a field are isotrivial

* `exists_isSplitBy_finite_separable`: a group of multiplicative type and of finite type over a field `k` is diagonalizable over a
  finite separable extension of `k`.
* 1.4: `isIsotrivial_of_field`.

The proof: the group is diagonalizable over a separable closure `kˢ` (`isDiagonalizable_of_isSepClosed`). The isomorphism with
`D(M)` is given by characters, that is, by invertible functions. There are finitely many generators, and each function is defined
over a finite extension in `kˢ`. (SGA goes the other way: first a finite extension, then the radicial part.)
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme
open scoped TensorProduct

namespace SGA.SGA3.ExposeX

section Descent

variable {S T : Scheme.{u}} {H G : Grp (Over S)} (f : T ⟶ S)

/-- The identification `G_T(X) = G(X)` is functorial in the scheme `G`. -/
lemma pointsMulEquiv_comp_overMap (w : H.X ⟶ G.X) {X : Over T} (x : X ⟶ (Over.pullback f).obj H.X) :
    GroupScheme.pointsMulEquiv f G.X X (x ≫ (Over.pullback f).map w) = GroupScheme.pointsMulEquiv f H.X X x ≫ w := by
  ext
  have h := (isPullback_pullback_map_left f w).w
  exact (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)

/-- Being a homomorphism of group schemes can be checked after a faithfully flat quasi-compact base change. -/
lemma isMonHom_of_fpqc [Flat f] [Surjective f] [QuasiCompact f] {w : H.X ⟶ G.X}
    (h : IsMonHom (M := ((GroupScheme.baseChange f).obj H).X) (N := ((GroupScheme.baseChange f).obj G).X)
      ((Over.pullback f).map w)) : IsMonHom w where
  one_hom := hom_ext_of_fpqc f (by
    have e : η[G.X] = 1 := by rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have e' : η[H.X] = 1 := by rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [e, e', Functor.map_comp]
    refine (congrArg (· ≫ (Over.pullback f).map w)
      (Functor.map_one (F := Over.pullback f) (X := 𝟙_ (Over S)) (M := H.X))).trans ?_
    refine Eq.trans ?_ (Functor.map_one (F := Over.pullback f) (X := 𝟙_ (Over S)) (M := G.X)).symm
    exact MonObj.one_comp (M := ((GroupScheme.baseChange f).obj H).X) (N := ((GroupScheme.baseChange f).obj G).X) _)
  mul_hom := hom_ext_of_fpqc f (by
    have e : μ[H.X] = fst H.X H.X * snd H.X H.X := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have e' : (w ⊗ₘ w) ≫ μ[G.X] = (fst H.X H.X ≫ w) * (snd H.X H.X ≫ w) := by
      rw [Hom.mul_def]
      congr 1
    rw [e, e', Functor.map_comp]
    refine (congrArg (· ≫ (Over.pullback f).map w)
      (Functor.map_mul (F := Over.pullback f) (fst H.X H.X) (snd H.X H.X))).trans ?_
    refine Eq.trans ?_ (Functor.map_mul (F := Over.pullback f) (fst H.X H.X ≫ w) (snd H.X H.X ≫ w)).symm
    refine (MonObj.mul_comp (M := ((GroupScheme.baseChange f).obj H).X)
      (N := ((GroupScheme.baseChange f).obj G).X) _ _ _).trans ?_
    rw [Functor.map_comp, Functor.map_comp]
    rfl)

/-- Let `g : T' ⟶ T` be faithfully flat and quasi-compact. An isomorphism of `H_{T'}` with `D(M)`, given by the characters `ξ`,
comes from an isomorphism of `H_T` with `D(M)` if the functions `ξ(m)` come from invertible functions on `H_T`. -/
theorem isSplitBy_of_characters {T' : Scheme.{u}} (g : T' ⟶ T) [Flat g] [Surjective g] [QuasiCompact g] {M : Type u} [CommGroup M]
    (E₀ : (GroupScheme.baseChange (g ≫ f)).obj H ≅ Grp.mk (diagonalizableGroup T' M))
    (χ : M →* Γ(((GroupScheme.baseChange f).obj H).X.left, ⊤)ˣ)
    (hχ : diagonalizableGroupPoints ((GroupScheme.baseChange (g ≫ f)).obj H).X E₀.hom.hom.hom =
      (Units.map (((baseChangeComp f g H).hom.hom.hom.left ≫
        pullback.fst ((GroupScheme.baseChange f).obj H).X.hom g).appTop.hom :
          Γ(((GroupScheme.baseChange f).obj H).X.left, ⊤) →* _)).comp χ) :
    IsSplitBy ((GroupScheme.baseChange f).obj H) M := by
  let H' := (GroupScheme.baseChange f).obj H
  let D := Grp.mk (diagonalizableGroup T M)
  let c := baseChangeComp f g H
  let w : H'.X ⟶ D.X := (diagonalizableGroupPoints H'.X).symm χ
  have hw : diagonalizableGroupPoints H'.X w = χ := MulEquiv.apply_symm_apply _ _
  let E : (GroupScheme.baseChange g).obj H' ≅ (GroupScheme.baseChange g).obj D :=
    c.symm ≪≫ E₀ ≪≫ (baseChangeDiagonalizableGroupIso g).symm
  have key : (Over.pullback g).map w = E.hom.hom.hom := by
    let Z : Over T' := ((GroupScheme.baseChange g).obj H').X
    let q₀ : Z.left ⟶ H'.X.left := pullback.fst H'.X.hom g
    have h1 : diagonalizableGroupPoints Z ((𝟙 Z ≫ (Over.pullback g).map w) ≫
        (baseChangeDiagonalizableGroupIso (M := M) g).hom.hom.hom) =
          (Units.map (q₀.appTop.hom : Γ(H'.X.left, ⊤) →* Γ(Z.left, ⊤))).comp χ := by
      refine (diagonalizableGroupPoints_baseChange g _).trans ?_
      refine (congrArg (diagonalizableGroupPoints _) (pointsMulEquiv_comp_overMap g (H := H') (G := D) w (𝟙 Z))).trans ?_
      refine (diagonalizableGroupPoints_comp _ _).trans ?_
      rw [hw]
      have h2 : (GroupScheme.pointsMulEquiv g H'.X Z (𝟙 Z)).left = q₀ :=
        (GroupScheme.pointsMulEquiv_apply_left g H'.X Z (𝟙 Z)).trans (Category.id_comp _)
      exact congrArg (fun q : Z.left ⟶ H'.X.left ↦ (Units.map (q.appTop.hom : Γ(H'.X.left, ⊤) →* Γ(Z.left, ⊤))).comp χ) h2
    have h3 : diagonalizableGroupPoints Z (c.inv.hom.hom ≫ E₀.hom.hom.hom) =
        (Units.map (q₀.appTop.hom : Γ(H'.X.left, ⊤) →* Γ(Z.left, ⊤))).comp χ := by
      refine (diagonalizableGroupPoints_comp c.inv.hom.hom E₀.hom.hom.hom).trans ?_
      rw [hχ, ← MonoidHom.comp_assoc, ← Units.map_comp]
      congr 2
      have h4 : c.inv.hom.hom.left ≫ (c.hom.hom.hom.left ≫ pullback.fst H'.X.hom g) = q₀ := by
        have h5 : c.inv.hom.hom ≫ c.hom.hom.hom = 𝟙 _ := congr(($(c.inv_hom_id)).hom.hom)
        have h6 : c.inv.hom.hom.left ≫ c.hom.hom.hom.left = 𝟙 _ := congr(($(h5)).left)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst H'.X.hom g) h6).trans (Category.id_comp _))
      have h7 := congrArg (fun q : Z.left ⟶ H'.X.left ↦ (q.appTop.hom : Γ(H'.X.left, ⊤) →+* Γ(Z.left, ⊤))) h4
      refine MonoidHom.ext fun a ↦ ?_
      have h8 := congr($h7 a)
      exact h8
    have h9 := (diagonalizableGroupPoints Z).injective (h1.trans h3.symm)
    have h10 : (baseChangeDiagonalizableGroupIso (M := M) g).hom.hom.hom ≫
        (baseChangeDiagonalizableGroupIso (M := M) g).inv.hom.hom = 𝟙 _ :=
      congr(($((baseChangeDiagonalizableGroupIso (M := M) g).hom_inv_id)).hom.hom)
    have h11 := congrArg (· ≫ (baseChangeDiagonalizableGroupIso (M := M) g).inv.hom.hom) h9
    refine Eq.trans ?_ (h11.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((𝟙 Z ≫ (Over.pullback g).map w) ≫ ·) h10).symm
    exact ((Category.comp_id _).trans (Category.id_comp _)).symm
  have hmon : IsMonHom w := isMonHom_of_fpqc g (H := H') (G := D) (by
    rw [key]
    exact E.hom.hom.isMonHom_hom)
  let u : H' ⟶ D := Grp.ofHom (A := H'.X) (B := D.X) w
  have hu : (GroupScheme.baseChange g).map u = E.hom := Grp.hom_ext _ _ key
  have : IsIso ((GroupScheme.baseChange g).map u) := by
    rw [hu]
    infer_instance
  have := isIso_of_baseChange g u
  exact ⟨asIso u⟩

end Descent

section FiniteLevel

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {K : Type u} [Field K] [Algebra k K]

/-- An element of `A ⊗ K` is defined over every subfield of `K` which contains some finite set. -/
lemma exists_finset_mem_range (t : A ⊗[k] K) : ∃ F : Finset K, ∀ L : IntermediateField k K, (F : Set K) ⊆ L →
    t ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id k A) L.val) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun L _ ↦ ⟨0, map_zero _⟩⟩
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨F', hF'⟩ := hy
    refine ⟨F ∪ F', fun L hL ↦ ?_⟩
    obtain ⟨x', rfl⟩ := hF L fun z hz ↦ hL (Finset.mem_coe.mpr (Finset.mem_union_left _ hz))
    obtain ⟨y', rfl⟩ := hF' L fun z hz ↦ hL (Finset.mem_coe.mpr (Finset.mem_union_right _ hz))
    exact ⟨x' + y', map_add _ _ _⟩
  | tmul a b =>
    refine ⟨{b}, fun L hL ↦ ⟨a ⊗ₜ ⟨b, hL (by simp)⟩, rfl⟩⟩

variable (k A) in
/-- The scheme `Spec A × Spec L`. -/
noncomputable abbrev prodSpec (L : Type u) [Field L] [Algebra k L] : Scheme.{u} :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) (specBase k L)

/-- The functions on `Spec A × Spec L`. -/
noncomputable def prodSpecΓ (L : Type u) [Field L] [Algebra k L] : A ⊗[k] L ≃+* Γ(prodSpec k A L, ⊤) :=
  ((Scheme.ΓSpecIso (.of (A ⊗[k] L))).symm ≪≫ Scheme.Γ.mapIso (pullbackSpecIso k A L).op).commRingCatIsoToRingEquiv

lemma prodSpecΓ_apply (L : Type u) [Field L] [Algebra k L] (t : A ⊗[k] L) :
    prodSpecΓ L t = (pullbackSpecIso k A L).hom.appTop ((Scheme.ΓSpecIso (.of (A ⊗[k] L))).inv t) := rfl

/-- The map on functions defined by an extension of fields. -/
lemma appTop_prodSpec (L : IntermediateField k K) (r : prodSpec k A K ⟶ prodSpec k A L)
    (h₁ : r ≫ pullback.fst _ _ = pullback.fst _ _) (h₂ : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specBase L K)
    (t : A ⊗[k] L) : r.appTop (prodSpecΓ L t) = prodSpecΓ K (Algebra.TensorProduct.map (AlgHom.id k A) L.val t) := by
  have key : r ≫ (pullbackSpecIso k A L).hom = (pullbackSpecIso k A K).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k A) L.val).toRingHom) := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    refine pullback.hom_ext ?_ ?_
    · rw [h₁, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← pullbackSpecIso_hom_fst]
      congr 2
    · rw [h₂, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← pullbackSpecIso_hom_snd,
        Category.assoc, ← Spec.map_comp]
      congr 2
  have h3 := congr(($(key).appTop).hom ((Scheme.ΓSpecIso (.of (A ⊗[k] L))).inv t))
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h3
  refine h3.trans ?_
  have h4 := congr(($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id k A) L.val).toRingHom))).hom t)
  exact congrArg (pullbackSpecIso k A K).hom.appTop.hom h4.symm

/-- The map on functions defined by an extension of fields is injective. -/
lemma appTop_injective (L : IntermediateField k K) (r : prodSpec k A K ⟶ prodSpec k A L)
    (h₁ : r ≫ pullback.fst _ _ = pullback.fst _ _) (h₂ : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specBase L K) :
    Function.Injective r.appTop := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := (prodSpecΓ (k := k) (A := A) L).surjective x
  obtain ⟨y, rfl⟩ := (prodSpecΓ (k := k) (A := A) L).surjective y
  rw [appTop_prodSpec L r h₁ h₂, appTop_prodSpec L r h₁ h₂] at hxy
  have h := (prodSpecΓ (k := k) (A := A) K).injective hxy
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k A) L.val) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A) L.val.toLinearMap L.val.injective
  rw [hinj h]

/-- A function on `Spec A × Spec K` comes from `Spec A × Spec L` for every subfield `L` of `K` which contains some finite
set. -/
lemma exists_finset_mem_range_appTop (z : Γ(prodSpec k A K, ⊤)) : ∃ F : Finset K, ∀ L : IntermediateField k K,
    (F : Set K) ⊆ L → ∀ r : prodSpec k A K ⟶ prodSpec k A L, r ≫ pullback.fst _ _ = pullback.fst _ _ →
      r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specBase L K → z ∈ Set.range r.appTop := by
  obtain ⟨t, rfl⟩ := (prodSpecΓ (k := k) (A := A) K).surjective z
  obtain ⟨F, hF⟩ := exists_finset_mem_range t
  refine ⟨F, fun L hL r h₁ h₂ ↦ ?_⟩
  obtain ⟨t', rfl⟩ := hF L hL
  exact ⟨prodSpecΓ L t', appTop_prodSpec L r h₁ h₂ t'⟩

/-- A homomorphism from a finitely generated group to the units of the functions on `Spec A × Spec K` has its values in the
functions on `Spec A × Spec L`, for a finite extension `L` of `k` in `K`. -/
lemma exists_intermediateField_character [Algebra.IsAlgebraic k K] {M : Type u} [CommGroup M] [hM : Group.FG M]
    (ξ : M →* Γ(prodSpec k A K, ⊤)ˣ) : ∃ L : IntermediateField k K, FiniteDimensional k L ∧
      ∀ r : prodSpec k A K ⟶ prodSpec k A L, r ≫ pullback.fst _ _ = pullback.fst _ _ →
        r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specBase L K → ∃ χ : M →* Γ(prodSpec k A L, ⊤)ˣ,
          ξ = (Units.map (r.appTop.hom : Γ(prodSpec k A L, ⊤) →* Γ(prodSpec k A K, ⊤))).comp χ := by
  classical
  obtain ⟨s, hs⟩ := hM.out
  choose F hF using fun z : Γ(prodSpec k A K, ⊤) ↦ exists_finset_mem_range_appTop z
  let F₀ : Finset K := s.biUnion fun m ↦ F (ξ m : Γ(prodSpec k A K, ⊤)) ∪ F ((ξ m)⁻¹ : Γ(prodSpec k A K, ⊤)ˣ)
  let L := IntermediateField.adjoin k (F₀ : Set K)
  have hL : (F₀ : Set K) ⊆ L := IntermediateField.subset_adjoin k _
  refine ⟨L, IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x, fun r h₁ h₂ ↦ ?_⟩
  let ρ : Γ(prodSpec k A L, ⊤)ˣ →* Γ(prodSpec k A K, ⊤)ˣ :=
    Units.map (r.appTop.hom : Γ(prodSpec k A L, ⊤) →* Γ(prodSpec k A K, ⊤))
  have hinj := appTop_injective L r h₁ h₂
  have hρ : Function.Injective ρ := Units.map_injective hinj
  have hmem (m : M) : ξ m ∈ ρ.range := by
    have h3 : Subgroup.closure (s : Set M) ≤ ρ.range.comap ξ := by
      rw [Subgroup.closure_le]
      intro m hm
      have hsub (z : Γ(prodSpec k A K, ⊤)) (hz : F z ⊆ F (ξ m : Γ(prodSpec k A K, ⊤)) ∪
          F ((ξ m)⁻¹ : Γ(prodSpec k A K, ⊤)ˣ)) : (F z : Set K) ⊆ L := fun x hx ↦
        hL (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, hz hx⟩))
      obtain ⟨a, ha⟩ := hF _ L (hsub _ Finset.subset_union_left) r h₁ h₂
      obtain ⟨b, hb⟩ := hF _ L (hsub _ Finset.subset_union_right) r h₁ h₂
      have hab : a * b = 1 := hinj (by rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one])
      exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, Units.ext ha⟩
    exact h3 (hs ▸ Subgroup.mem_top m)
  let χ : M →* Γ(prodSpec k A L, ⊤)ˣ := (MonoidHom.ofInjective hρ).symm.toMonoidHom.comp (ξ.codRestrict ρ.range hmem)
  refine ⟨χ, MonoidHom.ext fun m ↦ ?_⟩
  exact congrArg Subtype.val ((MonoidHom.ofInjective hρ).apply_symm_apply ⟨ξ m, hmem m⟩).symm

end FiniteLevel

section Field

variable {k : Type u} [Field k] {H : Grp (Over (Spec (.of k)))}

/-- The criterion `isSplitBy_of_characters` for a chain of base changes `S₁ ⟶ T ⟶ S`. -/
lemma isSplitBy_of_forall_character {S T S₁ : Scheme.{u}} {H : Grp (Over S)} (f : T ⟶ S) (g : S₁ ⟶ T) [Flat g] [Surjective g]
    [QuasiCompact g] {M : Type u} [CommGroup M] {fs : S₁ ⟶ S} (hfs : g ≫ f = fs)
    (E₀ : (GroupScheme.baseChange fs).obj H ≅ Grp.mk (diagonalizableGroup S₁ M))
    (hξ : ∀ r : pullback H.X.hom fs ⟶ pullback H.X.hom f, r ≫ pullback.fst _ _ = pullback.fst _ _ →
      r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g → ∃ χ : M →* Γ(pullback H.X.hom f, ⊤)ˣ,
        diagonalizableGroupPoints ((GroupScheme.baseChange fs).obj H).X E₀.hom.hom.hom =
          (Units.map (r.appTop.hom : Γ(pullback H.X.hom f, ⊤) →* Γ(pullback H.X.hom fs, ⊤))).comp χ) :
    IsSplitBy ((GroupScheme.baseChange f).obj H) M := by
  subst hfs
  let q : pullback H.X.hom (g ≫ f) ⟶ pullback H.X.hom f :=
    (baseChangeComp f g H).hom.hom.hom.left ≫ pullback.fst ((GroupScheme.baseChange f).obj H).X.hom g
  have hq₁ : q ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (Category.assoc _ _ _).trans (baseChangeComp_hom_left_fst f g H)
  have hq₂ : q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := by
    have h1 : (baseChangeComp f g H).hom.hom.hom.left ≫ pullback.snd ((GroupScheme.baseChange f).obj H).X.hom g =
      pullback.snd H.X.hom (g ≫ f) := Over.w (baseChangeComp f g H).hom.hom.hom
    have h2 : pullback.fst ((GroupScheme.baseChange f).obj H).X.hom g ≫ pullback.snd H.X.hom f =
      pullback.snd ((GroupScheme.baseChange f).obj H).X.hom g ≫ g := pullback.condition
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (· ≫ g) h1
  obtain ⟨χ, hχ⟩ := hξ q hq₁ hq₂
  exact isSplitBy_of_characters f g E₀ χ hχ

set_option backward.isDefEq.respectTransparency.types false in
/-- A group of multiplicative type and of finite type over a field `k` is diagonalizable over a finite separable extension of
`k`. -/
theorem exists_isSplitBy_finite_separable (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (M : Type u) (_ : CommGroup M), FiniteDimensional k L ∧
      Algebra.IsSeparable k L ∧ Group.FG M ∧ IsSplitBy ((GroupScheme.baseChange (specBase k L)).obj H) M := by
  have := hH.isAffineHom
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_specGrp_iso H
  let K := SeparableClosure k
  obtain ⟨M, _, hM⟩ := isDiagonalizable_of_isSepClosed ((hH.of_iso e.symm).baseChange (specBase k K))
  have hM' : IsSplitBy ((GroupScheme.baseChange (specBase k K)).obj (specGrp k A)) M := hM
  have : Nonempty (Spec (.of K)) := ⟨IsLocalRing.closedPoint K⟩
  have hft : LocallyOfFiniteType (specGrp k A).X.hom := (hom_iff_of_iso @LocallyOfFiniteType e).mp inferInstance
  have hfg : Group.FG M := IsSplitBy.fg (specBase k K) hM'
  obtain ⟨E₀⟩ := hM'
  obtain ⟨L, hL, hξ⟩ := exists_intermediateField_character (k := k) (A := A) (K := K)
    (diagonalizableGroupPoints ((GroupScheme.baseChange (specBase k K)).obj (specGrp k A)).X E₀.hom.hom.hom)
  have hgf : specBase L K ≫ specBase k L = specBase k K := by
    rw [← Spec.map_comp]
    rfl
  have h1 : Flat (specBase L K) := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have h2 : Surjective (specBase L K) := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum L) _ _⟩⟩
  have hsplit : IsSplitBy ((GroupScheme.baseChange (specBase k L)).obj (specGrp k A)) M :=
    isSplitBy_of_forall_character (specBase k L) (specBase L K) hgf E₀ hξ
  exact ⟨L, inferInstance, inferInstance, M, inferInstance, hL, inferInstance, hfg,
    hsplit.of_iso ((GroupScheme.baseChange (specBase k L)).mapIso e)⟩

/-- X.1.4: a group of multiplicative type and of finite type over a field is isotrivial. -/
theorem isIsotrivial_of_field (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] : IsIsotrivial H := by
  obtain ⟨L, _, _, M, _, _, _, -, hM⟩ := exists_isSplitBy_finite_separable hH
  refine ⟨Spec (.of L), specBase k L, ?_, ?_, ?_, hM.isDiagonalizable⟩
  · have := Algebra.FormallyEtale.of_isSeparable k L
    have : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.Etale k L := ⟨inferInstance, inferInstance⟩
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr this)
  · exact IsFinite.SpecMap_iff _ |>.mpr (RingHom.finite_algebraMap.mpr inferInstance)
  · exact ⟨fun x ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩

end Field

end SGA.SGA3.ExposeX
