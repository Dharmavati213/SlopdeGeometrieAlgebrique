/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodExists
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.DenseElementaryFibration
import StacksFrontier.AlgebraicGeometry.Etale.GeometricallyIrreducibleFibres
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusAlphaPCoverSmooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity

/-!
# SGA 4 XI §3: elementary fibrations and good neighbourhoods

SGA 4 XI 3.1: a morphism `f : X ⟶ S` is an *elementary fibration* if it extends to
`f̄ : X̄ ⟶ S` with `X ⊆ X̄` open, fibrewise dense, such that `f̄` is smooth and projective with
geometrically irreducible fibres of dimension `1`, and the complement `Y = X̄ ∖ X` (reduced) is
finite étale over `S` with nonempty fibres. XI 3.2: an `S`-scheme `X` is a *good neighbourhood*
relative to `S` if there is a tower `X = X_n → X_{n-1} → ⋯ → X_0 = S` of elementary fibrations.
XI 3.3: over an algebraically closed field `k`, every rational point of a smooth `k`-scheme has
an open neighbourhood which is a good neighbourhood relative to `Spec k`.

Formalized:

* XI 3.1 is Stacks' `AlgebraicGeometry.IsElementaryFibration` (`isElementaryFibration_iff`
  records its content);
* XI 3.2 is `IsGoodNeighbourhood` below (a tower of elementary fibrations ending in an
  isomorphism);
* XI 3.3, one step of the tower (`exists_isElementaryFibration_neighbourhood`): a closed point of
  a smooth irreducible `k`-scheme of dimension `d ≥ 1` (`k` algebraically closed) has an open
  neighbourhood which is an elementary fibration over an affine irreducible `k`-scheme smooth of
  dimension `d - 1` (Stacks' `existsElementaryFibrationNeighbourhood`);
* XI 3.3 (`exists_isGoodNeighbourhood`): for `X` irreducible and smooth of relative dimension `d`
  it is proved by induction on `d` from the one-step form, using that elementary fibrations restrict
  to open subschemes of the base (`isElementaryFibration_morphismRestrict`) and that closed points
  map to closed points; a smooth `k`-scheme is covered by such opens.

Missing: XI 2.1; §4 (comparison with classical cohomology, see `SGA.SGA1.ExposeXII` for
4.3 (i)–(ii)).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXI

/-- XI.3.1 (Stacks' `IsElementaryFibration`): `f : U ⟶ S` is an elementary fibration if and only
if there are an open immersion `j : U ⟶ X̄` and `f̄ : X̄ ⟶ S` with `j ≫ f̄ = f`, `f̄` smooth of
relative dimension `1`, projective, with geometrically irreducible fibres, and a reduced closed
subscheme `Z` of `X̄` with support `X̄ ∖ j(U)` which is finite, étale and surjective over `S`.
Exact: SGA's condition that `U` be dense in each fibre of `f̄` follows, the fibres of `f̄` being
irreducible curves and those of `Z` finite. -/
theorem isElementaryFibration_iff {U S : Scheme.{u}} (f : U ⟶ S) :
    IsElementaryFibration f ↔ ∃ (Xbar Z : Scheme.{u}) (j : U ⟶ Xbar) (fbar : Xbar ⟶ S)
      (i : Z ⟶ Xbar),
      IsOpenImmersion j ∧ j ≫ fbar = f ∧ SmoothOfRelativeDimension 1 fbar ∧
        IsProjectiveMorphism fbar ∧ GeometricallyIrreducible fbar ∧ IsClosedImmersion i ∧
        IsReduced Z ∧ Set.range i.base = (Set.range j.base)ᶜ ∧ IsFinite (i ≫ fbar) ∧
        Etale (i ≫ fbar) ∧ Surjective (i ≫ fbar) :=
  ⟨fun h ↦ h.exists_compactification, fun h ↦ ⟨h⟩⟩

/-- XI.3.2: `f : X ⟶ S` exhibits `X` as a *good neighbourhood* relative to `S`: `f` is a
composite `X = X_n → X_{n-1} → ⋯ → X_1 → X_0 ≅ S` of elementary fibrations `X_i → X_{i-1}`
followed by an isomorphism. SGA takes `X_0 = S`; allowing an isomorphism makes the notion
invariant under isomorphism of `S`-schemes. -/
inductive IsGoodNeighbourhood : {X S : Scheme.{u}} → (X ⟶ S) → Prop
  | ofIsIso {X S : Scheme.{u}} (f : X ⟶ S) [IsIso f] : IsGoodNeighbourhood f
  | comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
      IsElementaryFibration f → IsGoodNeighbourhood g → IsGoodNeighbourhood (f ≫ g)

/-- Good neighbourhoods are invariant under isomorphisms of the source. -/
theorem IsGoodNeighbourhood.precomp_iso {X X' S : Scheme.{u}} {f : X ⟶ S}
    (hf : IsGoodNeighbourhood f) (e : X' ≅ X) : IsGoodNeighbourhood (e.hom ≫ f) := by
  cases hf with
  | ofIsIso f => exact .ofIsIso _
  | comp f g hf hg => rw [← Category.assoc]; exact .comp _ _ (hf.precomp_iso e) hg

/-- An elementary fibration is a good neighbourhood (a tower of length one). -/
theorem IsGoodNeighbourhood.of_isElementaryFibration {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : IsElementaryFibration f) : IsGoodNeighbourhood f := by
  simpa using IsGoodNeighbourhood.comp f (𝟙 S) hf (.ofIsIso (𝟙 S))

/-- XI.3.3, one step of the tower (Stacks' `existsElementaryFibrationNeighbourhood`): let `k` be
algebraically closed, `X` an irreducible `k`-scheme smooth of relative dimension `d ≥ 1` and `x`
a closed point of `X`. Then `x` has an open neighbourhood `U` with an elementary fibration
`f : U ⟶ S` over an affine irreducible `k`-scheme `S` smooth of relative dimension `d - 1`,
compatible with the structure morphisms. Iterating it gives XI 3.3 as stated (not formalized). -/
theorem exists_isElementaryFibration_neighbourhood (k : Type u) [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (d : ℕ) [SmoothOfRelativeDimension d p]
    [IrreducibleSpace X] (hd : 1 ≤ d) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (U : X.Opens) (S : Scheme.{u}) (q : S ⟶ Spec (.of k)) (f : U.toScheme ⟶ S),
      x ∈ U ∧ IsElementaryFibration f ∧ SmoothOfRelativeDimension (d - 1) q ∧
        IsAffine S ∧ IrreducibleSpace S ∧ f ≫ q = U.ι ≫ p :=
  Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood k X p d hd x hx

/-- H-projective morphisms restrict to open subschemes of the target (a base change, Stacks
01WF). -/
theorem isProjectiveMorphism_morphismRestrict {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : IsProjectiveMorphism f) (V : S.Opens) : IsProjectiveMorphism (f ∣_ V) := by
  have h := (isPullback_morphismRestrict f V).flip
  obtain ⟨n, i, hi, hif⟩ := hf.baseChange V.ι
  refine ⟨n, h.isoPullback.hom ≫ i, inferInstance, ?_⟩
  rw [Category.assoc, hif, IsPullback.isoPullback_hom_snd]

/-- The restriction `f ∣_ V : f⁻¹(V) ⟶ V` of an elementary fibration `f : U ⟶ S` to an open
subscheme `V` of `S` is an elementary fibration: restrict the compactification `X̄` and its
boundary `Z` over `V`. -/
theorem isElementaryFibration_morphismRestrict {U S : Scheme.{u}} {f : U ⟶ S}
    (hf : IsElementaryFibration f) (V : S.Opens) : IsElementaryFibration (f ∣_ V) := by
  obtain ⟨Xbar, Z, j, fbar, i, hj, hjf, hsm, hproj, hgi, hi, hZ, hrange, hfin, het, hsurj⟩ :=
    hf.exists_compactification
  subst hjf
  have hc : i ∣_ (fbar ⁻¹ᵁ V) ≫ fbar ∣_ V = (i ≫ fbar) ∣_ V :=
    (morphismRestrict_comp i fbar V).symm
  have hsm' : SmoothOfRelativeDimension 1 (fbar ∣_ V) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    MorphismProperty.of_isPullback (isPullback_morphismRestrict fbar V).flip hsm
  refine ⟨⟨(fbar ⁻¹ᵁ V : Xbar.Opens), (i ⁻¹ᵁ (fbar ⁻¹ᵁ V) : Z.Opens), j ∣_ (fbar ⁻¹ᵁ V),
    fbar ∣_ V, i ∣_ (fbar ⁻¹ᵁ V), IsZariskiLocalAtTarget.restrict hj _,
    (morphismRestrict_comp j fbar V).symm, hsm', isProjectiveMorphism_morphismRestrict hproj V,
    inferInstance, IsZariskiLocalAtTarget.restrict hi _, inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · ext x
    simp only [Set.mem_range, Set.mem_compl_iff, not_exists]
    constructor
    · rintro ⟨z, rfl⟩ y hy
      have h1 : j y.1 = i z.1 :=
        (morphismRestrict_base_coe j (fbar ⁻¹ᵁ V)
          (y : (j ⁻¹ᵁ (fbar ⁻¹ᵁ V) : U.Opens))).symm.trans
          ((congrArg Subtype.val hy).trans (morphismRestrict_base_coe i (fbar ⁻¹ᵁ V) z))
      have h2 : i z.1 ∈ Set.range i := ⟨z.1, rfl⟩
      rw [hrange] at h2
      exact h2 ⟨y.1, h1⟩
    · intro hx
      have h2 : x.1 ∈ Set.range i := by
        rw [hrange]
        rintro ⟨y, hy⟩
        have hyV : y ∈ j ⁻¹ᵁ (fbar ⁻¹ᵁ V) := by
          change j y ∈ fbar ⁻¹ᵁ V
          rw [hy]
          exact x.2
        exact hx ⟨y, hyV⟩
          (Subtype.ext ((morphismRestrict_base_coe j (fbar ⁻¹ᵁ V) ⟨y, hyV⟩).trans hy))
      obtain ⟨z, hz⟩ := h2
      have hzV : z ∈ i ⁻¹ᵁ (fbar ⁻¹ᵁ V) := by
        change i z ∈ fbar ⁻¹ᵁ V
        rw [hz]
        exact x.2
      exact ⟨⟨z, hzV⟩, Subtype.ext ((morphismRestrict_base_coe i (fbar ⁻¹ᵁ V) ⟨z, hzV⟩).trans hz)⟩
  · rw [hc]; exact IsZariskiLocalAtTarget.restrict hfin V
  · rw [hc]; exact MorphismProperty.of_isPullback (isPullback_morphismRestrict _ V).flip het
  · rw [hc]; exact IsZariskiLocalAtTarget.restrict hsurj V

/-- XI.3.3 for `X` irreducible of constant relative dimension `d`, the case from which
`exists_isGoodNeighbourhood` is deduced: every closed point has an open neighbourhood which is a
good neighbourhood relative to `Spec k`. -/
theorem exists_isGoodNeighbourhood_of_irreducibleSpace (k : Type u) [Field k] [IsAlgClosed k]
    (d : ℕ) :
    ∀ (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension d p]
      [IrreducibleSpace X] (x : X), IsClosed ({x} : Set X) →
      ∃ U : X.Opens, x ∈ U ∧ IsGoodNeighbourhood (U.ι ≫ p) := by
  induction d with
  | zero =>
    intro X p _ _ x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    let V : X.Opens := U
    have : IsAffine V.toScheme := hU
    have hirr : IsIrreducible (V : Set X) :=
      ⟨⟨x, hxU⟩, (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset V.isOpen
        (Set.subset_univ _)⟩
    have : IrreducibleSpace V.toScheme := Subtype.irreducibleSpace hirr
    have : Etale (V.ι ≫ p) := (Etale.iff_smoothOfRelativeDimension_zero _).2 inferInstance
    have : GeometricallyIrreducible (V.ι ≫ p) :=
      geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _
    have : IsIso (V.ι ≫ p) := isIso_of_etale_of_isSeparated_of_geometricallyIrreducible _
    exact ⟨V, hxU, .ofIsIso _⟩
  | succ d ih =>
    intro X p _ _ x hx
    obtain ⟨U, S, q, f, hxU, hf, hq, hS, hSirr, hfq⟩ :=
      Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood k X p (d + 1)
        (Nat.le_add_left 1 d) x hx
    have : SmoothOfRelativeDimension d q := by simpa using hq
    have : IsAffine S := hS
    have : IrreducibleSpace S := hSirr
    let x' : U.toScheme := ⟨x, hxU⟩
    have hx' : IsClosed ({x'} : Set U.toScheme) := by
      have : ({x'} : Set U.toScheme) = U.ι ⁻¹' {x} := by
        ext y
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
      rw [this]
      exact hx.preimage U.ι.continuous
    have : Smooth p := SmoothOfRelativeDimension.smooth (d + 1) p
    have : Smooth q := SmoothOfRelativeDimension.smooth d q
    have : LocallyOfFiniteType p := inferInstance
    have : LocallyOfFiniteType q := inferInstance
    have : LocallyOfFiniteType (f ≫ q) := by
      rw [hfq]
      exact MorphismProperty.comp_mem _ _ _ inferInstance ‹_›
    have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f q
    have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace q
    have hfx : IsClosed ({f x'} : Set S) :=
      f.closePoints_subset_preimage_closedPoints hx'
    obtain ⟨V, hxV, hV⟩ := ih S q (f x') hfx
    have hfV := isElementaryFibration_morphismRestrict hf V
    let W : X.Opens := U.ι ''ᵁ (f ⁻¹ᵁ V)
    let e : W.toScheme ≅ (f ⁻¹ᵁ V).toScheme := (U.ι.isoImage (f ⁻¹ᵁ V)).symm
    have hxW : x ∈ W := ⟨x', hxV, rfl⟩
    have heq : W.ι ≫ p = (e.hom ≫ f ∣_ V) ≫ (V.ι ≫ q) := by
      have h1 : W.ι = e.hom ≫ (f ⁻¹ᵁ V).ι ≫ U.ι := by
        simp [e, W]
      rw [h1, Category.assoc, Category.assoc, ← hfq, ← Category.assoc ((f ⁻¹ᵁ V).ι),
        ← morphismRestrict_ι]
      simp
    exact ⟨W, hxW, heq ▸ .comp _ _ (hfV.precomp_iso e) hV⟩

/-- XI.3.3 (good neighbourhoods exist): let `k` be an algebraically closed field, `X` a smooth
`k`-scheme and `x` a closed point of `X` (that is, a rational point, `k` being algebraically
closed). There is an open subset of `X` containing `x` which is a good neighbourhood relative to
`Spec k`. Exact. -/
theorem exists_isGoodNeighbourhood (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ U : X.Opens, x ∈ U ∧ IsGoodNeighbourhood (U.ι ≫ p) := by
  obtain ⟨V, hxV, n, hV⟩ := Smooth.exists_smoothOfRelativeDimension_nbhd p x
  obtain ⟨W, hW, hxW, hWirr⟩ := exists_isOpen_isIrreducible_of_smooth p x
  let O : X.Opens := V ⊓ ⟨W, hW⟩
  have hxO : x ∈ O := ⟨hxV, hxW⟩
  have hOirr : IsIrreducible (O : Set X) :=
    ⟨⟨x, hxO⟩, hWirr.isPreirreducible.open_subset O.isOpen fun _ h ↦ h.2⟩
  have : IrreducibleSpace O.toScheme := Subtype.irreducibleSpace hOirr
  have hO : SmoothOfRelativeDimension n (O.ι ≫ p) := by
    have h : SmoothOfRelativeDimension (0 + n) (X.homOfLE (inf_le_left : O ≤ V) ≫ V.ι ≫ p) :=
      inferInstance
    rwa [zero_add, Scheme.homOfLE_ι_assoc] at h
  have hx' : IsClosed ({⟨x, hxO⟩} : Set O.toScheme) := by
    have : ({⟨x, hxO⟩} : Set O.toScheme) = O.ι ⁻¹' {x} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
    rw [this]
    exact hx.preimage O.ι.continuous
  obtain ⟨U, hxU, hU⟩ :=
    exists_isGoodNeighbourhood_of_irreducibleSpace k n O.toScheme (O.ι ≫ p) ⟨x, hxO⟩ hx'
  refine ⟨O.ι ''ᵁ U, ⟨⟨x, hxO⟩, hxU, rfl⟩, ?_⟩
  have h : (O.ι ''ᵁ U).ι ≫ p = (O.ι.isoImage U).symm.hom ≫ U.ι ≫ O.ι ≫ p := by
    simp
  rw [h]
  exact hU.precomp_iso _

end SGA.SGA4.ExposeXI
