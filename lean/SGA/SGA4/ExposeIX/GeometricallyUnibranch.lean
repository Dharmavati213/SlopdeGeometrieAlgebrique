/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.WeaklyEtaleFibres
import SGA.Foundations.StrictLocalizationFunctorial
import SGA.SGA1.ExposeI.GeometricPoints
import SGA.SGA4.ExposeIX.UnibranchFirstCohomology

/-!
# SGA 4, Exposé IX, 3.6 (ii): geometrically unibranch schemes

Let `X` be an irreducible scheme whose strict localizations are irreducible. Then every étale `X`-scheme is locally
irreducible (`exists_isIrreducible_opens`), and `H¹(X, A) = 0` for every constant group `A` without torsion
(`subsingleton_sheafH_one_of_isIrreducible_strictLocalization`). This is 3.6 (ii) with SGA's hypothesis.

The proof: let `T` be étale over `X` and `t` a point of `T`. The strict localization of `T` at `t` is one of `X`, so it has one
generic point. Hence exactly one point of `T` over the generic point of `X` specializes to `t`. In an affine neighbourhood of
`t` there are only finitely many points over the generic point of `X`. Remove the closures of the other ones.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeIX

variable {X T : Scheme.{u}} [IrreducibleSpace X] (h : T ⟶ X) [Etale h]
  (hX : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X), IrreducibleSpace (Spec ξ.strictLocalization))

include hX in
/-- If the strict localizations of `X` are irreducible, then at most one point of `T` over the generic point of `X`
specializes to `t`. -/
theorem eq_of_specializes_of_eq_genericPoint {t z z' : T} (hz : z ⤳ t) (hz' : z' ⤳ t) (e : h z = genericPoint X)
    (e' : h z' = genericPoint X) : z = z' := by
  let ξ := T.fromSpecAlgClosure t
  have hξ : ξ.imagePoint = t := Scheme.fromSpecAlgClosure_apply T t
  have hirr : IrreducibleSpace (Spec ξ.strictLocalization) := by
    have h1 := hX _ (ξ ≫ h)
    have h2 := Scheme.Hom.isIso_strictLocalizationMap (f := h) ξ
    exact (Scheme.homeoOfIso (asIso (h.strictLocalizationMap ξ))).symm.surjective.irreducibleSpace
      (Scheme.homeoOfIso (asIso (h.strictLocalizationMap ξ))).symm.continuous
  have hflat : Flat ξ.fromSpecStrictLocalization := by
    rw [Scheme.Hom.fromSpecStrictLocalization]
    have : Flat (Spec.map ξ.toStrictLocalization) := by
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    infer_instance
  have hcl : ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization) = t :=
    ξ.fromSpecStrictLocalization_closedPoint.trans hξ
  -- The generic point of the strict localization goes to every such point.
  let η : Spec ξ.strictLocalization := genericPoint (Spec ξ.strictLocalization)
  have key : ∀ w : T, w ⤳ t → h w = genericPoint X → ξ.fromSpecStrictLocalization η = w := by
    intro w hw hwe
    obtain ⟨w', -, hw'⟩ := Flat.generalizingMap ξ.fromSpecStrictLocalization
      (hcl.symm ▸ hw : w ⤳ ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization))
    have h1 : ξ.fromSpecStrictLocalization η ⤳ w := by
      rw [← hw']
      exact (genericPoint_specializes w').map ξ.fromSpecStrictLocalization.continuous
    refine WeaklyEtale.eq_of_specializes h h1 ?_
    have h2 : h (ξ.fromSpecStrictLocalization η) ⤳ genericPoint X := by
      rw [← hwe]
      exact h1.map h.continuous
    rw [hwe]
    exact (h2.antisymm (genericPoint_specializes _)).eq
  rw [← key z hz e, ← key z' hz' e']

include h hX in
/-- If `X` and its strict localizations are irreducible, then every étale `X`-scheme is locally irreducible. -/
theorem exists_isIrreducible_opens (t : T) : ∃ U : T.Opens, t ∈ U ∧ IsIrreducible (U : Set T) := by
  -- An affine neighbourhood of `t` that goes to an affine open part of `X`.
  obtain ⟨W, hW, htW, -⟩ := exists_isAffineOpen_mem_and_subset (x := h t) (U := ⊤) trivial
  obtain ⟨V, hV, htV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := h ⁻¹ᵁ W) htW
  -- It has finitely many points over the generic point of `X`.
  have hfin : {z : T | z ∈ V ∧ h z = genericPoint X}.Finite := by
    let g : V.toScheme ⟶ W.toScheme := h.resLE W V hVW
    have hVa : IsAffine V.toScheme := hV
    have hWa : IsAffine W.toScheme := hW
    have hgc : Etale (g ≫ W.ι) := by
      have e : g ≫ W.ι = V.ι ≫ h := Scheme.Hom.resLE_comp_ι h hVW
      rw [e]
      infer_instance
    have hg : Etale g := Etale.of_comp g W.ι
    have hqc : QuasiCompact g := inferInstance
    by_cases hgen : genericPoint X ∈ W
    · have h1 := g.finite_preimage_singleton ⟨genericPoint X, hgen⟩
      refine (h1.image V.ι).subset ?_
      rintro z ⟨hz, hzg⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      refine Subtype.ext ?_
      have h2 : W.ι (g ⟨z, hz⟩) = h z := congr($(Scheme.Hom.resLE_comp_ι h hVW) (⟨z, hz⟩ : V.toScheme))
      exact h2.trans hzg
    · refine Set.finite_empty.subset ?_
      rintro z ⟨hz, hzg⟩
      exact hgen (hzg ▸ hVW hz)
  let F : Set T := {z : T | (z ∈ V ∧ h z = genericPoint X) ∧ ¬ z ⤳ t}
  have hF : F.Finite := hfin.subset fun z hz => hz.1
  let U : T.Opens := V ⊓ ⟨(⋃ z ∈ F, closure {z})ᶜ, (hF.isClosed_biUnion fun z _ => isClosed_closure).isOpen_compl⟩
  have htU : t ∈ U := by
    refine ⟨htV, ?_⟩
    change t ∉ ⋃ z ∈ F, closure {z}
    simp only [Set.mem_iUnion, not_exists]
    exact fun z hz hzt => hz.2 (specializes_iff_mem_closure.2 hzt)
  -- The point over the generic point that specializes to a given point.
  have hgen : ∀ u : T, ∃ z, z ⤳ u ∧ h z = genericPoint X := by
    intro u
    obtain ⟨z, hz, hzu⟩ := Flat.generalizingMap h (genericPoint_specializes (h u))
    exact ⟨z, hz, hzu⟩
  obtain ⟨z₀, hz₀, hz₀g⟩ := hgen t
  have hsub : (U : Set T) ⊆ closure {z₀} := by
    rintro u ⟨huV, huF⟩
    obtain ⟨z, hz, hzg⟩ := hgen u
    have hzV : z ∈ V := hz.mem_open V.isOpen huV
    have hzt : z ⤳ t := by
      by_contra hzt
      refine huF ?_
      change u ∈ ⋃ z ∈ F, closure {z}
      simp only [Set.mem_iUnion]
      exact ⟨z, ⟨⟨hzV, hzg⟩, hzt⟩, specializes_iff_mem_closure.1 hz⟩
    rw [eq_of_specializes_of_eq_genericPoint h hX hz₀ hzt hz₀g hzg]
    exact specializes_iff_mem_closure.1 hz
  exact ⟨U, htU, isPreirreducible_singleton.closure.subset_irreducible ⟨t, htU⟩ U.isOpen subset_rfl hsub⟩

variable (X) in
include hX in
/-- IX.3.6 (ii): let `X` be an irreducible scheme whose strict localizations are irreducible. If `A` has no torsion, then
`H¹(X, A) = 0` for the constant sheaf `A`. SGA: `A = ℤ`; it prints `H^i` for `H¹`. -/
theorem subsingleton_sheafH_one_of_isIrreducible_strictLocalization {A : Type (u + 1)} [AddCommGroup A]
    (hA : ∀ n : ℕ, 0 < n → Function.Injective fun a : A => n • a) :
    Subsingleton (Sheaf.H.{u + 1} ((constantSheaf X.smallEtaleTopology
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)) 1) :=
  subsingleton_sheafH_one_constantSheaf X (fun T t => by
    have hT : Etale T.hom := T.prop
    exact exists_isIrreducible_opens (show T.left ⟶ X from T.hom) hX t) hA

end SGA.SGA4.ExposeIX
