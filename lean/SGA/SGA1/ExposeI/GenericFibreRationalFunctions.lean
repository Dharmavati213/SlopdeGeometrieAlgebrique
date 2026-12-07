/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Artinian
import SGA.SGA1.ExposeI.DominantUnramified
import SGA.SGA1.ExposeI.EtaleSeparatedNormal
import SGA.SGA1.ExposeI.GeometricPoints

/-!
# SGA 1, I.10.1: the generic fibre is the spectrum of the ring of rational functions

Let `X` be étale and quasi-compact over an integral scheme `Y`, and let `k : X_K ⟶ X` be its generic fibre. I.10.1
speaks of the normalization of `Y` in the ring `R(X) = ∏ Kᵢ` of rational functions of `X`.
`EtaleSeparatedNormal` uses the normalization of `Y` in `X_K`. Here we show that this is the same:

* `mem_range_genericFibre_iff`: the points of `X_K` are the generic points of the irreducible components of `X`;
* `isIso_stalkMap_genericFibre`: the local rings of `X_K` are the local rings of `X` at these points;
* `bijective_germ_genericFibre`: `X_K` is affine, and its ring is the product of these local rings. This
  product is the ring `R(X)` (EGA I 7.1.5).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace SGA.SGA1.ExposeI

/-- The global sections of a scheme with a discrete topology are the families of elements of its local
rings. -/
theorem bijective_germ_of_discreteTopology (X : Scheme.{u}) [DiscreteTopology X] :
    Function.Bijective fun (s : Γ(X, ⊤)) (x : X) ↦ X.presheaf.germ ⊤ x trivial s := by
  constructor
  · intro s t h
    exact TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x _ ↦ congrFun h x
  · intro g
    let P (x : X) : X.Opens := ⟨{x}, isOpen_discrete _⟩
    have hP (x : X) : x ∈ P x := rfl
    have hg (x : X) : ∃ s : Γ(X, P x), X.presheaf.germ (P x) x (hP x) s = g x := by
      obtain ⟨V, hxV, t, ht⟩ := X.presheaf.exists_germ_eq (g x)
      have hle : P x ≤ V := by
        intro y hy
        obtain rfl : y = x := hy
        exact hxV
      refine ⟨X.presheaf.map (homOfLE hle).op t, ?_⟩
      rw [TopCat.Presheaf.germ_res_apply, ht]
    choose s hs using hg
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf P ⊤ (fun x ↦ homOfLE le_top)
      (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hP x⟩) s fun x y ↦ by
        refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun z hz ↦ ?_
        obtain rfl : z = x := hz.1
        obtain rfl : z = y := hz.2
        rfl
    refine ⟨t, funext fun x ↦ ?_⟩
    have hx : X.presheaf.map (homOfLE (le_top : P x ≤ ⊤)).op t = s x := ht x
    rw [← hs x, ← hx]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral Y] [Etale f]

/-- The generic fibre `X_K ⟶ X` of a scheme over an integral scheme. -/
noncomputable abbrev genericFibreι : pullback f (Y.fromSpecStalk (genericPoint Y)) ⟶ X :=
  pullback.fst f (Y.fromSpecStalk (genericPoint Y))

/-- The generic fibre of an étale scheme is discrete. -/
instance discreteTopology_genericFibre :
    DiscreteTopology ↥(pullback f (Y.fromSpecStalk (genericPoint Y))) := by
  let K : CommRingCat := Y.presheaf.stalk (genericPoint Y)
  have hK : IsField K := (inferInstance : Field Y.functionField).toIsField
  let _ : Field K := hK.toField
  have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let p : pullback f (Y.fromSpecStalk (genericPoint Y)) ⟶ Spec K :=
    pullback.snd f (Y.fromSpecStalk (genericPoint Y))
  have : Etale p := inferInstance
  have : LocallyQuasiFinite p := locallyQuasiFinite_of_formallyUnramified p
  obtain ⟨y⟩ : Nonempty (Spec K) := inferInstance
  have hdisc : DiscreteTopology ↥(p ⁻¹' {y}) := (p.isDiscrete_preimage_singleton y).to_subtype
  have huniv : (p ⁻¹' {y} : Set ↥(pullback f (Y.fromSpecStalk (genericPoint Y)))) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  rw [huniv] at hdisc
  exact (Homeomorph.Set.univ _).discreteTopology

omit [Etale f] in
/-- A point of `X` lies in the generic fibre if and only if it lies over the generic point of `Y`. -/
lemma mem_range_genericFibreι_iff_apply_eq (x : X) :
    x ∈ Set.range (genericFibreι f) ↔ f x = genericPoint Y := by
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, Scheme.range_fromSpecStalk]
  exact ⟨fun h ↦ (h.antisymm ((genericPoint_spec Y).specializes trivial)).eq,
    fun h ↦ h ▸ specializes_rfl⟩

/-- I.10.1: the points of the generic fibre are the generic points of the irreducible components of `X`. -/
theorem mem_range_genericFibre_iff (x : X) :
    x ∈ Set.range (genericFibreι f) ↔ closure {x} ∈ irreducibleComponents X := by
  constructor
  · intro hx
    obtain ⟨ξ, hξ, hcl⟩ := exists_specializes_closure_mem_irreducibleComponents x
    have hξ' : ξ ∈ Set.range (genericFibreι f) := by
      rw [mem_range_genericFibreι_iff_apply_eq] at hx ⊢
      have h : f ξ ⤳ genericPoint Y := hx ▸ hξ.map f.continuous
      exact (h.antisymm ((genericPoint_spec Y).specializes trivial)).eq
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hξ'
    have hab : b ⤳ a := (genericFibreι f).isEmbedding.isInducing.specializes_iff.1 hξ
    rwa [hab.eq] at hcl
  · intro hx
    rw [mem_range_genericFibreι_iff_apply_eq]
    obtain ⟨x', hx', hfx'⟩ := exists_specializes_of_flat_stalkMap f (Flat.stalkMap f x)
      ((genericPoint_spec Y).specializes (Set.mem_univ (f x)))
    have hle : closure {x} ≤ closure {x'} := hx'.closure_subset
    have heq : closure {x'} ≤ closure {x} := hx.2 isIrreducible_singleton.closure hle
    have hxx' : x ⤳ x' := specializes_iff_mem_closure.2 (heq (subset_closure rfl))
    rw [← (hx'.antisymm hxx').eq, hfx']

/-- I.10.1: the local rings of the generic fibre are the local rings of `X` at the generic points. -/
theorem isIso_stalkMap_genericFibre (z : ↥(pullback f (Y.fromSpecStalk (genericPoint Y)))) :
    IsIso ((genericFibreι f).stalkMap z) := by
  have hflat : Flat (Y.fromSpecStalk (genericPoint Y)) := inferInstance
  have : Flat (genericFibreι f) := inferInstance
  have hinj : Function.Injective ((genericFibreι f).stalkMap z).hom := by
    have h := Flat.stalkMap (genericFibreι f) z
    algebraize [((genericFibreι f).stalkMap z).hom]
    have : IsLocalHom (algebraMap (X.presheaf.stalk (genericFibreι f z))
        ((pullback f (Y.fromSpecStalk (genericPoint Y))).presheaf.stalk z)) :=
      inferInstanceAs (IsLocalHom ((genericFibreι f).stalkMap z).hom)
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := X.presheaf.stalk (genericFibreι f z))
      (B := (pullback f (Y.fromSpecStalk (genericPoint Y))).presheaf.stalk z)
    exact FaithfulSMul.algebraMap_injective (X.presheaf.stalk (genericFibreι f z))
      ((pullback f (Y.fromSpecStalk (genericPoint Y))).presheaf.stalk z)
  have hsurj : Function.Surjective ((genericFibreι f).stalkMap z).hom :=
    (genericFibreι f).stalkMap_surjective z
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

/-- I.10.1: let `X` be étale and quasi-compact over the integral scheme `Y`. The generic fibre `X_K` is affine, it has
finitely many points, and its ring is the product of its local rings. By `isIso_stalkMap_genericFibre` and
`mem_range_genericFibre_iff`, this is the product of the local rings of `X` at its generic points, the ring `R(X)`
of rational functions of `X`. -/
theorem bijective_germ_genericFibre [QuasiCompact f] :
    IsAffine (pullback f (Y.fromSpecStalk (genericPoint Y))) ∧
      Finite ↥(pullback f (Y.fromSpecStalk (genericPoint Y))) ∧
      Function.Bijective fun (s : Γ(pullback f (Y.fromSpecStalk (genericPoint Y)), ⊤))
        (z : ↥(pullback f (Y.fromSpecStalk (genericPoint Y)))) ↦
          (pullback f (Y.fromSpecStalk (genericPoint Y))).presheaf.germ ⊤ z trivial s := by
  have : CompactSpace ↥(pullback f (Y.fromSpecStalk (genericPoint Y))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (Y.fromSpecStalk (genericPoint Y)))
  have : Finite ↥(pullback f (Y.fromSpecStalk (genericPoint Y))) := finite_of_compact_of_discrete
  exact ⟨inferInstance, inferInstance, bijective_germ_of_discreteTopology _⟩

end SGA.SGA1.ExposeI
