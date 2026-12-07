/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.Fibrewise
import StacksFrontier.AlgebraicGeometry.Flatness.EssentialFinitePresentation
import StacksFrontier.RingTheory.Flat.FibrewiseCriterionEssFPBase

/-!
# A closed immersion of flat schemes is an isomorphism if it is one on the fibres

Let `i : X ⟶ Y` be a closed immersion of `S`-schemes. Suppose `X` is flat and locally of finite presentation over `S`, and `Y` is
locally of finite type over `S`. If `i` is an isomorphism on the fibre over every point of `S`, then `i` is an isomorphism.

This is a form of the fibrewise criterion for isomorphisms (EGA IV 17.9.5; SGA 1 I.5.7 proves it for a locally noetherian base,
`SGA.SGA1.ExposeI.isIso_iff_forall_isIso_fiberMap`). Here the base is any scheme, `i` is a closed immersion, and `Y` need not be flat. XIX 2.8 uses it to show that the centralizer of a
maximal torus is the torus.

* `injective_of_ker_le_map_maximalIdeal`: the local algebra. Let `A → C → D` be local rings, with `C → D` surjective and `D` flat over
  `A`. If the kernel of `C → D` lies in `𝔪_A C`, then `C → D` is injective. The proof uses the "critère de platitude par fibres" from
  the Stacks library (Tag 05UV): `D` is flat over `C`, so `C → D` is faithfully flat, so it is injective.
* `isIso_of_isClosedImmersion_of_isIso_fiberMap`: the criterion. The fibres of `i` are isomorphisms, so `i` is surjective, and on
  the local rings the kernel of `𝒪_{Y,i(x)} → 𝒪_{X,x}` lies in `𝔪_s 𝒪_{Y,i(x)}` (the local rings of the fibres are `𝒪 / 𝔪_s 𝒪`,
  `SGA.SGA1.ExposeI.stalkFiberEquiv`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace SGA.SGA3.ExposeXIX

section Local

variable {A C D : Type u} [CommRing A] [CommRing C] [CommRing D] [IsLocalRing A] [IsLocalRing C] [IsLocalRing D]
  [Algebra A C] [Algebra C D] [Algebra A D] [IsScalarTower A C D] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap C D)]

/-- Let `A → C → D` be local homomorphisms of local rings, with `C → D` surjective. Suppose that `D` is flat over `A`, that `A → D` is
essentially of finite presentation and `A → C` essentially of finite type. If the kernel of `C → D` lies in `𝔪_A C`, then `C → D` is
injective. -/
theorem injective_of_ker_le_map_maximalIdeal [Algebra.EssFiniteType A C] [Module.Flat A D]
    (hD : (algebraMap A D).EssentiallyOfFinitePresentation) (hsurj : Function.Surjective (algebraMap C D))
    (hker : RingHom.ker (algebraMap C D) ≤ (maximalIdeal A).map (algebraMap A C)) :
    Function.Injective (algebraMap C D) := by
  set J : Ideal C := (maximalIdeal A).map (algebraMap A C) with hJ
  let N : Submodule C D := J • ⊤
  have : IsScalarTower C (C ⧸ J) (D ⧸ N) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  -- `C / J ≅ D / J D`, as modules over `C / J`
  let f : C →ₗ[C] D ⧸ N := N.mkQ ∘ₗ Algebra.linearMap C D
  have hf : Function.Surjective f := (Submodule.mkQ_surjective N).comp hsurj
  have hkerf : LinearMap.ker f = J := by
    ext c
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Algebra.linearMap_apply, f, N]
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot]
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.mem_sup_left h⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    exact J.add_mem ha (hker hb)
  let e₀ : (C ⧸ J) ≃ₗ[C] D ⧸ N := (Submodule.quotEquivOfEq J (LinearMap.ker f) hkerf.symm).trans (f.quotKerEquivOfSurjective hf)
  let e : (C ⧸ J) ≃ₗ[C ⧸ J] D ⧸ N :=
    { e₀ with
      map_smul' := fun r x ↦ by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, RingHom.id_apply, algebraMap_smul]
        exact e₀.map_smul c x }
  have : Module.Flat (C ⧸ J) (D ⧸ N) := Module.Flat.of_linearEquiv e.symm
  have : Module.Flat C D :=
    (Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal (S := C) (S' := D) (M := D) hD).2.2
  have : Module.FaithfullyFlat C D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective C D

end Local

/-- If `c` maps into `𝔪_s 𝒪_{Y,y'}` after identifying the stalks at `y' = y`, then it lies in `𝔪_s 𝒪_{Y,y}`. -/
lemma mem_map_maximalIdeal_of_stalkCongr {Y S : Scheme.{u}} (q : Y ⟶ S) {y y' : Y} (h : y' = y) (c : Y.presheaf.stalk y)
    (hc : (Y.presheaf.stalkCongr (.of_eq h)).inv c ∈ (maximalIdeal (S.presheaf.stalk (q y'))).map (q.stalkMap y').hom) :
    c ∈ (maximalIdeal (S.presheaf.stalk (q y))).map (q.stalkMap y).hom := by
  subst h
  simpa using hc

/-- Let `i : X ⟶ Y` be a closed immersion of `S`-schemes, with `X` flat and locally of finite presentation over `S`, and `Y` locally of
finite type over `S`. If the restriction `i_s : X_s ⟶ Y_s` of `i` to the fibres is an isomorphism for every point `s` of `S`, then `i` is
an isomorphism. (A form of EGA IV 17.9.5, over any base, for a closed immersion.) -/
theorem isIso_of_isClosedImmersion_of_isIso_fiberMap {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (i : X ⟶ Y) (hi : i ≫ q = p)
    [IsClosedImmersion i] [Flat p] [LocallyOfFinitePresentation p] [LocallyOfFiniteType q]
    (h : ∀ s, IsIso (SGA1.ExposeI.fiberMap p q i hi s)) : IsIso i := by
  -- `i` is surjective
  have hsurj : Function.Surjective i := fun y ↦ by
    obtain ⟨w, hw⟩ : ∃ w, q.fiberι (q y) w = y := by
      rw [← Set.mem_range, q.range_fiberι]
      rfl
    have := h (q y)
    obtain ⟨z, hz⟩ := (SGA1.ExposeI.fiberMap p q i hi (q y)).surjective w
    exact ⟨p.fiberι _ z, by rw [← SGA1.ExposeI.fiberι_fiberMap_apply p q i hi _ z, hz, hw]⟩
  subst hi
  -- the stalk maps of `i` are bijective
  have hstalk : ∀ (s : S) (z : (i ≫ q).fiber s), IsIso (i.stalkMap ((i ≫ q).fiberι s z)) := fun s z ↦ by
    set x := (i ≫ q).fiberι s z with hx
    have := h s
    let ψ := (SGA1.ExposeI.fiberMap (i ≫ q) q i rfl s).stalkMap z
    have hψ : Function.Injective ψ := (ConcreteCategory.bijective_of_isIso ψ).1
    have hsq := SGA1.ExposeI.stalkMap_fiberι_comp_stalkMap_fiberMap (i ≫ q) q i rfl s z
    let A := S.presheaf.stalk (q (i x))
    let C := Y.presheaf.stalk (i x)
    let D := X.presheaf.stalk x
    letI : Algebra A C := (q.stalkMap (i x)).hom.toAlgebra
    letI : Algebra C D := (i.stalkMap x).hom.toAlgebra
    letI : Algebra A D := ((i ≫ q).stalkMap x).hom.toAlgebra
    have : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq fun a ↦ by
      change ((i ≫ q).stalkMap x).hom a = (i.stalkMap x).hom ((q.stalkMap (i x)).hom a)
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    have : IsLocalHom (algebraMap A C) := inferInstanceAs (IsLocalHom (q.stalkMap (i x)).hom)
    have : IsLocalHom (algebraMap C D) := inferInstanceAs (IsLocalHom (i.stalkMap x).hom)
    have : Algebra.EssFiniteType A C := by
      rw [← RingHom.essFiniteType_algebraMap]
      exact LocallyOfFiniteType.stalkMap q (i x)
    have : Module.Flat A D := Flat.stalkMap (i ≫ q) x
    have hD : (algebraMap A D).EssentiallyOfFinitePresentation :=
      LocallyOfFinitePresentation.essentiallyOfFinitePresentation_stalkMap (i ≫ q) x
    have hker : RingHom.ker (algebraMap C D) ≤ (maximalIdeal A).map (algebraMap A C) := by
      intro c hc
      have hc0 : (i.stalkMap x) c = 0 := hc
      let e := Y.presheaf.stalkCongr (.of_eq (SGA1.ExposeI.fiberι_fiberMap_apply (i ≫ q) q i rfl s z))
      have h1 : ψ (((q.fiberι s).stalkMap (SGA1.ExposeI.fiberMap (i ≫ q) q i rfl s z)) (e.inv c)) = 0 := by
        have h' := congrArg (fun f ↦ f (e.inv c)) hsq
        have he : (Y.presheaf.stalkCongr (.of_eq (SGA1.ExposeI.fiberι_fiberMap_apply (i ≫ q) q i rfl s z))).hom (e.inv c) = c :=
          e.inv_hom_id_apply c
        simp only [ConcreteCategory.comp_apply] at h'
        rw [h', he]
        exact (congrArg _ hc0).trans (map_zero _)
      have h2 : e.inv c ∈ RingHom.ker ((q.fiberι s).stalkMap (SGA1.ExposeI.fiberMap (i ≫ q) q i rfl s z)).hom :=
        RingHom.mem_ker.mpr (hψ (h1.trans (map_zero _).symm))
      rw [SGA1.ExposeI.ker_stalkMap_fiberι] at h2
      exact mem_map_maximalIdeal_of_stalkCongr q (SGA1.ExposeI.fiberι_fiberMap_apply (i ≫ q) q i rfl s z) c h2
    have hinj := injective_of_ker_le_map_maximalIdeal hD (i.stalkMap_surjective x) hker
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, i.stalkMap_surjective x⟩
  have hstalk' : ∀ x, IsIso (i.stalkMap x) := fun x ↦ by
    rw [← (i ≫ q).fiberι_asFiber x]
    exact hstalk _ _
  have hemb : Topology.IsOpenEmbedding i := i.isClosedEmbedding.isEmbedding.isOpenEmbedding_of_surjective hsurj
  have : IsOpenImmersion i := IsOpenImmersion.of_isIso_stalkMap i hemb
  exact (isIso_iff_isOpenImmersion_and_surjective i).mpr ⟨this, ⟨hsurj⟩⟩

end SGA.SGA3.ExposeXIX
