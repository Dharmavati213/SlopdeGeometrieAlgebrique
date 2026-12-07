/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfFlat
import SGA.SGA3.ExposeIX.Infinitesimal
import SGA.SGA3.ExposeVIA.ClosedImage

/-!
# SGA 3, Exposé VI_A, 6.6 and 6.7 for affine groups over any field

Let `u : H ⟶ G` be a homomorphism of affine group schemes over a field. The field, and the groups, can be anything: no finiteness, no smoothness, any
characteristic.

* `flat_of_isSchemeTheoreticallyDominant`: if the functions on `G` inject into the functions on `H`, then `u` is flat. (It is also surjective, by 6.2.)
* `isFpqcCoequalizer_of_isSchemeTheoreticallyDominant`: then `G` is the fpqc quotient `H / N`, where `N` is the kernel of `u`.
* `exists_quotient_by_kernel_of_affine`: 6.7. Every homomorphism is the composition of the quotient map `H ⟶ H / N` and a closed immersion.

The proof is in `Foundations/CommAlg/HopfFlat`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k]

/-- A ring homomorphism is injective if its spectrum is schematically dominant. -/
lemma injective_of_isSchemeTheoreticallyDominant {B C : CommRingCat.{u}} (f : B ⟶ C) [IsSchemeTheoreticallyDominant (Spec.map f)] : Function.Injective f := by
  have h1 : Function.Injective (Spec.map f).appTop := (Spec.map f).app_injective ⊤
  have h2 : (Scheme.ΓSpecIso B).hom ≫ f = (Spec.map f).appTop ≫ (Scheme.ΓSpecIso C).hom := (Scheme.ΓSpecIso_naturality f).symm
  intro x y hxy
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2 x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2 y
  have h3 (z) : f ((Scheme.ΓSpecIso B).hom z) = (Scheme.ΓSpecIso C).hom ((Spec.map f).appTop z) := congr($h2 z)
  rw [h3, h3] at hxy
  rw [h1 ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1 hxy)]

/-- The spectrum of an injective homomorphism of Hopf algebras is flat. -/
lemma flat_of_hopf {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] (v : specGrp k C ⟶ specGrp k B)
    (hdom : IsSchemeTheoreticallyDominant v.hom.hom.left) : Flat v.hom.hom.left := by
  let e := (hopfSpec.fullyFaithful (R := .of k)).homEquiv (X := op (CommHopfAlgCat.of k C)) (Y := op (CommHopfAlgCat.of k B))
  obtain ⟨φ, rfl⟩ := e.surjective v
  let f : B →ₐc[k] C := φ.unop.hom
  have hd : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (f : B →+* C))) := hdom
  have hinj : Function.Injective f := injective_of_isSchemeTheoreticallyDominant (CommRingCat.ofHom (f : B →+* C))
  have hfl : Flat (Spec.map (CommRingCat.ofHom (f : B →+* C))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact HopfFlat.flat_of_injective f hinj
  exact hfl

variable {G H : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (u : H.X ⟶ G.X) [IsMonHom u]

/-- VI_A 6.2 (ii) and 6.6 for affine groups: let `u : H ⟶ G` be a homomorphism of affine group schemes over a field, which is schematically dominant (the functions
on `G` inject into the functions on `H`). Then `u` is flat. By 6.2 (i) it is also surjective. (SGA: any groups.) -/
theorem flat_of_isSchemeTheoreticallyDominant [IsSchemeTheoreticallyDominant u.left] : Flat u.left := by
  obtain ⟨C, _, _, ⟨eH⟩⟩ := ExposeIX.exists_specGrp_iso (R := CommRingCat.of k) H
  obtain ⟨B, _, _, ⟨eG⟩⟩ := ExposeIX.exists_specGrp_iso (R := CommRingCat.of k) G
  let u' : H ⟶ G := Grp.ofHom u
  let v : specGrp k C ⟶ specGrp k B := eH.inv ≫ u' ≫ eG.hom
  have i1 : IsIso eH.inv.hom.hom.left := by
    have : IsIso eH.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eH).inv)
    exact inferInstanceAs (IsIso ((Over.forget _).map eH.inv.hom.hom))
  have i2 : IsIso eG.hom.hom.hom.left := by
    have : IsIso eG.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).hom)
    exact inferInstanceAs (IsIso ((Over.forget _).map eG.hom.hom.hom))
  have hv : v.hom.hom.left = eH.inv.hom.hom.left ≫ u.left ≫ eG.hom.hom.hom.left := rfl
  have hd : IsSchemeTheoreticallyDominant v.hom.hom.left := by
    rw [hv]
    infer_instance
  have hf : Flat v.hom.hom.left := flat_of_hopf v hd
  rw [hv] at hf
  rw [MorphismProperty.cancel_left_of_respectsIso @Flat, MorphismProperty.cancel_right_of_respectsIso @Flat] at hf
  exact hf

/-- VI_A 6.7 for affine groups, first part: a schematically dominant homomorphism `u : H ⟶ G` of affine group schemes over a field, with kernel `N`, makes `G` the
fpqc quotient `H / N`. -/
theorem isFpqcCoequalizer_of_isSchemeTheoreticallyDominant [IsSchemeTheoreticallyDominant u.left] {N : Over (Spec (.of k))} {j : N ⟶ H.X}
    (hN : IsPullback j (toUnit N) u η[G.X]) : IsFpqcCoequalizer (H.X ◁ j ≫ μ[H.X]) (fst H.X N) u := by
  have i1 : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have i2 : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hq : QuasiCompact u.left := inferInstance
  have hdom : IsDominant u.left := inferInstance
  exact isFpqcCoequalizer_of_kernel hN (flat_of_isSchemeTheoreticallyDominant u) hq (surjective_of_isDominant (G := H) (H := G) u)

/-- VI_A 6.7 for affine groups (and 5.4.1 for affine groups of finite type): let `u : H ⟶ G` be a homomorphism of affine group schemes over a field, with kernel `N`.
Then `u = u' ≫ i`, where `i : H' ⟶ G` is a closed subgroup scheme, and `u' : H ⟶ H'` is a faithfully flat homomorphism which identifies `H'` with the fpqc quotient
`H / N`. (SGA: any groups, `u` quasi-compact.) -/
theorem exists_quotient_by_kernel_of_affine {N : Over (Spec (.of k))} {j : N ⟶ H.X} (hN : IsPullback j (toUnit N) u η[G.X]) :
    ∃ (H' : Grp (Over (Spec (.of k)))) (u' : H.X ⟶ H'.X) (i : H'.X ⟶ G.X) (_ : IsMonHom u') (_ : IsMonHom i), u' ≫ i = u ∧ IsAffineHom H'.X.hom ∧
      IsClosedImmersion i.left ∧ Flat u'.left ∧ Surjective u'.left ∧ IsFpqcCoequalizer (H.X ◁ j ≫ μ[H.X]) (fst H.X N) u' := by
  have i1 : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have i2 : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hq₀ : QuasiCompact u.left := inferInstance
  obtain ⟨H', u', i, hu', hi, hui, hic, hd, hq, hs⟩ := exists_closedImage u
  have ha : IsAffineHom H'.X.hom := by
    have h1 : i.left ≫ G.X.hom = H'.X.hom := Over.w i
    rw [← h1]
    infer_instance
  refine ⟨H', u', i, hu', hi, hui, ha, hic, flat_of_isSchemeTheoreticallyDominant u', hs, ?_⟩
  have him : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  refine isFpqcCoequalizer_of_isSchemeTheoreticallyDominant u' (IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ hN.lift s.fst s.snd ?_) (fun s ↦ hN.lift_fst _ _ _) (fun s ↦ toUnit_unique _ _)
    (fun s m h₁ _ ↦ ?_)))
  · rw [← cancel_mono i, Category.assoc, hui, hN.w, Category.assoc, IsMonHom.one_hom]
  · rw [← hui, reassoc_of% s.condition, IsMonHom.one_hom]
  · refine hN.hom_ext ?_ (toUnit_unique _ _)
    rw [h₁, hN.lift_fst]

end SGA.SGA3.ExposeVIA
