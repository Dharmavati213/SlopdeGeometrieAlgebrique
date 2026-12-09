/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootSpaceDimension

/-!
# SGA 3, Exposé XIX, 1.12: a smooth connected group with zero Lie algebra is trivial

This is the last step of the proof of XIX 1.12, (ii) ⇒ (i): "whence `Lie(U) = 0` and `U = {e}`".

* `hom_ext_of_finrank_pointDerivations_eq_zero`: let `G ≅ Spec C` be a smooth connected affine group over a field `k`. If
  `C` has no nonzero derivation at the unit, then `C = k`, so any two points of `G` with values in the same `Z` are equal.
* `id_eq_one_of_forall_groupLie_eq_zero`: a smooth connected affine group `G` over a field with `Lie(G) = 0` is trivial:
  the identity of `G` is the constant map `1`.

The proof: `dim G = dim_k Lie(G)` (`topologicalKrullDim_eq_finrank`), so `C` is a domain of dimension `0`, so a field. The
counit `C → k` is then one to one, so `C = k`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry LieAffineScheme MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- A Hopf algebra over a field that is a field is `k` itself: any two maps of algebras from it agree. -/
lemma algHom_ext_of_isField {C : Type u} [CommRing C] [HopfAlgebra k C] (hC : IsField C) {B : Type u} [CommRing B]
    [Algebra k B] (f g : C →ₐ[k] B) : f = g := by
  have hsurj (c : C) : c = algebraMap k C (Coalgebra.counit (R := k) c) := by
    letI := hC.toField
    have hinj : Function.Injective (Bialgebra.counitAlgHom k C) := (Bialgebra.counitAlgHom k C).toRingHom.injective
    refine sub_eq_zero.mp (hinj ?_)
    rw [map_sub, map_zero, AlgHom.commutes]
    change Coalgebra.counit (R := k) c - algebraMap k k (Coalgebra.counit (R := k) c) = 0
    rw [Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  refine AlgHom.ext fun c ↦ ?_
  rw [hsurj c, AlgHom.commutes, AlgHom.commutes]

/-- XIX 1.12, last step, for Hopf algebras: let `G ≅ Spec C` be a smooth connected affine group over a field. If `C` has no
nonzero derivation at the unit (`Lie(G) = 0`), then all points of `G` with values in any `Z` are equal. -/
theorem hom_ext_of_finrank_pointDerivations_eq_zero {G : Grp (Over (Spec (.of k)))} [Smooth G.X.hom]
    [ConnectedSpace G.X.left] {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C)
    (h : Module.finrank k (pointDerivations k C k) = 0) {Z : Over (Spec (.of k))} (x y : Z ⟶ G.X) : x = y := by
  have hdom : IsDomain C := ExposeXII.isDomain_of_specGrp_iso eG
  have hdim := topologicalKrullDim_eq_finrank eG
  have hiso' : IsIso eG.hom.hom.hom.left :=
    ⟨eG.inv.hom.hom.left, congr(($(eG.hom_inv_id)).hom.hom.left), congr(($(eG.inv_hom_id)).hom.hom.left)⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph eG.hom.hom.hom.left).isHomeomorph, h] at hdim
  change topologicalKrullDim (PrimeSpectrum C) = _ at hdim
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hdim
  have hle : Ring.KrullDimLE 0 C := (Ring.krullDimLE_iff).mpr (le_of_eq (by rw [hdim]))
  have hfield : IsField C := Ring.KrullDimLE.isField_of_isDomain
  have hcan (w : Z ⟶ G.X) : w = (w ≫ eG.hom.hom.hom) ≫ eG.inv.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id]
    rfl
  rw [hcan x, hcan y]
  congr 1
  exact toAlgHom_bijective.1 (algHom_ext_of_isField hfield _ _)

/-- XIX 1.12, last step ("whence `Lie(U) = 0` and `U = {e}`"): a smooth connected affine group over a field whose Lie algebra
is `0` is trivial. Its identity map is the constant map `1`. -/
theorem id_eq_one_of_forall_groupLie_eq_zero {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [ConnectedSpace G.X.left] (h : ∀ X : GroupLie G, X = 0) : 𝟙 G.X = 1 := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := ExposeIX.exists_specGrp_iso G
  have h0 : Module.finrank k (pointDerivations k C k) = 0 := by
    have : Subsingleton (pointDerivations k C k) := ⟨fun D D' ↦ by
      obtain ⟨X, rfl⟩ := (lieTransport eG).surjective D
      obtain ⟨X', rfl⟩ := (lieTransport eG).surjective D'
      rw [h X, h X']⟩
    exact Module.finrank_zero_of_subsingleton
  exact hom_ext_of_finrank_pointDerivations_eq_zero eG h0 _ _

end SGA.SGA3.ExposeXIX
