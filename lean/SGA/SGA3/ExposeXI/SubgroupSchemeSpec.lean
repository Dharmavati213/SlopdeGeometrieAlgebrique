/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupScheme

/-!
# SGA 3, Exposé XI, 4.1 over a noetherian affine base

* `exists_diagHom_of_mult`: a subgroup of multiplicative type is, over a field-valued point over a given point, the image of a monomorphism
  from `D(M)`, for one of the groups `M` with a code.
* `exists_subgroupScheme_spec`: let `G = Spec C` be a smooth affine group over `Spec R`, with `R` noetherian. The functor of the subgroups of
  multiplicative type of `G` is represented by a scheme.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXI

variable (R : Type u) [CommRing R] (C : Type u) [CommRing C] [HopfAlgebra R C]

/-- The isomorphism of `Spec R[M]` with `D(M')`, if `M` and `M'` are isomorphic. -/
noncomputable def specGrpIso {M M' : Type u} [CommGroup M] [CommGroup M'] (e : M ≃* M') :
    specGrp R (MonoidAlgebra R M) ≅ Grp.mk (diagonalizableGroup (Spec (.of R)) M') :=
  Iso.mk (diagMap R e.symm.toMonoidHom) (diagMap R e.toMonoidHom)
    (by
      rw [diagMap_comp, ← diagMap_id]
      congr 1
      ext m
      exact e.symm_apply_apply m)
    (by
      rw [diagMap_comp, ← diagMap_id]
      congr 1
      ext m
      exact e.apply_symm_apply m) ≪≫ (diagonalizableGroupSpecIso R).symm

/-- A subgroup of multiplicative type is, over a field-valued point over a given point, the image of a monomorphism from `D(M)`, for one of the groups
`M` with a code. -/
lemma exists_diagHom_of_mult {T : Over (Spec (.of R))} {K : SubgroupSections (specGrp R C) T} (hK : IsMultSubgroup K) (t : T.left) :
    ∃ (c : GroupCode.{u}) (κ : Type u) (_ : Field κ) (_ : Algebra R κ) (a : specOver R κ ⟶ T) (ξ : DiagHom (codeGroup c) C (specOver R κ)),
      a.left (closedPoint κ) = t ∧ IsMonoSections ξ ∧ K.res a = imageSections ξ := by
  obtain ⟨V, f, x, M, _, _, φ, hf, hx, hφ, hK⟩ := hK.exists_etale t
  obtain ⟨c, ⟨ε⟩⟩ := exists_groupCode M
  obtain ⟨κ, _, q, d, d', hdd, hd, hd'⟩ := exists_common_point (𝟙 T) f t x hx.symm
  let ρ : CommRingCat.of R ⟶ CommRingCat.of κ := Spec.preimage q
  let : Algebra R κ := ρ.hom.toAlgebra
  have hρ : Spec.map ρ = q := Spec.map_preimage _
  let b : specOver R κ ⟶ Over.mk q := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ q = Spec.map ρ
    rw [Category.id_comp, hρ])
  let a : specOver R κ ⟶ V := b ≫ d'
  let e := specGrpIso R ε
  have hme : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
  refine ⟨c, κ, inferInstance, inferInstance, a ≫ f, precompSections e.hom (φ.res a), ?_, (hφ.res a).precomp e.hom, ?_⟩
  · change f.left (d'.left (closedPoint κ)) = t
    rw [hd', hx]
  · rw [imageSections_precomp_iso, ← res_imageSections, ← hK, SubgroupSections.res_comp]

variable [IsNoetherianRing R] [Algebra.FiniteType R C] [Smooth (specGrp R C).X.hom]

/-- XI 4.1 over a noetherian affine base: let `G = Spec C` be a smooth affine group over `Spec R`, with `R` noetherian. The functor of the subgroups of
multiplicative type of `G` is represented by a scheme, locally of finite presentation over `Spec R`. -/
theorem exists_subgroupScheme_spec : ∃ (Y : Over (Spec (.of R))) (y : (multSubgroupFunctor (specGrp R C)).obj (op Y)),
    LocallyOfFinitePresentation Y.hom ∧ ∀ T : Over (Spec (.of R)), Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor (specGrp R C)).map f.op y := by
  have haff : IsAffineHom (specGrp R C).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hft : LocallyOfFiniteType (specGrp R C).X.hom := inferInstance
  refine exists_representing_of_goodHoms (J := GroupCode.{u}) (fun c ↦ specGrp R (MonoidAlgebra R (codeGroup c)))
    (fun c n ↦ torsionScheme R C (codeGroup c) n) fun T K hK t ↦ ?_
  obtain ⟨c, κ, _, _, a, ξ, ha, hξ, hKa⟩ := exists_diagHom_of_mult R C hK t
  obtain ⟨n, U, i, v, b, hi, hv, hb⟩ := exists_isGoodChart_of_field ξ hξ
  exact ⟨c, n, U, i, v, specOver R κ, a, b, closedPoint κ, hi, hv, ha, by rw [hb, hKa]⟩

end SGA.SGA3.ExposeXI
