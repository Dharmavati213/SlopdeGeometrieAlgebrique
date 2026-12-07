/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.OverField
import SGA.SGA3.ExposeIX.ImagesCokernels
import SGA.SGA3.ExposeVIB.AffineQuotients
import SGA.SGA3.ExposeXVII.UnipotentGroups

/-!
# SGA 3, Exposé XVII, 2.4 (ii), and Exposé IX, 8.1

* `hom_eq_one_of_unipotent_to_multiplicative`: XVII 2.4 (ii), a homomorphism from a unipotent group to a group of multiplicative type is trivial.
* `exists_quotient_of_isMultiplicativeType`: IX 8.1, second part: the quotient of a group of multiplicative type over a field by a closed subgroup is of multiplicative type.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k]

/-- XVII 2.4 (ii): a homomorphism from a unipotent group `U` to a group `M` of multiplicative type and of finite type over a field is trivial. (`U` is affine of finite type.) -/
theorem hom_eq_one_of_unipotent_to_multiplicative {U M : Grp (Over (Spec (.of k)))} [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom] [LocallyOfFiniteType M.X.hom]
    (hU : IsUnipotent U) (hM : IsMultiplicativeType M) (v : U ⟶ M) : v.hom.hom = 1 := by
  have hMa : IsAffineHom M.X.hom := hM.isAffineHom
  have i1 : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have i2 : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have hqc : QuasiCompact v.hom.hom.left := inferInstance
  -- the closed image is unipotent and of multiplicative type
  obtain ⟨I, w, j, hw, hj, hwj, hjc, hd, -, -⟩ := ExposeVIA.exists_closedImage v.hom.hom
  have hIa : IsAffineHom I.X.hom := by
    rw [← Over.w j]
    infer_instance
  have hIf : LocallyOfFiniteType I.X.hom := by
    rw [← Over.w j]
    infer_instance
  let j' : I ⟶ M := Grp.ofHom (A := I.X) (B := M.X) j
  let w' : U ⟶ I := Grp.ofHom (A := U.X) (B := I.X) w
  have hjc' : IsClosedImmersion j'.hom.hom.left := hjc
  have hd' : IsSchemeTheoreticallyDominant w'.hom.hom.left := hd
  have hIm : IsMultiplicativeType I := isMultiplicativeType_of_isClosedImmersion hM j'
  have hIu : IsUnipotent I := hU.quotient w'
  have h1 : 𝟙 I.X = 1 := hom_eq_one_of_isUnipotent hIm hIu (𝟙 I)
  rw [← hwj, ← Category.id_comp j, h1, MonObj.one_comp, MonObj.comp_one]

/-- IX 8.1, second part: let `G` be a group of multiplicative type and of finite type over a field, and `i : H ⟶ G` a closed subgroup. There is a faithfully flat homomorphism
`q : G ⟶ Q` with kernel `H`, and `Q` is of multiplicative type. (So `Q = G / H`.) -/
theorem exists_quotient_of_isMultiplicativeType {G H : Grp (Over (Spec (.of k)))} (hG : IsMultiplicativeType G) [LocallyOfFiniteType G.X.hom] (i : H ⟶ G)
    [IsClosedImmersion i.hom.hom.left] : ∃ (Q : Grp (Over (Spec (.of k)))) (q : G ⟶ Q), IsMultiplicativeType Q ∧ LocallyOfFiniteType Q.X.hom ∧ Flat q.hom.hom.left ∧
      Surjective q.hom.hom.left ∧ IsAffineHom q.hom.hom.left ∧ IsPullback i.hom.hom (toUnit H.X) q.hom.hom η[Q.X] := by
  have hH : IsMultiplicativeType H := isMultiplicativeType_of_isClosedImmersion hG i
  have hHf : LocallyOfFiniteType H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have him : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  obtain ⟨I, Q, p, j, q, hpj, hker, hI, hQ, hIf, hQf, hp1, hp2, hp3, hq1, hq2, hq3⟩ := exists_image_cokernel hH hG i
  -- `H` is its own image
  have hpj' : p.hom.hom ≫ j.hom.hom = i.hom.hom := congr(($hpj).hom.hom)
  have hpm : Mono p.hom.hom := mono_of_mono_fac hpj'
  have hpl : Mono p.hom.hom.left := inferInstanceAs (Mono ((Over.forget _).map p.hom.hom))
  have hpq : QuasiCompact p.hom.hom.left := inferInstance
  have hiso : IsIso p.hom.hom.left := by
    have : EffectiveEpi p.hom.hom.left := inferInstance
    exact ExposeIV.isIso_of_mono_of_effectiveEpi p.hom.hom.left
  have hiso' : IsIso p.hom.hom := by
    have : IsIso ((Over.forget _).map p.hom.hom) := hiso
    exact isIso_of_reflects_iso _ (Over.forget _)
  refine ⟨Q, q, hQ, hQf, hq1, hq2, hq3, ?_⟩
  have hP : IsPullback j.hom.hom (toUnit I.X) q.hom.hom η[Q.X] := hker
  refine IsPullback.of_iso hP (asIso p.hom.hom).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change j.hom.hom ≫ 𝟙 _ = inv p.hom.hom ≫ i.hom.hom
    rw [← hpj', IsIso.inv_hom_id_assoc, Category.comp_id]
  · exact toUnit_unique _ _
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]

end SGA.SGA3.ExposeXVII
