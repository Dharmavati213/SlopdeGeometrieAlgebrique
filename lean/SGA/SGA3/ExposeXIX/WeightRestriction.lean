/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootDecomposition
import SGA.SGA3.ExposeXI.GroupAlgebraHoms

/-!
# SGA 3, Exposé XIX, for 1.12: weight spaces of a smaller torus

Let `j : D(M) ⟶ G` be a homomorphism and `π : M →* M'` a homomorphism of groups. Composing with `D(π) : D(M') ⟶ D(M)` gives a
homomorphism `j' : D(M') ⟶ G` (in 1.12, `D(M')` is the torus `T_α` and `j'` its inclusion).

* `eq_of_le_of_iSup_eq_top`: if `C i ≤ B i` for every `i`, the `B i` are independent and the `C i` span, then `B = C`.
* `toAlgHom_comp_diagMap`: the point `t ≫ D(π)` of `D(M)` is `t ∘ π` on characters.
* `weightSubgroup_le_comp`: `𝔤^β ⊆ 𝔤'^{π β}`, where `𝔤'` is the weight decomposition for `j'`.
* `weightSubgroup_comp_eq`: if `G` is affine and of finite type over a noetherian ring, `𝔤'^{β'} = ⨆_{π β = β'} 𝔤^β`.
* `mem_weightSubgroup_comp_one_iff`: XIX 1.12, `Lie(Centr_G(T')) = ⨆_{β ∈ Ker π} 𝔤^β`, for a subgroup `T'` of `G` whose points
  are those of the image of `j'`. In 1.12, `Ker π = ℚα ∩ M` and this is `Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Opposite SquareZero AlgebraicGeometry HopfAdjoint LieAffineScheme
open SGA.SGA3.ExposeIX (specGrp)
open SGA.SGA3.ExposeXI (SubgroupSections diagMap mapChar mapChar_single)

namespace SGA.SGA3.ExposeXIX

section Independent

/-- Let `B` be an independent family of subgroups and `C ≤ B` a family that spans the whole group. Then `B = C`. -/
lemma eq_of_le_of_iSup_eq_top {ι V : Type*} [AddCommGroup V] {B C : ι → AddSubgroup V} (hB : iSupIndep B)
    (hCB : ∀ i, C i ≤ B i) (hC : ⨆ i, C i = ⊤) (i : ι) : B i = C i := by
  refine le_antisymm (fun x hx ↦ ?_) (hCB i)
  have hx' : x ∈ C i ⊔ ⨆ (j) (_ : j ≠ i), C j := by
    rw [← iSup_split_single, hC]
    exact AddSubgroup.mem_top x
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx'
  have hz' : z ∈ ⨆ (j) (_ : j ≠ i), B j := iSup₂_mono (fun j _ ↦ hCB j) hz
  have hzB : z ∈ B i := by
    have h1 : y + z - y ∈ B i := sub_mem hx (hCB i hy)
    rwa [add_sub_cancel_left] at h1
  have h0 : z = 0 := (AddSubgroup.disjoint_def.mp (hB i)) hzB hz'
  rw [h0, add_zero]
  exact hy

/-- Let `A` be a family of subgroups that spans the whole group, `B` an independent family, and `π : ι → ι'` with
`A i ≤ B (π i)`. Then `B i'` is the span of the `A i` with `π i = i'`. -/
lemma eq_iSup_of_le {ι ι' V : Type*} [AddCommGroup V] {A : ι → AddSubgroup V} {B : ι' → AddSubgroup V}
    (hA : ⨆ i, A i = ⊤) (hB : iSupIndep B) (π : ι → ι') (hAB : ∀ i, A i ≤ B (π i)) (i' : ι') :
    B i' = ⨆ (i) (_ : π i = i'), A i := by
  refine eq_of_le_of_iSup_eq_top (C := fun i' ↦ ⨆ (i) (_ : π i = i'), A i) hB
    (fun i' ↦ iSup₂_le fun i hi ↦ hi ▸ hAB i) ?_ i'
  have h1 (i : ι) : (⨆ (i' : ι') (_ : π i = i'), A i) = A i :=
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_iSup₂_of_le (f := fun (i' : ι') (_ : π i = i') ↦ A i) (π i) rfl le_rfl)
  rw [iSup_comm, iSup_congr h1, hA]

/-- The subgroups of an internal direct sum span the whole group. -/
lemma iSup_eq_top_of_isInternal {ι V : Type*} [DecidableEq ι] [AddCommGroup V] {A : ι → AddSubgroup V}
    (hA : DirectSum.IsInternal A) : ⨆ i, A i = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := hA.2 x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of i a => rw [DirectSum.coeAddMonoidHom_of]; exact AddSubgroup.mem_iSup_of_mem i a.2
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end Independent

section Weights

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} {M M' : Type u} [CommGroup M] [CommGroup M']

/-- A point `t` of `D(M') = Spec R[M']` composed with `D(π) : D(M') ⟶ D(M)` is the point `t ∘ π` of `D(M)`: on algebras,
`R[M] → R[M'] → Γ(Z, 𝒪_Z)`. -/
lemma toAlgHom_comp_diagMap (π : M →* M') {Z : Over (Spec (.of R))} (t : Z ⟶ group R (MonoidAlgebra R M')) :
    toAlgHom (t ≫ (diagMap R π).hom.hom) = (toAlgHom t).comp (mapChar R π) := by
  refine AlgHom.ext fun b ↦ ?_
  rw [toAlgHom_apply, AlgHom.comp_apply, toAlgHom_apply]
  change Scheme.Hom.toRingHom (A := .of (MonoidAlgebra R M)) ((show Z.left ⟶ Spec (.of (MonoidAlgebra R M')) from t.left) ≫
    Spec.map (CommRingCat.ofHom ((mapChar R π : MonoidAlgebra R M →ₐ[R] MonoidAlgebra R M') :
      MonoidAlgebra R M →+* MonoidAlgebra R M'))) b = _
  rw [Scheme.Hom.toRingHom_comp_specMap]
  rfl

variable (j : specGrp R (MonoidAlgebra R M) ⟶ G) (π : M →* M')

/-- The weight spaces of `j : D(M) ⟶ G` lie in those of `D(π) ≫ j : D(M') ⟶ G`: `𝔤^β ⊆ 𝔤'^{π β}`. -/
lemma weightSubgroup_le_comp (β : M) : weightSubgroup j β ≤ weightSubgroup (diagMap R π ≫ j) (π β) := by
  intro X hX Z f t
  have h1 := hX Z f (t ≫ (diagMap R π).hom.hom)
  rw [toAlgHom_comp_diagMap, AlgHom.comp_apply, mapChar_single] at h1
  rw [← h1, Grp.comp_hom_hom, ← Category.assoc]

/-- The weight spaces of `D(π) ≫ j : D(M') ⟶ G`, for `G` affine of finite type over a noetherian ring: `𝔤'^{β'}` is the
span of the `𝔤^β` with `π β = β'`. -/
theorem weightSubgroup_comp_eq [IsNoetherianRing R] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [DecidableEq M]
    [DecidableEq M'] (β' : M') :
    weightSubgroup (diagMap R π ≫ j) β' = ⨆ (β) (_ : π β = β'), weightSubgroup j β :=
  eq_iSup_of_le (iSup_eq_top_of_isInternal (isInternal_weightSubgroup_and_finite j).1)
    (DirectSum.IsInternal.addSubgroup_iSupIndep (isInternal_weightSubgroup_and_finite (diagMap R π ≫ j)).1) π
    (weightSubgroup_le_comp j π) β'

/-- XIX 1.12, `Lie(Z_α) = 𝔤^{T_α} = 𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β`, in a general form. Let `G` be affine and of finite type over a
noetherian ring, `j : D(M) ⟶ G` a homomorphism, `π : M →* M'`, and `K` a subgroup of `G` whose points are those of the image of
`D(π) ≫ j : D(M') ⟶ G`. Then `X ∈ 𝔤` is in the Lie algebra of the centralizer of `K` (its point over the dual numbers centralizes
`K`) iff `X` lies in the span of the `𝔤^β` with `π β = 1`.

In 1.12, `M` is the group of characters of `T`, `M' = M / (ℚα ∩ M)`, and `K` is `T_α`. SGA takes a smooth connected group over an
algebraically closed field; here the ring is any noetherian ring, `G` is affine and of finite type, and `j`, `π` are any
homomorphisms. SGA cites II 5.2.2, but the statement it uses is II 5.2.3 (ii), as in 1.10.2 (5.2.2 is about invariants of
products). The proof is SGA's: `Lie(Centr(K))` is the weight space `𝔤'^1` (1.10.2), and `𝔤'^1` is the span of
the `𝔤^β` with `π β = 1`. -/
theorem mem_weightSubgroup_comp_one_iff [IsNoetherianRing R] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [DecidableEq M] [DecidableEq M'] (K : SubgroupSections G (base R))
    (hK : ∀ (Z : Over (Spec (.of R))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ (diagMap R π ≫ j).hom.hom = x)
    (X : GroupLie G) :
    X.val ∈ (ExposeXII.centralizerSections K).carrier (toBase (dual (structureRing (Spec (.of R))) (base R))) ↔
      X ∈ ⨆ (β) (_ : π β = 1), weightSubgroup j β := by
  rw [← mem_weightSubgroup_one_iff (diagMap R π ≫ j) K hK X, weightSubgroup_comp_eq]

end Weights

end SGA.SGA3.ExposeXIX
