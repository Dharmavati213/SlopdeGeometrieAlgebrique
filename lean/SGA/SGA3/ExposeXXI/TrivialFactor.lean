/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SemisimpleProducts

/-!
# SGA 3, Exposé XXI, 6.5.10: `ad(𝓡) × 𝓡₀ → 𝓡 → sc(𝓡) × 𝓡₀`

* `prodHom`: the product of two morphisms of root data; `IsIsogeny.prodHom`.
* `IsIsogeny.comp`: a composite of isogenies is an isogeny.
* `isIsogeny_adCoradHom`, `isIsogeny_toScRad` (6.5.10): isogenies `ad(𝓡) × corad(𝓡) → 𝓡` and
  `𝓡 → sc(𝓡) × rad(𝓡)`, with `rad(𝓡) = corad(𝓡^*)^*`. Both `corad(𝓡)` and `rad(𝓡)` are trivial data of
  rank `rgred(𝓡) - rgss(𝓡)` (`finrank_coradical`, 6.3.6); SGA calls such a datum "the" trivial datum
  `𝓡₀` of that rank.
* `subsingleton_nGroup_of_prodDatum` (6.5.9, (v) ⇒ (i)); `toDerRad`, `subsingleton_nGroup_iff_bijective_toDerRad`
  (6.5.9, (i) ⇔ (iv)).
-/

open Set

namespace SGA.SGA3.ExposeXXI

section ProdHom

variable {ι₁ ι₂ κ₁ κ₂ M₁ N₁ M₂ N₂ A₁ B₁ A₂ B₂ : Type*}
  [AddCommGroup M₁] [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup A₂] [AddCommGroup B₂]
  {P₁ : RootDatum ι₁ M₁ N₁} {P₂ : RootDatum ι₂ M₂ N₂} {Q₁ : RootDatum κ₁ A₁ B₁}
  {Q₂ : RootDatum κ₂ A₂ B₂}

/-- XXI.6.4: the product of two morphisms of root data. -/
def prodHom (f : RootPairing.Hom P₁ P₂) (g : RootPairing.Hom Q₁ Q₂) :
    RootPairing.Hom (prodDatum P₁ Q₁) (prodDatum P₂ Q₂) where
  weightMap := f.weightMap.prodMap g.weightMap
  coweightMap := f.coweightMap.prodMap g.coweightMap
  indexEquiv := Equiv.sumCongr f.indexEquiv g.indexEquiv
  weight_coweight_transpose := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun x ↦ ?_
    change P₂.toLinearMap (f.weightMap x.1) u.1 + Q₂.toLinearMap (g.weightMap x.2) u.2 =
      P₁.toLinearMap x.1 (f.coweightMap u.1) + Q₁.toLinearMap x.2 (g.coweightMap u.2)
    rw [hom_transpose, hom_transpose]
  root_weightMap := by
    ext (i | i) : 1
    · change (f.weightMap (P₁.root i), g.weightMap 0) = (P₂.root (f.indexEquiv i), 0)
      rw [RootPairing.Hom.root_weightMap_apply, map_zero]
    · change (f.weightMap 0, g.weightMap (Q₁.root i)) = (0, Q₂.root (g.indexEquiv i))
      rw [RootPairing.Hom.root_weightMap_apply, map_zero]
  coroot_coweightMap := by
    ext (i | i) : 1
    · change (f.coweightMap (P₂.coroot i), g.coweightMap 0) = (P₁.coroot (f.indexEquiv.symm i), 0)
      rw [map_zero]
      congr 1
      simpa using congr_fun f.coroot_coweightMap i
    · change (f.coweightMap 0, g.coweightMap (Q₂.coroot i)) = (0, Q₁.coroot (g.indexEquiv.symm i))
      rw [map_zero]
      congr 1
      simpa using congr_fun g.coroot_coweightMap i

lemma prodHom_weightMap (f : RootPairing.Hom P₁ P₂) (g : RootPairing.Hom Q₁ Q₂) :
    (prodHom f g).weightMap = f.weightMap.prodMap g.weightMap := rfl

/-- The product of two isogenies is an isogeny. -/
theorem IsIsogeny.prodHom [Module.Finite ℤ M₂] [Module.Finite ℤ A₂] {f : RootPairing.Hom P₁ P₂}
    {g : RootPairing.Hom Q₁ Q₂} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    IsIsogeny (SGA.SGA3.ExposeXXI.prodHom f g) := by
  refine ⟨fun x y h ↦ ?_, ?_⟩
  · rw [prodHom_weightMap, LinearMap.prodMap_apply, LinearMap.prodMap_apply, Prod.mk.injEq] at h
    exact Prod.ext (hf.injective h.1) (hg.injective h.2)
  · obtain ⟨m, hm, hmf⟩ := (finite_quotient_iff _).mp hf.finite
    obtain ⟨n, hn, hng⟩ := (finite_quotient_iff _).mp hg.finite
    refine (finite_quotient_iff _).mpr ⟨m * n, mul_ne_zero hm hn, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := hmf x.1
    obtain ⟨z, hz⟩ := hng x.2
    refine ⟨(n • y, m • z), ?_⟩
    rw [prodHom_weightMap, LinearMap.prodMap_apply, map_smul, map_smul, hy, hz, smul_smul,
      smul_smul, mul_comm n m, Prod.smul_mk]

end ProdHom

section Comp

variable {ι₁ ι₂ ι₃ M₁ N₁ M₂ N₂ M₃ N₃ : Type*}
  [AddCommGroup M₁] [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂]
  [AddCommGroup M₃] [AddCommGroup N₃]
  {P₁ : RootDatum ι₁ M₁ N₁} {P₂ : RootDatum ι₂ M₂ N₂} {P₃ : RootDatum ι₃ M₃ N₃}

/-- A composite of isogenies is an isogeny. -/
theorem IsIsogeny.comp [Module.Finite ℤ M₂] [Module.Finite ℤ M₃] {g : RootPairing.Hom P₂ P₃}
    {f : RootPairing.Hom P₁ P₂} (hg : IsIsogeny g) (hf : IsIsogeny f) : IsIsogeny (g.comp f) := by
  refine ⟨hg.injective.comp hf.injective, ?_⟩
  obtain ⟨m, hm, hmf⟩ := (finite_quotient_iff _).mp hf.finite
  obtain ⟨n, hn, hng⟩ := (finite_quotient_iff _).mp hg.finite
  refine (finite_quotient_iff _).mpr ⟨m * n, mul_ne_zero hm hn, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hng x
  obtain ⟨z, hz⟩ := hmf y
  refine ⟨z, ?_⟩
  change g.weightMap (f.weightMap z) = (m * n) • x
  rw [hz, map_smul, hy, smul_smul]

end Comp

section TrivialFactor

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- The identity is an isogeny. -/
lemma isIsogeny_id {ι₁ M₁ N₁ : Type*} [AddCommGroup M₁] [AddCommGroup N₁] (Q : RootDatum ι₁ M₁ N₁) :
    IsIsogeny (RootPairing.Hom.id Q) := by
  refine ⟨Function.injective_id, ?_⟩
  have : LinearMap.range (RootPairing.Hom.id Q).weightMap = ⊤ := LinearMap.range_eq_top.mpr
    Function.surjective_id
  rw [this]
  infer_instance

variable (P) in
/-- XXI.6.5.10: the morphism `ad(𝓡) × corad(𝓡) → 𝓡`, through `ss(𝓡) × corad(𝓡)`. -/
noncomputable def adCoradHom : RootPairing.Hom (prodDatum (ad P) (corad P)) P :=
  (ssCoradHom P).comp (prodHom (adToSs P) (RootPairing.Hom.id (corad P)))

/-- **XXI.6.5.10**: `ad(𝓡) × corad(𝓡) → 𝓡` is an isogeny; `corad(𝓡)` is a trivial datum of rank
`rgred(𝓡) - rgss(𝓡)`. -/
theorem isIsogeny_adCoradHom : IsIsogeny (adCoradHom P) :=
  isIsogeny_ssCoradHom.comp
    (isIsogeny_adToSs_ssToDer_derToSc.1.prodHom (isIsogeny_id (corad P)))

variable (P) in
/-- XXI.6.3.3: the radical `rad(𝓡) = corad(𝓡^*)^*`. -/
noncomputable abbrev rad := (corad P.flip).flip

variable (P) in
/-- XXI.6.5.10: the morphism `𝓡 → sc(𝓡) × rad(𝓡)`, transposed of `ad(𝓡^*) × corad(𝓡^*) → 𝓡^*`. -/
noncomputable def toScRad : RootPairing.Hom P (prodDatum (sc P) (rad P)) :=
  homFlip (adCoradHom P.flip)

/-- **XXI.6.5.10**: `𝓡 → sc(𝓡) × rad(𝓡)` is an isogeny; `rad(𝓡)` is a trivial datum of rank
`rgred(𝓡) - rgss(𝓡)`. -/
theorem isIsogeny_toScRad : IsIsogeny (toScRad P) :=
  isIsogeny_flip _ (isIsogeny_adCoradHom (P := P.flip))

end TrivialFactor

section ProductCriterion

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

/-- **XXI.6.5.9**, (v) ⇒ (i): if `𝓡` is isomorphic (by a morphism bijective on `M`) to the product of
a semisimple datum and a trivial datum, then `N(𝓡) = 0`. With
`nonempty_equiv_prodDatum_of_subsingleton_nGroup` this gives (i) ⇔ (v). -/
theorem subsingleton_nGroup_of_prodDatum {ι₁ ι₂ M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂] {S : RootDatum ι₁ M₁ N₁}
    {T : RootDatum ι₂ M₂ N₂} [IsEmpty ι₂] (hS : IsSemisimple S)
    (f : RootPairing.Hom (prodDatum S T) P) (hf : Function.Bijective f.weightMap) :
    Subsingleton (nGroup P) := by
  rw [Submodule.Quotient.subsingleton_iff]
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := hf.2 x
  have hab : ((a, b) : M₁ × M₂) = (a, 0) + (0, b) := by simp
  rw [hab, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · -- the image of `M_S` is in `V(R) ∩ M`
    obtain ⟨n, hn, hna⟩ := hS
    refine ⟨n, hn, ?_⟩
    rw [← map_zsmul, ← map_rootSpan f]
    refine Submodule.mem_map_of_mem ?_
    rw [rootSpan_prodDatum]
    exact ⟨by simpa using hna a, by simp⟩
  · -- the image of `M_T` is orthogonal to the coroots
    refine mem_coradical.mpr fun j ↦ ?_
    rw [hom_transpose]
    have hc := RootPairing.Hom.coroot_coweightMap_apply (prodDatum S T) P j f
    rw [hc]
    rcases h : f.indexEquiv.symm j with i | i
    · change S.toLinearMap 0 (S.coroot i) + T.toLinearMap b 0 = 0
      rw [map_zero, map_zero, LinearMap.zero_apply, add_zero]
    · exact isEmptyElim i

end ProductCriterion

section H2

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

variable (P) in
/-- XXI.6.5.7: the morphism `h₂ : 𝓡 → dér(𝓡) × rad(𝓡)`, transposed of
`h₁ : ss(𝓡^*) × corad(𝓡^*) → 𝓡^*`. -/
noncomputable def toDerRad : RootPairing.Hom P (prodDatum (der P) (rad P)) :=
  homFlip (ssCoradHom P.flip)

/-- **XXI.6.5.9**, (i) ⇔ (iv): `N(𝓡) = 0` if and only if `h₂ : 𝓡 → dér(𝓡) × rad(𝓡)` is an
isomorphism. The proof goes through (v) for `𝓡` and for `𝓡^*`. -/
theorem subsingleton_nGroup_iff_bijective_toDerRad :
    Subsingleton (nGroup P) ↔ Function.Bijective (toDerRad P).weightMap := by
  constructor
  · intro h
    let e := equivOfBijective (ssCoradHom P) (subsingleton_nGroup_iff_bijective_ssCoradHom.mp h)
    have h' : Subsingleton (nGroup P.flip) :=
      subsingleton_nGroup_of_prodDatum (S := (ss P).flip) (T := (corad P).flip)
        (isSemisimple_ss (P := P)).flip (homFlip e.symm.toHom) e.symm.bijective_coweightMap
    exact coweightMap_bijective _ (subsingleton_nGroup_iff_bijective_ssCoradHom.mp h')
  · intro h
    let e := equivOfBijective (toDerRad P) h
    exact subsingleton_nGroup_of_prodDatum (S := der P) (T := rad P) isSemisimple_der e.symm.toHom
      e.symm.bijective_weightMap

end H2

end SGA.SGA3.ExposeXXI
