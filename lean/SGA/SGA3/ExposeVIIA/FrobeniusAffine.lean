/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.FrobeniusIterates

/-!
# SGA 3, Exposé VII_A, 4.1.4 c): the Frobenius of an affine scheme

Let `R` be a ring of characteristic `p`, `π` its `p`-th power map, and `X = Spec A` for an
`R`-algebra `φ : R ⟶ A` of characteristic `p`.

* `absoluteFrobenius_spec`: the absolute Frobenius of `Spec R` is `Spec π`.
* `exists_frobeniusTwist_spec_iso`: **4.1.4 c)**, `X^{(p)} = Spec (A ⊗_{R,π} R)` (the pushout of
  `φ` and `π`), and `Fr : X ⟶ X^{(p)}` is `Spec` of `a ⊗ x ↦ a^p φ(x)`.

The pushout of rings avoids a second `R`-algebra structure on `R`. Missing: quasi-coherent
algebras over a scheme that is not affine, and `V(𝓔)^{(p)} ≅ V(𝓔^{(p)})`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.Frobenius

namespace SGA.SGA3.ExposeVIIA

variable (p : ℕ) [Fact p.Prime]

/-- The absolute Frobenius of `Spec R` is `Spec` of the `p`-th power map of `R`. -/
lemma absoluteFrobenius_spec (R : CommRingCat.{u}) [CharP R p]
    (hS : IsInCharacteristic (Spec R) p) :
    absoluteFrobenius (Spec R) p hS = Spec.map (CommRingCat.ofHom (frobenius R p)) := by
  refine ext_of_isAffine ?_
  ext x
  have h1 : (absoluteFrobenius (Spec R) p hS).appTop.hom x = x ^ p :=
    absoluteFrobenius_app_apply (Spec R) p hS ⊤ x
  have h2 := congrArg (fun φ : Γ(Spec R, ⊤) ⟶ R ↦ (Scheme.ΓSpecIso R).inv.hom (φ.hom x))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (frobenius R p)))
  change (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom
      ((Spec.map (CommRingCat.ofHom (frobenius R p))).appTop.hom x)) =
    (Scheme.ΓSpecIso R).inv.hom (frobenius R p ((Scheme.ΓSpecIso R).hom.hom x)) at h2
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply, frobenius_def, map_pow,
    ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at h2
  rw [h1, h2]

variable {R A : CommRingCat.{u}} [CharP R p] [CharP A p] (φ : R ⟶ A)

/-- The `p`-th power maps commute with ring homomorphisms. -/
lemma comp_frobenius_eq : φ ≫ CommRingCat.ofHom (frobenius A p) =
    CommRingCat.ofHom (frobenius R p) ≫ φ := by
  ext x
  simp [frobenius_def, map_pow]

/-- **VII_A 4.1.4 c)** for `X = Spec A` over `S = Spec R`: the Frobenius twist `X^{(p)}` is
`Spec (A ⊗_{R,π} R)`, written as the pushout of `φ : R ⟶ A` and the `p`-th power map `π` of `R`,
and `Fr : X ⟶ X^{(p)}` is `Spec` of the map `a ⊗ x ↦ a^p φ(x)`. -/
theorem exists_frobeniusTwist_spec_iso (hS : IsInCharacteristic (Spec R) p) :
    ∃ e : ((frobeniusTwist (Spec R) p hS).obj (Over.mk (Spec.map φ))).left ≅
        Spec (pushout φ (CommRingCat.ofHom (frobenius R p))),
      (relativeFrobenius (Spec R) p hS (Over.mk (Spec.map φ))).left ≫ e.hom =
        Spec.map (pushout.desc (CommRingCat.ofHom (frobenius A p)) φ
          (comp_frobenius_eq p φ)) := by
  have hF := absoluteFrobenius_spec p R hS
  have hpb := isPullback_SpecMap_pushout φ (CommRingCat.ofHom (frobenius R p))
  let e : pullback (Spec.map φ) (absoluteFrobenius (Spec R) p hS) ≅
      Spec (pushout φ (CommRingCat.ofHom (frobenius R p))) :=
    pullback.congrHom rfl hF ≪≫ hpb.isoPullback.symm
  have hSA : IsInCharacteristic (Spec A) p := isInCharacteristic_of_hom (Spec.map φ) p hS
  have hFA := absoluteFrobenius_spec p A hSA
  have h1 := relativeFrobenius_fst (Spec R) p hS (Over.mk (Spec.map φ))
  have h2 := relativeFrobenius_snd (Spec R) p hS (Over.mk (Spec.map φ))
  have he1 : e.hom ≫ Spec.map (pushout.inl φ (CommRingCat.ofHom (frobenius R p))) =
      pullback.fst (Spec.map φ) (absoluteFrobenius (Spec R) p hS) := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hpb.isoPullback_inv_fst]
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have he2 : e.hom ≫ Spec.map (pushout.inr φ (CommRingCat.ofHom (frobenius R p))) =
      pullback.snd (Spec.map φ) (absoluteFrobenius (Spec R) p hS) := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hpb.isoPullback_inv_snd]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine ⟨e, hpb.hom_ext ?_ ?_⟩
  · rw [← Spec.map_comp, pushout.inl_desc, ← hFA, Category.assoc, he1]
    exact h1
  · rw [← Spec.map_comp, pushout.inr_desc, Category.assoc, he2]
    exact h2

end SGA.SGA3.ExposeVIIA
