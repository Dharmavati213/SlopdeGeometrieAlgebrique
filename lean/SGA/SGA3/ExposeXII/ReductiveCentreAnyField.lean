/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIII.ClosedSubgroups
import SGA.SGA3.ExposeXII.ReductiveCentre
import SGA.SGA3.ExposeXII.SubgroupTransfer
import SGA.SGA3.ExposeXVII.CommutativeGroups

/-!
# SGA 3, Exposé XII, 4.4: every affine algebraic group over a field has a reductive centre

* `exists_isReductiveCentre_of_field`: 4.4, as in SGA: `G` is affine of finite type over any field. It need not be smooth or connected.

The reductive centre is the largest subgroup of multiplicative type of the centre (XVII 7.2.1). SGA's proof in XII uses XVII 7.1.1, which says that commutative extensions of
groups of multiplicative type are of multiplicative type. This is not needed.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {k : Type u} [Field k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- XII 4.4: an affine group scheme of finite type over a field has a reductive centre. (As in SGA.) -/
theorem exists_isReductiveCentre_of_field : ∃ Z : SubgroupSections G (Over.mk (𝟙 (Spec (.of k)))), IsReductiveCentre Z := by
  obtain ⟨Z, c, _, _, hc, hcr⟩ := exists_closed_center_of_field G.X
  have hmem {T : Over (Spec (.of k))} (g : T ⟶ G.X) : (∃ l : T ⟶ Z, l ≫ c = g) ↔ ∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ G.X), Commute (t ≫ g) x := by
    have h1 : g ∈ (rangeFunctor c).obj (op T) ↔ g ∈ (SubgroupFunctor.center (yonedaGrpObj G.X)).obj (op T) := by rw [hcr]
    rw [← mem_rangeFunctor_iff, h1]
    refine (SubgroupFunctor.mem_center_obj (G := yonedaGrpObj G.X) (U := op T) g).trans ?_
    exact ⟨fun h T' t x ↦ h (V := op T') t.op x, fun h V f x ↦ h f.unop x⟩
  let Zg : Grp (Over (Spec (.of k))) := Grp.mk Z
  let cg : Zg ⟶ G := Grp.ofHom (A := Z) (B := G.X) c
  have hcm : Mono c := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono c.left))
  have haZ : IsAffineHom Zg.X.hom := by
    change IsAffineHom Z.hom
    rw [← Over.w c]
    infer_instance
  have hfZ : LocallyOfFiniteType Zg.X.hom := by
    change LocallyOfFiniteType Z.hom
    rw [← Over.w c]
    infer_instance
  have hcommZ : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ Zg.X), x * y = y * x := fun T x y ↦ by
    have h1 := (hmem (x ≫ c)).mp ⟨x, rfl⟩ (𝟙 T) (y ≫ c)
    rw [Category.id_comp] at h1
    rw [← cancel_mono c, MonObj.mul_comp, MonObj.mul_comp]
    exact h1.eq
  obtain ⟨M, -, i, -, hicl, hM, hMft, -, -, -, -, -, -, -, huniv⟩ := ExposeXVII.exists_largest_multiplicative_subgroup (G := Zg) hcommZ
  have him : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  let j : M ⟶ G := i ≫ cg
  have hjm : Mono j.hom.hom := inferInstanceAs (Mono (i.hom.hom ≫ c))
  have hcgm : Mono cg.hom.hom := hcm
  let T₀ : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  let φ := constSections j T₀
  have hφ : IsMonoSections φ := fun Z' f x y hxy ↦ (cancel_mono j.hom.hom).mp hxy
  refine ⟨imageSections φ, isMultSubgroup_imageSections hM hφ, ?_, ?_⟩
  · rintro Z' f x _ ⟨y, rfl⟩
    have h1 := (hmem ((y ≫ i.hom.hom) ≫ c)).mp ⟨_, rfl⟩ (𝟙 Z') x
    rw [Category.id_comp] at h1
    have h2 : φ.app f y = (y ≫ i.hom.hom) ≫ c := (Category.assoc y i.hom.hom c).symm
    rw [h2]
    exact h1.symm
  · rintro T' g _ ⟨H, h, hH, hHft, -, rfl⟩ hcent Z' f x hx
    -- `h` factors through the centre
    obtain ⟨h', hh'⟩ := ExposeXVII.exists_factor_baseChange T'.hom cg h (by
      refine (hmem _).mpr fun W t w ↦ ?_
      have h1 := pointsMulEquiv_mem_image h (𝟙 H.X)
      rw [Category.id_comp] at h1
      have h2 := (SubgroupSections.image h).comp_mem _ t _ h1
      exact (hcent _ w _ h2).symm)
    obtain ⟨v, hv⟩ := huniv T'.hom H h' hH
    obtain ⟨y, hy⟩ := hx
    -- the point of `M`
    refine ⟨(leftPoints M f).symm (y ≫ v.hom.hom), (leftPoints G f).injective ?_⟩
    have h3 : (y ≫ v.hom.hom) ≫ ((GroupScheme.baseChange T'.hom).map j).hom.hom = y ≫ h.hom.hom := by
      rw [← hh', ← hv]
      simp only [Category.assoc, j, Functor.map_comp]
      rfl
    have h4 := leftPoints_comp_map j f ((leftPoints M f).symm (y ≫ v.hom.hom))
    refine (h4.symm.trans ?_).trans (h3.trans hy)
    exact congrArg (· ≫ ((GroupScheme.baseChange T'.hom).map j).hom.hom) (MulEquiv.apply_symm_apply (leftPoints M f) (y ≫ v.hom.hom))

end SGA.SGA3.ExposeXII
