/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieConstructions
import SGA.Foundations.GroupScheme.LieScheme

/-!
# Base change of the Lie algebra

Let `f : S' ⟶ S` be a morphism of schemes and `G` a group functor over `S`. Its base change to
`S'` is the restriction `(Over.map f).op ⋙ G` to schemes over `S'`.

* `LieBaseChange.dualIso`: for a scheme `T` over `S'`, the scheme of dual numbers over `T` is the
  same over `S'` and over `S` (SGA 3 II 2.1.2).
* `LieBaseChange.lieEquiv`: so `Lie(G_{S'}/S')(T) = Lie(G/S)(T)` (SGA 3 II 3.4, 3.4 bis). The
  identification is linear, and it respects the bracket (`LieBaseChange.lieEquiv_bracket`).

## References

* SGA 3, Exposé II, 2.1.2, 3.4, 3.4 bis.
-/

universe u

open CategoryTheory Limits Opposite
open scoped commutatorElement

namespace AlgebraicGeometry

open SquareZero

namespace LieBaseChange

variable {S S' : Scheme.{u}} (f : S' ⟶ S) (T T' : Over S')

/-- The functions on `T` are the same over `S'` and over `S`. -/
noncomputable def overRing : (structureRing S').obj (op T) ≃+*
    (structureRing S).obj (op ((Over.map f).obj T)) := RingEquiv.refl _

variable {T T'} in
lemma res_overRing (g : T' ⟶ T) (x : (structureRing S').obj (op T)) :
    res (structureRing S) ((Over.map f).map g) (overRing f T x) =
      overRing f T' (res (structureRing S') g x) := rfl

/-- The scheme of dual numbers over `T` is the same over `S'` and over `S`. -/
noncomputable def dualIso : (Over.map f).obj (dual (structureRing S') T) ≅
    dual (structureRing S) ((Over.map f).obj T) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.assoc _ _ _).symm)

/-- The double thickening of `T` is the same over `S'` and over `S`. -/
noncomputable def doubleIso : (Over.map f).obj (double (structureRing S') T) ≅
    double (structureRing S) ((Over.map f).obj T) :=
  (dualIso f (dual (structureRing S') T)) ≪≫
    { hom := dualMap (structureRing S) (dualIso f T).hom
      inv := dualMap (structureRing S) (dualIso f T).inv
      hom_inv_id := by rw [← dualMap_comp, Iso.hom_inv_id, dualMap_id]
      inv_hom_id := by rw [← dualMap_comp, Iso.inv_hom_id, dualMap_id] }

variable {T T'}

lemma dualIso_hom_ρ : (dualIso f T).hom ≫ ρ (structureRing S) ((Over.map f).obj T) _ =
    (Over.map f).map (ρ (structureRing S') T _) := by
  ext1
  exact Category.id_comp _

lemma res_dualIso_hom_t : res (structureRing S) (dualIso f T).hom
    (t (structureRing S) ((Over.map f).obj T)) = overRing f _ (t (structureRing S') T) := by
  have h : (dualIso f T).hom.left.appTop = 𝟙 Γ((dual (structureRing S') T).left, ⊤) :=
    Scheme.Hom.id_appTop
  exact congr($h (t (structureRing S') T))

/-- A map of dual numbers over `S'`, seen over `S`. -/
lemma map_toDual (g : T' ⟶ T) (x : (structureRing S').obj (op T')) (hx : x * x = 0)
    (hx' : overRing f T' x * overRing f T' x = 0) :
    (Over.map f).map (toDual (structureRing S') g x hx) ≫ (dualIso f T).hom =
      toDual (structureRing S) ((Over.map f).map g) (overRing f T' x) hx' := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, dualIso_hom_ρ, ← Functor.map_comp, toDual_ρ, toDual_ρ]
  · rw [res_comp, res_dualIso_hom_t, res_toDual_t, res_overRing, res_toDual_t]

lemma map_zero_dualIso : (Over.map f).map (zero (structureRing S') T _) ≫ (dualIso f T).hom =
    zero (structureRing S) ((Over.map f).obj T) _ := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, dualIso_hom_ρ, ← Functor.map_comp, zero_ρ, zero_ρ,
      CategoryTheory.Functor.map_id]
  · rw [res_comp, res_dualIso_hom_t, res_zero_t, res_overRing, res_zero_t, map_zero]

lemma map_dualMap_dualIso (g : T' ⟶ T) :
    (Over.map f).map (dualMap (structureRing S') g) ≫ (dualIso f T).hom =
      (dualIso f T').hom ≫ dualMap (structureRing S) ((Over.map f).map g) := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, dualIso_hom_ρ, dualMap_ρ, ← Functor.map_comp, dualMap_ρ,
      ← Category.assoc, dualIso_hom_ρ, Functor.map_comp]
  · rw [res_comp, res_comp, res_dualIso_hom_t, res_dualMap_t, res_dualIso_hom_t, res_overRing,
      res_dualMap_t]

lemma map_scale_dualIso (a : (structureRing S').obj (op T)) :
    (Over.map f).map (scale (structureRing S') a) ≫ (dualIso f T).hom =
      (dualIso f T).hom ≫ scale (structureRing S) (overRing f T a) := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, dualIso_hom_ρ, scale_ρ, ← Functor.map_comp, scale_ρ,
      dualIso_hom_ρ]
  · rw [res_comp, res_comp, res_dualIso_hom_t, res_scale_t, map_mul, res_dualIso_hom_t,
      ← res_comp, dualIso_hom_ρ, res_overRing, res_overRing, res_scale_t, map_mul]

variable (G : (Over S)ᵒᵖ ⥤ GrpCat.{u})

/-- The base change of a group functor along `f : S' ⟶ S`: its restriction to schemes over `S'`. -/
abbrev restrictGroup : (Over S')ᵒᵖ ⥤ GrpCat.{u} := (Over.map f).op ⋙ G

variable {f G}

lemma gres_restrictGroup {T T' : Over S'} (g : T' ⟶ T) (x : (restrictGroup f G).obj (op T)) :
    gres (restrictGroup f G) g x = gres G ((Over.map f).map g) x := rfl

variable (f G T) in
/-- `Lie(G_{S'}/S')(T) = Lie(G/S)(T)` (SGA 3 II 3.4). -/
noncomputable def lieEquiv : Lie (structureRing S') (restrictGroup f G) T
      ((structureRing S').obj (op T)) ≃+
    Lie (structureRing S) G ((Over.map f).obj T)
      ((structureRing S).obj (op ((Over.map f).obj T))) where
  toFun x := Lie.mk (gres G (dualIso f T).inv x.val) (by
    rw [← gres_comp, ← map_zero_dualIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact x.res_zero_val)
  invFun y := Lie.mk (G := restrictGroup f G) (gres G (dualIso f T).hom y.val) (by
    rw [gres_restrictGroup, ← gres_comp, map_zero_dualIso, y.res_zero_val])
  left_inv x := Lie.ext (by
    change gres G (dualIso f T).hom (gres G (dualIso f T).inv x.val) = x.val
    rw [← gres_comp, Iso.hom_inv_id, gres_id])
  right_inv y := Lie.ext (by
    change gres G (dualIso f T).inv (gres G (dualIso f T).hom y.val) = y.val
    rw [← gres_comp, Iso.inv_hom_id, gres_id])
  map_add' x y := Lie.ext (map_mul (gres G (dualIso f T).inv) x.val y.val)

lemma val_lieEquiv (x : Lie (structureRing S') (restrictGroup f G) T
      ((structureRing S').obj (op T))) :
    (lieEquiv f T G x).val = gres G (dualIso f T).inv x.val := rfl

lemma gres_val_lieEquiv (x : Lie (structureRing S') (restrictGroup f G) T
      ((structureRing S').obj (op T))) :
    gres G (dualIso f T).hom (lieEquiv f T G x).val = x.val := by
  rw [val_lieEquiv, ← gres_comp, Iso.hom_inv_id]
  exact gres_id G _

variable [ConditionE (structureRing S) (G ⋙ forget GrpCat)]
  [ConditionE (structureRing S') (restrictGroup f G ⋙ forget GrpCat)]

/-- The identification is linear (SGA 3 II 3.4 bis). -/
lemma lieEquiv_smul (a : (structureRing S').obj (op T))
    (x : Lie (structureRing S') (restrictGroup f G) T ((structureRing S').obj (op T))) :
    lieEquiv f T G (a • x) = overRing f T a • lieEquiv f T G x := by
  refine Lie.ext ?_
  rw [val_lieEquiv, Lie.val_smul, Lie.val_smul, val_lieEquiv, gres_restrictGroup, ← gres_comp,
    ← gres_comp]
  congr 2

variable [IsDualSplit (structureRing S) (lieModule (structureRing S) G)]
  [IsDualSplit (structureRing S') (lieModule (structureRing S') (restrictGroup f G))]

/-- The identification respects the bracket. -/
theorem lieEquiv_bracket (x y : Lie (structureRing S') (restrictGroup f G) T
      ((structureRing S').obj (op T))) :
    lieEquiv f T G ⁅x, y⁆ = ⁅lieEquiv f T G x, lieEquiv f T G y⁆ := by
  -- both sides are computed by the same commutator in `G(I(I(T)))`
  refine Lie.eq_of_gres_τ ?_
  let κ := (doubleIso f T).hom
  have hκ : Function.Injective (gres G κ) := Function.LeftInverse.injective
    (g := gres G (doubleIso f T).inv) fun z ↦ by
      rw [← gres_comp, Iso.inv_hom_id, gres_id]
  -- the components of the comparison
  have c₂ : κ ≫ pr₂ (structureRing S) ((Over.map f).obj T) =
      (Over.map f).map (pr₂ (structureRing S') T) ≫ (dualIso f T).hom := by
    rw [pr₂, pr₂, map_dualMap_dualIso]
    change ((dualIso f (dual (structureRing S') T)).hom ≫
      dualMap (structureRing S) (dualIso f T).hom) ≫ _ = _
    rw [Category.assoc, ← dualMap_comp, dualIso_hom_ρ]
  have c₁ : κ ≫ pr₁ (structureRing S) ((Over.map f).obj T) =
      (Over.map f).map (pr₁ (structureRing S') T) ≫ (dualIso f T).hom := by
    change ((dualIso f (dual (structureRing S') T)).hom ≫
      dualMap (structureRing S) (dualIso f T).hom) ≫ _ = _
    rw [Category.assoc, dualMap_ρ, ← Category.assoc, dualIso_hom_ρ]
  have cτ : κ ≫ τ (structureRing S) ((Over.map f).obj T) =
      (Over.map f).map (τ (structureRing S') T) ≫ (dualIso f T).hom := by
    refine dual_hom_ext ?_ ?_
    · rw [Category.assoc, τ_ρ, Category.assoc, dualIso_hom_ρ, ← Functor.map_comp, τ_ρ, dproj,
        dproj, ← Category.assoc, c₁, Category.assoc, dualIso_hom_ρ, Functor.map_comp]
    · have h₁ : res (structureRing S) κ (s₁ _ ((Over.map f).obj T)) =
          overRing f _ (s₁ (structureRing S') T) := by
        rw [← res_pr₁_t, ← res_comp, c₁, res_comp, res_dualIso_hom_t, res_overRing, res_pr₁_t]
      have h₂ : res (structureRing S) κ (s₂ _ ((Over.map f).obj T)) =
          overRing f _ (s₂ (structureRing S') T) := by
        rw [← res_pr₂_t, ← res_comp, c₂, res_comp, res_dualIso_hom_t, res_overRing, res_pr₂_t]
      rw [res_comp, res_τ_t, map_mul, h₁, h₂, res_comp, res_dualIso_hom_t, res_overRing, res_τ_t,
        map_mul]
  refine hκ ?_
  have e₁ := gres_val_lieEquiv (f := f) (G := G) x
  have e₂ := gres_val_lieEquiv (f := f) (G := G) y
  have e₃ := gres_val_lieEquiv (f := f) (G := G) ⁅x, y⁆
  have hc := Lie.commutator_eq x y
  rw [← Lie.commutator_eq, map_commutatorElement, ← gres_comp, ← gres_comp, ← gres_comp, c₁, c₂, cτ,
    gres_comp, gres_comp, gres_comp, e₁, e₂, e₃]
  exact hc.symm

end LieBaseChange

end AlgebraicGeometry
