/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieBaseChange


/-!
# SGA 3, Exposé II, 3.4: tangent vectors of any functor commute with base change

`LieBaseChange.lieEquiv` gives 3.4 for `Lie` of group functors. Here `X` is any functor over `S`,
`X_{S'} = X ∘ Over.map f` its restriction to schemes over `S'`, and `M = 𝒪_T`.

* `tangentAtBaseChangeEquiv`: **3.4** (second isomorphism, for `M = 𝒪`): the tangent vectors of
  `X_{S'}` at `x` over `T` are those of `X` at `x` over `T` seen over `S`.

SGA allows any `𝓜`; here only `𝓜 = 𝒪` (the dual numbers, `LieBaseChange.dualIso`).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry SquareZero

namespace SGA.SGA3.ExposeII

variable {S S' : Scheme.{u}} (f : S' ⟶ S) (X : (Over S)ᵒᵖ ⥤ Type u) (T : Over S')
  (x : X.obj (op ((Over.map f).obj T)))

/-- **II 3.4** for any functor `X` over `S`, with `M = 𝒪_T`: the tangent vectors of
`X_{S'} = X ∘ (Over.map f)` at `x` over a scheme `T` over `S'` are the tangent vectors of `X` at
`x` over `T` seen over `S` (the dual numbers over `T` are the same over `S'` and over `S`,
`LieBaseChange.dualIso`). -/
noncomputable def tangentAtBaseChangeEquiv :
    TangentAt (structureRing S') ((Over.map f).op ⋙ X) (T := T) x ((structureRing S').obj (op T)) ≃
      TangentAt (structureRing S) X (T := (Over.map f).obj T) x
        ((structureRing S).obj (op ((Over.map f).obj T))) where
  toFun v := ⟨X.map (LieBaseChange.dualIso f T).inv.op v.1, by
    rw [← X.map_comp_apply, ← op_comp, ← LieBaseChange.map_zero_dualIso,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact v.2⟩
  invFun w := ⟨X.map (LieBaseChange.dualIso f T).hom.op w.1, by
    change X.map ((Over.map f).map (zero (structureRing S') T _)).op
      (X.map (LieBaseChange.dualIso f T).hom.op w.1) = x
    rw [← X.map_comp_apply, ← op_comp, LieBaseChange.map_zero_dualIso]
    exact w.2⟩
  left_inv v := Subtype.ext (by
    change X.map (LieBaseChange.dualIso f T).hom.op (X.map (LieBaseChange.dualIso f T).inv.op v.1)
      = v.1
    rw [← X.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
      X.map_id_apply])
  right_inv w := Subtype.ext (by
    change X.map (LieBaseChange.dualIso f T).inv.op (X.map (LieBaseChange.dualIso f T).hom.op w.1)
      = w.1
    rw [← X.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
      X.map_id_apply])

end SGA.SGA3.ExposeII
