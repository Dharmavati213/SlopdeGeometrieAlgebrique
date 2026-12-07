/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topos.ExtraordinaryCech
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage

/-!
# The sheaf `w_! w^* F`, for `w` étale, as a sheafification

Let `w : Z → Y` be étale and `F` a sheaf of modules on `Y`. Then `w_! w^* F` is the sheaf associated to the
presheaf `V ↦ ∐_{V → Z} F(V)` (`sheafifyEtaleCopowerIso`), and its counit `w_! w^* F → F` is the sum of the
identities (`sheafifyEtaleCopowerIso_hom_counit`). This is used for SGA 4 XVII 6.2.9.

The proof: both have the same maps to a sheaf `G`, namely the maps `w^* F → w^* G`.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
open AlgebraicGeometry.Scheme.Etale

namespace SGA.SGA4.ExposeXVII

variable {Z Y : Scheme.{u}} (w : Z ⟶ Y) [Etale w]

/-- The presheaf on the étale site of `Y` represented by an étale `Y`-scheme `Z`. -/
noncomputable abbrev etalePresheaf : Y.Etaleᵒᵖ ⥤ Type u :=
  yoneda.obj ((smallEtaleCompose w).obj (etaleSiteTerminal Z))

variable {A : Type*} [Category* A]

private theorem square_aux {C : Type*} [Category* C] (F G : Cᵒᵖ ⥤ A) {V W : Cᵒᵖ} (f : V ⟶ W) {P Q : C}
    (e : P ≅ V.unop) (e' : Q ≅ W.unop) (k : Q ⟶ P) (hk : k ≫ e.hom = e'.hom ≫ f.unop)
    (hk' : e'.inv ≫ k = f.unop ≫ e.inv) (a : F.obj (op P) ⟶ G.obj (op P)) (b : F.obj (op Q) ⟶ G.obj (op Q))
    (h : F.map k.op ≫ b = a ≫ G.map k.op) :
    F.map f ≫ F.map e'.hom.op ≫ b ≫ G.map e'.inv.op = (F.map e.hom.op ≫ a ≫ G.map e.inv.op) ≫ G.map f := by
  have h1 : F.map f ≫ F.map e'.hom.op = F.map e.hom.op ≫ F.map k.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, hk, op_comp, Quiver.Hom.op_unop]
  have h2 : G.map k.op ≫ G.map e'.inv.op = G.map e.inv.op ≫ G.map f := by
    rw [← G.map_comp, ← op_comp, hk', op_comp, G.map_comp, Quiver.Hom.op_unop]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, Category.assoc, reassoc_of% h, h2]

/-- Let `w : Z → Y` be étale. Maps of presheaves `F|_Z → G|_Z` are the same as compatible families of maps
`F(V) → G(V)`, one for each `Y`-map `V → Z`. -/
noncomputable def restrictionHomEquiv (F G : Y.Etaleᵒᵖ ⥤ A) :
    { φ : ∀ V, (etalePresheaf w).obj V → (F.obj V ⟶ G.obj V) //
      ∀ {V W} (f : V ⟶ W) (t : (etalePresheaf w).obj V),
        F.map f ≫ φ W ((etalePresheaf w).map f t) = φ V t ≫ G.map f } ≃
      ((smallEtaleCompose w).op ⋙ F ⟶ (smallEtaleCompose w).op ⋙ G) where
  toFun φ :=
    { app := fun U => φ.1 (op ((smallEtaleCompose w).obj U.unop))
        ((smallEtaleCompose w).map ((etaleSiteTerminalIsTerminal Z).from U.unop))
      naturality := fun U U' g => by
        refine Eq.trans ?_ (φ.2 ((smallEtaleCompose w).map g.unop).op _)
        refine congrArg (fun t => F.map ((smallEtaleCompose w).map g.unop).op ≫ φ.1 _ t) ?_
        refine Eq.trans ?_ ((smallEtaleCompose w).map_comp _ _)
        exact congrArg _ ((etaleSiteTerminalIsTerminal Z).hom_ext _ _) }
  invFun ψ := ⟨fun V t => F.map (composeDescendIso w (V := etaleSiteTerminal Z) t).hom.op ≫
      ψ.app (op (composeDescend w (V := etaleSiteTerminal Z) t)) ≫
        G.map (composeDescendIso w (V := etaleSiteTerminal Z) t).inv.op, fun {V W} f t => by
    -- `f` is a map of étale `Z`-schemes
    let t' : (etalePresheaf w).obj W := (etalePresheaf w).map f t
    let k : composeDescend w (V := etaleSiteTerminal Z) t' ⟶ composeDescend w (V := etaleSiteTerminal Z) t :=
      MorphismProperty.Over.homMk f.unop.left (Category.assoc f.unop.left _ _).symm
    have hk : (smallEtaleCompose w).map k ≫ (composeDescendIso w (V := etaleSiteTerminal Z) t).hom =
        (composeDescendIso w (V := etaleSiteTerminal Z) t').hom ≫ f.unop := by
      refine MorphismProperty.Over.Hom.ext ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    have hk' : (composeDescendIso w (V := etaleSiteTerminal Z) t').inv ≫ (smallEtaleCompose w).map k =
        f.unop ≫ (composeDescendIso w (V := etaleSiteTerminal Z) t).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hψ := ψ.naturality k.op
    exact square_aux F G f _ _ _ hk hk' _ _ hψ⟩
  left_inv φ := by
    refine Subtype.ext (funext fun V => funext fun t => ?_)
    have h1 := φ.2 (composeDescendIso w (V := etaleSiteTerminal Z) t).hom.op t
    have h2 : (etalePresheaf w).map (composeDescendIso w (V := etaleSiteTerminal Z) t).hom.op t =
        (smallEtaleCompose w).map ((etaleSiteTerminalIsTerminal Z).from
          (composeDescend w (V := etaleSiteTerminal Z) t)) := by
      rw [(etaleSiteTerminalIsTerminal Z).hom_ext ((etaleSiteTerminalIsTerminal Z).from
        (composeDescend w (V := etaleSiteTerminal Z) t)) (composeDescendHom w t)]
      refine MorphismProperty.Over.Hom.ext ?_
      exact Category.id_comp _
    rw [h2] at h1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    rw [Category.assoc, ← G.map_comp, ← op_comp, Iso.inv_hom_id, op_id, G.map_id, Category.comp_id]
  right_inv ψ := by
    refine NatTrans.ext (funext fun U => ?_)
    let t : (etalePresheaf w).obj (op ((smallEtaleCompose w).obj U.unop)) :=
      (smallEtaleCompose w).map ((etaleSiteTerminalIsTerminal Z).from U.unop)
    let k : composeDescend w (V := etaleSiteTerminal Z) t ⟶ U.unop :=
      MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans
        (MorphismProperty.Over.w ((etaleSiteTerminalIsTerminal Z).from U.unop)).symm)
    have hk : (smallEtaleCompose w).map k = (composeDescendIso w (V := etaleSiteTerminal Z) t).hom :=
      MorphismProperty.Over.Hom.ext rfl
    have h1 := ψ.naturality k.op
    have h2 : F.map (composeDescendIso w (V := etaleSiteTerminal Z) t).hom.op ≫
        ψ.app (op (composeDescend w (V := etaleSiteTerminal Z) t)) =
        ψ.app U ≫ G.map (composeDescendIso w (V := etaleSiteTerminal Z) t).hom.op := by
      rw [← hk]
      exact h1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
    rw [Category.assoc, ← G.map_comp, ← op_comp, Iso.inv_hom_id, op_id]
    exact (congrArg (ψ.app U ≫ ·) (G.map_id _)).trans (Category.comp_id _)

variable (Λ : Type r) [Ring Λ]

/-- The presheaf `V ↦ ∐_{V → Z} F(V)`, for `w : Z → Y` étale. -/
noncomputable abbrev etaleCopower (F : EtaleModules.{u, r} Λ Y) :
    Y.Etaleᵒᵖ ⥤ ModuleCat.{max (u + 1) r} Λ :=
  (copowerFunctor F.obj).obj (etalePresheaf w)

/-- Two objects with the same maps out of them are isomorphic. -/
def isoOfMapsOut {C : Type*} [Category* C] {X X' : C} (E : ∀ G, (X ⟶ G) ≃ (X' ⟶ G))
    (hE : ∀ {G G' : C} (α : X ⟶ G) (β : G ⟶ G'), E G' (α ≫ β) = E G α ≫ β) : X ≅ X' where
  hom := (E X').symm (𝟙 X')
  inv := E X (𝟙 X)
  hom_inv_id := by
    apply (E X).injective
    rw [hE, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← hE, Category.id_comp, Equiv.apply_symm_apply]

variable (F : EtaleModules.{u, r} Λ Y)

/-- The maps from the sheaf associated to `V ↦ ∐_{V → Z} F(V)` to a sheaf `G` are the maps `w_! w^* F → G`. -/
noncomputable def sheafifyEtaleCopowerHomEquiv (G : EtaleModules.{u, r} Λ Y) :
    ((presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).obj (etaleCopower w Λ F) ⟶ G) ≃
      ((etaleModuleExtensionByZero.{u, r} Λ w).obj ((etaleModuleRestriction.{u, r} Λ w).obj F) ⟶ G) :=
  ((sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).homEquiv _ G).trans <|
    copowerHomEquiv.trans <| (restrictionHomEquiv w F.obj G.obj).trans <|
      ((fullyFaithfulSheafToPresheaf Z.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).homEquiv
        (X := (etaleModuleRestriction.{u, r} Λ w).obj F)
        (Y := (etaleModuleRestriction.{u, r} Λ w).obj G)).symm.trans <|
      ((etaleModuleExtensionByZeroAdj.{u, r} Λ w).homEquiv _ G).symm

/-- The bijection `sheafifyEtaleCopowerHomEquiv` is natural in `G`. -/
theorem sheafifyEtaleCopowerHomEquiv_comp {G G' : EtaleModules.{u, r} Λ Y}
    (α : (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).obj (etaleCopower w Λ F) ⟶ G)
    (β : G ⟶ G') : sheafifyEtaleCopowerHomEquiv w Λ F G' (α ≫ β) =
      sheafifyEtaleCopowerHomEquiv w Λ F G α ≫ β := by
  refine ((congrArg ((etaleModuleExtensionByZeroAdj.{u, r} Λ w).homEquiv _ G').symm ?_).trans
    (Adjunction.homEquiv_naturality_right_symm (etaleModuleExtensionByZeroAdj.{u, r} Λ w) _ β))
  refine (fullyFaithfulSheafToPresheaf Z.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map_injective ?_
  refine NatTrans.ext (funext fun U => ?_)
  have h1 : (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).homEquiv _ G'
      (α ≫ β) = (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).homEquiv _ G α ≫
        β.hom := Adjunction.homEquiv_naturality_right _ α β
  exact (congrArg (fun γ => copowerι (etalePresheaf w) F.obj (op ((smallEtaleCompose w).obj U.unop))
    ((smallEtaleCompose w).map ((etaleSiteTerminalIsTerminal Z).from U.unop)) ≫ γ.app _) h1).trans
      (Category.assoc _ _ _).symm

/-- For `w : Z → Y` étale, `w_! w^* F` is the sheaf associated to the presheaf `V ↦ ∐_{V → Z} F(V)`. -/
noncomputable def sheafifyEtaleCopowerIso :
    (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).obj (etaleCopower w Λ F) ≅
      (etaleModuleExtensionByZero.{u, r} Λ w).obj ((etaleModuleRestriction.{u, r} Λ w).obj F) :=
  isoOfMapsOut (sheafifyEtaleCopowerHomEquiv w Λ F) (sheafifyEtaleCopowerHomEquiv_comp w Λ F)

/-- Under this identification, the counit `w_! w^* F → F` is the sum of the identities
`∐_{V → Z} F(V) → F(V)`. -/
theorem sheafifyEtaleCopowerIso_hom_counit :
    (sheafifyEtaleCopowerIso w Λ F).hom ≫ (etaleModuleExtensionByZeroAdj.{u, r} Λ w).counit.app F =
      (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map
          (copowerSum (etalePresheaf w) F.obj) ≫
        (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).counit.app F := by
  apply (sheafifyEtaleCopowerHomEquiv w Λ F F).injective
  rw [sheafifyEtaleCopowerHomEquiv_comp]
  have h1 : sheafifyEtaleCopowerHomEquiv w Λ F _ (sheafifyEtaleCopowerIso w Λ F).hom = 𝟙 _ :=
    Equiv.apply_symm_apply _ _
  rw [h1, Category.id_comp]
  have h2 : (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).homEquiv _ F
      ((presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map
          (copowerSum (etalePresheaf w) F.obj) ≫
        (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).counit.app F) =
      copowerSum (etalePresheaf w) F.obj := by
    refine (congrArg _ (Adjunction.homEquiv_counit (adj := sheafificationAdjunction
      Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)) (g := copowerSum (etalePresheaf w) F.obj))).symm.trans ?_
    exact Equiv.apply_symm_apply _ _
  symm
  refine (congrArg ((etaleModuleExtensionByZeroAdj.{u, r} Λ w).homEquiv _ F).symm (a₂ := 𝟙 _) ?_).trans ?_
  · refine (fullyFaithfulSheafToPresheaf Z.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map_injective ?_
    refine NatTrans.ext (funext fun U => ?_)
    refine (congrArg (fun γ => copowerι (etalePresheaf w) F.obj (op ((smallEtaleCompose w).obj U.unop))
      ((smallEtaleCompose w).map ((etaleSiteTerminalIsTerminal Z).from U.unop)) ≫ γ.app _) h2).trans ?_
    exact copowerι_sum _ _
  · rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]

end SGA.SGA4.ExposeXVII
