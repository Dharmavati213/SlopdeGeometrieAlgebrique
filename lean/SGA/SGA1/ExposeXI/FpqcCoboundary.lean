/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FpqcCohomology

/-!
# SGA 1, XI.4.8: the two coboundaries `H⁰(S, G'') → H¹(S, G')` agree

An exact sequence `0 → G' → G → G'' → 0` of commutative group schemes gives two maps `H⁰(S, G'') → H¹(S, G')`:

* the map of XI.4.5, which sends a section `c` of `G''` to the class of the torsor `v⁻¹(c)`;
* the coboundary of the long exact sequence of derived functors of XI.4.8.

They are equal (`IsExactSeq.fpqcHOneEquiv_connectingHom`). So the exact sequence of XI.4.8 continues the one of XI.4.5. The
same is proved for sheaves of commutative groups on any site (`PresheafOfGroups.IsShortExact.h1EquivH_connecting`).
-/

universe t w' w v u

open CategoryTheory Limits Opposite Abelian

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace PresheafOfGroups

section ConstHom

variable [HasSheafify J AddCommGrpCat.{w}] [HasExt.{t} (Sheaf J AddCommGrpCat.{w})]

/-- The morphism from the constant presheaf `ℤ` given by an element of `H⁰`. -/
noncomputable def constHom (F : Sheaf J AddCommGrpCat.{w}) (x : Sheaf.H.{t} F 0) :
    (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F.obj :=
  (sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ _ (Ext.addEquiv₀ x)

lemma mk₀_constHom (F : Sheaf J AddCommGrpCat.{w}) (x : Sheaf.H.{t} F 0) :
    Ext.mk₀ (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ _).symm (constHom F x)) = x := by
  rw [constHom, Equiv.symm_apply_apply]
  exact Ext.mk₀_homEquiv₀_apply x

lemma constHom_app (F : Sheaf J AddCommGrpCat.{w}) (x : Sheaf.H.{t} F 0) {X : C} (hX : IsTerminal X) (U : Cᵒᵖ) :
    (constHom F x).app U ⟨1⟩ = F.obj.map (hX.from U.unop).op (Sheaf.H.equiv₀ F hX x) := by
  have h₁ : Sheaf.H.equiv₀ F hX x = (constHom F x).app (op X) ⟨1⟩ := rfl
  rw [h₁]
  exact NatTrans.naturality_apply (constHom F x) (hX.from U.unop).op ⟨1⟩

end ConstHom

variable {G' G G'' : Cᵒᵖ ⥤ GrpCat.{w}} {i : G' ⟶ G} {p : G ⟶ G''}
  (hc' : IsCommutative G') (hc : IsCommutative G) (hc'' : IsCommutative G'')
  (hG' : Presieve.IsSheaf J (G' ⋙ CategoryTheory.forget GrpCat))
  (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))
  (hG'' : Presieve.IsSheaf J (G'' ⋙ CategoryTheory.forget GrpCat))

variable [HasSheafify J AddCommGrpCat.{max w w'}] [HasExt.{t} (Sheaf J AddCommGrpCat.{max w w'})]

/-- The class of the torsor `p⁻¹(c)` is the image of `c` under the coboundary of the long exact sequence. -/
theorem IsShortExact.h1EquivH_connecting (h : IsShortExact J i p) {X : C} (hX : IsTerminal X)
    (x : Sheaf.H.{t} (toAbSheaf.{w'} hc'' hG'') 0) :
    h1EquivH.{w', w, t} hc' hG' (h.connecting hG hG'' hX (hZeroAddEquiv.{w', w, t} hc'' hG'' hX x).toMul) =
      Ext.comp x (h.shortExact hc' hc hc'' hG' hG hG'').extClass (zero_add 1) := by
  let T := toShortComplex.{w'} hc' hc hc'' hG' hG hG'' h
  have hT : T.ShortExact := h.shortExact hc' hc hc'' hG' hG hG''
  let c : G''.obj (op X) := (hZeroAddEquiv.{w', w, t} hc'' hG'' hX x).toMul
  let P := h.fiberTorsor hG hG'' hX c
  let e := univIsoToAbSheaf.{w'} hc' hG'
  let F := (Torsor.transport e P).toAbelianTorsor
  let q := constHom T.X₃ x
  have hq (U : Cᵒᵖ) : q.app U ⟨1⟩ = toAb hc'' (G''.map (hX.from U.unop).op c) := constHom_app _ x hX U
  have key := (Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1_eq_boundary_iff T hT q F).2 ⟨
    { app U := ↾fun s ↦ toAb.{w'} hc (fiberVal ((Torsor.transportEquiv e P U).symm s))
      naturality U V f := by
        ext s
        exact congrArg (fun y ↦ toAb.{w'} hc (fiberVal y)) (Torsor.transportEquiv_symm_map e P f s) }, ?_, ?_, ?_⟩
  · rw [mk₀_constHom] at key
    exact key
  · intro U g s
    exact congrArg (fun y ↦ toAb.{w'} hc (fiberVal y)) (Torsor.transportEquiv_symm_smul e P (Multiplicative.ofAdd g) s)
  · intro U s s' hs
    exact (Torsor.transportEquiv e P U).symm.injective (Subtype.ext (congrArg (ofAb.{w'} hc) hs))
  · intro U y
    rw [hq]
    constructor
    · intro hy
      refine ⟨Torsor.transportEquiv e P U ⟨ofAb hc y, congrArg (ofAb.{w'} hc'') hy⟩, ?_⟩
      exact congrArg (fun y ↦ toAb.{w'} hc (fiberVal y)) (Equiv.symm_apply_apply (Torsor.transportEquiv e P U) _)
    · rintro ⟨s, rfl⟩
      exact congrArg (toAb.{w'} hc'') ((Torsor.transportEquiv e P U).symm s).2

end PresheafOfGroups

end CategoryTheory

namespace SGA.SGA1.ExposeXI

open MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

variable {S : Scheme.{u}} {G' G G'' : Over S} [GrpObj G'] [GrpObj G] [GrpObj G''] [IsCommMonObj G']
  [IsCommMonObj G] [IsCommMonObj G''] {u : G' ⟶ G} {v : G ⟶ G''} [IsMonHom u] [IsMonHom v]
  (h : IsExactSeq u v)

/-- XI.4.8: the coboundary `H⁰(S, G'') → H¹(S, G')` of the long exact sequence is the coboundary of XI.4.5. -/
theorem IsExactSeq.fpqcHOneEquiv_connectingHom (x : fpqcH G'' 0) :
    fpqcHOneEquiv G' (h.connectingHom (fpqcHZeroEquiv G'' x).toMul) = h.fpqcδ 0 x :=
  PresheafOfGroups.IsShortExact.h1EquivH_connecting _ _ _ _ _ _ h.isShortExact Over.mkIdTerminal x

end SGA.SGA1.ExposeXI
