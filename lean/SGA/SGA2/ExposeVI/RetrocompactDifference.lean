/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.LocallyClosedQuasicoherent

/-!
# SGA 2, II.1: quasi-coherence of `ℋⁿ_Z(F)` for `Z = U - V`

Let `V ⊆ U` be opens of a scheme `X` (no noetherian hypothesis) whose inclusions into `X` are
quasi-compact. For a module `M` whose abelian sheaf is flasque, the sequence
`0 → Γ_{X - U}(M) → Γ_{X - V}(M) → Γ_{U - V}(M) → 0` is exact. Deriving it, the modules
`ℋⁿ_{U - V}(F)` are quasi-coherent for `F` quasi-coherent, by the case of closed supports (II.2).

`LocallyClosedQuasicoherent` is the locally noetherian case, for every locally closed support.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (W : ExposeI.LocallyClosedIn X.toTopCat) (V : Opens X)

/-- The inclusion `Γ_{X - U} ⟶ Γ_{X - V}` for `V ≤ U`, where `U` is the open of `W`. -/
def gammaComplInclusion (hVU : V ≤ W.V) :
    schemeGammaZFunctor (X := X) W.V.compl ⟶ schemeGammaZFunctor (X := X) V.compl where
  app M := ⟨PresheafOfModules.homMk
    { app O := AddCommGrpCat.ofHom
        { toFun s := ⟨s.val, by
            let Y : Closeds X := V.compl
            let Y' : Closeds X := W.V.compl
            let i : O.unop ⊓ Y.compl ⟶ O.unop ⊓ Y'.compl :=
              homOfLE (inf_le_inf_left _ fun x hx hx' => hx fun hxV => hx' (hVU hxV))
            have hs : M.val.presheaf.map
                (homOfLE (inf_le_left : O.unop ⊓ Y'.compl ≤ O.unop)).op s.val = 0 := s.property
            change M.val.presheaf.map
              (homOfLE (inf_le_left : O.unop ⊓ Y.compl ≤ O.unop)).op s.val = 0
            have hc : M.val.presheaf.map
                (homOfLE (inf_le_left : O.unop ⊓ Y.compl ≤ O.unop)).op =
                M.val.presheaf.map (homOfLE (inf_le_left : O.unop ⊓ Y'.compl ≤ O.unop)).op ≫
                  M.val.presheaf.map i.op := by
              rw [← Functor.map_comp]; rfl
            rw [hc]
            exact (congrArg (M.val.presheaf.map i.op) hs).trans (map_zero _)⟩
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality _ _ _ := rfl }
    (fun _ _ _ => rfl)⟩
  naturality _ _ _ := rfl

/-- If `W = U - V` then `U ∩ O - W` lies in `V`. -/
theorem inf_compl_closedHull_le (hW : W.asSet = W.V.carrier \ V.carrier) (O : Opens X) :
    (W.V ⊓ O) ⊓ W.closedHull.compl ≤ O ⊓ V.compl.compl := by
  rintro x ⟨⟨hxV, hxO⟩, hx⟩
  refine ⟨hxO, fun hxV' => hx ?_⟩
  have : x ∈ W.asSet := hW ▸ ⟨hxV, hxV'⟩
  rw [← W.inter_closedHull] at this
  exact this.2

/-- The restriction `Γ_{X - V} ⟶ Γ_W` for `W = U - V`: on sections over `O`, restriction to
`U ∩ O`. -/
def gammaComplRestriction (hW : W.asSet = W.V.carrier \ V.carrier) :
    schemeGammaZFunctor (X := X) V.compl ⟶ schemeGammaWFunctor W where
  app M := ⟨PresheafOfModules.homMk
    { app O := AddCommGrpCat.ofHom
        { toFun s := ⟨M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O.unop ≤ O.unop)).op s.val,
            by
              let Y : Closeds X := V.compl
              let i : (W.V ⊓ O.unop) ⊓ W.closedHull.compl ⟶ O.unop ⊓ Y.compl :=
                homOfLE (inf_compl_closedHull_le W V hW O.unop)
              have hs : M.val.presheaf.map
                  (homOfLE (inf_le_left : O.unop ⊓ Y.compl ≤ O.unop)).op s.val = 0 := s.property
              change M.val.presheaf.map
                (homOfLE (inf_le_left : (W.V ⊓ O.unop) ⊓ W.closedHull.compl ≤ W.V ⊓ O.unop)).op
                  (M.val.presheaf.map
                    (homOfLE (inf_le_right : W.V ⊓ O.unop ≤ O.unop)).op s.val) = 0
              rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              have hc : M.val.presheaf.map ((homOfLE (inf_le_right : W.V ⊓ O.unop ≤ O.unop)).op ≫
                  (homOfLE (inf_le_left :
                    (W.V ⊓ O.unop) ⊓ W.closedHull.compl ≤ W.V ⊓ O.unop)).op) =
                  M.val.presheaf.map (homOfLE (inf_le_left : O.unop ⊓ Y.compl ≤ O.unop)).op ≫
                    M.val.presheaf.map i.op := by
                rw [← Functor.map_comp]; rfl
              rw [hc]
              exact (congrArg (M.val.presheaf.map i.op) hs).trans (map_zero _)⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' _ _ := Subtype.ext (map_add _ _ _) }
      naturality {O O'} i := by
        ext s
        apply Subtype.ext
        change M.val.presheaf.map _ (M.val.presheaf.map _ s.val) =
          M.val.presheaf.map _ (M.val.presheaf.map _ s.val)
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]
        rfl }
    (fun O r s => Subtype.ext (M.val.map_smul _ r s.val))⟩
  naturality M N a := by
    ext O s
    apply Subtype.ext
    exact (PresheafOfModules.naturality_apply a.val (homOfLE (inf_le_right :
      W.V ⊓ O ≤ O)).op s.val).symm

theorem gammaCompl_comp (hVU : V ≤ W.V) (hW : W.asSet = W.V.carrier \ V.carrier) :
    gammaComplInclusion W V hVU ≫ gammaComplRestriction W V hW = 0 := by
  ext M O s
  apply Subtype.ext
  change M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op s.val = 0
  let Y' : Closeds X := W.V.compl
  let i : W.V ⊓ O ⟶ O ⊓ Y'.compl := homOfLE (le_inf inf_le_right fun x hx hx' => hx' hx.1)
  have hs : M.val.presheaf.map
      (homOfLE (inf_le_left : O ⊓ Y'.compl ≤ O)).op s.val = 0 := s.property
  have hc : M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op =
      M.val.presheaf.map (homOfLE (inf_le_left : O ⊓ Y'.compl ≤ O)).op ≫
        M.val.presheaf.map i.op := by
    rw [← Functor.map_comp]; rfl
  rw [hc]
  exact (congrArg (M.val.presheaf.map i.op) hs).trans (map_zero _)

/-- For `M` flasque, `0 → Γ_{X - U}(M) → Γ_{X - V}(M) → Γ_{U - V}(M) → 0` is exact. -/
theorem gammaCompl_shortExact (hVU : V ≤ W.V) (hW : W.asSet = W.V.carrier \ V.carrier)
    (M : X.Modules)
    (hM : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) :
    (ShortComplex.mk (C := X.Modules) ((gammaComplInclusion W V hVU).app M)
      ((gammaComplRestriction W V hW).app M)
      (congrArg (fun a => a.app M) (gammaCompl_comp W V hVU hW))).ShortExact := by
  refine module_shortExact_of_sections (R := X.ringCatSheaf)
    (ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) ((gammaComplInclusion W V hVU).app M)
      ((gammaComplRestriction W V hW).app M)
      (congrArg (fun a => a.app M) (gammaCompl_comp W V hVU hW)))
    fun O => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ab_exact_iff]
    intro s hs
    refine ⟨⟨s.val, ?_⟩, rfl⟩
    have h1 : M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op s.val = 0 :=
      congrArg Subtype.val hs
    let Y' : Closeds X := W.V.compl
    change M.val.presheaf.map (homOfLE (inf_le_left : O ⊓ Y'.compl ≤ O)).op s.val = 0
    let i : O ⊓ Y'.compl ⟶ W.V ⊓ O :=
      homOfLE fun x hx => ⟨not_not.mp hx.2, hx.1⟩
    have hc : M.val.presheaf.map (homOfLE (inf_le_left : O ⊓ Y'.compl ≤ O)).op =
        M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op ≫
          M.val.presheaf.map i.op := by
      rw [← Functor.map_comp]; rfl
    rw [hc]
    exact (congrArg (M.val.presheaf.map i.op) h1).trans (map_zero _)
  · refine (AddCommGrpCat.mono_iff_injective _).mpr fun s t h => ?_
    have h' := congrArg (fun z : ExposeI.gammaZSections
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) V.compl O => z.val) h
    exact Subtype.ext h'
  · refine (AddCommGrpCat.epi_iff_surjective _).mpr fun t => ?_
    -- extend the section over `U ∩ O` to `O`
    obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
      (hM.epi (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op) t.val
    have hs' : M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op s = t.val := hs
    refine ⟨⟨s, ?_⟩, Subtype.ext hs'⟩
    let Y : Closeds X := V.compl
    change M.val.presheaf.map (homOfLE (inf_le_left : O ⊓ Y.compl ≤ O)).op s = 0
    have ht : M.val.presheaf.map (homOfLE
        (inf_le_left : (W.V ⊓ O) ⊓ W.closedHull.compl ≤ W.V ⊓ O)).op t.val = 0 := t.property
    let i : O ⊓ Y.compl ⟶ (W.V ⊓ O) ⊓ W.closedHull.compl := homOfLE fun x hx => by
      have hxV : x ∈ V := not_not.mp hx.2
      refine ⟨⟨hVU hxV, hx.1⟩, fun hxh => ?_⟩
      have : x ∈ W.asSet := by
        rw [← W.inter_closedHull]
        exact ⟨hVU hxV, hxh⟩
      rw [hW] at this
      exact this.2 hxV
    have hc : M.val.presheaf.map (homOfLE (inf_le_left : O ⊓ Y.compl ≤ O)).op =
        M.val.presheaf.map (homOfLE (inf_le_right : W.V ⊓ O ≤ O)).op ≫
          (M.val.presheaf.map (homOfLE
            (inf_le_left : (W.V ⊓ O) ⊓ W.closedHull.compl ≤ W.V ⊓ O)).op ≫
            M.val.presheaf.map i.op) := by
      rw [← Functor.map_comp, ← Functor.map_comp]; rfl
    rw [hc]
    refine (congrArg (M.val.presheaf.map i.op)
      ((congrArg (M.val.presheaf.map _) hs').trans ht)).trans (map_zero _)

/-- The complex of functors `Γ_{X - U} → Γ_{X - V} → Γ_{U - V}`. -/
def gammaComplSequence (hVU : V ≤ W.V) (hW : W.asSet = W.V.carrier \ V.carrier) :
    ShortComplex (X.Modules ⥤ X.Modules) :=
  ShortComplex.mk (X₁ := schemeGammaZFunctor (X := X) W.V.compl)
    (X₂ := schemeGammaZFunctor (X := X) V.compl)
    (X₃ := schemeGammaWFunctor W) (gammaComplInclusion W V hVU) (gammaComplRestriction W V hW)
    (gammaCompl_comp W V hVU hW)

instance (hVU : V ≤ W.V) (hW : W.asSet = W.V.carrier \ V.carrier) :
    (gammaComplSequence W V hVU hW).X₁.Additive :=
  inferInstanceAs (schemeGammaZFunctor (X := X) W.V.compl).Additive

instance (hVU : V ≤ W.V) (hW : W.asSet = W.V.carrier \ V.carrier) :
    (gammaComplSequence W V hVU hW).X₂.Additive :=
  inferInstanceAs (schemeGammaZFunctor (X := X) V.compl).Additive

instance (hVU : V ≤ W.V) (hW : W.asSet = W.V.carrier \ V.carrier) :
    (gammaComplSequence W V hVU hW).X₃.Additive :=
  inferInstanceAs (schemeGammaWFunctor W).Additive

/-- **SGA 2 II.1**: let `X` be a scheme and `W = U - V` a locally closed subset, where `V ⊆ U` are
opens whose inclusions into `X` are quasi-compact. Then the modules `ℋⁿ_W(F)` are quasi-coherent
for every quasi-coherent module `F` and every `n`.

`W` is a locally closed subset in the sense of `LocallyClosedIn`, whose open is `U`. -/
theorem derivedModuleGammaLocallyClosed_isQuasicoherent_of_isRetrocompact (hVU : V ≤ W.V)
    (hW : W.asSet = W.V.carrier \ V.carrier) (hU : IsRetrocompact (W.V : Set X.toTopCat))
    (hV : IsRetrocompact (V : Set X)) (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    (((schemeGammaWFunctor W).rightDerived n).obj F).IsQuasicoherent := by
  have hS : ∀ (I : X.Modules) [Injective I], ((gammaComplSequence W V hVU hW).map
      ((evaluation X.Modules X.Modules).obj I)).ShortExact := fun I hI =>
    gammaCompl_shortExact W V hVU hW I (by
      have : Injective (C := SheafOfModules.{u} X.ringCatSheaf) I := hI
      exact ExposeV.moduleIsFlasque_of_injective X.ringCatSheaf I)
  have hU' : ∀ m : ℕ, ((schemeLocalCohomology (X := X) W.V.compl m).obj F).IsQuasicoherent :=
    schemeLocalCohomology_isQuasicoherent _ (by simpa using hU) F
  have hV' : ∀ m : ℕ, ((schemeLocalCohomology (X := X) V.compl m).obj F).IsQuasicoherent :=
    schemeLocalCohomology_isQuasicoherent _ (by simpa using hV) F
  obtain ⟨w₂, e₂⟩ := rightDerived_exact₂ (gammaComplSequence W V hVU hW) hS F n
  obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ (gammaComplSequence W V hVU hW) hS F n
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ (gammaComplSequence W V hVU hW) hS F n
  exact (closedUnderSequences_isQuasicoherent X).mid _ _ _ _ w₂ w₃ w₁ e₂ e₃ e₁
    (hU' n) (hV' n) (hU' (n + 1)) (hV' (n + 1))

/-- **SGA 2 II.1**, for the subset `U - V` itself: the witness is the open `U` with the closed
subset `U - V` of `U`. -/
theorem derivedModuleGamma_diff_isQuasicoherent {U V : Opens X} (hVU : V ≤ U)
    (hU : IsRetrocompact (U : Set X)) (hV : IsRetrocompact (V : Set X)) (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ) :
    (((schemeGammaWFunctor (X := X) ⟨U, ⟨{x : U | x.1 ∉ V},
      (V.isOpen.preimage continuous_subtype_val).isClosed_compl⟩⟩).rightDerived n).obj
        F).IsQuasicoherent := by
  refine derivedModuleGammaLocallyClosed_isQuasicoherent_of_isRetrocompact _ V hVU ?_ hU hV F n
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩

end SGA.SGA2.ExposeVI
