/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.DepthCriteria

/-!
# SGA 2, VII.1.5 for `ℰxt_Y` and VII.1.7: coherence of `ℰxtⁱ_Y(F, G)` below the depth of `G`

Let `X` be locally noetherian, `F` and `G` coherent and `Y` closed. Put `F' = Γ_Y(F)`, the sections
of `F` with support in `Y`, and `F'' = F / Γ_Y(F)` (`quotientGammaZ`). Then `F'` and `F''` are
coherent, `Supp F' ⊆ Y` and `Supp F'' ⊆ S' = closure (Supp F - Y)`.

* `closedExt_isCoherent_iff_quotient` (VII.1.5 for `T = ℰxt_Y(-, G)`): `ℰxtⁱ_Y(F, G)` is coherent if
  and only if `ℰxtⁱ_Y(F'', G)` is;
* `closedExt_isCoherent_of_depth` (VII.1.7): if `depth G_x ≥ n` for every `x ∈ Y ∩ S'`, then
  `ℰxtⁱ_Y(F, G)` is coherent for `i < n`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

section Quotient

variable {X : Scheme.{u}}

/-- The inclusion `Γ_Y(F) ⟶ F`. -/
def gammaZι (Y : Closeds X) (F : X.Modules) : (schemeGammaZFunctor Y).obj F ⟶ F :=
  moduleGammaZSheafι X.ringCatSheaf Y F

instance (Y : Closeds X) (F : X.Modules) : Mono (gammaZι Y F) := by
  have h : Mono (C := SheafOfModules.{u} X.ringCatSheaf) (moduleGammaZSheafι X.ringCatSheaf Y F) :=
    inferInstance
  exact ⟨fun a b hab => h.right_cancellation a b hab⟩

/-- The quotient `F'' = F / Γ_Y(F)`. -/
def quotientGammaZ (Y : Closeds X) (F : X.Modules) : X.Modules := cokernel (gammaZι Y F)

/-- The short exact sequence `0 → Γ_Y(F) → F → F / Γ_Y(F) → 0`. -/
def gammaZSequence (Y : Closeds X) (F : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (gammaZι Y F) (cokernel.π (gammaZι Y F)) (cokernel.condition _)

theorem gammaZSequence_shortExact (Y : Closeds X) (F : X.Modules) :
    (gammaZSequence Y F).ShortExact :=
  { exact := (gammaZSequence Y F).exact_of_g_is_cokernel (cokernelIsCokernel _)
    mono_f := inferInstanceAs (Mono (gammaZι Y F))
    epi_g := inferInstanceAs (Epi (cokernel.π (gammaZι Y F))) }

/-- The support of `Γ_Y(F)` lies in `Y`. -/
theorem schemeModuleSupport_schemeGammaZ_subset (Y : Closeds X) (F : X.Modules) :
    schemeModuleSupport ((schemeGammaZFunctor Y).obj F) ⊆ Y := by
  intro x hx
  by_contra hxY
  refine not_nontrivial_iff_subsingleton.mpr ?_ hx
  refine ⟨fun a b => ?_⟩
  have key : ∀ t : ((schemeGammaZFunctor Y).obj F).presheaf.stalk x, t = 0 := fun t => by
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
    let V : X.Opens := U ⊓ Y.compl
    have hV : V ≤ Y.compl := inf_le_right
    have hs : ((schemeGammaZFunctor Y).obj F).presheaf.map (homOfLE (inf_le_left : V ≤ U)).op s =
        0 :=
      Subtype.ext (moduleGammaZSheaf_section_eq_zero X.ringCatSheaf Y F hV _)
    rw [← TopCat.Presheaf.germ_res_apply ((schemeGammaZFunctor Y).obj F).presheaf
      (homOfLE (inf_le_left : V ≤ U)) x ⟨hxU, hxY⟩ s, hs, map_zero]
  rw [key a, key b]

/-- A point of an open on which the module is zero is not in the support. -/
theorem notMem_schemeModuleSupport_of_isZero_restrict (F : X.Modules) (U : X.Opens)
    (hU : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj F)) {x : X} (hx : x ∈ U) :
    x ∉ schemeModuleSupport F := by
  intro hxF
  have hs : schemeModuleSupport (F.restrict U.ι) = U.ι ⁻¹' schemeModuleSupport F :=
    schemeModuleSupport_restrict U.ι F
  have hx' : (⟨x, hx⟩ : U) ∈ schemeModuleSupport (F.restrict U.ι) := hs ▸ hxF
  have h0 : IsZero ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).obj (F.restrict U.ι)) :=
    (SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map_isZero hU
  have hsub : Subsingleton ((F.restrict U.ι).presheaf.stalk (⟨x, hx⟩ : U)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp h0 _)
  exact not_nontrivial_iff_subsingleton.mpr hsub hx'

/-- A section over an open `W` is zero if `W` does not meet the support. -/
theorem section_eq_zero_of_disjoint_support (F : X.Modules) (W : X.Opens)
    (hW : ∀ x ∈ W, x ∉ schemeModuleSupport F) (s : Γ(F, W)) : s = 0 := by
  refine TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) W s 0
    fun x hx => ?_
  have : Subsingleton (F.presheaf.stalk x) := not_nontrivial_iff_subsingleton.mp (hW x hx)
  exact Subsingleton.elim (α := F.presheaf.stalk x) _ _

/-- The support of `F / Γ_Y(F)` lies in `closure (Supp F - Y)`. -/
theorem schemeModuleSupport_quotientGammaZ_subset (Y : Closeds X) (F : X.Modules) :
    schemeModuleSupport (quotientGammaZ Y F) ⊆
      closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ) := by
  intro x hx
  by_contra hxS
  let U : X.Opens := ⟨(closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ))ᶜ,
    isClosed_closure.isOpen_compl⟩
  -- over `U` every section of `F` has support in `Y`
  have hsurj : ∀ V : (Opens U.toScheme)ᵒᵖ, Function.Surjective
      (((Scheme.Modules.restrictFunctor U.ι).map (gammaZι Y F)).val.app V) := by
    intro V s
    refine ⟨⟨s, ?_⟩, rfl⟩
    change F.presheaf.map (homOfLE (inf_le_left :
      (U.ι ''ᵁ V.unop) ⊓ Y.compl ≤ U.ι ''ᵁ V.unop)).op s = 0
    refine section_eq_zero_of_disjoint_support F _ (fun y hy hyF => ?_) _
    obtain ⟨⟨z, -, rfl⟩, hyY⟩ := hy
    exact z.2 (subset_closure ⟨hyF, hyY⟩)
  have hepi : Epi ((Scheme.Modules.restrictFunctor U.ι).map (gammaZι Y F)) := by
    let f := (Scheme.Modules.restrictFunctor U.ι).map (gammaZι Y F)
    have h1 : ∀ V, Epi (((sheafToPresheaf (Opens.grothendieckTopology U.toScheme)
        AddCommGrpCat.{u}).map ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map f)).app V) :=
      fun V => (AddCommGrpCat.epi_iff_surjective _).mpr (hsurj V)
    have h2 : Epi ((sheafToPresheaf (Opens.grothendieckTopology U.toScheme)
        AddCommGrpCat.{u}).map ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map f)) :=
      (NatTrans.epi_iff_epi_app _).mpr h1
    have h3 : Epi ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map f) :=
      (sheafToPresheaf (Opens.grothendieckTopology U.toScheme)
        AddCommGrpCat.{u}).epi_of_epi_map h2
    have h4 : Epi (C := SheafOfModules.{u} U.toScheme.ringCatSheaf) f :=
      (SheafOfModules.toSheaf U.toScheme.ringCatSheaf).epi_of_epi_map h3
    exact ⟨fun a b hab => h4.left_cancellation a b hab⟩
  have hz : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj (quotientGammaZ Y F)) := by
    have e := PreservesCokernel.iso (Scheme.Modules.restrictFunctor U.ι) (gammaZι Y F)
    exact (isZero_cokernel_of_epi _).of_iso e
  exact notMem_schemeModuleSupport_of_isZero_restrict _ U hz (x := x) hxS hx

end Quotient

section Coherence

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- `Γ_Y(F)` is coherent if `F` is. -/
theorem schemeGammaZ_isCoherent (Y : Closeds X) (F : X.Modules) (hF : F.IsCoherent) :
    ((schemeGammaZFunctor Y).obj F).IsCoherent := by
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : ((schemeGammaZFunctor Y).obj F).IsQuasicoherent := schemeModuleGammaZ_isQuasicoherent Y F
  exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_mono_of_isQuasicoherent hF
    (gammaZι Y F)

/-- `F / Γ_Y(F)` is coherent if `F` is. -/
theorem quotientGammaZ_isCoherent (Y : Closeds X) (F : X.Modules) (hF : F.IsCoherent) :
    (quotientGammaZ Y F).IsCoherent :=
  closedUnderSequences_isCoherent.cokernel _ (schemeGammaZ_isCoherent Y F hF) hF

/-- `ℰxtⁱ_Y(F, G)` is quasi-coherent for `F`, `G` coherent (VI.2.1). -/
theorem closedExt_isQuasicoherent (Y : Closeds X) (F G : X.Modules) (hF : F.IsCoherent)
    (hG : G.IsCoherent) (i : ℕ) : ((schemeClosedExt F Y i).obj G).IsQuasicoherent := by
  have : F.IsFinitePresentation := (isCoherent_iff_isFinitePresentation F).mp hF
  have : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  exact schemeClosedExt_isQuasicoherent F G Y i

/-- If `ℰxtⁱ_Y(F / Γ_Y F, G) = 0`, then `ℰxtⁱ_Y(F, G)` is coherent: it is a quasi-coherent submodule
of the coherent module `ℰxtⁱ_Y(Γ_Y F, G)`. -/
theorem closedExt_isCoherent_of_isZero_quotient (Y : Closeds X) (F G : X.Modules)
    (hF : F.IsCoherent) (hG : G.IsCoherent) (i : ℕ)
    (h0 : IsZero ((schemeClosedExt (quotientGammaZ Y F) Y i).obj G)) :
    ((schemeClosedExt F Y i).obj G).IsCoherent := by
  have hq := closedExt_isQuasicoherent Y F G hF hG i
  have hF' := closedExt_isCoherent_of_support_subset _ G (schemeGammaZ_isCoherent Y F hF) hG Y
    (schemeModuleSupport_schemeGammaZ_subset Y F) i
  obtain ⟨w, e⟩ := rightDerived_exact₂ (schemeClosedHomSequence Y (gammaZSequence Y F))
    (fun G _ => schemeClosedHomSequence_shortExact Y _ (gammaZSequence_shortExact Y F) G) G i
  have hm : Mono (((schemeClosedHomSequence Y (gammaZSequence Y F)).g.rightDerived i).app G) :=
    e.mono_g (h0.eq_zero_of_src _)
  exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_mono_of_isQuasicoherent hF'
    (((schemeClosedHomSequence Y (gammaZSequence Y F)).g.rightDerived i).app G)

/-- **SGA 2 VII.1.5 for `T = ℰxt_Y(-, G)`**: for `F` and `G` coherent, `ℰxtⁱ⁺¹_Y(F, G)` is coherent
if and only if `ℰxtⁱ⁺¹_Y(F / Γ_Y(F), G)` is. (In degree `0` both are coherent.) -/
theorem closedExt_isCoherent_iff_quotient (Y : Closeds X) (F G : X.Modules)
    (hF : F.IsCoherent) (hG : G.IsCoherent) (i : ℕ) :
    ((schemeClosedExt F Y (i + 1)).obj G).IsCoherent ↔
      ((schemeClosedExt (quotientGammaZ Y F) Y (i + 1)).obj G).IsCoherent := by
  have hS := fun (G : X.Modules) [Injective G] =>
    schemeClosedHomSequence_shortExact Y _ (gammaZSequence_shortExact Y F) G
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ (schemeClosedHomSequence Y (gammaZSequence Y F)) hS G i
  obtain ⟨w₂, e₂⟩ :=
    rightDerived_exact₂ (schemeClosedHomSequence Y (gammaZSequence Y F)) hS G (i + 1)
  have hF' := schemeGammaZ_isCoherent Y F hF
  have hsupp := schemeModuleSupport_schemeGammaZ_subset Y F
  have hq₁ := closedExt_isQuasicoherent Y F G hF hG (i + 1)
  have hq₂ := closedExt_isQuasicoherent Y _ G (quotientGammaZ_isCoherent Y F hF) hG (i + 1)
  exact isCoherent_iff_of_exact (hB := hq₂) (hC := hq₁) _ _ _ w₁ w₂ e₁ e₂
    (closedExt_isCoherent_of_support_subset _ G hF' hG Y hsupp i)
    (closedExt_isCoherent_of_support_subset _ G hF' hG Y hsupp (i + 1))

/-- **SGA 2 VII.1.7**: let `F` and `G` be coherent on a locally noetherian scheme and
`S' = closure (Supp F - Y)`. If `depth G_x ≥ n` for every `x ∈ Y ∩ S'`, then `ℰxtⁱ_Y(F, G)` is
coherent for `i < n`. -/
theorem closedExt_isCoherent_of_depth (Y : Closeds X) (F G : X.Modules) (hF : F.IsCoherent)
    (hG : G.IsCoherent) (n : ℕ)
    (h : ∀ x ∈ (Y : Set X) ∩ closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ),
      (n : ℕ∞) ≤ ExposeIII.moduleStalkDepth G x) (i : ℕ) (hi : i < n) :
    ((schemeClosedExt F Y i).obj G).IsCoherent := by
  have : G.IsFinitePresentation := (isCoherent_iff_isFinitePresentation G).mp hG
  let T : Closeds X := ⟨(Y : Set X) ∩ closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ),
    Y.isClosed.inter isClosed_closure⟩
  have h1 : ∀ j < n, IsZero ((schemeLocalCohomology T j).obj G) :=
    (isZero_schemeLocalCohomology_iff_depth G T n).mpr h
  have h2 : IsZero ((schemeClosedExt (quotientGammaZ Y F) T i).obj G) :=
    schemeClosedExt_isZero_of_lt _ G T n h1 i hi
  refine closedExt_isCoherent_of_isZero_quotient Y F G hF hG i
    (h2.of_iso ((schemeClosedExtCongrIso (quotientGammaZ Y F) ?_ i).app G))
  ext x
  exact ⟨fun hx => ⟨⟨hx.1, schemeModuleSupport_quotientGammaZ_subset Y F hx.2⟩, hx.2⟩,
    fun hx => ⟨hx.1.1, hx.2⟩⟩

end Coherence

end SGA.SGA2.ExposeVII
