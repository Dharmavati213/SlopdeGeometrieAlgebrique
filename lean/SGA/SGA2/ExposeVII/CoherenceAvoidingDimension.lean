/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.RegularVanishing
import SGA.SGA2.ExposeVII.DimensionInterval
import SGA.SGA2.ExposeIV.RegularLocalDepth

/-!
# SGA 2, VII.2.3: coherence of `ℰxtⁿ_Y(F, 𝒪_X)` when `n` is not a dimension

Let `X` be locally noetherian with regular local rings, `Y` closed, `F` coherent and
`P = Y ∩ closure (Supp F - Y)`. If no local ring `𝒪_{X,x}`, `x ∈ P`, has dimension `n`, then
`ℰxtⁿ_Y(F, 𝒪_X)` is coherent (`closedExt_unit_isCoherent`).

SGA prints `P = Y ∩ Supp F ∩ (X - Y)`, which is empty; the closure sign is missing. With `P` empty
the statement would say that every `ℰxtⁿ_Y(F, 𝒪_X)` is coherent, which is false: for `X` the
spectrum of a discrete valuation ring `A` with fraction field `K`, `Y` the closed point and `F =
𝒪_X`, the module `ℰxt¹_Y(F, 𝒪_X) = ℋ¹_Y(𝒪_X)` is `K / A`, not finitely generated (SGA 2 III, end of
§3). -/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

/-- A lower bound for the depth passes to an isomorphic module. -/
theorem le_depth_of_iso {A : Type u} [CommRing A] (I : Ideal A) {M N : ModuleCat.{u} A} (e : M ≅ N)
    (n : ℕ) (h : (n : ℕ∞) ≤ ExposeIII.depth I M) : (n : ℕ∞) ≤ ExposeIII.depth I N := by
  rw [ExposeIII.le_depth_iff] at h ⊢
  intro T hT hk i hi
  have : Subsingleton ((Abelian.extFunctorObj T i).obj M) := h T hT hk i hi
  exact ((Abelian.extFunctorObj T i).mapIso e).addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton

variable {X : Scheme.{u}}

/-- The stalk of the module `𝒪_X` is the local ring, as a module over it. -/
def unitStalkIso (X : Scheme.{u}) (x : X) :
    ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) ≅
      ExposeIII.schemeModuleStalk (SheafOfModules.unit X.ringCatSheaf : X.Modules) x :=
  (LinearEquiv.ofBijective
    ({ toFun := Stacks.Ample.unitStalkFun X x
       map_add' := Stacks.Ample.unitStalkFun_add X x
       map_smul' := Stacks.Ample.unitStalkFun_smul X x } :
      ExposeIII.schemeModuleStalk (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
        →ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (Stacks.Chow.bijective_unitStalkFun X x)).symm.toModuleIso

/-- If `𝒪_{X,x}` is regular of dimension `≥ n`, the depth of `𝒪_X` at `x` is `≥ n`. -/
theorem le_moduleStalkDepth_unit (x : X) (hx : IsRegularLocalRing (X.presheaf.stalk x)) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x)) :
    (n : ℕ∞) ≤
      ExposeIII.moduleStalkDepth (SheafOfModules.unit X.ringCatSheaf : X.Modules) x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (X.presheaf.stalk x) = d :=
    ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
  refine le_depth_of_iso _ (unitStalkIso X x) n ?_
  rw [ExposeIV.regularLocal_depth_eq d hd]
  rw [hd] at hn
  exact_mod_cast hn

section Restriction

variable (U : X.Opens) (Y : Closeds X) (F : X.Modules)

/-- The set `P = Y ∩ closure (Supp F - Y)` of VII.2.3, as a closed subset. -/
def boundarySet (Y : Closeds X) (F : X.Modules) : Set X :=
  (Y : Set X) ∩ closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ)

theorem isClosed_boundarySet : IsClosed (boundarySet Y F) := Y.isClosed.inter isClosed_closure

/-- The set `P` of VII.2.3 is compatible with restriction to an open. -/
theorem mem_boundarySet_of_restrict (y : U.toScheme)
    (hy : y ∈ boundarySet (schemeClosedSupportPreimage U.ι Y) (F.restrict U.ι)) :
    U.ι y ∈ boundarySet Y F := by
  refine ⟨hy.1, ?_⟩
  have h := hy.2
  rw [schemeModuleSupport_restrict] at h
  have hcont : Set.MapsTo U.ι (U.ι ⁻¹' schemeModuleSupport F ∩
      ((schemeClosedSupportPreimage U.ι Y : Closeds U.toScheme) : Set U.toScheme)ᶜ)
      (schemeModuleSupport F ∩ (Y : Set X)ᶜ) := fun z hz => ⟨hz.1, hz.2⟩
  exact map_mem_closure U.ι.continuous h hcont

/-- The local rings of an open subscheme are those of the scheme. -/
def opensStalkEquiv (y : U.toScheme) :
    X.presheaf.stalk (U.ι y) ≃+* U.toScheme.presheaf.stalk y :=
  (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv

theorem isRegularLocalRing_stalk_opens (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (y : U.toScheme) : IsRegularLocalRing (U.toScheme.presheaf.stalk y) :=
  have := hX (U.ι y)
  IsRegularLocalRing.of_ringEquiv (opensStalkEquiv U y)

theorem ringKrullDim_stalk_opens (y : U.toScheme) :
    ringKrullDim (U.toScheme.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk (U.ι y)) :=
  (ringKrullDim_eq_of_ringEquiv (opensStalkEquiv U y)).symm

/-- `ℰxtⁿ_Y(F, 𝒪_X)` restricted to an open `U` is the same sheaf for `U`. -/
def closedExtUnitRestrictIso (n : ℕ) :
    ((schemeClosedExt F Y n).obj (SheafOfModules.unit X.ringCatSheaf : X.Modules)).restrict U.ι ≅
      (schemeClosedExt (F.restrict U.ι) (schemeClosedSupportPreimage U.ι Y) n).obj
        (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) :=
  (schemeClosedExtRestrictIso U.ι F Y n).app _ ≪≫
    (schemeClosedExt (F.restrict U.ι) (schemeClosedSupportPreimage U.ι Y) n).mapIso
      (Scheme.Modules.restrictUnitIso U.ι)

end Restriction

variable [IsLocallyNoetherian X]

/-- VII.2.3 on an open where all the dimensions at the points of `P` are below `n`, or all are
above. -/
theorem closedExt_unit_restrict_isCoherent
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (Y : Closeds X) (F : X.Modules)
    (hF : F.IsCoherent) (n : ℕ) (U : X.Opens)
    (h : (∀ x ∈ U, x ∈ boundarySet Y F → ringKrullDim (X.presheaf.stalk x) < n) ∨
      (∀ x ∈ U, x ∈ boundarySet Y F → ((n + 1 : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (X.presheaf.stalk x))) :
    (((schemeClosedExt F Y n).obj
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)).restrict U.ι).IsCoherent := by
  have hN : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have hFU : (F.restrict U.ι).IsCoherent :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion U.ι F hF
  have hO : (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have hreg := isRegularLocalRing_stalk_opens U hX
  refine isCoherent_of_iso' (closedExtUnitRestrictIso U Y F n).symm ?_
  rcases h with h | h
  · refine closedExt_isCoherent_of_regular hreg _ _ _ hFU hO n fun y hy => ?_
    rw [ringKrullDim_stalk_opens]
    exact h (U.ι y) y.2 (mem_boundarySet_of_restrict U Y F y hy)
  · refine closedExt_isCoherent_of_depth _ _ _ hFU hO (n + 1) (fun y hy => ?_) n (by omega)
    refine le_moduleStalkDepth_unit y (hreg y) (n + 1) ?_
    rw [ringKrullDim_stalk_opens]
    exact h (U.ι y) y.2 (mem_boundarySet_of_restrict U Y F y hy)

/-- **SGA 2 VII.2.3, with `P` corrected**: let `X` be locally noetherian with regular local rings,
`Y` closed, `F` coherent and `P = Y ∩ closure (Supp F - Y)`. If `dim 𝒪_{X,x} ≠ n` for every `x ∈ P`,
that is `n ∉ D(P)`, then `ℰxtⁿ_Y(F, 𝒪_X)` is coherent. (SGA prints `P = Y ∩ Supp F ∩ (X - Y)`, which
is empty; `n` is a natural number here.) -/
theorem closedExt_unit_isCoherent (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (Y : Closeds X) (F : X.Modules) (hF : F.IsCoherent) (n : ℕ)
    (hn : ∀ x ∈ (Y : Set X) ∩ closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ),
      ringKrullDim (X.presheaf.stalk x) ≠ n) :
    ((schemeClosedExt F Y n).obj (SheafOfModules.unit X.ringCatSheaf : X.Modules)).IsCoherent := by
  let P := boundarySet Y F
  have hP : IsClosed P := isClosed_boundarySet Y F
  choose! W hxW hW using fun x (hx : x ∈ P) =>
    exists_nhds_lt_iff hX hP.isLocallyClosed n hn hx
  let O : X.Opens := ⟨Pᶜ, hP.isOpen_compl⟩
  let U : ULift.{u} Bool → X.Opens := fun b => if b.down then
      O ⊔ ⨆ x ∈ {x ∈ P | ringKrullDim (X.presheaf.stalk x) < n}, W x
    else O ⊔ ⨆ x ∈ {x ∈ P | ¬ ringKrullDim (X.presheaf.stalk x) < n}, W x
  refine AlgebraicGeometry.Modules.isCoherent_of_restrict _ U ?_ fun b => ?_
  · rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ P
    · by_cases hlt : ringKrullDim (X.presheaf.stalk x) < n
      · refine Opens.mem_iSup.mpr ⟨⟨true⟩, Or.inr ?_⟩
        exact Opens.mem_iSup.mpr ⟨x, Opens.mem_iSup.mpr ⟨⟨hx, hlt⟩, hxW x hx⟩⟩
      · refine Opens.mem_iSup.mpr ⟨⟨false⟩, Or.inr ?_⟩
        exact Opens.mem_iSup.mpr ⟨x, Opens.mem_iSup.mpr ⟨⟨hx, hlt⟩, hxW x hx⟩⟩
    · exact Opens.mem_iSup.mpr ⟨⟨true⟩, Or.inl hx⟩
  · refine closedExt_unit_restrict_isCoherent hX Y F hF n (U b) ?_
    rcases b with ⟨_ | _⟩
    · refine Or.inr fun x hx hxP => ?_
      obtain hx | hx := hx
      · exact (hx hxP).elim
      · obtain ⟨z, hz⟩ := Opens.mem_iSup.mp hx
        obtain ⟨⟨hzP, hzn⟩, hxz⟩ := Opens.mem_iSup.mp hz
        have h1 : ¬ ringKrullDim (X.presheaf.stalk x) < n := fun h =>
          hzn ((hW z hzP x hxz hxP).mp h)
        have h2 : ringKrullDim (X.presheaf.stalk x) ≠ n := hn x hxP
        obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (X.presheaf.stalk x) = d :=
          have := hX x
          ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
        rw [hd] at h1 h2 ⊢
        have h3 : ¬ d < n := fun h => h1 (by exact_mod_cast h)
        have h4 : d ≠ n := fun h => h2 (by rw [h])
        have h5 : n + 1 ≤ d := by omega
        exact_mod_cast h5
    · refine Or.inl fun x hx hxP => ?_
      obtain hx | hx := hx
      · exact (hx hxP).elim
      · obtain ⟨z, hz⟩ := Opens.mem_iSup.mp hx
        obtain ⟨⟨hzP, hzn⟩, hxz⟩ := Opens.mem_iSup.mp hz
        exact (hW z hzP x hxz hxP).mpr hzn

end SGA.SGA2.ExposeVII
