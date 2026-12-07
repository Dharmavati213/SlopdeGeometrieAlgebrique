/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentSectionsComplex
import SGA.Foundations.Analytic.CoherentFrechet
import SGA.Foundations.Analytic.CoherentAcyclicNear
import SGA.Foundations.Analytic.LocalModelPushforward
import SGA.Foundations.Analytic.ModulesBaseChange

/-!
# Module charts of finitely presented modules on complex analytic spaces

Let `(X, s : X ⟶ Spec ℂ)` be a complex analytic space (`IsAnalyticSpaceOver ℂ X s`) and `M` a
finitely presented `𝒪_X`-module. Near every point `x`, a `ℂ`-linear chart `e : X|_U ≅ D` onto a
local model `D` with ambient open set `Ω ⊆ ℂⁿ` transports `M|_U` to the finitely presented
`𝒪_Ω`-module `N = ι_* e_* (M|_U)` (`ι : D ⟶ Ω` the closed embedding), whose sections over an open
`V ⊆ ℂⁿ` are definitionally the sections of `M` over `U ∩ ψ⁻¹(V)`, `ψ = ι ∘ e`. The structure
`AnalyticGeometry.ModuleChart s M x` records these data together with their compatibilities:
restrictions, the action of constants (the `ℂ`-structure of `CoherentSectionsComplex`), the
action of holomorphic functions on germs (through local ring maps `ℂ{X} → 𝒪_{X,y}`), `H¹`,
closures of relatively compact opens and neighbourhood bases.
`AnalyticGeometry.nonempty_moduleChart`: every point has a module chart.

These charts reduce the Fréchet structure and the compactness of restriction maps on sections of
`M` (Cartan–Serre) to the ambient statements of `SGA.Foundations.Analytic.CoherentFrechet`.

Auxiliary results: direct image along an isomorphism of locally ringed spaces is an equivalence
of module categories and preserves finite presentation
(`LocallyRingedSpace.Modules.isFinitePresentation_pushforward_hom`); the Taylor series of a
constant function is constant (`holomorphicTaylorSeries_holomorphicConst`).

References: Grauert–Remmert, *Coherent analytic sheaves*, 1.5 and 2.5; H. Cartan, J.-P. Serre,
*Un théorème de finitude concernant les variétés analytiques compactes* (1953).
-/

noncomputable section

-- the ring structure on sections of the restricted structure sheaf, and the module structure on
-- sections of a direct image, are only defeq to the expected ones after unfolding
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry Topology MvPowerSeries

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}}

/-- Direct images compose (definitionally). -/
def pushforwardComp {Z : LocallyRingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforward f ⋙ pushforward g ≅ pushforward (f ≫ g) :=
  SheafOfModules.pushforwardComp _ _

variable (X) in
/-- The direct image along the identity is (definitionally) the identity functor. -/
def pushforwardId : pushforward (𝟙 X) ≅ 𝟭 _ :=
  SheafOfModules.pushforwardId _

/-- Direct image along an isomorphism of locally ringed spaces is an equivalence of categories of
modules. -/
def pushforwardEquivalenceOfIso (e : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pushforward e.hom) (pushforward e.inv)
    ((pushforwardId X).symm ≪≫ pushforwardCongr e.hom_inv_id.symm ≪≫
      (pushforwardComp e.hom e.inv).symm)
    (pushforwardComp e.inv e.hom ≪≫ pushforwardCongr e.inv_hom_id ≪≫ pushforwardId Y)

/-- The direct image of a module of finite presentation along an isomorphism of locally ringed
spaces is of finite presentation. -/
lemma isFinitePresentation_pushforward_hom (e : X ≅ Y) (M : X.Modules)
    [M.IsFinitePresentation] : ((pushforward e.hom).obj M).IsFinitePresentation := by
  have := isFinitePresentation_pullback e.inv M
  exact isFinitePresentation_of_iso
    (((pushforwardEquivalenceOfIso e).toAdjunction.leftAdjointUniq
      (pullbackPushforwardAdjunction e.inv)).app M).symm

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace AnalyticGeometry

open LocallyRingedSpace Modules

section Constants

/-- The ring map `R → Γ(X, 𝒪_X)` of a composite `X ⟶ Y ⟶ Spec R`. -/
private lemma structureRingHom_comp_apply {X Y : LocallyRingedSpace.{0}} {R : CommRingCat.{0}}
    (f : X ⟶ Y) (t : Y ⟶ Spec.locallyRingedSpaceObj R) (r : R) :
    structureRingHom (f ≫ t) r = f.c.app (op ⊤) (structureRingHom t r) := by
  simp only [structureRingHom, op_comp]
  rfl

/-- The `ℂ`-structure of a local model is given by the constant sections. -/
private lemma structureRingHom_toSpecField {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : LocalModelData ℂ E) (c : ℂ) :
    structureRingHom D.toSpecField c = D.constSection ⊤ c := by
  have h₂ : toSpecΓ (CommRingCat.of ℂ) ≫
      LocallyRingedSpace.Γ.map (Spec.locallyRingedSpaceMap D.constHom).op =
        D.constHom ≫ toSpecΓ _ :=
    (Spec_Γ_naturality D.constHom).symm
  have h₃ : toSpecΓ _ ≫ LocallyRingedSpace.Γ.map D.toLocallyRingedSpace.toΓSpec.op = 𝟙 _ :=
    D.toLocallyRingedSpace.Γ_Spec_left_triangle
  have h : toSpecΓ (CommRingCat.of ℂ) ≫ LocallyRingedSpace.Γ.map D.toSpecField.op =
      D.constHom :=
    calc _ = (toSpecΓ (CommRingCat.of ℂ) ≫
          LocallyRingedSpace.Γ.map (Spec.locallyRingedSpaceMap D.constHom).op) ≫
            LocallyRingedSpace.Γ.map D.toLocallyRingedSpace.toΓSpec.op := rfl
      _ = D.constHom := by
        rw [h₂]
        erw [Category.assoc, h₃]
        exact Category.comp_id _
  exact congr($h c)

/-- The Taylor series of a constant function is the constant power series. -/
lemma holomorphicTaylorSeries_holomorphicConst {σ : Type} [Fintype σ] {W : Opens (σ → ℂ)}
    (z : W) (c : ℂ) : holomorphicTaylorSeries z (holomorphicConst W c) = algebraMap ℂ _ c := by
  apply (convergentStalkEquiv (z : σ → ℂ)).injective
  rw [convergentStalkEquiv_holomorphicTaylorSeries, convergentStalkEquiv_apply,
    convergentToStalk_apply, germOf_eq_germOf_iff]
  filter_upwards [W.2.mem_nhds z.2] with w hw
  rw [extendByZero_of_mem _ hw]
  exact (MvPowerSeries.tsumEval_C (σ := σ) (z := w - (z : σ → ℂ)) c).symm

end Constants

section Chart

variable {X : LocallyRingedSpace.{0}}

/-- A *module chart* of an `𝒪_X`-module `M` at a point `x` of a complex analytic space
`(X, s : X ⟶ Spec ℂ)`: an open `U ∋ x` of `X` (`ι ⊤`), a map `ψ : X → ℂⁿ` which on `U` is a
closed embedding onto a closed analytic subset of an open `Ω ⊆ ℂⁿ` (a local model), and a
finitely presented module `N` on `Ω` (the direct image of `M|_U`) whose sections over `V ⊆ ℂⁿ`
are the sections of `M` over `ι V = U ∩ ψ⁻¹(V)` (`sec`), compatibly with restrictions, with the
action of constants and of holomorphic functions (on germs, through local ring maps
`φ y : ℂ{X} → 𝒪_{X,y}`), with `H¹`, closures and neighbourhoods. -/
structure ModuleChart (s : X ⟶ specField ℂ) (M : X.Modules) (x : X) where
  /-- The dimension of the ambient space `ℂⁿ`. -/
  n : ℕ
  /-- The ambient open set `Ω ⊆ ℂⁿ`. -/
  Ω : Opens (TopCat.of (Fin n → ℂ))
  /-- The module on `Ω` corresponding to `M`. -/
  N : ((modelSpace ℂ (Fin n → ℂ)).restrict Ω.isOpenEmbedding).Modules
  /-- `N` is of finite presentation. -/
  isFinitePresentation : SheafOfModules.IsFinitePresentation.{0} N
  /-- The chart map (meaningful on `ι ⊤`). -/
  ψ : X → (Fin n → ℂ)
  /-- `ι V = U ∩ ψ⁻¹(V)`. -/
  ι : Opens (Fin n → ℂ) → Opens X
  ι_mono : Monotone ι
  mem_ι : ∀ (V : Opens (Fin n → ℂ)) (y : X), y ∈ ι V ↔ y ∈ ι ⊤ ∧ ψ y ∈ V
  mem_Ω : ∀ y ∈ ι ⊤, ψ y ∈ Ω
  x_mem : x ∈ ι ⊤
  /-- Sections of `N` over `V` are sections of `M` over `ι V`. -/
  sec : ∀ V : Opens (Fin n → ℂ), sectionsOn N V ≃+ M.toAbSheaf.obj.obj (op (ι V))
  /-- `sec` is compatible with restrictions. -/
  sec_restrict : ∀ {V V' : Opens (Fin n → ℂ)} (h : V' ≤ V) (t : sectionsOn N V),
    sec V' (sectionsRestrict N h t) = M.toAbSheaf.obj.map (homOfLE (ι_mono h)).op (sec V t)
  /-- Constant functions act on `N` as the constants of `s` act on `M`. -/
  sec_smul_const : ∀ (V : Opens (Fin n → ℂ)) (c : ℂ) (t : sectionsOn N V),
    sec V (holomorphicSection Ω V (holomorphicConst V c) • t) =
      (letI := sectionsComplexModule s M (ι V); c • sec V t)
  /-- The local ring map `ℂ{X} → 𝒪_{X,y}` (Taylor series at `ψ y` pulled back by the chart). -/
  φ : ∀ y : X, y ∈ ι ⊤ → convergent (Fin n) ℂ →+* X.presheaf.stalk y
  isLocalHom_φ : ∀ (y : X) (hy : y ∈ ι ⊤), IsLocalHom (φ y hy)
  φ_algebraMap : ∀ (y : X) (hy : y ∈ ι ⊤) (c : ℂ),
    φ y hy (algebraMap ℂ _ c) = complexToStalk s y c
  /-- Holomorphic functions act on germs through `φ` and Taylor series at `ψ y`. -/
  germ_smul : ∀ (V : Opens (Fin n → ℂ)) (y : X) (hy : y ∈ ι V) (a : holomorphicFunctions V)
    (t : sectionsOn N V),
    M.presheaf.germ (ι V) y hy (sec V (holomorphicSection Ω V a • t)) =
      φ y ((mem_ι V y).1 hy).1 (holomorphicTaylorSeries ⟨ψ y, ((mem_ι V y).1 hy).2⟩ a) •
        M.presheaf.germ (ι V) y hy (sec V t)
  /-- `H¹` vanishing transfers from `N` to `M`. -/
  H'_one : ∀ V : Opens (Fin n → ℂ),
    Subsingleton (N.toAbSheaf.H' 1 (TopCat.Sheaf.openPreimage Ω V)) →
      Subsingleton (M.toAbSheaf.H' 1 (ι V))
  /-- Preimages of relatively compact opens of `Ω` are relatively compact in `ι V`. -/
  closure_subset : ∀ V V' : Opens (Fin n → ℂ), IsCompact (closure (V' : Set (Fin n → ℂ))) →
    closure (V' : Set (Fin n → ℂ)) ⊆ (V : Set (Fin n → ℂ)) ∩ Ω → closure (ι V' : Set X) ⊆ ι V
  /-- The opens `ι V` form a neighbourhood basis of `x`. -/
  exists_le : ∀ O : Opens X, x ∈ O → ∃ V : Opens (Fin n → ℂ), ψ x ∈ V ∧ ι V ≤ O

attribute [instance] ModuleChart.isFinitePresentation ModuleChart.isLocalHom_φ

end Chart

section Construction

variable {X : LocallyRingedSpace.{0}} {U : Opens X} {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ))
  (e : X.restrict U.isOpenEmbedding ≅ D.toLocallyRingedSpace) (M : X.Modules)

namespace ModuleChart

/-- The module `N = ι_* e_* (M|_U)` on the ambient open `Ω` of the local model `D`, where
`e : U ≅ D` is a chart and `ι : D ⟶ Ω` the closed embedding. -/
abbrev chartModule : D.ambientSpace.Modules :=
  D.pushforward.obj ((pushforward e.hom).obj ((restrictOpenFunctor U).obj M))

/-- `N` is of finite presentation if `M` is. -/
instance [M.IsFinitePresentation] : (chartModule D e M).IsFinitePresentation := by
  have := isFinitePresentation_restrictOpen U M
  have := isFinitePresentation_pushforward_hom e ((restrictOpenFunctor U).obj M)
  exact D.isFinitePresentation_pushforward _

/-- The chart map `X → ℂⁿ` on `U` (extended by `0` outside `U`). -/
def chartMap (y : X) : Fin n → ℂ :=
  open Classical in
  if hy : y ∈ U then ((e.hom.base ⟨y, hy⟩ : D.zeroSet) : Fin n → ℂ) else 0

/-- The open `U ∩ ψ⁻¹(V)` of `X`, for an open `V ⊆ ℂⁿ`. -/
def chartOpen (V : Opens (Fin n → ℂ)) : Opens X :=
  U.isOpenEmbedding.functor.obj ((Opens.map e.hom.base).obj
    ((Opens.map D.toAmbient.base).obj (TopCat.Sheaf.openPreimage D.openU V)))

/-- Sections of `N` over `V` are sections of `M` over `U ∩ ψ⁻¹(V)`. -/
def chartSec (V : Opens (Fin n → ℂ)) :
    sectionsOn (chartModule D e M) V ≃+ M.toAbSheaf.obj.obj (op (chartOpen D e V)) :=
  AddEquiv.refl _

/-- `y ∈ U ∩ ψ⁻¹(V)` iff `y ∈ U` and its image under the chart lies in `V`. -/
lemma mem_chartOpen_iff {V : Opens (Fin n → ℂ)} {y : X} :
    y ∈ chartOpen D e V ↔ ∃ hy : y ∈ U, ((e.hom.base ⟨y, hy⟩ : D.zeroSet) : Fin n → ℂ) ∈ V := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, h, rfl⟩

/-- `ι ⊤ = U`. -/
lemma mem_chartOpen_top_iff {y : X} : y ∈ chartOpen D e ⊤ ↔ y ∈ U :=
  (mem_chartOpen_iff D e).trans ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, trivial⟩⟩

/-- On `U`, the chart map is the chart. -/
lemma chartMap_of_mem {y : X} (hy : y ∈ U) :
    chartMap D e y = ((e.hom.base ⟨y, hy⟩ : D.zeroSet) : Fin n → ℂ) := by
  simp [chartMap, hy]

/-- `ι V = ι ⊤ ∩ ψ⁻¹(V)`. -/
lemma mem_chartOpen_iff' {V : Opens (Fin n → ℂ)} {y : X} :
    y ∈ chartOpen D e V ↔ y ∈ chartOpen D e ⊤ ∧ chartMap D e y ∈ V := by
  rw [mem_chartOpen_iff, mem_chartOpen_top_iff]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, (chartMap_of_mem D e hy).symm ▸ h⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, (chartMap_of_mem D e hy) ▸ h⟩

/-- `ι` is monotone. -/
lemma chartOpen_mono : Monotone (chartOpen D e) := fun V V' h y hy ↦ by
  obtain ⟨hy, h'⟩ := (mem_chartOpen_iff D e).1 hy
  exact (mem_chartOpen_iff D e).2 ⟨hy, h h'⟩

/-- The chart map sends `U` into `Ω`. -/
lemma chartMap_mem_openU {y : X} (hy : y ∈ chartOpen D e ⊤) : chartMap D e y ∈ D.openU := by
  rw [mem_chartOpen_top_iff] at hy
  rw [chartMap_of_mem D e hy]
  exact D.mem_U _

/-- `chartSec` is compatible with restrictions. -/
lemma chartSec_restrict {V V' : Opens (Fin n → ℂ)} (h : V' ≤ V)
    (t : sectionsOn (chartModule D e M) V) :
    chartSec D e M V' (sectionsRestrict (chartModule D e M) h t) =
      M.toAbSheaf.obj.map (homOfLE (chartOpen_mono D e h)).op (chartSec D e M V t) :=
  rfl

/-- The chart `U → Ω`, `u ↦ ι(e(u))`, is a closed embedding. -/
lemma isClosedEmbedding_chart :
    IsClosedEmbedding (fun u : U ↦ D.toAmbient.base (e.hom.base u)) :=
  D.isClosedEmbedding_toAmbient.comp
    (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)).isClosedEmbedding

/-- Relatively compact opens of `Ω` have relatively compact preimages in `U`. -/
lemma closure_chartOpen_subset [T2Space X] {V V' : Opens (Fin n → ℂ)}
    (hc : IsCompact (closure (V' : Set (Fin n → ℂ))))
    (hcl : closure (V' : Set (Fin n → ℂ)) ⊆ (V : Set (Fin n → ℂ)) ∩ D.U) :
    closure (chartOpen D e V' : Set X) ⊆ chartOpen D e V := by
  set K := closure (V' : Set (Fin n → ℂ))
  have hK₁ : IsCompact ((Subtype.val : D.openU → Fin n → ℂ) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact hc
    · intro z hz
      exact ⟨⟨z, (hcl hz).2⟩, rfl⟩
  have hC : IsCompact (Subtype.val ''
      ((fun u : U ↦ D.toAmbient.base (e.hom.base u)) ⁻¹'
        ((Subtype.val : D.openU → _) ⁻¹' K))) :=
    ((isClosedEmbedding_chart D e).isCompact_preimage hK₁).image continuous_subtype_val
  refine (closure_minimal (fun y hy ↦ ?_) hC.isClosed).trans ?_
  · obtain ⟨hy, h⟩ := (mem_chartOpen_iff D e).1 hy
    exact ⟨⟨y, hy⟩, subset_closure h, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (mem_chartOpen_iff D e).2 ⟨u.2, (hcl hu).1⟩

/-- The opens `U ∩ ψ⁻¹(V)` form a basis of neighbourhoods of the points of `U`. -/
lemma exists_chartOpen_le {x : X} (hx : x ∈ U) (O : Opens X) (hxO : x ∈ O) :
    ∃ V : Opens (Fin n → ℂ), chartMap D e x ∈ V ∧ chartOpen D e V ≤ O := by
  obtain ⟨W, hW⟩ := D.exists_preimage_eq
    ((Opens.map e.inv.base).obj (TopCat.Sheaf.openPreimage U O))
  have key : ∀ u : U, e.hom.base u ∈ (Opens.map D.toAmbient.base).obj W ↔ (u : X) ∈ O := by
    intro u
    rw [hW]
    exact (congrArg (· ∈ TopCat.Sheaf.openPreimage U O)
      (LocallyRingedSpace.iso_hom_base_inv_base_apply e u)).to_iff
  refine ⟨D.openU.isOpenEmbedding.functor.obj W, ?_, fun y hy ↦ ?_⟩
  · rw [chartMap_of_mem D e hx]
    exact ⟨D.toAmbient.base (e.hom.base ⟨x, hx⟩), (key ⟨x, hx⟩).2 hxO, rfl⟩
  · obtain ⟨hy, p, hp, hpy⟩ := (mem_chartOpen_iff D e).1 hy
    have : p = D.toAmbient.base (e.hom.base ⟨y, hy⟩) := Subtype.ext hpy
    subst this
    exact (key ⟨y, hy⟩).1 hp

/-- The underlying map of an isomorphism of locally ringed spaces is a closed embedding. -/
lemma isClosedEmbedding_hom_base : IsClosedEmbedding e.hom.base :=
  (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)).isClosedEmbedding

/-- The underlying abelian sheaf of `e_* (M|_U)` is the direct image of that of `M|_U`. -/
lemma toAbSheaf_pushforward_hom :
    ((pushforward e.hom).obj ((restrictOpenFunctor U).obj M)).toAbSheaf =
      (TopCat.Sheaf.abPushforward e.hom.base).obj ((restrictOpenFunctor U).obj M).toAbSheaf :=
  rfl

/-- If `Hⁿ(Ω ∩ V, N) = 0` then `Hⁿ(U ∩ ψ⁻¹(V), M) = 0`. -/
lemma subsingleton_H'_chartOpen (q : ℕ) (V : Opens (Fin n → ℂ))
    (h : Subsingleton
      ((chartModule D e M).toAbSheaf.H' q (TopCat.Sheaf.openPreimage D.openU V))) :
    Subsingleton (M.toAbSheaf.H' q (chartOpen D e V)) := by
  have h₁ := (D.pushforwardH'AddEquiv ((pushforward e.hom).obj ((restrictOpenFunctor U).obj M)) q
    (TopCat.Sheaf.openPreimage D.openU V)).symm.toEquiv.subsingleton
  rw [toAbSheaf_pushforward_hom] at h₁
  have h₂ := (TopCat.Sheaf.closedEmbeddingH'AddEquiv (isClosedEmbedding_hom_base D e)
      ((restrictOpenFunctor U).obj M).toAbSheaf q
      ((Opens.map D.toAmbient.base).obj
        (TopCat.Sheaf.openPreimage D.openU V))).symm.toEquiv.subsingleton
  exact (restrictOpenH'AddEquiv U M q _).toEquiv.subsingleton

/-- The closed embedding `Z(D) ⟶ Ω` maps constant functions to constant sections. -/
private lemma toAmbient_c_app_holomorphicConst (V : Opens (Fin n → ℂ)) (c : ℂ) :
    D.toAmbient.c.app (op (TopCat.Sheaf.openPreimage D.openU V))
      (holomorphicSection D.openU V (holomorphicConst V c)) = D.constSection _ c := by
  apply Subtype.ext
  funext z
  refine (D.toAmbient_c_app_apply _ _ z).trans ?_
  refine D.classOf_congr' _ _ ?_
  filter_upwards [(D.ambientImage _).2.mem_nhds (D.mem_ambientImage_of_mem_preimage z.2)]
    with w hw
  rw [D.ambientFun_of_mem _ hw]
  rfl

variable {s : X ⟶ specField ℂ} in
/-- The chart maps constant sections of `D` to the constants `c` of the `ℂ`-structure `s`. -/
private lemma hom_c_app_constSection
    (he : e.hom ≫ D.toSpecField = X.ofRestrict U.isOpenEmbedding ≫ s)
    (V : Opens (Fin n → ℂ)) (c : ℂ) :
    e.hom.c.app (op ((Opens.map D.toAmbient.base).obj (TopCat.Sheaf.openPreimage D.openU V)))
      (D.constSection _ c) = complexToSections s (chartOpen D e V) c := by
  have h₁ : D.constSection ((Opens.map D.toAmbient.base).obj
      (TopCat.Sheaf.openPreimage D.openU V)) c =
      D.presheaf.map (homOfLE le_top).op (D.constSection ⊤ c) := rfl
  have h₂ : e.hom.c.app (op ⊤) (D.constSection ⊤ c) =
      (X.ofRestrict U.isOpenEmbedding).c.app (op ⊤) (structureRingHom s c) := by
    rw [← structureRingHom_toSpecField, ← structureRingHom_comp_apply, he,
      structureRingHom_comp_apply]
  rw [h₁]
  have hle : (Opens.map D.toAmbient.base).obj (TopCat.Sheaf.openPreimage D.openU V) ≤ ⊤ :=
    le_top
  have h₃ := ConcreteCategory.congr_hom (e.hom.c.naturality (homOfLE hle).op)
    (D.constSection ⊤ c)
  simp only [ConcreteCategory.comp_apply] at h₃
  erw [h₃]
  erw [h₂]
  have key : ∀ {W₁ W₂ W₃ : (Opens X)ᵒᵖ} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (k : W₁ ⟶ W₃)
      (r : X.presheaf.obj W₁), X.presheaf.map g (X.presheaf.map f r) = X.presheaf.map k r := by
    intro W₁ W₂ W₃ f g k r
    rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
    rfl
  exact key _ _ _ _

variable {s : X ⟶ specField ℂ} in
/-- The chart maps the constant function `c` on `V ⊆ ℂⁿ` to the constant `c` of `s`. -/
lemma chart_c_app_holomorphicConst
    (he : e.hom ≫ D.toSpecField = X.ofRestrict U.isOpenEmbedding ≫ s)
    (V : Opens (Fin n → ℂ)) (c : ℂ) :
    (e.hom ≫ D.toAmbient).c.app (op (TopCat.Sheaf.openPreimage D.openU V))
      (holomorphicSection D.openU V (holomorphicConst V c)) =
        complexToSections s (chartOpen D e V) c := by
  erw [LocallyRingedSpace.comp_c_app, ConcreteCategory.comp_apply,
    toAmbient_c_app_holomorphicConst]
  exact hom_c_app_constSection D e he V c

variable {s : X ⟶ specField ℂ} in
/-- Constant holomorphic functions act on sections of `N` as the constants of `s` on sections
of `M`. -/
lemma chartSec_smul_const (he : e.hom ≫ D.toSpecField = X.ofRestrict U.isOpenEmbedding ≫ s)
    (V : Opens (Fin n → ℂ)) (c : ℂ) (t : sectionsOn (chartModule D e M) V) :
    chartSec D e M V (holomorphicSection D.openU V (holomorphicConst V c) • t) =
      (letI := sectionsComplexModule s M (chartOpen D e V); c • chartSec D e M V t) := by
  rw [complex_smul_def, ← chart_c_app_holomorphicConst D e he V c]
  rfl

/-- The ring map `ℂ{X} → 𝒪_{X,y}` of the chart at a point `y ∈ U`: Taylor series at `ψ(y)`
pulled back along the chart. -/
def chartStalkHom (y : X) (hy : y ∈ U) : convergent (Fin n) ℂ →+* X.presheaf.stalk y :=
  (X.restrictStalkIso U.isOpenEmbedding ⟨y, hy⟩).hom.hom.comp
    (((e.hom ≫ D.toAmbient).stalkMap ⟨y, hy⟩).hom.comp
      (convergentToStalkRestrict D.openU ((e.hom ≫ D.toAmbient).base ⟨y, hy⟩)))

/-- The ring map of the chart at `y` is local. -/
instance isLocalHom_chartStalkHom (y : X) (hy : y ∈ U) :
    IsLocalHom (chartStalkHom D e y hy) := by
  have h₁ := isLocalHom_of_isIso (X.restrictStalkIso U.isOpenEmbedding ⟨y, hy⟩).hom
  have h₂ := isLocalHom_of_isIso ((modelSpace ℂ (Fin n → ℂ)).restrictStalkIso
    D.openU.isOpenEmbedding ((e.hom ≫ D.toAmbient).base ⟨y, hy⟩)).inv
  have h₃ : IsLocalHom (convergentStalkEquiv
    ((e.hom ≫ D.toAmbient).base ⟨y, hy⟩).1).toRingHom :=
    ⟨fun a ha ↦ (MulEquiv.isUnit_map (convergentStalkEquiv _)).mp ha⟩
  have h₄ : IsLocalHom ((e.hom ≫ D.toAmbient).stalkMap ⟨y, hy⟩).hom :=
    (e.hom ≫ D.toAmbient).prop _
  unfold chartStalkHom convergentToStalkRestrict
  infer_instance

/-- The germ at `y` of the pullback along the chart of a holomorphic function `a` on `V` is the
image of the Taylor series of `a` at `ψ(y)`. -/
lemma germ_chart_c_app_holomorphicSection {V : Opens (Fin n → ℂ)} {y : X}
    (hy : y ∈ chartOpen D e V) (a : holomorphicFunctions V) :
    X.presheaf.germ (chartOpen D e V) y hy
        ((e.hom ≫ D.toAmbient).c.app (op (TopCat.Sheaf.openPreimage D.openU V))
          (holomorphicSection D.openU V a)) =
      chartStalkHom D e y ((mem_chartOpen_iff D e).1 hy).1
        (holomorphicTaylorSeries ⟨chartMap D e y, ((mem_chartOpen_iff' D e).1 hy).2⟩ a) := by
  obtain ⟨hyU, hyV⟩ := (mem_chartOpen_iff D e).1 hy
  have hpt : (⟨chartMap D e y, ((mem_chartOpen_iff' D e).1 hy).2⟩ : V) =
      ⟨(((e.hom ≫ D.toAmbient).base ⟨y, hyU⟩).1 : Fin n → ℂ), hyV⟩ :=
    Subtype.ext (chartMap_of_mem D e hyU)
  rw [hpt]
  have h₁ := X.restrictStalkIso_hom_eq_germ_apply U.isOpenEmbedding
    ((Opens.map (e.hom ≫ D.toAmbient).base).obj (TopCat.Sheaf.openPreimage D.openU V))
    ⟨y, hyU⟩ hyV ((e.hom ≫ D.toAmbient).c.app (op (TopCat.Sheaf.openPreimage D.openU V))
      (holomorphicSection D.openU V a))
  have h₂ := LocallyRingedSpace.stalkMap_germ_apply (e.hom ≫ D.toAmbient)
    (TopCat.Sheaf.openPreimage D.openU V) ⟨y, hyU⟩ hyV (holomorphicSection D.openU V a)
  have h₃ := germ_holomorphicSection D.openU a ((e.hom ≫ D.toAmbient).base ⟨y, hyU⟩) hyV
  refine h₁.symm.trans ?_
  rw [← h₂, h₃]
  rfl

/-- Holomorphic functions act on germs of sections of `N` through `chartStalkHom`. -/
lemma germ_chartSec_smul {V : Opens (Fin n → ℂ)} {y : X} (hy : y ∈ chartOpen D e V)
    (a : holomorphicFunctions V) (t : sectionsOn (chartModule D e M) V) :
    M.presheaf.germ (chartOpen D e V) y hy
        (chartSec D e M V (holomorphicSection D.openU V a • t)) =
      chartStalkHom D e y ((mem_chartOpen_iff D e).1 hy).1
          (holomorphicTaylorSeries ⟨chartMap D e y, ((mem_chartOpen_iff' D e).1 hy).2⟩ a) •
        M.presheaf.germ (chartOpen D e V) y hy (chartSec D e M V t) := by
  rw [← germ_chart_c_app_holomorphicSection D e hy a]
  exact LocallyRingedSpace.Modules.germ_smul M y (chartOpen D e V) hy _ _

variable {s : X ⟶ specField ℂ} in
/-- The ring map of the chart at `y` is compatible with the constants. -/
lemma chartStalkHom_algebraMap
    (he : e.hom ≫ D.toSpecField = X.ofRestrict U.isOpenEmbedding ≫ s)
    (y : X) (hy : y ∈ U) (c : ℂ) :
    chartStalkHom D e y hy (algebraMap ℂ _ c) = complexToStalk s y c := by
  have hy' : y ∈ chartOpen D e ⊤ := (mem_chartOpen_top_iff D e).2 hy
  rw [← holomorphicTaylorSeries_holomorphicConst
    (⟨chartMap D e y, ((mem_chartOpen_iff' D e).1 hy').2⟩ : (⊤ : Opens (Fin n → ℂ))) c,
    ← germ_chart_c_app_holomorphicSection D e hy', chart_c_app_holomorphicConst D e he,
    germ_complexToSections]

end ModuleChart

end Construction

section Existence

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ}

/-- The module chart given by a `ℂ`-linear isomorphism `e : X|_U ≅ D` with a local model. -/
def ModuleChart.ofLocalModel [T2Space X] (M : X.Modules)
    [SheafOfModules.IsFinitePresentation.{0} M]
    {x : X} {U : Opens X} (hx : x ∈ U) {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ))
    (e : X.restrict U.isOpenEmbedding ≅ D.toLocallyRingedSpace)
    (he : e.hom ≫ D.toSpecField = X.ofRestrict U.isOpenEmbedding ≫ s) : ModuleChart s M x where
  n := n
  Ω := D.openU
  N := ModuleChart.chartModule D e M
  isFinitePresentation := inferInstance
  ψ := ModuleChart.chartMap D e
  ι := ModuleChart.chartOpen D e
  ι_mono := ModuleChart.chartOpen_mono D e
  mem_ι _ _ := ModuleChart.mem_chartOpen_iff' D e
  mem_Ω _ hy := ModuleChart.chartMap_mem_openU D e hy
  x_mem := (ModuleChart.mem_chartOpen_top_iff D e).2 hx
  sec := ModuleChart.chartSec D e M
  sec_restrict h t := ModuleChart.chartSec_restrict D e M h t
  sec_smul_const V c t := ModuleChart.chartSec_smul_const D e M he V c t
  φ y hy := ModuleChart.chartStalkHom D e y ((ModuleChart.mem_chartOpen_top_iff D e).1 hy)
  isLocalHom_φ y _ := ModuleChart.isLocalHom_chartStalkHom D e y _
  φ_algebraMap y _ c := ModuleChart.chartStalkHom_algebraMap D e he y _ c
  germ_smul _ _ hy a t := ModuleChart.germ_chartSec_smul D e M hy a t
  H'_one V h := ModuleChart.subsingleton_H'_chartOpen D e M 1 V h
  closure_subset _ _ hc hcl := ModuleChart.closure_chartOpen_subset D e hc hcl
  exists_le O hxO := ModuleChart.exists_chartOpen_le D e hx O hxO

/-- Every finitely presented module on a complex analytic space has a module chart at every
point. -/
theorem nonempty_moduleChart (hX : IsAnalyticSpaceOver ℂ X s) [T2Space X] (M : X.Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] (x : X) : Nonempty (ModuleChart s M x) := by
  obtain ⟨U, hxU, n, D, e, he⟩ := hX x
  exact ⟨ModuleChart.ofLocalModel M hxU D e he⟩

end Existence

end AnalyticGeometry
