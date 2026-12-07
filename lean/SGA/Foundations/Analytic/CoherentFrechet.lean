/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentTheoremBBox
import SGA.Foundations.Analytic.CoherentClosure
import SGA.Foundations.Analytic.FrechetQuotient
import SGA.Foundations.Analytic.HolomorphicFrechetCoeff
import SGA.Foundations.Analytic.HolomorphicFrechetMontel

/-!
# Fréchet spaces of sections of coherent analytic sheaves

Let `Ω ⊆ ℂ^σ` be open and `M` a module over the structure sheaf of the open subspace `Ω` of the
model space `ℂ^σ` (for instance a coherent sheaf). For an open `W ⊆ ℂ^σ` write `M(W)` for the
sections of `M` over `W ∩ Ω`. A *presentation of `M(W)`*
(`AnalyticGeometry.SectionPresentation M W`) is a finite family `g₁, …, g_r ∈ M(W)` such that
every section of `M` over `W` is `∑ aᵢ gᵢ` with `aᵢ ∈ 𝒪(W)`. For a coherent `M`, an epimorphism
`𝒪^r ↠ M` gives presentations of `M(P)` for all small open boxes `P`
(`AnalyticGeometry.exists_nhds_forall_openBox_sectionPresentation`, from Theorem B on small
boxes). For such a presentation `p`:

* `p.map : 𝒪(W)^r → M(W)`, `a ↦ ∑ aᵢ gᵢ`, is onto, and its kernel `p.ker` is a closed subspace of
  the Fréchet space `𝒪(W)^r` (`SectionPresentation.isClosed_ker`). More generally, for any finite
  family of sections `gᵢ ∈ M(W)` the relations `∑ aᵢ gᵢ = 0` with `aᵢ ∈ 𝒪(W)` form a closed
  subspace (`AnalyticGeometry.isClosed_setOf_sum_smul_eq_zero`): `∑ aᵢ gᵢ = 0` iff at every point
  `y` the germs of the `aᵢ` are a relation between the germs of the `gᵢ`
  (`AnalyticGeometry.sum_smul_eq_zero_iff_germ`); through the Taylor series at `y`
  (`AnalyticGeometry.holomorphicTaylorSeries`) this is a submodule of `ℂ{X}^r`, closed for
  coefficientwise convergence by Cartan's closure theorem (`AnalyticGeometry.mem_of_tendsto_coeff`),
  and convergence in `𝒪(W)` implies coefficientwise convergence.
* Hence `p.Space := 𝒪(W)^r ⧸ p.ker` is a Fréchet space (complete, metrizable, Hausdorff, locally
  convex), and `p.equiv : p.Space ≃+ M(W)`; it is `ℂ`-linear for the action of `ℂ` on `M(W)`
  by constant functions (`SectionPresentation.equiv_smul`).
* Restriction `M(W) → M(W')` for `W' ⊆ W` is continuous for any presentations `p` of `M(W)` and
  `q` of `M(W')` (`SectionPresentation.restrictCLM`), and it is a compact operator when the
  closure of `W'` is a compact subset of `W` (`SectionPresentation.isCompactOperator_restrictCLM`,
  Montel's theorem). For `W' = W` this shows that the Fréchet structure does not depend on the
  presentation (`SectionPresentation.spaceEquiv`, `SectionPresentation.coinduced_map_eq`).

These are the spaces to which L. Schwartz's theorem is applied in the proof of the Cartan–Serre
finiteness theorem; intersections of open boxes are open boxes (`openBox_inter_openBox`). Arbitrary
opens are treated in `SGA.Foundations.Analytic.CoherentFrechetOpen`.

References: Grauert–Remmert, *Theory of Stein spaces*, Chapter V, §6; Gunning–Rossi, *Analytic
functions of several complex variables*, VIII.A; H. Cartan, *Séminaire* 1951/52, exposé XIX;
J.-P. Serre, *Un théorème de dualité*, §2.
-/

noncomputable section

-- the ring structure on sections of the restricted structure sheaf is only defeq to that of
-- `analyticSections` after unfolding
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry Topology Filter Set MvPowerSeries

namespace AnalyticGeometry

open LocallyRingedSpace Modules

variable {σ : Type} [Fintype σ]

/-! ### Closedness of conditions on Taylor series -/

/-- **Cartan's closure theorem** in `𝒪(W)^ι`: for a point `x ∈ W` and a submodule `N` of
`ℂ{X}^ι`, the vectors of holomorphic functions whose Taylor series at `x` lie in `N` form a closed
subset of the Fréchet space `𝒪(W)^ι`. -/
theorem isClosed_setOf_holomorphicTaylorSeries_mem {W : Opens (σ → ℂ)} {ι : Type*} [Finite ι]
    (x : W) (N : Submodule (convergent σ ℂ) (ι → convergent σ ℂ)) :
    IsClosed {f : ι → holomorphicFunctions W | (fun i ↦ holomorphicTaylorSeries x (f i)) ∈ N} := by
  refine IsSeqClosed.isClosed fun F G hF hlim ↦ ?_
  exact mem_of_tendsto_coeff N hF fun i α ↦ tendsto_coeff_holomorphicTaylorSeries_pi hlim x i α

/-! ### Constant functions -/

/-- The constant holomorphic function `c` on `W`. -/
def holomorphicConst (W : Opens (σ → ℂ)) (c : ℂ) : holomorphicFunctions W :=
  (holomorphicFunctionsEquiv W).symm (algebraMap ℂ (analyticSections ℂ W) c)

@[simp] lemma holomorphicConst_apply (W : Opens (σ → ℂ)) (c : ℂ) (x : W) :
    (holomorphicConst W c : C(W, ℂ)) x = c :=
  rfl

lemma holomorphicMul_holomorphicConst {W : Opens (σ → ℂ)} (c : ℂ) (f : holomorphicFunctions W) :
    holomorphicMul (holomorphicConst W c) f = c • f :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-! ### Sections of the structure sheaf of an open subspace -/

variable (Ω : Opens (TopCat.of (σ → ℂ)))

omit [Fintype σ] in
/-- The image in `ℂ^σ` of the preimage in `Ω` of an open `W ⊆ ℂ^σ` is contained in `W`. -/
lemma openImage_openPreimage_le (W : Opens (σ → ℂ)) :
    (Ω.isOpenEmbedding.functor.obj (TopCat.Sheaf.openPreimage Ω W) : Opens (σ → ℂ)) ≤ W := by
  rintro _ ⟨z, hz, rfl⟩
  exact hz

/-- A holomorphic function on `W ⊆ ℂ^σ` as a section over `W ∩ Ω` of the structure sheaf of the
open subspace `Ω` of `ℂ^σ`. -/
def holomorphicSection (W : Opens (σ → ℂ)) :
    holomorphicFunctions W →+
      ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.obj
        (op (TopCat.Sheaf.openPreimage Ω W)) where
  toFun f := analyticRestrict (openImage_openPreimage_le Ω W) (holomorphicFunctionsEquiv W f)
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]

lemma holomorphicSection_holomorphicMul (W : Opens (σ → ℂ)) (f g : holomorphicFunctions W) :
    holomorphicSection Ω W (holomorphicMul f g) =
      holomorphicSection Ω W f * holomorphicSection Ω W g :=
  rfl

lemma holomorphicSection_smul (W : Opens (σ → ℂ)) (c : ℂ) (f : holomorphicFunctions W) :
    holomorphicSection Ω W (c • f) =
      holomorphicSection Ω W (holomorphicConst W c) * holomorphicSection Ω W f := by
  rw [← holomorphicMul_holomorphicConst]
  rfl

/-- If `W ⊆ Ω`, every section of the structure sheaf of `Ω` over `W` is a holomorphic function
on `W`. -/
lemma holomorphicSection_surjective {W : Opens (σ → ℂ)} (hW : W ≤ Ω) :
    Function.Surjective (holomorphicSection Ω W) := by
  intro s
  have hmem : ∀ z : W, (z : σ → ℂ) ∈
      (Ω.isOpenEmbedding.functor.obj (TopCat.Sheaf.openPreimage Ω W) : Opens (σ → ℂ)) :=
    fun z ↦ ⟨⟨z, hW z.2⟩, z.2, rfl⟩
  let g : analyticSections ℂ W := ⟨fun z ↦ s.1 ⟨z, hmem z⟩, fun z ↦ (s.2 ⟨z, hmem z⟩).congr
    (extendByZero_eventuallyEq (Opens.isOpen _) (openImage_openPreimage_le Ω W)
      (fun z : W ↦ s.1 ⟨z, hmem z⟩) s.1 (fun _ ↦ rfl) (hmem z))⟩
  exact ⟨(holomorphicFunctionsEquiv W).symm g, rfl⟩

/-- Restriction of sections corresponds to restriction of holomorphic functions. -/
lemma map_holomorphicSection {W W' : Opens (σ → ℂ)} (h : W' ≤ W) (f : holomorphicFunctions W) :
    ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.map
        (homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone h)).op
        (holomorphicSection Ω W f) =
      holomorphicSection Ω W' (holomorphicRestrict h f) :=
  rfl

/-- The ring map `ℂ{X} → 𝒪_{Ω,y}` identifying convergent power series centred at `y` with germs
of holomorphic functions at `y`. -/
def convergentToStalkRestrict (y : Ω) :
    convergent σ ℂ →+* ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.stalk y :=
  ((modelSpace ℂ (σ → ℂ)).restrictStalkIso Ω.isOpenEmbedding y).inv.hom.comp
    (convergentStalkEquiv (y : σ → ℂ)).toRingHom

/-- The germ at `y` of a holomorphic function is its Taylor series at `y`. -/
lemma germ_holomorphicSection {W : Opens (σ → ℂ)} (f : holomorphicFunctions W) (y : Ω)
    (hy : y ∈ TopCat.Sheaf.openPreimage Ω W) :
    ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.germ _ y hy
        (holomorphicSection Ω W f) =
      convergentToStalkRestrict Ω y (holomorphicTaylorSeries ⟨y, hy⟩ f) := by
  rw [← LocallyRingedSpace.restrictStalkIso_inv_eq_germ_apply]
  unfold convergentToStalkRestrict
  rw [RingHom.comp_apply]
  congr 1
  change (analyticPresheaf ℂ (σ → ℂ)).germ
      (Ω.isOpenEmbedding.functor.obj (TopCat.Sheaf.openPreimage Ω W)) (y : σ → ℂ) ⟨y, hy, rfl⟩
      (holomorphicSection Ω W f) =
    convergentStalkEquiv ((⟨y, hy⟩ : W) : σ → ℂ) (holomorphicTaylorSeries ⟨y, hy⟩ f)
  rw [convergentStalkEquiv_holomorphicTaylorSeries, germ_eq_germOf]
  exact germOf_congr _ (extendByZero_eventuallyEq (Opens.isOpen _) (openImage_openPreimage_le Ω W)
    _ _ (fun _ ↦ rfl) ⟨y, hy, rfl⟩)

/-! ### Presentations of modules of sections -/

variable {Ω}

/-- The sections `M(W)` of a module `M` over the open subspace `Ω` of `ℂ^σ`, over an open
`W ⊆ ℂ^σ` (that is, over `W ∩ Ω`). -/
abbrev sectionsOn (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    (W : Opens (σ → ℂ)) : Type :=
  M.presheaf.obj (op (TopCat.Sheaf.openPreimage Ω W))

/-- The restriction `M(W) → M(W')` for `W' ⊆ W`. -/
def sectionsRestrict (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    {W W' : Opens (σ → ℂ)} (h : W' ≤ W) : sectionsOn M W →+ sectionsOn M W' :=
  (M.presheaf.map (homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone h)).op).hom

@[simp] lemma sectionsRestrict_refl
    (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules) {W : Opens (σ → ℂ)}
    (s : sectionsOn M W) : sectionsRestrict M (le_refl W) s = s := by
  change (M.presheaf.map (𝟙 (op (TopCat.Sheaf.openPreimage Ω W)))).hom s = s
  rw [M.presheaf.map_id]
  rfl

lemma sectionsRestrict_sectionsRestrict
    (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    {W W' W'' : Opens (σ → ℂ)} (h : W' ≤ W) (h' : W'' ≤ W') (s : sectionsOn M W) :
    sectionsRestrict M h' (sectionsRestrict M h s) = sectionsRestrict M (h'.trans h) s := by
  change (M.presheaf.map _ ≫ M.presheaf.map _).hom s = _
  rw [← M.presheaf.map_comp]
  rfl

lemma sectionsRestrict_smul (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    {W W' : Opens (σ → ℂ)} (h : W' ≤ W) (f : holomorphicFunctions W) (s : sectionsOn M W) :
    sectionsRestrict M h (holomorphicSection Ω W f • s) =
      holomorphicSection Ω W' (holomorphicRestrict h f) • sectionsRestrict M h s := by
  change M.val.map (homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone h)).op
    (holomorphicSection Ω W f • s) = _
  rw [PresheafOfModules.map_smul]
  rfl

/-! ### Relations with holomorphic coefficients form a closed subspace -/

section Relations

variable {M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules} {W : Opens (σ → ℂ)}
  {ι : Type*} [Fintype ι]

/-- `∑ aᵢ gᵢ = 0` for holomorphic `aᵢ` iff at every point the germs of the `aᵢ` are a relation
between the germs of the `gᵢ`. -/
theorem sum_smul_eq_zero_iff_germ (g : ι → sectionsOn M W) (a : ι → holomorphicFunctions W) :
    ∑ i, holomorphicSection Ω W (a i) • g i = 0 ↔
      ∀ (y : Ω) (hy : y ∈ TopCat.Sheaf.openPreimage Ω W),
        (fun i ↦ ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.germ _ y hy
          (holomorphicSection Ω W (a i))) ∈ M.stalkRelations g y hy := by
  simp only [mem_stalkRelations]
  constructor
  · intro h y hy
    rw [← germ_sum_smul, h, map_zero]
  · intro h
    refine M.section_ext_germ fun y hy ↦ ?_
    rw [germ_sum_smul, h y hy, map_zero]

variable (M) in
/-- The relations between the germs at `y` of finitely many sections, as a submodule of `ℂ{X}^ι`
(power series centred at `y`). -/
def stalkRelationsTaylor (g : ι → sectionsOn M W) (y : Ω)
    (hy : y ∈ TopCat.Sheaf.openPreimage Ω W) :
    Submodule (convergent σ ℂ) (ι → convergent σ ℂ) where
  carrier := {c | (fun i ↦ convergentToStalkRestrict Ω y (c i)) ∈ M.stalkRelations g y hy}
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Pi.add_apply, map_add] at ha hb ⊢
    exact add_mem ha hb
  zero_mem' := by
    simp only [mem_ofPred_eq, Pi.zero_apply, map_zero]
    exact zero_mem _
  smul_mem' c a ha := by
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul] at ha ⊢
    exact Submodule.smul_mem _ (convergentToStalkRestrict Ω y c) ha

/-- `∑ aᵢ gᵢ = 0` for holomorphic `aᵢ` iff at every point the Taylor series of the `aᵢ` are a
relation between the germs of the `gᵢ`. -/
theorem sum_smul_eq_zero_iff_holomorphicTaylorSeries (g : ι → sectionsOn M W)
    (a : ι → holomorphicFunctions W) :
    ∑ i, holomorphicSection Ω W (a i) • g i = 0 ↔
      ∀ (y : Ω) (hy : y ∈ TopCat.Sheaf.openPreimage Ω W),
        (fun i ↦ holomorphicTaylorSeries ⟨y, hy⟩ (a i)) ∈ stalkRelationsTaylor M g y hy := by
  rw [sum_smul_eq_zero_iff_germ]
  simp only [germ_holomorphicSection]
  rfl

/-- **The relations with holomorphic coefficients between finitely many sections of `M` over `W`
form a closed subspace of `𝒪(W)^ι`**: a locally uniform limit of vectors of holomorphic functions
whose germs are relations between the germs of the `gᵢ` has the same property (Cartan's closure
theorem `AnalyticGeometry.mem_of_tendsto_coeff`). -/
theorem isClosed_setOf_sum_smul_eq_zero (g : ι → sectionsOn M W) :
    IsClosed {a : ι → holomorphicFunctions W | ∑ i, holomorphicSection Ω W (a i) • g i = 0} := by
  have : {a : ι → holomorphicFunctions W | ∑ i, holomorphicSection Ω W (a i) • g i = 0} =
      ⋂ (y : Ω), ⋂ (hy : y ∈ TopCat.Sheaf.openPreimage Ω W),
        {a | (fun i ↦ holomorphicTaylorSeries ⟨y, hy⟩ (a i)) ∈ stalkRelationsTaylor M g y hy} := by
    ext a
    simp only [mem_iInter, mem_ofPred_eq]
    exact sum_smul_eq_zero_iff_holomorphicTaylorSeries g a
  rw [this]
  exact isClosed_iInter fun y ↦ isClosed_iInter fun hy ↦
    isClosed_setOf_holomorphicTaylorSeries_mem _ _

end Relations

/-- A **presentation of the sections** of `M` over an open `W ⊆ ℂ^σ`: finitely many sections
`g₁, …, g_r ∈ M(W)` such that every section of `M` over `W` is `∑ aᵢ gᵢ` with `aᵢ ∈ 𝒪(W)`.
For a coherent `M` and a small open box `W`, the images of the basis sections under a local
presentation `𝒪^r ↠ M` form one (`exists_nhds_forall_openBox_sectionPresentation`). -/
structure SectionPresentation (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    (W : Opens (σ → ℂ)) where
  /-- The number of generators. -/
  r : ℕ
  /-- The generators. -/
  gen : Fin r → sectionsOn M W
  exists_eq_sum : ∀ s : sectionsOn M W, ∃ a : Fin r → holomorphicFunctions W,
    s = ∑ i, holomorphicSection Ω W (a i) • gen i

namespace SectionPresentation

variable {M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules} {W : Opens (σ → ℂ)}
  (p : SectionPresentation M W)

/-- Sections generating `M(W)` over the ring of sections of the structure sheaf form a
presentation of `M(W)` when `W ⊆ Ω`. -/
def ofGenerators (hW : W ≤ Ω) {r : ℕ} (g : Fin r → sectionsOn M W)
    (hg : ∀ s : sectionsOn M W, ∃ a : Fin r →
      ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.obj
        (op (TopCat.Sheaf.openPreimage Ω W)), s = ∑ i, a i • g i) :
    SectionPresentation M W where
  r := r
  gen := g
  exists_eq_sum s := by
    obtain ⟨a, rfl⟩ := hg s
    choose b hb using fun i ↦ holomorphicSection_surjective Ω hW (a i)
    exact ⟨b, by simp only [hb]⟩

/-- The map `𝒪(W)^r → M(W)`, `a ↦ ∑ aᵢ gᵢ`. -/
def map : (Fin p.r → holomorphicFunctions W) →+ sectionsOn M W where
  toFun a := ∑ i, holomorphicSection Ω W (a i) • p.gen i
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

lemma map_apply (a : Fin p.r → holomorphicFunctions W) :
    p.map a = ∑ i, holomorphicSection Ω W (a i) • p.gen i :=
  rfl

lemma map_surjective : Function.Surjective p.map := fun s ↦
  let ⟨a, ha⟩ := p.exists_eq_sum s
  ⟨a, ha.symm⟩

lemma map_holomorphicMul (k : holomorphicFunctions W) (a : Fin p.r → holomorphicFunctions W) :
    p.map (fun i ↦ holomorphicMul k (a i)) = holomorphicSection Ω W k • p.map a := by
  simp only [map_apply, holomorphicSection_holomorphicMul, mul_smul, Finset.smul_sum]

lemma map_smul (c : ℂ) (a : Fin p.r → holomorphicFunctions W) :
    p.map (c • a) = holomorphicSection Ω W (holomorphicConst W c) • p.map a := by
  rw [← map_holomorphicMul]
  congr 1

/-- The kernel of `p.map`, a `ℂ`-subspace of `𝒪(W)^r`. -/
def ker : Submodule ℂ (Fin p.r → holomorphicFunctions W) where
  carrier := {a | p.map a = 0}
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero p.map
  smul_mem' c a ha := by
    simp only [mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, smul_zero]

lemma mem_ker {a : Fin p.r → holomorphicFunctions W} : a ∈ p.ker ↔ p.map a = 0 :=
  Iff.rfl

/-- A vector of holomorphic functions lies in the kernel of `p.map` iff at every point its germs
are a relation between the germs of the generators. -/
theorem mem_ker_iff_germ {a : Fin p.r → holomorphicFunctions W} :
    a ∈ p.ker ↔ ∀ (y : Ω) (hy : y ∈ TopCat.Sheaf.openPreimage Ω W),
      (fun i ↦ ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.germ _ y hy
        (holomorphicSection Ω W (a i))) ∈ M.stalkRelations p.gen y hy :=
  sum_smul_eq_zero_iff_germ p.gen a

/-- **The kernel of a presentation is closed**: a locally uniform limit of vectors of holomorphic
functions whose germs are relations between the germs of the generators has the same property
(Cartan's closure theorem). -/
theorem isClosed_ker : IsClosed (p.ker : Set (Fin p.r → holomorphicFunctions W)) :=
  isClosed_setOf_sum_smul_eq_zero p.gen

/-! ### The Fréchet space of a presentation -/

/-- The Fréchet space `𝒪(W)^r ⧸ ker p.map` of a presentation `p` of `M(W)`; it is identified with
`M(W)` by `p.equiv`. -/
def Space : Type :=
  (Fin p.r → holomorphicFunctions W) ⧸ p.ker

instance : AddCommGroup p.Space :=
  inferInstanceAs (AddCommGroup ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : Module ℂ p.Space :=
  inferInstanceAs (Module ℂ ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : Module ℝ p.Space :=
  inferInstanceAs (Module ℝ ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : IsScalarTower ℝ ℂ p.Space :=
  inferInstanceAs (IsScalarTower ℝ ℂ ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : TopologicalSpace p.Space :=
  inferInstanceAs (TopologicalSpace ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : IsTopologicalAddGroup p.Space :=
  inferInstanceAs (IsTopologicalAddGroup ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : ContinuousSMul ℂ p.Space :=
  inferInstanceAs (ContinuousSMul ℂ ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : ContinuousSMul ℝ p.Space :=
  IsScalarTower.continuousSMul ℂ

instance : FirstCountableTopology p.Space :=
  inferInstanceAs
    (FirstCountableTopology ((Fin p.r → holomorphicFunctions W) ⧸ p.ker.toAddSubgroup))

instance : T2Space p.Space :=
  have : IsClosed (p.ker : Set (Fin p.r → holomorphicFunctions W)) := p.isClosed_ker
  inferInstanceAs (T2Space ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

instance : LocallyConvexSpace ℝ p.Space :=
  inferInstanceAs (LocallyConvexSpace ℝ ((Fin p.r → holomorphicFunctions W) ⧸ p.ker))

/-- The uniform structure of the topological additive group `p.Space`. -/
instance : UniformSpace p.Space :=
  IsTopologicalAddGroup.rightUniformSpace p.Space

instance : IsUniformAddGroup p.Space :=
  isUniformAddGroup_of_addCommGroup

/-- `p.Space` is complete: a quotient of the Fréchet space `𝒪(W)^r`. -/
instance : CompleteSpace p.Space :=
  Submodule.Quotient.completeSpace_rightUniformSpace p.ker

/-- The quotient map `𝒪(W)^r → p.Space`, a continuous open linear surjection. -/
def mkQ : (Fin p.r → holomorphicFunctions W) →L[ℂ] p.Space where
  toLinearMap := p.ker.mkQ
  cont := p.ker.continuous_mkQ

lemma mkQ_surjective : Function.Surjective p.mkQ :=
  p.ker.mkQ_surjective

lemma isOpenQuotientMap_mkQ : IsOpenQuotientMap p.mkQ :=
  p.ker.isOpenQuotientMap_mkQ

lemma mkQ_eq_zero_iff {a : Fin p.r → holomorphicFunctions W} : p.mkQ a = 0 ↔ p.map a = 0 :=
  Submodule.Quotient.mk_eq_zero p.ker

/-- The identification `p.Space ≃ M(W)` induced by `p.map`. -/
def equiv : p.Space ≃+ sectionsOn M W :=
  (QuotientAddGroup.quotientAddEquivOfEq (show p.ker.toAddSubgroup = p.map.ker from rfl)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective p.map p.map_surjective)

@[simp] lemma equiv_mkQ (a : Fin p.r → holomorphicFunctions W) : p.equiv (p.mkQ a) = p.map a :=
  rfl

/-- `p.equiv` is `ℂ`-linear for the action of `ℂ` on `M(W)` by constant functions. -/
lemma equiv_smul (c : ℂ) (x : p.Space) :
    p.equiv (c • x) = holomorphicSection Ω W (holomorphicConst W c) • p.equiv x := by
  obtain ⟨a, rfl⟩ := p.mkQ_surjective x
  rw [← p.mkQ.map_smul, equiv_mkQ, equiv_mkQ, map_smul]

/-! ### Restriction maps -/

variable {W' : Opens (σ → ℂ)} (q : SectionPresentation M W') (h : W' ≤ W)

/-- The coefficients of the restrictions of the generators of `p` in terms of the generators
of `q`. -/
def restrictCoeff (i : Fin p.r) : Fin q.r → holomorphicFunctions W' :=
  (q.exists_eq_sum (sectionsRestrict M h (p.gen i))).choose

lemma sectionsRestrict_gen (i : Fin p.r) :
    sectionsRestrict M h (p.gen i) =
      ∑ j, holomorphicSection Ω W' (p.restrictCoeff q h i j) • q.gen j :=
  (q.exists_eq_sum _).choose_spec

/-- A lift `𝒪(W)^r → 𝒪(W')^{r'}` of the restriction `M(W) → M(W')`: restrict the coefficients to
`W'` and express the restricted generators of `p` in terms of those of `q`. -/
def restrictLift : (Fin p.r → holomorphicFunctions W) →L[ℂ] (Fin q.r → holomorphicFunctions W') :=
  (holomorphicMatrixMul fun j i ↦ p.restrictCoeff q h i j).comp
    (ContinuousLinearMap.pi fun i ↦ (holomorphicRestrict h).comp (ContinuousLinearMap.proj i))

lemma map_restrictLift (a : Fin p.r → holomorphicFunctions W) :
    q.map (p.restrictLift q h a) = sectionsRestrict M h (p.map a) := by
  have hL : ∀ j, p.restrictLift q h a j =
      ∑ i, holomorphicMul (p.restrictCoeff q h i j) (holomorphicRestrict h (a i)) := fun j ↦ by
    simp only [restrictLift, ContinuousLinearMap.comp_apply, holomorphicMatrixMul_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  simp only [map_apply, hL, map_sum, sectionsRestrict_smul, p.sectionsRestrict_gen q h,
    holomorphicSection_holomorphicMul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

lemma ker_le_comap_restrictLift :
    p.ker ≤ q.ker.comap (p.restrictLift q h : (Fin p.r → holomorphicFunctions W) →ₗ[ℂ] _) :=
  fun a ha ↦ by
    change q.map (p.restrictLift q h a) = 0
    rw [map_restrictLift, (mem_ker p).mp ha, map_zero]

/-- The **restriction** `M(W) → M(W')` for `W' ⊆ W`, as a continuous linear map between the
Fréchet spaces of presentations `p` of `M(W)` and `q` of `M(W')` (`equiv_restrictCLM`). -/
def restrictCLM : p.Space →L[ℂ] q.Space where
  toLinearMap := p.ker.mapQ q.ker _ (p.ker_le_comap_restrictLift q h)
  cont := by
    rw [p.ker.isQuotientMap_mkQ.continuous_iff]
    exact q.ker.continuous_mkQ.comp (p.restrictLift q h).continuous

lemma restrictCLM_mkQ (a : Fin p.r → holomorphicFunctions W) :
    p.restrictCLM q h (p.mkQ a) = q.mkQ (p.restrictLift q h a) :=
  rfl

/-- `restrictCLM` is the restriction of sections. -/
theorem equiv_restrictCLM (x : p.Space) :
    q.equiv (p.restrictCLM q h x) = sectionsRestrict M h (p.equiv x) := by
  obtain ⟨a, rfl⟩ := p.mkQ_surjective x
  rw [restrictCLM_mkQ, equiv_mkQ, equiv_mkQ, map_restrictLift]

/-- **Restriction to a relatively compact open subset is a compact operator** (Montel's
theorem): if the closure of `W'` is a compact subset of `W`, the restriction `M(W) → M(W')` is a
compact operator for the Fréchet structures of any presentations. -/
theorem isCompactOperator_restrictCLM (hc : IsCompact (closure (W' : Set (σ → ℂ))))
    (hcl : closure (W' : Set (σ → ℂ)) ⊆ W) : IsCompactOperator (p.restrictCLM q h) := by
  have h1 : IsCompactOperator fun (a : Fin p.r → holomorphicFunctions W) i ↦
      holomorphicRestrict h (a i) :=
    IsCompactOperator.piMap fun _ ↦ isCompactOperator_holomorphicRestrict h hc hcl
  have h2 : IsCompactOperator (p.restrictLift q h) :=
    h1.clm_comp (holomorphicMatrixMul fun j i ↦ p.restrictCoeff q h i j)
  exact IsCompactOperator.mapQ p.ker q.ker h2 (p.ker_le_comap_restrictLift q h)

/-! ### Independence of the presentation -/

/-- Two presentations of `M(W)` give the same Fréchet space structure: the identity of `M(W)` is a
homeomorphism `p.Space ≃L[ℂ] q.Space` (`equiv_spaceEquiv`). -/
def spaceEquiv (q : SectionPresentation M W) : p.Space ≃L[ℂ] q.Space :=
  ContinuousLinearEquiv.equivOfInverse (p.restrictCLM q le_rfl) (q.restrictCLM p le_rfl)
    (fun x ↦ p.equiv.injective (by simp only [equiv_restrictCLM, sectionsRestrict_refl]))
    (fun x ↦ q.equiv.injective (by simp only [equiv_restrictCLM, sectionsRestrict_refl]))

/-- `spaceEquiv` is the identity of `M(W)`. -/
@[simp] lemma equiv_spaceEquiv (q : SectionPresentation M W) (x : p.Space) :
    q.equiv (p.spaceEquiv q x) = p.equiv x := by
  simp only [spaceEquiv, ContinuousLinearEquiv.equivOfInverse_apply, equiv_restrictCLM,
    sectionsRestrict_refl]

/-- Restrictions compose. -/
theorem restrictCLM_comp_restrictCLM {W'' : Opens (σ → ℂ)} (s : SectionPresentation M W'')
    (h' : W'' ≤ W') :
    (q.restrictCLM s h').comp (p.restrictCLM q h) = p.restrictCLM s (h'.trans h) := by
  ext x
  apply s.equiv.injective
  simp only [ContinuousLinearMap.comp_apply, equiv_restrictCLM, sectionsRestrict_sectionsRestrict]

/-- The topology on `M(W)` coinduced by `p.map : 𝒪(W)^r → M(W)` does not depend on the
presentation `p`. -/
theorem coinduced_map_eq (q : SectionPresentation M W) :
    TopologicalSpace.coinduced p.map inferInstance =
      TopologicalSpace.coinduced q.map inferInstance := by
  have key : ∀ p : SectionPresentation M W, TopologicalSpace.coinduced p.map inferInstance =
      TopologicalSpace.coinduced p.equiv inferInstance := fun p ↦ by
    rw [show ⇑p.map = p.equiv ∘ p.mkQ from funext fun a ↦ (p.equiv_mkQ a).symm,
      ← coinduced_compose, ← p.isOpenQuotientMap_mkQ.isQuotientMap.eq_coinduced]
  rw [key, key, show ⇑p.equiv = q.equiv ∘ p.spaceEquiv q from
    funext fun x ↦ (p.equiv_spaceEquiv q x).symm, ← coinduced_compose]
  congr 1
  exact (p.spaceEquiv q).toHomeomorph.coinduced_eq

/-! ### Presentations from local presentations of a coherent sheaf -/

/-- The presentation of `M(W)` given by the images of the basis sections under a morphism
`φ : 𝒪^r ⟶ M` which is onto on sections over `W`. -/
def ofSurjective (hW : W ≤ Ω) {r : ℕ}
    (φ : freeModule ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding) (Fin r) ⟶ M)
    (hφ : Function.Surjective (φ.val.app (op (TopCat.Sheaf.openPreimage Ω W)))) :
    SectionPresentation M W :=
  ofGenerators hW (fun i ↦ φ.val.app _ (freeBasis i _)) fun s ↦ by
    obtain ⟨f, rfl⟩ := hφ s
    obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeBasis _ f
    refine ⟨a, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ app_smul φ _ (a i) _

@[simp] lemma ofSurjective_r (hW : W ≤ Ω) {r : ℕ}
    (φ : freeModule ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding) (Fin r) ⟶ M)
    (hφ : Function.Surjective (φ.val.app (op (TopCat.Sheaf.openPreimage Ω W)))) :
    (ofSurjective hW φ hφ).r = r :=
  rfl

end SectionPresentation

omit [Fintype σ] in
/-- The intersection of two open boxes is an open box. -/
lemma openBox_inter_openBox (a b a' b' : σ → ℂ) :
    openBox a b ∩ openBox a' b' =
      openBox (fun i ↦ ⟨max (a i).re (a' i).re, max (a i).im (a' i).im⟩)
        (fun i ↦ ⟨min (b i).re (b' i).re, min (b i).im (b' i).im⟩) := by
  ext z
  simp only [openBox, mem_inter_iff, mem_univ_pi, Complex.mem_reProdIm, mem_Ioo, max_lt_iff,
    lt_min_iff, ← forall_and]
  exact forall_congr' fun i ↦ by tauto

/-- **Presentations of sections of a coherent sheaf over small boxes**: let `M` be a module of
finite presentation over the structure sheaf of `Ω ⊆ ℂ^σ` and `φ : 𝒪^r ↠ M` an epimorphism. Every
`x ∈ Ω` has an open neighbourhood `N ⊆ Ω` such that `φ` is onto on sections over every open box
`P ⊆ N`; so the images of the basis sections form a presentation of `M(P)`
(`SectionPresentation.ofSurjective`), and `M(P)` is a Fréchet space. -/
theorem exists_nhds_forall_openBox_surjective_app_freeModule (Ω : Opens (TopCat.of (σ → ℂ)))
    {M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules}
    [SheafOfModules.IsFinitePresentation.{0} M] {r : ℕ}
    (φ : freeModule ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding) (Fin r) ⟶ M) [Epi φ]
    (x : Ω) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x.1 ∈ N ∧ N ≤ Ω ∧ ∀ a b : σ → ℂ, openBox a b ⊆ N →
      Function.Surjective (φ.val.app (op (TopCat.Sheaf.openPreimage Ω
        (⟨openBox a b, isOpen_openBox a b⟩ : Opens (σ → ℂ))))) := by
  have := isCoherent_unit_of_hasLocallyFiniteRelations
    ((hasLocallyFiniteRelations_modelSpace (𝕜 := ℂ) (σ := σ)).restrict Ω)
  have := isFinitePresentation_free
    (Y := (modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding) (Fin r)
  exact exists_nhds_surjective_app_openBox_restrict Ω φ x

/-- Every point of `Ω` has a neighbourhood `N ⊆ Ω` such that the sections of a coherent `M` over
every open box `P ⊆ N` have a presentation, given an epimorphism `𝒪^r ↠ M` on `Ω`. -/
theorem exists_nhds_forall_openBox_sectionPresentation (Ω : Opens (TopCat.of (σ → ℂ)))
    {M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules}
    [SheafOfModules.IsFinitePresentation.{0} M] {r : ℕ}
    (φ : freeModule ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding) (Fin r) ⟶ M) [Epi φ]
    (x : Ω) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x.1 ∈ N ∧ N ≤ Ω ∧ ∀ a b : σ → ℂ, openBox a b ⊆ N →
      Nonempty (SectionPresentation M ⟨openBox a b, isOpen_openBox a b⟩) := by
  obtain ⟨N, hxN, hNΩ, hN⟩ := exists_nhds_forall_openBox_surjective_app_freeModule Ω φ x
  exact ⟨N, hxN, hNΩ, fun a b hab ↦
    ⟨SectionPresentation.ofSurjective (hab.trans hNΩ) φ (hN a b hab)⟩⟩

end AnalyticGeometry
