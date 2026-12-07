/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticModuleChart
import SGA.Foundations.Analytic.AnalyticSectionJets
import SGA.Foundations.Analytic.FrechetSheafGluing
import SGA.Foundations.Analytic.FrechetSheafCech
import SGA.Foundations.Analytic.CoherentStatements
import SGA.Foundations.Analytic.CoherentFrechetLocal
import SGA.Foundations.Analytic.RungeBox
import SGA.Foundations.Analytic.RungeRect

/-!
# The Cartan–Serre finiteness theorem in degree one

For a compact Hausdorff complex analytic space `X` and a finitely presented `𝒪_X`-module `M`,
`H¹(X, M)` is a finite-dimensional `ℂ`-vector space (`cartanSerreFinitenessOneStatement`, proving
`AnalyticGeometry.CartanSerreFinitenessOneStatement`; H. Cartan and J.-P. Serre, C. R. Acad. Sci.
Paris 237 (1953), 128–130; Grauert–Remmert, *Coherent analytic sheaves*, 10.4). This is the case
used by Serre's proof of GAGA (SGA 1 XII.4.4).

The sections of `M` carry the Fréchet topologies admissible for the jet functionals
(`AnalyticGeometry.jetFunctionals`, `SGA.Foundations.Analytic.FrechetSheafSections`); such a
topology is unique, so no comparison of charts is needed. The local input
(`exists_jet_pair`): in a chart (`AnalyticGeometry.ModuleChart`), preimages `P' ⊆ P` of nested
small open boxes `closure P'_amb ⊆ P_amb` have admissible topologies coming from presentations of
the sections over the boxes (`hasAdmissible_of_presentation`: jets only see finitely many Taylor
coefficients), compact restriction `M(P) → M(P')` (`isCompactOperator_resSec_of_presentation`,
Montel) and `H¹(P, M) = H¹(P', M) = 0` (Theorem B on small boxes). With
`secondCountableTopology_of_isAnalyticSpace`, every open gets an admissible topology
(`SGA.Foundations.Analytic.FrechetSheafGluing`), restrictions `M(U) → M(V)` with
`closure V ⊆ U` are compact, and Schwartz's theorem applied to Čech cocycles of two covers
`V_i ⋐ U_i` gives the result (`SGA.Foundations.Analytic.FrechetSheafCech`,
`module_finite_H'_one_of_exists_pair`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology Set AlgebraicGeometry

namespace AnalyticGeometry

section Boxes

variable {σ : Type} [Finite σ]

/-- Every point `z` of an open `W ⊆ ℂ^σ` lies in an open box `P'` whose closure is compact and
contained in an open box `P ⊆ W`. -/
lemma exists_openBox_closure_subset_openBox {W : Set (σ → ℂ)} (hW : IsOpen W) {z : σ → ℂ}
    (hz : z ∈ W) :
    ∃ a b a' b' : σ → ℂ, z ∈ openBox a' b' ∧ IsCompact (closure (openBox a' b')) ∧
      closure (openBox a' b') ⊆ openBox a b ∧ openBox a b ⊆ W := by
  have hpt : univ.pi (fun i ↦ closedRect (z i) (z i)) ⊆ W := by
    intro w hw
    have : w = z := funext fun i ↦ by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw i (mem_univ i)
      exact Complex.ext (le_antisymm h2 h1) (le_antisymm h4 h3)
    rw [this]
    exact hz
  obtain ⟨ε, hε, hεW⟩ := exists_openBox_subset (fun i ↦ ⟨le_rfl, le_rfl⟩) hW hpt
  have hzpt : z ∈ univ.pi (fun i ↦ closedRect (z i) (z i)) :=
    fun i _ ↦ ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  set a' : σ → ℂ := fun i ↦ z i - ((ε / 2 : ℝ) : ℂ) * (1 + Complex.I)
  set b' : σ → ℂ := fun i ↦ z i + ((ε / 2 : ℝ) : ℂ) * (1 + Complex.I)
  have hK : IsCompact (univ.pi fun i ↦ closedRect (a' i) (b' i)) :=
    isCompact_univ_pi fun i ↦ isCompact_closedRect _ _
  have hsub : openBox a' b' ⊆ univ.pi fun i ↦ closedRect (a' i) (b' i) := by
    intro w hw i _
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw i (mem_univ i)
    exact ⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩
  have hcl : closure (openBox a' b') ⊆ univ.pi fun i ↦ closedRect (a' i) (b' i) :=
    closure_minimal hsub (isClosed_set_pi fun i _ ↦
      (isClosed_Icc.reProdIm isClosed_Icc))
  have hbig : univ.pi (fun i ↦ closedRect (a' i) (b' i)) ⊆
      openBox (fun i ↦ z i - (ε : ℂ) * (1 + Complex.I))
        (fun i ↦ z i + (ε : ℂ) * (1 + Complex.I)) := by
    have h := pi_closedRect_subset_openBox (a := a') (b := b') (half_pos hε)
    have e1 : (fun i ↦ a' i - ((ε / 2 : ℝ) : ℂ) * (1 + Complex.I)) =
        fun i ↦ z i - (ε : ℂ) * (1 + Complex.I) := by
      funext i
      simp only [a']
      push_cast
      ring
    have e2 : (fun i ↦ b' i + ((ε / 2 : ℝ) : ℂ) * (1 + Complex.I)) =
        fun i ↦ z i + (ε : ℂ) * (1 + Complex.I) := by
      funext i
      simp only [b']
      push_cast
      ring
    rwa [e1, e2] at h
  refine ⟨_, _, a', b', pi_closedRect_subset_openBox (half_pos hε) hzpt,
    hK.of_isClosed_subset isClosed_closure hcl, hcl.trans hbig, hεW⟩

end Boxes

/-- A compact analytic space is second countable: it is covered by finitely many charts, each
homeomorphic to a subspace of some `ℂⁿ`. -/
theorem secondCountableTopology_of_isAnalyticSpace {X : LocallyRingedSpace.{0}} [CompactSpace X]
    (hX : IsAnalyticSpace ℂ X) : SecondCountableTopology X := by
  choose U hxU n D e using hX
  have hsc : ∀ x : X, SecondCountableTopology (U x : Set X) := fun x ↦ by
    let h : (U x : Set X) ≃ₜ (D x).zeroSet :=
      TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso (e x).some)
    exact h.secondCountableTopology
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩
  have : ∀ i : t, SecondCountableTopology (U i : Set X) := fun i ↦ hsc i
  refine secondCountableTopology_of_countable_cover (U := fun i : t ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) (eq_univ_of_univ_subset fun x _ ↦ ?_)
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩

section Presentation

-- as in `SGA.Foundations.Analytic.CoherentFrechet`: the carrier of the open subspace `Ω` of the
-- model space is only defeq to `TopCat.of (σ → ℂ)`-data with transparency disregarded
set_option backward.isDefEq.respectTransparency false

open LocallyRingedSpace Modules MvPowerSeries

variable {X : LocallyRingedSpace.{0}} (s : X ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of ℂ))
  (M : X.Modules) {σ : Type} [Fintype σ] {Ω : Opens (TopCat.of (σ → ℂ))}
  {N : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules}
  {V : Opens (σ → ℂ)} {W : Opens X} (p : SectionPresentation N V)
  (sec : sectionsOn N V ≃+ M.toAbSheaf.obj.obj (op W))
  (hsec : ∀ (c : ℂ) (t : sectionsOn N V),
    sec (holomorphicSection Ω V (holomorphicConst V c) • t) =
      (letI := sectionsComplexModule s M W; c • sec t))

/-- The identification of the Fréchet space `p.Space` of a presentation of `N(V)` with the
sections `M(W)`, given a `ℂ`-linear identification `N(V) ≃ M(W)`. -/
def presentationLinearEquiv :
    letI := sectionsComplexModule s M W
    p.Space ≃ₗ[ℂ] M.toAbSheaf.obj.obj (op W) :=
  letI := sectionsComplexModule s M W
  { toFun := fun x ↦ sec (p.equiv x)
    invFun := fun m ↦ p.equiv.symm (sec.symm m)
    map_add' := fun x y ↦ by simp only [map_add]
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      rw [p.equiv_smul, hsec]
    left_inv := fun x ↦
      (congrArg p.equiv.symm (sec.symm_apply_apply _)).trans (p.equiv.symm_apply_apply x)
    right_inv := fun m ↦
      (congrArg sec (p.equiv.apply_symm_apply _)).trans (sec.apply_symm_apply m) }

@[simp] lemma presentationLinearEquiv_apply (x : p.Space) :
    presentationLinearEquiv s M p sec hsec x = sec (p.equiv x) :=
  rfl

/-- **Jets are continuous on the Fréchet space of a presentation**: if the germs of the
sections `a • t` (`a` holomorphic on `V`) at a point `y ∈ W` are computed through a local ring map
`φ : ℂ{z} → 𝒪_{X,y}` applied to the Taylor series of `a` at a point of `V`, every jet
`x ↦ μ(x_y)` (`μ` killing `𝔪ᵐ M_y`) is continuous on `p.Space`. -/
theorem continuous_jet_presentationLinearEquiv (ψ : X → (σ → ℂ)) (hψ : ∀ y ∈ W, ψ y ∈ V)
    (φ : ∀ y : X, y ∈ W → convergent σ ℂ →+* X.presheaf.stalk y)
    (hφ : ∀ (y : X) (hy : y ∈ W), IsLocalHom (φ y hy))
    (hgerm : ∀ (y : X) (hy : y ∈ W) (a : holomorphicFunctions V) (t : sectionsOn N V),
      M.presheaf.germ W y hy (sec (holomorphicSection Ω V a • t)) =
        φ y hy (holomorphicTaylorSeries ⟨ψ y, hψ y hy⟩ a) • M.presheaf.germ W y hy (sec t))
    (l : letI := sectionsComplexModule s M W; M.toAbSheaf.obj.obj (op W) →ₗ[ℂ] ℂ)
    (hl : l ∈ jetSet s M W) :
    Continuous fun x : p.Space ↦ l (presentationLinearEquiv s M p sec hsec x) := by
  let := sectionsComplexModule s M W
  obtain ⟨y, hy, m, μ, hμ, hlμ⟩ := hl
  let := stalkComplexModule s M y
  -- the functional `f ↦ l (sec (f • gᵢ))` on `𝒪(V)`
  let L : sectionsOn N V → holomorphicFunctions V →ₗ[ℂ] ℂ := fun g ↦
    { toFun := fun f ↦ l (sec (holomorphicSection Ω V f • g))
      map_add' := fun f f' ↦ by rw [map_add, add_smul, map_add, map_add]
      map_smul' := fun c f ↦ by
        rw [holomorphicSection_smul, mul_smul, hsec]
        exact l.map_smul c _ }
  have hL : ∀ g, Continuous (L g) := fun g ↦
    continuous_of_holomorphicTaylorSeries_mem_pow ⟨ψ y, hψ y hy⟩ m (L g) fun f hf ↦ by
      change l (sec (holomorphicSection Ω V f • g)) = 0
      rw [hlμ, hgerm]
      refine hμ _ (Submodule.smul_mem_smul ?_ Submodule.mem_top)
      have h1 : φ y hy (holomorphicTaylorSeries ⟨ψ y, hψ y hy⟩ f) ∈
          (IsLocalRing.maximalIdeal (convergent σ ℂ) ^ m).map (φ y hy) :=
        Ideal.mem_map_of_mem _ hf
      rw [Ideal.map_pow] at h1
      have := hφ y hy
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun r hr ↦
        Ideal.mem_comap.2 (map_nonunit (φ y hy) r hr)) m h1
  rw [p.isOpenQuotientMap_mkQ.isQuotientMap.continuous_iff]
  have : (fun x : p.Space ↦ l (presentationLinearEquiv s M p sec hsec x)) ∘ p.mkQ =
      fun a ↦ ∑ i, L (p.gen i) (a i) := by
    funext a
    simp only [Function.comp_apply, presentationLinearEquiv_apply, SectionPresentation.equiv_mkQ,
      SectionPresentation.map_apply, map_sum]
    rfl
  rw [this]
  exact continuous_finsetSum _ fun i _ ↦ (hL (p.gen i)).comp (continuous_apply i)

variable {s M} (hX : IsAnalyticSpace ℂ X) [SheafOfModules.IsFinitePresentation.{0} M]

include p hsec in
/-- **Sections over the preimage of a box carry an admissible topology**: under the hypotheses of
`continuous_jet_presentationLinearEquiv`, `M(W)` has an admissible topology for the jet
functionals (the one of `p.Space`). -/
theorem hasAdmissible_of_presentation (ψ : X → (σ → ℂ)) (hψ : ∀ y ∈ W, ψ y ∈ V)
    (φ : ∀ y : X, y ∈ W → convergent σ ℂ →+* X.presheaf.stalk y)
    (hφ : ∀ (y : X) (hy : y ∈ W), IsLocalHom (φ y hy))
    (hgerm : ∀ (y : X) (hy : y ∈ W) (a : holomorphicFunctions V) (t : sectionsOn N V),
      M.presheaf.germ W y hy (sec (holomorphicSection Ω V a • t)) =
        φ y hy (holomorphicTaylorSeries ⟨ψ y, hψ y hy⟩ a) • M.presheaf.germ W y hy (sec t)) :
    letI := sectionsComplexModule s M
    (jetFunctionals s hX M).HasAdmissible W :=
  letI := sectionsComplexModule s M
  (jetFunctionals s hX M).hasAdmissible_of_linearEquiv
    (presentationLinearEquiv s M p sec hsec).symm fun l hl ↦
      continuous_jet_presentationLinearEquiv s M p sec hsec ψ hψ φ hφ hgerm l hl

/-- **Restriction between preimages of nested boxes is compact** (Montel): for presentations `p`
of `N(V)` and `q` of `N(V')` identified with `M(W)` and `M(W')` compatibly with restriction, and
`closure V'` a compact subset of `V`, the restriction `M(W) → M(W')` is a compact operator for
the admissible topologies. -/
theorem isCompactOperator_resSec_of_presentation {V' : Opens (σ → ℂ)} {W' : Opens X}
    (q : SectionPresentation N V') (sec' : sectionsOn N V' ≃+ M.toAbSheaf.obj.obj (op W'))
    (hsec' : ∀ (c : ℂ) (t : sectionsOn N V'),
      sec' (holomorphicSection Ω V' (holomorphicConst V' c) • t) =
        (letI := sectionsComplexModule s M W'; c • sec' t))
    (hWW' : W' ≤ W) (hVV' : V' ≤ V)
    (hres : ∀ t, sec' (sectionsRestrict N hVV' t) = M.toAbSheaf.obj.map (homOfLE hWW').op (sec t))
    (hc : IsCompact (closure (V' : Set (σ → ℂ)))) (hcl : closure (V' : Set (σ → ℂ)) ⊆ V)
    (hjet : letI := sectionsComplexModule s M
      ∀ l ∈ (jetFunctionals s hX M).S W,
        Continuous fun x : p.Space ↦ l (presentationLinearEquiv s M p sec hsec x))
    (hjet' : letI := sectionsComplexModule s M
      ∀ l ∈ (jetFunctionals s hX M).S W',
        Continuous fun x : q.Space ↦ l (presentationLinearEquiv s M q sec' hsec' x)) :
    letI := sectionsComplexModule s M
    IsCompactOperator ((jetFunctionals s hX M).resSec hWW') := by
  let := sectionsComplexModule s M
  set J := jetFunctionals s hX M
  let S := J.secEquivOfLinearEquiv (presentationLinearEquiv s M p sec hsec).symm
    (by simpa using hjet)
  let S' := J.secEquivOfLinearEquiv (presentationLinearEquiv s M q sec' hsec').symm
    (by simpa using hjet')
  have h : ⇑(J.resSec hWW') = S'.symm ∘ (p.restrictCLM q hVV') ∘ S := by
    funext m
    simp only [Function.comp_apply, S, S',
      TopCat.Sheaf.SectionFunctionals.secEquivOfLinearEquiv_symm_apply,
      TopCat.Sheaf.SectionFunctionals.secEquivOfLinearEquiv_apply, LinearEquiv.symm_symm,
      presentationLinearEquiv_apply, SectionPresentation.equiv_restrictCLM]
    rw [hres]
    change _ = M.toAbSheaf.obj.map _ (sec (p.equiv (p.equiv.symm (sec.symm m))))
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  rw [h]
  exact ((p.isCompactOperator_restrictCLM q hVV' hc hcl).comp_clm
    (S : J.Sec W →L[ℂ] p.Space)).clm_comp (S'.symm : q.Space →L[ℂ] J.Sec W')

end Presentation

section Pairs

open LocallyRingedSpace Modules

set_option backward.isDefEq.respectTransparency false

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} (hX : IsAnalyticSpaceOver ℂ X s)
  [T2Space X] (M : X.Modules) [SheafOfModules.IsFinitePresentation.{0} M]

/-- **Local compact pairs**: every point `x` of a complex analytic space has, inside every
neighbourhood `O`, opens `P' ⊆ P ⊆ O` (preimages of nested open boxes in a chart) with
`x ∈ P'`, `closure P' ⊆ P`, admissible topologies on `M(P)` and `M(P')` for the jet functionals,
compact restriction `M(P) → M(P')` (Montel) and `H¹(P, M) = H¹(P', M) = 0` (Theorem B on small
boxes). -/
theorem exists_jet_pair (x : X) (O : Opens X) (hxO : x ∈ O) :
    letI := sectionsComplexModule s M
    ∃ (P P' : Opens X) (h : P' ≤ P), x ∈ P' ∧ P ≤ O ∧ closure (P' : Set X) ⊆ P ∧
      (jetFunctionals s hX.isAnalyticSpace M).HasAdmissible P ∧
      (jetFunctionals s hX.isAnalyticSpace M).HasAdmissible P' ∧
      IsCompactOperator ((jetFunctionals s hX.isAnalyticSpace M).resSec h) ∧
      Subsingleton (M.toAbSheaf.H' 1 P) ∧ Subsingleton (M.toAbSheaf.H' 1 P') := by
  let := sectionsComplexModule s M
  obtain ⟨C⟩ := nonempty_moduleChart hX M x
  have hzΩ : C.ψ x ∈ C.Ω := C.mem_Ω x C.x_mem
  obtain ⟨N₁, hzN₁, -, hN₁⟩ :=
    exists_nhds_forall_openBox_sectionPresentation_of_isFinitePresentation C.Ω C.N ⟨C.ψ x, hzΩ⟩
  obtain ⟨N₂, hzN₂, -, hN₂⟩ := exists_nhds_subsingleton_H'_openBox_restrict C.Ω C.N ⟨C.ψ x, hzΩ⟩
  obtain ⟨V₀, hzV₀, hV₀O⟩ := C.exists_le O hxO
  obtain ⟨a, b, a', b', hz', hc, hcl, hsub⟩ := exists_openBox_closure_subset_openBox
    ((N₁.isOpen.inter N₂.isOpen).inter (V₀.isOpen.inter C.Ω.isOpen))
    ⟨⟨hzN₁, hzN₂⟩, hzV₀, hzΩ⟩
  let P : Opens (Fin C.n → ℂ) := ⟨openBox a b, isOpen_openBox a b⟩
  let P' : Opens (Fin C.n → ℂ) := ⟨openBox a' b', isOpen_openBox a' b'⟩
  have hP'P : P' ≤ P := subset_closure.trans hcl
  have hPN₁ : openBox a b ⊆ N₁ := fun z hz ↦ (hsub hz).1.1
  have hPN₂ : openBox a b ⊆ N₂ := fun z hz ↦ (hsub hz).1.2
  obtain ⟨p⟩ := hN₁ a b hPN₁
  obtain ⟨q⟩ := hN₁ a' b' (hP'P.trans hPN₁)
  have hψ : ∀ V : Opens (Fin C.n → ℂ), ∀ y ∈ C.ι V, C.ψ y ∈ V := fun V y hy ↦
    ((C.mem_ι V y).1 hy).2
  have hjet : ∀ (V : Opens (Fin C.n → ℂ)) (r : SectionPresentation C.N V),
      ∀ l ∈ (jetFunctionals s hX.isAnalyticSpace M).S (C.ι V), Continuous fun x : r.Space ↦
        l (presentationLinearEquiv s M r (C.sec V) (C.sec_smul_const V) x) := fun V r l hl ↦
    continuous_jet_presentationLinearEquiv s M r (C.sec V) (C.sec_smul_const V) C.ψ (hψ V)
      (fun y hy ↦ C.φ y ((C.mem_ι V y).1 hy).1) (fun y hy ↦ inferInstance) (C.germ_smul V) l hl
  refine ⟨C.ι P, C.ι P', C.ι_mono hP'P, (C.mem_ι P' x).2 ⟨C.x_mem, hz'⟩,
    (C.ι_mono fun z hz ↦ (hsub hz).2.1).trans hV₀O,
    C.closure_subset P P' hc fun z hz ↦ ⟨hcl hz, (hsub (hcl hz)).2.2⟩,
    (jetFunctionals s hX.isAnalyticSpace M).hasAdmissible_of_linearEquiv
      (presentationLinearEquiv s M p (C.sec P) (C.sec_smul_const P)).symm (by simpa using hjet P p),
    (jetFunctionals s hX.isAnalyticSpace M).hasAdmissible_of_linearEquiv
      (presentationLinearEquiv s M q (C.sec P') (C.sec_smul_const P')).symm
      (by simpa using hjet P' q),
    isCompactOperator_resSec_of_presentation p (C.sec P) (C.sec_smul_const P) hX.isAnalyticSpace
      q (C.sec P') (C.sec_smul_const P') (C.ι_mono hP'P) hP'P (C.sec_restrict hP'P) hc hcl
      (hjet P p) (hjet P' q),
    C.H'_one P (hN₂ a b hPN₂ 0), C.H'_one P' (hN₂ a' b' (hP'P.trans hPN₂) 0)⟩

end Pairs

section Assembly

open LocallyRingedSpace LocallyRingedSpace.Modules

/-- **Cartan–Serre in degree one from local data**: let `X` be a compact Hausdorff analytic space
with `ℂ`-structure `s` and `M` a finitely presented `𝒪_X`-module. Suppose every point `x` has,
inside every neighbourhood, opens `P' ⊆ P` with `x ∈ P'`, `closure P' ⊆ P`, admissible topologies
on `M(P)` and `M(P')` for the jet functionals, compact restriction `M(P) → M(P')` and
`H¹(P, M) = H¹(P', M) = 0`. Then `H¹(X, M)` is finite-dimensional. -/
theorem module_finite_H'_one_of_exists_pair {X : LocallyRingedSpace.{0}}
    (s : X ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of ℂ)) (hX : IsAnalyticSpace ℂ X)
    [CompactSpace X] (M : X.Modules) [SheafOfModules.IsFinitePresentation.{0} M]
    (hpair : letI := sectionsComplexModule s M
      ∀ (x : X) (O : Opens X), x ∈ O → ∃ (P P' : Opens X) (h : P' ≤ P), x ∈ P' ∧ P ≤ O ∧
        closure (P' : Set X) ⊆ P ∧ (jetFunctionals s hX M).HasAdmissible P ∧
        (jetFunctionals s hX M).HasAdmissible P' ∧
        IsCompactOperator ((jetFunctionals s hX M).resSec h) ∧
        Subsingleton (M.toAbSheaf.H' 1 P) ∧ Subsingleton (M.toAbSheaf.H' 1 P')) :
    letI := cohomologyModule (structureRingHom s) M 1 ⊤
    Module.Finite ℂ (M.toAbSheaf.H' 1 ⊤) := by
  let := sectionsComplexModule s M
  let := cohomologyModule (structureRingHom s) M 1 ⊤
  set J := jetFunctionals s hX M
  have : CompactSpace ↑↑X.toPresheafedSpace := ‹CompactSpace X›
  have : SecondCountableTopology ↑↑X.toPresheafedSpace :=
    secondCountableTopology_of_isAnalyticSpace hX
  have hall : ∀ W, J.HasAdmissible W := J.hasAdmissible_of_basis fun x O hx ↦ by
    obtain ⟨P, P', h, hxP', hPO, -, -, hP', -⟩ := hpair x O hx
    exact ⟨P', hxP', h.trans hPO, hP'⟩
  refine J.module_finite_H'_one hall (fun h ↦ J.continuous_resSec (hall _) (hall _) h)
    (fun h hcl ↦ J.isCompactOperator_resSec_of_closure_subset hall (fun x O hx ↦ ?_) h
      isClosed_closure.isCompact hcl) (fun x ↦ ?_) (fun c ↦ M.smulHom (structureRingHom s c))
    (fun c W x ↦ smulHom_structureRingHom_app s M c x) fun c y ↦ rfl
  · obtain ⟨P, P', h, hxP', hPO, -, -, -, hc, -⟩ := hpair x O hx
    exact ⟨P, P', h, hxP', hPO, hc⟩
  · obtain ⟨P, P', h, hxP', -, hcl, -, -, -, h1, h2⟩ := hpair x ⊤ trivial
    exact ⟨P, P', hxP', h, hcl, h1, h2⟩

/-- **The Cartan–Serre finiteness theorem in degree one** (H. Cartan and J.-P. Serre, *Un
théorème de finitude concernant les variétés analytiques compactes*, C. R. Acad. Sci. Paris 237
(1953); Grauert–Remmert, *Coherent analytic sheaves*, 10.4): for a compact Hausdorff complex
analytic space `X` and a finitely presented `𝒪_X`-module `M`, `H¹(X, M)` is a finite-dimensional
`ℂ`-vector space. -/
theorem cartanSerreFinitenessOneStatement : CartanSerreFinitenessOneStatement :=
  fun _ s hX _ _ M _ ↦ module_finite_H'_one_of_exists_pair s hX.isAnalyticSpace M
    (exists_jet_pair hX M)

end Assembly

end AnalyticGeometry
