/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIX.ComparisonTheorem
import SGA.Foundations.Cohomology.ModulesRightDerived
import StacksFrontier.AlgebraicGeometry.CoherentImageLocalBase.Basic
import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence

/-!
# SGA 2, Exposé IX, 1.1 and 1.2 over any locally noetherian base

Let `f : X → X'` be separated and of finite type, `X'` locally noetherian, `I'` an ideal of `𝒪_{X'}`, `J = I'𝒪_X` and `F` a
coherent module on `X`. SGA's hypothesis in IX.1.1 is that the graded module `ℋⁱ = ⨁ₖ Rⁱf_*(JᵏF)` is of finite type over
`⨁ₖ I'ᵏ`. Over an affine open `B = Spec A` of `X'` its sections are `⨁ₖ Hⁱ(f⁻¹B, JᵏF)`, a module over `⨁ₖ I'(B)ᵏ`. So "of finite
type" is a condition on every affine open `B` (`IsLocallyReesFinite`). The sheaf `ℋⁱ` itself is not built here.

* `cohomologyRestrictScalarsEquiv`, `finite_H_iff_isCoherent_rightDerived`: over an affine locally noetherian base `S`, `Hⁿ(X, F)`
  is a finite `Γ(S)`-module if and only if `Rⁿf_*F` is coherent.
* `isCoherent_rightDerived_of_isLocallyReesFinite`: IX.1.1 (0), as coherence of `Rⁿf_*F` and `Rⁿ⁻¹f_*F` on all of `X'`.
* `comparisonConclusion_of_isLocallyReesFinite`: IX.1.1 (1)–(3) on every affine open of `X'`.
* `isLocallyReesFinite_of_isCoherent`: IX.1.2 over any base.

IX.1.3 already has an affine base in SGA (`X' = Spec A`, `A` complete), so `completeBaseComparisonStatement` is SGA's statement.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

namespace SGA.SGA2.ExposeIX

/-! ### Over an affine base: finite cohomology and coherent direct images -/

section Affine

variable {X S : Scheme.{u}} [IsAffine S] (g : X ⟶ S) (M : X.Modules) (n : ℕ)

theorem specStructureRingHom_comp_isoSpec_apply (a : Γ(S, ⊤)) :
    (g ≫ S.isoSpec.hom).specStructureRingHom a = g.appTop a := by
  rw [Scheme.Hom.specStructureRingHom, Scheme.Hom.comp_appTop, Scheme.isoSpec_hom,
    Scheme.toSpecΓ_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- `Hⁿ(X, M)`, as a `Γ(S)`-module through `g`, is the `Γ(S)`-module `RⁿΓ(X, M)` of the Stacks Project. -/
def cohomologyRestrictScalarsEquiv :
    letI := M.moduleOver (g ≫ S.isoSpec.hom) n ⊤
    M.H n ≃ₗ[Γ(S, ⊤)] (ModuleCat.restrictScalars g.appTop.hom).obj
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).obj M) :=
  letI := M.moduleOver (g ≫ S.isoSpec.hom) n ⊤
  { toAddEquiv := (Scheme.Modules.H.linearEquivRightDerived M n).toAddEquiv
    map_smul' := fun a x => by
      change (Scheme.Modules.H.linearEquivRightDerived M n) ((g ≫ S.isoSpec.hom).specStructureRingHom a • x) =
        g.appTop a • (Scheme.Modules.H.linearEquivRightDerived M n) x
      rw [specStructureRingHom_comp_isoSpec_apply, LinearEquiv.map_smul] }

/-- Over an affine locally noetherian base `S`, `Hⁿ(X, M)` is a finite `Γ(S)`-module if and only if `Rⁿg_*M` is coherent
([Stacks, Tags 01XK, 02O6]). -/
theorem finite_H_iff_isCoherent_rightDerived [IsLocallyNoetherian S] [QuasiCompact g] [QuasiSeparated g]
    [M.IsQuasicoherent] :
    (letI := M.moduleOver (g ≫ S.isoSpec.hom) n ⊤; Module.Finite Γ(S, ⊤) (M.H n)) ↔
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived n).obj M) := by
  letI := M.moduleOver (g ≫ S.isoSpec.hom) n ⊤
  rw [← Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_iff_isCoherent g M n]
  exact ⟨fun _ => Module.Finite.equiv (cohomologyRestrictScalarsEquiv g M n),
    fun _ => Module.Finite.equiv (cohomologyRestrictScalarsEquiv g M n).symm⟩

end Affine

/-! ### The conclusions of IX.1.1 over an affine base -/

/-- The conclusions (1)–(3) of IX.1.1 over an affine base `Spec A`, as in `ComparisonTheoremStatement`:
1. `φ_m : H^m(X, M)^ → lim_k H^m(X, M/I^{k+1}M)` is an isomorphism (extending the canonical map);
2. `φ_{m+1}` is injective;
3. the systems `k ↦ H^q(X, M/I^{k+1}M)`, `q = m − 1, m`, satisfy the uniform Mittag-Leffler condition. -/
def ComparisonConclusion {A : CommRingCat.{u}} (I : Ideal A) {X : Scheme.{u}} (f : X ⟶ Spec A) (M : X.Modules)
    (m : ℕ) : Prop :=
  (letI := M.moduleOver f m ⊤
   letI := Module.compHom (M.formalLimit f I m) f.specStructureRingHom
   ∃ e : AdicCompletion I (M.H m) ≃ₗ[A] M.formalLimit f I m,
     ∀ x, e (AdicCompletion.of I (M.H m) x) = M.toFormalLimit f I m x) ∧
  (letI := M.moduleOver f (m + 1) ⊤
   letI := Module.compHom (M.formalLimit f I (m + 1)) f.specStructureRingHom
   ∃ φ : AdicCompletion I (M.H (m + 1)) →ₗ[A] M.formalLimit f I (m + 1),
     Function.Injective φ ∧
       ∀ x, φ (AdicCompletion.of I (M.H (m + 1)) x) = M.toFormalLimit f I (m + 1) x) ∧
  (∀ q : ℕ, q + 1 = m ∨ q = m → ∃ c : ℕ, ∀ p p' : ℕ, ∀ h : p + c ≤ p',
    LinearMap.range (Scheme.Modules.H'.map
        (CohomologyAux.quotMap I f M ((Nat.le_add_right p c).trans h)) q ⊤) =
      LinearMap.range
        (Scheme.Modules.H'.map (CohomologyAux.quotMap I f M (Nat.le_add_right p c)) q ⊤))

/-! ### Over any base -/

section AnyBase

variable {X X' : Scheme.{u}} (f : X ⟶ X')

/-- The ideal of `Γ(B, ⊤)` given by a family of ideals `I(B) ⊆ Γ(X', B)` on the affine opens `B` of `X'`. -/
def idealOnAffine (I : ∀ B : X'.affineOpens, Ideal Γ(X', B)) (B : X'.affineOpens) : Ideal Γ(B.1.toScheme, ⊤) :=
  (I B).comap B.1.topIso.hom.hom

/-- `f` above the affine open `B` of `X'`, as a morphism to `Spec Γ(B)`. -/
abbrev overAffine (B : X'.affineOpens) : (f ⁻¹ᵁ B.1).toScheme ⟶ Spec Γ(B.1.toScheme, ⊤) :=
  f ∣_ B.1 ≫ B.1.toScheme.isoSpec.hom

/-- The restriction of `M` to `f⁻¹(B)`. -/
abbrev restrictOver (M : X.Modules) (B : X'.affineOpens) : (f ⁻¹ᵁ B.1).toScheme.Modules :=
  (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B.1).ι).obj M

/-- The hypothesis of IX.1.1 in degree `q`, over any base: the graded module `ℋ^q = ⨁ₖ R^qf_*(JᵏM)` is of finite type over
`⨁ₖ I'ᵏ`. Here `I'` is given by its ideals `I(B)` on the affine opens `B` of `X'`, and the condition says that, for every
affine open `B`, `⨁ₖ H^q(f⁻¹B, JᵏM)` is of finite type over `⨁ₖ I(B)ᵏ` (`ReesFinite`). These are the sections of `ℋ^q` and
of `⨁ₖ I'ᵏ` over `B`; the sheaf `ℋ^q` is not built. -/
def IsLocallyReesFinite (I : ∀ B : X'.affineOpens, Ideal Γ(X', B)) (M : X.Modules) (q : ℕ) : Prop :=
  ∀ B : X'.affineOpens, ReesFinite (idealOnAffine I B) (overAffine f B) (restrictOver f M B) q

variable [IsLocallyNoetherian X'] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

theorem isNoetherianRing_affineOpen (B : X'.affineOpens) : IsNoetherianRing Γ(B.1.toScheme, ⊤) :=
  IsLocallyNoetherian.component_noetherian (X := B.1.toScheme) ⟨⊤, isAffineOpen_top B.1.toScheme⟩

omit [IsLocallyNoetherian X'] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem isCoherent_restrictOver [IsLocallyNoetherian X] (M : X.Modules) [SheafOfModules.IsCoherent M]
    (B : X'.affineOpens) : (restrictOver f M B).IsCoherent :=
  have := AlgebraicGeometry.Modules.isCoherent_restrict M (f ⁻¹ᵁ B.1)
  ⟨(Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1,
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2⟩

omit [LocallyOfFiniteType f] in
/-- Over an affine open `B`, `R^q(f|_B)_*(M|_B)` is coherent if and only if `H^q(f⁻¹B, M)` is a finite `Γ(B)`-module. -/
theorem finite_H_restrictOver_iff (M : X.Modules) [M.IsQuasicoherent] (B : X'.affineOpens) (q : ℕ) :
    (letI := (restrictOver f M B).moduleOver (overAffine f B) q ⊤;
     Module.Finite Γ(B.1.toScheme, ⊤) ((restrictOver f M B).H q)) ↔
      SheafOfModules.IsCoherent
        (((Scheme.Modules.pushforward (f ∣_ B.1)).rightDerived q).obj (restrictOver f M B)) := by
  have : (restrictOver f M B).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor _ M
  exact finite_H_iff_isCoherent_rightDerived (f ∣_ B.1) (restrictOver f M B) q

/-- **IX.1.1 (0)**, over any locally noetherian base: let `f : X → X'` be separated of finite type, `X'` locally noetherian,
`I'` an ideal of `𝒪_{X'}` (given by its ideals on the affine opens) and `M` coherent. If the graded modules `ℋ^q` are of finite
type for `q = m, m + 1` (SGA's `n − 1`, `n`), then `R^mf_*M` and `R^{m+1}f_*M` are coherent. So the maps `r_m`, `r_{m+1}` are
isomorphisms, as SGA says.

Compared with SGA: the hypothesis is on each affine open (`IsLocallyReesFinite`); the maps `r_i` are not defined. -/
theorem isCoherent_rightDerived_of_isLocallyReesFinite (I : ∀ B : X'.affineOpens, Ideal Γ(X', B))
    (M : X.Modules) [SheafOfModules.IsCoherent M] (m : ℕ) (h₀ : IsLocallyReesFinite f I M m)
    (h₁ : IsLocallyReesFinite f I M (m + 1)) :
    SheafOfModules.IsCoherent (((Scheme.Modules.pushforward f).rightDerived m).obj M) ∧
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward f).rightDerived (m + 1)).obj M) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : M.IsQuasicoherent := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  have key : ∀ B : X'.affineOpens,
      ((letI := (restrictOver f M B).moduleOver (overAffine f B) m ⊤;
        Module.Finite Γ(B.1.toScheme, ⊤) ((restrictOver f M B).H m)) ∧
      (letI := (restrictOver f M B).moduleOver (overAffine f B) (m + 1) ⊤;
        Module.Finite Γ(B.1.toScheme, ⊤) ((restrictOver f M B).H (m + 1)))) := fun B => by
    have := isNoetherianRing_affineOpen B
    have := isCoherent_restrictOver f M B
    exact (comparisonTheoremStatement _ (idealOnAffine I B) _ (overAffine f B) (restrictOver f M B) m
      (h₀ B) (h₁ B)).1
  have hcov : iSup (fun B : X'.affineOpens => B.1) = ⊤ := iSup_affineOpens_eq_top X'
  refine ⟨?_, ?_⟩
  · exact AlgebraicGeometry.CoherentImageLocalBase.isCoherent_rightDerived_of_cover f M m
      (fun B : X'.affineOpens => B.1) hcov fun B => (finite_H_restrictOver_iff f M B m).1 (key B).1
  · exact AlgebraicGeometry.CoherentImageLocalBase.isCoherent_rightDerived_of_cover f M (m + 1)
      (fun B : X'.affineOpens => B.1) hcov fun B => (finite_H_restrictOver_iff f M B (m + 1)).1 (key B).2

/-- **IX.1.1 (1)–(3)**, over any locally noetherian base, on every affine open `B = Spec A` of `X'`: under the hypotheses of
`isCoherent_rightDerived_of_isLocallyReesFinite`, `φ_m` is an isomorphism, `φ_{m+1}` is injective, and the systems
`k ↦ H^q(f⁻¹B, M/J^{k+1}M)`, `q = m − 1, m`, are uniformly Mittag-Leffler (`ComparisonConclusion`).

Compared with SGA: SGA states (1)–(3) for the sheaves `R^if_*`; here they are stated for their sections over each affine open
(these sections are `H^i(f⁻¹B, -)`, but that identification is not used). The maps `ρ_i`, `ψ_i` (cohomology of `X̂`) are not
stated. -/
theorem comparisonConclusion_of_isLocallyReesFinite (I : ∀ B : X'.affineOpens, Ideal Γ(X', B))
    (M : X.Modules) [SheafOfModules.IsCoherent M] (m : ℕ) (h₀ : IsLocallyReesFinite f I M m)
    (h₁ : IsLocallyReesFinite f I M (m + 1)) (B : X'.affineOpens) :
    ComparisonConclusion (idealOnAffine I B) (overAffine f B) (restrictOver f M B) m := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := isNoetherianRing_affineOpen B
  have := isCoherent_restrictOver f M B
  exact (comparisonTheoremStatement _ (idealOnAffine I B) _ (overAffine f B) (restrictOver f M B) m
    (h₀ B) (h₁ B)).2

/-! ### IX.1.2 over any base -/

/-- Restricting the homothety of ratio `r` to an open `V` gives the homothety of ratio `r|_V`. -/
theorem restrictFunctor_map_smulEnd {Y : Scheme.{u}} (V : Y.Opens) (N : Y.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.restrictFunctor V.ι).map (N.smulEnd r) =
      ((Scheme.Modules.restrictFunctor V.ι).obj N).smulEnd (V.ι.appTop r) := by
  have hA : ∀ W : V.toScheme.Opens, V.ι.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
      Y.presheaf.map (homOfLE (le_top : V.ι ''ᵁ W ≤ ⊤)).op ≫ (V.ι.appIso W).hom := fun W => by
    rw [Scheme.Hom.appIso_hom, Scheme.Hom.naturality_assoc, ← Functor.map_comp]
    rfl
  have hs : ∀ W : V.toScheme.Opens, (V.ι.appIso W).inv
      (V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (V.ι.appTop r)) =
        Y.presheaf.map (homOfLE (le_top : V.ι ''ᵁ W ≤ ⊤)).op r := fun W => by
    have h := congrArg (fun φ : Γ(Y, ⊤) ⟶ Γ(V.toScheme, W) => (V.ι.appIso W).inv (φ r)) (hA W)
    simp only [CommRingCat.comp_apply, Iso.hom_inv_id_apply] at h
    exact h
  ext W m
  let m' : Γ(N, V.ι ''ᵁ W) := m
  change Y.presheaf.map (homOfLE (le_top : V.ι ''ᵁ W ≤ ⊤)).op r • m' =
    (V.ι.appIso W).inv (V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (V.ι.appTop r)) • m'
  rw [hs W]

/-- The ideal `t'𝒪_{X'}`, on the affine opens of `X'`. -/
def spanOnAffine (t : Γ(X', ⊤)) (B : X'.affineOpens) : Ideal Γ(X', B) :=
  Ideal.span {X'.presheaf.map (homOfLE le_top).op t}

omit [IsLocallyNoetherian X'] in
theorem idealOnAffine_spanOnAffine (t : Γ(X', ⊤)) (B : X'.affineOpens) :
    idealOnAffine (spanOnAffine t) B = Ideal.span {B.1.ι.appTop t} := by
  have he : B.1.topIso.hom (B.1.ι.appTop t) = X'.presheaf.map (homOfLE le_top).op t := by
    have hm : X'.presheaf.map (homOfLE (le_top : B.1.ι ''ᵁ ⊤ ≤ ⊤)).op ≫ B.1.topIso.hom =
        X'.presheaf.map (homOfLE (le_top : B.1 ≤ ⊤)).op := by
      rw [Scheme.Opens.topIso_hom]
      exact (X'.presheaf.map_comp _ _).symm
    exact congrArg (fun φ : Γ(X', ⊤) ⟶ Γ(X', B.1) => φ t) hm
  ext x
  rw [idealOnAffine, spanOnAffine, Ideal.mem_comap, ← he, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨B.1.topIso.inv a, B.1.topIso.commRingCatIsoToRingEquiv.injective ?_⟩
    change B.1.topIso.hom (B.1.topIso.inv a * B.1.ι.appTop t) = B.1.topIso.hom x
    rw [map_mul, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, ha]
  · rintro ⟨a, rfl⟩
    exact ⟨B.1.topIso.hom a, (map_mul _ _ _).symm⟩

/-- **IX.1.2** over any locally noetherian base: let `I' = t'𝒪_{X'}` for a section `t'` of `𝒪_{X'}`, and `t = f^*t'`. If `t` is
`M`-regular (the homothety of ratio `t` of `M` is a monomorphism) and `R^qf_*M` is coherent, then the hypothesis of IX.1.1 holds
in degree `q`: `ℋ^q` is of finite type on every affine open (`IsLocallyReesFinite`).

Compared with SGA: none, except that SGA states it for `q = n − 1, n` together, and that `ℋ^q` is replaced by the condition on
affine opens. -/
theorem isLocallyReesFinite_of_isCoherent (M : X.Modules) [SheafOfModules.IsCoherent M] (t : Γ(X', ⊤)) (q : ℕ)
    (hreg : Mono (M.smulEnd (f.appTop t)))
    (hcoh : SheafOfModules.IsCoherent (((Scheme.Modules.pushforward f).rightDerived q).obj M)) :
    IsLocallyReesFinite f (spanOnAffine t) M q := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : M.IsQuasicoherent := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  intro B
  have := isNoetherianRing_affineOpen B
  have := isCoherent_restrictOver f M B
  rw [idealOnAffine_spanOnAffine]
  refine reesFinitenessOfRegularStatement _ _ _ (overAffine f B) (restrictOver f M B) q ?_ ?_
  · have hel : (overAffine f B).specStructureRingHom (B.1.ι.appTop t) = (f ⁻¹ᵁ B.1).ι.appTop (f.appTop t) := by
      rw [overAffine, specStructureRingHom_comp_isoSpec_apply, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, morphismRestrict_ι]
    rw [hel, ← restrictFunctor_map_smulEnd]
    exact Functor.map_mono _ _
  · refine (finite_H_restrictOver_iff f M B q).2 ?_
    have := hcoh
    have : SheafOfModules.IsCoherent
        (((Scheme.Modules.pushforward f).rightDerived q ⋙ Scheme.Modules.restrictFunctor B.1.ι).obj M) :=
      AlgebraicGeometry.Modules.isCoherent_restrict (((Scheme.Modules.pushforward f).rightDerived q).obj M) B.1
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := B.1.toScheme.ringCatSheaf)
      ((ProjectiveCoherentImage.higherDirectImageRestrictIsoScheme f B.1 q).app M)

end AnyBase

end SGA.SGA2.ExposeIX
