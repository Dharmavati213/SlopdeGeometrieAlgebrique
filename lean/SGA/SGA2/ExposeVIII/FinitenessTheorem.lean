/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.CodimDepth
import SGA.Foundations.Dimension.LocallyImmersibleRegular
import SGA.Foundations.Cohomology.LocalCohomologySheaf
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.DepthDimensionCriterionGlobal

/-!
# SGA 2, Exposé VIII, §2: the finiteness theorem

Let `X` be a locally noetherian scheme, `Y ⊆ X` closed with complement `U`, `j : U ⟶ X` the
inclusion, `F` a coherent `𝒪_X`-module and `c(x) = codim({x}‾ ∩ Y, {x}‾)`
(`TopologicalSpace.codimInClosure`). SGA 2 VIII.2.3 says that, when `X` is locally immersible in
a regular scheme, the following are equivalent:

* (i) `depth F_x > n − c(x)` for every `x ∈ U`;
* (ii) `depth F_x ≥ n` for every `x ∈ U` with `c(x) = 1`;
* (iii) `ℋⁱ_Y(F)` is coherent for every `i ≤ n`;
* (iv) `R^i j_*(F|_U)` is coherent for every `i < n`.

This file proves it (`finiteness_tfae`), on the Stacks Project's vocabulary (Stacks'
`Module.depth`, coherence `SheafOfModules.IsCoherent`, `R^i j_*` the right derived functors of
`Scheme.Modules.pushforward j`, `ℋⁱ_Y` = `Scheme.Modules.localCohomology`):

* (i) ⇔ (ii) holds on every locally noetherian `X`
  (`forall_lt_depth_add_codimInClosure_iff`): one direction is trivial, the other is the
  codimension-one reduction `TopologicalSpace.lt_add_codimInClosure_of_forall_codimInClosure_eq_one`
  applied to the depth, which drops at most by the codimension along a specialization
  ([Stacks, Tag 0FCC]). SGA deduces it from the single-degree statements VIII.2.1/2.2 and local
  duality; this route needs neither.
* (i) ⇔ (iv) is [Stacks, Tag 0BJY] (`forall_lt_depth_add_codimInClosure_iff_forall_isCoherent`),
  under Stacks' hypotheses "universally catenary, formal fibres `(Sₙ)`", which local
  immersibility in a regular scheme implies (`Scheme.IsLocallyImmersibleInRegular`).
* (iii) ⇔ (iv) is [Stacks, Tag 0A45] (`Scheme.Modules.forall_isCoherent_localCohomology_iff`),
  on every locally noetherian `X`.

So the hypothesis of SGA 2 X.2.1/X.2.2 and XI–XII in the form (ii) gives Stacks' form (i)
directly (`lt_depth_add_codimInClosure_of_le_depth`), and (iv) under local immersibility
(`forall_isCoherent_rightDerived_of_le_depth`). The same two implications are proved for a
coherent module on `U` only (`lt_depth_add_codimInClosure_of_le_depth_of_opens`,
`forall_isCoherent_rightDerived_of_le_depth_of_opens`), the form used in VIII.3.

The single-degree theorem VIII.2.1 and its corollary VIII.2.2 are stated here
(`FinitenessTheoremStatement`, `FinitenessTheoremCodimOneStatement`), with the trivial half of
VIII.2.2 proved; they are proved, through local duality, in `SGA.SGA2.ExposeVIII.SingleDegree` and
`SGA.SGA2.ExposeVIII.CodimOne`. VIII.2.4 (bounded projective dimension on a regular scheme) is
stated as `ProjectiveDimensionBoundedStatement`, and proved in
`SGA.SGA2.ExposeVIII.ProjectiveDimension`; it is not needed here.

§1 of the exposé (the biduality spectral sequence VIII.1.1–1.2, and the generalities 1.3–1.4 on
injective resolutions of complexes, which are Mathlib's `InjectiveResolution` and Stacks'
`CochainComplex` resolutions) is not formalized.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)
open Stacks.LocalCohomologySequence
  (forall_lt_depth_add_topCodim_iff_forall_isCoherent_rightDerived_opens_ι)

namespace SGA.SGA2.ExposeVIII

variable {X : Scheme.{u}}

/-! ### VIII.2.1 and VIII.2.2 (statements) -/

/-- SGA 2 VIII.2.1 (proved as `finitenessTheoremStatement` in
`SGA.SGA2.ExposeVIII.SingleDegree`): let `X` be locally noetherian and locally immersible in a
regular scheme, `Y ⊆ X` closed with complement `U`, `F` a coherent `𝒪_X`-module and `i ≥ 0`. If
`H^{i - c(x)}_{𝔪_x}(F_x) = 0` for every `x ∈ U` (a condition only when `c(x) ≤ i`), then
`ℋⁱ_Y(F)` is coherent. Local cohomology of `F_x` is Mathlib's `localCohomology` of the
`𝒪_{X,x}`-module `F_x` at the maximal ideal; `ℋⁱ_Y(F)` is `Scheme.Modules.localCohomology`.
SGA's proof needs the local duality of SGA 2 V and the spectral sequence VIII.1.1. -/
def FinitenessTheoremStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X], X.IsLocallyImmersibleInRegular →
    ∀ (U : X.Opens) (F : X.Modules) [F.IsCoherent] (i : ℕ),
      (∀ x ∈ U, ∀ c : ℕ, codimInClosure (U : Set X)ᶜ x = c → c ≤ i →
        IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - c)).obj
          (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))) →
      ((Scheme.Modules.localCohomology (U : Set X)ᶜ i).obj F).IsCoherent

/-- SGA 2 VIII.2.2 (proved as `finitenessTheoremCodimOneStatement` in
`SGA.SGA2.ExposeVIII.CodimOne`): under the hypotheses of VIII.2.1 (with `i ≥ 1`), condition
a) of VIII.2.1 is equivalent to: c) `H^{i-1}_{𝔪_x}(F_x) = 0` for every `x ∈ U` with `c(x) = 1`.
The direction a) ⇒ c) is `vanishing_of_codimInClosure_eq_one`; c) ⇒ a) is proved in SGA through
local duality. -/
def FinitenessTheoremCodimOneStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X], X.IsLocallyImmersibleInRegular →
    ∀ (U : X.Opens) (F : X.Modules) [F.IsCoherent] (i : ℕ), 1 ≤ i →
      ((∀ x ∈ U, ∀ c : ℕ, codimInClosure (U : Set X)ᶜ x = c → c ≤ i →
        IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - c)).obj
          (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))) ↔
       (∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
        IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - 1)).obj
          (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))))

/-- SGA 2 VIII.2.2, a) ⇒ c): the condition of VIII.2.1 at the points with `c(x) = 1`. -/
theorem vanishing_of_codimInClosure_eq_one (U : X.Opens) (F : X.Modules) (i : ℕ) (hi : 1 ≤ i)
    (h : ∀ x ∈ U, ∀ c : ℕ, codimInClosure (U : Set X)ᶜ x = c → c ≤ i →
      IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - c)).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))))
    (x : X) (hx : x ∈ U) (hc : codimInClosure (U : Set X)ᶜ x = 1) :
    IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - 1)).obj
      (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))) :=
  h x hx 1 (by exact_mod_cast hc) hi

/-! ### VIII.2.4 (statement) -/

/-- SGA 2 VIII.2.4 (proved as `projectiveDimensionBoundedStatement` in
`SGA.SGA2.ExposeVIII.ProjectiveDimension`): let `X` be a noetherian scheme whose local rings are
regular and `F` a coherent `𝒪_X`-module. Then the projective dimension of `F_x` over `𝒪_{X,x}` is
bounded above as `x` runs over `X`. SGA's proof: the projective dimension is finite at each point
(regular local rings have finite global dimension), upper semicontinuous, and `X` is
quasi-compact. The affine case is proved in the Stacks Project in Lean only as a private lemma
(`StacksDraft.Perfect.exists_hasProjectiveDimensionLE`, used for [Stacks, Tag 066Z]). VIII.2.4
serves in SGA only to reduce VIII.2.1–2.3 to modules of finite projective dimension, which the
proof of VIII.2.3 below does not need. -/
def ProjectiveDimensionBoundedStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (F : X.Modules) [F.IsCoherent], ∃ N : ℕ, ∀ x : X,
      HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)) N

/-! ### VIII.2.3 -/

section FinitenessTheorem

variable [IsLocallyNoetherian X] (U : X.Opens) (F : X.Modules) [F.IsCoherent] (n : ℕ)

/-- SGA 2 VIII.2.3, (ii) ⇒ (i), on any locally noetherian scheme: if `depth F_y ≥ n` at every
`y ∈ U` with `c(y) = 1`, then `depth F_x + c(x) > n` at every `x ∈ U`. (SGA proves it through
VIII.2.2 and needs `X` locally immersible in a regular scheme; the codimension-one reduction and
[Stacks, Tag 0FCC] need no such hypothesis.) -/
theorem lt_depth_add_codimInClosure_of_le_depth
    (h : ∀ y ∈ U, codimInClosure (U : Set X)ᶜ y = 1 →
      (n : ℕ∞) ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
        (F.presheaf.stalk y))
    {x : X} (hx : x ∈ U) :
    (n : ℕ∞) < Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x) + codimInClosure (U : Set X)ᶜ x := by
  refine lt_add_codimInClosure_of_forall_codimInClosure_eq_one
    (fun y => Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
      (F.presheaf.stalk y)) n (fun a b hab _ _ => ?_) (fun y hy => h y (not_not.mp hy))
    (not_not.mpr hx)
  have key := Scheme.Modules.depth_stalk_le_depth_stalk_add_topCodim F hab
  exact_mod_cast key

/-- SGA 2 VIII.2.3, (i) ⇔ (ii), on any locally noetherian scheme. -/
theorem forall_lt_depth_add_codimInClosure_iff :
    (∀ x ∈ U, (n : ℕ∞) < Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x) + codimInClosure (U : Set X)ᶜ x) ↔
      ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
        (n : ℕ∞) ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (F.presheaf.stalk x) :=
  ⟨fun h x hx hc => le_of_lt_add_codimInClosure (h x hx) hc,
    fun h _ hx => lt_depth_add_codimInClosure_of_le_depth U F n h hx⟩

/-- SGA 2 VIII.2.3, (i) ⇔ (iv), under the hypotheses of [Stacks, Tag 0BJY] (`X` universally
catenary, formal fibres of the local rings at points of `Y` satisfying `(Sₙ)`), which hold when
`X` is locally immersible in a regular scheme
(`forall_lt_depth_add_codimInClosure_iff_forall_isCoherent`). -/
theorem forall_lt_depth_add_codimInClosure_iff_forall_isCoherent_of_isUniversallyCatenary
    (hX : Scheme.IsUniversallyCatenary X)
    (hformal : ∀ z : X, z ∉ U →
      Stacks.LocalCohomology.FormalFibersHavePropertySk (X.presheaf.stalk z) n) :
    (∀ x ∈ U, (n : ℕ∞) < Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x) + codimInClosure (U : Set X)ᶜ x) ↔
      ∀ i < n, (((Scheme.Modules.pushforward U.ι).rightDerived i).obj
        ((Scheme.Modules.restrictFunctor U.ι).obj F)).IsCoherent := by
  have hFU : (F.restrict U.ι).IsCoherent :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion U.ι F
      inferInstance
  refine Iff.trans ?_ (forall_lt_depth_add_topCodim_iff_forall_isCoherent_rightDerived_opens_ι
      U (F.restrict U.ι) n hX hformal)
  have hdepth : ∀ x : U.toScheme,
      Module.depth (U.toScheme.presheaf.stalk x) (maximalIdeal (U.toScheme.presheaf.stalk x))
          ((F.restrict U.ι).presheaf.stalk x) =
        Module.depth (X.presheaf.stalk (U.ι.base x)) (maximalIdeal (X.presheaf.stalk (U.ι.base x)))
          (F.presheaf.stalk (U.ι.base x)) :=
    fun x => Scheme.Modules.depth_stalk_restrict U.ι F x
  constructor
  · intro h x _ z hz hzx
    rw [hdepth x]
    exact (h _ x.2).trans_le (add_le_add_right (codimInClosure_le hz hzx) _)
  · intro h x hx
    refine (lt_add_codimInClosure_iff n _).mpr fun z hz hzx => ?_
    have hdx := hdepth ⟨x, hx⟩
    by_cases hsupp : (⟨x, hx⟩ : U.toScheme) ∈ SheafOfModules.supp (F.restrict U.ι)
    · have := h ⟨x, hx⟩ hsupp z hz hzx
      rwa [hdx] at this
    · have hsub : Subsingleton ((F.restrict U.ι).presheaf.stalk ⟨x, hx⟩) :=
        not_nontrivial_iff_subsingleton.mp
          (fun hnt => hsupp ((SheafOfModules.mem_supp_iff_nontrivial_stalk _ _).mpr hnt))
      have htop : Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (F.presheaf.stalk x) = ⊤ := by
        let x' : U.toScheme := ⟨x, hx⟩
        have h0 := Module.depth_eq_top_of_subsingleton
          (R := U.toScheme.presheaf.stalk x') (M := (F.restrict U.ι).presheaf.stalk x')
          (maximalIdeal (U.toScheme.presheaf.stalk x'))
        rw [hdx] at h0
        exact h0
      rw [htop, top_add]
      exact ENat.natCast_lt_top n

/-- SGA 2 VIII.2.3, (i) ⇔ (iv): if `X` is locally immersible in a regular scheme, then
`depth F_x + c(x) > n` for every `x ∈ U` if and only if `R^i j_*(F|_U)` is coherent for every
`i < n` ([Stacks, Tag 0BJY]). -/
theorem forall_lt_depth_add_codimInClosure_iff_forall_isCoherent
    (hX : X.IsLocallyImmersibleInRegular) :
    (∀ x ∈ U, (n : ℕ∞) < Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x) + codimInClosure (U : Set X)ᶜ x) ↔
      ∀ i < n, (((Scheme.Modules.pushforward U.ι).rightDerived i).obj
        ((Scheme.Modules.restrictFunctor U.ι).obj F)).IsCoherent :=
  forall_lt_depth_add_codimInClosure_iff_forall_isCoherent_of_isUniversallyCatenary U F n
    hX.isUniversallyCatenary fun z _ => hX.formalFibersHavePropertySk z n

/-- **SGA 2 VIII.2.3.** Let `X` be locally noetherian and locally immersible in a regular scheme,
`U ⊆ X` open with complement `Y`, `j : U ⟶ X` the inclusion, `F` a coherent `𝒪_X`-module and
`n ≥ 0`. The following are equivalent:
(i) `depth F_x > n − c(x)` for every `x ∈ U` (written `depth F_x + c(x) > n`);
(ii) `depth F_x ≥ n` for every `x ∈ U` with `c(x) = 1`;
(iii) `ℋⁱ_Y(F)` is coherent for every `i ≤ n`;
(iv) `R^i j_*(F|_U)` is coherent for every `i < n`.
Here `c(x) = codim({x}‾ ∩ Y, {x}‾)`; depth is Stacks' `Module.depth` (`⊤` for `F_x = 0`, as in
SGA). SGA's `n` is any integer; for `n < 0` all four conditions hold trivially. -/
theorem finiteness_tfae (hX : X.IsLocallyImmersibleInRegular) :
    List.TFAE [
      ∀ x ∈ U, (n : ℕ∞) < Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x) + codimInClosure (U : Set X)ᶜ x,
      ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
        (n : ℕ∞) ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (F.presheaf.stalk x),
      ∀ i ≤ n, ((Scheme.Modules.localCohomology (U : Set X)ᶜ i).obj F).IsCoherent,
      ∀ i < n, (((Scheme.Modules.pushforward U.ι).rightDerived i).obj
        ((Scheme.Modules.restrictFunctor U.ι).obj F)).IsCoherent] := by
  tfae_have 1 ↔ 2 := forall_lt_depth_add_codimInClosure_iff U F n
  tfae_have 1 ↔ 4 := forall_lt_depth_add_codimInClosure_iff_forall_isCoherent U F n hX
  tfae_have 3 ↔ 4 := Scheme.Modules.forall_isCoherent_localCohomology_iff U F n
  tfae_finish

/-- SGA 2 VIII.2.3, (ii) ⇒ (iv): on a scheme locally immersible in a regular scheme, if
`depth F_x ≥ n` at every `x ∈ U` with `c(x) = 1`, then `R^i j_*(F|_U)` is coherent for `i < n`. -/
theorem forall_isCoherent_rightDerived_of_le_depth (hX : X.IsLocallyImmersibleInRegular)
    (h : ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
      (n : ℕ∞) ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x)) :
    ∀ i < n, (((Scheme.Modules.pushforward U.ι).rightDerived i).obj
      ((Scheme.Modules.restrictFunctor U.ι).obj F)).IsCoherent :=
  ((finiteness_tfae U F n hX).out 2 4).mp h

end FinitenessTheorem

/-! ### VIII.2.3 for a module on `U`

VIII.3.1 and VIII.3.2 apply VIII.2.3 to a coherent module `F` on `U` only (SGA extends it to `X`
first, EGA I 9.4.3); [Stacks, Tag 0BJY] is stated in that form. -/

section OnOpen

variable [IsLocallyNoetherian X] (U : X.Opens) (F : U.toScheme.Modules) [F.IsCoherent] (n : ℕ)

/-- SGA 2 VIII.2.3, (ii) ⇒ (i), for a coherent module `F` on the open `U`: if `depth F_y ≥ n` at
every `y ∈ U` with `c(y) = 1`, then `depth F_x + c(x) > n` at every `x ∈ U`. -/
theorem lt_depth_add_codimInClosure_of_le_depth_of_opens
    (h : ∀ y : U.toScheme, codimInClosure (U : Set X)ᶜ (U.ι.base y) = 1 →
      (n : ℕ∞) ≤ Module.depth (U.toScheme.presheaf.stalk y)
        (maximalIdeal (U.toScheme.presheaf.stalk y)) (F.presheaf.stalk y))
    (x : U.toScheme) :
    (n : ℕ∞) < Module.depth (U.toScheme.presheaf.stalk x)
        (maximalIdeal (U.toScheme.presheaf.stalk x)) (F.presheaf.stalk x) +
      codimInClosure (U : Set X)ᶜ (U.ι.base x) := by
  classical
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let pt : ∀ y : X, y ∈ U → U.toScheme := fun y hy => ⟨y, hy⟩
  let d : X → ℕ∞ := fun y => if hy : y ∈ U then
    Module.depth (U.toScheme.presheaf.stalk (pt y hy))
      (maximalIdeal (U.toScheme.presheaf.stalk (pt y hy))) (F.presheaf.stalk (pt y hy)) else 0
  have hd : ∀ (y : X) (hy : y ∈ U), d y = Module.depth (U.toScheme.presheaf.stalk (pt y hy))
      (maximalIdeal (U.toScheme.presheaf.stalk (pt y hy))) (F.presheaf.stalk (pt y hy)) :=
    fun y hy => by simp only [d, hy, dite_true]
  have key := lt_add_codimInClosure_of_forall_codimInClosure_eq_one (Y := (U : Set X)ᶜ) d n
    (fun a b hab ha hb => ?_) (fun y hy hc => ?_) (x := U.ι.base x) (not_not.mpr x.2)
  · have hx : d (U.ι.base x) = Module.depth (U.toScheme.presheaf.stalk x)
        (maximalIdeal (U.toScheme.presheaf.stalk x)) (F.presheaf.stalk x) := hd _ x.2
    rwa [hx] at key
  · have ha' := not_not.mp ha
    have hb' := not_not.mp hb
    have hab' : pt a ha' ⤳ pt b hb' := (Topology.IsInducing.subtypeVal.specializes_iff).mp hab
    have hdep := Scheme.Modules.depth_stalk_le_depth_stalk_add_topCodim F hab'
    have hcod := IrreducibleClosedsCodim.topCodim_closureSingleton_map_isOpenEmbedding
      U.ι.isOpenEmbedding (pt b hb') (pt a ha')
    rw [hd a ha', hd b hb']
    rw [← hcod] at hdep
    exact_mod_cast hdep
  · rw [hd y (not_not.mp hy)]
    exact h _ hc

/-- SGA 2 VIII.2.3, (ii) ⇒ (iv), for a coherent module `F` on the open `U` of a scheme locally
immersible in a regular scheme: if `depth F_y ≥ n` at every `y ∈ U` with `c(y) = 1`, then
`R^p j_* F` is coherent for every `p < n` ([Stacks, Tag 0BJY] and the codimension-one
reduction). -/
theorem forall_isCoherent_rightDerived_of_le_depth_of_opens (hX : X.IsLocallyImmersibleInRegular)
    (h : ∀ y : U.toScheme, codimInClosure (U : Set X)ᶜ (U.ι.base y) = 1 →
      (n : ℕ∞) ≤ Module.depth (U.toScheme.presheaf.stalk y)
        (maximalIdeal (U.toScheme.presheaf.stalk y)) (F.presheaf.stalk y)) :
    ∀ p < n, (((Scheme.Modules.pushforward U.ι).rightDerived p).obj F).IsCoherent := by
  refine (forall_lt_depth_add_topCodim_iff_forall_isCoherent_rightDerived_opens_ι
    U F n hX.isUniversallyCatenary fun z _ => hX.formalFibersHavePropertySk z n).mp ?_
  intro x _ z hz hzx
  exact (lt_depth_add_codimInClosure_of_le_depth_of_opens U F n h x).trans_le
    (add_le_add_right (codimInClosure_le hz hzx) _)

end OnOpen

end SGA.SGA2.ExposeVIII
