/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Factorial
import SGA.SGA2.ExposeX.LefschetzCondition
import StacksFrontier.AlgebraicGeometry.Thickenings.PicardSequence

/-!
# SGA 2, Exposé XI, §§1–2 and 3.12, 3.18: the Picard group of the formal completion

Let `X` be a locally noetherian scheme, `ℐ` a coherent ideal, `Y = V(ℐ)`,
`Y_n = (Y, 𝒪_X/ℐ^{n+1})`, `P_n = ℐ^{n+1}/ℐ^{n+2}` and `X̂` the formal completion of `X` along `Y`.
SGA 2 XI.1.1 compares `Pic(X̂)` with `Pic(Y_n)` through the exact sequences
`H¹(Y, P_n) → Pic(Y_{n+1}) → Pic(Y_n) → H²(Y, P_n)`; XI.2.1 compares `Pic(U)`, `U ⊇ Y` open, with
`Pic(X̂)` under the Lefschetz conditions `Lef(X, Y)` and `Leff(X, Y)` of Exposé X; XI.2.2 combines
them, XI.3.12 adds parafactoriality at the points off `U` to reach `Pic(X)`, and XI.3.18 is the
resulting global Lefschetz theorem for `Pic`.

No library defines `Pic(X̂)`. Following the Stacks Project in Lean (and `SGA.SGA2.ExposeX`), a
coherent `𝒪_X̂`-module is a coherent adic system on the tower of infinitesimal neighbourhoods
(`Stacks.Coherent.CoherentAdicSystems`); here an *invertible* `𝒪_X̂`-module is one whose `n`-th
term is the direct image of an invertible `𝒪_{Y_n}`-module (`IsInvertibleAdic`), and `Pic(X̂)` is
the set of isomorphism classes of these, so that statements on `Pic(X̂)` are stated on modules.
`Lef` and `Leff` are those of `SGA.SGA2.ExposeX.LefschetzCondition`. `H^i(Y, P_n)` is the sheaf
cohomology of the ideal sheaf of the first-order thickening `Y_n ⟶ Y_{n+1}`
(`Stacks.Thickenings.idealAddSheafOnSub`, the sheaf of [Stacks, Tag 0C6R]).

## Main results

* `IsInvertibleAdic`: invertible modules on `X̂`.
* `bijective_completion_map_of_lef`, `nonempty_iso_of_completion_iso_of_lef`: XI.2.1, first
  assertion (`𝐏(U) → 𝐏(X̂)` fully faithful, hence `Pic(U) → Pic(X̂)` injective), from X.2.3 (i).
* `FormalPicardStatement` (XI.1.1), `CompletionPicardStatement` (XI.2.1, `Leff` part),
  `RestrictionPicardStatement` (XI.2.2), `PicardLefschetzStatement` (XI.3.12) and
  `PicardLefschetzTheoremStatement` (XI.3.18) are statements;
  `picardLefschetzTheoremStatement_of_picardLefschetzStatement` deduces XI.3.18 from XI.3.12 and
  XI.3.13 (SGA's proof).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA2.ExposeXI

open Stacks.FundamentalGroup (Neighborhood)

/-- `Ext` of abelian sheaves on a topological space is computed in the universe of the sections
(the category has enough injectives); needed to write `H^i(Y, P_n)`. -/
local instance hasExtAbelianSheaf (T : TopCat.{u}) :
    HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} T) :=
  hasExt_of_enoughInjectives _

variable {X : Scheme.{u}} (Y : X.IdealSheafData)

private lemma pow_succ_succ_le (n : ℕ) : Y ^ (n + 1 + 1) ≤ Y ^ (n + 1) :=
  Scheme.IdealSheafData.le_def.mpr fun _ ↦ Ideal.pow_le_pow_right (Nat.le_succ _)

/-- `H^i(Y, P_n) = 0`, `P_n = ℐ^{n+1}/ℐ^{n+2}`: the `i`-th cohomology of the ideal sheaf of the
first-order thickening `Y_n = V(ℐ^{n+1}) ⟶ Y_{n+1} = V(ℐ^{n+2})` vanishes. -/
def LayerCohomologyVanishes (n i : ℕ) : Prop :=
  Subsingleton (Sheaf.H (Stacks.Thickenings.idealAddSheafOnSub
    (Scheme.IdealSheafData.inclusion (pow_succ_succ_le Y n))) i)

/-- SGA 2 XI (notation): `ℰ` is an invertible module on the formal completion `X̂` of `X` along
`Y`: its `n`-th term is the direct image of an invertible module on `Y_n = V(ℐ^{n+1})`. -/
def IsInvertibleAdic [IsLocallyNoetherian X] (E : Stacks.Coherent.CoherentAdicSystems Y) : Prop :=
  ∀ n : ℕ, ∃ M : (Y ^ (n + 1)).subscheme.Modules, Stacks.Ample.IsInvertibleModule _ M ∧
    Nonempty ((Scheme.Modules.pushforward (Y ^ (n + 1)).subschemeι).obj M ≅ E.obj.obj (op n))

/-- The closed immersion `Y_n ⟶ U` of the `n`-th infinitesimal neighbourhood of `Y` into an open
`U ⊇ Y`. -/
noncomputable def thickeningToOpen (n : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    (Y ^ (n + 1)).subscheme ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι (Y ^ (n + 1)).subschemeι (by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Opens.range_ι,
      Scheme.IdealSheafData.support_pow_succ]
    exact hU)

/-! ### XI.1.1 -/

/-- SGA 2 XI.1.1 (statement). Let `p ∈ ℕ`.
(i) If `H¹(Y, P_n) = 0` for `n ≥ p`, then `Pic(X̂) → Pic(Y_n)` is injective for `n ≥ p`: two
invertible `𝒪_X̂`-modules whose `n`-th terms are isomorphic are isomorphic.
(ii) If `H¹(Y, P_n) = H²(Y, P_n) = 0` for `n ≥ p`, it is bijective for `n ≥ p`: moreover every
invertible `𝒪_{Y_n}`-module is the `n`-th term of an invertible `𝒪_X̂`-module. -/
def FormalPicardStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (Y : X.IdealSheafData) (p : ℕ),
    ((∀ n ≥ p, LayerCohomologyVanishes Y n 1) →
      ∀ n ≥ p, ∀ E F : Stacks.Coherent.CoherentAdicSystems Y, IsInvertibleAdic Y E →
        IsInvertibleAdic Y F → Nonempty (E.obj.obj (op n) ≅ F.obj.obj (op n)) →
          Nonempty (E ≅ F)) ∧
    ((∀ n ≥ p, LayerCohomologyVanishes Y n 1 ∧ LayerCohomologyVanishes Y n 2) →
      ∀ n ≥ p, ∀ M : (Y ^ (n + 1)).subscheme.Modules, Stacks.Ample.IsInvertibleModule _ M →
        ∃ E : Stacks.Coherent.CoherentAdicSystems Y, IsInvertibleAdic Y E ∧
          Nonempty ((Scheme.Modules.pushforward (Y ^ (n + 1)).subschemeι).obj M ≅
            E.obj.obj (op n)))

/-! ### XI.2.1 -/

section Lef

/-- A functor bijective on the morphisms between two objects `L`, `M` (both ways) and injective
on their endomorphisms reflects isomorphisms between them. -/
private lemma nonempty_iso_of_bijective_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {L M : C} (hLM : Function.Bijective (fun f : L ⟶ M ↦ F.map f))
    (hML : Function.Bijective (fun f : M ⟶ L ↦ F.map f))
    (hLL : Function.Injective (fun f : L ⟶ L ↦ F.map f))
    (hMM : Function.Injective (fun f : M ⟶ M ↦ F.map f)) (e : F.obj L ≅ F.obj M) :
    Nonempty (L ≅ M) := by
  obtain ⟨f, hf⟩ := hLM.2 e.hom
  obtain ⟨g, hg⟩ := hML.2 e.inv
  simp only at hf hg
  refine ⟨⟨f, g, hLL ?_, hMM ?_⟩⟩
  · simp only [F.map_comp, F.map_id, hf, hg, e.hom_inv_id]
  · simp only [F.map_comp, F.map_id, hf, hg, e.inv_hom_id]

variable [IsNoetherian X] {Y}

/-- An invertible module is finite locally free. -/
theorem isFiniteLocallyFree_of_isInvertibleModule {Z : Scheme.{u}} (L : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z L] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L :=
  ((Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one L).1
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L |>.2 ‹_›)).isFiniteLocallyFree

/-- XI.2.1, first assertion: if `Lef(X, Y)`, then for every open `U ⊇ Y` the completion functor
`𝐏(U) → 𝐏(X̂)` is fully faithful (X.2.3 (i), [Stacks, Tag 0EKP]). Here `X` is noetherian and the
invertible modules are taken among the coherent ones (as all are, `X` being noetherian). -/
theorem bijective_completion_map_of_lef (h : SGA.SGA2.ExposeX.Lef X Y) (U : Neighborhood X Y)
    (L M : AlgebraicGeometry.SheafOfModules.CoherentModules
      (Neighborhood.open X Y U).toScheme.ringCatSheaf)
    [Stacks.Ample.IsInvertibleModule _ L.obj] [Stacks.Ample.IsInvertibleModule _ M.obj] :
    Function.Bijective (fun f : L ⟶ M ↦ (Stacks.Algebraization.completionFunctor
      (Neighborhood.open X Y U).toScheme (Neighborhood.toSchemeHom X Y U).ker).map f) :=
  h.fullyFaithful_completion U L M (isFiniteLocallyFree_of_isInvertibleModule L.obj)
    (isFiniteLocallyFree_of_isInvertibleModule M.obj)

/-- XI.2.1: if `Lef(X, Y)`, then `Pic(U) → Pic(X̂)` is injective for every open `U ⊇ Y`: two
invertible modules on `U` with isomorphic completions are isomorphic. -/
theorem nonempty_iso_of_completion_iso_of_lef (h : SGA.SGA2.ExposeX.Lef X Y) (U : Neighborhood X Y)
    (L M : AlgebraicGeometry.SheafOfModules.CoherentModules
      (Neighborhood.open X Y U).toScheme.ringCatSheaf)
    [Stacks.Ample.IsInvertibleModule _ L.obj] [Stacks.Ample.IsInvertibleModule _ M.obj]
    (e : (Stacks.Algebraization.completionFunctor (Neighborhood.open X Y U).toScheme
      (Neighborhood.toSchemeHom X Y U).ker).obj L ≅ (Stacks.Algebraization.completionFunctor
        (Neighborhood.open X Y U).toScheme (Neighborhood.toSchemeHom X Y U).ker).obj M) :
    Nonempty (L ≅ M) :=
  nonempty_iso_of_bijective_map _ (bijective_completion_map_of_lef h U L M)
    (bijective_completion_map_of_lef h U M L) (bijective_completion_map_of_lef h U L L).1
    (bijective_completion_map_of_lef h U M M).1 e

end Lef

/-- SGA 2 XI.2.1, `Leff` part (statement): if `Leff(X, Y)`, then `lim_U Pic(U) → Pic(X̂)` is
bijective. Injectivity is `nonempty_iso_of_completion_iso_of_lef`; the statement is surjectivity:
every invertible `𝒪_X̂`-module is the completion of an invertible module on some open `V ⊇ Y`. -/
def CompletionPicardStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (Y : X.IdealSheafData), SGA.SGA2.ExposeX.Leff X Y →
    ∀ F : Stacks.Coherent.CoherentAdicSystems Y, IsInvertibleAdic Y F →
      ∃ V : X.Opens, (Y.support : Set X) ⊆ V ∧
        ∃ G : AlgebraicGeometry.SheafOfModules.CoherentModules V.toScheme.ringCatSheaf,
          Stacks.Ample.IsInvertibleModule _ G.obj ∧
          Nonempty (((Stacks.Algebraization.completionFunctor V.toScheme (Y.comap V.ι)).obj G).obj ≅
            (F.obj ⋙ Scheme.Modules.restrictFunctor V.ι))

/-! ### XI.2.2, XI.3.12, XI.3.18 -/

/-- SGA 2 XI.2.2 (statement). Let `p ∈ ℕ`. If `Lef(X, Y)` and `H¹(Y, P_n) = 0` for `n ≥ p`, then
`Pic(U) → Pic(Y_n)` is injective for every open `U ⊇ Y` and `n ≥ p` (hence so is
`Pic(X) → Pic(U)`, taking `U = X`). If `Leff(X, Y)` and `H¹(Y, P_n) = H²(Y, P_n) = 0` for
`n ≥ p`, then `lim_U Pic(U) → Pic(Y_n)` is bijective for `n ≥ p`; given the injectivity, this is
the statement that every class on `Y_n` comes from some `U`. -/
def RestrictionPicardStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (Y : X.IdealSheafData) (p : ℕ),
    (SGA.SGA2.ExposeX.Lef X Y → (∀ n ≥ p, LayerCohomologyVanishes Y n 1) →
      ∀ n ≥ p, ∀ (U : X.Opens) (hU : (Y.support : Set X) ⊆ U),
        Function.Injective (Stacks.Picard.schemePullbackClass (thickeningToOpen Y n U hU))) ∧
    (SGA.SGA2.ExposeX.Leff X Y →
      (∀ n ≥ p, LayerCohomologyVanishes Y n 1 ∧ LayerCohomologyVanishes Y n 2) →
      ∀ n ≥ p, ∀ c : (Y ^ (n + 1)).subscheme.picardGroup, ∃ (U : X.Opens)
        (hU : (Y.support : Set X) ⊆ U) (c' : U.toScheme.picardGroup),
          Stacks.Picard.schemePullbackClass (thickeningToOpen Y n U hU) c' = c)

/-- The conclusion of XI.3.12 and XI.3.18: for every open `U ⊇ Y` and `n ≥ p`, the restrictions
`Pic(X) → Pic(U)`, `Pic(U) → Pic(Y_n)` and `Pic(X) → Pic(Y_n)` are bijective. -/
def PicardRestrictionsBijective (p : ℕ) : Prop :=
  ∀ n ≥ p, ∀ (U : X.Opens) (hU : (Y.support : Set X) ⊆ U),
    Function.Bijective (Stacks.Picard.schemePullbackClass U.ι) ∧
      Function.Bijective (Stacks.Picard.schemePullbackClass (thickeningToOpen Y n U hU)) ∧
      Function.Bijective (Stacks.Picard.schemePullbackClass (Y ^ (n + 1)).subschemeι)

/-- SGA 2 XI.3.12 (statement): let `X` be noetherian, `Y = V(ℐ)`, `p ∈ ℕ`. Suppose
1) `Leff(X, Y)`; 2) `H^i(Y, ℐ^{n+1}/ℐ^{n+2}) = 0` for `i = 1, 2` and `n ≥ p`; 3) for every open
`U ⊇ Y` and every `x ∉ U`, `𝒪_{X,x}` is parafactorial. Then for every `n ≥ p` and every open
`U ⊇ Y`, `Pic(X) → Pic(U)`, `Pic(U) → Pic(Y_n)` and `Pic(X) → Pic(Y_n)` are isomorphisms.

Compared with SGA: `X` is noetherian (SGA: locally noetherian), as for `Leff` in Exposé X. -/
def PicardLefschetzStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (Y : X.IdealSheafData) (p : ℕ),
    SGA.SGA2.ExposeX.Leff X Y →
    (∀ n ≥ p, LayerCohomologyVanishes Y n 1 ∧ LayerCohomologyVanishes Y n 2) →
    (∀ U : X.Opens, (Y.support : Set X) ⊆ U → ∀ x : X, x ∉ U →
      IsParafactorial (X.presheaf.stalk x)) →
      PicardRestrictionsBijective Y p

/-- SGA 2 XI.3.18 (statement), the Lefschetz theorem for the Picard group: let `X` be
noetherian, `Y = V(ℐ)`, `p ∈ ℕ`. Suppose (i) `Leff(X, Y)`; (ii) `H^i(Y, ℐ^{q+1}/ℐ^{q+2}) = 0`
for `i = 1, 2` and `q ≥ p`; (iii) for every open `U ⊇ Y` and `x ∉ U`, `𝒪_{X,x}` is regular of
dimension `≥ 2` or a complete intersection of dimension `≥ 4`. Then for every open `U ⊇ Y` and
`q ≥ p`, `Pic(X) → Pic(U) → Pic(Y_q)` are isomorphisms.

Compared with SGA: `X` is noetherian; "complete intersection" is the Stacks Project's notion. -/
def PicardLefschetzTheoremStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (Y : X.IdealSheafData) (p : ℕ),
    SGA.SGA2.ExposeX.Leff X Y →
    (∀ n ≥ p, LayerCohomologyVanishes Y n 1 ∧ LayerCohomologyVanishes Y n 2) →
    (∀ U : X.Opens, (Y.support : Set X) ⊆ U → ∀ x : X, x ∉ U →
      (IsRegularLocalRing (X.presheaf.stalk x) ∧ 2 ≤ ringKrullDim (X.presheaf.stalk x)) ∨
      (LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x) ∧
        4 ≤ ringKrullDim (X.presheaf.stalk x))) →
      PicardRestrictionsBijective Y p

/-- XI.3.18 from XI.3.12: the local rings of (iii) are parafactorial by XI.3.13 (SGA's proof,
"it suffices to combine 3.12 and 3.13"). -/
theorem picardLefschetzTheoremStatement_of_picardLefschetzStatement
    (h : PicardLefschetzStatement.{u}) : PicardLefschetzTheoremStatement.{u} := by
  intro X _ Y p hleff hvan hloc
  refine h X Y p hleff hvan fun U hU x hx ↦ ?_
  rcases hloc U hU x hx with ⟨hreg, hdim⟩ | ⟨hci, hdim⟩
  · exact isParafactorial_of_isRegularLocalRing _ hdim
  · exact isParafactorial_of_isCompleteIntersectionRing _ hci hdim

end SGA.SGA2.ExposeXI
