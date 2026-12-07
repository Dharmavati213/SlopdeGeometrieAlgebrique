/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.ParafactorialPair
import SGA.SGA2.ExposeXI.RestrictionPicard

/-!
# SGA 2, Exposé XI, 3.12 and 3.18: the Lefschetz theorem for the Picard group

Let `X` be noetherian and `Y = V(ℐ)` with `Leff(X, Y)`, `H^i(Y, ℐ^{n+1}/ℐ^{n+2}) = 0` for `i = 1, 2`
and `n ≥ p`, and `𝒪_{X,x}` parafactorial at every `x` off some open neighbourhood of `Y`. SGA 2
XI.3.12: for `n ≥ p` and every open `U ⊇ Y`, `Pic(X) → Pic(U) → Pic(Y_n)` are isomorphisms. XI.3.18
is the case where the local rings are regular of dimension `≥ 2` or complete intersections of
dimension `≥ 4`.

Proof: `Pic(U) → Pic(Y_n)` is injective for every `U` and every class of `Pic(Y_n)` comes from some
`U` (XI.2.2); every class of `Pic(U)` comes from `Pic(X)` (`surjective_schemePullbackClass_ι`, the
extension theorem of `SGA.SGA2.ExposeXI.ParafactorialPair`).

* `surjective_schemePullbackClass_ι`: `Pic(X) → Pic(U)` is surjective if the local rings off `U` are
  parafactorial;
* `picardLefschetzStatement`: XI.3.12; `picardLefschetzTheoremStatement`: XI.3.18.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA2.ExposeXI

open Stacks.Picard (schemePullbackClass ofScheme)
open Stacks.PuncturedSpectrumPicard (classModule)

variable {X : Scheme.{u}}

/-- If the local rings of a locally noetherian scheme `X` off an open `U` are parafactorial,
`Pic(X) → Pic(U)` is surjective. -/
theorem surjective_schemePullbackClass_ι [IsLocallyNoetherian X] (U : X.Opens)
    (h : ∀ x : X, x ∉ U → IsParafactorial (X.presheaf.stalk x)) :
    Function.Surjective (schemePullbackClass U.ι) := by
  intro c
  have := isInvertibleModule_classModule c
  have hM := isInvertibleModule_pushforward_ι U (fun x hx ↦ (h x hx).two_le_depth)
    (fun x hx ↦ (h x hx).subsingleton_picardGroup) (classModule c)
  have hM' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((Scheme.Modules.pushforward U.ι).obj (classModule c)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hM
  refine ⟨X.picardClass _ hM', ?_⟩
  refine (Stacks.Picard.pullbackClass_classOf U.ι.toLRSHom.toShHom _ hM').trans
    (Eq.trans ?_ (Stacks.Picard.classOf_picardRepresentative _ c))
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
    ⟨pullbackPushforwardιIso U (classModule c)⟩

/-- The conclusion of XI.3.12 from the two assertions of XI.2.2 and the surjectivity of
`Pic(X) → Pic(U)`. -/
theorem picardRestrictionsBijective_of_surjective {Y : X.IdealSheafData} {p : ℕ}
    (hinj : ∀ n ≥ p, ∀ (U : X.Opens) (hU : (Y.support : Set X) ⊆ U),
      Function.Injective (schemePullbackClass (thickeningToOpen Y n U hU)))
    (hsurj : ∀ n ≥ p, ∀ c : (Y ^ (n + 1)).subscheme.picardGroup, ∃ (U : X.Opens)
      (hU : (Y.support : Set X) ⊆ U) (c' : U.toScheme.picardGroup),
        schemePullbackClass (thickeningToOpen Y n U hU) c' = c)
    (hext : ∀ U : X.Opens, (Y.support : Set X) ⊆ U →
      Function.Surjective (schemePullbackClass U.ι)) : PicardRestrictionsBijective Y p := by
  intro n hn U hU
  -- `Pic(X) → Pic(Y_n)` factors through every `Pic(V)`
  have hcomp : ∀ (V : X.Opens) (hV : (Y.support : Set X) ⊆ V) (c : ofScheme X),
      schemePullbackClass (thickeningToOpen Y n V hV) (schemePullbackClass V.ι c) =
        schemePullbackClass (Y ^ (n + 1)).subschemeι c := fun V hV c ↦ by
    rw [Stacks.Picard.schemePullbackClass_comp, thickeningToOpen_ι]
  have htop : (Y.support : Set X) ⊆ (⊤ : X.Opens) := fun _ _ ↦ trivial
  -- `Pic(X) → Pic(Y_n)` is bijective
  have hιtop : Function.Injective (schemePullbackClass (⊤ : X.Opens).ι) := by
    have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso X.topIso.hom)
    intro a b hab
    have key : ∀ c : ofScheme X, schemePullbackClass (inv (⊤ : X.Opens).ι)
        (schemePullbackClass (⊤ : X.Opens).ι c) = c := fun c ↦ by
      rw [Stacks.Picard.schemePullbackClass_comp, IsIso.inv_hom_id,
        Stacks.Picard.schemePullbackClass_id]
    rw [← key a, ← key b, hab]
  have hXinj : Function.Injective (schemePullbackClass (Y ^ (n + 1)).subschemeι) := by
    intro a b hab
    rw [← hcomp ⊤ htop a, ← hcomp ⊤ htop b] at hab
    exact hιtop (hinj n hn ⊤ htop hab)
  have hXsurj : Function.Surjective (schemePullbackClass (Y ^ (n + 1)).subschemeι) := by
    intro c
    obtain ⟨V, hV, c', rfl⟩ := hsurj n hn c
    obtain ⟨a, rfl⟩ := hext V hV c'
    exact ⟨a, (hcomp V hV a).symm⟩
  refine ⟨⟨fun a b hab ↦ hXinj ?_, hext U hU⟩, ⟨hinj n hn U hU, fun c ↦ ?_⟩, hXinj, hXsurj⟩
  · rw [← hcomp U hU a, ← hcomp U hU b, hab]
  · obtain ⟨a, rfl⟩ := hXsurj c
    exact ⟨_, hcomp U hU a⟩

/-- **SGA 2 XI.3.12**: let `X` be noetherian, `Y = V(ℐ)`, `p ∈ ℕ`. Suppose 1) `Leff(X, Y)`;
2) `H^i(Y, ℐ^{n+1}/ℐ^{n+2}) = 0` for `i = 1, 2` and `n ≥ p`; 3) for every open `U ⊇ Y` and every
`x ∉ U`, `𝒪_{X,x}` is parafactorial. Then for every `n ≥ p` and every open `U ⊇ Y`,
`Pic(X) → Pic(U)`, `Pic(U) → Pic(Y_n)` and `Pic(X) → Pic(Y_n)` are isomorphisms. As stated in SGA,
except that `X` is noetherian (SGA: locally noetherian); SGA prints `H^i(X, ℐ^{n+1}/ℐ^{n+2})` in 2),
which is the same group. -/
theorem picardLefschetzStatement : PicardLefschetzStatement.{u} := by
  intro X _ Y p hL hvan hpara
  obtain ⟨h1, h2⟩ := restrictionPicardStatement X Y p
  exact picardRestrictionsBijective_of_surjective
    (h1 hL.lef fun n hn ↦ (hvan n hn).1) (h2 hL hvan)
    fun U hU ↦ surjective_schemePullbackClass_ι U (hpara U hU)

/-- **SGA 2 XI.3.18, the Lefschetz theorem for the Picard group**: let `X` be noetherian,
`Y = V(ℐ)`, `p ∈ ℕ`. Suppose (i) `Leff(X, Y)`; (ii) `H^i(Y, ℐ^{q+1}/ℐ^{q+2}) = 0` for `i = 1, 2`
and `q ≥ p`;
(iii) for every open `U ⊇ Y` and `x ∉ U`, `𝒪_{X,x}` is regular of dimension `≥ 2` or a complete
intersection of dimension `≥ 4`. Then for every open `U ⊇ Y` and `q ≥ p`,
`Pic(X) → Pic(U) → Pic(Y_q)` are isomorphisms. As stated in SGA, except that `X` is noetherian
(SGA: locally noetherian);
"complete intersection" is the notion of [Stacks, Tag 09Q3], which contains SGA's
(`isCompleteIntersectionRing_of_regularSequence`). -/
theorem picardLefschetzTheoremStatement : PicardLefschetzTheoremStatement.{u} :=
  picardLefschetzTheoremStatement_of_picardLefschetzStatement picardLefschetzStatement

end SGA.SGA2.ExposeXI
