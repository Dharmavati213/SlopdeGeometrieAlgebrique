/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.GradedDirectImages

/-!
# SGA 2, Exposé XII, 1.3: the graded module of all `Rⁱf_*(F(m))`

Let `f : X → S` be proper, `S` affine and noetherian, `L` an ample invertible module on `X` and `F` coherent on `X`.

* `IsFiniteTotalGradedDirectImage`: the graded module `⨁ Rⁱf_*(F(m))` (all integers `m`) is of finite type over `⨁ f_*(L^k)`
  (`k ≥ 0`).
* `isFiniteTotalGradedDirectImage_iff` (1.3, (i) ⇔ (i bis), in every degree `i`): this is true if and only if
  `Rⁱf_*(F(-m)) = 0` for `m` large.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

attribute [local instance] HasDerivedCategory.standard

section Total

variable {U X S : Scheme.{u}} (g : U ⟶ X) (f : X ⟶ S) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
  (F : U.Modules)

/-- The graded module `⨁ Rⁱh_*(F(m))` (all integers `m`) is of finite type over `⨁ f_*(L^k)` (`k ≥ 0`). There are finitely many
sections `x_j` of modules `Rⁱh_*(F(d_j))` such that every section of `Rⁱh_*(F(m))`, for every `m`, is a linear combination of
sections `s x_j`, where `s : L^{d_j} → L^m`, with `d_j ≤ m`, is a section of `L^{m - d_j}`. (This is the right notion if `S` is
affine.) -/
def IsFiniteTotalGradedDirectImage (i : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (d : ι → ℤ) (x : ∀ j, Γ(gradedImage g f L F i (d j), ⊤)),
    ∀ (m : ℤ) (y : Γ(gradedImage g f L F i m, ⊤)), y ∈ Submodule.span Γ(S, ⊤)
      {z | ∃ (j : ι) (s : tensorPowScheme X L (d j) ⟶ tensorPowScheme X L m), d j ≤ m ∧
        z = (gradedImageMap g f L F i s).app ⊤ (x j)}

end Total

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (G : X.Modules)

include hL in
/-- **XII.1.3**, (i) ⇔ (i bis), in every degree `i`: let `f : X → S` be proper, `S = Spec R` with `R` noetherian, `L` an ample
invertible module on `X`, and `G` coherent on `X`. Then `Rⁱf_*(G(-m)) = 0` for `m` large if and only if the graded module
`⨁ Rⁱf_*(G(m))` (all integers `m`) is of finite type.

Compared with SGA: there `X = ℙʳ` over a field, and the ring is the polynomial ring `k[t₀, …, t_r]`; here it is `⨁ f_*(L^k)`,
`k ≥ 0`, which is the same ring for `X = ℙʳ` and `L = 𝒪(1)`. -/
theorem isFiniteTotalGradedDirectImage_iff (hG : SheafOfModules.IsCoherent G) (i : ℕ) :
    (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (twistPow L G m))) ↔
      IsFiniteTotalGradedDirectImage (𝟙 X) f L G i := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  -- `Rⁱf_*(G(m))`, written in two ways
  have e : ∀ m : ℤ, Nonempty (gradedImage (𝟙 X) f L G i m ≅
      ((Scheme.Modules.pushforward f).rightDerived i).obj (twistPow L G m)) := by
    intro m
    have h1 : twistImageFunctor (𝟙 X) f L m ≅ twistPowFunctor L m ⋙ Scheme.Modules.pushforward f :=
      Functor.isoWhiskerRight (Scheme.Modules.pushforwardId X) _ ≪≫ Functor.leftUnitor _
    have : (twistPowFunctor L m).PreservesHomology := Functor.preservesHomologyOfExact _
    exact ⟨(ExposeI.rightDerivedFunctorIso h1 i).app G ≪≫
      (ExposeI.rightDerivedPrecomposeIso (twistPowFunctor L m) (Scheme.Modules.pushforward f) i).app G⟩
  have hiff : ∀ m : ℤ, IsZero (gradedImage (𝟙 X) f L G i m) ↔
      IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (twistPow L G m)) := fun m ↦ (e m).some.isZero_iff
  constructor
  · rintro ⟨m₀, hm₀⟩
    obtain ⟨ι, hι, d, x, hd, hx⟩ := isFiniteGradedDirectImage_of_isCoherent f L hL G hG i m₀
    refine ⟨ι, hι, d, x, fun m y ↦ ?_⟩
    rcases le_total m m₀ with hm | hm
    · have h0 : IsZero (gradedImage (𝟙 X) f L G i m) := (hiff m).2 (hm₀ m hm)
      have hy : y = 0 := by
        have h1 : 𝟙 (gradedImage (𝟙 X) f L G i m) = 0 := (IsZero.iff_id_eq_zero _).1 h0
        exact congrArg (fun φ : gradedImage (𝟙 X) f L G i m ⟶ gradedImage (𝟙 X) f L G i m ↦ φ.app ⊤ y) h1
      rw [hy]
      exact zero_mem _
    · exact hx m hm y
  · rintro ⟨ι, _, d, x, hx⟩
    have := Fintype.ofFinite ι
    obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ j, b ≤ d j := by
      obtain ⟨b, hb⟩ := (Set.finite_range d).bddBelow
      exact ⟨b, fun j ↦ hb ⟨j, rfl⟩⟩
    refine ⟨b - 1, fun m hm ↦ (hiff m).1 ?_⟩
    have hsec : ∀ y : Γ(gradedImage (𝟙 X) f L G i m, ⊤), y = 0 := by
      intro y
      have hy := hx m y
      have hempty : {z | ∃ (j : ι) (s : tensorPowScheme X L (d j) ⟶ tensorPowScheme X L m), d j ≤ m ∧
          z = (gradedImageMap (𝟙 X) f L G i s).app ⊤ (x j)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro _ ⟨j, -, hj, -⟩
        have := hb j
        omega
      rw [hempty, Submodule.span_empty] at hy
      exact hy
    have hcoh : SheafOfModules.IsCoherent (gradedImage (𝟙 X) f L G i m) := by
      refine isCoherent_gradedImage (𝟙 X) f L G i m fun q _ ↦ ?_
      have := AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent X X (𝟙 X) inferInstance inferInstance G hG q
      exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (𝟙 X)) q).app G)
    have hqc : (gradedImage (𝟙 X) f L G i m).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
    refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine _ ?_
    have : Subsingleton Γ(gradedImage (𝟙 X) f L G i m, ⊤) := subsingleton_of_forall_eq 0 hsec
    exact @ModuleCat.isZero_of_subsingleton _ _ _ this

end SGA.SGA2.ExposeXII
