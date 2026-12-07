/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ExistenceFullyFaithful
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.AdicThickeningEssSurj
import StacksFrontier.AlgebraicGeometry.FormalGeometry.FiniteAlgebraAlgebraization

/-!
# Grothendieck's existence theorem for proper schemes

Let `A` be a noetherian ring, complete for the `I`-adic topology, `f : X ⟶ Spec A` proper and
`X_n = X ×_A A/I^{n+1}`. Then `F ↦ (F|_{X_n})_n` is an equivalence between coherent `𝒪_X`-modules
and compatible systems of coherent `𝒪_{X_n}`-modules (EGA III 5.1.4; Stacks Tags 088C and 088F).
This file proves `AlgebraicGeometry.GrothendieckExistenceStatement`:

* full faithfulness is `AlgebraicGeometry.grothendieckExistence_fullyFaithful`
  (`SGA.Foundations.Cohomology.ExistenceFullyFaithful`);
* essential surjectivity is taken from Axiom Math's Stacks Project in Lean: Stacks Tag 088F,
  `AlgebraicGeometry.isEquivalence_adicThickeningCompletionFunctor`, says that the completion
  functor from coherent `𝒪_X`-modules (with support proper over `A`) to the systems
  `(ℱ_n, i_n^* ℱ_{n+1} ≅ ℱ_n)` of coherent modules on the `X_n` is an equivalence. That library
  deduces it from Stacks Tag 088C (the equivalence with coherent modules on the formal completion).

What is done here is the translation between the two vocabularies:

* `thickening.transition_eq_adicBaseChangeSucc`: the thickenings `thickening f I n` and the closed
  immersions `thickening.ι f I n` are definitionally those of Stacks (`adicBaseChange`,
  `pullback.fst`); the transition morphisms are equal, but not definitionally;
* `Scheme.Modules.IsCoherent` (quasi-coherent of finite type) and Stacks'
  `SheafOfModules.IsCoherent` (Stacks Tag 01BV) agree on `X` and on the `X_n`, which are locally
  noetherian (`isLocallyNoetherian_thickening`; Stacks Tag 01XZ,
  `Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae`);
* `exists_iso_adicThickeningCompletion_of_isProper`: essential surjectivity of Stacks' completion
  functor, unwound into modules and isomorphisms;
* `grothendieckExistence_essSurj`: the second half of `GrothendieckExistenceStatement`. The
  transition isomorphisms `thickening.pullbackIso` and Stacks'
  `adicThickeningCompletionTransition` are inverse to each other up to
  `Scheme.Modules.pullbackCongr` along the equality of transition morphisms; this is proved for
  arbitrary schemes (`hom_eq_comp_pullback_map_comp_of_eq`) and then applied without unfolding
  either, since unifying `(F ⋙ G).obj M` with `G.obj (F.obj M)` is expensive on fibre products;
* `grothendieckExistenceStatement`: the statement.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

section Pullback

variable {X Y Z : Scheme.{u}}

/-- Bookkeeping for `Scheme.Modules.pullbackComp` and `Scheme.Modules.pullbackCongr`: let
`t = t' : Y ⟶ Z` be morphisms over `X`, `F` an `𝒪_X`-module with isomorphisms `g₀ : F|_Y ≅ G₀` and
`g₁ : F|_Z ≅ G₁`, and `e : t^* G₁ ≅ G₀`. If `(g₀, g₁)` is compatible with `e`, transported along
`t = t'`, and with `T : t'^* (F|_Z) ≅ F|_Y`, then it is compatible with `e` and
`Φ = T⁻¹ : F|_Y ≅ t^* (F|_Z)`.

The isomorphisms `T` and `Φ` are arguments, with their values as hypotheses, so that the lemma can
be applied to isomorphisms defined elsewhere without unfolding them. -/
private lemma hom_eq_comp_pullback_map_comp_of_eq (ι : Y ⟶ X) (ι' : Z ⟶ X) (t t' : Y ⟶ Z)
    (ht : t = t') (h : t ≫ ι' = ι) (h' : t' ≫ ι' = ι) (F : X.Modules) (G₀ : Y.Modules)
    (G₁ : Z.Modules) (g₀ : (Scheme.Modules.pullback ι).obj F ≅ G₀)
    (g₁ : (Scheme.Modules.pullback ι').obj F ≅ G₁)
    (e : (Scheme.Modules.pullback t).obj G₁ ≅ G₀) (e' : (Scheme.Modules.pullback t').obj G₁ ≅ G₀)
    (he' : e' = (Scheme.Modules.pullbackCongr ht).symm.app G₁ ≪≫ e)
    (T : (Scheme.Modules.pullback t').obj ((Scheme.Modules.pullback ι').obj F) ≅
      (Scheme.Modules.pullback ι).obj F)
    (hT : T = (Scheme.Modules.pullbackComp t' ι' ≪≫ Scheme.Modules.pullbackCongr h').app F)
    (Φ : (Scheme.Modules.pullback ι).obj F ≅
      (Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback ι').obj F))
    (hΦ : Φ = ((Scheme.Modules.pullbackCongr h).app F).symm ≪≫
      ((Scheme.Modules.pullbackComp t ι').app F).symm)
    (comm : (Scheme.Modules.pullback t').map g₁.hom ≫ e'.hom = T.hom ≫ g₀.hom) :
    g₀.hom = Φ.hom ≫ (Scheme.Modules.pullback t).map g₁.hom ≫ e.hom := by
  subst ht he' hT hΦ
  have hrefl : (Scheme.Modules.pullbackCongr (rfl : t = t)).symm.app G₁ = Iso.refl _ := rfl
  rw [hrefl, Iso.refl_trans] at comm
  rw [comm]
  simp

end Pullback

section AdicBaseChange

variable (A : Type u) [CommRing A] (I : Ideal A) {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

variable [IsNoetherianRing A] [IsAdicComplete I A] [IsProper f]

/-- **Essential surjectivity in Grothendieck's existence theorem** (EGA III 5.1.4; Stacks Tag
088F), in the vocabulary of Axiom Math's Stacks library: for `A` noetherian and `I`-adically
complete and `f : X ⟶ Spec A` proper, every system of coherent modules `G n` on the thickenings
`X_n = X ×_A A/I^{n+1}` with isomorphisms `e n : i_n^* G_{n+1} ≅ G_n` is isomorphic to the system
of restrictions of a coherent `𝒪_X`-module `F`, compatibly with the transition isomorphisms.

This is the essential surjectivity of the equivalence
`isEquivalence_adicThickeningCompletionFunctor`, unwound. Coherence is Stacks'
`SheafOfModules.IsCoherent`. -/
theorem exists_iso_adicThickeningCompletion_of_isProper
    (G : ∀ n, (adicBaseChange A I f n).Modules)
    (hG : ∀ n, _root_.SheafOfModules.IsCoherent.{u} (G n))
    (e : ∀ n, (Scheme.Modules.pullback (adicBaseChangeSucc A I f n)).obj (G (n + 1)) ≅ G n) :
    ∃ (F : X.Modules) (_ : _root_.SheafOfModules.IsCoherent.{u} F)
      (g : ∀ n, (Scheme.Modules.pullback (pullback.fst f (adicThickeningι A I n))).obj F ≅ G n),
      ∀ n, (Scheme.Modules.pullback (adicBaseChangeSucc A I f n)).map (g (n + 1)).hom ≫
          (e n).hom = (adicThickeningCompletionTransition A I f F n).hom ≫ (g n).hom := by
  have := isEquivalence_adicThickeningCompletionFunctor A I f
  obtain ⟨P, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (F := adicThickeningCompletionFunctor A I f)
    (AdicCoherentModuleSystem.ofIsProper A I f G hG e)
  exact ⟨P.obj.obj, P.obj.property, fun n ↦ AdicCoherentModuleSystem.isoApp φ n,
    fun n ↦ AdicCoherentModuleSystem.Hom.comm φ.hom n⟩

end AdicBaseChange

section Existence

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A) (I : Ideal A)

/-- The transition morphism `X_n ⟶ X_{n+1}` between thickenings is the one of Axiom Math's Stacks
library. (The thickenings themselves and their closed immersions into `X` agree definitionally.) -/
lemma thickening.transition_eq_adicBaseChangeSucc (n : ℕ) :
    thickening.transition f I n = adicBaseChangeSucc A I f n := by
  refine pullback.hom_ext ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- The thickenings `X_n = X ×_A A/I^{n+1}` of a scheme locally of finite type over a noetherian
ring are locally noetherian. -/
lemma isLocallyNoetherian_thickening [IsNoetherianRing A] [LocallyOfFiniteType f] (n : ℕ) :
    IsLocallyNoetherian (thickening f I n) :=
  (LocallyOfFiniteType.isLocallyNoetherian
    (pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))))) :)

end Existence

/-- **Grothendieck's existence theorem, essential surjectivity** (EGA III 5.1.4; Stacks Tags 088C,
088F): the second half of `GrothendieckExistenceStatement`. Over an `I`-adically complete
noetherian ring `A`, for `f : X ⟶ Spec A` proper, every compatible system
`(G_n, G_{n+1}|_{X_n} ≅ G_n)` of coherent modules on the thickenings `X_n = X ×_A A/I^{n+1}` is
isomorphic, compatibly, to `(F|_{X_n})_n` for a coherent `𝒪_X`-module `F`. The proof is Stacks Tag
088F in Axiom Math's Stacks library, `isEquivalence_adicThickeningCompletionFunctor`. -/
theorem grothendieckExistence_essSurj (A : CommRingCat.{u}) [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] (X : Scheme.{u}) (f : X ⟶ Spec A) [IsProper f]
    (G : ∀ n, (thickening f I n).Modules) [∀ n, (G n).IsCoherent]
    (e : ∀ n, (Scheme.Modules.pullback (thickening.transition f I n)).obj (G (n + 1)) ≅ G n) :
    ∃ (F : X.Modules) (_ : F.IsCoherent)
      (g : ∀ n, (Scheme.Modules.pullback (thickening.ι f I n)).obj F ≅ G n),
      ∀ n, (g n).hom = (thickening.pullbackIso f I n F).hom ≫
        (Scheme.Modules.pullback (thickening.transition f I n)).map (g (n + 1)).hom ≫
          (e n).hom := by
  have hG : ∀ n, _root_.SheafOfModules.IsCoherent.{u} (G n) := fun n ↦
    have := isLocallyNoetherian_thickening f I n
    ((Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae _ (G n)).out 2 1).mp
      (And.intro Scheme.Modules.IsCoherent.isQuasicoherent Scheme.Modules.IsCoherent.isFiniteType)
  -- the transition isomorphisms along Stacks' transition morphisms
  let e' : ∀ n, (Scheme.Modules.pullback (adicBaseChangeSucc A I f n)).obj (G (n + 1)) ≅ G n :=
    fun n ↦ (Scheme.Modules.pullbackCongr
      (thickening.transition_eq_adicBaseChangeSucc f I n)).symm.app (G (n + 1)) ≪≫ e n
  obtain ⟨F, hF, g, hg⟩ := exists_iso_adicThickeningCompletion_of_isProper A I f G hG e'
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hF' := ((Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X F).out 1 2).mp hF
  exact ⟨F, ⟨hF'.1, hF'.2⟩, g, fun n ↦
    hom_eq_comp_pullback_map_comp_of_eq (thickening.ι f I n) (thickening.ι f I (n + 1))
      (thickening.transition f I n) (adicBaseChangeSucc A I f n)
      (thickening.transition_eq_adicBaseChangeSucc f I n) (thickening.transition_ι f I n)
      (adicBaseChangeSucc_fst A I f n) F (G n) (G (n + 1)) (g n) (g (n + 1)) (e n) (e' n) rfl
      (adicThickeningCompletionTransition A I f F n) rfl (thickening.pullbackIso f I n F) rfl
      (hg n)⟩

/-- **Grothendieck's existence theorem** (EGA III 5.1.4; Stacks Tags 088C, 088F): for `A`
noetherian and `I`-adically complete and `f : X ⟶ Spec A` proper, `F ↦ (F|_{X_n})_n` is an
equivalence between coherent `𝒪_X`-modules and compatible systems of coherent modules on the
thickenings `X_n = X ×_A A/I^{n+1}`. Full faithfulness is `grothendieckExistence_fullyFaithful`;
essential surjectivity is `grothendieckExistence_essSurj`, from Stacks Tag 088F in Axiom Math's
Stacks library. -/
theorem grothendieckExistenceStatement : GrothendieckExistenceStatement.{u} :=
  fun A _ I _ X f _ ↦
    ⟨fun F G _ _ u hu ↦ grothendieckExistence_fullyFaithful A I X f F G u hu,
      fun G _ e ↦ grothendieckExistence_essSurj A I X f G e⟩

end AlgebraicGeometry
