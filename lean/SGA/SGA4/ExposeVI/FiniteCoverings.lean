/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.CoveringSetOfObjects

/-!
# SGA 4, Exposé VI, 1.3 and 1.4: finite coverings by quasi-compact objects

In the topos of sheaves on a site:

* the image of a quasi-compact object is quasi-compact (`isQuasiCompact_of_epi`);
* 1.4, "if": a finite sum of quasi-compact objects is quasi-compact (`isQuasiCompact_sigma`);
* 1.3: an object covered by finitely many quasi-compact objects is quasi-compact
  (`isQuasiCompact_of_finite_cover`).
-/

open CategoryTheory Limits

universe v u

namespace SGA.SGA4.ExposeVI

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If `A` is quasi-compact and `p : A → X` is an epimorphism of sheaves, then `X` is quasi-compact. -/
theorem quasiCompact_of_epi {A X : Sheaf J (Type max u v)} (p : A ⟶ X) [Epi p]
    (hA : _root_.Sheaf.QuasiCompact A) : _root_.Sheaf.QuasiCompact X := by
  intro I G _ φ hφ
  -- `P` is the part of `A` over the sum of the `G i`; it is the sum of the parts `H i` over `G i`
  let P := pullback φ p
  let H : I → Sheaf J (Type max u v) := fun i => pullback (pullback.fst φ p) (Sigma.ι G i)
  have hepi : Epi (pullback.snd φ p) := _root_.Sheaf.epi_pullback_snd φ p hφ
  let c : Cofan H := Cofan.mk P fun i => pullback.fst (pullback.fst φ p) (Sigma.ι G i)
  let α : Discrete.functor H ⟶ Discrete.functor G :=
    Discrete.natTrans fun i => pullback.snd (pullback.fst φ p) (Sigma.ι G i.as)
  obtain ⟨hc⟩ := _root_.Sheaf.coproduct_isUniversalColimit G c α (pullback.fst φ p)
    (NatTrans.ext (funext fun i => (pullback.condition (f := pullback.fst φ p)
      (g := Sigma.ι G i.as)).symm))
    (NatTrans.Equifibered.of_discrete α)
    (fun i => IsPullback.of_hasPullback (pullback.fst φ p) (Sigma.ι G i.as))
  -- so the `H i` cover `A`
  let ψ : ∐ H ⟶ A := Sigma.desc fun i => c.inj i ≫ pullback.snd φ p
  have hψ : Epi ψ := by
    constructor
    intro W a b hab
    rw [← cancel_epi (pullback.snd φ p)]
    refine hc.hom_ext fun i => ?_
    have h := congrArg (fun t => Sigma.ι H i.as ≫ t) hab
    have h' : c.inj i.as ≫ pullback.snd φ p ≫ a = c.inj i.as ≫ pullback.snd φ p ≫ b := by
      simpa [ψ] using h
    exact h'
  -- finitely many `H i` cover `A`, hence the same `G i` cover `X`
  obtain ⟨S, hS, hS'⟩ := hA H ψ hψ
  refine ⟨S, inferInstance, ?_⟩
  let q : (∐ fun j : S => H j.1) ⟶ ∐ fun j : S => G j.1 :=
    Sigma.desc fun j => pullback.snd (pullback.fst φ p) (Sigma.ι G j.1) ≫
      Sigma.ι (fun j : S => G j.1) j
  have hfac : q ≫ Sigma.desc (fun j : S => Sigma.ι G j.1 ≫ φ) =
      Sigma.desc (fun j : S => Sigma.ι H j.1 ≫ ψ) ≫ p := by
    refine Sigma.hom_ext _ _ fun j => ?_
    have h₁ := pullback.condition (f := pullback.fst φ p) (g := Sigma.ι G j.1)
    have h₂ := pullback.condition (f := φ) (g := p)
    have h₃ : c.inj j.1 = pullback.fst (pullback.fst φ p) (Sigma.ι G j.1) := rfl
    simp only [q, ψ, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.assoc, h₃]
    rw [← h₂, reassoc_of% h₁]
  have : Epi (q ≫ Sigma.desc (fun j : S => Sigma.ι G j.1 ≫ φ)) := by
    rw [hfac]
    exact epi_comp _ _
  exact epi_of_epi q _

/-- If `A` is quasi-compact and `p : A → X` is an epimorphism of sheaves, then `X` is quasi-compact. -/
theorem isQuasiCompact_of_epi {A X : Sheaf J (Type max u v)} (p : A ⟶ X) [Epi p]
    (hA : Sheaf.IsQuasiCompact A) : Sheaf.IsQuasiCompact X :=
  _root_.Sheaf.isQuasiCompact_of_quasiCompact
    (quasiCompact_of_epi p (_root_.Sheaf.quasiCompact_of_isQuasiCompact hA))

/-- VI.1.4, "if" (Stacks 0GMQ): a finite sum of quasi-compact objects is quasi-compact. (SGA also
allows empty summands, and has the converse.) -/
theorem isQuasiCompact_sigma {ι : Type max u v} [Finite ι] (A : ι → Sheaf J (Type max u v))
    (hA : ∀ i, Sheaf.IsQuasiCompact (A i)) : Sheaf.IsQuasiCompact (∐ A) :=
  Sheaf.isQuasiCompact_sigmaObj_of_finite A hA

/-- VI.1.3, in a topos: if a finite family `f i : A i → X` is epimorphic and all `A i` are
quasi-compact, then `X` is quasi-compact. "Epimorphic" is said on the sum of the `A i`. For a site,
SGA reduces to this case by 1.2 (`isQuasiCompactObject_iff`). -/
theorem isQuasiCompact_of_finite_cover {ι : Type max u v} [Finite ι]
    (A : ι → Sheaf J (Type max u v)) {X : Sheaf J (Type max u v)} (f : ∀ i, A i ⟶ X)
    [Epi (Sigma.desc f)] (hA : ∀ i, Sheaf.IsQuasiCompact (A i)) : Sheaf.IsQuasiCompact X :=
  isQuasiCompact_of_epi (Sigma.desc f) (isQuasiCompact_sigma A hA)

end SGA.SGA4.ExposeVI
