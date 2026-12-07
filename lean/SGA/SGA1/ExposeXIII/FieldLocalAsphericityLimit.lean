/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityLimit
import SGA.SGA1.ExposeX.TameLiftingDescent
import SGA.SGA1.ExposeX.TameLiftingGalois
import SGA.SGA1.ExposeXIII.GenericLocalAsphericityStatement
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FundamentalGroupOfLimit
import StacksFrontier.AlgebraicGeometry.Limits.RelativeApproximation.Basic

/-!
# SGA 1, Exposé XIII, 3.4

* `isOneAspherical_of_isLimit`: the limit of a cofiltered diagram of affine schemes which are `1`-aspherical for `L` is `1`-aspherical for `L`.
* `fieldLocalAsphericityStatement`: XIII 3.4, both cases. A coherent scheme over a field `k` is universally locally `1`-aspherical for the primes
  which are invertible in `k`, if a) it is of finite type and the schemes of finite type over an algebraic closure of `k`, of dimension at most
  `dim X`, can be desingularized, or b) all schemes of finite type over an algebraic closure of `k` can be desingularized.

Case b), as in SGA: `X` is the limit of schemes of finite type over `k` (Stacks 09MV), each is universally locally `1`-aspherical by case a), and
universal local `1`-asphericity passes to limits (`Scheme.Hom.IsUniversallyLocallyAcyclicFor.of_isLimit`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {L : Set ℕ}

/-- An element of `π₁` which is trivial in the maximal pro-`L` quotient acts trivially on the fibres of the Galois coverings whose group is an
`L`-group. -/
theorem smul_eq_self_of_mem_proLKernel {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {σ : FundamentalGroup x} (hσ : σ ∈ proLKernel L (FundamentalGroup x)) (Q : ExposeV.FEt X) [IsGalois Q] (hQ : IsLGroup L (Aut Q))
    (q : (ExposeV.FEt.fiber Ω x).obj Q) : σ • q = q := by
  let F := ExposeV.FEt.fiber Ω x
  have hN : (MulAction.stabilizer (Aut F) q).Normal := stabilizer_normal_of_isGalois F Q q
  have hcard : (MulAction.stabilizer (Aut F) q).index = Nat.card (Aut Q) := by
    rw [MulAction.index_stabilizer_of_transitive (Aut F) q, Nat.card_congr (evaluationEquivOfIsGalois F Q q)]
  have hfin := hQ.1
  refine proLKernel_le hN (stabilizer_isOpen (Aut F) q) ⟨?_, fun p hp hd ↦ hQ.2 p hp ?_⟩ hσ
  · rw [hcard]
    exact Nat.card_pos.ne'
  · rwa [← hcard]

/-- The limit of a cofiltered diagram of affine schemes which are `1`-aspherical for `L` is `1`-aspherical for `L`: it is connected and not
empty, and a Galois covering of it with group an `L`-group comes from a Galois covering of some member of the diagram, with the same group. -/
theorem isOneAspherical_of_isLimit {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} {d : Cone E} (hd : IsLimit d)
    [∀ i, IsAffine (E.obj i)] (h : ∀ i, IsOneAspherical L (E.obj i)) : IsOneAspherical L d.pt := by
  have : ∀ {i j} (g : i ⟶ j), IsAffineHom (E.map g) := fun _ ↦ isAffineHom_of_isAffine _
  have : ∀ i, ConnectedSpace (E.obj i) := fun i ↦ (h i).1
  have : Nonempty d.pt := Scheme.nonempty_of_isLimit E d hd
  have : PreconnectedSpace d.pt := preconnectedSpace_of_isLimit E d hd
  have hconn : ConnectedSpace d.pt := ⟨inferInstance⟩
  refine ⟨hconn, fun Ω _ _ z ↦ ?_⟩
  have key : proLKernel L (FundamentalGroup z) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [mem_proLKernel]
    intro N hN hNo hNL
    obtain ⟨Q, hQ, hQL, hstab⟩ := exists_isGalois_stabilizer_eq z N hN hNo hNL
    have hfin : Finite (Q ⟶ Q) := inferInstance
    obtain ⟨i, Qi, ⟨φ₀⟩, hlift₀⟩ := ExposeX.exists_liftsEndos_of_isLimit hd Q
    let Fz := ExposeV.FEt.fiber Ω z
    let H₀ : ExposeV.FEt (E.obj i) ⥤ ExposeV.FEt d.pt := ExposeV.FEt.pullback (d.π.app i)
    let e₀ : H₀ ⋙ Fz ≅ ExposeV.FEt.fiber Ω (z ≫ d.π.app i) := fiberPullbackIso (d.π.app i) z
    have hgal : IsGalois (H₀.obj Qi) := ExposeX.isGalois_of_iso Fz φ₀.symm
    have hgali : IsGalois Qi := ExposeX.isGalois_of_liftsEndos H₀ e₀ Qi hlift₀
    have hcard : Nat.card (Aut Qi) = Nat.card (Aut Q) :=
      (ExposeX.natCard_aut_eq_of_isGalois H₀ e₀ Qi).trans (Nat.card_congr (Aut.autMulEquivOfIso φ₀).toEquiv)
    have hQiL : IsLGroup L (Aut Qi) := ⟨inferInstance, fun p hp hdv ↦ hQL.2 p hp (hcard ▸ hdv)⟩
    obtain ⟨q₀⟩ := nonempty_fiber_of_isConnected Fz (H₀.obj Qi)
    -- the image of `σ` in `π₁(Eᵢ)` is trivial in the pro-`L` quotient, which is trivial
    have hv : FundamentalGroup.map (d.π.app i) z σ ∈ proLKernel L (FundamentalGroup (z ≫ d.π.app i)) := by
      have hsub := (h i).2 Ω (z ≫ d.π.app i)
      exact QuotientGroup.eq_one_iff _ |>.1 (Subsingleton.elim _ _)
    have h₀ : FundamentalGroup.map (d.π.app i) z σ • fiberEquiv H₀ e₀ Qi q₀ = fiberEquiv H₀ e₀ Qi q₀ :=
      smul_eq_self_of_mem_proLKernel (z ≫ d.π.app i) hv Qi hQiL _
    have h₂ : σ • q₀ = q₀ := (fiberEquiv H₀ e₀ Qi).injective ((fiberEquiv_smul H₀ e₀ σ q₀).trans h₀)
    have h₃ : σ • Fz.map φ₀.hom q₀ = Fz.map φ₀.hom q₀ := (mulAction_naturality Fz σ φ₀.hom q₀).trans (congrArg (Fz.map φ₀.hom) h₂)
    have h₄ : σ ∈ MulAction.stabilizer (FundamentalGroup z) (Fz.map φ₀.hom q₀) := h₃
    rwa [hstab] at h₄
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  refine QuotientGroup.eq.2 ?_
  rw [key]
  trivial

/-- **XIII 3.4 b)**: let `k` be a field and `X` a coherent (quasi-compact and quasi-separated) scheme over `k`. If all integral schemes of finite
type over an algebraic closure of `k` can be desingularized, then `X` is universally locally `1`-aspherical over `k`, for the primes which are
invertible in `k`. (SGA asks this for all schemes of finite type; here it is asked for the integral ones only, which is weaker.) -/
theorem isUniversallyLocallyOneAspherical_of_field_of_desingularizable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [QuasiCompact f] [QuasiSeparated f] (hres : DesingularizableUpTo (AlgebraicClosure k) ⊤) :
    IsUniversallyLocallyOneAspherical (primesInvertibleOn (Spec (.of k))) f := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨I, _, _, _, D, t, p, hlim, hpt, hfp, -, -⟩ := exists_isLimit_finitePresentation f
  refine Scheme.Hom.IsUniversallyLocallyAcyclicFor.of_isLimit hlim t (fun i ↦ congr_app hpt i)
    (fun E d hd _ hE ↦ isOneAspherical_of_isLimit hd hE) fun i ↦ ?_
  obtain ⟨_, _, _⟩ := hfp i
  exact isUniversallyLocallyOneAspherical_of_field (t.app i) (hres.mono le_top)

/-- **XIII 3.4**: the statement `FieldLocalAsphericityStatement`, both cases. As everywhere in §3, the hypothesis on resolution is asked for
integral schemes only. -/
theorem fieldLocalAsphericityStatement : FieldLocalAsphericityStatement.{u} := by
  intro k _ X f _ _ h
  rcases h with ⟨_, hres⟩ | hres
  · exact isUniversallyLocallyOneAspherical_of_field f hres
  · exact isUniversallyLocallyOneAspherical_of_field_of_desingularizable f hres

end SGA.SGA1.ExposeXIII
