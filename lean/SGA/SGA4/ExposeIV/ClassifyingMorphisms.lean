/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.ClassifyingTopos
import Mathlib.CategoryTheory.Action.Limits


/-!
# SGA 4, Exposé IV, 4.5 for ordinary groups: the morphism `B_G → B_H`

Let `u : G → H` be a homomorphism of groups.

* `coind`: the coinduced `H`-set of a `G`-set `Y`: maps `φ : H → Y` with `φ(u(g) h) = g • φ(h)`,
  with `H` acting by right translation.
* `resCoindAdjunction`: restriction along `u` is left adjoint to coinduction.
* `classifyingMorphism`: **4.5**, the morphism of topoi `B_u : B_G → B_H`, with inverse image the
  restriction (left exact: it commutes with the forgetful functors) and direct image the
  coinduction.

* `ind`, `indResAdjunction`: induction `X ↦ H ×^G X` is left adjoint to restriction, so `B_u` is an
  essential morphism of topoi (SGA's `u_!`).

SGA treats groups of any topos.
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV.ClassifyingMorphisms

open SGA.SGA4.ExposeVI.ClassifyingTopos

variable {G H : Type w} [Group G] [Group H] (u : G →* H)

/-- The coinduced `H`-set: maps `φ : H → Y` with `φ(u(g) h) = g • φ(h)`, with `H` acting by right
translation. -/
def CoindSet (Y : Action (Type w) G) : Type w := {φ : H → Y.V // ∀ g h, φ (u g * h) = g • φ h}

instance (Y : Action (Type w) G) : MulAction H (CoindSet u Y) where
  smul k φ := ⟨fun h ↦ φ.1 (h * k), fun g h ↦ by
    change φ.1 (u g * h * k) = g • φ.1 (h * k)
    rw [mul_assoc, φ.2]⟩
  one_smul φ := Subtype.ext (funext fun h ↦ by
    change φ.1 (h * 1) = φ.1 h
    rw [mul_one])
  mul_smul k₁ k₂ φ := Subtype.ext (funext fun h ↦ by
    change φ.1 (h * (k₁ * k₂)) = φ.1 (h * k₁ * k₂)
    rw [mul_assoc])

lemma CoindSet.prop {Y : Action (Type w) G} (φ : CoindSet u Y) (g : G) (h : H) :
    φ.1 (u g * h) = g • φ.1 h := φ.2 g h

/-- Coinduction `B_G → B_H`. -/
noncomputable def coind : Action (Type w) G ⥤ Action (Type w) H where
  obj Y := Action.ofMulAction H (CoindSet u Y)
  map {Y Y'} f :=
    { hom := TypeCat.ofHom fun φ : CoindSet u Y ↦ (⟨fun h ↦ f.hom (φ.1 h), fun g h ↦ by
        show f.hom (φ.1 (u g * h)) = g • f.hom (φ.1 h)
        rw [CoindSet.prop, hom_smul]⟩ : CoindSet u Y')
      comm := fun k ↦ rfl }

/-- Restriction is left adjoint to coinduction. -/
noncomputable def resCoindAdjunction : Action.res (Type w) u ⊣ coind u :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            { hom := TypeCat.ofHom fun x ↦ (⟨fun h ↦ f.hom (h • x), fun g h ↦ by
                show f.hom ((u g * h) • x) = g • f.hom (h • x)
                rw [mul_smul]
                exact hom_smul f g (show ((Action.res (Type w) u).obj X).V from h • x)⟩ :
                  CoindSet u Y)
              comm := fun k ↦ by
                ext x
                refine Subtype.ext (funext fun h ↦ ?_)
                change f.hom (h • k • x) = f.hom ((h * k) • x)
                rw [mul_smul] }
          invFun := fun ψ ↦
            { hom := TypeCat.ofHom fun x ↦ (ψ.hom x).1 1
              comm := fun g ↦ by
                ext x
                change (ψ.hom (u g • (show X.V from x))).1 1 = g • (ψ.hom x).1 1
                rw [hom_smul]
                change (ψ.hom x).1 (1 * u g) = g • (ψ.hom x).1 1
                rw [one_mul]
                have := CoindSet.prop u (ψ.hom (show X.V from x)) g 1
                rw [mul_one] at this
                exact this }
          left_inv := fun f ↦ by
            ext x
            change f.hom ((1 : H) • (show X.V from x)) = f.hom x
            rw [one_smul]
          right_inv := fun ψ ↦ by
            ext x
            refine Subtype.ext (funext fun h ↦ ?_)
            change (ψ.hom (h • x)).1 1 = (ψ.hom x).1 h
            rw [hom_smul]
            change (ψ.hom x).1 (1 * h) = _
            rw [one_mul] }
      homEquiv_naturality_left_symm := fun f g ↦ rfl
      homEquiv_naturality_right := fun f g ↦ rfl }

instance : PreservesFiniteLimits (Action.res (Type w) u) := by
  refine ⟨fun J _ _ ↦ Action.preservesLimitsOfShape_of_preserves _ ?_⟩
  change PreservesLimitsOfShape J (Action.forget (Type w) H)
  infer_instance

/-- **IV 4.5**, for ordinary groups: a homomorphism `u : G → H` defines a morphism of topoi
`B_u : B_G → B_H`, with inverse image the restriction of the action along `u` and direct image the
coinduction. -/
noncomputable def classifyingMorphism :
    MorphismOfTopoi (Action (Type w) G) (Action (Type w) H) where
  pushforward := coind u
  inverseImage := Action.res (Type w) u
  adj := resCoindAdjunction u
  preservesFiniteLimits := inferInstance

/-- `H × X`, with `G` acting by `g • (h, x) = (h u(g)⁻¹, g • x)`. -/
@[nolint unusedArguments]
def IndPairU (_ : G →* H) (X : Action (Type w) G) : Type w := H × X.V

instance (X : Action (Type w) G) : MulAction G (IndPairU u X) where
  smul g q := (q.1 * (u g)⁻¹, g • q.2)
  one_smul q := by
    change (q.1 * (u 1)⁻¹, (1 : G) • q.2) = q
    rw [map_one, inv_one, mul_one, one_smul]
    rfl
  mul_smul g₁ g₂ q := by
    change (q.1 * (u (g₁ * g₂))⁻¹, (g₁ * g₂) • q.2) =
      (q.1 * (u g₂)⁻¹ * (u g₁)⁻¹, g₁ • g₂ • q.2)
    rw [map_mul, mul_inv_rev, mul_assoc, mul_smul]

/-- The induced `H`-set `H ×^G X`. -/
abbrev IndU (X : Action (Type w) G) := MulAction.orbitRel.Quotient G (IndPairU u X)

variable {u} in
/-- The class of `(h, x)`. -/
abbrev indMkU {X : Action (Type w) G} (h : H) (x : X.V) : IndU u X :=
  Quotient.mk'' (show IndPairU u X from (h, x))

lemma indMkU_smul {X : Action (Type w) G} (h : H) (g : G) (x : X.V) :
    indMkU (u := u) (h * u g) x = indMkU h (g • x) := by
  refine Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g⁻¹, ?_⟩)
  change (h * (u g⁻¹)⁻¹, g⁻¹ • g • x) = (h * u g, x)
  rw [map_inv, inv_inv, inv_smul_smul]

instance (X : Action (Type w) G) : MulAction H (IndU u X) where
  smul k := Quotient.map' (fun q : IndPairU u X ↦ (show IndPairU u X from (k * q.1, q.2)))
    fun a b hab ↦ by
      obtain ⟨g, e⟩ := MulAction.orbitRel_apply.1 hab
      refine MulAction.orbitRel_apply.2 ⟨g, ?_⟩
      have e1 := (Prod.ext_iff.mp e).1
      have e2 := (Prod.ext_iff.mp e).2
      change b.1 * (u g)⁻¹ = a.1 at e1
      change g • b.2 = a.2 at e2
      change (k * b.1 * (u g)⁻¹, g • b.2) = (k * a.1, a.2)
      rw [mul_assoc, e1, e2]
  one_smul z := by
    induction z using Quotient.inductionOn' with | h q => ?_
    change Quotient.mk'' (show IndPairU u X from (1 * q.1, q.2)) = _
    rw [one_mul]
    rfl
  mul_smul k₁ k₂ z := by
    induction z using Quotient.inductionOn' with | h q => ?_
    change Quotient.mk'' (show IndPairU u X from (k₁ * k₂ * q.1, q.2)) =
      Quotient.mk'' (show IndPairU u X from (k₁ * (k₂ * q.1), q.2))
    rw [mul_assoc]

lemma smul_indMkU {X : Action (Type w) G} (k h : H) (x : X.V) :
    k • indMkU (u := u) h x = indMkU (k * h) x := rfl

/-- Induction `B_G → B_H`, `X ↦ H ×^G X` (SGA's `u_!`). -/
noncomputable def ind : Action (Type w) G ⥤ Action (Type w) H where
  obj X := Action.ofMulAction H (IndU u X)
  map {X X'} f :=
    { hom := TypeCat.ofHom (Quotient.map'
        (fun q : IndPairU u X ↦ (show IndPairU u X' from (q.1, f.hom q.2))) fun a b hab ↦ by
          obtain ⟨g, e⟩ := MulAction.orbitRel_apply.1 hab
          refine MulAction.orbitRel_apply.2 ⟨g, ?_⟩
          have e1 := (Prod.ext_iff.mp e).1
          have e2 := (Prod.ext_iff.mp e).2
          change b.1 * (u g)⁻¹ = a.1 at e1
          change g • b.2 = a.2 at e2
          change (b.1 * (u g)⁻¹, g • f.hom b.2) = (a.1, f.hom a.2)
          rw [e1, ← hom_smul, e2])
      comm := fun k ↦ by
        ext z
        induction z using Quotient.inductionOn' with | h q => ?_
        rfl }
  map_id X := by
    ext z
    induction z using Quotient.inductionOn' with | h q => ?_
    rfl
  map_comp f g := by
    ext z
    induction z using Quotient.inductionOn' with | h q => ?_
    rfl

/-- Induction is left adjoint to restriction: `B_u` is an essential morphism of topoi. -/
noncomputable def indResAdjunction : ind u ⊣ Action.res (Type w) u :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun F ↦
            { hom := TypeCat.ofHom fun x ↦ F.hom (indMkU 1 x)
              comm := fun g ↦ by
                ext x
                change F.hom (indMkU 1 (g • x)) = u g • F.hom (indMkU 1 x)
                rw [← indMkU_smul, one_mul]
                refine Eq.trans ?_ (hom_smul F (u g) (show ((ind u).obj X).V from indMkU 1 x))
                change F.hom (indMkU (u g) x) = F.hom (indMkU (u g * 1) x)
                rw [mul_one] }
          invFun := fun φ ↦
            { hom := TypeCat.ofHom fun z : IndU u X ↦ Quotient.liftOn' z
                (fun q : IndPairU u X ↦ q.1 • (show Y.V from φ.hom q.2))
                fun a b hab ↦ by
                  obtain ⟨g, e⟩ := MulAction.orbitRel_apply.1 hab
                  have e1 := (Prod.ext_iff.mp e).1
                  have e2 := (Prod.ext_iff.mp e).2
                  change b.1 * (u g)⁻¹ = a.1 at e1
                  change g • b.2 = a.2 at e2
                  rw [← e1, ← e2, hom_smul]
                  change (b.1 * (u g)⁻¹) • (u g • (show Y.V from φ.hom b.2)) =
                    b.1 • (show Y.V from φ.hom b.2)
                  rw [smul_smul, inv_mul_cancel_right]
              comm := fun k ↦ by
                ext z
                induction z using Quotient.inductionOn' with | h q => ?_
                change (k * q.1) • (show Y.V from φ.hom q.2) =
                  k • (q.1 • (show Y.V from φ.hom q.2))
                rw [mul_smul] }
          left_inv := fun F ↦ by
            ext z
            induction z using Quotient.inductionOn' with | h q => ?_
            change q.1 • F.hom (indMkU 1 q.2) = F.hom (indMkU q.1 q.2)
            refine (hom_smul F q.1 (show ((ind u).obj X).V from indMkU 1 q.2)).symm.trans ?_
            change F.hom (indMkU (q.1 * 1) q.2) = _
            rw [mul_one]
          right_inv := fun φ ↦ by
            ext x
            change (1 : H) • (show Y.V from φ.hom x) = φ.hom x
            rw [one_smul] }
      homEquiv_naturality_left_symm := fun f g ↦ by
        ext z
        induction z using Quotient.inductionOn' with | h q => ?_
        rfl
      homEquiv_naturality_right := fun f g ↦ rfl }

end SGA.SGA4.ExposeIV.ClassifyingMorphisms
