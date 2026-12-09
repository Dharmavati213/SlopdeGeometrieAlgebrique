/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Topos.Sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullback

/-!
# SGA 4 IV §§10–13: internal Hom, ringed topoi and their modules

* IV 10.1: a topos is cartesian closed (internal `Hom`); it also has a subobject classifier
  (not in SGA 4 IV, recorded for later use).
* IV 11.1.1, 13.1: ringed topoi and their morphisms are the Stacks Project's
  `AlgebraicGeometry.RingedTopos` and `AlgebraicGeometry.RingedToposHom` (Stacks 01D3). They use
  sheaves of **commutative** rings, where SGA allows arbitrary rings; this is the choice among the
  three `RingedToposHom` structures of the library.
* IV 13.4–13.6: for a morphism of ringed topoi, `f^* ⊣ f_*` on modules (Stacks 03D7); `f_*` is left
  exact and commutes with limits, `f^*` commutes with colimits (Stacks 03DC).

IV 10.3–10.8 (internal `Hom` against direct and inverse images) are in `SheafHoms` (in part, for
categories with products and internal `Hom`); IV 11–13 in part in `ModulesInTopoi`; the gluing
theorem IV 9.5 in `Gluing`. Missing: IV 12 for non-commutative rings, modules on a glued topos
(IV 14.8, 14.10, in part in `ExposeV/ModulesWithSupport`); details in
`notes/topics/sga4-open-items.md`.
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

/-- IV.10.1: the topos of sheaves of sets on a small site is cartesian closed: it has an internal
`Hom` right adjoint to `- × F`. -/
theorem sheaf_monoidalClosed {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    Nonempty (MonoidalClosed (Sheaf J (Type w))) :=
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  ⟨inferInstance⟩

/-- The topos of sheaves of sets on a small site has a subobject classifier (Lawvere–Tierney's
`Ω`, not stated in SGA 4 IV). -/
theorem sheaf_hasSubobjectClassifier {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) : HasSubobjectClassifier (Sheaf J (Type w)) :=
  inferInstance

section RingedTopoi

universe v u v' u'

open AlgebraicGeometry

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- IV.13.4 (Stacks 03D7): for a morphism of ringed topoi `f : (X, O_X) → (Y, O_Y)` (commutative
rings), the inverse image of modules `f^*` is left adjoint to the direct image `f_*`. -/
theorem pushforwardModules_isRightAdjoint (f : RingedToposHom X Y) :
    (RingedToposHom.pushforwardModules f).IsRightAdjoint :=
  (RingedToposHom.pullbackAdjPushforwardModules f).isRightAdjoint

/-- IV.13.6 (Stacks 03DC): the direct image of modules along a morphism of ringed topoi is left
exact, and the inverse image commutes with colimits. -/
theorem pushforwardModules_preservesFiniteLimits (f : RingedToposHom X Y) :
    PreservesFiniteLimits (RingedToposHom.pushforwardModules f) ∧
      PreservesColimits f.toModulesHom.pullbackModules :=
  ⟨RingedToposHom.pushforwardModules_preservesFiniteLimits f,
    RingedToposHom.pullbackModules_preservesColimitsOfSize f⟩

end RingedTopoi

end SGA.SGA4.ExposeIV
