/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSpaces.FppfHypercoveringQuasicoherentCohomology
import SGA.SGA4.ExposeVbis.FlatDescent

/-!
# SGA 4 Vbis 4.2.1: descent for quasi-coherent modules, in part

Let `f : X → Y` be a surjective map that is flat and locally of finite presentation. Stacks 0DHG
says
that `f` is of descent for complexes with quasi-coherent cohomology.

SGA has flat, surjective, quasi-compact, quasi-separated maps of schemes, and the Zariski topology.
Here the maps are locally of finite presentation, the objects are algebraic spaces over a scheme
`S`,
and the topology is the étale topology. The complexes need not be bounded.
-/

universe u

open CategoryTheory Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space
open Stacks.Cohomology.DerivedPullbackOfToposHom Stacks.Cohomology.DerivedPushforward

namespace SGA.SGA4.ExposeVbis

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local instance : HasFiniteLimits (AlgebraicSpaces B S hS) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

/-- Vbis.4.2.1, for a surjective map `f : X → Y` that is flat and locally of finite presentation
(Stacks 0DHG): `f` is of cohomological `1`-descent for quasi-coherent modules. If `K` is a complex
on
`Y` with quasi-coherent cohomology, the map `K → Ra_* La^* K` is an isomorphism, `a` being the
augmentation of the Čech nerve of `f`. The differences from SGA: see the top of this file. -/
theorem isIso_derivedAdjunction_unit_of_fppfSurjective {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : fppfSurjective B S hS f)
    (K : @DerivedCategory (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
      (spacesEtaleRingedTopos B S hS (Arrow.mk f).augmentedCechNerve.right).O)) _ _
      (HasDerivedCategory.standard _))
    (hK : etaleQuasicoherentComplexes (Arrow.mk f).augmentedCechNerve K) :
    type_of% ((isFppfHypercovering_cechNerve f hf).isIso_derivedAdjunction_unit_app K hK) :=
  (isFppfHypercovering_cechNerve f hf).isIso_derivedAdjunction_unit_app K hK

end SGA.SGA4.ExposeVbis
