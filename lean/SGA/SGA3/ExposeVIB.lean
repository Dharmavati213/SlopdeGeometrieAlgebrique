/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.GroupsOverField
import SGA.SGA3.ExposeVIB.MorphismsOverField
import SGA.SGA3.ExposeVIB.OpenMorphisms
import SGA.SGA3.ExposeVIB.OpenProperties
import SGA.SGA3.ExposeVIB.Fibres
import SGA.SGA3.ExposeVIB.UnramifiedSections
import SGA.SGA3.ExposeVIB.NonClosedImage
import SGA.SGA3.ExposeVIB.CharacteristicSubgroups
import SGA.SGA3.ExposeVIB.CharacteristicNeutral
import SGA.SGA3.ExposeVIB.IdentityComponentIdempotent
import SGA.SGA3.ExposeVIB.Sections
import SGA.SGA3.ExposeVIB.IdentityComponent
import SGA.SGA3.ExposeVIB.IdentityComponentOpen
import SGA.SGA3.ExposeVIB.IdentityComponentFlat
import SGA.SGA3.ExposeVIB.IdentityComponentLie
import SGA.SGA3.ExposeVIB.Supplements
import SGA.SGA3.ExposeVIB.FibreDimension
import SGA.SGA3.ExposeVIB.Separation
import SGA.SGA3.ExposeVIB.GeneratedSubgroups
import SGA.SGA3.ExposeVIB.GeneratedSubgroupsImmersion
import SGA.SGA3.ExposeVIB.GeneratedSubgroupsNormalizers
import SGA.SGA3.ExposeVIB.AffineQuotients
import SGA.SGA3.ExposeVIB.NormalizerCounterexample
import SGA.SGA3.ExposeVIB.GeneratedSubgroupsSmooth
import SGA.SGA3.ExposeVIB.AlgebraicLimits
import SGA.SGA3.ExposeVIB.FlatnessLemmas
import SGA.SGA3.ExposeVIB.SemiInvariants
import SGA.SGA3.ExposeVIB.GeneratedSubcomodule
import SGA.SGA3.ExposeVIB.LocallyProjectiveModules
import SGA.SGA3.ExposeVIB.EffectiveRelationImmersion
import SGA.SGA3.ExposeVIB.NeutralSubgroupNormal
import SGA.SGA3.ExposeVIB.ArtinianMorphisms
import SGA.SGA3.ExposeVIB.CenterQuotient
import SGA.SGA3.ExposeVIB.LimitDescent
import SGA.SGA3.ExposeVIB.HomogeneousQuasiCompact
import SGA.SGA3.ExposeVIB.GlobalSectionsFlat
import SGA.SGA3.ExposeVIB.Transporters

/-!
# SGA 3, Exposé VIB: group schemes over a base

* `GroupsOverField`: VI_B 1.6.1, 5.1, 11.8.2, 11.12, and parts of 1.4, 5.2, 6.2.5 over a field.

See `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA 3.
-/
