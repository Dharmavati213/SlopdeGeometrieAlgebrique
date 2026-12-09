/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.LiePAlgebras
import SGA.SGA3.ExposeVIIA.LiePAlgebraFunctor
import SGA.SGA3.ExposeVIIA.Frobenius
import SGA.SGA3.ExposeVIIA.InvariantOperators
import SGA.SGA3.ExposeVIIA.RightInvariantOperators
import SGA.SGA3.ExposeVIIA.TranslationInvariance
import SGA.SGA3.ExposeVIIA.CoalgebraPoints
import SGA.SGA3.ExposeVIIA.PrimitiveElements
import SGA.SGA3.ExposeVIIA.Antipode
import SGA.SGA3.ExposeVIIA.CartierDuality
import SGA.SGA3.ExposeVIIA.HeightOneClassification
import SGA.SGA3.ExposeVIIA.HeightOneSchemes
import SGA.SGA3.ExposeVIIA.HeightOneGroups
import SGA.SGA3.ExposeVIIA.HeightOneHoms
import SGA.SGA3.ExposeVIIA.HeightOneStructure
import SGA.SGA3.ExposeVIIA.HeightOneFlat
import SGA.SGA3.ExposeVIIA.HeightOneExact
import SGA.SGA3.ExposeVIIA.EnvelopingAlgebraProducts
import SGA.SGA3.ExposeVIIA.FrobeniusIterates
import SGA.SGA3.ExposeVIIA.FrobeniusAdditive
import SGA.SGA3.ExposeVIIA.FrobeniusAffine
import SGA.SGA3.ExposeVIIA.FrobeniusDiagonalizable
import SGA.SGA3.ExposeVIIA.LiePBaseChange
import SGA.SGA3.ExposeVIIA.InfinitesimalGroups
import SGA.SGA3.ExposeVIIA.HeightOneAffineBase

/-!
# SGA 3, Exposé VIIA: infinitesimal study of group schemes

Parts of VII_A §5: the `p`-structure on `Lie(G)` for affine `G`, the Frobenius homomorphism and its
kernel.

See `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA 3.
-/
