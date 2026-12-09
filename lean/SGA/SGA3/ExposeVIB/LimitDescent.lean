/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitClosedImmersion
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.Foundations.Limits.PropertiesLimitFinite
import SGA.Foundations.Limits.PropertiesLimitFlat
import SGA.Foundations.Limits.PropertiesLimitProper
import SGA.Foundations.Limits.PropertiesLimitSeparated
import SGA.Foundations.Limits.PropertiesLimitSurjective

/-!
# SGA 3, Exposé VI_B, 10.1: properties of morphisms over a limit

Let `S` be the limit of a cofiltered system `(S_i)` of quasi-compact quasi-separated schemes with
affine transition maps, and `u : X ⟶ Y` an `S`-morphism of schemes of finite presentation, which
comes from `u_j : X_j ⟶ Y_j` over some `S_j`. For many properties `𝒫`, `u` has `𝒫` iff some
`u_i = u_j ×_{S_j} S_i` has `𝒫` (EGA IV 8.10.5, 11.2.6, 17.7.8).

* `limitDescends_relative`: the passage from the structure morphism (`Scheme.LimitDescendsStatement
  𝒫`, the case `Y = S`) to morphisms over a member of the system.

The statement `Scheme.LimitDescendsStatement 𝒫` is proved in `Foundations/Limits` for the
following properties of SGA's list: separated (`Scheme.limitDescends_isSeparated`), surjective
(`Scheme.limitDescends_surjective`), affine (`Scheme.limitDescends_isAffineHom`), finite
(`Scheme.limitDescends_isFinite`), proper (`Scheme.properLimitStatement`), isomorphism
(`Scheme.limitDescends_isIso`), monomorphism (`Scheme.limitDescends_mono`), open immersion
(`Scheme.limitDescends_isOpenImmersion`), closed immersion
(`Scheme.limitDescends_isClosedImmersion`), flat (`Scheme.limitDescends_flat`), smooth
(`Scheme.limitDescends_smooth`), étale (`Scheme.limitDescends_etale`). The direction "if" is base
change.

Missing from SGA's list: radicial, quasi-affine, quasi-finite, projective, quasi-projective,
immersion, unramified, and the fppf coverings.
-/

namespace SGA.SGA3.ExposeVIB

/-- **VI_B 10.1**: let `P` be a property of morphisms which descends along limits for structure
morphisms (`Scheme.LimitDescendsStatement P`; for example separated, surjective, affine, finite,
proper, an isomorphism, a monomorphism, an open or closed immersion, flat, smooth, étale). Then it
descends for morphisms: if `u_j : Y_j ⟶ Z_j` is of finite presentation over `Z_j ⟶ S_j` and its base
change to the limit has `P`, some base change `u_i` has `P`. -/
alias limitDescends_relative := AlgebraicGeometry.Scheme.limitDescends_relative

end SGA.SGA3.ExposeVIB
