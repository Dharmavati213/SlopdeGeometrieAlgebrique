/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.BaseChange
import SGA.SGA3.ExposeXII.BorelConjugacy
import SGA.SGA3.ExposeXII.MaximalToriScheme
import SGA.SGA3.ExposeXII.WeylOrder

/-!
# SGA 3, Exposé XII, Nos. 1–3 without the hypothesis on Borel's theorem

Several theorems of Exposé XII have the hypothesis `MaximalToriConjugateStatement`, which is now proved (`maximalToriConjugateStatement`). This file states
the main ones without it. The namespace is `SGA.SGA3.ExposeXII.Unconditional`; the names are those of the theorems with the hypothesis.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII.Unconditional

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- XII 1.0: two maximal subtori of a geometric fibre of a smooth affine group over `S` are conjugate. -/
theorem exists_conj_of_maximal {k : Type u} [Field k] [IsAlgClosed k] {q : Spec (.of k) ⟶ S} {L L' : SubgroupSections G (Over.mk q)}
    (hL : Maximal IsTorusSubgroup L) (hL' : Maximal IsTorusSubgroup L') : ∃ g : Over.mk q ⟶ G.X, conjSubgroup g L = L' :=
  ExposeXII.exists_conj_of_maximal maximalToriConjugateStatement hL hL'

/-- XII 1.3: a subgroup of multiplicative type is a maximal torus iff its rank is everywhere the reductive rank. -/
theorem isMaximalTorus_iff_hasRankAt {K : SubgroupSections G T} (hK : IsMultSubgroup K) :
    IsMaximalTorus K ↔ ∀ t : T.left, HasRankAt K t (reductiveRank G (T.hom t)) :=
  ExposeXII.isMaximalTorus_iff_hasRankAt maximalToriConjugateStatement hK

variable (G) in
/-- XII 1.0: the reductive rank is at most the nilpotent rank. -/
theorem reductiveRank_le_nilpotentRank (s : S) : reductiveRank G s ≤ nilpotentRank G s :=
  ExposeXII.reductiveRank_le_nilpotentRank maximalToriConjugateStatement s

variable (G) in
/-- XII 1.7 b): the following conditions on a smooth affine group `G` over `S` are equivalent:
(i) the reductive rank of `G` is locally constant;
(ii) `G` has a maximal torus locally for the étale topology: every point of `S` is in the image of an étale morphism `V ⟶ S` over which `G` has a maximal
torus;
(ii bis) `G` has a maximal torus locally for the topology fpqc: every point of `S` has an open neighbourhood `U` with a faithfully flat and quasi-compact
morphism `V ⟶ U` such that `G` has a maximal torus over `V`. -/
theorem locallyConstant_reductiveRank_tfae : List.TFAE [IsLocallyConstant (reductiveRank G),
    ∀ s : S, ∃ (V : Scheme.{u}) (f : V ⟶ S), Etale f ∧ s ∈ Set.range f ∧ ∃ K : SubgroupSections G (Over.mk f), IsMaximalTorus K,
    ∀ s : S, ∃ (U : S.Opens) (V : Scheme.{u}) (f : V ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧ QuasiCompact f ∧
      ∃ K : SubgroupSections G (Over.mk (f ≫ U.ι)), IsMaximalTorus K] :=
  ExposeXII.locallyConstant_reductiveRank_tfae G maximalToriConjugateStatement

/-- XII 1.7 c): two maximal tori of `G` are conjugate locally for the étale topology. -/
theorem subgroupsConjugate_of_isMaximalTorus {K K' : SubgroupSections G (𝟙_ (Over S))} (hK : IsMaximalTorus K) (hK' : IsMaximalTorus K') (s : S) :
    ∃ (U : Scheme.{u}) (f : U ⟶ S), Etale f ∧ s ∈ Set.range f ∧ SubgroupsConjugateOver K K' (Over.mk f) :=
  ExposeXII.subgroupsConjugate_of_isMaximalTorus maximalToriConjugateStatement hK hK' s

variable (G) in
/-- XII 1.7 d), first part: if the reductive rank is locally constant, the nilpotent rank is locally constant. -/
theorem isLocallyConstant_nilpotentRank (hr : IsLocallyConstant (reductiveRank G)) : IsLocallyConstant (nilpotentRank G) :=
  ExposeXII.isLocallyConstant_nilpotentRank maximalToriConjugateStatement hr

variable (G) in
/-- XII 1.10: let `G` be a smooth affine group over `S` whose reductive rank is locally constant. The functor of the maximal tori of `G` is represented by
a scheme `Z` which is smooth, separated and of finite type over `S`: there is a maximal torus `z` over `Z` such that every maximal torus over `T` comes
from exactly one map `T ⟶ Z`. ("Of finite type": `Z` is smooth and quasi-compact over `S`.) -/
theorem exists_maximalTorusScheme (hr : IsLocallyConstant (reductiveRank G)) :
    ∃ (Z : Over S) (z : SubgroupSections G Z), Smooth Z.hom ∧ IsSeparated Z.hom ∧ QuasiCompact Z.hom ∧ IsMaximalTorus z ∧
      ∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K :=
  ExposeXII.exists_maximalTorusScheme G maximalToriConjugateStatement hr

/-- XII 1.17: let `c : C ⟶ G` be a subgroup of `G` (both smooth and affine over `S`), and `K` a torus of `C_T`. It is a maximal torus of `G_T` iff it is a
maximal torus of `C_T` and the reductive ranks of `C` and `G` agree at the images of the points of `T`. -/
theorem isMaximalTorus_iff_of_le {C : Grp (Over S)} (c : C ⟶ G) [Mono c.hom.hom] [IsAffineHom C.X.hom] [Smooth C.X.hom] {K : SubgroupSections C T}
    (hK : IsTorusSubgroup K) :
    IsMaximalTorus (mapSections c K) ↔ IsMaximalTorus K ∧ ∀ t : T.left, reductiveRank C (T.hom t) = reductiveRank G (T.hom t) :=
  ExposeXII.isMaximalTorus_iff_of_le c maximalToriConjugateStatement hK

variable (G) in
/-- XII 2.1 a), for the orders of the groups: the points `s` where the order of the geometric Weyl group is at least `n` form an open set. -/
theorem isOpen_setOf_le_weylOrder (n : ℕ) : IsOpen {s : S | n ≤ weylOrder G s} :=
  ExposeXII.isOpen_setOf_le_weylOrder G maximalToriConjugateStatement n

/-- XII 2.3: let `R ≤ K` be two subtori of a smooth affine group over an algebraically closed field, with `K` maximal. (SGA forgets to say "maximal".) The
group `W(R)` is isomorphic to a quotient of a subgroup of `W(K)`. -/
theorem exists_subgroup_weylPoints {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {R K : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hR : IsTorusSubgroup R) (hK : Maximal IsTorusSubgroup K) (hle : R ≤ K) :
    ∃ (H : Subgroup (WeylPoints K)) (π : H →* WeylPoints R), Function.Surjective π :=
  ExposeXII.exists_subgroup_weylPoints maximalToriConjugateStatement hR hK hle

/-- XII 3.2: if the reductive rank is locally constant, every Cartan subgroup `C` of `G` (closed in `G`) is the centralizer of exactly one maximal torus. -/
theorem existsUnique_maximalTorus {C : Grp (Over S)} {c : C ⟶ G} (hr : IsLocallyConstant (reductiveRank G)) (hc : IsCartanSubgroup c) :
    ∃! K : SubgroupSections G (Over.mk (𝟙 S)), IsMaximalTorus K ∧ rangeSections c (Over.mk (𝟙 S)) = centralizerSections K :=
  IsCartanSubgroup.existsUnique_maximalTorus maximalToriConjugateStatement hr hc

variable (G) in
/-- XII 3.3: let `G` be a smooth affine group over `S` whose reductive rank is locally constant. The functor of the Cartan subgroups of `G` is represented by
a scheme `Z` which is smooth, separated and of finite type over `S`: the scheme of the maximal tori (1.10). (Cartan subgroups are closed here.) -/
theorem exists_cartanScheme (hr : IsLocallyConstant (reductiveRank G)) :
    ∃ (Z : Over S) (z : SubgroupSections G Z), Smooth Z.hom ∧ IsSeparated Z.hom ∧ QuasiCompact Z.hom ∧ IsMaximalTorus z ∧
      IsCartanSections (centralizerSections z) ∧
      (∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K) ∧
      ∀ ⦃T : Over S⦄ (D : SubgroupSections G T), IsCartanSections D → ∃! f : T ⟶ Z, (centralizerSections z).res f = D :=
  ExposeXII.exists_cartanScheme G maximalToriConjugateStatement hr

end SGA.SGA3.ExposeXII.Unconditional
