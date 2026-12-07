/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SpecializationTorsors
import SGA.SGA1.ExposeXIII.TamePushforwardLocallyConstant
import SGA.SGA1.ExposeXIII.TameQuotients

/-!
# SGA 1, Exposé XIII, 2.8: the specialization maps of `R¹_tame` are injective

Let `f : X ⟶ S` be proper, and `U` the complement of a divisor with normal crossings relative to `S`, such that `U ⟶ S` is locally `0`-acyclic. Let `F` be a locally constant sheaf of
finite groups on `U`.

* `exists_iso_of_specialization_of_isTame`: two tame `F`-torsors on `U` which are isomorphic near a geometric point of the strict localization of `S` at `s` are isomorphic near `s`.

The orders of the groups are arbitrary. The proof applies 2.8 for sheaves of sets to `Hom(P, Q)`, which is tame by 2.1.4. No finiteness of the base is needed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

include hY hF in
/-- **XIII 2.8**, the case without "resp.", for a sheaf of groups: the specialization maps of `R¹_tame` are injective. Let `P` and `Q` be two tame `F`-torsors on `U`. Let `s` be a
geometric point of `S`, and `t` a geometric point of the strict localization of `S` at `s`. If `P` and `Q` are isomorphic on `U ×_S W`, for an étale neighbourhood `W` of `t`, then they
are isomorphic on `U ×_S W'`, for an étale neighbourhood `W'` of `s`.

The stalk of `R¹_tame` at `s` consists of the classes of such torsors, for the étale `S`-schemes instead of `S`; apply the theorem over such a scheme. -/
theorem exists_iso_of_specialization_of_isTame (hfin : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF)) (hf : (U.ι ≫ f).IsLocallyZeroAcyclic)
    (P Q : Torsor (U : Scheme.{u}).smallEtaleTopology F) (hP : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U P.toSheaf)
    (hQ : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U Q.toSheaf) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Spec s.strictLocalization) {W : Scheme.{u}} (w : W ⟶ S) [Etale w] (z : Spec (.of K) ⟶ W)
    (hz : z ≫ w = t ≫ s.fromSpecStrictLocalization)
    (φ : etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w) P ≅ etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w) Q) :
    ∃ (W' : Scheme.{u}) (w' : W' ⟶ S) (_ : Etale w') (z' : Spec (.of Ω) ⟶ W'), z' ≫ w' = s ∧
      Nonempty (etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w') P ≅ etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w') Q) := by
  let g := U.ι ≫ f
  have hH : Scheme.IsLocallyConstantFiniteSheaf (Torsor.homSheaf P Q) :=
    isLocallyConstantFiniteSheaf_homSheaf P Q (Scheme.isLocallyConstantFiniteSheaf_torsor hF hfin Q)
  have hHt := isTamelyRamifiedSheaf_homSheaf_of_isNormalCrossingsSupport hY hP hQ
  have hcp : IsCohomologicallyProperLEZero (𝟙 S) g (Torsor.homSheaf P Q) :=
    isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm _ hH hHt
  have hA := isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hH.isLocallyConstantSheaf hcp hf
  obtain ⟨x⟩ := (Scheme.nonempty_etalePushforward_homSheaf_iff g P Q w).2 ⟨φ⟩
  obtain ⟨l, hl⟩ := hA.exists_section_nbhd s t (Scheme.Etale.mk w) z hz x
  let W' : Scheme.{u} := l.nbhd.left
  let w' : W' ⟶ S := l.nbhd.hom
  have hw' : Etale w' := l.nbhd.prop
  let j : Scheme.Etale.mk w' ⟶ l.nbhd := MorphismProperty.Over.homMk (𝟙 _) (Category.id_comp _)
  have h₁ : Nonempty (((etalePushforward g).obj (Torsor.homSheaf P Q)).obj.obj (op (Scheme.Etale.mk w'))) :=
    hl.map (((etalePushforward g).obj (Torsor.homSheaf P Q)).obj.map j.op)
  exact ⟨W', w', hw', l.point.left, Over.w l.point, (Scheme.nonempty_etalePushforward_homSheaf_iff g P Q w').1 h₁⟩

include hY hF in
/-- **XIII 2.8**, the case without "resp.", for a sheaf of groups and a flat `f` of finite presentation with geometrically reduced fibres: see `exists_iso_of_specialization_of_isTame`. -/
theorem exists_iso_of_specialization_of_isTame_of_flat [Flat f] [GeometricallyReduced f] [LocallyOfFinitePresentation f]
    (hfin : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF)) (P Q : Torsor (U : Scheme.{u}).smallEtaleTopology F)
    (hP : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U P.toSheaf) (hQ : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U Q.toSheaf) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec s.strictLocalization) {W : Scheme.{u}} (w : W ⟶ S) [Etale w]
    (z : Spec (.of K) ⟶ W) (hz : z ≫ w = t ≫ s.fromSpecStrictLocalization)
    (φ : etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w) P ≅ etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w) Q) :
    ∃ (W' : Scheme.{u}) (w' : W' ⟶ S) (_ : Etale w') (z' : Spec (.of Ω) ⟶ W'), z' ≫ w' = s ∧
      Nonempty (etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w') P ≅ etaleRestrictTorsor (pullback.fst (U.ι ≫ f) w') Q) :=
  exists_iso_of_specialization_of_isTame f hY hF hfin
    (Scheme.Hom.IsLocallyAcyclicFor.comp_etale U.ι (localAcyclicityFlatReducedStatement f).isLocallyAcyclicFor) P Q hP hQ s t w z hz φ

end SGA.SGA1.ExposeXIII
