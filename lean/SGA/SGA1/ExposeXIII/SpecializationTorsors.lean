/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SpecializationConstructible
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneQuotient
import SGA.SGA1.ExposeXIII.TameHomSheaf

/-!
# SGA 1, Exposé XIII, 1.14, for sheaves of groups: the map `a₁` is injective

Let `f : X ⟶ S` be universally locally `0`-acyclic, and `F` a sheaf of groups on `X`, locally constant with finite values, such that `(F, f)` is
cohomologically proper in dimension `≤ 0`.

* `exists_iso_of_specialization`: two torsors under `F` which are isomorphic near a point `s̄₁` are isomorphic near every specialization `s̄₂` of
  `s̄₁`. So the specialization map `a₁ : (R¹f_* F)_{s̄₂} ⟶ (R¹f_* F)_{s̄₁}` is injective.

The proof: the sheaf `Hom(P, Q)` is locally constant, and XIII 1.14 for sheaves of sets applies to it.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A sheaf on `X₁ ⟶ S₁` which is cohomologically proper relative to `S` is so relative to `S₁`, for `S₁` étale over `S`. -/
lemma IsCohomologicallyProperLEZero.of_etale_base {S S₁ X₁ : Scheme.{u}} {e : S₁ ⟶ S} [Etale e] {f₁ : X₁ ⟶ S₁}
    {A : Sheaf X₁.smallEtaleTopology (Type u)} (hA : IsCohomologicallyProperLEZero e f₁ A) : IsCohomologicallyProperLEZero (𝟙 S₁) f₁ A := by
  intro S' Y' X' t s' g h f' hY hX
  have hg : g = s' ≫ t := (Category.comp_id g).symm.trans hY.w
  have hσ : g ≫ e = s' ≫ t ≫ e := by rw [hg, Category.assoc]
  have hs' : IsIso s' := hY.isIso_snd_of_isIso
  have het : Etale (pullback.lift g s' hσ) := by
    have h₁ : Etale (pullback.lift g s' hσ ≫ pullback.snd e (t ≫ e)) := by rw [pullback.lift_snd]; infer_instance
    exact Etale.of_comp _ (pullback.snd e (t ≫ e))
  exact hA.isIso_of_etale hσ hX

/-- If the specialization maps of `A` are bijective, and `A` has a section near a point `t̄` of the strict localization at `s`, then `A` has a
section near `s`. -/
lemma IsConstantAlongSpecializations.exists_section_nbhd {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)}
    (hA : IsConstantAlongSpecializations A) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Spec s.strictLocalization) (W : S.Etale) (z : Spec (.of K) ⟶ W.left)
    (hz : z ≫ W.hom = t ≫ s.fromSpecStrictLocalization) (x : A.obj.obj (op W)) :
    ∃ l : s.AffineEtaleNbhd, Nonempty (A.obj.obj (op l.nbhd)) := by
  obtain ⟨y⟩ : Nonempty (((etalePullback t).obj ((etalePullback s.fromSpecStrictLocalization).obj A)).obj.obj
      (op (Scheme.Etale.top (Spec (.of K))))) := by
    let y₀ := (sheafUnitMap (t ≫ s.fromSpecStrictLocalization) A).app (W := W) (V := Scheme.Etale.top (Spec (.of K))) z
      (hz.trans (Category.id_comp _).symm) x
    exact ⟨((Scheme.etalePullbackComp t s.fromSpecStrictLocalization).inv.app A).hom.app _ y₀⟩
  obtain ⟨e₀, -⟩ := (hA Ω s K t).2 y
  obtain ⟨l, y, -⟩ := exists_nbhd_app_eq (A := A) s e₀
  exact ⟨l, ⟨y⟩⟩

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

/-- **XIII 1.14, the map `a₁` is injective**: let `f : X ⟶ S` be universally locally `0`-acyclic, and `F` a sheaf of groups on `X`, locally constant
with finite values, such that `(F, f)` is cohomologically proper in dimension `≤ 0`. Let `S₁` be étale over `S`, `X₁ = X ×_S S₁`, and `P`, `Q` torsors
on `X₁` under `F`. Let `s` be a geometric point of `S₁`, and `t` a geometric point of the strict localization of `S₁` at `s`. If `P` and `Q` are
isomorphic on `X₁ ×_{S₁} W`, for an étale neighbourhood `W` of `t`, then they are isomorphic on `X₁ ×_{S₁} W'`, for an étale neighbourhood `W'` of `s`.

The stalk of `R¹f_* F` at `s` consists of the classes of such torsors, so this says that `(R¹f_* F)_{s̄₂} ⟶ (R¹f_* F)_{s̄₁}` is injective, where `s̄₂` is
the image of `s` and `s̄₁` the image of `t`. In SGA, `F` is locally constant with any values, and `f` is locally `0`-acyclic. -/
theorem exists_iso_of_specialization (hfin : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF))
    (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF) (hf : f.IsUniversallyLocallyZeroAcyclic) {S₁ X₁ : Scheme.{u}} {e : S₁ ⟶ S} [Etale e]
    {e' : X₁ ⟶ X} [Etale e'] {f₁ : X₁ ⟶ S₁} (hsq : IsPullback e' f₁ f e) (P Q : Torsor X₁.smallEtaleTopology (restrictGroup F e'))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S₁) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Spec s.strictLocalization) {W : Scheme.{u}} (w : W ⟶ S₁) [Etale w] (z : Spec (.of K) ⟶ W)
    (hz : z ≫ w = t ≫ s.fromSpecStrictLocalization)
    (φ : etaleRestrictTorsor (pullback.fst f₁ w) P ≅ etaleRestrictTorsor (pullback.fst f₁ w) Q) :
    ∃ (W' : Scheme.{u}) (w' : W' ⟶ S₁) (_ : Etale w') (z' : Spec (.of Ω) ⟶ W'), z' ≫ w' = s ∧
      Nonempty (etaleRestrictTorsor (pullback.fst f₁ w') P ≅ etaleRestrictTorsor (pullback.fst f₁ w') Q) := by
  have hF₁ := isSheaf_restrictGroup hF e'
  have hfin₁ : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF₁) :=
    (hfin.etalePullback e').of_iso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
  have hH : Scheme.IsLocallyConstantFiniteSheaf (Torsor.homSheaf P Q) :=
    isLocallyConstantFiniteSheaf_homSheaf P Q (Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hfin₁ Q)
  have hcpe : IsCohomologicallyProperLEZero e f₁ (Torsor.homSheaf P Q) := by
    have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).1 hcp e e' f₁ hsq P Q
    rwa [Category.comp_id] at h₁
  have hcpH : IsCohomologicallyProperLEZero (𝟙 S₁) f₁ (Torsor.homSheaf P Q) := hcpe.of_etale_base
  have hA := isConstantAlongSpecializations_pushforward hH.isLocallyConstantSheaf hcpH (hf.of_isPullback hsq)
  obtain ⟨x⟩ := (Scheme.nonempty_etalePushforward_homSheaf_iff f₁ P Q w).2 ⟨φ⟩
  obtain ⟨l, hl⟩ := hA.exists_section_nbhd s t (Scheme.Etale.mk w) z hz x
  let W' : Scheme.{u} := l.nbhd.left
  let w' : W' ⟶ S₁ := l.nbhd.hom
  have hw' : Etale w' := l.nbhd.prop
  let j : Scheme.Etale.mk w' ⟶ l.nbhd := MorphismProperty.Over.homMk (𝟙 _) (Category.id_comp _)
  have h₁ : Nonempty (((etalePushforward f₁).obj (Torsor.homSheaf P Q)).obj.obj (op (Scheme.Etale.mk w'))) :=
    hl.map (((etalePushforward f₁).obj (Torsor.homSheaf P Q)).obj.map j.op)
  exact ⟨W', w', hw', l.point.left, Over.w l.point, (Scheme.nonempty_etalePushforward_homSheaf_iff f₁ P Q w').1 h₁⟩

end SGA.SGA1.ExposeXIII
