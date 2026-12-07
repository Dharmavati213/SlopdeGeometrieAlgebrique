/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomSheafQuotient
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneQuotient

/-!
# SGA 1, Exposé XIII, 1.13 2): subgroups

Let `F ⟶ G` be an injective map of sheaves of groups on `X`.

* `isCohomologicallyProperLEZeroGroup_of_injective`: if `G` is cohomologically proper in dimension `≤ 0` and the quotients `Q/F`
  of the torsors under `G` are so in dimension `≤ -1`, then `F` is cohomologically proper in dimension `≤ 0`.
* `isCohomologicallyProperLEOneGroup_of_injective`: the same with the dimensions `≤ 1` and `≤ 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)} {φ : F ⟶ G}

/-- XIII 1.13 1), for an equalizer given by its three maps. -/
lemma IsCohomologicallyProperLEZero.of_fork {B C D : Sheaf X.smallEtaleTopology (Type u)} (i : B ⟶ C) (a b : C ⟶ D)
    (w : i ≫ a = i ≫ b) (hl : IsLimit (Fork.ofι i w)) (hC : IsCohomologicallyProperLEZero s f C)
    (hD : IsCohomologicallyProperLENegOne s f D) : IsCohomologicallyProperLEZero s f B := by
  intro S' Y' X' t s' g h f' hY hX
  have h₁ := IsCohomologicallyProperLEZero.of_isLimit_fork (c := Fork.ofι i w) hl hC hD t s' g h f' hY hX
  exact h₁

/-- The case of one scheme: `Hom(P, P')` is the equalizer of two maps from `Hom(Q, Q')` to `Q'/F`, where `Q`, `Q'` are the torsors
under `G` defined by `P`, `P'`. -/
lemma isCohomologicallyProperLEZero_homSheaf_of_isQuotient {F₁ G₁ : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ₁ : F₁ ⟶ G₁}
    (hφ₁ : ∀ U, Function.Injective (φ₁.app U)) (hG₁ : Presieve.IsSheaf X.smallEtaleTopology (G₁ ⋙ forget GrpCat))
    (P P' : Torsor X.smallEtaleTopology F₁) {A : Sheaf X.smallEtaleTopology (Type u)}
    {π : (P'.changeGroup φ₁ hG₁).obj ⟶ A.obj} (hA : Torsor.IsQuotient φ₁ (P'.changeGroup φ₁ hG₁) A π)
    (H : IsCohomologicallyProperLEZero s f (Torsor.homSheaf (P.changeGroup φ₁ hG₁) (P'.changeGroup φ₁ hG₁)))
    (HA : IsCohomologicallyProperLENegOne s f A) : IsCohomologicallyProperLEZero s f (Torsor.homSheaf P P') := by
  obtain ⟨i, a, b, w, ⟨hl⟩⟩ := Torsor.exists_isLimit_fork_homSheaf hφ₁ (P.toChangeGroup φ₁ hG₁) (P'.toChangeGroup φ₁ hG₁) hA
  exact IsCohomologicallyProperLEZero.of_fork i a b w hl H HA

/-- XIII 1.13 2), dimension `≤ 0`: let `φ : F ⟶ G` be an injective map of sheaves of groups. If `G` is cohomologically proper in
dimension `≤ 0`, and if for every étale `Y₁ ⟶ Y` and every torsor `Q` under `G₁` the quotient `Q/F₁` is cohomologically proper
in dimension `≤ -1`, then `F` is cohomologically proper in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZeroGroup_of_injective (hφ : ∀ U, Function.Injective (φ.app U))
    (HG : IsCohomologicallyProperLEZeroGroup s f G hG)
    (HQ : ∀ ⦃Y₁ X₁ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁),
      IsPullback e' f₁ f e → ∀ (Q : Torsor X₁.smallEtaleTopology (restrictGroup G e'))
        (A : Sheaf X₁.smallEtaleTopology (Type u)) (π : Q.obj ⟶ A.obj),
        Torsor.IsQuotient (F := restrictGroup F e') (Functor.whiskerLeft (Scheme.Etale.map e').op φ) Q A π →
          IsCohomologicallyProperLENegOne (e ≫ s) f₁ A) :
    IsCohomologicallyProperLEZeroGroup s f F hF := by
  refine (isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).2 ?_
  intro Y₁ X₁ e _ e' _ f₁ hsq P P'
  let φ₁ : restrictGroup F e' ⟶ restrictGroup G e' := Functor.whiskerLeft (Scheme.Etale.map e').op φ
  have hφ₁ (U) : Function.Injective (φ₁.app U) := hφ _
  have hG₁ := isSheaf_restrictGroup hG e'
  obtain ⟨A, π, hA⟩ := (P'.changeGroup φ₁ hG₁).exists_isQuotient (φ := φ₁) hφ₁ (isSheaf_restrictGroup hF e')
  have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf hG).1 HG e e' f₁ hsq (P.changeGroup φ₁ hG₁)
    (P'.changeGroup φ₁ hG₁)
  exact isCohomologicallyProperLEZero_homSheaf_of_isQuotient hφ₁ hG₁ P P' hA h₁ (HQ e e' f₁ hsq _ A π hA)

/-- XIII 1.13 2), dimension `≤ 1`: let `φ : F ⟶ G` be an injective map of sheaves of groups. If `G` is cohomologically proper in
dimension `≤ 1`, and if for every étale `Y₁ ⟶ Y` and every torsor `Q` under `G₁` the quotient `Q/F₁` is cohomologically proper
in dimension `≤ 0`, then `F` is cohomologically proper in dimension `≤ 1`. -/
theorem isCohomologicallyProperLEOneGroup_of_injective (hφ : ∀ U, Function.Injective (φ.app U))
    (HG : IsCohomologicallyProperLEOneGroup s f hG)
    (HQ : ∀ ⦃Y₁ X₁ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁),
      IsPullback e' f₁ f e → ∀ (Q : Torsor X₁.smallEtaleTopology (restrictGroup G e'))
        (A : Sheaf X₁.smallEtaleTopology (Type u)) (π : Q.obj ⟶ A.obj),
        Torsor.IsQuotient (F := restrictGroup F e') (Functor.whiskerLeft (Scheme.Etale.map e').op φ) Q A π →
          IsCohomologicallyProperLEZero (e ≫ s) f₁ A) :
    IsCohomologicallyProperLEOneGroup s f hF :=
  ⟨isCohomologicallyProperLEZeroGroup_of_injective hF hφ HG.1 fun _ _ e _ e' _ f₁ hsq Q A π hA ↦
    (HQ e e' f₁ hsq Q A π hA).leNegOne, isSurjectiveBaseChangeR1_of_injective hF hφ HG.2 HQ⟩

end SGA.SGA1.ExposeXIII
