/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.Subsheaf
import SGA.SGA4.ExposeIX.ConstructibleSets

/-!
# SGA 4, Exposé IX, 2.9 (ii) for sheaves of sets

On a noetherian scheme, an étale sheaf of sets is constructible if and only if it is a noetherian
object: `isConstructibleEtaleSetSheaf_iff_isNoetherianObject`.

Proof of "if". A noetherian `F` is a filtered colimit of constructible sheaves (2.7.2), so one of
them maps onto `F`; call it `G`. The fibre product `G ×_F G` lies in `G × G`, which is constructible
and hence noetherian, so some constructible sheaf maps onto it too. So `F` is a finite colimit of
constructible sheaves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace CategoryTheory

/-- Let `F` be a noetherian object which is a filtered colimit of objects `D i`. Then one of the
maps `D i → F` is an epimorphism. -/
theorem exists_epi_of_isNoetherianObject {C : Type*} [Category C] [HasImages C] [HasEqualizers C]
    [Balanced C] {I : Type*} [Category I] [IsFiltered I] {D : I ⥤ C} {c : Cocone D}
    (hc : IsColimit c) (hF : IsNoetherianObject c.pt) : ∃ i, Epi (c.ι.app i) := by
  have hne : (Set.range fun i => imageSubobject (c.ι.app i)).Nonempty :=
    have : Nonempty I := IsFiltered.nonempty
    Set.range_nonempty _
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (wellFounded_gt (α := Subobject c.pt)).has_min _ hne
  have hmono : ∀ {a b : I} (f : a ⟶ b),
      imageSubobject (c.ι.app a) ≤ imageSubobject (c.ι.app b) := by
    intro a b f
    rw [← c.w f]
    exact imageSubobject_comp_le _ _
  have hle : ∀ j, imageSubobject (c.ι.app j) ≤ imageSubobject (c.ι.app i) := by
    intro j
    have h1 : imageSubobject (c.ι.app (IsFiltered.max i j)) ≤ imageSubobject (c.ι.app i) := by
      have h2 := hi _ ⟨IsFiltered.max i j, rfl⟩
      have h3 := hmono (IsFiltered.leftToMax i j)
      exact (eq_of_le_of_not_lt h3 h2).ge
    exact (hmono (IsFiltered.rightToMax i j)).trans h1
  have hepi : Epi (imageSubobject (c.ι.app i)).arrow := by
    refine ⟨fun a b hab => hc.hom_ext fun j => ?_⟩
    rw [← imageSubobject_arrow_comp (c.ι.app j), ← Subobject.ofLE_arrow (hle j)]
    simp only [Category.assoc]
    rw [hab]
  refine ⟨i, ?_⟩
  rw [← imageSubobject_arrow_comp (c.ι.app i)]
  exact epi_comp _ _

/-- Let `P` be a class of noetherian objects, closed under products of two objects, coequalizers and
isomorphisms. If every object is a filtered colimit of objects in `P`, then all noetherian objects
are in `P`. -/
theorem prop_of_isNoetherianObject {C : Type*} [Category C] [HasFiniteLimits C]
    [HasFiniteColimits C] [HasImages C] [Balanced C] (hreg : ∀ {A B : C} (p : A ⟶ B), Epi p →
      IsRegularEpi p) (P : C → Prop) (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hprod : ∀ A, P A → P (A ⨯ A)) (hcoeq : ∀ {A B : C} (f g : A ⟶ B), P A → P B →
      P (coequalizer f g)) (hnoeth : ∀ A, P A → IsNoetherianObject A)
    (hcolim : ∀ A, ∃ (I : Type*) (_ : Category I) (_ : IsFiltered I) (D : I ⥤ C) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ A) ∧ ∀ i, P (D.obj i))
    (F : C) (hF : IsNoetherianObject F) : P F := by
  have key : ∀ A, IsNoetherianObject A → ∃ (G : C) (p : G ⟶ A), P G ∧ Epi p := by
    intro A hA
    obtain ⟨I, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := hcolim A
    have hA' : IsNoetherianObject c.pt := isNoetherianObject_of_mono e.hom
    obtain ⟨i, hi⟩ := exists_epi_of_isNoetherianObject hc hA'
    exact ⟨D.obj i, c.ι.app i ≫ e.hom, hD i, epi_comp _ _⟩
  obtain ⟨G, p, hG, hp⟩ := key F hF
  have hGG := hnoeth _ (hprod G hG)
  have hm : Mono (prod.lift (pullback.fst p p) (pullback.snd p p)) := by
    refine ⟨fun a b hab => pullback.hom_ext ?_ ?_⟩
    · simpa using congrArg (· ≫ prod.fst) hab
    · simpa using congrArg (· ≫ prod.snd) hab
  have hK : IsNoetherianObject (pullback p p) :=
    isNoetherianObject_of_mono (prod.lift (pullback.fst p p) (pullback.snd p p))
  obtain ⟨H, q, hH, hq⟩ := key _ hK
  have hw : (q ≫ pullback.fst p p) ≫ p = (q ≫ pullback.snd p p) ≫ p := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  -- `F` is the coequalizer of the two maps `H → G`
  let R := (hreg p hp).getStruct
  have hfac : ∀ {T : C} (k : G ⟶ T), (q ≫ pullback.fst p p) ≫ k = (q ≫ pullback.snd p p) ≫ k →
      ∃ l, p ≫ l = k := by
    intro T k hk
    have h1 : pullback.fst p p ≫ k = pullback.snd p p ≫ k := by
      rw [← cancel_epi q]
      simpa using hk
    have h2 : R.left ≫ k = R.right ≫ k := by
      have h3 := congrArg (pullback.lift R.left R.right R.w ≫ ·) h1
      simp only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] at h3
      exact h3
    exact ⟨R.isColimit.desc (Cofork.ofπ k h2),
      R.isColimit.fac (Cofork.ofπ k h2) WalkingParallelPair.one⟩
  have hcol : IsColimit (Cofork.ofπ p hw) :=
    Cofork.IsColimit.mk _ (fun s => (hfac s.π s.condition).choose)
      (fun s => (hfac s.π s.condition).choose_spec)
      (fun s m hm => by
        rw [← cancel_epi p]
        exact hm.trans (hfac s.π s.condition).choose_spec.symm)
  exact hiso ((colimit.isColimit _).coconePointUniqueUpToIso hcol)
    (hcoeq (q ≫ pullback.fst p p) (q ≫ pullback.snd p p) hH hG)

end CategoryTheory

namespace SGA.SGA4.ExposeIX

variable {X : Scheme.{u}}

/-- IX.2.9 (ii) for sheaves of sets: on a noetherian scheme, an étale sheaf of sets is constructible
if and only if it is a noetherian object. -/
theorem isConstructibleEtaleSetSheaf_iff_isNoetherianObject [IsNoetherian X]
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔ IsNoetherianObject F := by
  refine ⟨isNoetherianObject_of_isConstructibleEtaleSetSheaf F, fun hF => ?_⟩
  have h0 := hasSheafify_smallEtale_type_succ X
  have h1 : HasLimitsOfSize.{0, 0} (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
    ⟨fun J _ => @Sheaf.instHasLimitsOfShape _ _ _ _ _ J _ inferInstance⟩
  have h2 : HasColimitsOfSize.{0, 0} (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
    ⟨fun J _ => @Sheaf.instHasColimitsOfShape _ _ _ _ _ J _ inferInstance inferInstance⟩
  have h3 : HasFiniteLimits (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
    ⟨fun J _ _ => @Sheaf.instHasLimitsOfShape _ _ _ _ _ J _ inferInstance⟩
  have h4 : HasFiniteColimits (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
    ⟨fun J _ _ => @Sheaf.instHasColimitsOfShape _ _ _ _ _ J _ inferInstance inferInstance⟩
  have h5 : HasImages (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
    ⟨fun f => ⟨⟨imageFactorization f⟩⟩⟩
  have h6 : Balanced (Sheaf X.smallEtaleTopology (Type (u + 1))) := SheafOfTypes.balanced
  have h7 : IsRegularEpiCategory (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
    isRegularEpiCategory_sheaf X.smallEtaleTopology fun f _ =>
      ⟨image f.hom, factorThruImage f.hom, image.ι f.hom, inferInstance, inferInstance, by simp⟩
  refine prop_of_isNoetherianObject (fun p hp => h7.regularEpiOfEpi p)
    (fun A => IsConstructibleEtaleSetSheaf A) isConstructibleEtaleSetSheaf_congr
    (fun A hA => isConstructibleEtaleSetSheaf_limit (pair A A) (by rintro ⟨_ | _⟩ <;> exact hA))
    (fun f g hA hB => isConstructibleEtaleSetSheaf_colimit (parallelPair f g)
      (by rintro (_ | _); exacts [hA, hB]))
    isNoetherianObject_of_isConstructibleEtaleSetSheaf (fun A => ?_) F hF
  obtain ⟨I, i1, i2, D, c, hc, e, hD⟩ := exists_isFilteredColimit_isConstructibleEtaleSetSheaf A
  exact ⟨I, i1, i2, D, c, hc, e, hD⟩

end SGA.SGA4.ExposeIX
