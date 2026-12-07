/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KummerLevel

/-!
# SGA 1, Exposé XIII, 2.4 2): the number of elements of the fibres

* `exists_hasFibresLE`: the fibres of a locally constant sheaf of finite sets, on a quasi-compact scheme, have a bounded number of elements.
* `hasFibresLE_torsor`: the fibres of a torsor have as many elements as the fibres of the group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {Z : Scheme.{u}} {A A' : Sheaf Z.smallEtaleTopology (Type u)} {N : ℕ}

/-- The property is local for the étale topology. -/
lemma HasFibresLE.of_local (h : ∀ z : Z, ∃ (V : Scheme.{u}) (v : V ⟶ Z) (_ : Etale v), z ∈ Set.range v ∧ HasFibresLE ((Scheme.etalePullback v).obj A) N) :
    HasFibresLE A N := fun Ω _ _ b ↦ by
  obtain ⟨V, v, hv, ⟨x, hx⟩, hV⟩ := h (b (closedPoint Ω))
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed v b x
    (hx.trans (congrArg b (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  let j : (Scheme.etalePullback σ).obj ((Scheme.etalePullback v).obj A) ≅ (Scheme.etalePullback b).obj A := (Scheme.etalePullbackComp σ v).app A ≪≫ eqToIso (by rw [hσ])
  obtain ⟨h₁, h₂⟩ := hV Ω σ
  let e := Equiv.ofBijective _ (Scheme.RestrictsBijectively.bijective_hom_app j (op (Scheme.Etale.top (Spec (.of Ω)))))
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm.le.trans h₂⟩

lemma HasFibresLE.mono {M : ℕ} (h : HasFibresLE A N) (hNM : N ≤ M) : HasFibresLE A M := fun Ω _ _ b ↦ ⟨(h Ω b).1, (h Ω b).2.trans hNM⟩

/-- The fibres of a constant sheaf. -/
lemma hasFibresLE_constantSheaf (Z : Scheme.{u}) (E : Type u) [Finite E] :
    HasFibresLE ((constantSheaf Z.smallEtaleTopology (Type u)).obj E) (Nat.card E) := fun Ω _ _ b ↦ by
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue ((Scheme.etalePullbackConstantSheafIso b).app E).symm
  let B := (Scheme.etalePullback b).obj ((constantSheaf Z.smallEtaleTopology (Type u)).obj E)
  let φ (x : B.obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) : E := κ.val (W := Scheme.Etale.top (Spec (.of Ω))) x (closedPoint Ω)
  have hφ : Function.Injective φ := fun x y h ↦ κ.ext fun z ↦ by
    rw [Subsingleton.elim (α := ↥(Spec (.of Ω))) z (closedPoint Ω)]
    exact h
  exact ⟨Finite.of_injective φ hφ, Nat.card_le_card_of_injective φ hφ⟩

/-- The fibres of a locally constant sheaf of finite sets, on a quasi-compact scheme, have a bounded number of elements. -/
theorem exists_hasFibresLE [CompactSpace Z] (hA : IsLocallyConstantFiniteSheaf A) : ∃ N : ℕ, HasFibresLE A N := by
  choose V v hv w hw E hE i using hA
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : Z ↦ Set.range (v z)) (fun z ↦ (v z).isOpenMap.isOpen_range)
    fun z _ ↦ Set.mem_iUnion.2 ⟨z, w z, hw z⟩
  refine ⟨∑ z ∈ t, Nat.card (E z), .of_local fun z ↦ ?_⟩
  obtain ⟨z', hz', hz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
  refine ⟨V z', v z', hv z', hz, ?_⟩
  exact ((hasFibresLE_constantSheaf (V z') (E z')).of_iso (i z').some.symm).mono
    (Finset.single_le_sum (f := fun z ↦ Nat.card (E z)) (fun _ _ ↦ Nat.zero_le _) hz')

/-- The fibres of the restriction to an étale scheme. -/
lemma HasFibresLE.etaleRestrict (h : HasFibresLE A N) {Z' : Scheme.{u}} (g : Z' ⟶ Z) [Etale g] : HasFibresLE ((Scheme.etaleRestrict g).obj A) N :=
  (h.etalePullback g).of_iso ((Scheme.etalePullbackIsoRestrict g).app A)

/-- The fibres of a torsor have at most as many elements as the fibres of the group. -/
theorem hasFibresLE_torsor {G : Z.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf Z.smallEtaleTopology (G ⋙ forget GrpCat))
    (h : HasFibresLE (groupSheaf hG) N) (P : Torsor Z.smallEtaleTopology G) : HasFibresLE P.toSheaf N := .of_local fun z ↦ by
  obtain ⟨Y, f, y, ⟨s⟩, hy⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top Z)) z
  have hY : Etale Y.hom := Y.prop
  obtain ⟨j⟩ := Scheme.nonempty_etalePullback_torsor_iso hG P Y.hom ⟨s⟩
  refine ⟨Y.left, Y.hom, hY, ⟨y, ?_⟩, (h.etalePullback Y.hom).of_iso j.symm⟩
  have h₁ : f.left = Y.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
  rw [← h₁]
  exact hy

end SGA.SGA1.ExposeXIII
