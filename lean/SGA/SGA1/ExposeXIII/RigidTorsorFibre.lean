/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RigidTorsorCovering
import SGA.SGA1.ExposeXIII.SpecializationR1OverBase

/-!
# SGA 1, Exposé XIII, 4.3: torsors on a geometric fibre

Let `f : X ⟶ S` be `0`-acyclic, with a section, and `C` a finite group such that the constant sheaf `C` is cohomologically proper in dimension `≤ 1`, and
`R¹f_* C` and the sheaves of automorphisms of the rigidified torsors are locally constant with finite values.

* `exists_covering_torsor_of_fibre`: every torsor under `C` on a geometric fibre `X_s` is the inverse image of a torsor on `X ×_S S₁`, for an étale
  covering `S₁` of `S` and a point of `S₁` over `s`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {C : Type u} [Group C]

/-- The lifting of a geometric point along a map of étale schemes. -/
lemma exists_lift_geometric {Ω : Type u} [Field Ω] [IsSepClosed Ω] {U V : S.Etale} (a : V ⟶ U) (k : Spec (.of Ω) ⟶ U.left) (v : V.left)
    (hv : a.left v = k (closedPoint Ω)) : ∃ k' : Spec (.of Ω) ⟶ V.left, k' ≫ a.left = k ∧ k' (closedPoint Ω) = v := by
  have ha := etale_left a
  obtain ⟨k', hk', hp⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a.left k v (hv.trans (congrArg k (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  exact ⟨k', hk', (congrArg k' (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)).trans hp⟩

section Fibre

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S} {Xs : Scheme.{u}} {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω)}
  (hXs : IsPullback m fs f s)

/-- The map from the fibre at `s` to `X ×_S U`, for a point of `U` over `s`. -/
noncomputable def fibreToOver (w : m ≫ f = fs ≫ s) {U : S.Etale} (k : Spec (.of Ω) ⟶ U.left) (hk : k ≫ U.hom = s) : Xs ⟶ overEtale f U :=
  pullback.lift (fs ≫ k) m (by rw [Category.assoc, hk, w])

variable (w : m ≫ f = fs ≫ s) {U V : S.Etale} (k : Spec (.of Ω) ⟶ U.left) (hk : k ≫ U.hom = s)

omit [IsSepClosed Ω] in
lemma fibreToOver_proj : fibreToOver w k hk ≫ overProj f U = m := pullback.lift_snd _ _ _

omit [IsSepClosed Ω] in
lemma fibreToOver_base : fibreToOver w k hk ≫ overBase f U = fs ≫ k := pullback.lift_fst _ _ _

omit [IsSepClosed Ω] in
lemma fibreToOver_overMap (a : V ⟶ U) (k' : Spec (.of Ω) ⟶ V.left) (hk' : k' ≫ V.hom = s) (h : k' ≫ a.left = k) :
    fibreToOver w k' hk' ≫ overMap f a = fibreToOver w k hk := by
  apply (isPullback_over f U).hom_ext
  · rw [Category.assoc, overMap_proj, fibreToOver_proj, fibreToOver_proj]
  · rw [Category.assoc, overMap_base, ← Category.assoc, fibreToOver_base, fibreToOver_base, Category.assoc, h]

include hXs in
/-- **XIII 4.3**, a torsor on a geometric fibre: let `f : X ⟶ S` be `0`-acyclic, with a section, and `C` a finite group such that the constant sheaf `C` is
cohomologically proper in dimension `≤ 1`, and `R¹f_* C` and the sheaves of automorphisms of the rigidified torsors are locally constant with finite
values. Then every torsor under `C` on a geometric fibre `X_s` is the inverse image of a torsor on `X ×_S S₁`, for an étale covering `S₁` of `S` and a point
of `S₁` over `s`. -/
theorem exists_covering_torsor_of_fibre [Finite C] (hf : IsZeroAcyclic f) (ho : o ≫ f = 𝟙 S)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hR : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)))
    (hAut : ∀ (U : S.Etale) (A : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf A.autSheaf)
    (Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)) :
    ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (k : Spec (.of Ω) ⟶ S₁.left) (hk : k ≫ S₁.hom = s)
      (P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)),
        IsInverseTorsor (F := locConstGroup X C) (lcMap C m) (fibreToOver hXs.w k hk) (fibreToOver_proj hXs.w k hk) P Q := by
  have hF := isSheaf_locConstGroup X C
  have hFs := isSheaf_locConstGroup Xs C
  have HΦ := isInverseImage_lcMap C m
  have hΦ := isGroupMap_lcMap C m
  have hΩ := isStrictlyHenselian_of_isSepClosed Ω
  -- the torsor comes from an étale neighbourhood
  obtain ⟨N, k₀, hk₀, P₀, n₀, hn₀, hn₀', hP₀⟩ := exists_torsor_nbhd_of_isStrictlyHenselian (A := CommRingCat.of Ω) hXs hFs HΦ hΦ hcp.2 Q
  obtain rfl : n₀ = fibreToOver hXs.w k₀ hk₀ := by
    apply (isPullback_over f N).hom_ext
    · rw [hn₀, fibreToOver_proj]
    · rw [hn₀', fibreToOver_base]
  obtain ⟨V, a, v, A, hv, hA⟩ := RigidTorsor.exists_of_torsor (ho := ho) P₀ (k₀ (closedPoint Ω))
  obtain ⟨k₁, hk₁, hk₁v⟩ := exists_lift_geometric a k₀ v hv
  have hk₁s : k₁ ≫ V.hom = s := by
    have h₁ : a.left ≫ N.hom = V.hom := MorphismProperty.Over.w a
    rw [← h₁, reassoc_of% hk₁, hk₀]
  -- the covering
  obtain ⟨S₁, hS₁, P, hP⟩ := RigidTorsor.exists_covering (ho := ho) hf hR hAut
  obtain ⟨V', b, v', c, hv', hPB⟩ := hP V A v
  obtain ⟨k₂, hk₂, -⟩ := exists_lift_geometric b k₁ v' (hv'.trans hk₁v.symm)
  have hk₂s : k₂ ≫ V'.hom = s := by
    have h₁ : b.left ≫ V.hom = V'.hom := MorphismProperty.Over.w b
    rw [← h₁, reassoc_of% hk₂, hk₁s]
  have hk₃s : (k₂ ≫ c.left) ≫ S₁.hom = s := by
    have h₁ : c.left ≫ S₁.hom = V'.hom := MorphismProperty.Over.w c
    rw [Category.assoc, h₁, hk₂s]
  have h₁ : IsRestriction (F := locConstGroup X C) a P₀ A.toR1 := RigidTorsor.isRestriction_etaleRestrictTorsor P₀ a hA
  have h₂ := h₁.comp (RigidTorsor.isRestriction_restrict A b)
  have h₃ := h₂.desc hF hFs HΦ hΦ hP₀ (fibreToOver_proj hXs.w k₂ hk₂s)
    (fibreToOver_overMap hXs.w k₀ hk₀ (b ≫ a) k₂ hk₂s ((Category.assoc k₂ b.left a.left).symm.trans ((congrArg (· ≫ a.left) hk₂).trans hk₁)))
  exact ⟨S₁, hS₁, k₂ ≫ c.left, hk₃s, P, hPB.comp_isInverseTorsor h₃ (fibreToOver_overMap hXs.w _ hk₃s c k₂ hk₂s rfl)
    (fibreToOver_proj hXs.w _ hk₃s)⟩

end Fibre

end SGA.SGA1.ExposeXIII
