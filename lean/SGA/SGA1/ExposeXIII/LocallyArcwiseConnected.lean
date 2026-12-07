/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian

/-!
# SGA 1, Exposé XIII, 4.7: locally arcwise connected bases

In XIII 4.7 the base `S` is arcwise connected (SGA 4 IX 2.12). The proof of the exact sequences (4.7.0) needs SGA 4 IX 2.13 (i), where the base is locally arcwise
connected. So here `S` is connected and locally arcwise connected. This is so if `S` is connected and locally noetherian.

* `IsArcwiseConnected`, `IsLocallyArcwiseConnected`: SGA 4 IX 2.12.
* `isLocallyArcwiseConnected_of_isLocallyNoetherian`: a locally noetherian scheme is locally arcwise connected.
* `IsLocallyArcwiseConnected.isLocallyConstantFiniteSheaf`: SGA 4 IX 2.13 (i) for sheaves of sets.
* `isProLExact_of_section_of_isLocallyArcwiseConnected`, `isProLShortExact_of_section_of_isLocallyArcwiseConnected`: the two rows of (4.7.0).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etalePushforward etalePullback etaleYoneda locConstConstantGroup
  RestrictsBijectively IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

section Definition

/-- **SGA 4 IX 2.12**: a space is arcwise connected if any two points are linked by a finite chain of points, in which two neighbours are always a point and a
specialization of this point. (SGA takes geometric points of a scheme, and specializations of geometric points. A point which specializes to `p` comes from a point of the
strict localization at `p`, so this is the same condition.) -/
def IsArcwiseConnected (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ x y : T, Relation.EqvGen (fun a b ↦ a ⤳ b) x y

/-- **SGA 4 IX 2.12**: every scheme étale over `S` is covered by étale schemes which are arcwise connected. -/
def IsLocallyArcwiseConnected (S : Scheme.{u}) : Prop :=
  ∀ (V : S.Etale) (v : V.left), ∃ (W : S.Etale) (a : W ⟶ V), v ∈ Set.range a.left ∧ IsArcwiseConnected W.left

/-- A continuous map sends a chain of specializations to a chain of specializations. -/
lemma eqvGen_specializes_map {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T'] {m : T → T'} (hm : Continuous m) {x y : T}
    (h : Relation.EqvGen (fun a b ↦ a ⤳ b) x y) : Relation.EqvGen (fun a b ↦ a ⤳ b) (m x) (m y) := by
  induction h with
  | rel p q h => exact .rel _ _ (h.map hm)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A scheme étale over a locally arcwise connected scheme is locally arcwise connected. -/
lemma IsLocallyArcwiseConnected.of_etale {S : Scheme.{u}} (h : IsLocallyArcwiseConnected S) (U : S.Etale) : IsLocallyArcwiseConnected U.left := by
  intro V v
  have hU : Etale U.hom := U.prop
  have hV : Etale V.hom := V.prop
  obtain ⟨W, a, hv, hW⟩ := h (Scheme.Etale.mk (V.hom ≫ U.hom)) v
  have ha : Etale a.left := etale_left a
  exact ⟨Scheme.Etale.mk (a.left ≫ V.hom), MorphismProperty.Over.homMk a.left rfl, hv, hW⟩

/-- **SGA 4 IX 2.12**, the remark after it: a locally noetherian scheme is locally arcwise connected. -/
theorem isLocallyArcwiseConnected_of_isLocallyNoetherian (S : Scheme.{u}) [IsLocallyNoetherian S] : IsLocallyArcwiseConnected S := by
  intro V v
  have hV : Etale V.hom := V.prop
  have hVn : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (show V.left ⟶ S from V.hom)
  -- an affine neighbourhood
  obtain ⟨A, hA, hvA, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) (Set.mem_univ v)
  have hAa : IsAffine (A : Scheme.{u}) := hA
  have hAn : IsLocallyNoetherian (A : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian A.ι
  have hAN : IsNoetherian (A : Scheme.{u}) := { toIsLocallyNoetherian := hAn, toCompactSpace := inferInstance }
  let v₀ : (A : Scheme.{u}) := ⟨v, hvA⟩
  -- remove the irreducible components which do not go through the point
  have hfinc : (irreducibleComponents (A : Scheme.{u})).Finite := NoetherianSpace.finite_irreducibleComponents
  let Z : Set (A : Scheme.{u}) := ⋃₀ {Y ∈ irreducibleComponents (A : Scheme.{u}) | v₀ ∉ Y}
  have hZ : IsClosed Z := (hfinc.subset fun _ h ↦ h.1).isClosed_sUnion fun Y h ↦ isClosed_of_mem_irreducibleComponents Y h.1
  let O : (A : Scheme.{u}).Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hvO : v₀ ∈ O := fun h ↦ by
    obtain ⟨Y, hY, hv⟩ := h
    exact hY.2 hv
  let W : S.Etale := Scheme.Etale.mk (O.ι ≫ A.ι ≫ V.hom)
  refine ⟨W, MorphismProperty.Over.homMk (O.ι ≫ A.ι) (Category.assoc _ _ _), ⟨(⟨v₀, hvO⟩ : (O : Scheme.{u})), ?_⟩, ?_⟩
  · refine (Scheme.Hom.comp_apply O.ι A.ι _).trans ?_
    rfl
  -- each point is a specialization of a generization of the point
  have key (p : (O : Scheme.{u})) : Relation.EqvGen (fun a b : (O : Scheme.{u}) ↦ a ⤳ b) p ⟨v₀, hvO⟩ := by
    let Y := irreducibleComponent p.1
    have hY : Y ∈ irreducibleComponents (A : Scheme.{u}) := irreducibleComponent_mem_irreducibleComponents p.1
    have hv : v₀ ∈ Y := by
      by_contra h
      exact p.2 ⟨Y, ⟨hY, h⟩, mem_irreducibleComponent⟩
    obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := p.1)) isClosed_irreducibleComponent
    have h₁ : η ⤳ p.1 := hη.specializes mem_irreducibleComponent
    have h₂ : η ⤳ v₀ := hη.specializes hv
    have hηO : η ∈ O := h₁.mem_open O.isOpen p.2
    refine .trans _ ⟨η, hηO⟩ _ (.symm _ _ (.rel _ _ ?_)) (.rel _ _ ?_)
    · exact Topology.IsInducing.subtypeVal.specializes_iff.1 h₁
    · exact Topology.IsInducing.subtypeVal.specializes_iff.1 h₂
  exact fun x y ↦ .trans _ _ _ (key x) (.symm _ _ (key y))

end Definition

section Good

variable {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)} {V : S.Etale} {E : Type u} {x : E → A.obj.obj (op V)}

/-- A point which specializes to a good point is good, if the specialization maps of `A` are bijective. -/
theorem IsGoodAt.of_specializes_to (hsp : IsConstantAlongSpecializations A) {η p : V.left} (h : η ⤳ p) (hp : IsGoodAt x p) : IsGoodAt x η := by
  have hVe : Etale V.hom := V.prop
  let ζ := geometricPointAt V.left p
  have hζ : ζ (closedPoint _) = p := (ζ.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt p)
  let ξ := ζ ≫ V.hom
  let Λ := ξ.fromSpecStrictLocalization
  let c := ξ.toSpecStrictLocalization
  let pt : (Scheme.pointSmallEtale ξ).fiber.obj V := Over.homMk ζ rfl
  let k : Spec ξ.strictLocalization ⟶ V.left := ξ.etaleNbhdHom V pt
  have hkΛ : k ≫ V.hom = Λ := ξ.etaleNbhdHom_comp_hom V pt
  have hck : c ≫ k = ζ := ξ.toSpecStrictLocalization_etaleNbhdHom V pt
  have hk : k ≫ V.hom = (Scheme.Etale.top (Spec ξ.strictLocalization)).hom ≫ Λ := hkΛ.trans (Category.id_comp _).symm
  have hkf := flat_of_comp_eq_fromSpecStrictLocalization hkΛ
  have hcl : k (closedPoint ξ.strictLocalization) = p := by
    have h₁ : c (closedPoint _) = closedPoint ξ.strictLocalization := ξ.toSpecStrictLocalization_apply _
    rw [← h₁, ← Scheme.Hom.comp_apply, hck, hζ]
  obtain ⟨t', -, ht'⟩ := ExposeI.exists_specializes_of_flat_stalkMap k (x := closedPoint ξ.strictLocalization) (Flat.stalkMap k _) (y := η)
    (hcl.symm ▸ h)
  let t := geometricPointAt (Spec ξ.strictLocalization) t'
  have ht : (t ≫ k) (closedPoint _) = η := by
    rw [Scheme.Hom.comp_apply, ← ht']
    exact congrArg k ((t.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt t'))
  let B := (etalePullback Λ).obj A
  have hcomp {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec ξ.strictLocalization) :
      (t ≫ k) ≫ V.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t ≫ Λ := by
    rw [Category.assoc, hkΛ]
    exact (Category.id_comp _).symm
  have H {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec ξ.strictLocalization) :
      ((sheafUnitMap Λ A).comp (sheafUnitMap t B) (t ≫ Λ) rfl).IsInverseImage :=
    (isInverseImage_sheafUnitMap Λ A).comp (isInverseImage_sheafUnitMap t B) (t ≫ Λ) rfl
  have hp' : IsGoodAt x ((c ≫ k) (closedPoint _)) := by rwa [hck, hζ]
  have h₁ := (bijective_iff_of_restrictsBijectively (x := x) hk c (hsp _ ξ _ c) (hcomp c)).1 (bijective_of_isGoodAt (H c) (c ≫ k) (hcomp c) hp')
  have h₂ := (bijective_iff_of_restrictsBijectively (x := x) hk t (hsp _ ξ _ t) (hcomp t)).2 h₁
  exact isGoodAt_of_bijective (H t) (t ≫ k) (hcomp t) h₂ ht

/-- If the specialization maps of `A` are bijective, two points which are linked by a chain of specializations are both good, or both not good. -/
theorem isGoodAt_iff_of_eqvGen (hsp : IsConstantAlongSpecializations A) {p q : V.left} (h : Relation.EqvGen (fun a b ↦ a ⤳ b) p q) :
    IsGoodAt x p ↔ IsGoodAt x q := by
  induction h with
  | rel a b h => exact ⟨IsGoodAt.of_specializes hsp h, IsGoodAt.of_specializes_to hsp h⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Good

section Main

/-- **SGA 4 IX 2.13 (i)**, for sheaves of sets: let `S` be locally arcwise connected, and `A` a sheaf of sets on `S` whose fibres are finite and whose specialization
maps are bijective. Then `A` is locally constant, with finite values. -/
theorem IsLocallyArcwiseConnected.isLocallyConstantFiniteSheaf {S : Scheme.{u}} (hS : IsLocallyArcwiseConnected S) {A : Sheaf S.smallEtaleTopology (Type u)}
    (hsp : IsConstantAlongSpecializations A) (hfin : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S),
      Finite (((etalePullback ξ).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω)))))) : IsLocallyConstantFiniteSheaf A := by
  intro s₀
  let ξ := geometricPointAt S s₀
  have hξ : ξ.imagePoint = s₀ := imagePoint_geometricPointAt s₀
  let Λ := ξ.fromSpecStrictLocalization
  let B := (etalePullback Λ).obj A
  let E := B.obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization)))
  let c := ξ.toSpecStrictLocalization
  have hcΛ : c ≫ Λ = ξ := ξ.toSpecStrictLocalization_fromSpecStrictLocalization
  -- the stalk is finite
  have hE : Finite E := by
    have h₁ := hfin _ ξ
    let i : (etalePullback c).obj B ≅ (etalePullback ξ).obj A := (Scheme.etalePullbackComp c Λ).app A ≪≫ eqToIso (by rw [hcΛ])
    have h₂ : Finite (((etalePullback c).obj B).obj.obj (op (Scheme.Etale.top (Spec (.of _))))) :=
      Finite.of_injective _ (RestrictsBijectively.bijective_hom_app i (op (Scheme.Etale.top (Spec (.of _))))).1
    exact Finite.of_injective _ (hsp _ ξ _ c).1
  -- the sections come from a neighbourhood
  obtain ⟨l, -, x, hx⟩ := exists_nbhd_family_app_eq (A := A) ξ (Scheme.Etale.top S) (Over.homMk ξ (Category.comp_id ξ))
  let V : S.Etale := l.nbhd
  have hVe : Etale V.hom := V.prop
  let k : Spec ξ.strictLocalization ⟶ V.left := ξ.etaleNbhdHom l.nbhd l.point
  have hkΛ : k ≫ V.hom = Λ := ξ.etaleNbhdHom_comp_hom _ _
  have hk : k ≫ V.hom = (Scheme.Etale.top (Spec ξ.strictLocalization)).hom ≫ Λ := hkΛ.trans (Category.id_comp _).symm
  let v₀ : V.left := l.point.left (closedPoint _)
  have hck : c ≫ k = l.point.left := ξ.toSpecStrictLocalization_etaleNbhdHom _ _
  -- the base point is good
  have hv₀ : IsGoodAt x v₀ := by
    have h₁ := isGoodAt_of_restrictsBijectively hk hx c (hsp _ ξ _ c) (p := (c ≫ k) (closedPoint _)) rfl
    rwa [hck] at h₁
  -- an arcwise connected neighbourhood
  obtain ⟨W, a, ⟨w₀, hw₀⟩, hW⟩ := hS V v₀
  have hall (w : W.left) : IsGoodAt x (a.left w) := by
    have h₁ : Relation.EqvGen (fun a b : V.left ↦ a ⤳ b) (a.left w) (a.left w₀) := eqvGen_specializes_map a.left.continuous (hW w w₀)
    exact (isGoodAt_iff_of_eqvGen hsp h₁).2 (hw₀.symm ▸ hv₀)
  obtain ⟨iso⟩ := nonempty_iso_constantSheaf_of_forall_isGoodAt (x := x) (v := W.hom) (a : Scheme.Etale.mk W.hom ⟶ V) hall
  refine ⟨W.left, W.hom, W.prop, w₀, ?_, E, hE, ⟨iso⟩⟩
  have h₁ : l.point.left ≫ V.hom = ξ := Over.w l.point
  have h₂ : a.left ≫ V.hom = W.hom := MorphismProperty.Over.w a
  rw [← h₂]
  refine (Scheme.Hom.comp_apply a.left V.hom w₀).trans ((congrArg V.hom hw₀).trans
    ((Scheme.Hom.comp_apply l.point.left V.hom (closedPoint _)).symm.trans ?_))
  rw [h₁]
  exact (ξ.apply_eq_imagePoint _).trans hξ

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X}

/-- **XIII 1.16 for a morphism with a section**: let `S` be locally arcwise connected, `f : X ⟶ S` a `0`-acyclic and locally `0`-acyclic morphism with a section,
`U` étale over `S`, and `F` a locally constant sheaf with finite values on `X ×_S U`, which is cohomologically proper in dimension `≤ 0`. Then the direct
image of `F` on `U` is locally constant with finite values. SGA asks that the direct image is constructible; here this follows from the section. -/
theorem IsLocallyArcwiseConnected.isLocallyConstantFiniteSheaf_pushforward (hS : IsLocallyArcwiseConnected S) (hf₀ : IsZeroAcyclic f)
    (hf : f.IsLocallyZeroAcyclic) (ho : o ≫ f = 𝟙 S) {U : S.Etale} {F : Sheaf (overEtale f U).smallEtaleTopology (Type u)}
    (hF : Scheme.IsLocallyConstantFiniteSheaf F) (hcp : IsCohomologicallyProperLEZero (𝟙 U.left) (overBase f U) F) :
    Scheme.IsLocallyConstantFiniteSheaf ((etalePushforward (overBase f U)).obj F) := by
  have hU : Etale U.hom := U.prop
  have hfU := isLocallyAcyclicFor_of_isPullback hf (isPullback_over f U) (Scheme.Hom.isLocallyIntegral_of_weaklyEtale U.hom)
  exact (hS.of_etale U).isLocallyConstantFiniteSheaf
    (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hfU)
    fun _ _ _ ξ ↦ finite_fibres_pushforward_of_section hf₀ ho hF ξ

/-- **XIII 4.1, in the form used in XIII 4.7** (the second row of (4.7.0)): let `S` be connected and locally arcwise connected, and `f : X ⟶ S` a `0`-acyclic and
locally `0`-acyclic morphism, with a section. Let `L` be a set of primes. Suppose that, for every étale covering `S'` of `S` such that `X' = X ×_S S'` is connected, and
every étale covering `E` of `X'` which is a quotient of a Galois covering whose group is an `L`-group, `E` is cohomologically proper relative to `S'` in dimension `≤ 0`.
Then for every geometric point `s` of `S`, with `X_s` connected, and every geometric point `a` of `X_s`, the sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact.

(In XIII 4.7, SGA supposes that `S` is arcwise connected. The sheaves `f'_* E` must be locally constant on `S'`. For this, SGA 4 IX 2.13 needs "locally arcwise
connected".) -/
theorem isProLExact_of_section_of_isLocallyArcwiseConnected [ConnectedSpace S] (hS : IsLocallyArcwiseConnected S) (hf₀ : IsZeroAcyclic f)
    (hf : f.IsLocallyZeroAcyclic) (ho : o ≫ f = 𝟙 S) {L : Set ℕ}
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
      IsCohomologicallyProperLEZero (𝟙 S'.left) (pullback.fst S'.hom f) ((etaleYoneda _).obj (fEtObj E)))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  refine isProLExact_of_isLocallyZeroAcyclic hf hf₀ L (fun S' E hc hEL ↦ ⟨hE S' E hc hEL, ?_⟩) s a
  have hEf : IsFinite (fEtObj E).hom := E.prop.1
  exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (hS.isLocallyConstantFiniteSheaf_pushforward (U := fEtObj S') hf₀ hf ho
    (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)) (hE S' E hc hEL))

/-- **XIII 4.3, in the form used in XIII 4.7** (the first row of (4.7.0)): let `S` be connected and locally arcwise connected, `L` a set of primes, `f : X ⟶ S` a
morphism which is `0`-acyclic and locally `1`-aspherical for `L`, and `o` a section of `f`. Suppose that the constant sheaves of `L`-groups on `X` are
cohomologically proper relative to `S` in dimension `≤ 1`, and that the fibres of `R¹f_* C` are finite for each `L`-group `C`. Then for every geometric point
`s` of `S`, with `X_s` connected, and every geometric point `a` of `X_s`, the sequence `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact.

(In XIII 4.7 this is used for `f_U`. SGA supposes that `S` is arcwise connected and that `U` is connected. SGA 4 IX 2.13 needs that `U` is locally arcwise connected; this
is so if `S` is locally arcwise connected, by `IsLocallyArcwiseConnected.of_etale`.) -/
theorem isProLShortExact_of_section_of_isLocallyArcwiseConnected [ConnectedSpace S] (hS : IsLocallyArcwiseConnected S) (hf₀ : IsZeroAcyclic f) {L : Set ℕ}
    (hf : IsLocallyOneAspherical L f) (ho : o ≫ f = 𝟙 S)
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hR : ∀ (C : Type u) [Group C], IsLGroup L C → ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S),
      Finite (((etalePullback ξ).obj (directImageR1 f (isSheaf_locConstGroup X C))).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  have hf' := hf.isLocallyZeroAcyclic
  refine isProLShortExact_of_section hf₀ hf ho hF (fun C _ hC ↦ ?_) (fun C _ hC U P ↦ ?_) (fun S' E hc hEL ↦ ?_) s a
  · exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (hS.isLocallyConstantFiniteSheaf
      (isConstantAlongSpecializations_directImageR1 (isLocallyConstantIndLGroup_locConstGroup hC) (hF C hC) hf) (hR C hC))
  · have hfin : Finite C := hC.1
    have hcpe : IsCohomologicallyProperLEZero U.hom (overBase f U) (Torsor.homSheaf P P) := by
      have hU : Etale U.hom := U.prop
      have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf (isSheaf_locConstGroup X C)).1 (hF C hC).1 U.hom (overProj f U) (overBase f U)
        (isPullback_over f U) P P
      rwa [Category.comp_id] at h₁
    have hU : Etale U.hom := U.prop
    have hcpH : IsCohomologicallyProperLEZero (𝟙 U.left) (overBase f U) (Torsor.homSheaf P P) := hcpe.of_etale_base
    exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (hS.isLocallyConstantFiniteSheaf_pushforward hf₀ hf' ho
      (isLocallyConstantFiniteSheaf_homSheaf_locConstGroup P) hcpH)
  · have hS' : Etale S'.hom := S'.prop.2
    have hEf : IsFinite (fEtObj E).hom := E.prop.1
    exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (hS.isLocallyConstantFiniteSheaf_pushforward (U := fEtObj S') hf₀ hf' ho
      (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E))
      (isCohomologicallyProperLEZero_of_isLGaloisQuotient hF (IsPullback.of_hasPullback S'.hom f).flip hEL))

end Main

end SGA.SGA1.ExposeXIII
