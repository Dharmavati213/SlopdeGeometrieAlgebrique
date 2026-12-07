/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorProduct
import SGA.SGA1.ExposeXIII.NormalCrossingsAnyBase
import SGA.SGA1.ExposeXIII.TorsorQuotientPushforward

/-!
# SGA 1, Exposé XIII, 4.4 and 4.5 for the complement of a divisor, over any base

Let `p : Z ⟶ S` be proper and smooth, with connected geometric fibres, `S` connected, and `X` the complement of a divisor of `Z` with normal crossings relative to `S`. The base `S` does not
have to be noetherian.

* `isProLExact_restrict_of_isProper_of_smooth`: 4.4, third part. The sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact.
* `isProLShortExact_restrict_of_isProper_of_smooth`: 4.4, the last sentence. If `X ⟶ S` has a section, the sequence `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact.
* `isSemidirectBySection_restrict_of_isProper_of_smooth`: 4.5. The group `π'₁(X, a)` is a semidirect product.

These follow from 4.2 and 4.3. The hypotheses say that some direct images are constructible. Each of these sheaves is the quotient of a torsor by a subgroup. The sheaf of the automorphisms
of a torsor `P` is the quotient of `P × P` by the diagonal (`isQuotient_homSheaf_self`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup etalePushforward etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Aut

/-- The constant group `C × C`. -/
noncomputable def locConstProdIso (T : Scheme.{u}) (C : Type u) [Group C] : locConstGroup T (C × C) ≅ PresheafOfGroups.prod (locConstGroup T C) (locConstGroup T C) where
  hom :=
    { app W := GrpCat.ofHom
        { toFun f := ((LocallyConstant.map Prod.fst (show LocallyConstant W.unop.left (C × C) from f), LocallyConstant.map Prod.snd (show LocallyConstant W.unop.left (C × C) from f)) :
            LocallyConstant W.unop.left C × LocallyConstant W.unop.left C)
          map_one' := rfl
          map_mul' _ _ := rfl }
      naturality _ _ _ := rfl }
  inv :=
    { app W := GrpCat.ofHom
        { toFun (f : LocallyConstant W.unop.left C × LocallyConstant W.unop.left C) :=
            (⟨fun z ↦ (f.1 z, f.2 z), f.1.isLocallyConstant.prodMk f.2.isLocallyConstant⟩ : LocallyConstant W.unop.left (C × C))
          map_one' := rfl
          map_mul' _ _ := rfl }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {T : Scheme.{u}} {C : Type u} [Group C]

/-- The product `P × P`, as a torsor under the constant group `C × C`. -/
noncomputable def selfProdTorsor (P : Torsor T.smallEtaleTopology (locConstGroup T C)) : Torsor T.smallEtaleTopology (locConstGroup T (C × C)) :=
  transportTorsor (locConstProdIso T C) (P.prod P)

/-- The sheaf of the automorphisms of a torsor `P` is the quotient of `P × P` by the diagonal. -/
theorem isQuotient_homSheaf_self (P : Torsor T.smallEtaleTopology (locConstGroup T C)) :
    ∃ π, Torsor.IsQuotient (locConstSubgroupHom T (MonoidHom.id C).graph) (selfProdTorsor P) (Torsor.homSheaf P P) π := by
  let idP : Torsor.HomOver (𝟙 (locConstGroup T C)) P P := ⟨𝟙 _, fun U g x ↦ rfl⟩
  let π : (selfProdTorsor P).obj ⟶ (Torsor.homSheaf P P).obj :=
    { app := fun U ↦ ↾fun x : P.obj.obj U × P.obj.obj U ↦ (Torsor.pairToHom idP (Q' := P)).app U x
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × P.obj.obj U) ↦ NatTrans.naturality_apply (Torsor.pairToHom idP (Q' := P)) f x }
  refine ⟨π, ?_, fun {U} s ↦ Torsor.pairToHom_locally_surjective idP U s⟩
  rintro ⟨U⟩ ⟨p, q⟩ ⟨p', q'⟩
  refine (Torsor.pairToHom_eq_iff idP p p' q q').trans ⟨fun h ↦ ?_, ?_⟩
  · let c : LocallyConstant U.left C := P.diff p p'
    obtain ⟨g, hg⟩ := exists_locConstSubgroupHom_eq (X := T) (MonoidHom.id C).graph (U := U) (LocallyConstant.map (fun z ↦ (z, z)) c) fun z ↦ MonoidHom.mem_graph.2 rfl
    refine ⟨g, ?_⟩
    rw [hg]
    exact _root_.Prod.ext (P.diff_smul p p') h.symm
  · rintro ⟨g, hg⟩
    let g₁ : LocallyConstant U.left C := LocallyConstant.map (fun z : (MonoidHom.id C).graph ↦ z.1.1) (show LocallyConstant U.left (MonoidHom.id C).graph from g)
    let g₂ : LocallyConstant U.left C := LocallyConstant.map (fun z : (MonoidHom.id C).graph ↦ z.1.2) (show LocallyConstant U.left (MonoidHom.id C).graph from g)
    have h₁₂ : g₁ = g₂ := LocallyConstant.ext fun z ↦ MonoidHom.mem_graph.1 ((show LocallyConstant U.left (MonoidHom.id C).graph from g) z).2
    have h₁ : P.smul (op U) g₁ p = p' := congrArg _root_.Prod.fst hg
    have h₂ : P.smul (op U) g₂ q = q' := congrArg _root_.Prod.snd hg
    have h₃ : P.diff p p' = g₁ := P.diff_eq_iff.2 h₁
    change q' = P.smul (op U) (P.diff p p') q
    rw [h₃, h₁₂]
    exact h₂.symm

/-- The product of two `L`-groups is an `L`-group. -/
lemma IsLGroup.prod_self {L : Set ℕ} {C : Type*} [Group C] (h : IsLGroup L C) : IsLGroup L (C × C) := by
  have := h.1
  refine ⟨inferInstance, fun p hp hd ↦ h.2 p hp ?_⟩
  rw [Nat.card_prod] at hd
  exact (hp.dvd_mul.1 hd).elim id id

end Aut

section Affine

/-- The complement of a divisor with normal crossings comes from a noetherian base, together with a constant group whose order is invertible, if the base is affine. -/
lemma exists_noetherianModel_locConstGroup {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f] {U : X.Opens}
    (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn (Spec (.of A))) C) (H : Subgroup C) :
    ∃ (T X₀ : Scheme.{u}) (g : Spec (.of A) ⟶ T) (c : (U : Scheme.{u}) ⟶ X₀) (f₀ : X₀ ⟶ T), IsPullback c (U.ι ≫ f) f₀ g ∧ IsLocallyNoetherian T ∧ Smooth f₀ ∧ QuasiCompact f₀ ∧
      IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ C) ∧ IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ H) := by
  have hfin : Finite C := hC.1
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hUc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 (QuasiCompact.compactSpace_of_compactSpace U.ι)
  let N := Nat.card C
  have hN : IsUnit ((N : ℕ) : A) := isUnit_natCast_of_isLGroup hC
  -- a base ring in which the order of `C` is invertible
  let R := Localization.Away (N : ℤ)
  have hRn : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers (N : ℤ)) R inferInstance
  have hN' : IsUnit (Int.castRingHom A (N : ℤ)) := by simpa using hN
  let _ : Algebra R A := (IsLocalization.Away.lift (N : ℤ) hN').toAlgebra
  obtain ⟨B, X₀, f₀, U₀, e, hf₁, hf₂, hU₀, hY₀, hsq, rfl⟩ := exists_normalCrossings_noetherianModel R A f hUc hY
  have hNR : IsUnit ((N : ℕ) : R) := by
    have h₁ := IsLocalization.Away.algebraMap_isUnit (S := R) (N : ℤ)
    simpa using h₁
  have hNB : IsUnit ((N : ℕ) : B.1) := by
    have h₁ := hNR.map (algebraMap R B.1)
    rwa [map_natCast] at h₁
  have hCB : IsLGroup (primesInvertibleOn (Spec (.of B.1))) C := isLGroup_of_isUnit hNB
  have hHB : IsLGroup (primesInvertibleOn (Spec (.of B.1))) H := hCB.of_injective H.subtype H.subtype_injective
  have hB : IsLocallyNoetherian (Spec (.of B.1)) := inferInstance
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  exact ⟨_, _, _, e ∣_ U₀, U₀.ι ≫ f₀, (isPullback_morphismRestrict e U₀).paste_vert hsq, hB, inferInstance, inferInstance,
    isCohomologicallyProperLEOneGroup_locConstGroup (p := f₀) hY₀ (compl_compl (U₀ : Set X₀)).symm C hCB,
    isCohomologicallyProperLEOneGroup_locConstGroup (p := f₀) hY₀ (compl_compl (U₀ : Set X₀)).symm H hHB⟩

end Affine

section Main

variable {Z S : Scheme.{u}} (p : Z ⟶ S) [IsProper p] {X : Z.Opens} (hY : IsNormalCrossingsSupport p (X : Set Z)ᶜ)

include hY in
/-- The complement of a divisor with normal crossings comes, locally on the base, from a noetherian base, together with a constant group whose order is invertible. -/
theorem hasNoetherianModels_of_isNormalCrossingsSupport [Smooth p] (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) (H : Subgroup C) :
    HasNoetherianModels (X.ι ≫ p) C H := by
  intro s
  have hfin : Finite C := hC.1
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let q : pullback p j ⟶ Z := pullback.fst p j
  let p' : pullback p j ⟶ Spec (.of Γ(S, V)) := pullback.snd p j
  have hsq : IsPullback q p' p j := .of_hasPullback p j
  have hY' : IsNormalCrossingsSupport p' ((q ⁻¹ᵁ X : (pullback p j).Opens) : Set ↥(pullback p j))ᶜ := hY.of_isPullback hsq
  have hsq' : IsPullback (q ∣_ X) ((q ⁻¹ᵁ X).ι ≫ p') (X.ι ≫ p) j := (isPullback_morphismRestrict q X).paste_vert hsq
  have hC' : IsLGroup (primesInvertibleOn (Spec (.of Γ(S, V)))) C := ⟨hC.1, fun ℓ hℓ hd ↦ primesInvertibleOn_subset j (hC.2 ℓ hℓ hd)⟩
  obtain ⟨T, X₀, g, c, f₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_noetherianModel_locConstGroup p' hY' C hC' H
  refine ⟨_, T, X₀, _, j, inferInstance, q ∣_ X, _, g, c, f₀, ?_, hsq', h₁, h₂, h₃, h₄, h₅, h₆⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

include hY in
/-- The direct images of the sheaves of the automorphisms of the torsors under constant groups are constructible locally on the base. -/
lemma isEtaleLocallyConstructible_pushforward_homSheaf [Smooth p] (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) (U : S.Etale)
    (P : R1Torsor (X.ι ≫ p) (locConstGroup (X : Scheme.{u}) C) U) : IsEtaleLocallyConstructible ((etalePushforward (overBase (X.ι ≫ p) U)).obj (Torsor.homSheaf P P)) := by
  have hq : QuasiCompact X.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hL (D : Type u) [Group D] (hD : IsLGroup (primesInvertibleOn S) D) := isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY (compl_compl (X : Set Z)).symm D hD
  have hCC := hC.prod_self
  have hfin : Finite (C × C) := hCC.1
  have hH : IsLGroup (primesInvertibleOn S) (MonoidHom.id C).graph := hCC.of_injective (MonoidHom.id C).graph.subtype (Subgroup.subtype_injective _)
  obtain ⟨π, hπ⟩ := isQuotient_homSheaf_self (T := overEtale (X.ι ≫ p) U) (C := C) P
  exact isEtaleLocallyConstructible_pushforward_of_isQuotient (f := X.ι ≫ p) (C := C × C) (H := (MonoidHom.id C).graph) (hL _ hCC) (hL _ hH)
    (hasNoetherianModels_of_isNormalCrossingsSupport p hY (C × C) hCC _) (U := U) (P := selfProdTorsor (T := overEtale (X.ι ≫ p) U) (C := C) P) (π := π) hπ

include hY in
/-- The direct images of the quotients of the Galois coverings whose groups are `L`-groups are constructible locally on the base. -/
lemma isEtaleLocallyConstructible_pushforward_of_isLGaloisQuotient [Smooth p] (S' : FEt S) (E : FEt (pullback S'.hom (X.ι ≫ p)))
    (hc : ConnectedSpace ↥(pullback S'.hom (X.ι ≫ p))) (hE : IsLGaloisQuotient (primesInvertibleOn S) E) :
    IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom (X.ι ≫ p))).obj ((etaleYoneda _).obj (fEtObj E))) := by
  have hq : QuasiCompact X.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hL (D : Type u) [Group D] (hD : IsLGroup (primesInvertibleOn S) D) := isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY (compl_compl (X : Set Z)).symm D hD
  obtain ⟨hEc, Q, hQ, r, hC⟩ := hE.exists_isGalois
  have hfin : Finite (Aut Q) := hC.1
  have hH : IsLGroup (primesInvertibleOn S) (autOver r) := hC.of_injective (autOver r).subtype (Subgroup.subtype_injective _)
  exact isEtaleLocallyConstructible_pushforward_of_isQuotient (f := X.ι ≫ p) (C := Aut Q) (H := autOver r) (hL _ hC) (hL _ hH)
    (hasNoetherianModels_of_isNormalCrossingsSupport p hY (Aut Q) hC _) (U := fEtObj S') (P := galoisTorsor Q) (π := galoisQuotientMap r) (isQuotient_galoisQuotientMap r hEc)

variable [GeometricallyConnected p] [ConnectedSpace S] {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

include hY in
/-- **XIII 4.4, third part**, over any connected base: let `p : Z ⟶ S` be proper and smooth, with connected geometric fibres, `S` connected, and `X` the complement of a divisor of `Z` with
normal crossings relative to `S`. Let `L` be the set of the primes which are invertible on `S`. Then the sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (In SGA, `p` is flat,
of finite presentation, with separable fibres, and not necessarily smooth along `X`.) -/
theorem isProLExact_restrict_of_isProper_of_smooth [Smooth p] (a : Spec (.of Ω) ⟶ pullback (X.ι ≫ p) s) :
    IsProLExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (X.ι ≫ p) s) a) (FundamentalGroup.map (X.ι ≫ p) (a ≫ pullback.fst (X.ι ≫ p) s)) := by
  have hq : QuasiCompact X.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hX : (X : Set Z) = ((X : Set Z)ᶜ)ᶜ := (compl_compl _).symm
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hcs : ConnectedSpace ↥(pullback (X.ι ≫ p) s) := GeometricallyConnected.geometrically_connectedSpace (f := X.ι ≫ p) s _ _ (IsPullback.of_hasPullback _ _)
  exact isProLExact_of_locConstGroup_of_isLocallyZeroAcyclic (isLocallyOneAspherical_of_smooth_base (X.ι ≫ p)).isLocallyZeroAcyclic
    (isZeroAcyclic_of_isNormalCrossingsSupport hY hX) (fun C _ hC ↦ isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY hX C hC)
    (fun S' E hc hE ↦ isEtaleLocallyConstructible_pushforward_of_isLGaloisQuotient p hY S' E hc hE) s a

include hY in
/-- **XIII 4.4, the last sentence**, over any connected base: let `p : Z ⟶ S` be proper, with connected geometric fibres, `S` connected, and `X` the complement of a divisor of `Z` with normal
crossings relative to `S`. Suppose that `X` is smooth over `S` and has a section. Let `L` be the set of the primes which are invertible on `S`. Then the sequence
`1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (SGA also assumes that `p` is flat, of finite presentation, with separable fibres: this follows from the other hypotheses.) -/
theorem isProLShortExact_restrict_of_isProper_of_smooth (hXs : Smooth (X.ι ≫ p)) {o : S ⟶ X} (ho : o ≫ X.ι ≫ p = 𝟙 S) (a : Spec (.of Ω) ⟶ pullback (X.ι ≫ p) s) :
    IsProLShortExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (X.ι ≫ p) s) a) (FundamentalGroup.map (X.ι ≫ p) (a ≫ pullback.fst (X.ι ≫ p) s)) := by
  have hp : Smooth p := smooth_of_isNormalCrossingsSupport hY hXs
  have hq : QuasiCompact X.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hX : (X : Set Z) = ((X : Set Z)ᶜ)ᶜ := (compl_compl _).symm
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hcs : ConnectedSpace ↥(pullback (X.ι ≫ p) s) := GeometricallyConnected.geometrically_connectedSpace (f := X.ι ≫ p) s _ _ (IsPullback.of_hasPullback _ _)
  exact isProLShortExact_of_section (isZeroAcyclic_of_isNormalCrossingsSupport hY hX) (isLocallyOneAspherical_of_smooth_base (X.ι ≫ p)) ho
    (fun C _ hC ↦ isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY hX C hC)
    (fun C _ hC ↦ isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup p hY C hC))
    (fun C _ hC U P ↦ isEtaleLocallyConstructible_pushforward_homSheaf p hY C hC U P)
    (fun S' E hc hE ↦ isEtaleLocallyConstructible_pushforward_of_isLGaloisQuotient p hY S' E hc hE) s a

include hY in
/-- **XIII 4.5** for the complement of a divisor with normal crossings, over any connected base: with the hypotheses of `isProLShortExact_restrict_of_isProper_of_smooth`, if `a` lies on the
section, then `π'₁(X, a)` is the semidirect product of `π₁^L(X_s, a)` and of the image of `π₁(S)` by the section. -/
theorem isSemidirectBySection_restrict_of_isProper_of_smooth (hXs : Smooth (X.ι ≫ p)) {o : S ⟶ X} (ho : o ≫ X.ι ≫ p = 𝟙 S) (a : Spec (.of Ω) ⟶ pullback (X.ι ≫ p) s)
    (ha : ((a ≫ pullback.fst (X.ι ≫ p) s) ≫ X.ι ≫ p) ≫ o = a ≫ pullback.fst (X.ι ≫ p) s) : IsSemidirectBySection (primesInvertibleOn S) (X.ι ≫ p) o s a ha := by
  have hp : Smooth p := smooth_of_isNormalCrossingsSupport hY hXs
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY (compl_compl (X : Set Z)).symm
  have hXc : ConnectedSpace ↥(X : Scheme.{u}) := connectedSpace_of_section (X.ι ≫ p) o ho
  exact isSemidirectBySection_of_isProLShortExact (f := X.ι ≫ p) ho s a ha (isProLShortExact_restrict_of_isProper_of_smooth p hY s hXs ho a)

end Main

end SGA.SGA1.ExposeXIII
