/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstructibleNoetherian
import SGA.SGA1.ExposeXIII.GenericZeroAcyclicity
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral
import SGA.SGA1.ExposeXIII.SpecializationFiniteStalks
import SGA.SGA1.ExposeXIII.TamePushforwardLocallyConstant

/-!
# Constructible sheaves of sets: subsheaves, inverse images, direct images

* `IsConstructibleSheaf.etalePullback`: the inverse image of a constructible sheaf is constructible.
* `IsConstructibleSheaf.exists_opens`: on an integral scheme over `Y`, a constructible sheaf on `Y` is locally constant over a nonempty open subset.
* `isConstructibleSheaf_of_mono`: on a noetherian scheme, a subsheaf of a constructible sheaf is constructible (SGA 4 IX 2.9 (ii)).
* `isConstructibleSheaf_pushforward_of_isProper`: let `Y` be noetherian. The direct image of a locally constant sheaf with finite values by a proper morphism to `Y` is
  constructible (a part of SGA 4 XIV 1.1).

The proof for subsheaves. Let `F ⊆ G`, with `G` locally constant. The set where two sections of `F` agree is closed. So sections which represent each germ of `F` once at a
point also do so at all the specializations of this point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleAgreementLocus RestrictsBijectively IsLocallyConstantFiniteSheaf
  IsLocallyConstantSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

section InverseImage

variable {Y : Scheme.{u}} {F : Sheaf Y.smallEtaleTopology (Type u)}

/-- The inverse image of a constructible sheaf is constructible. -/
theorem _root_.AlgebraicGeometry.Scheme.IsConstructibleSheaf.etalePullback (hF : IsConstructibleSheaf F) {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    IsConstructibleSheaf ((etalePullback g).obj F) := by
  obtain ⟨n, Z, i, h₁, h₂, h₃, h₄, h₅⟩ := hF
  have hr (j) : Set.range (pullback.snd (i j) g) = g ⁻¹' Set.range (i j) := Scheme.Pullback.range_snd _ _
  refine ⟨n, fun j ↦ pullback (i j) g, fun j ↦ pullback.snd (i j) g, fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_, ?_, fun j ↦ ?_⟩
  · have := h₁ j
    infer_instance
  · rw [hr]
    exact g.isConstructible_preimage (h₂ j)
  · change Disjoint (Set.range (pullback.snd (i j) g)) (Set.range (pullback.snd (i k) g))
    rw [hr, hr]
    exact (h₃ hjk).preimage g
  · simp only [hr]
    rw [← Set.preimage_iUnion, h₄, Set.preimage_univ]
  · exact ((h₅ j).etalePullback (pullback.fst (i j) g)).of_iso (etalePullbackSquareIso pullback.condition F)

/-- On an integral scheme over `Y`, a constructible sheaf on `Y` is locally constant with finite values over a nonempty open subset. -/
theorem _root_.AlgebraicGeometry.Scheme.IsConstructibleSheaf.exists_opens (hF : IsConstructibleSheaf F) {Z : Scheme.{u}} [IsIntegral Z] (z : Z ⟶ Y) :
    ∃ W : Z.Opens, (W : Set Z).Nonempty ∧ IsLocallyConstantFiniteSheaf ((Scheme.etalePullback (W.ι ≫ z)).obj F) := by
  obtain ⟨n, T, i, h₁, -, -, h₄, h₅⟩ := hF.etalePullback z
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (h₄.ge (Set.mem_univ (genericPoint Z)))
  have hi := h₁ j
  let W : Z.Opens := (i j).coborderRange
  let l : T j ⟶ W := (i j).liftCoborder
  have hl : l ≫ W.ι = i j := (i j).liftCoborder_ι
  obtain ⟨t, ht⟩ := hj
  have hlt : W.ι (l t) = genericPoint Z := by rw [← Scheme.Hom.comp_apply, hl, ht]
  have hls : Surjective l := by
    refine ⟨fun w ↦ ?_⟩
    have hcl : IsClosed (Set.range l) := l.isClosedEmbedding.isClosed_range
    have hsp : l t ⤳ w := by
      refine W.ι.isEmbedding.isInducing.specializes_iff.1 ?_
      rw [hlt]
      exact genericPoint_specializes _
    exact hsp.mem_closed hcl ⟨t, rfl⟩
  have hiso : IsIso l := isIso_of_isClosedImmersion_of_surjective l
  refine ⟨W, ⟨genericPoint Z, ?_⟩, ?_⟩
  · rw [← hlt]
    exact (l t).2
  · have h₂ : inv l ≫ i j = W.ι := by rw [IsIso.inv_comp_eq, hl]
    have h₃ := (h₅ j).etalePullback (inv l)
    exact h₃.of_iso ((Scheme.etalePullbackComp (inv l) (i j)).app ((Scheme.etalePullback z).obj F) ≪≫
      eqToIso (congrArg (fun q ↦ (Scheme.etalePullback q).obj ((Scheme.etalePullback z).obj F)) h₂) ≪≫ (Scheme.etalePullbackComp W.ι z).app F)

end InverseImage

section Subsheaf

/-- The generic point of an irreducible scheme specializes to every point. -/
lemma genericPoint_specializes_scheme {S : Scheme.{u}} [IrreducibleSpace S] (s : S) : genericPoint S ⤳ s := genericPoint_specializes s

/-- A noetherian scheme is locally noetherian. (Lean does not find this instance if much of the Stacks library is imported.) -/
lemma isLocallyNoetherian_of_isNoetherian (Y : Scheme.{u}) [h : IsNoetherian Y] : IsLocallyNoetherian Y := h.toIsLocallyNoetherian

variable {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)} {V : S.Etale} {E : Type u} {x : E → A.obj.obj (op V)}

/-- Suppose that the sets where two sections of `A` agree are closed. Then a specialization of a good point is good. -/
theorem IsGoodAt.of_isClosed_agreement (hcl : ∀ (W : S.Etale) (y y' : A.obj.obj (op W)), IsClosed (etaleAgreementLocus A y y')) {η p : V.left} (h : η ⤳ p)
    (hη : IsGoodAt x η) : IsGoodAt x p := by
  have hlift {W : S.Etale} (b : W ⟶ V) (w : W.left) (hw : b.left w = p) : ∃ w', w' ⤳ w ∧ b.left w' = η :=
    ExposeI.exists_specializes_of_flat_stalkMap b.left (Flat.stalkMap b.left w) (hw.symm ▸ h)
  refine ⟨fun e e' W b w hw hee ↦ ?_, fun W b w y hw ↦ ?_⟩
  · obtain ⟨w', -, hw'⟩ := hlift b w hw
    exact hη.1 e e' W b w' hw' hee
  · obtain ⟨w', hww, hw'⟩ := hlift b w hw
    obtain ⟨e, W', c, ⟨w'', rfl⟩, hc⟩ := hη.2 W b w' y hw'
    have h₁ : c.left w'' ∈ etaleAgreementLocus A y (A.obj.map b.op (x e)) := ⟨W', c, w'', by
      rw [hc, op_comp, Functor.map_comp_apply], rfl⟩
    obtain ⟨W₂, d, w₂, hd, hw₂⟩ := hww.mem_closed (hcl _ _ _) h₁
    exact ⟨e, W₂, d, ⟨w₂, hw₂⟩, by rw [hd, op_comp, Functor.map_comp_apply]⟩

/-- Suppose that `S` is locally noetherian and irreducible, that the sets where two sections of `A` agree are closed, and that the generic fibre of `A` is finite. Then `A` is
locally constant with finite values over a nonempty open subset. -/
theorem exists_opens_of_isClosed_agreement [IsLocallyNoetherian S] [IrreducibleSpace S]
    (hcl : ∀ (W : S.Etale) (y y' : A.obj.obj (op W)), IsClosed (etaleAgreementLocus A y y'))
    (hfin : Finite (((etalePullback (geometricPointAt S (genericPoint S))).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of _)))))) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ IsLocallyConstantFiniteSheaf ((etalePullback W.ι).obj A) := by
  let s₀ := genericPoint S
  let ξ := geometricPointAt S s₀
  have hξ : ξ.imagePoint = s₀ := imagePoint_geometricPointAt s₀
  let Λ := ξ.fromSpecStrictLocalization
  let B := (etalePullback Λ).obj A
  let E := B.obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization)))
  let c := ξ.toSpecStrictLocalization
  have hcΛ : c ≫ Λ = ξ := ξ.toSpecStrictLocalization_fromSpecStrictLocalization
  have hsh : IsStrictlyHenselian (CommRingCat.of (AlgebraicClosure (S.residueField s₀))) := isStrictlyHenselian_of_isSepClosed _
  have hcB : RestrictsBijectively c B := Scheme.RestrictsBijectively.of_isLocalHom ξ.strictLocalizationToField B
  have hE : Finite E := by
    let i : (etalePullback c).obj B ≅ (etalePullback ξ).obj A := (Scheme.etalePullbackComp c Λ).app A ≪≫ eqToIso (by rw [hcΛ])
    have h₂ : Finite (((etalePullback c).obj B).obj.obj (op (Scheme.Etale.top (Spec (.of _))))) :=
      Finite.of_injective _ (RestrictsBijectively.bijective_hom_app i (op (Scheme.Etale.top (Spec (.of _))))).1
    exact Finite.of_injective _ hcB.1
  obtain ⟨l, -, x, hx⟩ := exists_nbhd_family_app_eq (A := A) ξ (Scheme.Etale.top S) (Over.homMk ξ (Category.comp_id ξ))
  let V : S.Etale := l.nbhd
  have hVe : Etale V.hom := V.prop
  have hVa : IsAffine V.left := inferInstanceAs (IsAffine l.nbhd.left)
  let k : Spec ξ.strictLocalization ⟶ V.left := ξ.etaleNbhdHom l.nbhd l.point
  have hkΛ : k ≫ V.hom = Λ := ξ.etaleNbhdHom_comp_hom _ _
  have hk : k ≫ V.hom = (Scheme.Etale.top (Spec ξ.strictLocalization)).hom ≫ Λ := hkΛ.trans (Category.id_comp _).symm
  let v₀ : V.left := l.point.left (closedPoint _)
  have hck : c ≫ k = l.point.left := ξ.toSpecStrictLocalization_etaleNbhdHom _ _
  have hv₀ : V.hom v₀ = s₀ := by
    have h₁ : l.point.left ≫ V.hom = ξ := Over.w l.point
    refine (Scheme.Hom.comp_apply l.point.left V.hom (closedPoint _)).symm.trans ?_
    rw [h₁]
    exact (ξ.apply_eq_imagePoint _).trans hξ
  have hgood₀ : IsGoodAt x v₀ := isGoodAt_of_restrictsBijectively hk hx c hcB congr($hck (closedPoint _))
  -- remove the irreducible components which do not go through the point
  have hVn : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (show V.left ⟶ S from V.hom)
  have hVN : IsNoetherian V.left := { toIsLocallyNoetherian := hVn, toCompactSpace := inferInstance }
  have hfinc : (irreducibleComponents V.left).Finite := NoetherianSpace.finite_irreducibleComponents
  let Z : Set V.left := ⋃₀ {Y ∈ irreducibleComponents V.left | v₀ ∉ Y}
  have hZ : IsClosed Z := (hfinc.subset fun _ h ↦ h.1).isClosed_sUnion fun Y h ↦ isClosed_of_mem_irreducibleComponents Y h.1
  let O : V.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hvO : v₀ ∈ O := fun h ↦ by
    obtain ⟨Y, hY, hv⟩ := h
    exact hY.2 hv
  have hall (p : V.left) (hp : p ∈ O) : IsGoodAt x p := by
    let Y := irreducibleComponent p
    have hY : Y ∈ irreducibleComponents V.left := irreducibleComponent_mem_irreducibleComponents p
    have hv : v₀ ∈ Y := by
      by_contra h
      exact hp ⟨Y, ⟨hY, h⟩, mem_irreducibleComponent⟩
    obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := p)) isClosed_irreducibleComponent
    have h₁ (y : V.left) (hy : y ∈ Y) : η ⤳ y := hη.specializes hy
    -- the point is a generic point
    have h₂ : η = v₀ := Scheme.eq_of_specializes_of_etale V.hom (h₁ v₀ hv) (by
      rw [hv₀]
      have h₃ : V.hom η ⤳ V.hom v₀ := (h₁ v₀ hv).map V.hom.continuous
      rw [hv₀] at h₃
      exact (h₃.antisymm (genericPoint_specializes_scheme _)).eq)
    exact IsGoodAt.of_isClosed_agreement hcl (h₂ ▸ h₁ p mem_irreducibleComponent) hgood₀
  obtain ⟨iso⟩ := nonempty_iso_constantSheaf_of_forall_isGoodAt (x := x) (v := O.ι ≫ V.hom)
    (MorphismProperty.Over.homMk O.ι rfl : Scheme.Etale.mk (O.ι ≫ V.hom) ⟶ V) fun p ↦ hall _ p.2
  let o : (O : Scheme.{u}) ⟶ S := O.ι ≫ V.hom
  let W : S.Opens := ⟨Set.range o, o.isOpenMap.isOpen_range⟩
  refine ⟨W, ⟨_, ⟨v₀, hvO⟩, rfl⟩, fun w ↦ ?_⟩
  obtain ⟨p, hp⟩ := w.2
  have hoW : Set.range o ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl
  let o' : (O : Scheme.{u}) ⟶ W := IsOpenImmersion.lift W.ι o hoW
  have ho' : o' ≫ W.ι = o := IsOpenImmersion.lift_fac _ _ _
  have ho'e : Etale o' := by
    have h₁ : Etale (o' ≫ W.ι) := by rw [ho']; infer_instance
    exact Etale.of_comp o' W.ι
  refine ⟨O, o', ho'e, p, W.ι.isOpenEmbedding.injective ?_, E, hE, ⟨(Scheme.etalePullbackComp o' W.ι).app A ≪≫ eqToIso (by rw [ho']) ≪≫ iso⟩⟩
  rw [← Scheme.Hom.comp_apply, ho']
  exact hp

/-- The sections of a subsheaf of a locally constant sheaf agree on a closed subset. -/
lemma isClosed_agreement_of_mono {G : Sheaf S.smallEtaleTopology (Type u)} (φ : A ⟶ G) [Mono φ] (hG : IsLocallyConstantSheaf G) (W : S.Etale)
    (y y' : A.obj.obj (op W)) : IsClosed (etaleAgreementLocus A y y') := by
  have hinj (W : S.Etale) : Function.Injective (φ.hom.app (op W)) := by
    have h₁ : Mono ((sheafToPresheaf _ _).map φ) := inferInstance
    have h₂ : Mono (((sheafToPresheaf _ _).map φ).app (op W)) := inferInstance
    exact (mono_iff_injective _).1 h₂
  have h₁ : etaleAgreementLocus A y y' = etaleAgreementLocus G (φ.hom.app (op W) y) (φ.hom.app (op W) y') := by
    ext w
    refine exists_congr fun W' ↦ exists_congr fun b ↦ exists_congr fun w' ↦ and_congr_left fun _ ↦ ?_
    have h₂ (y : A.obj.obj (op W)) : G.obj.map b.op (φ.hom.app (op W) y) = φ.hom.app (op W') (A.obj.map b.op y) :=
      (NatTrans.naturality_apply φ.hom b.op y).symm
    rw [h₂, h₂]
    exact (hinj W').eq_iff.symm
  rw [h₁]
  exact (isClopen_etaleAgreementLocus hG _ _).1

/-- On a locally noetherian irreducible scheme, a subsheaf of a locally constant sheaf with finite values is locally constant over a nonempty open subset. -/
theorem exists_opens_of_mono [IsLocallyNoetherian S] [IrreducibleSpace S] {G : Sheaf S.smallEtaleTopology (Type u)} (φ : A ⟶ G) [Mono φ]
    (hG : IsLocallyConstantFiniteSheaf G) : ∃ W : S.Opens, (W : Set S).Nonempty ∧ IsLocallyConstantFiniteSheaf ((etalePullback W.ι).obj A) := by
  refine exists_opens_of_isClosed_agreement (isClosed_agreement_of_mono φ hG.isLocallyConstantSheaf) ?_
  let ξ := geometricPointAt S (genericPoint S)
  have h₁ : Mono ((etalePullback ξ).map φ) := inferInstance
  have h₂ : Mono ((sheafToPresheaf _ _).map ((etalePullback ξ).map φ)) := inferInstance
  have h₃ := (NatTrans.mono_iff_mono_app _).1 h₂ (op (Scheme.Etale.top (Spec (.of _))))
  have h₄ : Finite (((etalePullback ξ).obj G).obj.obj (op (Scheme.Etale.top (Spec (.of _))))) := finite_sections_of_isLocallyConstantFiniteSheaf (hG.etalePullback ξ)
  exact @Finite.of_injective _ _ h₄ _ ((mono_iff_injective _).1 h₃)

end Subsheaf

section Noetherian

variable {Y : Scheme.{u}} [IsNoetherian Y]

/-- The criterion `isConstructibleSheaf_of_generic`, with an open immersion instead of an open subset. -/
theorem isConstructibleSheaf_of_generic' {F : Sheaf Y.smallEtaleTopology (Type u)}
    (H : ∀ ⦃Z : Scheme.{u}⦄ (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z], ∃ (W : Scheme.{u}) (j : W ⟶ Z) (_ : IsOpenImmersion j), Nonempty W ∧
      IsLocallyConstantFiniteSheaf ((etalePullback (j ≫ i)).obj F)) : IsConstructibleSheaf F := by
  refine isConstructibleSheaf_of_generic fun Z i _ _ ↦ ?_
  obtain ⟨W, j, _, ⟨w⟩, hW⟩ := H i
  refine ⟨j.opensRange, ⟨j w, w, rfl⟩, ?_⟩
  let e : (j.opensRange : Scheme.{u}) ⟶ W := IsOpenImmersion.lift j j.opensRange.ι (by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl)
  have he : e ≫ j = j.opensRange.ι := IsOpenImmersion.lift_fac _ _ _
  exact (hW.etalePullback e).of_iso ((Scheme.etalePullbackComp e (j ≫ i)).app F ≪≫ eqToIso (by rw [← Category.assoc, he]))

/-- **SGA 4 IX 2.9 (ii)**, sheaves of sets: on a noetherian scheme, a subsheaf of a constructible sheaf is constructible. -/
theorem isConstructibleSheaf_of_mono {F G : Sheaf Y.smallEtaleTopology (Type u)} (φ : F ⟶ G) [Mono φ] (hG : IsConstructibleSheaf G) : IsConstructibleSheaf F := by
  refine isConstructibleSheaf_of_generic' fun Z i _ _ ↦ ?_
  obtain ⟨W, hW, hWG⟩ := hG.exists_opens i
  have hYn := isLocallyNoetherian_of_isNoetherian Y
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hWn : IsLocallyNoetherian (W : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have hWne : Nonempty (W : Scheme.{u}) := by
    obtain ⟨w, hw⟩ := hW
    exact ⟨⟨w, hw⟩⟩
  have hWi : IsIntegral (W : Scheme.{u}) := inferInstance
  obtain ⟨O, ⟨o, ho⟩, hO⟩ := exists_opens_of_mono ((etalePullback (W.ι ≫ i)).map φ) hWG
  refine ⟨O, O.ι ≫ W.ι, inferInstance, ⟨⟨o, ho⟩⟩, ?_⟩
  exact hO.of_iso ((Scheme.etalePullbackComp O.ι (W.ι ≫ i)).app F ≪≫ eqToIso (by rw [Category.assoc]))

/-- **A part of SGA 4 XIV 1.1**, sheaves of sets: let `Y` be noetherian. The direct image, by a proper morphism to `Y`, of a locally constant sheaf with finite values is
constructible. -/
theorem isConstructibleSheaf_pushforward_of_isProper {N : Scheme.{u}} (π : N ⟶ Y) [IsProper π] {B : Sheaf N.smallEtaleTopology (Type u)}
    (hB : IsLocallyConstantFiniteSheaf B) : IsConstructibleSheaf ((etalePushforward π).obj B) := by
  refine isConstructibleSheaf_of_generic' fun Z i _ _ ↦ ?_
  let πZ := pullback.snd π i
  obtain ⟨W, hW, hWa⟩ := exists_isUniversallyLocallyZeroAcyclic πZ
  have hYn := isLocallyNoetherian_of_isNoetherian Y
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hWn : IsLocallyNoetherian (W : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian W.ι
  let πW := pullback.snd πZ W.ι
  have hπW : IsProper πW := inferInstance
  let h : pullback πZ W.ι ⟶ N := pullback.fst πZ W.ι ≫ pullback.fst π i
  have hsq : IsPullback h πW π (W.ι ≫ i) := by
    have h₁ : IsPullback (pullback.fst πZ W.ι) πW πZ W.ι := IsPullback.of_hasPullback πZ W.ι
    have h₂ : IsPullback (pullback.fst π i) πZ π i := IsPullback.of_hasPullback π i
    exact h₁.paste_horiz h₂
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app B) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq B
  refine ⟨W, W.ι, inferInstance, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hW
    exact ⟨⟨w, hw⟩⟩
  have hB' : IsLocallyConstantFiniteSheaf ((etalePullback h).obj B) := hB.etalePullback h
  have key : IsLocallyConstantFiniteSheaf ((etalePushforward πW).obj ((etalePullback h).obj B)) := by
    have hcp : IsCohomologicallyProperLEZero (𝟙 (W : Scheme.{u})) πW ((etalePullback h).obj B) := isCohomologicallyProperLEZero_of_isProper _ _
    refine isLocallyConstantFiniteSheaf_of_finite_fibres
      (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hB'.isLocallyConstantSheaf hcp hWa.isLocallyAcyclicFor) fun Ω _ _ ξ ↦ ?_
    have hsq' : IsPullback (pullback.fst πW ξ) (pullback.snd πW ξ) πW ξ := .of_hasPullback πW ξ
    have hiso' : IsIso ((etaleBaseChangeMap hsq'.w).app ((etalePullback h).obj B)) := hcp.isIso_etaleBaseChangeMap hsq'
    let B' := (etalePullback (pullback.fst πW ξ)).obj ((etalePullback h).obj B)
    have hln : IsLocallyNoetherian (pullback πW ξ) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd πW ξ)
    have hcs : CompactSpace ↥(pullback πW ξ) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd πW ξ)
    have hN : IsNoetherian (pullback πW ξ) := { }
    have hns : NoetherianSpace ↥(pullback πW ξ) := inferInstance
    have h₁ : Finite (B'.obj.obj (op (Scheme.Etale.top (pullback πW ξ)))) := finite_sections_of_noetherianSpace (hB'.etalePullback _)
    have h₂ : Finite (B'.obj.obj (op ((Scheme.Etale.pullback (pullback.snd πW ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
      Finite.of_injective _ ((B'.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd πW ξ)).symm.op).toEquiv.injective)
    exact @Finite.of_injective _ _ h₂ _
      (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq'.w).app ((etalePullback h).obj B))) (op (Scheme.Etale.top _))).1
  exact key.of_iso (asIso ((etaleBaseChangeMap hsq.w).app B)).symm

end Noetherian

end SGA.SGA1.ExposeXIII
