/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence
import SGA.SGA1.ExposeXIII.TorsorClassesFinite

/-!
# SGA 1, Exposé XIII, 2.9: locally constant groups whose orders are invertible on the base

* `isPrimeToResidueChars_of_isLocallyConstantLGroup`: a locally constant sheaf of finite groups whose orders are invertible on `S` is prime to the residue
  characteristics. (For constant groups, this is `isPrimeToResidueChars_locConstGroup`.)

The sheaf has a rank at each point. It becomes constant over a finite Galois extension, so the rank is the order of the group of values.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup locConstGroup locConstConstantGroup isSheaf_locConstGroup etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A nonempty étale scheme over a field has a point over a finite Galois extension, which also splits a given étale algebra. -/
lemma exists_isGalois_point {K : Type u} [Field K] (L : Type u) [CommRing L] [Algebra K L] [Algebra.Etale K L] (V : (Spec (.of K)).Etale) (hV : Nonempty V.left) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : Algebra.Etale K E), Nat.card (L →ₐ[K] E) = Module.finrank K L ∧ Nonempty (etaleSpec K E ⟶ V) := by
  obtain ⟨v⟩ := hV
  obtain ⟨O, hO, hvO, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  have hOa : IsAffine (O : Scheme.{u}) := hO
  have hVe : Etale V.hom := V.prop
  let w : (O : Scheme.{u}) ⟶ Spec (.of K) := O.ι ≫ V.hom
  have hwe : Etale w := inferInstance
  have hq : LocallyQuasiFinite w := (locallyQuasiFinite_of_etale w).2
  have hKa : IsLocallyArtinian (Spec (CommRingCat.of K)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr (inferInstanceAs (IsArtinianRing K))
  have hwa : IsAffineHom w := isAffineHom_of_isAffine w
  have hwq : QuasiCompact w := instQuasiCompactOfIsAffineHom w
  have hfin : IsFinite w := @IsFinite.of_locallyQuasiFinite _ _ w hq hwq hKa
  let W : (Spec (.of K)).Etale := Scheme.Etale.mk w
  have hWf : IsFinite W.hom := hfin
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := exists_etaleSpec_iso W
  obtain ⟨E, _, _, _, _, hE, -, hmax⟩ := exists_isGalois_splitting (K := K) L M
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.FinitePresentation K E := (Algebra.FinitePresentation.of_finiteType (R := K) (A := E)).mp inferInstance
  have hEe : Algebra.Etale K E := ⟨inferInstance, inferInstance⟩
  -- a point of the algebra `M`
  let z : (etaleSpec K M).left := e.hom.left ⟨v, hvO⟩
  have hne : Nontrivial M := by
    let z' : PrimeSpectrum M := z
    exact ⟨0, 1, fun h ↦ z'.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ z'.asIdeal.zero_mem))⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal M
  obtain ⟨t, -⟩ := hmax m hm
  let i : W ⟶ V := MorphismProperty.Over.homMk O.ι rfl
  exact ⟨E, inferInstance, inferInstance, hEe, hE, ⟨etaleSpecHom t ≫ e.inv ≫ i⟩⟩

variable {Z S : Scheme.{u}} {p : Z ⟶ S} {Y : Set Z} {X : Z.Opens} {F : (X : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (X : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

/-- A locally constant sheaf of finite groups whose orders are invertible on `S` is prime to the residue characteristics. -/
theorem isPrimeToResidueChars_of_isLocallyConstantLGroup (hL : IsLocallyConstantLGroup (primesInvertibleOn S) F) :
    IsPrimeToResidueChars p Y X (groupSheaf hF) := by
  intro Ω _ _ s y _ K _ _ _ κ _ L _ _ _ ⟨i⟩ hdvd
  -- the group is constant near the image of `κ`
  obtain ⟨V, e, _, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL (κ (IsLocalRing.closedPoint K))
  have hCf : Finite C := hC.1
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := κ) (g := e) (IsLocalRing.closedPoint K) v hv.symm
  obtain ⟨E, _, _, _, hE, ⟨q⟩⟩ := exists_isGalois_point L (Scheme.Etale.mk (pullback.fst κ e)) ⟨z⟩
  let ε : (etaleSpec K E).left ⟶ Spec (.of K) := (etaleSpec K E).hom
  have hε : Etale ε := (etaleSpec K E).prop
  let l : (etaleSpec K E).left ⟶ V := q.left ≫ pullback.snd κ e
  have hl : l ≫ e = ε ≫ κ := by
    have h₁ : q.left ≫ pullback.fst κ e = ε := MorphismProperty.Over.w q
    rw [Category.assoc, ← pullback.condition, reassoc_of% h₁]
  -- the group over `E` is constant
  let G := Scheme.etalePullbackGroup κ hF
  have hG := Scheme.isSheaf_etalePullbackGroup κ hF
  obtain ⟨γ'⟩ := nonempty_constantGroup_of_sectionMap (G := restrictGroup F e) (G' := restrictGroup G ε) ((SectionMap.isInverseImage_unitGroup hF).restrict e ε l hl)
    ((SectionMap.isGroupMap_unitGroup hF).restrict e ε l hl) γ
  let j := constantGroupIso γ' (locConstConstantGroup (etaleSpec K E).left C) (isSheaf_restrictGroup hG ε) (isSheaf_locConstGroup _ C)
  let top := Scheme.Etale.top (etaleSpec K E).left
  let E₀ := (Scheme.Etale.map ε).obj top
  have hE₀ : E₀.hom = (etaleSpec K E).hom := Category.id_comp _
  let k : E₀ ≅ etaleSpec K E := MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hE₀.symm)
  have hs : Subsingleton ↥(etaleSpec K E).left := inferInstanceAs (Subsingleton (PrimeSpectrum E))
  obtain ⟨w⟩ : Nonempty ↥(etaleSpec K E).left := inferInstanceAs (Nonempty (PrimeSpectrum E))
  have h₁ : Nat.card (etaleSpec K E ⟶ etaleSpec K L) = Nat.card (LocallyConstant (etaleSpec K E).left C) :=
    Nat.card_congr ((i.app (op (etaleSpec K E))).toEquiv.symm.trans
      ((((groupSheaf hG).obj.mapIso k.symm.op).toEquiv.symm).trans (((Functor.isoWhiskerRight j (forget GrpCat)).app (op top)).toEquiv)))
  have h₂ : Nat.card (LocallyConstant ↥(etaleSpec K E).left C) = Nat.card C := by
    refine Nat.card_congr ⟨fun f ↦ f w, fun c ↦ LocallyConstant.const _ c, fun f ↦ LocallyConstant.ext fun w' ↦ ?_, fun c ↦ rfl⟩
    rw [Subsingleton.elim w' w]
    rfl
  have h₃ : Module.finrank K L = Nat.card C := by
    rw [← hE, ← h₂, ← h₁]
    exact Nat.card_congr (Equiv.ofBijective _ (bijective_etaleSpecHom L E))
  rw [h₃] at hdvd
  -- the characteristic of `Ω` is not a residue characteristic prime to `L`
  rcases (CharP.char_is_prime_or_zero Ω (ringChar Ω)) with hp | hp
  · have hmem := (hC.2 _ hp hdvd).2 (s.imagePoint)
    refine hmem ?_
    have hchar : ringChar Ω = ringChar (S.residueField s.imagePoint) := by
      have := ringChar.charP (S.residueField s.imagePoint)
      exact (ringChar.eq Ω (ringChar (S.residueField s.imagePoint)) (C := charP_of_injective_ringHom s.residueFieldEmbedding.hom.injective _))
    exact hchar.symm
  · rw [hp, zero_dvd_iff] at hdvd
    exact Nat.card_pos.ne' hdvd

end SGA.SGA1.ExposeXIII
