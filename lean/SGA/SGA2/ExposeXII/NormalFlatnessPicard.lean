/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.ParafactorialDescent
import SGA.SGA2.ExposeXI.RestrictionPicard
import SGA.SGA2.ExposeXII.FlatPurityAscent
import SGA.SGA2.ExposeXII.LayerVanishing

/-!
# SGA 2, Exposé XII, 4.6 b), 4.7 and 4.8: the Picard group of the punctured spectrum

Let `A` be a noetherian local ring and `J` a proper ideal, with `A` normally flat along `J`
(`IsNormallyFlat`) and `depth A/J ≥ 3`. Let `U` be the punctured spectrum of `A` and
`U₀ = V(J) ∩ U`.

* `injective_schemePullbackClass_puncturedι_of_isNormallyFlat`: XII.4.6 b): `Pic(U) → Pic(U₀)` is
  injective, for `A` `J`-adically complete;
* `isParafactorial_of_isNormallyFlat`, `purityAscentStatement`: XII.4.7;
* `isParafactorial_stalk_of_flat`, `flatPurityAscentStatement`: XII.4.8.

As in SGA, an isomorphism between the restrictions to `U₀` of two invertible modules on `U` lifts
step by step to the infinitesimal neighbourhoods `U_n` of `U₀`, because
`H¹(U₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` (`layerCohomologyVanishes_puncturedι`); then it comes from `U` by XII.4.5.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX SGA.SGA2.ExposeXI
open Stacks.Picard (schemePullbackClass)
open Stacks.PuncturedSpectrumPicard (classModule)

/-- A functor bijective on the morphisms between two objects `L`, `M` (both ways) and injective
on their endomorphisms reflects isomorphisms between them. -/
private lemma nonempty_iso_of_bijective_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {L M : C} (hLM : Function.Bijective (fun f : L ⟶ M ↦ F.map f))
    (hML : Function.Bijective (fun f : M ⟶ L ↦ F.map f))
    (hLL : Function.Injective (fun f : L ⟶ L ↦ F.map f))
    (hMM : Function.Injective (fun f : M ⟶ M ↦ F.map f)) (e : F.obj L ≅ F.obj M) :
    Nonempty (L ≅ M) := by
  obtain ⟨f, hf⟩ := hLM.2 e.hom
  obtain ⟨g, hg⟩ := hML.2 e.inv
  simp only at hf hg
  refine ⟨⟨f, g, hLL ?_, hMM ?_⟩⟩
  · simp only [F.map_comp, F.map_id, hf, hg, e.hom_inv_id]
  · simp only [F.map_comp, F.map_id, hf, hg, e.inv_hom_id]

/-- Let `i : Y ⟶ X` be a closed immersion with `X` noetherian, such that `Γ(X, E) = lim Γ(Y_n, E_n)`
for `E` finite locally free, and such that isomorphisms of invertible modules lift from `Y_n` to
`Y_{n+1}` for all `n`. Then `Pic(X) → Pic(Y)` is injective. -/
theorem injective_schemePullbackClass_of_sectionsComplete {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] [IsNoetherian X]
    (h : Stacks.FundamentalGroup.SectionsCompleteFiniteLocallyFree i)
    (hlift : ∀ n, LiftsIso (Stacks.Coherent.idealPowerStageSucc i.ker n)) :
    Function.Injective (schemePullbackClass i) := by
  intro c d hcd
  let L : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf :=
    ⟨classModule c, Stacks.PuncturedSpectrumPicard.isCoherent_classModule c⟩
  let M : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf :=
    ⟨classModule d, Stacks.PuncturedSpectrumPicard.isCoherent_classModule d⟩
  have hLi : Stacks.Ample.IsInvertibleModule X L.obj := isInvertibleModule_classModule c
  have hMi : Stacks.Ample.IsInvertibleModule X M.obj := isInvertibleModule_classModule d
  obtain ⟨ec⟩ := Stacks.PuncturedSpectrumPicard.nonempty_iso_classModule_of_schemePullbackClass_eq
    i (c := c) rfl
  obtain ⟨ed⟩ := Stacks.PuncturedSpectrumPicard.nonempty_iso_classModule_of_schemePullbackClass_eq
    i (c := d) hcd.symm
  have hker : i.ker = i.ker ^ (0 + 1) := by rw [zero_add, pow_one]
  obtain ⟨E⟩ := nonempty_iso_of_iso (Y := i.ker) 0 (fun m _ ↦ hlift m)
    (isInvertibleAdic_completion i.ker L) (isInvertibleAdic_completion i.ker M)
    (completionObjIso i.ker L 0 i hker ≪≫
      (Scheme.Modules.pushforward i).mapIso (ec ≪≫ ed.symm) ≪≫
      (completionObjIso i.ker M 0 i hker).symm)
  have hff := (Stacks.Algebraization.sectionsComplete_chain i).2.2.1 h
  have hL := isFiniteLocallyFree_of_isInvertibleModule L.obj
  have hM := isFiniteLocallyFree_of_isInvertibleModule M.obj
  obtain ⟨e⟩ := nonempty_iso_of_bijective_map _ (hff L M hL hM) (hff M L hM hL) (hff L L hL hL).1
    (hff M M hM hM).1 E
  have e' : classModule c ≅ classModule d :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg (fun f : L ⟶ L ↦ f.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f : M ⟶ M ↦ f.hom) e.inv_hom_id }
  rw [← Stacks.Picard.classOf_picardRepresentative _ c,
    ← Stacks.Picard.classOf_picardRepresentative _ d]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e'⟩

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A)

/-- **XII.4.6 b)**, under a weaker hypothesis: let `A` be a noetherian local ring and `J` a proper
ideal, with `A` `J`-adically complete and `depth A/Jⁿ⁺¹ ≥ 3` for all `n`. Then `Pic(U) → Pic(U₀)` is
injective. -/
theorem injective_schemePullbackClass_puncturedι (hJ : J ≠ ⊤) [IsAdicComplete J A]
    (hdepth : ∀ n : ℕ, 3 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1))) :
    Function.Injective (schemePullbackClass (puncturedι A J)) := by
  have : IsNoetherian (Stacks.puncturedSpectrum A).toScheme :=
    AlgebraicGeometry.isNoetherian_opens_spec A _
  have h2 (n : ℕ) : 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)) :=
    le_trans (by norm_num) (hdepth n)
  exact injective_schemePullbackClass_of_sectionsComplete _
    (sectionsCompleteFiniteLocallyFree_puncturedι A J hJ h2) fun n ↦
      liftsIso_of_layerCohomologyVanishes n
        (layerCohomologyVanishes_puncturedι A J n hJ (h2 n) (hdepth (n + 1)))

/-- **XII.4.6 b)**: let `A` be a noetherian local ring and `J` a proper ideal, with `A` `J`-adically
complete and normally flat along `J`, and `depth A/J ≥ 3`. Then `Pic(U) → Pic(U₀)` is injective,
where `U` is the punctured spectrum of `A` and `U₀ = V(J) ∩ U`. As stated in SGA; "`gr_J(A)` free
over `A/J`" is `IsNormallyFlat`, the same for these finite modules over a local ring. -/
theorem injective_schemePullbackClass_puncturedι_of_isNormallyFlat [Nontrivial (A ⧸ J)]
    [IsAdicComplete J A] (hflat : IsNormallyFlat A J)
    (hdepth : 3 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J)) :
    Function.Injective (schemePullbackClass (puncturedι A J)) := by
  rw [depth_quotient_eq] at hdepth
  exact injective_schemePullbackClass_puncturedι A J
    (Ideal.Quotient.nontrivial_iff.mp inferInstance)
    fun n ↦ hdepth.trans (depth_le_depth_quotient_pow A J hflat n)

/-- **XII.4.7, parafactorial case, `A` complete**. -/
theorem isParafactorial_of_isParafactorial_quotient_of_isAdicComplete [Nontrivial (A ⧸ J)]
    [IsAdicComplete J A] (hA : 2 ≤ Module.depth A (maximalIdeal A) A)
    (hdepth : ∀ n : ℕ, 3 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)))
    (hB : IsParafactorial (A ⧸ J)) : IsParafactorial A := by
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have h0 : Subsingleton
      (specQuotient A J ⁻¹ᵁ Stacks.puncturedSpectrum A).toScheme.picardGroup :=
    subsingleton_picardGroup_of_eq (specQuotient_preimage_puncturedSpectrum A J).symm
      hB.subsingleton_picardGroup
  exact isParafactorial_of_depth A hA
    (injective_schemePullbackClass_puncturedι A J hJ hdepth).subsingleton

/-- **XII.4.7, parafactorial case**, under a weaker hypothesis: let `A` be a noetherian local ring
of depth `≥ 2` and `J` a proper ideal with `depth A/Jⁿ⁺¹ ≥ 3` for all `n`. If `A/J` is
parafactorial, so is `A`. -/
theorem isParafactorial_of_forall_le_depth [Nontrivial (A ⧸ J)]
    (hA : 2 ≤ Module.depth A (maximalIdeal A) A)
    (hdepth : ∀ n : ℕ, 3 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)))
    (hB : IsParafactorial (A ⧸ J)) : IsParafactorial A := by
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hle : J ≤ maximalIdeal A := le_maximalIdeal hJ
  have hfg : J.FG := IsNoetherian.noetherian J
  let B := AdicCompletion J A
  have hloc : IsLocalRing B :=
    Stacks.AdicCompletionDimension.isLocalRing_adicCompletion_of_le_maximalIdeal J hle
  have hff : Module.FaithfullyFlat A B := AdicCompletion.faithfullyFlat_of_le_ringJacobson J
    (hle.trans (IsLocalRing.ringJacobson_eq_maximalIdeal (R := A)).ge)
  have hBnoeth : IsNoetherianRing B := Stacks.AdicCompletion.NoetherianRing.solution J
  set J' : Ideal B := J.map (algebraMap A B) with hJ'
  have hcomplete : IsAdicComplete J' B := AdicCompletion.isAdicComplete_self J hfg
  have hnt (n : ℕ) : Nontrivial (B ⧸ J' ^ (n + 1)) := by
    have : Nontrivial (A ⧸ J ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hJ <|
      eq_top_iff.mpr (h.ge.trans (Ideal.pow_le_self n.succ_ne_zero))
    exact (quotientEquivAdicCompletion (A := A) (J := J) (n + 1)).injective.nontrivial
  have hdepthB (n : ℕ) : 3 ≤ Module.depth B (maximalIdeal B) (B ⧸ J' ^ (n + 1)) := by
    have hnt' : Nontrivial (AdicCompletion J A ⧸
      (J.map (algebraMap A (AdicCompletion J A))) ^ (n + 1)) := hnt n
    have h := depth_eq_of_surjective (A := A) _ (quotient_adicCompletion (J := J) (n + 1)).1 _
      (quotient_adicCompletion (n + 1)).2
    exact (hdepth n).trans_eq (h.symm.trans (depth_quotient_eq B (J' ^ (n + 1))))
  -- `B/J' ≅ A/J` is parafactorial
  have hnt1 : Nontrivial (B ⧸ J') := by
    have := hnt 0
    rwa [zero_add, pow_one] at this
  let e1 : (A ⧸ J) ≃+* B ⧸ J' :=
    (Ideal.quotEquivOfEq (by rw [pow_one])).trans
      ((quotientEquivAdicCompletion (A := A) (J := J) 1).trans
        (Ideal.quotEquivOfEq (by rw [pow_one])))
  -- `𝔪_B` is the only prime above `𝔪_A`
  have hmax : maximalIdeal B = (maximalIdeal A).map (algebraMap A B) := by
    have := AdicCompletion.isMaximal_map_of_le J (maximalIdeal A) hle hfg
    exact (IsLocalRing.eq_maximalIdeal this).symm
  have hlocal : IsLocalHom (algebraMap A B) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 3 1).mp hmax.ge
  have hflat : Module.Flat A B := hff.toFlat
  have hfib (q : Ideal B) (hq : q.IsPrime) (h : q.comap (algebraMap A B) = maximalIdeal A) :
      q = maximalIdeal B := by
    refine le_antisymm (le_maximalIdeal hq.ne_top) ?_
    rw [hmax, Ideal.map_le_iff_le_comap]
    exact h.ge
  have hB2 : 2 ≤ Module.depth B (maximalIdeal B) B := by
    rw [depth_eq_of_flat_of_forall_comap_eq hfib]
    exact hA
  have hparaB : IsParafactorial B :=
    isParafactorial_of_isParafactorial_quotient_of_isAdicComplete B J' hB2 hdepthB
      (hB.of_ringEquiv e1)
  exact hparaB.of_flat hfib

/-- **XII.4.7, parafactorial case**: let `A` be a noetherian local ring and `J` a proper ideal such
that `A₀ = A/J` has depth `≥ 3` and `A` is normally flat along `J`. If `A₀` is parafactorial, so is
`A`. As stated in SGA; "`gr_J(A)` free over `A₀`" is `IsNormallyFlat` (the same for these finite
modules over the local ring `A₀`). -/
theorem isParafactorial_of_isNormallyFlat [Nontrivial (A ⧸ J)] (hflat : IsNormallyFlat A J)
    (hdepth : 3 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J))
    (hB : IsParafactorial (A ⧸ J)) : IsParafactorial A := by
  rw [depth_quotient_eq] at hdepth
  exact isParafactorial_of_forall_le_depth A J
    (two_le_depth_of_isNormallyFlat A J hflat (le_trans (by norm_num) hdepth))
    (fun n ↦ hdepth.trans (depth_le_depth_quotient_pow A J hflat n)) hB

/-- **XII.4.7**: let `A` be a noetherian local ring, `J` a proper ideal and `A₀ = A/J`, with
`depth A₀ ≥ 3` and `gr_J(A)` free over `A₀` (here: normally flat, the same for these finite modules
over the local ring `A₀`). If `A₀` is pure, so is `A`; if `A₀` is parafactorial, so is `A`. As
stated in SGA. -/
theorem purityAscentStatement : PurityAscentStatement.{u} := fun A _ _ _ J _ hdepth hflat ↦
  ⟨isPure_of_isNormallyFlat A J hflat (le_trans (by norm_num) hdepth),
    isParafactorial_of_isNormallyFlat A J hflat hdepth⟩

/-- **XII.4.8**: let `f : X → Y` be a flat morphism of locally noetherian schemes, `x ∈ X` and
`y = f(x)`. If the local ring `𝒪_{X_y,x}` of the fibre is pure (resp. parafactorial) of depth `≥ 3`,
so is `𝒪_{X,x}`. As stated in SGA; the local ring of the fibre is written `𝒪_{X,x}/𝔪_y 𝒪_{X,x}`, to
which it is isomorphic. -/
theorem flatPurityAscentStatement : FlatPurityAscentStatement.{u} := by
  intro X Y _ _ f _ x I _ hdepth
  refine ⟨isPure_stalk_of_flat f x (le_trans (by norm_num) hdepth), fun hB ↦ ?_⟩
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  exact isParafactorial_of_isNormallyFlat (X.presheaf.stalk x)
    ((maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)
    (isNormallyFlat_map_maximalIdeal (R := Y.presheaf.stalk (f x))) hdepth hB

end SGA.SGA2.ExposeXII
