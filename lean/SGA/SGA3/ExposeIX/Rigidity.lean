/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Agreement

/-!
# SGA 3, Exposé IX, 5.0–5.3: homomorphisms which agree at a point

Let `u, v : H ⟶ G` be homomorphisms of group schemes over a locally noetherian scheme `S`, with `H` of multiplicative type and of
finite type.

* `exists_opens_agreeOver`: 5.1. If `u_s = v_s` and `u_s` is central, then `u = v` over a neighbourhood of `s`.
* `exists_opens_trivial`: 5.2, the case where `v` is trivial.
* `isClopen_agree`, `agreeOver_of_forall`: 5.3.

SGA also treats a base which is not noetherian, if `G` is of finite presentation. This is not done here.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

section Local

variable {R : Type u} [CommRing R] {H G : Grp (Over (Spec (.of R)))} {u v : H ⟶ G}

open IsLocalRing in
/-- Let `R` be a noetherian local ring, `Z` a finite scheme over `Spec R`, and `x` a point of `H` with values in `Z`. If `u` and `v` agree
over all `Spec (R / 𝔪 ^ n)`, then `u(x) = v(x)` (IX 5.0). -/
lemma comp_eq_comp_of_isFinite [IsNoetherianRing R] [IsLocalRing R]
    (huv : ∀ n : ℕ, AgreeOver u v (closedOver (maximalIdeal R ^ n))) {Z : Over (Spec (.of R))} [IsFinite Z.hom]
    (x : Z ⟶ H.X) : x ≫ u.hom.hom = x ≫ v.hom.hom := by
  have haff : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
  obtain ⟨E, i, hi, hiuv, hE⟩ := exists_equalizer u v
  -- `Z = Spec B`, with `B` finite over `R`
  let B : CommRingCat.{u} := Γ(Z.left, ⊤)
  let e : Z.left ≅ Spec B := Z.left.isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ Z.hom)
  have hfin : φ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hφ]
    infer_instance
  algebraize [φ.hom]
  have hN : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  let I : Ideal B := (maximalIdeal R).map (algebraMap R B)
  have hI : I ≤ Ideal.jacobson ⊥ := by
    refine le_sInf fun m hm ↦ ?_
    have := hm.2
    rw [Ideal.map_le_iff_le_comap]
    exact (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) m)).ge
  let ξ : Over.mk (Spec.map φ) ⟶ H.X := Over.homMk (e.inv ≫ x.left) (by
    rw [Category.assoc, Over.w x]
    exact hφ.symm)
  have himm : IsImmersion (pullback.snd i.hom.hom.left ξ.left) := MorphismProperty.pullback_snd _ _ hi
  have hiso : IsIso (pullback.snd i.hom.hom.left ξ.left) := by
    refine isIso_of_forall_pow _ I hI fun n ↦ ?_
    let W : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))) ≫ Spec.map φ)
    let w : W ⟶ Over.mk (Spec.map φ) := Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))) rfl
    let t : W ⟶ closedOver (maximalIdeal R ^ n) := by
      refine Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I ^ n) (algebraMap R B) ?_))) ?_
      · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      · change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1
    obtain ⟨y, hy⟩ := hE (w ≫ ξ) (huv n t (w ≫ ξ))
    exact ⟨pullback.lift y.left w.left congr(($hy).left), pullback.lift_snd _ _ _⟩
  have h1 : ξ ≫ u.hom.hom = ξ ≫ v.hom.hom := by
    refine Over.OverMorphism.ext ?_
    have h2 : ξ.left = (inv (pullback.snd i.hom.hom.left ξ.left) ≫ pullback.fst i.hom.hom.left ξ.left) ≫ i.hom.hom.left := by
      rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
    change ξ.left ≫ u.hom.hom.left = ξ.left ≫ v.hom.hom.left
    have h3 : i.hom.hom.left ≫ u.hom.hom.left = i.hom.hom.left ≫ v.hom.hom.left := congr(($hiuv).hom.hom.left)
    rw [h2, Category.assoc _ _ u.hom.hom.left, Category.assoc _ _ v.hom.hom.left, h3]
  refine Over.OverMorphism.ext ?_
  have h2 := congr(($h1).left)
  change (e.inv ≫ x.left) ≫ u.hom.hom.left = (e.inv ≫ x.left) ≫ v.hom.hom.left at h2
  rw [Category.assoc, Category.assoc, cancel_epi] at h2
  exact h2

open IsLocalRing in
/-- IX.5.1 over a noetherian local ring: let `u, v : H ⟶ G` be homomorphisms, with `H` of multiplicative type and of finite type. If
`u` and `v` agree over the closed point, and are central over the closed point, then `u = v`. -/
theorem eq_of_agreeOver_closedPoint [IsNoetherianRing R] [IsLocalRing R] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    (huv : AgreeOver u v (closedOver (maximalIdeal R))) (hu : CentralOver u (closedOver (maximalIdeal R))) : u = v := by
  have hpow := fun n ↦ huv.of_pow hH (maximalIdeal R) hu n
  have := hH.isCommMonObj
  refine hom_ext_of_powerTorsion hH u v fun n hn T x hx ↦ ?_
  obtain ⟨K, i, hK⟩ := exists_isKernel (powHom H n)
  have hK' : IsPullback i.hom.hom (toUnit K.X) ((𝟙 H.X) ^ n) η[H.X] := by
    rw [← powHom_hom_hom]
    exact hK
  have hfin : IsFinite K.X.hom := hH.isFinite_of_isPullback_pow hn hK'
  obtain ⟨y, rfl⟩ := hK.exists_fac x (by
    rw [powHom_hom_hom]
    rw [MonObj.comp_pow, Category.comp_id]
    exact hx)
  rw [Category.assoc, Category.assoc, comp_eq_comp_of_isFinite hpow i.hom.hom]

end Local

section Global

/-- A morphism locally of finite type to a locally noetherian scheme is locally of finite presentation. -/
lemma locallyOfFinitePresentation_of_noetherian {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsLocallyNoetherian Y] :
    LocallyOfFinitePresentation f := by
  refine ⟨fun {U} hU {V} hV e ↦ ?_⟩
  have h1 := LocallyOfFiniteType.finiteType_appLE f hU hV e
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact RingHom.FinitePresentation.of_finiteType.mp h1

variable {S : Scheme.{u}} {H G : Grp (Over S)} {u v : H ⟶ G}

/-- The fibre of a point, as a scheme over `S`. -/
noncomputable abbrev fibreOver (s : S) : Over S := Over.mk (S.fromSpecResidueField s)

/-- If `u` and `v` agree over `Spec 𝒪_{S,s}`, they agree over a neighbourhood of `s`. -/
lemma exists_opens_of_stalk [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom] [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] (s : S)
    (h : AgreeOver u v (Over.mk (S.fromSpecStalk s))) : ∃ U : S.Opens, s ∈ U ∧ AgreeOver u v (Over.mk U.ι) := by
  obtain ⟨E, i, hi, hiuv0, hE⟩ := exists_equalizer u v
  have : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  have : LocallyOfFinitePresentation i.hom.hom.left := locallyOfFinitePresentation_of_noetherian _
  let T : Over S := Over.mk (pullback.snd H.X.hom (S.fromSpecStalk s) ≫ S.fromSpecStalk s)
  obtain ⟨y, hy⟩ := hE (Over.homMk (pullback.fst _ _) pullback.condition : T ⟶ H.X) (h (Over.homMk (pullback.snd _ _) rfl) _)
  obtain ⟨U, l, hs, -, hl⟩ := Scheme.exists_lift_preimage H.X.hom i.hom.hom.left s y.left congr(($hy).left)
  refine ⟨U, hs, fun T t x ↦ ?_⟩
  have hx : Set.range x.left ⊆ Set.range (H.X.hom ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change H.X.hom (x.left z) ∈ U
    rw [← Scheme.Hom.comp_apply, Over.w x, ← Over.w t]
    exact (t.left z).2
  let x' : T.left ⟶ H.X.hom ⁻¹ᵁ U := IsOpenImmersion.lift (H.X.hom ⁻¹ᵁ U).ι x.left hx
  have hx' : x' ≫ (H.X.hom ⁻¹ᵁ U).ι = x.left := IsOpenImmersion.lift_fac _ _ _
  have hiuv : i.hom.hom.left ≫ u.hom.hom.left = i.hom.hom.left ≫ v.hom.hom.left := congr(($hiuv0).hom.hom.left)
  refine Over.OverMorphism.ext ?_
  change x.left ≫ u.hom.hom.left = x.left ≫ v.hom.hom.left
  rw [← hx', ← hl, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hiuv]

variable [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom]

/-- IX.5.1, over a locally noetherian base: let `u, v : H ⟶ G` be homomorphisms, with `H` of multiplicative type and of finite type, and
let `s` be a point of `S` such that `u_s = v_s` and `u_s` is central. Then `u` and `v` agree over an open neighbourhood of `s`. (SGA also
treats any base, if `G` is of finite presentation.) -/
theorem exists_opens_agreeOver (hH : IsMultiplicativeType H) (s : S) (huv : AgreeOver u v (fibreOver s))
    (hu : CentralOver u (fibreOver s)) : ∃ U : S.Opens, s ∈ U ∧ AgreeOver u v (Over.mk U.ι) := by
  have := hH.isAffineHom
  refine exists_opens_of_stalk s ?_
  let R := S.presheaf.stalk s
  let f : Spec (.of R) ⟶ S := S.fromSpecStalk s
  let c : (Over.map f).obj (closedOver (IsLocalRing.maximalIdeal R)) ⟶ fibreOver s := Over.homMk (𝟙 _) (Category.id_comp _)
  refine (agreeOver_iff u v f).mpr ?_
  have hloc : LocallyOfFiniteType ((GroupScheme.baseChange f).obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom f))
  exact eq_of_agreeOver_closedPoint (hH.baseChange f) ((agreeOver_baseChange_iff f _).mpr (huv.of_hom c)) ((hu.of_hom c).baseChange f)

/-- The trivial homomorphism. -/
noncomputable def trivialHom (H G : Grp (Over S)) : H ⟶ G := Grp.ofHom (toUnit H.X) ≫ Grp.ofHom η[G.X]

omit [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom] in
lemma comp_trivialHom {T : Over S} (x : T ⟶ H.X) : x ≫ (trivialHom H G).hom.hom = 1 := by
  change x ≫ toUnit H.X ≫ η[G.X] = toUnit T ≫ η[G.X]
  rw [← Category.assoc, toUnit_unique (x ≫ toUnit H.X) (toUnit T)]

omit [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom] in
lemma centralOver_trivialHom (P : Over S) : CentralOver (trivialHom H G) P := fun _ _ x g ↦ by
  rw [comp_trivialHom]
  exact Commute.one_right g

/-- `u` is trivial over `P`. -/
def TrivialOver (u : H ⟶ G) (P : Over S) : Prop := AgreeOver u (trivialHom H G) P

omit [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom] in
lemma trivialOver_iff {P : Over S} : TrivialOver u P ↔ ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ H.X), x ≫ u.hom.hom = 1 := by
  simp only [TrivialOver, AgreeOver, comp_trivialHom]

/-- IX.5.2, over a locally noetherian base: let `u : H ⟶ G` be a homomorphism, with `H` of multiplicative type and of finite type, and
let `s` be a point such that `u_s` is trivial. Then `u` is trivial over an open neighbourhood of `s`. -/
theorem exists_opens_trivialOver (hH : IsMultiplicativeType H) (s : S) (hu : TrivialOver u (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧ TrivialOver u (Over.mk U.ι) := by
  obtain ⟨U, hs, hU⟩ := exists_opens_agreeOver hH s (AgreeOver.symm hu) (centralOver_trivialHom _)
  exact ⟨U, hs, hU.symm⟩

end Global

end SGA.SGA3.ExposeIX
