/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TameTorsorsNear

/-!
# SGA 1, Exposé XIII, §2: tameness near a point

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, and `U = X - Y`.

* `isTameNear_of_isTamelyRamifiedSheaf`: a tame sheaf on `U` is tame on the complement `Ū` of the divisor in each strict
  localization of `X`.
* `IsTameNear.of_baseChange`: tameness on `Ū` passes to `Ū'`, after a change of base.
* `IsPrimeToResidueChars`: the condition of XIII 2.3 b) on a sheaf of groups. It passes from `U` to `Ū`, and to `Ū'` after a change
  of base `S' ⟶ S` (`IsPrimeToResidueChars.of_flat`, `flat_changeOfBaseFibreMap`).
* `isTameNear_torsor`: under this condition, every torsor is tame near each point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etalePullbackTorsor etaleYoneda)
open scoped TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- The isomorphism of inverse images along equal composites. -/
noncomputable def etalePullbackSquareIso {T T' Z Z' : Scheme.{u}} {a : T' ⟶ T} {b : T ⟶ Z} {a' : T' ⟶ Z'} {b' : Z' ⟶ Z}
    (w : a ≫ b = a' ≫ b') (A : Sheaf Z.smallEtaleTopology (Type u)) :
    (etalePullback a).obj ((etalePullback b).obj A) ≅ (etalePullback a').obj ((etalePullback b').obj A) :=
  (Scheme.etalePullbackComp a b).app A ≪≫ eqToIso (by rw [w]) ≪≫ ((Scheme.etalePullbackComp a' b').app A).symm

section Near

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- A sheaf on `U` which is tamely ramified along `Y` is tame near every geometric point of a chart of `X`. -/
theorem isTameNear_of_isTamelyRamifiedSheaf (hY : IsNormalCrossingsSupport p Y)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F)
    (hFt : IsTamelyRamifiedSheaf p Y U F) {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type} {f : ι → Γ(W, ⊤)}
    (hYe : e ⁻¹' Y = ⋃ i, W.zeroLocus {f i}) {U₁ : Scheme.{u}} {i : U₁ ⟶ W} [IsOpenImmersion i]
    (hi : Set.range i = (⨅ j, W.basicOpen (f j) : W.Opens)) (c : U₁ ⟶ U) (hc : c ≫ U.ι = i ≫ e) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W) : IsTameNear ξ (e ≫ p) hi ((etalePullback c).obj F) := by
  obtain ⟨V, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hF
  let c' := complementToOpen ξ hi ≫ c
  have hc' : c' ≫ U.ι = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ e := by
    rw [Category.assoc, hc, ← Category.assoc, complementToOpen_comp, Category.assoc]
  let V' := (Scheme.Etale.pullback c').obj (fEtToEtale V)
  let eV' : (etaleYoneda _).obj V' ≅ (etalePullback (complementToOpen ξ hi)).obj ((etalePullback c).obj F) :=
    (Scheme.etalePullbackYonedaIso c' (fEtToEtale V)).symm ≪≫ (etalePullback c').mapIso eV ≪≫
      ((Scheme.etalePullbackComp (complementToOpen ξ hi) c).app F).symm
  intro Ω' _ _ s
  have hp : (ξ.fromSpecStrictLocalization ≫ e) ≫ p = ξ.fromSpecStrictLocalization ≫ e ≫ p := Category.assoc _ _ _
  have h₁ : IsTamelyRamifiedSheafAt ((ξ.fromSpecStrictLocalization ≫ e) ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, W.zeroLocus {f j}) (complementOpens ξ f) ((etaleYoneda _).obj V') Ω' s := by
    refine IsTamelyRamifiedSheafAt.of_weaklyEtale p (ξ.fromSpecStrictLocalization ≫ e) (Y := Y) (U := U) ?_ c' hc'
      (fEtToEtale V) V' (IsPullback.of_hasPullback V.hom c') (fun y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω' s y hy.1 hy.2)
      ((hFt Ω' s).of_iso eV.symm)
    rw [← hYe]
    rfl
  have h₂ : IsTamelyRamifiedSheafAt (ξ.fromSpecStrictLocalization ≫ e ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, W.zeroLocus {f j}) (complementOpens ξ f) ((etaleYoneda _).obj V') Ω' s := by
    rw [← hp]
    exact h₁
  exact h₂.of_iso eV'

end Near

section BaseChange

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (g : X' ⟶ X)
  (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {p : X ⟶ S} {p' : X' ⟶ S'}
  (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {U U' : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {i' : U' ⟶ X'} [IsOpenImmersion i'] (hi' : Set.range i' = (⨅ j, X'.basicOpen (pullbackFunctions g f j) : X'.Opens))
  {h : U' ⟶ U} (w : h ≫ i = i' ≫ g)

include hf hf' hξ w in
/-- XIII 2.1.5, near a point: the inverse image on `U'` of a sheaf which is tame near `g(ξ')` is tame near `ξ'`. -/
theorem IsTameNear.of_baseChange {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameNear (ξ' ≫ g) p hi A) : IsTameNear ξ' p' hi' ((etalePullback h).obj A) := by
  let q := complementToOpen (ξ' ≫ g) hi
  let r := complementMap g ξ' f
  obtain ⟨V, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (hA.etalePullback q)
  have hV : IsTameOnComplement (ξ' ≫ g) p V := (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering eV).mp hAt
  have hV' := isTameOnComplement_pullback g ξ' hf hf' hξ V hV
  let e₁ : (etaleYoneda _).obj (fEtToEtale ((FEt.pullback r).obj V)) ≅ (etalePullback r).obj ((etalePullback q).obj A) :=
    (Scheme.etalePullbackYonedaIso r (fEtToEtale V)).symm ≪≫ (etalePullback r).mapIso eV
  have hrq : r ≫ q = complementToOpen ξ' hi' ≫ h := complementMap_comp_complementToOpen g ξ' hi hi' w
  exact (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering (e₁ ≪≫ etalePullbackSquareIso hrq A)).mpr hV'

end BaseChange

section Prime

variable {X X' S S' : Scheme.{u}} {p : X ⟶ S} {p' : X' ⟶ S'} {Y : Set X} {U : X.Opens} {Y' : Set X'} {U' : X'.Opens}

/-- XIII 2.3 b): a sheaf is prime to the residue characteristics if, at each maximal point `y` of a geometric fibre `Y_s̄`, the
algebra that represents it over the field of fractions of `𝒪_{X_s̄,y}` has rank prime to the characteristic of `s̄`. -/
def IsPrimeToResidueChars (p : X ⟶ S) (Y : Set X) (U : X.Opens) (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
    IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
    ∀ (K : Type u) [Field K] [Algebra ((pullback p s).presheaf.stalk y) K]
      [IsFractionRing ((pullback p s).presheaf.stalk y) K] (κ : Spec (.of K) ⟶ U),
      κ ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap ((pullback p s).presheaf.stalk y) K)) ≫
        (pullback p s).fromSpecStalk y ≫ pullback.fst p s →
      ∀ (L : Type u) [CommRing L] [Algebra K L] [Algebra.Etale K L],
        Nonempty (((etalePullback κ).obj F).obj ≅ yoneda.obj (etaleSpec K L)) → ¬ ringChar Ω ∣ Module.finrank K L

lemma IsPrimeToResidueChars.of_iso {F F' : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (e : F ≅ F')
    (h : IsPrimeToResidueChars p Y U F) : IsPrimeToResidueChars p Y U F' := by
  intro Ω _ _ s y hy K _ _ _ κ hκ L _ _ _ ⟨i⟩
  exact h Ω s y hy K κ hκ L ⟨(sheafToPresheaf _ _).mapIso ((etalePullback κ).mapIso e) ≪≫ i⟩

/-- The map between the geometric fibres of `X' ⟶ S'` and `X ⟶ S`. -/
noncomputable def changeOfBaseFibreMap (g : X' ⟶ X) (t : S' ⟶ S) (w : g ≫ p = p' ≫ t) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S') :
    pullback p' s ⟶ pullback p (s ≫ t) :=
  pullback.lift (pullback.fst p' s ≫ g) (pullback.snd p' s) (by
    rw [Category.assoc, w, pullback.condition_assoc])

/-- The map between the geometric fibres is flat if `X'` is weakly étale over a change of base of `X`. -/
lemma flat_changeOfBaseFibreMap {X₁ : Scheme.{u}} {g₁ : X₁ ⟶ X} {p₁ : X₁ ⟶ S'} {t : S' ⟶ S} (hsq : IsPullback g₁ p₁ p t) (e : X' ⟶ X₁)
    [WeaklyEtale e] (w : (e ≫ g₁) ≫ p = (e ≫ p₁) ≫ t) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S') :
    Flat (changeOfBaseFibreMap (p' := e ≫ p₁) (e ≫ g₁) t w s) := by
  let Z := pullback p (s ≫ t)
  let Z' := pullback (e ≫ p₁) s
  let a : Z ⟶ X₁ := hsq.lift (pullback.fst p (s ≫ t)) (pullback.snd p (s ≫ t) ≫ s) (by
    rw [pullback.condition, Category.assoc])
  have ha₁ : a ≫ g₁ = pullback.fst p (s ≫ t) := hsq.lift_fst _ _ _
  have ha₂ : a ≫ p₁ = pullback.snd p (s ≫ t) ≫ s := hsq.lift_snd _ _ _
  have h₁ : IsPullback a (pullback.snd p (s ≫ t)) p₁ s := by
    refine IsPullback.of_right (h₁₂ := g₁) (h₂₂ := t) (v₁₃ := p) ?_ ha₂ hsq
    rw [ha₁]
    exact IsPullback.of_hasPullback p (s ≫ t)
  let m := changeOfBaseFibreMap (p' := e ≫ p₁) (e ≫ g₁) t w s
  have hm₁ : m ≫ a = pullback.fst (e ≫ p₁) s ≫ e := by
    apply hsq.hom_ext
    · rw [Category.assoc, ha₁, Category.assoc]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, ha₂, Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ s) (pullback.lift_snd _ _ _)
  have hm₂ : m ≫ pullback.snd p (s ≫ t) = pullback.snd (e ≫ p₁) s := pullback.lift_snd _ _ _
  have h₂ : IsPullback m (pullback.fst (e ≫ p₁) s) a e := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p (s ≫ t)) (h₂₂ := p₁) (v₁₃ := s) ?_ hm₁ h₁.flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (e ≫ p₁) s).flip
  exact MorphismProperty.of_isPullback (P := @Flat) h₂.flip inferInstance

/-- Let `D ⟶ D'` be a flat local homomorphism, with `D` a domain. The field of fractions of `D'` is an extension of that of `D`. -/
lemma exists_fractionField_hom {D D' : CommRingCat.{u}} [IsLocalRing D] [IsLocalRing D'] (ψ : D ⟶ D') [IsLocalHom ψ.hom]
    (hfl : ψ.hom.Flat) (K K' : Type u) [Field K] [Algebra D K] [IsFractionRing D K] [Field K'] [Algebra D' K']
    [IsFractionRing D' K'] :
    ∃ a : CommRingCat.of K ⟶ .of K', CommRingCat.ofHom (algebraMap D K) ≫ a = ψ ≫ CommRingCat.ofHom (algebraMap D' K') := by
  have : IsDomain D := (IsFractionRing.injective D K).isDomain (algebraMap D K)
  let _ : Algebra D D' := ψ.hom.toAlgebra
  have hloc : IsLocalHom (algebraMap D D') := inferInstanceAs (IsLocalHom ψ.hom)
  have hf : Module.Flat D D' := hfl
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  exact ⟨CommRingCat.ofHom (IsFractionRing.lift (K := K) hinj),
    CommRingCat.hom_ext (RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap hinj x)⟩

/-- Let `m : Z' ⟶ Z` be flat over `g : X' ⟶ X`. The field of fractions at a point `y'` of `Z'` is an extension of that at its
image. -/
theorem exists_generic_comp {Z Z' : Scheme.{u}} {π : Z ⟶ X} {π' : Z' ⟶ X'} {g : X' ⟶ X} (m : Z' ⟶ Z) [Flat m]
    (hm : m ≫ π = π' ≫ g) (c : (U' : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U'.ι ≫ g) {y' : Z'} (K : Type u) [Field K]
    [Algebra (Z.presheaf.stalk (m y')) K] [IsFractionRing (Z.presheaf.stalk (m y')) K] (K' : Type u) [Field K']
    [Algebra (Z'.presheaf.stalk y') K'] [IsFractionRing (Z'.presheaf.stalk y') K'] (κ' : Spec (.of K') ⟶ U')
    (hκ' : κ' ≫ U'.ι = Spec.map (CommRingCat.ofHom (algebraMap (Z'.presheaf.stalk y') K')) ≫ Z'.fromSpecStalk y' ≫ π') :
    ∃ (κ : Spec (.of K) ⟶ (U : Scheme.{u})) (a : CommRingCat.of K ⟶ .of K'),
      κ ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk (m y')) K)) ≫ Z.fromSpecStalk (m y') ≫ π ∧
        Spec.map a ≫ κ = κ' ≫ c := by
  obtain ⟨a, ha⟩ := exists_fractionField_hom (m.stalkMap y') (Flat.stalkMap m y') K K'
  let j : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk (m y')) K)) ≫ Z.fromSpecStalk (m y') ≫ π
  have haj : Spec.map a ≫ j = (κ' ≫ c) ≫ U.ι := by
    have h₁ : Spec.map a ≫ Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk (m y')) K)) =
        Spec.map (CommRingCat.ofHom (algebraMap (Z'.presheaf.stalk y') K')) ≫ Spec.map (m.stalkMap y') := by
      rw [← Spec.map_comp, ← Spec.map_comp, ha]
    have h₂ : Spec.map (m.stalkMap y') ≫ Z.fromSpecStalk (m y') = Z'.fromSpecStalk y' ≫ m :=
      Scheme.SpecMap_stalkMap_fromSpecStalk _
    rw [Category.assoc, hc, reassoc_of% hκ', ← hm, ← reassoc_of% h₂, ← reassoc_of% h₁]
  have hrange : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x = Spec.map a (closedPoint K') := Subsingleton.elim _ _
    rw [hx]
    change (Spec.map a ≫ j) (closedPoint K') ∈ _
    rw [haj]
    exact ⟨(κ' ≫ c) (closedPoint K'), rfl⟩
  have hκ : IsOpenImmersion.lift U.ι j hrange ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  refine ⟨IsOpenImmersion.lift U.ι j hrange, a, hκ, ?_⟩
  rw [← cancel_mono U.ι, Category.assoc, hκ]
  exact haj

/-- Let `m : Z' ⟶ Z` be flat over `g : X' ⟶ X`. The image of a maximal point of the inverse image of `Y` is a maximal point of the
inverse image of `Y`. -/
lemma isMaximalPointOf_preimage_of_flat {Z Z' : Scheme.{u}} {π : Z ⟶ X} {π' : Z' ⟶ X'} {g : X' ⟶ X} (m : Z' ⟶ Z) [Flat m]
    (hm : m ≫ π = π' ≫ g) (hY' : Y' = g ⁻¹' Y) {y' : Z'} (hy' : IsMaximalPointOf (π' ⁻¹' Y') y') :
    IsMaximalPointOf (π ⁻¹' Y) (m y') := by
  have hmem (z' : Z') : m z' ∈ π ⁻¹' Y ↔ z' ∈ π' ⁻¹' Y' := by
    rw [hY', Set.mem_preimage, ← Scheme.Hom.comp_apply, hm]
    rfl
  refine ⟨(hmem y').mpr hy'.1, fun z hz hzy ↦ ?_⟩
  obtain ⟨z', hz', rfl⟩ := Flat.generalizingMap m hzy
  rw [hy'.2 z' ((hmem z').mp hz) hz']

/-- An extension of fields does not change the rank of the algebra that represents a sheaf. -/
lemma exists_etaleSpec_finrank_eq {K K' : Type u} [Field K] [Field K'] (a : CommRingCat.of K ⟶ .of K')
    {A : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    {A' : Sheaf (Spec (.of K')).smallEtaleTopology (Type u)} (hA' : A' ≅ (etalePullback (Spec.map a)).obj A)
    (L' : Type u) [CommRing L'] [Algebra K' L'] [Algebra.Etale K' L'] (i' : A'.obj ≅ yoneda.obj (etaleSpec K' L')) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L), Nonempty (A.obj ≅ yoneda.obj (etaleSpec K L)) ∧
      Module.finrank K L = Module.finrank K' L' := by
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso hA
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso V
  let eL : A ≅ (etaleYoneda _).obj (etaleSpec K L) := e.symm ≪≫ (etaleYoneda _).mapIso j
  refine ⟨L, inferInstance, inferInstance, inferInstance, ⟨(sheafToPresheaf _ _).mapIso eL⟩, ?_⟩
  let _ : Algebra K K' := a.hom.toAlgebra
  let e₁ : A' ≅ (etaleYoneda _).obj ((Scheme.Etale.pullback (Spec.map a)).obj (etaleSpec K L)) :=
    hA' ≪≫ (etalePullback (Spec.map a)).mapIso eL ≪≫ Scheme.etalePullbackYonedaIso _ _
  let i₁ : etaleSpec K' L' ≅ (Scheme.Etale.pullback (Spec.map a)).obj (etaleSpec K L) :=
    Yoneda.fullyFaithful.preimageIso (i'.symm ≪≫ (sheafToPresheaf _ _).mapIso e₁)
  have hsq := (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K K' L))
  let i₂ : etaleSpec K' (K' ⊗[K] L) ≅ (Scheme.Etale.pullback (Spec.map a)).obj (etaleSpec K L) :=
    MorphismProperty.Over.isoMk hsq.flip.isoPullback hsq.flip.isoPullback_hom_snd
  let i₃ : etaleSpec K' L' ≅ etaleSpec K' (K' ⊗[K] L) := i₁ ≪≫ i₂.symm
  obtain ⟨φ, hφ⟩ := (bijective_etaleSpecHom (K' ⊗[K] L) L').2 i₃.hom
  obtain ⟨ψ, hψ⟩ := (bijective_etaleSpecHom L' (K' ⊗[K] L)).2 i₃.inv
  have h₂ : φ.comp ψ = AlgHom.id K' L' := by
    apply (bijective_etaleSpecHom L' L').1
    rw [etaleSpecHom_comp, hφ, hψ, Iso.hom_inv_id]
    refine MorphismProperty.Over.Hom.ext ?_
    change 𝟙 _ = Spec.map (CommRingCat.ofHom (RingHom.id L'))
    exact (Spec.map_id _).symm
  have h₃ : ψ.comp φ = AlgHom.id K' (K' ⊗[K] L) := by
    apply (bijective_etaleSpecHom (K' ⊗[K] L) (K' ⊗[K] L)).1
    rw [etaleSpecHom_comp, hφ, hψ, Iso.inv_hom_id]
    refine MorphismProperty.Over.Hom.ext ?_
    change 𝟙 _ = Spec.map (CommRingCat.ofHom (RingHom.id (K' ⊗[K] L)))
    exact (Spec.map_id _).symm
  let ε : (K' ⊗[K] L) ≃ₐ[K'] L' := AlgEquiv.ofAlgHom φ ψ h₂ h₃
  rw [← ε.toLinearEquiv.finrank_eq, Module.finrank_baseChange]

/-- XIII 2.3 b): the condition on the ranks passes to the inverse image of `U` along a map `X' ⟶ X` over `S' ⟶ S` that is flat on
geometric fibres. -/
theorem IsPrimeToResidueChars.of_flat
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y → IsDomain ((pullback p s).presheaf.stalk y))
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F)
    (hprime : IsPrimeToResidueChars p Y U F) {g : X' ⟶ X} {t : S' ⟶ S} (w : g ≫ p = p' ≫ t)
    (hflat : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S'), Flat (changeOfBaseFibreMap g t w s)) (hY' : Y' = g ⁻¹' Y)
    (c : (U' : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U'.ι ≫ g) : IsPrimeToResidueChars p' Y' U' ((etalePullback c).obj F) := by
  intro Ω _ _ s y' hy' K' _ _ _ κ' hκ' L' _ _ _ ⟨i'⟩
  have := hflat Ω s
  let m := changeOfBaseFibreMap g t w s
  have hm : m ≫ pullback.fst p (s ≫ t) = pullback.fst p' s ≫ g := pullback.lift_fst _ _ _
  have hmax := isMaximalPointOf_preimage_of_flat m hm hY' hy'
  have hdom := hdvr Ω (s ≫ t) (m y') hmax
  obtain ⟨κ, a, hκ, ha⟩ := exists_generic_comp m hm c hc (FractionRing ((pullback p (s ≫ t)).presheaf.stalk (m y'))) K' κ' hκ'
  obtain ⟨L, _, _, _, hL, hLL'⟩ := exists_etaleSpec_finrank_eq a (hF.etalePullback κ) (etalePullbackSquareIso ha.symm F) L' i'
  rw [← hLL']
  exact hprime Ω (s ≫ t) (m y') hmax _ κ hκ L hL

end Prime

section Torsor

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) {U : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i]
  (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))

include hf in
lemma isNormalCrossingsSupport_iUnion_zeroLocus : IsNormalCrossingsSupport p (⋃ i, X.zeroLocus {f i}) :=
  ⟨PUnit, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ inferInstance,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨PUnit.unit, x, rfl⟩, fun _ ↦
    ⟨ι, inferInstance, f, by rwa [Category.id_comp], by simp⟩⟩

include hf in
/-- The local rings at the maximal points of the divisor in a strict localization are discrete valuation rings. -/
lemma exists_isDiscreteValuationRing_strictLocalization (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s : Spec (.of Ω') ⟶ S)
    (y : ↥(pullback (ξ.fromSpecStrictLocalization ≫ p) s))
    (hy : IsMaximalPointOf ((pullback.fst (ξ.fromSpecStrictLocalization ≫ p) s) ⁻¹'
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})) y) :
    ∃ _ : IsDomain ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk y),
      IsDiscreteValuationRing ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk y) :=
  exists_isDiscreteValuationRing_of_weaklyEtale (p := p) ξ.fromSpecStrictLocalization
    (fun y hy ↦ normalCrossingsLocalRingStatement p _ (isNormalCrossingsSupport_iUnion_zeroLocus hf) Ω' s y hy.1 hy.2) y hy

include hf in
/-- XIII 2.3 b), near a point: if the group `F` is tame and prime to the residue characteristics near `ξ`, every torsor under `F` is
tame near `ξ`. -/
theorem isTameNear_torsor {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
    (htame : IsTameNear ξ p hi (groupSheaf hF))
    (hprime : IsPrimeToResidueChars (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})
      (complementOpens ξ f) ((etalePullback (complementToOpen ξ hi)).obj (groupSheaf hF)))
    (P : Torsor U.smallEtaleTopology F) : IsTameNear ξ p hi P.toSheaf :=
  isTamelyRamifiedSheaf_of_torsor (Scheme.isSheaf_etalePullbackGroup (complementToOpen ξ hi) hF)
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization ξ hf Ω' s y hy) htame hprime
    (etalePullbackTorsor (complementToOpen ξ hi) hF P)

end Torsor

end SGA.SGA1.ExposeXIII
