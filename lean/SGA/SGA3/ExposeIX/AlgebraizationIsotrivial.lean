/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Formal.AdicRing
import SGA.SGA3.ExposeIX.Algebraization
import SGA.SGA3.ExposeIX.DiagonalizableActions
import SGA.SGA3.ExposeIX.RigiditySeparated
import SGA.SGA3.ExposeX.ClassificationPrincipal

/-!
# SGA 3, Exposé IX, 7.1 and 7.3

Let `R` be a noetherian ring, complete for the topology of an ideal `I`, `H` an isotrivial group of multiplicative type over `Spec R`, and
`G` an affine group scheme over `Spec R`.

* `exists_hom_of_formal`: 7.1. A compatible family of homomorphisms `H ⟶ G` over the schemes `Spec (R / I ^ n)` comes from a homomorphism
  over `Spec R`.
* `eq_of_agreeOver_pow`: 7.1. This homomorphism is unique.
* `exists_hom_lifting`: 7.3, existence. If `G` is smooth, every homomorphism over `Spec (R / I)` lifts to `Spec R`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme GroupPoints

namespace SGA.SGA3.ExposeIX

section Split

variable {R : Type u} [CommRing R] {I : Ideal R} {H G : Grp (Over (Spec (.of R)))} {M : Type u} [CommGroup M]

/-- A group isomorphic to `D(M)` is the spectrum of `R[M]`. -/
lemma IsSplitBy.exists_specGrp_iso (hH : IsSplitBy H M) : Nonempty (H ≅ specGrp R (MonoidAlgebra R M)) := by
  obtain ⟨e⟩ := hH
  exact ⟨e ≪≫ diagonalizableGroupSpecIso (M := M) R⟩

/-- IX.7.1 for `H` isomorphic to `D(M)`: a compatible family of homomorphisms over the `Spec (R / I ^ n)` comes from a homomorphism. -/
theorem exists_hom_of_formal_split [IsNoetherianRing R] [IsAdicComplete I R] [IsAffineHom G.X.hom] (hH : IsSplitBy H M)
    (φ : ∀ n, HomSections H G (closedOver (I ^ n))) (hφ : IsCompatibleFamily φ) :
    ∃ u : H ⟶ G, ∀ n ⦃T : Over (Spec (.of R))⦄ (t : T ⟶ closedOver (I ^ n)) (x : T ⟶ H.X), x ≫ u.hom.hom = (φ n).app t x := by
  obtain ⟨C, _, _, ⟨e'⟩⟩ := exists_specGrp_iso G
  obtain ⟨e⟩ := hH.exists_specGrp_iso
  let φ' (n : ℕ) : HomSections (specGrp R (MonoidAlgebra R M)) (specGrp R C) (closedOver (I ^ n)) :=
    HomSections.mk' (fun _ t x ↦ (φ n).app t (x ≫ e.inv.hom.hom) ≫ e'.hom.hom.hom)
      (fun _ t x y ↦ by rw [MonObj.mul_comp, HomSections.app_mul, MonObj.mul_comp])
      (fun _ _ t g x ↦ by rw [Category.assoc, HomSections.app_comp, Category.assoc])
  obtain ⟨u, hu⟩ := exists_hom_of_formal_spec φ' fun n ↦ HomSections.ext_app fun Z t x ↦ by
    change (φ (n + 1)).app (t ≫ closedStep I n) (x ≫ e.inv.hom.hom) ≫ e'.hom.hom.hom = (φ n).app t (x ≫ e.inv.hom.hom) ≫ e'.hom.hom.hom
    rw [← HomSections.res_app, hφ n]
  refine ⟨e.hom ≫ u ≫ e'.inv, fun n T t x ↦ ?_⟩
  have h1 := hu n t (x ≫ e.hom.hom.hom)
  change x ≫ e.hom.hom.hom ≫ u.hom.hom ≫ e'.inv.hom.hom = _
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  have he' : e'.hom.hom.hom ≫ e'.inv.hom.hom = 𝟙 _ := congr(($(e'.hom_inv_id)).hom.hom)
  have h2 : (φ' n).app t (x ≫ e.hom.hom.hom) = (φ n).app t x ≫ e'.hom.hom.hom := by
    change (φ n).app t ((x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom) ≫ e'.hom.hom.hom = _
    rw [Category.assoc, he, Category.comp_id]
  rw [← Category.assoc x, ← Category.assoc (x ≫ e.hom.hom.hom), h1, h2, Category.assoc, he', Category.comp_id]

/-- IX.7.1 for `H` isomorphic to `D(M)`: two homomorphisms which agree over all `Spec (R / I ^ n)` are equal. -/
theorem eq_of_agreeOver_pow_split [IsHausdorff I R] [IsAffineHom G.X.hom] (hH : IsSplitBy H M) {u v : H ⟶ G}
    (h : ∀ n, AgreeOver u v (closedOver (I ^ n))) : u = v := by
  obtain ⟨C, _, _, ⟨e'⟩⟩ := exists_specGrp_iso G
  obtain ⟨e⟩ := hH.exists_specGrp_iso
  have h1 : e.inv ≫ u ≫ e'.hom = e.inv ≫ v ≫ e'.hom := eq_of_agreeOver_pow_spec (I := I) fun n T t x ↦ by
    change x ≫ e.inv.hom.hom ≫ u.hom.hom ≫ e'.hom.hom.hom = x ≫ e.inv.hom.hom ≫ v.hom.hom ≫ e'.hom.hom.hom
    have := h n t (x ≫ e.inv.hom.hom)
    rw [← Category.assoc x, ← Category.assoc (x ≫ e.inv.hom.hom), this, Category.assoc, Category.assoc]
  rwa [cancel_epi, cancel_mono] at h1

end Split

section BaseChange

variable {R : Type u} [CommRing R] {I : Ideal R} {H G : Grp (Over (Spec (.of R)))} {M : Type u} [CommGroup M]
  {R' : Type u} [CommRing R'] [Algebra R R']

/-- The scheme `Spec R'`, as a scheme over `Spec R`. -/
noncomputable abbrev specOver (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] : Over (Spec (.of R)) := Over.mk (specBase R R')

/-- `Spec (R' / (I R') ^ n)` maps to `Spec (R / I ^ n)`. -/
noncomputable def closedDown (I : Ideal R) (n : ℕ) :
    (Over.map (specBase R R')).obj (closedOver ((I.map (algebraMap R R')) ^ n)) ⟶ closedOver (I ^ n) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.quotientMap ((I.map (algebraMap R R')) ^ n) (algebraMap R R') (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow])))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl)

/-- A scheme over `Spec R'` and over `Spec (R / I ^ n)` is a scheme over `Spec (R' / (I R') ^ n)`. -/
lemma nonempty_closedUp (n : ℕ) {Z : Over (Spec (.of R))} (a : Z ⟶ specOver R R') (t : Z ⟶ closedOver (I ^ n)) :
    Nonempty (overLeft a ⟶ closedOver ((I.map (algebraMap R R')) ^ n)) := by
  refine ⟨toClosed _ ?_⟩
  have h1 : (I.map (algebraMap R R')) ^ n ≤ RingHom.ker (Scheme.Hom.toRingHom (A := .of R') a.left) := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro r hr
    have e1 : a.left ≫ specBase R R' = t.left ≫ specBase R (R ⧸ I ^ n) := (Over.w a).trans (Over.w t).symm
    have e2 := congr(Scheme.Hom.toRingHom (A := .of R) $e1 r)
    rw [specBase, specBase, Scheme.Hom.toRingHom_comp_specMap, Scheme.Hom.toRingHom_comp_specMap] at e2
    refine e2.trans ?_
    change Scheme.Hom.toRingHom (A := .of (R ⧸ I ^ n)) t.left (Ideal.Quotient.mk (I ^ n) r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  exact h1

variable [IsAffineHom G.X.hom]

instance : IsAffineHom ((GroupScheme.baseChange (specBase R R')).obj G).X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom _))

/-- IX.7.1 over `Spec R'`, if `H` is diagonalizable over `Spec R'`: existence. -/
lemma exists_sections_of_formal [IsNoetherianRing R'] [IsAdicComplete (I.map (algebraMap R R')) R']
    (hH : IsSplitBy ((GroupScheme.baseChange (specBase R R')).obj H) M)
    (φ : ∀ n, HomSections H G (closedOver (I ^ n))) (hφ : IsCompatibleFamily φ) :
    ∃ u : HomSections H G (specOver R R'), ∀ n ⦃Z : Over (Spec (.of R))⦄ (a : Z ⟶ specOver R R') (t : Z ⟶ closedOver (I ^ n))
      (x : Z ⟶ H.X), u.app a x = (φ n).app t x := by
  let q := specBase R R'
  let φ' (n : ℕ) : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G)
      (closedOver ((I.map (algebraMap R R')) ^ n)) :=
    HomSections.mk' (H := (GroupScheme.baseChange q).obj H) (G := (GroupScheme.baseChange q).obj G)
      (fun Z t x ↦ (GroupScheme.pointsMulEquiv q G.X Z).symm ((φ n).app ((Over.map q).map t ≫ closedDown I n)
        (GroupScheme.pointsMulEquiv q H.X Z x)))
      (fun Z t x y ↦ by
        refine (congrArg (GroupScheme.pointsMulEquiv q G.X Z).symm ((congrArg _ (map_mul (GroupScheme.pointsMulEquiv q H.X Z) x y)).trans
          (HomSections.app_mul _ _ _ _))).trans ?_
        exact map_mul (GroupScheme.pointsMulEquiv q G.X Z).symm _ _)
      (fun Z Z' t h x ↦ by
        refine (GroupScheme.pointsMulEquiv q G.X Z').injective ?_
        refine (MulEquiv.apply_symm_apply _ _).trans ?_
        refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp q G.X h _).symm
        rw [MulEquiv.apply_symm_apply, ← HomSections.app_comp, ← Category.assoc, ← Functor.map_comp]
        exact congrArg _ (GroupScheme.pointsMulEquiv_comp q H.X h x))
  have hφ' : IsCompatibleFamily φ' := fun n ↦ HomSections.ext_app fun Z t x ↦ by
    refine congrArg (GroupScheme.pointsMulEquiv q G.X Z).symm ?_
    change (φ (n + 1)).app ((Over.map q).map (t ≫ closedStep _ n) ≫ closedDown I (n + 1)) (GroupScheme.pointsMulEquiv q H.X Z x) =
      (φ n).app ((Over.map q).map t ≫ closedDown I n) (GroupScheme.pointsMulEquiv q H.X Z x)
    have h1 : (Over.map q).map (t ≫ closedStep _ n) ≫ closedDown I (n + 1) =
      ((Over.map q).map t ≫ closedDown I n) ≫ closedStep I n := closedOver_hom_ext _ _
    rw [h1, ← HomSections.res_app, hφ n]
  obtain ⟨u, hu⟩ := exists_hom_of_formal_split (I := I.map (algebraMap R R')) hH φ' hφ'
  refine ⟨sectionsOfHom (T := specOver R R') u, fun n Z a t x ↦ ?_⟩
  obtain ⟨t'⟩ := nonempty_closedUp (I := I) n a t
  have h1 := hu n t' (leftPoints H a x)
  change (leftPoints G a).symm (leftPoints H a x ≫ u.hom.hom) = _
  refine (leftPoints G a).injective ?_
  refine (MulEquiv.apply_symm_apply (leftPoints G a) _).trans (h1.trans ?_)
  have h2 : GroupScheme.pointsMulEquiv q H.X (overLeft a) (leftPoints H a x) = (overLeftIso a).hom ≫ x := MulEquiv.apply_symm_apply _ _
  have h3 : (Over.map q).map t' ≫ closedDown I n = (overLeftIso a).hom ≫ t := closedOver_hom_ext _ _
  change (GroupScheme.pointsMulEquiv q G.X (overLeft a)).symm ((φ n).app ((Over.map q).map t' ≫ closedDown I n)
    (GroupScheme.pointsMulEquiv q H.X (overLeft a) (leftPoints H a x))) = _
  rw [h2, h3, HomSections.app_comp]
  rfl

/-- IX.7.1 over `Spec R'`, if `H` is diagonalizable over `Spec R'`: uniqueness. -/
lemma eq_of_formal [IsHausdorff (I.map (algebraMap R R')) R']
    (hH : IsSplitBy ((GroupScheme.baseChange (specBase R R')).obj H) M) {u v : HomSections H G (specOver R R')}
    (h : ∀ n ⦃Z : Over (Spec (.of R))⦄ (a : Z ⟶ specOver R R') (_ : Z ⟶ closedOver (I ^ n)) (x : Z ⟶ H.X), u.app a x = v.app a x) :
    u = v := by
  let q := specBase R R'
  have h1 : homOfSectionsOver u = homOfSectionsOver v := by
    refine eq_of_agreeOver_pow_split (R := R') (I := I.map (algebraMap R R')) (H := (GroupScheme.baseChange (specBase R R')).obj H)
      (G := (GroupScheme.baseChange (specBase R R')).obj G) hH fun n Z t x ↦ ?_
    refine (GroupScheme.pointsMulEquiv q G.X Z).injective ?_
    refine (comp_homOfSectionsOver u x).trans (Eq.trans ?_ (comp_homOfSectionsOver v x).symm)
    exact h n (mapHom Z) ((Over.map q).map t ≫ closedDown I n) _
  refine HomSections.ext_app fun Z a x ↦ ?_
  have h2 := congrArg (fun w : (GroupScheme.baseChange q).obj H ⟶ (GroupScheme.baseChange q).obj G ↦
    GroupScheme.pointsMulEquiv q G.X (overLeft a) (leftPoints H a x ≫ w.hom.hom)) h1
  have h3 := (comp_homOfSectionsOver u (leftPoints H a x)).symm.trans (h2.trans (comp_homOfSectionsOver v (leftPoints H a x)))
  have h4 : GroupScheme.pointsMulEquiv q H.X (overLeft a) (leftPoints H a x) = (overLeftIso a).hom ≫ x := MulEquiv.apply_symm_apply _ _
  have h5 : (mapHom (overLeft a) : (Over.map q).obj (overLeft a) ⟶ specOver R R') = (overLeftIso a).hom ≫ a :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  have h6 : u.app ((overLeftIso a).hom ≫ a) ((overLeftIso a).hom ≫ x) = v.app ((overLeftIso a).hom ≫ a) ((overLeftIso a).hom ≫ x) := by
    rw [← h4, ← h5]
    exact h3
  rw [HomSections.app_comp, HomSections.app_comp] at h6
  exact (cancel_epi _).mp h6

end BaseChange

section Isotrivial

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} [IsAdicComplete I R] {H G : Grp (Over (Spec (.of R)))}
  [IsAffineHom G.X.hom]

/-- A finite algebra over a complete noetherian ring is complete. -/
lemma isAdicComplete_map (I : Ideal R) [IsAdicComplete I R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] :
    IsAdicComplete (I.map (algebraMap R R')) R' :=
  (IsAdicComplete.map_algebraMap_iff ..).mpr (IsAdicComplete.of_finite (I := I) (M := R'))

omit [IsNoetherianRing R] in
/-- An isotrivial group over `Spec R` is diagonalizable over a finite étale and faithfully flat `R`-algebra. -/
lemma exists_finite_splitting (hH : IsIsotrivial H) : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (M : Type u) (_ : CommGroup M),
    Module.Finite R R' ∧ Etale (specBase R R') ∧ Surjective (specBase R R') ∧
      IsSplitBy ((GroupScheme.baseChange (specBase R R')).obj H) M := by
  obtain ⟨S', f, h1, h2, h3, M, _, hM⟩ := hH
  have : IsAffine S' := isAffine_of_isAffineHom f
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective (S'.isoSpec.inv ≫ f)
  let R' : Type u := Γ(S', ⊤)
  let : Algebra R R' := ρ.hom.toAlgebra
  have hρ' : specBase R R' = S'.isoSpec.inv ≫ f := hρ
  refine ⟨R', inferInstance, inferInstance, M, inferInstance, ?_, ?_, ?_, ?_⟩
  · have : IsFinite (Spec.map ρ) := by rw [hρ]; infer_instance
    exact (IsFinite.SpecMap_iff ρ).mp this
  · rw [hρ']; infer_instance
  · rw [hρ']; infer_instance
  · exact IsSplitBy.of_comp hM S'.isoSpec.inv hρ'.symm

/-- IX.7.1, uniqueness: let `R` be noetherian and complete for the topology of `I`, `H` isotrivial and `G` affine. Two homomorphisms `H ⟶ G`
which agree over all `Spec (R / I ^ n)` are equal. -/
theorem eq_of_agreeOver_pow (hH : IsIsotrivial H) {u v : H ⟶ G} (h : ∀ n, AgreeOver u v (closedOver (I ^ n))) : u = v := by
  obtain ⟨R', _, _, M, _, h1, h2, h3, hM⟩ := exists_finite_splitting hH
  have := isAdicComplete_map I R'
  have hagree : AgreeOver u v (specOver R R') := by
    have e := eq_of_agreeOver_pow_split (R := R') (I := I.map (algebraMap R R')) (H := (GroupScheme.baseChange (specBase R R')).obj H)
      (G := (GroupScheme.baseChange (specBase R R')).obj G) hM (u := (GroupScheme.baseChange (specBase R R')).map u)
      (v := (GroupScheme.baseChange (specBase R R')).map v)
      fun n ↦ (agreeOver_baseChange_iff (specBase R R') _).mpr ((h n).of_hom (closedDown I n))
    exact (agreeOver_iff u v (specBase R R')).mpr e
  let f : specOver R R' ⟶ Over.mk (𝟙 (Spec (.of R))) := Over.homMk (specBase R R') (Category.comp_id _)
  have hf1 : Flat f.left := inferInstanceAs (Flat (specBase R R'))
  have hf2 : Surjective f.left := h3
  have hf3 : QuasiCompact f.left := inferInstanceAs (QuasiCompact (Spec.map _))
  exact eq_of_agreeOver (𝟙 _) (Category.comp_id _) (hagree.of_fpqc f)

/-- IX.7.1, existence: let `R` be noetherian and complete for the topology of `I`, `H` isotrivial and `G` affine. A compatible family of
homomorphisms `H ⟶ G` over the schemes `Spec (R / I ^ n)` comes from a homomorphism over `Spec R`. (SGA's `S_n` is `Spec (R / I ^ (n + 1))`;
our family starts with the empty scheme.) -/
theorem exists_hom_of_formal (hH : IsIsotrivial H) (φ : ∀ n, HomSections H G (closedOver (I ^ n))) (hφ : IsCompatibleFamily φ) :
    ∃ u : H ⟶ G, ∀ n ⦃T : Over (Spec (.of R))⦄ (t : T ⟶ closedOver (I ^ n)) (x : T ⟶ H.X), x ≫ u.hom.hom = (φ n).app t x := by
  obtain ⟨R', _, _, M, _, h1, h2, h3, hM⟩ := exists_finite_splitting hH
  have := isAdicComplete_map I R'
  have : IsNoetherianRing R' := IsNoetherianRing.of_finite R R'
  let P := specOver R R'
  obtain ⟨u', hu'⟩ := exists_sections_of_formal hM φ hφ
  -- the value of `u'` does not depend on the map to `P`
  have hind ⦃Z : Over (Spec (.of R))⦄ (a b : Z ⟶ P) (x : Z ⟶ H.X) : u'.app a x = u'.app b x := by
    let R'' := TensorProduct R R' R'
    have := isAdicComplete_map I R''
    let p₁ : specOver R R'' ⟶ P := specHom (Algebra.TensorProduct.includeLeft : R' →ₐ[R] R'')
    let p₂ : specOver R R'' ⟶ P := specHom (Algebra.TensorProduct.includeRight : R' →ₐ[R] R'')
    have hM' : IsSplitBy ((GroupScheme.baseChange (specBase R R'')).obj H) M := IsSplitBy.of_comp hM p₁.left (Over.w p₁)
    have he : u'.res p₁ = u'.res p₂ := eq_of_formal (I := I) hM' fun n Z a t x ↦ by
      rw [HomSections.res_app, HomSections.res_app, hu' n _ t, hu' n _ t]
    let c : Z.left ⟶ Spec (.of R'') := pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm) ≫ (pullbackSpecIso R R' R').hom
    have hc1 : c ≫ p₁.left = a.left := by
      change (pullback.lift _ _ _ ≫ (pullbackSpecIso R R' R').hom) ≫ Spec.map _ = a.left
      rw [Category.assoc]
      refine (congrArg (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm) ≫ ·) (pullbackSpecIso_hom_fst R R' R')).trans ?_
      exact pullback.lift_fst _ _ _
    have hc2 : c ≫ p₂.left = b.left := by
      change (pullback.lift _ _ _ ≫ (pullbackSpecIso R R' R').hom) ≫ Spec.map _ = b.left
      rw [Category.assoc]
      refine (congrArg (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm) ≫ ·) (pullbackSpecIso_hom_snd R R' R')).trans ?_
      exact pullback.lift_snd _ _ _
    let c' : Z ⟶ specOver R R'' := Over.homMk c (by rw [← Over.w p₁, reassoc_of% hc1, Over.w a])
    have e1 : c' ≫ p₁ = a := Over.OverMorphism.ext hc1
    have e2 : c' ≫ p₂ = b := Over.OverMorphism.ext hc2
    have := congrArg (fun w : HomSections H G (specOver R R'') ↦ w.app c' x) he
    simp only [HomSections.res_app, e1, e2] at this
    exact this
  have hPf : Flat P.hom := inferInstanceAs (Flat (specBase R R'))
  have hPs : Surjective P.hom := h3
  have hPl : LocallyOfFinitePresentation P.hom := inferInstanceAs (LocallyOfFinitePresentation (specBase R R'))
  have hP : HasLocalSections P := hasLocalSections_of_flat
  let 𝓡 := Sieve.generate (Presieve.singleton (toUnit P))
  have hfac {T : Over (Spec (.of R))} (f : T ⟶ 𝟙_ _) (hf : 𝓡 f) : Nonempty (T ⟶ P) := by
    obtain ⟨_, k, _, ⟨⟩, _⟩ := hf
    exact ⟨k⟩
  obtain ⟨w, hw⟩ := HomSections.exists_glue (H := H) (G := G) 𝓡 hP.generate_mem (fun T f hf ↦ u'.res (hfac f hf).some)
    fun T T' f hf g ↦ HomSections.ext_app fun Z a x ↦ hind _ _ x
  refine ⟨homOfSections w, fun n T t x ↦ ?_⟩
  rw [comp_homOfSections]
  -- check after the covering `T × P`
  have hfl : Flat (fst T P).left := MorphismProperty.pullback_fst (P := @Flat) _ _ (inferInstanceAs (Flat (specBase R R')))
  have hsu : Surjective (fst T P).left := MorphismProperty.pullback_fst (P := @Surjective) _ _ h3
  have hqc : QuasiCompact (fst T P).left := MorphismProperty.pullback_fst (P := @QuasiCompact) _ _
    (inferInstanceAs (QuasiCompact (Spec.map _)))
  have := epi_of_fpqc (fst T P)
  rw [← cancel_epi (fst T P), ← w.app_comp, ← (φ n).app_comp, ← hu' n (snd T P)]
  have hR : 𝓡 (fst T P ≫ toUnit T) := ⟨P, snd T P, toUnit P, ⟨⟩, toUnit_unique _ _⟩
  have h5 := congrArg (fun z : HomSections H G (T ⊗ P) ↦ z.app (𝟙 _) (fst T P ≫ x)) (hw _ hR)
  simp only [HomSections.res_app, Category.id_comp] at h5
  exact h5.trans (hind _ _ _)

end Isotrivial

end SGA.SGA3.ExposeIX
