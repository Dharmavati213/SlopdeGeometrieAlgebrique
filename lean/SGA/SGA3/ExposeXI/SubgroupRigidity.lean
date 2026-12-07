/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.KernelAnyBase

/-!
# SGA 3, Exposé IX, 4.8 b) and 5.1 bis: subgroups of multiplicative type which agree

Let `i₁ : H₁ ⟶ G` and `i₂ : H₂ ⟶ G` be subgroups of multiplicative type and of finite type of a group scheme `G` over `S`.

* `IncludedOver i₁ i₂ P`: over `P`, the points of `H₁` are points of `H₂`.
* `includedOver_of_powerTorsion`: 4.8 b). If the points of finite order of `H₁` are in `H₂`, then `H₁` is in `H₂`.
* `exists_opens_includedOver`, `exists_opens_sameOver`: 5.1 bis. If `G` is of finite presentation and `H₁` is central and equal to `H₂` over a point `s`, then
  `H₁ = H₂` over a neighbourhood of `s`. The base is any scheme.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H₁ H₂ G : Grp (Over S)}

section Definitions

variable (i₁ : H₁ ⟶ G) (i₂ : H₂ ⟶ G)

/-- Over `P`, the points of `H₁` are points of `H₂`, as points of `G`. -/
def IncludedOver (P : Over S) : Prop :=
  ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ H₁.X), ∃ y : T ⟶ H₂.X, y ≫ i₂.hom.hom = x ≫ i₁.hom.hom

variable {i₁ i₂} {P P' : Over S}

lemma IncludedOver.of_hom (h : IncludedOver i₁ i₂ P) (f : P' ⟶ P) : IncludedOver i₁ i₂ P' := fun _ t x ↦ h (t ≫ f) x

/-- A point which factors through a monomorphism on a covering factors through it. -/
lemma exists_fac_of_sieve {A B T : Over S} (i : A ⟶ B) [Mono i] (R : Sieve T) (hR : R ∈ SGA.SGA1.ExposeXI.fpqc S T) (b : T ⟶ B)
    (h : ∀ ⦃Z : Over S⦄ (k : Z ⟶ T), R k → ∃ a : Z ⟶ A, a ≫ i = k ≫ b) : ∃ a : T ⟶ A, a ≫ i = b := by
  choose a ha using h
  let fam : Presieve.FamilyOfElements (yoneda.obj A) R.arrows := fun Z k hk ↦ a k hk
  have hfam : fam.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e ↦ by
    change g₁ ≫ a f₁ h₁ = g₂ ≫ a f₂ h₂
    rw [← cancel_mono i, Category.assoc, Category.assoc, ha, ha, ← Category.assoc, e, Category.assoc]
  obtain ⟨t, ht, -⟩ := isSheaf_yoneda A R hR fam hfam
  refine ⟨t, (isSheaf_yoneda B R hR).isSeparatedFor.ext fun Z k hk ↦ ?_⟩
  change k ≫ t ≫ i = k ≫ b
  have h1 : k ≫ t = a k hk := ht k hk
  rw [← Category.assoc, h1, ha]

lemma IncludedOver.of_fpqc [Mono i₂.hom.hom] (f : P' ⟶ P) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (h : IncludedOver i₁ i₂ P') : IncludedOver i₁ i₂ P := fun T t x ↦ by
  have hsq := IsPullback.of_hasPullback t f
  have hsql : IsPullback (pullback.fst t f).left (pullback.snd t f).left t.left f.left := hsq.map (Over.forget S)
  have h1 : Flat (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Flat) hsql.flip ‹_›
  have h2 : Surjective (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Surjective) hsql.flip ‹_›
  have h3 : QuasiCompact (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsql.flip ‹_›
  refine exists_fac_of_sieve i₂.hom.hom (Sieve.generate (Presieve.singleton (pullback.fst t f)))
    (SGA.SGA1.ExposeXI.generate_singleton_mem_fpqc (pullback.fst t f)) (x ≫ i₁.hom.hom) fun Z k hk ↦ ?_
  obtain ⟨W, a, _, ⟨⟩, rfl⟩ := hk
  obtain ⟨y, hy⟩ := h (a ≫ pullback.snd t f) ((a ≫ pullback.fst t f) ≫ x)
  exact ⟨y, by rw [hy, Category.assoc]⟩

end Definitions

section Torsion

variable {i₁ : H₁ ⟶ G} {i₂ : H₂ ⟶ G}

/-- IX 4.8 b): let `H₁` and `H₂` be subgroups of `G`, with `H₁` of multiplicative type and of finite type, and `H₂ ⟶ G` an immersion. If all points of
finite order of `H₁` are points of `H₂`, then `H₁` is contained in `H₂`. (SGA: both are of multiplicative type and of finite type, and have the same
points of order `n` for all `n`; then they are equal.) -/
theorem includedOver_of_powerTorsion (hH : IsMultiplicativeType H₁) [LocallyOfFiniteType H₁.X.hom] [IsImmersion i₂.hom.hom.left]
    (h : ∀ n : ℕ, 0 < n → ∀ ⦃T : Over S⦄ (x : T ⟶ H₁.X), x ^ n = 1 → ∃ y : T ⟶ H₂.X, y ≫ i₂.hom.hom = x ≫ i₁.hom.hom) (P : Over S) :
    IncludedOver i₁ i₂ P := by
  let K : Grp (Over S) := pullback i₁ i₂
  let j : K ⟶ H₁ := pullback.fst i₁ i₂
  let j' : K ⟶ H₂ := pullback.snd i₁ i₂
  have hsq : IsPullback j j' i₁ i₂ := IsPullback.of_hasPullback i₁ i₂
  have hsq' : IsPullback j.hom.hom j'.hom.hom i₁.hom.hom i₂.hom.hom := hsq.map (Grp.forget (Over S))
  have hsql : IsPullback j.hom.hom.left j'.hom.hom.left i₁.hom.hom.left i₂.hom.hom.left := hsq'.map (Over.forget S)
  have him : IsImmersion j.hom.hom.left := MorphismProperty.of_isPullback (P := @IsImmersion) hsql.flip ‹_›
  have hj : HasPowerTorsion j.hom.hom := fun n hn T x hx ↦ by
    obtain ⟨y, hy⟩ := h n hn x hx
    exact ⟨hsq'.lift x y hy.symm, hsq'.lift_fst _ _ _⟩
  have hiso : IsIso j.hom.hom.left := isIso_of_hasPowerTorsion hH j hj
  have hiso'' : IsIso ((Over.forget S).map j.hom.hom) := hiso
  have hiso' : IsIso j.hom.hom := isIso_of_reflects_iso j.hom.hom (Over.forget S)
  intro T _ x
  refine ⟨x ≫ inv j.hom.hom ≫ j'.hom.hom, ?_⟩
  rw [Category.assoc, Category.assoc, ← hsq'.w, IsIso.inv_hom_id_assoc]

end Torsion

section Rigidity

variable (i₁ : H₁ ⟶ G) (i₂ : H₂ ⟶ G)

/-- A homomorphism over one point comes from a homomorphism over the scheme, for diagonalizable groups. -/
lemma exists_res_eq_of_point {T T₀ : Over S} (g : T₀ ⟶ T) [Subsingleton T₀.left] {M N : Type u} [CommGroup M] [CommGroup N]
    (hM : IsSplitBy ((GroupScheme.baseChange T.hom).obj H₁) M) (hN : IsSplitBy ((GroupScheme.baseChange T.hom).obj H₂) N)
    (φ : HomSections H₁ H₂ T₀) : ∃ ψ : HomSections H₁ H₂ T, ψ.res g = φ := by
  obtain ⟨e⟩ := hM
  obtain ⟨e'⟩ := hN
  obtain ⟨a, rfl⟩ := (bijective_sectionsOfLocallyConstant e e' g).2 φ
  -- a homomorphism from `N` to the locally constant maps on `T` which extends `a`
  obtain ⟨b, hb⟩ : ∃ b : N →* LocallyConstant T.left M, ∀ n (t : T₀.left), b n (g.left t) = a n t := by
    rcases isEmpty_or_nonempty T₀.left with h0 | ⟨⟨t₀⟩⟩
    · exact ⟨1, fun n t ↦ (h0.false t).elim⟩
    · refine ⟨{ toFun := fun n ↦ LocallyConstant.const _ (a n t₀), map_one' := ?_, map_mul' := fun n n' ↦ ?_ }, fun n t ↦ ?_⟩
      · rw [map_one]
        rfl
      · rw [map_mul]
        rfl
      · exact congrArg (a n) (Subsingleton.elim t₀ t)
  refine ⟨sectionsOfLocallyConstant e e' (𝟙 T) b, HomSections.ext_app fun Z f x ↦ ?_⟩
  change (pointCharEquiv e' ((f ≫ g) ≫ 𝟙 T)).symm (charApp (characterFunctorHomSectionsEquiv S N M (op T) b) (f ≫ g)
    (pointCharEquiv e ((f ≫ g) ≫ 𝟙 T) x)) = (pointCharEquiv e' (f ≫ g)).symm (charApp
      (characterFunctorHomSectionsEquiv S N M (op T₀) a) f (pointCharEquiv e (f ≫ g) x))
  rw [Category.comp_id]
  refine congrArg _ (MonoidHom.ext fun n ↦ ?_)
  rw [charApp_equiv, charApp_equiv]
  congr 1
  ext z
  exact hb n (f.left z)

variable {i₁ i₂} (hH₁ : IsMultiplicativeType H₁) [LocallyOfFiniteType H₁.X.hom] (hH₂ : IsMultiplicativeType H₂) [LocallyOfFiniteType H₂.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [Mono i₂.hom.hom]

include hH₁ hH₂ in
/-- IX 5.1 bis, one inclusion: let `H₁` and `H₂` be of multiplicative type and of finite type, `H₂` a subgroup of `G`, and `G` of finite presentation. If
the values of `i₁` over the point `s` are central and in `H₂`, then `i₁` has its values in `H₂` over a neighbourhood of `s`. -/
theorem exists_opens_includedOver (s : S) (hc : CentralOver i₁ (fibreOver s)) (h : IncludedOver i₁ i₂ (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧ IncludedOver i₁ i₂ (Over.mk U.ι) := by
  -- an étale neighbourhood where both groups are diagonalizable
  obtain ⟨V₁, f₁, v₁, hf₁, hv₁, M, _, hM⟩ := exists_etale_isDiagonalizable hH₁ s
  have : LocallyOfFiniteType ((GroupScheme.baseChange f₁).obj H₂).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H₂.X.hom f₁))
  obtain ⟨V, f₂, v, hf₂, hv, N, _, hN⟩ := exists_etale_isDiagonalizable (hH₂.baseChange f₁) v₁
  let k : V ⟶ S := f₂ ≫ f₁
  have hk : Etale k := inferInstance
  have hkv : k v = s := by rw [Scheme.Hom.comp_apply, hv, hv₁]
  let T : Over S := Over.mk k
  have hM' : IsSplitBy ((GroupScheme.baseChange T.hom).obj H₁) M := IsSplitBy.of_comp hM f₂ rfl
  have hN' : IsSplitBy ((GroupScheme.baseChange T.hom).obj H₂) N := by
    obtain ⟨e⟩ := hN
    exact ⟨baseChangeComp f₁ f₂ H₂ ≪≫ e⟩
  let T₀ : Over S := Over.mk (V.fromSpecResidueField v ≫ k)
  let g : T₀ ⟶ T := Over.homMk (V.fromSpecResidueField v) rfl
  let r : T₀ ⟶ fibreOver s := by
    subst hkv
    exact Over.homMk (Spec.map (k.residueFieldMap v)) (k.SpecMap_residueFieldMap_fromSpecResidueField v)
  have : Subsingleton T₀.left := inferInstanceAs (Subsingleton (Spec (V.residueField v)))
  -- the homomorphism `H₁ ⟶ H₂` over the point, and its extension
  have h₀ := h.of_hom r
  choose a ha using h₀
  let φ₀ : HomSections H₁ H₂ T₀ := HomSections.mk' (fun Z f x ↦ a f x)
    (fun Z f x y ↦ by rw [← cancel_mono i₂.hom.hom, ha, MonObj.mul_comp, MonObj.mul_comp, ha, ha])
    (fun Z Z' f l x ↦ by rw [← cancel_mono i₂.hom.hom, ha, Category.assoc, Category.assoc, ha])
  obtain ⟨φ, hφ⟩ := exists_res_eq_of_point g hM' hN' φ₀
  let α : HomSections H₁ G T := sectionOf T i₁
  let β : HomSections H₁ G T := HomSections.mk' (fun Z f x ↦ φ.app f x ≫ i₂.hom.hom)
    (fun Z f x y ↦ by rw [φ.app_mul, MonObj.mul_comp]) (fun Z Z' f l x ↦ by rw [φ.app_comp, Category.assoc])
  have hαβ : α.res g = β.res g := HomSections.ext_app fun Z f x ↦ by
    change x ≫ i₁.hom.hom = φ.app (f ≫ g) x ≫ i₂.hom.hom
    have h1 := congrArg (fun χ : HomSections H₁ H₂ T₀ ↦ χ.app f x) hφ
    rw [HomSections.res_app] at h1
    rw [h1]
    exact (ha f x).symm
  -- base change to `V`
  have hHV : IsMultiplicativeType ((GroupScheme.baseChange T.hom).obj H₁) := hH₁.baseChange T.hom
  have : LocallyOfFiniteType ((GroupScheme.baseChange T.hom).obj H₁).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H₁.X.hom k))
  have : LocallyOfFinitePresentation ((GroupScheme.baseChange T.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom k))
  have : QuasiCompact ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom k))
  have : QuasiSeparated ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (QuasiSeparated (pullback.snd G.X.hom k))
  have hag : AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (fibreOver (S := T.left) v) := by
    rw [agreeOver_homOfSectionsOver]
    let l : (Over.map T.hom).obj (fibreOver (S := T.left) v) ⟶ T₀ := Over.homMk (𝟙 _) (Category.id_comp _)
    have hl : (mapHom (fibreOver (S := T.left) v) : (Over.map T.hom).obj (fibreOver (S := T.left) v) ⟶ T) = l ≫ g :=
      Over.OverMorphism.ext (Category.id_comp _).symm
    rw [hl, ← HomSections.res_res, ← HomSections.res_res, hαβ]
  have hce : CentralOver (homOfSectionsOver α) (fibreOver (S := T.left) v) := by
    rw [centralOver_homOfSectionsOver]
    let l : (Over.map T.hom).obj (fibreOver (S := T.left) v) ⟶ T₀ := Over.homMk (𝟙 _) (Category.id_comp _)
    exact fun Z f x y ↦ hc (f ≫ l ≫ r) x y
  obtain ⟨O, hvO, hO⟩ := exists_opens_agreeOver_of_finitePresentation hHV v hag hce
  rw [agreeOver_homOfSectionsOver] at hO
  -- over `O` the values of `i₁` are in `H₂`
  let Q : Over S := Over.mk (O.ι ≫ k)
  have hQ : IncludedOver i₁ i₂ Q := fun Z f x ↦ by
    let m : Q ⟶ (Over.map T.hom).obj (Over.mk O.ι) := Over.homMk (𝟙 _) (Category.id_comp _)
    have h1 := congrArg (fun χ : HomSections H₁ G ((Over.map T.hom).obj (Over.mk O.ι)) ↦ χ.app (f ≫ m) x) hO
    exact ⟨φ.app ((f ≫ m) ≫ mapHom (Over.mk O.ι)) x, h1.symm⟩
  obtain ⟨U, W, c, l, hU, a1, a2, a3, hcl⟩ := exists_fpqc_of_flat k O v hvO
  refine ⟨U, hkv ▸ hU, ?_⟩
  let p : Over.mk (c ≫ U.ι) ⟶ Over.mk U.ι := Over.homMk c rfl
  have b1 : Flat p.left := a1
  have b2 : Surjective p.left := a2
  have b3 : QuasiCompact p.left := a3
  exact IncludedOver.of_fpqc p (hQ.of_hom (Over.homMk l hcl))

omit hH₁ hH₂ in
variable [Mono i₁.hom.hom] in
include hH₁ hH₂ in
/-- IX 5.1 bis: let `H₁` and `H₂` be subgroups of multiplicative type and of finite type of a group `G` of finite presentation. If `H₁` and `H₂` are equal over
the point `s`, and central over `s`, then they are equal over a neighbourhood of `s`. (SGA also has the case of any `G` over a locally noetherian base.) -/
theorem exists_opens_sameOver (s : S) (hc : CentralOver i₁ (fibreOver s)) (h : IncludedOver i₁ i₂ (fibreOver s)) (h' : IncludedOver i₂ i₁ (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧ IncludedOver i₁ i₂ (Over.mk U.ι) ∧ IncludedOver i₂ i₁ (Over.mk U.ι) := by
  obtain ⟨U, hsU, hU⟩ := exists_opens_includedOver hH₁ hH₂ s hc h
  have hc' : CentralOver i₂ (fibreOver s) := fun T t x y ↦ by
    obtain ⟨z, hz⟩ := h' t x
    rw [← hz]
    exact hc t z y
  obtain ⟨U', hsU', hU'⟩ := exists_opens_includedOver hH₂ hH₁ s hc' h'
  refine ⟨U ⊓ U', ⟨hsU, hsU'⟩, hU.of_hom (Over.homMk (S.homOfLE inf_le_left) (S.homOfLE_ι _)), hU'.of_hom (Over.homMk (S.homOfLE inf_le_right) (S.homOfLE_ι _))⟩

end Rigidity

end SGA.SGA3.ExposeXI
