/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Dense families of maps over a field

Let `k` be a field, `H` a reduced scheme over `k`, and `p i : X i ⟶ H` maps whose images are together dense in `H`.

* `isIso_of_denseFamily`: for every scheme `Z` over `k`, a closed subscheme of `H × Z` which contains the images of all `X i × Z` is everything.

So the family is schematically dense, also after every base change. Over a field this needs no finiteness (EGA IV 11.10.6). The reason is the
following fact on tensor products.

* `Algebra.TensorProduct.eq_zero_of_forall_map`: let `B → V j` be maps of algebras over a field, such that an element of `B` which is zero in all
  `V j` is zero. The same holds for the maps `B ⊗ C → V j ⊗ C`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

/-- Let `B → V j` be maps of algebras over a field, such that an element of `B` which is zero in all `V j` is zero. Then an element of `B ⊗ C` which is
zero in all `V j ⊗ C` is zero. -/
theorem Algebra.TensorProduct.eq_zero_of_forall_map {k B C : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] {J : Type*}
    {V : J → Type*} [∀ j, CommRing (V j)] [∀ j, Algebra k (V j)] (f : ∀ j, B →ₐ[k] V j) (h : ∀ b, (∀ j, f j b = 0) → b = 0) (x : B ⊗[k] C)
    (hx : ∀ j, Algebra.TensorProduct.map (f j) (AlgHom.id k C) x = 0) : x = 0 := by
  let e := Module.Basis.ofVectorSpace k C
  have key (j : J) (y : B ⊗[k] C) (i) : (e.baseChange (V j)).repr (Algebra.TensorProduct.map (f j) (AlgHom.id k C) y) i =
      f j ((e.baseChange B).repr y i) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [Algebra.smul_def]
    | add y z hy hz => simp [hy, hz]
  refine (e.baseChange B).repr.map_eq_zero_iff.mp (Finsupp.ext fun i ↦ h _ fun j ↦ ?_)
  rw [← key, hx]
  simp

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

/-- The spectrum of an algebra, as a scheme over the field. -/
noncomputable abbrev specK (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))

/-- The map of spectra defined by a map of algebras. -/
noncomputable abbrev specKMap {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') : specK k B' ⟶ specK k B :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap)

lemma specKMap_comp {B B' B'' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B''] (f : B →ₐ[k] B')
    (g : B' →ₐ[k] B'') : specKMap g ≫ specKMap f = specKMap (g.comp f) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma exists_specKMap_eq {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (g : specK k B' ⟶ specK k B) :
    ∃ f : B →ₐ[k] B', specKMap f = g := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g.left
  have h : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) = Spec.map (CommRingCat.ofHom (algebraMap k B')) := by
    rw [hφ]
    exact Over.w g
  rw [← Spec.map_comp, Spec.map_inj] at h
  exact ⟨{ φ.hom with commutes' := fun r ↦ congr(($h).hom r) }, Over.OverMorphism.ext hφ⟩

/-- Affine charts of a scheme over `k`, in an open neighbourhood of a point. -/
lemma exists_specK_chart (X : Over (Spec (.of k))) (O : X.left.Opens) (x : X.left) (hx : x ∈ O) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (j : specK k B ⟶ X), IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧
      Set.range j.left ⊆ O := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUO⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
  let B : CommRingCat.{u} := Γ(X.left, U)
  let i : Spec B ⟶ X.left := IsAffineOpen.fromSpec hU
  have hi : IsOpenImmersion i := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hir : Set.range i = U := IsAffineOpen.range_fromSpec hU
  let ρ : CommRingCat.of k ⟶ B := Spec.preimage (i ≫ X.hom)
  let _ : Algebra k B := ρ.hom.toAlgebra
  have hρ : Spec.map ρ = i ≫ X.hom := Spec.map_preimage _
  exact ⟨B, inferInstance, inferInstance, Over.homMk i hρ.symm, hi, hir.ge hxU, hir.le.trans hUO⟩

variable {B D : Type u} [CommRing B] [Algebra k B] [CommRing D] [Algebra k D] {H Z : Over (Spec (.of k))}

/-- The map `Spec (B ⊗ D) ⟶ H × Z` defined by two charts. -/
noncomputable def tensorChart (jU : specK k B ⟶ H) (jW : specK k D ⟶ Z) : specK k (B ⊗[k] D) ⟶ H ⊗ Z :=
  lift (specKMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] D) ≫ jU) (specKMap Algebra.TensorProduct.includeRight ≫ jW)

lemma tensorChart_left (jU : specK k B ⟶ H) (jW : specK k D ⟶ Z) : (tensorChart jU jW).left =
    (pullbackSpecIso k B D).inv ≫ pullback.map (specK k B).hom (specK k D).hom H.hom Z.hom jU.left jW.left (𝟙 _)
      ((Category.comp_id _).trans (Over.w jU).symm) ((Category.comp_id _).trans (Over.w jW).symm) := by
  refine pullback.hom_ext ?_ ?_
  · have h1 : (tensorChart jU jW).left ≫ pullback.fst H.hom Z.hom = (specKMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] D) ≫ jU).left :=
      congrArg CommaMorphism.left (lift_fst (specKMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] D) ≫ jU)
        (specKMap (Algebra.TensorProduct.includeRight : D →ₐ[k] B ⊗[k] D) ≫ jW))
    rw [h1, Category.assoc, pullback.lift_fst]
    exact (congrArg (· ≫ jU.left) (pullbackSpecIso_inv_fst k B D)).symm.trans (Category.assoc _ _ _)
  · have h1 : (tensorChart jU jW).left ≫ pullback.snd H.hom Z.hom = (specKMap (Algebra.TensorProduct.includeRight : D →ₐ[k] B ⊗[k] D) ≫ jW).left :=
      congrArg CommaMorphism.left (lift_snd (specKMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] D) ≫ jU)
        (specKMap (Algebra.TensorProduct.includeRight : D →ₐ[k] B ⊗[k] D) ≫ jW))
    rw [h1, Category.assoc, pullback.lift_snd]
    exact (congrArg (· ≫ jW.left) (pullbackSpecIso_inv_snd k B D)).symm.trans (Category.assoc _ _ _)

lemma isOpenImmersion_tensorChart (jU : specK k B ⟶ H) (jW : specK k D ⟶ Z) [IsOpenImmersion jU.left] [IsOpenImmersion jW.left] :
    IsOpenImmersion (tensorChart jU jW).left := by
  rw [tensorChart_left]
  infer_instance

lemma mem_range_tensorChart (jU : specK k B ⟶ H) (jW : specK k D ⟶ Z) (z : (H ⊗ Z).left) (h₁ : (fst H Z).left z ∈ Set.range jU.left)
    (h₂ : (snd H Z).left z ∈ Set.range jW.left) : z ∈ Set.range (tensorChart jU jW).left := by
  have h3 : z ∈ Set.range (pullback.map (specK k B).hom (specK k D).hom H.hom Z.hom jU.left jW.left (𝟙 _)
      ((Category.comp_id _).trans (Over.w jU).symm) ((Category.comp_id _).trans (Over.w jW).symm)) := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_map]
    exact ⟨h₁, h₂⟩
  obtain ⟨w, hw⟩ := h3
  refine ⟨(pullbackSpecIso k B D).hom w, ?_⟩
  rw [tensorChart_left, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  exact hw

/-- Let `H` be a reduced scheme over a field, and `p i : X i ⟶ H` maps whose images are together dense in `H`. For every scheme `Z` over the field, a
closed subscheme of `H × Z` which contains the images of all `X i × Z` is everything. -/
theorem isIso_of_denseFamily {H Z C : Over (Spec (.of k))} [IsReduced H.left] {I : Type*} {X : I → Over (Spec (.of k))} (p : ∀ i, X i ⟶ H)
    (hd : Dense (⋃ i, Set.range (p i).left)) (j : C ⟶ H ⊗ Z) [IsClosedImmersion j.left]
    (hp : ∀ i, ∃ l : X i ⊗ Z ⟶ C, l ≫ j = p i ▷ Z) : IsIso j := by
  suffices h : IsIso j.left by
    have : IsIso ((Over.forget _).map j) := h
    exact isIso_of_reflects_iso j (Over.forget _)
  -- charts near every point
  have hch (z : (H ⊗ Z).left) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (D : Type u) (_ : CommRing D) (_ : Algebra k D)
      (jU : specK k B ⟶ H) (jW : specK k D ⟶ Z), IsOpenImmersion jU.left ∧ IsOpenImmersion jW.left ∧ z ∈ Set.range (tensorChart jU jW).left := by
    obtain ⟨B, _, _, jU, h1, h2, -⟩ := exists_specK_chart H ⊤ ((fst H Z).left z) trivial
    obtain ⟨D, _, _, jW, h3, h4, -⟩ := exists_specK_chart Z ⊤ ((snd H Z).left z) trivial
    exact ⟨B, _, _, D, _, _, jU, jW, h1, h3, mem_range_tensorChart jU jW z h2 h4⟩
  -- the statement on a chart
  have key {B D : Type u} [CommRing B] [Algebra k B] [CommRing D] [Algebra k D] (jU : specK k B ⟶ H) (jW : specK k D ⟶ Z)
      [IsOpenImmersion jU.left] [IsOpenImmersion jW.left] : IsIso (pullback.snd j.left (tensorChart jU jW).left) := by
    have hB : _root_.IsReduced B := by
      have : IsReduced (Spec (.of B)) := isReduced_of_isOpenImmersion jU.left
      exact (affine_isReduced_iff (.of B)).mp this
    let t : Spec (.of (B ⊗[k] D)) ⟶ (H ⊗ Z).left := (tensorChart jU jW).left
    change IsIso (pullback.snd j.left t)
    have hcl : IsClosedImmersion (pullback.snd j.left t) := inferInstance
    obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp hcl
    have hJ : J = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      -- the charts of the `X i` over the chart of `H`
      let K : Type _ := Σ (i : I) (V : CommAlgCat.{u} k), {q : (specK k V ⟶ X i) × (B →ₐ[k] V) // q.1 ≫ p i = specKMap q.2 ≫ jU}
      refine Algebra.TensorProduct.eq_zero_of_forall_map (J := K) (V := fun q ↦ q.2.1) (fun q ↦ q.2.2.1.2) (fun b hb ↦ ?_) x fun q ↦ ?_
      · -- a nonzero function is nonzero on some chart
        by_contra hb0
        have hne : (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro h0
          exact hb0 (IsNilpotent.eq_zero ((PrimeSpectrum.basicOpen_eq_bot_iff b).mp (TopologicalSpace.Opens.ext h0)))
        have hop : IsOpen (jU.left '' (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))) :=
          jU.left.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen b).isOpen
        obtain ⟨_, ⟨y, hy, hyx⟩, hx'⟩ := hd.inter_open_nonempty _ hop (hne.image _)
        obtain ⟨i, x', rfl⟩ := Set.mem_iUnion.mp hx'
        obtain ⟨V, _, _, jV, h1, ⟨w, hw⟩, h3⟩ := exists_specK_chart (X i) ((p i).left ⁻¹ᵁ jU.left.opensRange) x' ⟨y, hyx⟩
        have hr : Set.range (jV ≫ p i).left ⊆ Set.range jU.left := by
          rintro _ ⟨v, rfl⟩
          exact h3 ⟨v, rfl⟩
        let l : Spec (.of V) ⟶ Spec (.of B) := IsOpenImmersion.lift jU.left (jV ≫ p i).left hr
        have hl : l ≫ jU.left = (jV ≫ p i).left := IsOpenImmersion.lift_fac _ _ _
        let g : specK k V ⟶ specK k B := Over.homMk l (by
          have h4 : jU.left ≫ H.hom = (specK k B).hom := Over.w jU
          rw [← h4, reassoc_of% hl]
          exact Over.w (jV ≫ p i))
        have hg : g ≫ jU = jV ≫ p i := Over.OverMorphism.ext hl
        obtain ⟨f, hf⟩ := exists_specKMap_eq g
        have hb1 : f b = 0 := hb ⟨i, CommAlgCat.of k V, ⟨(jV, f), by rw [hf, hg]⟩⟩
        have h5 : jU.left (l w) = jU.left y := by
          rw [hyx, ← hw, ← Scheme.Hom.comp_apply, hl]
          rfl
        have h6 : l w = y := jU.left.isOpenEmbedding.injective h5
        have h7 : l w ∈ PrimeSpectrum.basicOpen b := h6 ▸ hy
        have h8 : l = Spec.map (CommRingCat.ofHom f.toRingHom) := (congrArg (·.left) hf).symm
        rw [h8] at h7
        have h9 : f b ∉ (w : PrimeSpectrum V).asIdeal := h7
        exact h9 (hb1 ▸ Ideal.zero_mem _)
      · -- an element of the ideal is zero on the charts of `X i × Z`
        obtain ⟨i, V, ⟨⟨jV, f⟩, hjf⟩⟩ := q
        obtain ⟨l, hl⟩ := hp i
        have h1 : tensorChart jV jW ≫ l ≫ j = specKMap (Algebra.TensorProduct.map f (AlgHom.id k D)) ≫ tensorChart jU jW := by
          rw [hl]
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [Category.assoc, whiskerRight_fst, tensorChart, lift_fst_assoc, Category.assoc, hjf, tensorChart, Category.assoc, lift_fst,
              ← Category.assoc, specKMap_comp, ← Category.assoc, specKMap_comp]
            congr 2
          · rw [Category.assoc, whiskerRight_snd, tensorChart, lift_snd, tensorChart, Category.assoc, lift_snd, ← Category.assoc, specKMap_comp]
            congr 2
            exact (Algebra.TensorProduct.map_comp_includeRight f (AlgHom.id k D)).symm
        have h2 : ((tensorChart jV jW).left ≫ l.left) ≫ j.left =
            Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map f (AlgHom.id k D)).toRingHom) ≫ (tensorChart jU jW).left := by
          rw [Category.assoc]
          exact congrArg (·.left) h1
        let m := pullback.lift _ _ h2
        have h3 : m ≫ e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
            Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map f (AlgHom.id k D)).toRingHom) := by
          rw [← he]
          exact pullback.lift_snd _ _ _
        obtain ⟨φ, hφ⟩ := Spec.map_surjective (m ≫ e.hom)
        rw [← Category.assoc, ← hφ, ← Spec.map_comp, Spec.map_inj] at h3
        have h4 := congr(($h3).hom x)
        have h5 : Ideal.Quotient.mk J x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
        refine h4.symm.trans ?_
        change φ.hom (Ideal.Quotient.mk J x) = 0
        rw [h5, map_zero]
    rw [he]
    have h1 : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨?_, Ideal.Quotient.mk_surjective⟩
      rw [RingHom.injective_iff_ker_eq_bot]
      exact (Ideal.mk_ker).trans hJ
    infer_instance
  choose B _ _ D _ _ jU jW h1 h2 h3 using hch
  have h4 (z : (H ⊗ Z).left) : IsOpenImmersion (tensorChart (jU z) (jW z)).left :=
    have := h1 z
    have := h2 z
    isOpenImmersion_tensorChart _ _
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun z ↦ (tensorChart (jU z) (jW z)).left.opensRange)
    (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, h3 z⟩)).mpr fun z ↦ ?_
  have := h1 z
  have := h2 z
  let o := (tensorChart (jU z) (jW z)).left
  have hk : IsIso (pullback.snd j.left o) := key (jU z) (jW z)
  have hsq : IsPullback (pullback.fst j.left o) (pullback.snd j.left o ≫ o.isoOpensRange.hom) j.left o.opensRange.ι := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback j.left o) (Iso.refl _) (Iso.refl _) o.isoOpensRange (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [Scheme.Hom.isoOpensRange_hom_ι]
  let e := hsq.isoIsPullback _ _ (isPullback_morphismRestrict j.left o.opensRange).flip
  have he : e.hom ≫ (j.left ∣_ o.opensRange) = pullback.snd j.left o ≫ o.isoOpensRange.hom := IsPullback.isoIsPullback_hom_snd _ _ _ _
  have h5 : j.left ∣_ o.opensRange = e.inv ≫ pullback.snd j.left o ≫ o.isoOpensRange.hom := by rw [← he, Iso.inv_hom_id_assoc]
  change IsIso (j.left ∣_ o.opensRange)
  rw [h5]
  infer_instance

end AlgebraicGeometry.GroupScheme
