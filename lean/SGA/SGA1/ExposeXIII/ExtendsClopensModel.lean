/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.BoundaryModelGeneric
import SGA.SGA1.ExposeXIII.ExtendsClopens

/-!
# Open subschemes along which the open and closed subsets extend, in families

Let `P` be a scheme over `Spec B` and `O` an open subscheme. Suppose that `P` is covered by affine schemes `Spec Aᵢ`, in which `O` is the set where `hᵢ` is invertible,
and that `hᵢ` is a boundary model (`IsBoundaryModel`). Then, after every change of base `S' ⟶ Spec B`, the open and closed subsets extend along `O ×_S S' ⟶ P ×_S S'`
(`extendsClopens_of_isBoundaryModel`).

This is used in XIII 3.1, step 1) 3, instead of "`P` is normal over `S`".
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Each open and closed subset of `O ∩ W` is the trace of exactly one open and closed subset of `W`. -/
def ClopenExt (W O : Set X) : Prop :=
  ∀ T ⊆ O ∩ W, IsOpen T → IsOpen ((O ∩ W) \ T) → ∃! Z : Set X, Z ⊆ W ∧ IsOpen Z ∧ IsOpen (W \ Z) ∧ Z ∩ O = T

/-- It is enough to check the condition on a basis of open sets. -/
lemma clopenExt_univ_of_basis {O : Set X} (B : Set (Set X)) (hB : ∀ W ∈ B, IsOpen W)
    (hbasis : ∀ (x : X) (N : Set X), IsOpen N → x ∈ N → ∃ W ∈ B, x ∈ W ∧ W ⊆ N) (hext : ∀ W ∈ B, ClopenExt W O) : ClopenExt Set.univ O := by
  intro T hT hTo hTc
  have hTO : T ⊆ O := fun x hx ↦ (hT hx).1
  have hTc' : IsOpen (O \ T) := by rwa [Set.inter_univ] at hTc
  have hloc (W : Set X) (hW : W ∈ B) : ∃! Z : Set X, Z ⊆ W ∧ IsOpen Z ∧ IsOpen (W \ Z) ∧ Z ∩ O = T ∩ W := by
    refine hext W hW (T ∩ W) (fun x hx ↦ ⟨hTO hx.1, hx.2⟩) (hTo.inter (hB W hW)) ?_
    have h : (O ∩ W) \ (T ∩ W) = (O \ T) ∩ W := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [h]
    exact hTc'.inter (hB W hW)
  choose! Z hZ hZu using hloc
  have hres (W W' : Set X) (hW : W ∈ B) (hW' : W' ∈ B) (hle : W' ⊆ W) : Z W ∩ W' = Z W' := by
    refine hZu W' hW' _ ⟨Set.inter_subset_right, (hZ W hW).2.1.inter (hB W' hW'), ?_, ?_⟩
    · have h : W' \ (Z W ∩ W') = (W \ Z W) ∩ W' := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨⟨hle h.1, fun hx ↦ h.2 ⟨hx, h.1⟩⟩, h.1⟩, fun h ↦ ⟨h.2, fun hx ↦ h.1.2 hx.1⟩⟩
      rw [h]
      exact (hZ W hW).2.2.1.inter (hB W' hW')
    · rw [Set.inter_right_comm, (hZ W hW).2.2.2, Set.inter_assoc, Set.inter_eq_right.2 hle]
  let Y₀ : Set X := ⋃ W ∈ B, Z W
  have hY (W : Set X) (hW : W ∈ B) : Y₀ ∩ W = Z W := by
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      obtain ⟨W₁, hW₁, hx₁⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨W₂, hW₂, hxW₂, hle⟩ := hbasis x (W₁ ∩ W) ((hB W₁ hW₁).inter (hB W hW)) ⟨(hZ W₁ hW₁).1 hx₁, hxW⟩
      have h₁ : x ∈ Z W₂ := by
        rw [← hres W₁ W₂ hW₁ hW₂ (hle.trans Set.inter_subset_left)]
        exact ⟨hx₁, hxW₂⟩
      rw [← hres W W₂ hW hW₂ (hle.trans Set.inter_subset_right)] at h₁
      exact h₁.1
    · exact fun hx ↦ ⟨Set.mem_iUnion₂.2 ⟨W, hW, hx⟩, (hZ W hW).1 hx⟩
  refine ⟨Y₀, ⟨Set.subset_univ _, isOpen_biUnion fun W hW ↦ (hZ W hW).2.1, ?_, ?_⟩, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨W, hW, hxW, -⟩ := hbasis x Set.univ isOpen_univ trivial
    have h₁ : x ∈ W \ Z W := ⟨hxW, fun h ↦ hx.2 (by rw [← hY W hW] at h; exact h.1)⟩
    refine Filter.mem_of_superset ((hZ W hW).2.2.1.mem_nhds h₁) fun y hy ↦ ⟨trivial, fun hy' ↦ hy.2 ?_⟩
    rw [← hY W hW]
    exact ⟨hy', hy.1⟩
  · ext x
    obtain ⟨W, hW, hxW, -⟩ := hbasis x Set.univ isOpen_univ trivial
    have h₁ : x ∈ Z W ∩ O ↔ x ∈ T ∩ W := by rw [(hZ W hW).2.2.2]
    rw [← hY W hW] at h₁
    simp only [Set.mem_inter_iff] at h₁ ⊢
    tauto
  · rintro Y₁ ⟨-, hY₁o, hY₁c, hY₁⟩
    have h₁ (W : Set X) (hW : W ∈ B) : Y₁ ∩ W = Z W := by
      refine hZu W hW _ ⟨Set.inter_subset_right, hY₁o.inter (hB W hW), ?_, ?_⟩
      · have h : W \ (Y₁ ∩ W) = (Set.univ \ Y₁) ∩ W := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, true_and]
          tauto
        rw [h]
        exact hY₁c.inter (hB W hW)
      · rw [Set.inter_right_comm, hY₁]
    ext x
    obtain ⟨W, hW, hxW, -⟩ := hbasis x Set.univ isOpen_univ trivial
    have h₂ : x ∈ Y₁ ∩ W ↔ x ∈ Y₀ ∩ W := by rw [h₁ W hW, hY W hW]
    simp only [Set.mem_inter_iff] at h₂
    tauto

/-- The condition on an open subset, seen as a space. -/
lemma ClopenExt.of_isOpenEmbedding {e : Y → X} (he : Topology.IsOpenEmbedding e) {O : Set X} (h : ClopenExt Set.univ (e ⁻¹' O)) : ClopenExt (Set.range e) O := by
  intro T hT hTo hTc
  have hTr : e '' (e ⁻¹' T) = T := Set.image_preimage_eq_of_subset fun x hx ↦ (hT hx).2
  obtain ⟨Z, ⟨-, hZo, hZc, hZ⟩, hZu⟩ := h (e ⁻¹' T) (fun y hy ↦ ⟨(hT hy).1, trivial⟩) (hTo.preimage he.continuous) (by
    have h₁ : (e ⁻¹' O ∩ Set.univ) \ e ⁻¹' T = e ⁻¹' ((O ∩ Set.range e) \ T) := by
      ext y
      simp
    rw [h₁]
    exact hTc.preimage he.continuous)
  refine ⟨e '' Z, ⟨Set.image_subset_range _ _, he.isOpenMap _ hZo, ?_, ?_⟩, ?_⟩
  · have h₁ : Set.range e \ e '' Z = e '' (Set.univ \ Z) := by
      rw [Set.image_sdiff he.injective, Set.image_univ]
    rw [h₁]
    exact he.isOpenMap _ hZc
  · rw [← hTr, ← hZ, Set.image_inter_preimage]
  · rintro Z' ⟨hZ'r, hZ'o, hZ'c, hZ'⟩
    have h₁ : e ⁻¹' Z' = Z := by
      refine hZu _ ⟨Set.subset_univ _, hZ'o.preimage he.continuous, ?_, ?_⟩
      · have h₂ : Set.univ \ e ⁻¹' Z' = e ⁻¹' (Set.range e \ Z') := by
          ext y
          simp
        rw [h₂]
        exact hZ'c.preimage he.continuous
      · rw [← Set.preimage_inter, hZ']
    rw [← h₁, Set.image_preimage_eq_of_subset hZ'r]

end Topology

/-- The condition for the spectrum of a ring, in terms of idempotents. -/
lemma clopenExt_basicOpen {C : Type*} [CommRing C] (H : C) (hid : ∀ e : Localization.Away H, IsIdempotentElem e → ∃! c : C, algebraMap C (Localization.Away H) c = e) :
    ClopenExt (Set.univ : Set (PrimeSpectrum C)) (PrimeSpectrum.basicOpen H : Set (PrimeSpectrum C)) := by
  let L := Localization.Away H
  let f : PrimeSpectrum L → PrimeSpectrum C := PrimeSpectrum.comap (algebraMap C L)
  have hf : Topology.IsOpenEmbedding f := PrimeSpectrum.localization_away_isOpenEmbedding L H
  have hr : Set.range f = PrimeSpectrum.basicOpen H := PrimeSpectrum.localization_away_comap_range L H
  have hbo (c : C) : f ⁻¹' (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum C)) = PrimeSpectrum.basicOpen (algebraMap C L c) := rfl
  intro T hT hTo hTc
  have hTr : f '' (f ⁻¹' T) = T := Set.image_preimage_eq_of_subset fun x hx ↦ by rw [hr]; exact (hT hx).1
  have hTcl : IsClopen (f ⁻¹' T) := by
    refine ⟨⟨?_⟩, hTo.preimage hf.continuous⟩
    have h₁ : (f ⁻¹' T)ᶜ = f ⁻¹' (((PrimeSpectrum.basicOpen H : Set (PrimeSpectrum C)) ∩ Set.univ) \ T) := by
      rw [← hr]
      ext y
      simp
    rw [h₁]
    exact hTc.preimage hf.continuous
  obtain ⟨e, he, heT⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hTcl
  obtain ⟨c, hc, hcu⟩ := hid e he
  have hci : IsIdempotentElem c := hcu _ (by
    change algebraMap C L (c * c) = e
    rw [map_mul, hc, he.eq])
  have hcl : IsClopen (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum C)) := PrimeSpectrum.isClopen_iff.2 ⟨c, hci, rfl⟩
  refine ⟨PrimeSpectrum.basicOpen c, ⟨Set.subset_univ _, hcl.2, ?_, ?_⟩, ?_⟩
  · rw [← Set.compl_eq_univ_sdiff]
    exact hcl.compl.2
  · rw [← hTr, heT, ← hr, ← hc, ← hbo, Set.image_preimage_eq_inter_range]
  · rintro Z ⟨-, hZo, hZc, hZ⟩
    rw [← Set.compl_eq_univ_sdiff] at hZc
    obtain ⟨d, hd, rfl⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (s := Z) ⟨⟨hZc⟩, hZo⟩
    have h₁ : algebraMap C L d = e := by
      refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem (hd.map (algebraMap C L)) he ?_
      refine SetLike.coe_injective ?_
      rw [← hbo, ← heT, ← hZ, Set.preimage_inter, ← hr, Set.preimage_range, Set.inter_univ]
    rw [hcu d h₁]

section Scheme

/-- The condition, in terms of the underlying spaces. -/
lemma extendsClopens_of_clopenExt {P' U' : Scheme.{u}} (j' : U' ⟶ P') [IsOpenImmersion j'] (h : ∀ V : P'.Etale, ClopenExt Set.univ (V.hom ⁻¹' Set.range j')) :
    ExtendsClopens j' := by
  intro V T hT
  let f : pullback V.hom j' ⟶ V.left := pullback.fst V.hom j'
  have hf : Topology.IsOpenEmbedding f := f.isOpenEmbedding
  have hr : Set.range f = V.hom ⁻¹' Set.range j' := Scheme.Pullback.range_fst _ _
  have hT' : IsClopen (X := ↥(pullback V.hom j')) T := hT
  have hTi : f ⁻¹' (f '' T) = T := Set.preimage_image_eq _ hf.injective
  have hiff (Z : Set V.left) : f ⁻¹' Z = T ↔ Z ∩ V.hom ⁻¹' Set.range j' = f '' T := by
    rw [← hr, ← Set.image_preimage_eq_inter_range]
    exact ⟨fun h ↦ by rw [h], fun h ↦ hf.injective.image_injective h⟩
  obtain ⟨Z, ⟨-, hZo, hZc, hZ⟩, hZu⟩ := h V (f '' T) (by rw [← hr]; exact fun x hx ↦ ⟨Set.image_subset_range _ _ hx, trivial⟩) (hf.isOpenMap _ hT'.2) (by
    rw [← hr, Set.inter_univ, ← Set.image_univ, ← Set.image_sdiff hf.injective, ← Set.compl_eq_univ_sdiff]
    exact hf.isOpenMap _ hT'.compl.2)
  rw [← Set.compl_eq_univ_sdiff] at hZc
  refine ⟨Z, ⟨⟨⟨hZc⟩, hZo⟩, (hiff Z).2 hZ⟩, fun Z' hZ' ↦ hZu Z' ⟨Set.subset_univ _, hZ'.1.2, ?_, (hiff Z').1 hZ'.2⟩⟩
  rw [← Set.compl_eq_univ_sdiff]
  exact hZ'.1.compl.2

variable {B : Type u} [CommRing B] {b : B} {P : Scheme.{u}} (p : P ⟶ Spec (.of B))

/-- The affine case: let `V = Spec C` be étale over `P'` and lie over a chart `Spec A` of `P` and over an affine open subset `Spec D` of `S'`. -/
lemma clopenExt_of_isBoundaryModel {A : Type u} [CommRing A] [Algebra B A] (a : Spec (.of A) ⟶ P) [IsOpenImmersion a]
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B A))) {ι : Type*} [Finite ι] {h : A} {x : ι → A} (H : IsBoundaryModel B b h x) {O : Set P}
    (hO : a ⁻¹' O = (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum A))) {S' P' : Scheme.{u}} {t : S' ⟶ Spec (.of B)} {p' : P' ⟶ S'} {g : P' ⟶ P}
    (hP : IsPullback g p' p t) (ht : Set.range t ⊆ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))) {D : CommRingCat.{u}} (n : Spec D ⟶ S') [IsOpenImmersion n]
    {C : CommRingCat.{u}} (v : Spec C ⟶ P') [Etale v] (hv₁ : Set.range (v ≫ g) ⊆ Set.range a) (hv₂ : Set.range (v ≫ p') ⊆ Set.range n) :
    ClopenExt (Set.univ : Set (Spec C)) (v ⁻¹' (g ⁻¹' O)) := by
  -- the ring `D` over `B`
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (n ≫ t)
  let _ : Algebra B D := φ.hom.toAlgebra
  have hφ' : Spec.map (CommRingCat.ofHom (algebraMap B D)) = n ≫ t := hφ
  have hb : IsUnit (algebraMap B D b) := by
    by_contra hb
    obtain ⟨m, hm, hbm⟩ := exists_max_ideal_of_mem_nonunits hb
    let y : Spec D := (⟨m, hm.isPrime⟩ : PrimeSpectrum D)
    have h₁ : (n ≫ t) y ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) := ht ⟨n y, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rw [← hφ] at h₁
    exact h₁ hbm
  have hQ := isPullback_specMap_tensorProduct (B := B) D A
  rw [hφ', ← ha] at hQ
  let r : Spec (.of (D ⊗[B] A)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[B] D ⊗[B] A).toRingHom)
  let s : Spec (.of (D ⊗[B] A)) ⟶ Spec D := Spec.map (CommRingCat.ofHom (algebraMap D (D ⊗[B] A)))
  have hQ' : IsPullback r s (a ≫ p) (n ≫ t) := hQ
  let m : Spec (.of (D ⊗[B] A)) ⟶ P' := hP.lift (r ≫ a) (s ≫ n) (by rw [Category.assoc, Category.assoc]; exact hQ'.w)
  have hm₁ : m ≫ g = r ≫ a := hP.lift_fst _ _ _
  have hm₂ : m ≫ p' = s ≫ n := hP.lift_snd _ _ _
  have hm : IsOpenImmersion m := by
    let μ : pullback (a ≫ p) (n ≫ t) ⟶ pullback p t := pullback.map (a ≫ p) (n ≫ t) p t a n (𝟙 _) (by simp) (by simp)
    have h₁ : m = hQ'.isoPullback.hom ≫ μ ≫ hP.isoPullback.inv := by
      refine hP.hom_ext ?_ ?_
      · rw [hm₁]
        simp [μ]
      · rw [hm₂]
        simp [μ]
    rw [h₁]
    infer_instance
  -- the map from `Spec C`
  let α : Spec C ⟶ Spec (.of A) := IsOpenImmersion.lift a (v ≫ g) hv₁
  have hα : α ≫ a = v ≫ g := IsOpenImmersion.lift_fac _ _ _
  let δ : Spec C ⟶ Spec D := IsOpenImmersion.lift n (v ≫ p') hv₂
  have hδ : δ ≫ n = v ≫ p' := IsOpenImmersion.lift_fac _ _ _
  let q : Spec C ⟶ Spec (.of (D ⊗[B] A)) := hQ'.lift α δ (by
    rw [reassoc_of% hα, reassoc_of% hδ, hP.w])
  have hq₁ : q ≫ r = α := hQ'.lift_fst _ _ _
  have hq₂ : q ≫ s = δ := hQ'.lift_snd _ _ _
  have hqm : q ≫ m = v := by
    refine hP.hom_ext ?_ ?_
    · rw [Category.assoc, hm₁, reassoc_of% hq₁, hα]
    · rw [Category.assoc, hm₂, reassoc_of% hq₂, hδ]
  have hqe : Etale q := by
    have h₁ : Etale (q ≫ m) := by rw [hqm]; infer_instance
    exact Etale.of_comp q m
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective q
  let _ : Algebra (D ⊗[B] A) C := ψ.hom.toAlgebra
  have hCe : Algebra.Etale (D ⊗[B] A) C := by
    have h₁ : Etale (Spec.map ψ) := by rw [hψ]; exact hqe
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 h₁
  let hC : C := algebraMap (D ⊗[B] A) C ((1 : D) ⊗ₜ[B] h)
  have hset : v ⁻¹' (g ⁻¹' O) = (PrimeSpectrum.basicOpen hC : Set (PrimeSpectrum C)) := by
    have h₁ : v ⁻¹' (g ⁻¹' O) = α ⁻¹' (a ⁻¹' O) := by
      ext y
      have h₂ : g (v y) = a (α y) := by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hα]
      change g (v y) ∈ O ↔ a (α y) ∈ O
      rw [h₂]
    rw [h₁, hO, ← hq₁, ← hψ, ← Spec.map_comp]
    rfl
  rw [hset]
  exact clopenExt_basicOpen hC fun e he ↦ H.existsUnique D C hb (Localization.Away hC) e he

/-- Let `P` be a scheme over `Spec B`, covered by affine schemes `Spec Aᵢ`, and `O` an open subset of `P`, which is in `Spec Aᵢ` the set where `hᵢ` is invertible. If the
`hᵢ` are boundary models over the part of `Spec B` where `b` is invertible, the open and closed subsets extend along `O ×_S S' ⟶ P ×_S S'`, for every `S'` over this part. -/
theorem extendsClopens_of_isBoundaryModel {O : Set P} {κ : Type*} (A : κ → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra B (A i)] (a : ∀ i, Spec (.of (A i)) ⟶ P)
    [∀ i, IsOpenImmersion (a i)] (ha : ∀ i, a i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B (A i)))) (hcov : ∀ y : P, ∃ i, y ∈ Set.range (a i)) {ι : κ → Type*}
    [∀ i, Finite (ι i)] {h : ∀ i, A i} {x : ∀ i, ι i → A i} (H : ∀ i, IsBoundaryModel B b (h i) (x i))
    (hO : ∀ i, a i ⁻¹' O = (PrimeSpectrum.basicOpen (h i) : Set (PrimeSpectrum (A i)))) {S' P' U' : Scheme.{u}} {t : S' ⟶ Spec (.of B)} {p' : P' ⟶ S'} {g : P' ⟶ P}
    (hP : IsPullback g p' p t) (ht : Set.range t ⊆ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))) (j' : U' ⟶ P') [IsOpenImmersion j']
    (hj' : Set.range j' = g ⁻¹' O) : ExtendsClopens j' := by
  refine extendsClopens_of_clopenExt j' fun V ↦ ?_
  have hVe : Etale V.hom := V.prop
  let f : V.left ⟶ P' := V.hom
  rw [hj']
  let 𝓦 : Set (Set V.left) := {W | ∃ W' : V.left.Opens, IsAffineOpen W' ∧ (W' : Set V.left) = W ∧ (∃ i, ∀ w ∈ W, (f ≫ g) w ∈ Set.range (a i)) ∧
    ∃ N : S'.Opens, IsAffineOpen N ∧ ∀ w ∈ W, (f ≫ p') w ∈ N}
  refine clopenExt_univ_of_basis 𝓦 ?_ ?_ ?_
  · rintro W ⟨W', -, rfl, -⟩
    exact W'.isOpen
  · intro y N hN hy
    obtain ⟨i, hi⟩ := hcov ((f ≫ g) y)
    obtain ⟨_, ⟨M, hM, rfl⟩, hyM, -⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((f ≫ p') y)) isOpen_univ
    let N' : Set V.left := N ∩ ((f ≫ g) ⁻¹' Set.range (a i) ∩ (f ≫ p') ⁻¹' M)
    have hN' : IsOpen N' := hN.inter (((a i).isOpenEmbedding.isOpen_range.preimage (f ≫ g).continuous).inter (M.isOpen.preimage (f ≫ p').continuous))
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWN⟩ := V.left.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ N' from ⟨hy, hi, hyM⟩) hN'
    exact ⟨(W : Set V.left), ⟨W, hW, rfl, ⟨i, fun w hw ↦ (hWN hw).2.1⟩, M, hM, fun w hw ↦ (hWN hw).2.2⟩, hyW, fun w hw ↦ (hWN hw).1⟩
  · rintro _ ⟨W, hW, rfl, ⟨i, hi⟩, N, hN, hWN⟩
    let e : Spec Γ(V.left, W) ⟶ V.left := hW.fromSpec
    have hei : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion hW.fromSpec)
    have her : Set.range e = (W : Set V.left) := hW.range_fromSpec
    let n : Spec Γ(S', N) ⟶ S' := hN.fromSpec
    have hni : IsOpenImmersion n := inferInstanceAs (IsOpenImmersion hN.fromSpec)
    have hnr : Set.range n = (N : Set S') := hN.range_fromSpec
    have h₁ := clopenExt_of_isBoundaryModel p (a i) (ha i) (H i) (hO i) hP ht n (e ≫ f) (by
        rintro _ ⟨z, rfl⟩
        rw [Category.assoc, Scheme.Hom.comp_apply]
        exact hi _ (by rw [← her]; exact ⟨z, rfl⟩)) (by
        rintro _ ⟨z, rfl⟩
        rw [Category.assoc, Scheme.Hom.comp_apply, hnr]
        exact hWN _ (by rw [← her]; exact ⟨z, rfl⟩))
    rw [← her]
    refine ClopenExt.of_isOpenEmbedding e.isOpenEmbedding ?_
    have h₂ : (e ≫ f) ⁻¹' (g ⁻¹' O) = e ⁻¹' (f ⁻¹' (g ⁻¹' O)) := by
      ext y
      change (e ≫ f) y ∈ g ⁻¹' O ↔ f (e y) ∈ g ⁻¹' O
      rw [Scheme.Hom.comp_apply]
    rw [h₂] at h₁
    exact h₁

end Scheme

end SGA.SGA1.ExposeXIII
