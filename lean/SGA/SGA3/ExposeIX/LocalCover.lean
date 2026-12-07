/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Loci
import SGA.SGA3.ExposeX.QuotientDescent

/-!
# The local form of homomorphisms of groups of multiplicative type

* `HasLocalSections.trans`: "having sections locally for the fpqc topology" is stable under composition.
* `HasForm u v`: the homomorphism `u` is isomorphic to `D(v)`.
* `exists_form_cover`: let `u : G ⟶ H` be a homomorphism of groups of multiplicative type, with `H` of finite type. There is a disjoint
  union `∐ W i` over `S`, with sections locally for the fpqc topology, such that `u` is isomorphic to some `D(v i)` over every `W i`.
* `of_sigma`: a property of morphisms over a disjoint union can be checked over the parts.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H : Grp (Over S)} {M N : Type u} [CommGroup M] [CommGroup N]

section Trans

/-- "Having sections locally for the fpqc topology" is stable under composition. -/
theorem _root_.SGA.SGA3.ExposeX.HasLocalSections.trans {P : Over S} (hP : HasLocalSections P) {Q : Over P.left}
    (hQ : HasLocalSections Q) : HasLocalSections (Over.mk (Q.hom ≫ P.hom)) := fun s ↦ by
  obtain ⟨U, B, f, σ, hs, _, _, _, hσ⟩ := hP s
  obtain ⟨_, ⟨(A : S.Opens), hA, rfl⟩, hsA, hAU⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hs U.isOpen
  have hAU' : A ≤ U := hAU
  let g : pullback f (S.homOfLE hAU') ⟶ A := pullback.snd f (S.homOfLE hAU')
  let σ' : pullback f (S.homOfLE hAU') ⟶ P.left := pullback.fst f (S.homOfLE hAU') ≫ σ
  have hσ' : σ' ≫ P.hom = g ≫ A.ι := by
    rw [Category.assoc, hσ, pullback.condition_assoc, Scheme.homOfLE_ι]
  have : IsAffine A := hA
  have : CompactSpace (pullback f (S.homOfLE hAU') : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace g
  choose V C h τ hV h1 h2 h3 hτ using fun b : (pullback f (S.homOfLE hAU') : Scheme.{u}) ↦ hQ (σ' b)
  have h' (b : (pullback f (S.homOfLE hAU') : Scheme.{u})) : ∃ D : (pullback f (S.homOfLE hAU')).Opens,
      IsAffineOpen D ∧ b ∈ D ∧ D ≤ σ' ⁻¹ᵁ V b := by
    obtain ⟨_, ⟨(D : (pullback f (S.homOfLE hAU')).Opens), hD, rfl⟩, hbD, hDV⟩ :=
      (pullback f (S.homOfLE hAU')).isBasis_affineOpens.exists_subset_of_mem_open (show b ∈ σ' ⁻¹ᵁ V b from hV b)
        (σ' ⁻¹ᵁ V b).isOpen
    exact ⟨D, hD, hbD, hDV⟩
  choose D hD hbD hDV using h'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b ↦ (D b : Set (pullback f (S.homOfLE hAU') : Scheme.{u})))
    (fun b ↦ (D b).isOpen) fun b _ ↦ Set.mem_iUnion.mpr ⟨b, hbD b⟩
  let r (b : t) : (D b : Scheme.{u}) ⟶ V b := σ'.resLE (V b) (D b) (hDV b)
  have hr (b : t) : r b ≫ (V b).ι = (D b).ι ≫ σ' := Scheme.Hom.resLE_comp_ι _ _
  let E (b : t) : Scheme.{u} := pullback (h b) (r b)
  let k (b : t) : E b ⟶ A := pullback.snd (h b) (r b) ≫ (D b).ι ≫ g
  have (b : t) : CompactSpace (E b) := by
    have : IsAffine (D b) := hD b
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd (h b) (r b))
  refine ⟨A, ∐ E, Sigma.desc k, Sigma.desc fun b ↦ pullback.fst (h b) (r b) ≫ τ b, hsA, ?_, ⟨fun a ↦ ?_⟩, ?_, ?_⟩
  · infer_instance
  · obtain ⟨b, rfl⟩ := g.surjective a
    obtain ⟨b', hb', hbb'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ b))
    obtain ⟨y, hy⟩ := (pullback.snd (h b') (r ⟨b', hb'⟩)).surjective ⟨b, hbb'⟩
    refine ⟨Sigma.ι E ⟨b', hb'⟩ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    change g ((D b').ι (pullback.snd (h b') (r ⟨b', hb'⟩) y)) = g b
    rw [hy]
    rfl
  · have : CompactSpace ↥(∐ E) := (sigmaMk E).compactSpace
    exact quasiCompact_of_compactSpace _
  · refine Sigma.hom_ext _ _ fun b ↦ ?_
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc]
    change (pullback.fst (h b) (r b) ≫ τ b) ≫ Q.hom ≫ P.hom = (pullback.snd (h b) (r b) ≫ (D b).ι ≫ g) ≫ A.ι
    rw [Category.assoc, reassoc_of% (hτ b), pullback.condition_assoc, reassoc_of% (hr b), hσ', Category.assoc, Category.assoc]

end Trans

section Sigma

/-- A property of morphisms over a disjoint union can be checked over the parts. -/
theorem of_sigma {p : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget p]
    [p.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {J : Type u} (W : J → Scheme.{u}) {X Y : Over (∐ W)} (w : X ⟶ Y)
    (h : ∀ i, p ((Over.pullback (Sigma.ι W i)).map w).left) : p w.left := by
  refine of_fpqc_local w fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ : ∃ (i : J) (y : W i), Sigma.ι W i y = x := (sigmaOpenCover W).exists_eq x
  refine ⟨(Sigma.ι W i).opensRange, W i, (Sigma.ι W i).isoOpensRange.hom, ⟨y, rfl⟩, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Scheme.Hom.isoOpensRange_hom_ι]
  exact h i

end Sigma

section Form

/-- The homomorphism `u` is isomorphic to `D(v)`. -/
def HasForm (u : G ⟶ H) (v : N →* M) : Prop :=
  ∃ (α : G ≅ Grp.mk (diagonalizableGroup S M)) (β : H ≅ Grp.mk (diagonalizableGroup S N)),
    u = α.hom ≫ Grp.ofHom (diagonalizableMap S v) ≫ β.inv

variable {u : G ⟶ H} {v : N →* M}

lemma HasForm.of_comp' {T T' : Scheme.{u}} {f : T ⟶ S} {g : T' ⟶ T}
    (h : HasForm ((GroupScheme.baseChange g).map ((GroupScheme.baseChange f).map u)) v) {k : T' ⟶ S} (hk : g ≫ f = k) :
    HasForm ((GroupScheme.baseChange k).map u) v := by
  subst hk
  obtain ⟨α, β, h⟩ := h
  refine ⟨GroupScheme.baseChangeComp f g G ≪≫ α, GroupScheme.baseChangeComp f g H ≪≫ β, ?_⟩
  have h1 := GroupScheme.baseChangeComp_naturality f g u
  rw [← Iso.eq_comp_inv] at h1
  rw [h1, h]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]

lemma HasForm.baseChange_of_eq {T T' : Scheme.{u}} {k : T' ⟶ S} (h : HasForm ((GroupScheme.baseChange k).map u) v) {f : T ⟶ S}
    {g : T' ⟶ T} (hk : g ≫ f = k) : HasForm ((GroupScheme.baseChange g).map ((GroupScheme.baseChange f).map u)) v := by
  subst hk
  obtain ⟨α, β, h⟩ := h
  refine ⟨(GroupScheme.baseChangeComp f g G).symm ≪≫ α, (GroupScheme.baseChangeComp f g H).symm ≪≫ β, ?_⟩
  have h1 := GroupScheme.baseChangeComp_naturality f g u
  rw [← Iso.inv_comp_eq] at h1
  rw [← h1, h]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]

/-- Let `u : G ⟶ H` be a homomorphism of groups of multiplicative type, with `H` of finite type. There is a disjoint union `∐ W i` over
`S`, with sections locally for the fpqc topology, such that `u` is isomorphic to some `D(v i)` over every `W i`. -/
theorem exists_form_cover (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H) :
    ∃ (J : Type u) (W : J → Scheme.{u}) (k : ∀ i, W i ⟶ S) (M N : J → Type u) (_ : ∀ i, CommGroup (M i))
      (_ : ∀ i, CommGroup (N i)) (v : ∀ i, N i →* M i), HasLocalSections (Over.mk (Sigma.desc k)) ∧
        ∀ i, Group.FG (N i) ∧ HasForm ((GroupScheme.baseChange (k i)).map u) (v i) := by
  choose U S' f M N hM hN hs h1 h2 h3 hMs hNs using fun s ↦ hG.exists_common_splitting hH s
  have hne (s : S) : Nonempty (S' s) := by
    obtain ⟨y, -⟩ := (f s).surjective ⟨s, hs s⟩
    exact ⟨y⟩
  have hfg (s : S) : Group.FG (N s) := (hNs s).fg
  choose V hV v hv using fun (s : S) (x : S' s) ↦ exists_local_form_of_isSplitBy (hMs s) (hNs s)
    ((GroupScheme.baseChange (f s ≫ (U s).ι)).map u) x
  let J : Type u := Σ s : S, S' s
  let W (i : J) : Scheme.{u} := V i.1 i.2
  let k (i : J) : W i ⟶ S := (V i.1 i.2).ι ≫ f i.1 ≫ (U i.1).ι
  let P : Over S := Over.mk (Sigma.desc fun s ↦ f s ≫ (U s).ι)
  have hP : HasLocalSections P := fun s ↦ ⟨U s, S' s, f s, Sigma.ι S' s, hs s, h1 s, h2 s, h3 s, Sigma.ι_desc _ _⟩
  let Q : Over P.left := Over.mk (Sigma.desc fun i : J ↦ (V i.1 i.2).ι ≫ Sigma.ι S' i.1 : ∐ W ⟶ ∐ S')
  have hQe : Etale Q.hom := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i ↦ inferInstance
  have hQs : Surjective Q.hom := ⟨fun y ↦ by
    obtain ⟨s, x, rfl⟩ : ∃ (s : S) (x : S' s), Sigma.ι S' s x = y := (sigmaOpenCover S').exists_eq y
    let w : W ⟨s, x⟩ := ⟨x, hV s x⟩
    refine ⟨Sigma.ι W ⟨s, x⟩ w, ?_⟩
    have e1 : Sigma.ι W ⟨s, x⟩ ≫ Q.hom = (V s x).ι ≫ Sigma.ι S' s := Sigma.ι_desc _ _
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($e1 w)⟩
  have hQ : HasLocalSections Q := hasLocalSections_of_flat
  refine ⟨J, W, k, fun i ↦ M i.1, fun i ↦ N i.1, fun i ↦ hM i.1, fun i ↦ hN i.1, fun i ↦ v i.1 i.2, ?_, fun i ↦ ⟨hfg i.1, ?_⟩⟩
  · have e : Sigma.desc k = Q.hom ≫ P.hom := by
      refine Sigma.hom_ext _ _ fun i ↦ ?_
      rw [Sigma.ι_desc]
      change _ = Sigma.ι W i ≫ (Sigma.desc fun i : J ↦ (V i.1 i.2).ι ≫ Sigma.ι S' i.1) ≫ Sigma.desc fun s ↦ f s ≫ (U s).ι
      rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
    rw [e]
    exact hP.trans hQ
  · obtain ⟨α, β, h⟩ := hv i.1 i.2 (V i.1 i.2) (V i.1 i.2).ι (by rw [Scheme.Opens.range_ι])
    exact HasForm.of_comp' ⟨α, β, h⟩ rfl

end Form

end SGA.SGA3.ExposeIX
