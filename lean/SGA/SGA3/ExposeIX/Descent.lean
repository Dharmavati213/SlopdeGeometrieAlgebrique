/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Properties

/-!
# SGA 3, Exposé IX, 1.5 b): descent of the notions of §1

* `hom_ext_of_fpqc_local`: two morphisms of `S`-schemes are equal if they are equal locally on `S` for the fpqc
  topology.
* `isSplitBy_sigmaDesc`: a group scheme over a disjoint union which is isomorphic to `D(M)` over each part is
  isomorphic to `D(M)`.
* 1.5 b): `isMultiplicativeType_of_baseChange`, and the versions for tori and for étale morphisms.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H : Grp (Over S)}

section HomExt

/-- Two morphisms of `S`-schemes are equal if they are equal locally on `S` for the fpqc topology. -/
theorem hom_ext_of_fpqc_local {X Y : Over S} {u v : X ⟶ Y}
    (h : ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧
      QuasiCompact f ∧ (Over.pullback (f ≫ U.ι)).map u = (Over.pullback (f ≫ U.ι)).map v) : u = v := by
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨U, S', f, hs, _, _, _, huv⟩ := h (X.hom x)
  refine ⟨X.hom ⁻¹ᵁ U, hs, ?_⟩
  have hY : IsPullback (pullback.fst X.hom (f ≫ U.ι)) (pullback.snd X.hom (f ≫ U.ι))
      X.hom (f ≫ U.ι) := .of_hasPullback _ _
  have hq := hY.of_right' (isPullback_morphismRestrict X.hom U).flip
  set q := (isPullback_morphismRestrict X.hom U).flip.lift (pullback.fst X.hom (f ≫ U.ι))
    (pullback.snd X.hom (f ≫ U.ι) ≫ f) (by rw [hY.w, Category.assoc]) with hqdef
  have hqι : q ≫ (X.hom ⁻¹ᵁ U).ι = pullback.fst X.hom (f ≫ U.ι) :=
    (isPullback_morphismRestrict X.hom U).flip.lift_fst _ _ _
  have h1 : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hq.flip ‹_›
  have h2 : Flat q := MorphismProperty.of_isPullback (P := @Flat) hq.flip ‹_›
  have h3 : QuasiCompact q := MorphismProperty.of_isPullback (P := @QuasiCompact) hq.flip ‹_›
  have : EffectiveEpi q := inferInstance
  rw [← cancel_epi q, reassoc_of% hqι, reassoc_of% hqι]
  have e (w : X ⟶ Y) : pullback.fst X.hom (f ≫ U.ι) ≫ w.left =
      ((Over.pullback (f ≫ U.ι)).map w).left ≫ pullback.fst Y.hom (f ≫ U.ι) :=
    (isPullback_pullback_map_left (f ≫ U.ι) w).w
  rw [e, e, huv]

/-- Two morphisms of `S`-schemes are equal if they are equal after a faithfully flat quasi-compact base change. -/
theorem hom_ext_of_fpqc {S' : Scheme.{u}} (f : S' ⟶ S) [Flat f] [Surjective f] [QuasiCompact f]
    {X Y : Over S} {u v : X ⟶ Y} (h : (Over.pullback f).map u = (Over.pullback f).map v) : u = v := by
  have hY : IsPullback (pullback.fst X.hom f) (pullback.snd X.hom f) X.hom f := .of_hasPullback _ _
  have h1 : Surjective (pullback.fst X.hom f) := MorphismProperty.of_isPullback (P := @Surjective) hY.flip ‹_›
  have h2 : Flat (pullback.fst X.hom f) := MorphismProperty.of_isPullback (P := @Flat) hY.flip ‹_›
  have h3 : QuasiCompact (pullback.fst X.hom f) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hY.flip ‹_›
  have : EffectiveEpi (pullback.fst X.hom f) := inferInstance
  ext1
  rw [← cancel_epi (pullback.fst X.hom f)]
  have e (w : X ⟶ Y) : pullback.fst X.hom f ≫ w.left =
      ((Over.pullback f).map w).left ≫ pullback.fst Y.hom f := (isPullback_pullback_map_left f w).w
  rw [e, e, h]

/-- Being a homomorphism of group schemes can be checked locally for the fpqc topology. -/
theorem isMonHom_of_fpqc_local {u : G.X ⟶ H.X}
    (h : ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧
      QuasiCompact f ∧ IsMonHom (M := ((GroupScheme.baseChange (f ≫ U.ι)).obj G).X)
        (N := ((GroupScheme.baseChange (f ≫ U.ι)).obj H).X) ((Over.pullback (f ≫ U.ι)).map u)) :
    IsMonHom u where
  one_hom := hom_ext_of_fpqc_local fun s ↦ by
    obtain ⟨U, S', f, hs, h1, h2, h3, h4⟩ := h s
    refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
    have e : η[H.X] = 1 := by rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have e' : η[G.X] = 1 := by rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [e, e', Functor.map_comp]
    refine (congrArg (· ≫ (Over.pullback (f ≫ U.ι)).map u)
      (Functor.map_one (F := Over.pullback (f ≫ U.ι)) (X := 𝟙_ (Over S)) (M := G.X))).trans ?_
    refine Eq.trans ?_ (Functor.map_one (F := Over.pullback (f ≫ U.ι)) (X := 𝟙_ (Over S))
      (M := H.X)).symm
    exact MonObj.one_comp (M := ((GroupScheme.baseChange (f ≫ U.ι)).obj G).X)
      (N := ((GroupScheme.baseChange (f ≫ U.ι)).obj H).X) _
  mul_hom := hom_ext_of_fpqc_local fun s ↦ by
    obtain ⟨U, S', f, hs, h1, h2, h3, h4⟩ := h s
    refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
    have e : μ[G.X] = fst G.X G.X * snd G.X G.X := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have e' : (u ⊗ₘ u) ≫ μ[H.X] = (fst G.X G.X ≫ u) * (snd G.X G.X ≫ u) := by
      rw [Hom.mul_def]
      congr 1
    rw [e, e', Functor.map_comp]
    refine (congrArg (· ≫ (Over.pullback (f ≫ U.ι)).map u)
      (Functor.map_mul (F := Over.pullback (f ≫ U.ι)) (fst G.X G.X) (snd G.X G.X))).trans ?_
    refine Eq.trans ?_ (Functor.map_mul (F := Over.pullback (f ≫ U.ι)) (fst G.X G.X ≫ u)
      (snd G.X G.X ≫ u)).symm
    refine (MonObj.mul_comp (M := ((GroupScheme.baseChange (f ≫ U.ι)).obj G).X)
      (N := ((GroupScheme.baseChange (f ≫ U.ι)).obj H).X) _ _ _).trans ?_
    rw [Functor.map_comp, Functor.map_comp]
    rfl

end HomExt

section Sigma

variable {J : Type u} (W : J → Scheme.{u})

/-- Let `X` be a scheme over a disjoint union of schemes `Wᵢ`. Morphisms from the parts of `X` over the `Wᵢ` glue. -/
lemma exists_glue_sigma {X Y : Scheme.{u}} (p : X ⟶ ∐ W)
    (φ : ∀ i, pullback p (Sigma.ι W i) ⟶ Y) :
    ∃ ψ : X ⟶ Y, ∀ i, pullback.fst p (Sigma.ι W i) ≫ ψ = φ i := by
  let 𝒰 : X.OpenCover := (sigmaOpenCover W).pullback₁ p
  have key (i j : J) : pullback.fst (pullback.fst p (Sigma.ι W i)) (pullback.fst p (Sigma.ι W j)) ≫ φ i =
      pullback.snd (pullback.fst p (Sigma.ι W i)) (pullback.fst p (Sigma.ι W j)) ≫ φ j := by
    by_cases hij : i = j
    · subst hij
      have : pullback.fst (pullback.fst p (Sigma.ι W i)) (pullback.fst p (Sigma.ι W i)) =
          pullback.snd (pullback.fst p (Sigma.ι W i)) (pullback.fst p (Sigma.ι W i)) := by
        rw [← cancel_mono (pullback.fst p (Sigma.ι W i)), pullback.condition]
      rw [this]
    · have : IsEmpty (pullback (Sigma.ι W i) (Sigma.ι W j) : Scheme) :=
        isEmpty_pullback_sigmaι_of_ne W hij
      let k : pullback (pullback.fst p (Sigma.ι W i)) (pullback.fst p (Sigma.ι W j)) ⟶
          pullback (Sigma.ι W i) (Sigma.ι W j) :=
        pullback.lift (pullback.fst _ _ ≫ pullback.snd p (Sigma.ι W i))
          (pullback.snd _ _ ≫ pullback.snd p (Sigma.ι W j)) (by
            rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition]
            exact pullback.condition_assoc p)
      have : IsEmpty (pullback (pullback.fst p (Sigma.ι W i)) (pullback.fst p (Sigma.ι W j)) : Scheme) :=
        Function.isEmpty k
      exact (isInitialOfIsEmpty (X := pullback (pullback.fst p (Sigma.ι W i))
        (pullback.fst p (Sigma.ι W j)))).hom_ext _ _
  exact ⟨Scheme.Cover.glueMorphisms 𝒰 φ key, fun i ↦ Scheme.Cover.ι_glueMorphisms 𝒰 φ key i⟩

/-- A group scheme over a disjoint union which is isomorphic to `D(M)` over each part is isomorphic to `D(M)`. -/
theorem isSplitBy_of_sigma (A : Grp (Over (∐ W))) (M : Type u) [CommGroup M]
    (h : ∀ i, IsSplitBy ((GroupScheme.baseChange (Sigma.ι W i)).obj A) M) : IsSplitBy A M := by
  let D : Grp (Over (∐ W)) := Grp.mk (diagonalizableGroup (∐ W) M)
  let e (i : J) : (GroupScheme.baseChange (Sigma.ι W i)).obj A ≅
      (GroupScheme.baseChange (Sigma.ι W i)).obj D :=
    (h i).some ≪≫ (baseChangeDiagonalizableGroupIso (Sigma.ι W i)).symm
  let ε (i : J) : pullback A.X.hom (Sigma.ι W i) ⟶ pullback D.X.hom (Sigma.ι W i) :=
    (e i).hom.hom.hom.left
  have hε (i : J) : ε i ≫ pullback.snd D.X.hom (Sigma.ι W i) = pullback.snd A.X.hom (Sigma.ι W i) :=
    Over.w (e i).hom.hom.hom
  let φ (i : J) : pullback A.X.hom (Sigma.ι W i) ⟶ D.X.left := ε i ≫ pullback.fst D.X.hom (Sigma.ι W i)
  obtain ⟨ψ, hψ⟩ := exists_glue_sigma W A.X.hom φ
  have hw : ψ ≫ D.X.hom = A.X.hom := by
    refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ A.X.hom) _ _ fun (i : J) ↦ ?_
    change pullback.fst A.X.hom (Sigma.ι W i) ≫ ψ ≫ D.X.hom = pullback.fst A.X.hom (Sigma.ι W i) ≫ A.X.hom
    rw [reassoc_of% (hψ i), Category.assoc, pullback.condition, reassoc_of% (hε i), pullback.condition]
  let u : A.X ⟶ D.X := Over.homMk ψ hw
  have hu (i : J) : (Over.pullback (Sigma.ι W i)).map u = (e i).hom.hom.hom := by
    ext1
    refine pullback.hom_ext ?_ ?_
    · have h1 := (isPullback_pullback_map_left (Sigma.ι W i) u).w
      exact h1.symm.trans (hψ i)
    · exact (Over.w ((Over.pullback (Sigma.ι W i)).map u)).trans (Over.w (e i).hom.hom.hom).symm
  have hcov (x : ↥(∐ W)) : ∃ (U : (∐ W).Opens) (i : J) (f : W i ⟶ U),
      x ∈ U ∧ Flat f ∧ Surjective f ∧ QuasiCompact f ∧ Sigma.ι W i = f ≫ U.ι := by
    obtain ⟨i, y, rfl⟩ : ∃ (i : J) (y : W i), Sigma.ι W i y = x := (sigmaOpenCover W).exists_eq x
    exact ⟨(Sigma.ι W i).opensRange, i, (Sigma.ι W i).isoOpensRange.hom,
      ⟨y, rfl⟩, inferInstance, inferInstance, inferInstance,
      (Scheme.Hom.isoOpensRange_hom_ι _).symm⟩
  have hmon : IsMonHom u := isMonHom_of_fpqc_local fun x ↦ by
    obtain ⟨U, i, f, hx, h1, h2, h3, h4⟩ := hcov x
    refine ⟨U, W i, f, hx, h1, h2, h3, ?_⟩
    generalize f ≫ U.ι = k at h4 ⊢
    subst h4
    rw [hu]
    exact (e i).hom.hom.isMonHom_hom
  have hiso : IsIso u.left := by
    refine of_fpqc_local (P := MorphismProperty.isomorphisms Scheme.{u}) u fun x ↦ ?_
    obtain ⟨U, i, f, hx, h1, h2, h3, h4⟩ := hcov x
    refine ⟨U, W i, f, hx, h1, h2, h3, ?_⟩
    generalize f ≫ U.ι = k at h4 ⊢
    subst h4
    rw [hu, MorphismProperty.isomorphisms.iff]
    exact inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (e i))).hom)
  have : IsIso ((Over.forget (∐ W)).map u) := hiso
  have : IsIso u := isIso_of_reflects_iso u (Over.forget _)
  exact ⟨Grp.mkIso' (asIso u)⟩

/-- If the base changes of `G` to the schemes `Wᵢ` are isomorphic to `D(M)`, so is its base change to their disjoint
union. -/
theorem isSplitBy_sigmaDesc (k : ∀ i, W i ⟶ S) (M : Type u) [CommGroup M]
    (h : ∀ i, IsSplitBy ((GroupScheme.baseChange (k i)).obj G) M) :
    IsSplitBy ((GroupScheme.baseChange (Sigma.desc k)).obj G) M :=
  isSplitBy_of_sigma W _ M fun i ↦ (h i).baseChange_of_eq (Sigma.ι_desc _ _)

end Sigma

section Iso

lemma IsMultiplicativeType.of_iso (h : IsMultiplicativeType G) (e : H ≅ G) : IsMultiplicativeType H := fun s ↦ by
  obtain ⟨U, S', f, hs, h1, h2, h3, h4⟩ := h s
  exact ⟨U, S', f, hs, h1, h2, h3, h4.of_iso ((GroupScheme.baseChange _).mapIso e)⟩

lemma IsMultiplicativeType.of_comp' {T T' : Scheme.{u}} {f : T ⟶ S} {g : T' ⟶ T}
    (h : IsMultiplicativeType ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)))
    {k : T' ⟶ S} (hk : g ≫ f = k) : IsMultiplicativeType ((GroupScheme.baseChange k).obj G) := by
  subst hk
  exact h.of_iso (GroupScheme.baseChangeComp f g G)

lemma IsMultiplicativeType.baseChange_of_eq {T T' : Scheme.{u}} {k : T' ⟶ S}
    (h : IsMultiplicativeType ((GroupScheme.baseChange k).obj G)) {f : T ⟶ S} {g : T' ⟶ T}
    (hk : g ≫ f = k) :
    IsMultiplicativeType ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)) := by
  subst hk
  exact h.of_iso (GroupScheme.baseChangeComp f g G).symm

/-- Being of multiplicative type is local for the Zariski topology. -/
theorem isMultiplicativeType_of_local
    (h : ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsMultiplicativeType ((GroupScheme.baseChange U.ι).obj G)) :
    IsMultiplicativeType G := fun s ↦ by
  obtain ⟨V, hs, hV⟩ := h s
  obtain ⟨U, S', f, hs', h1, h2, h3, h4⟩ := hV ⟨s, hs⟩
  refine ⟨V.ι ''ᵁ U, S', f ≫ (V.ι.isoImage U).hom, ⟨⟨s, hs⟩, hs', rfl⟩, inferInstance, inferInstance,
    inferInstance, ?_⟩
  refine h4.of_comp' ?_
  rw [Category.assoc, Category.assoc, Scheme.Hom.isoImage_hom_ι]

end Iso

section Descent

/-- Let `f : T ⟶ S` be faithfully flat and quasi-compact, with `S` affine. If `G_T` is of multiplicative type, and of
the same type `M` at all points, there is a faithfully flat and quasi-compact morphism `W ⟶ S` such that `G_W` is
isomorphic to `D(M)`. -/
theorem exists_isSplitBy_of_forall_hasType {T : Scheme.{u}} (f : T ⟶ S) [IsAffine S] [Flat f]
    [Surjective f] [QuasiCompact f] (h : IsMultiplicativeType ((GroupScheme.baseChange f).obj G))
    {M : Type u} [CommGroup M] (hM : ∀ t : T, HasType ((GroupScheme.baseChange f).obj G) t M) :
    ∃ (W : Scheme.{u}) (k : W ⟶ S), Flat k ∧ Surjective k ∧ QuasiCompact k ∧
      IsSplitBy ((GroupScheme.baseChange k).obj G) M := by
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace f
  have h' (t : T) : ∃ (B : T.Opens) (W : Scheme.{u}) (g : W ⟶ B), t ∈ B ∧ IsAffineOpen B ∧ Flat g ∧
      Surjective g ∧ QuasiCompact g ∧ IsSplitBy ((GroupScheme.baseChange (g ≫ B.ι ≫ f)).obj G) M := by
    obtain ⟨U, S', g, hs, h1, h2, h3, N, _, hN⟩ := h t
    obtain ⟨_, ⟨(B : T.Opens), hB, rfl⟩, htB, hBU⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hs U.isOpen
    have hBU' : B ≤ U := hBU
    refine ⟨B, pullback g (T.homOfLE hBU'), pullback.snd _ _, htB, hB, inferInstance, inferInstance,
      inferInstance, ?_⟩
    have hN' : IsSplitBy ((GroupScheme.baseChange (g ≫ U.ι)).obj ((GroupScheme.baseChange f).obj G)) N := hN
    obtain ⟨y, hy⟩ := g.surjective ⟨t, hs⟩
    have ht := hN'.hasType y
    rw [Scheme.Hom.comp_apply, hy] at ht
    obtain ⟨e⟩ := ht.unique (hM t)
    refine ((hN'.of_mulEquiv e).of_comp' rfl).of_comp (pullback.fst g (T.homOfLE hBU')) ?_
    rw [Category.assoc, pullback.condition_assoc, Scheme.homOfLE_ι_assoc]
  choose B W g htB hB h1 h2 h3 hW using h'
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ (B t : Set T)) (fun t ↦ (B t).isOpen)
    fun t _ ↦ Set.mem_iUnion.mpr ⟨t, htB t⟩
  let W' (t : s) : Scheme.{u} := W t
  let k (t : s) : W' t ⟶ S := g t ≫ (B t).ι ≫ f
  have (t : s) : CompactSpace (W' t) := by
    have : IsAffine (B t.1) := hB t
    exact QuasiCompact.compactSpace_of_compactSpace (g t)
  refine ⟨∐ W', Sigma.desc k, ?_, ⟨fun x ↦ ?_⟩, ?_, isSplitBy_sigmaDesc W' k M fun t ↦ hW t⟩
  · infer_instance
  · obtain ⟨t, rfl⟩ := f.surjective x
    obtain ⟨t', ht', htB'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
    obtain ⟨y, hy⟩ := (g t').surjective ⟨t, htB'⟩
    refine ⟨Sigma.ι W' ⟨t', ht'⟩ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    change f ((B t').ι (g t' y)) = f t
    rw [hy]
    rfl
  · have : CompactSpace ↥(∐ W') := (sigmaMk W').compactSpace
    exact quasiCompact_of_compactSpace _

/-- IX.1.5 b): let `f : T ⟶ S` be faithfully flat and quasi-compact. If `G_T` is of multiplicative type, so is `G`. -/
theorem isMultiplicativeType_of_baseChange {T : Scheme.{u}} (f : T ⟶ S) [Flat f] [Surjective f]
    [QuasiCompact f] (h : IsMultiplicativeType ((GroupScheme.baseChange f).obj G)) :
    IsMultiplicativeType G := by
  intro s
  obtain ⟨t, rfl⟩ := f.surjective s
  obtain ⟨M, _, hM⟩ := h.exists_hasType t
  have hopen : IsOpen {s : S | HasType G s M} := by
    rw [← (Flat.isQuotientMap_of_surjective f).isOpen_preimage]
    convert (h.isClopen_hasType M).2 using 1
    ext t
    exact (hasType_baseChange_iff f t).symm
  obtain ⟨_, ⟨(A : S.Opens), hA, rfl⟩, htA, hAM⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show f t ∈ {s : S | HasType G s M} from (hasType_baseChange_iff f t).mp hM) hopen
  have : IsAffine A := hA
  let f' : pullback f A.ι ⟶ A := pullback.snd f A.ι
  have e : pullback.fst f A.ι ≫ f = f' ≫ A.ι := pullback.condition
  have hG : IsMultiplicativeType ((GroupScheme.baseChange f').obj ((GroupScheme.baseChange A.ι).obj G)) := by
    exact (h.baseChange (pullback.fst f A.ι)).of_comp' rfl |>.baseChange_of_eq e.symm
  obtain ⟨W, k, h1, h2, h3, h4⟩ := exists_isSplitBy_of_forall_hasType (M := M) f' hG fun t' ↦ by
    rw [hasType_baseChange_iff, hasType_baseChange_iff]
    exact hAM (f' t').2
  exact ⟨A, W, k, htA, h1, h2, h3, (h4.of_comp' rfl).isDiagonalizable⟩

/-- Being of multiplicative type is local for the fpqc topology. -/
theorem isMultiplicativeType_of_fpqc_local
    (h : ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧
      QuasiCompact f ∧ IsMultiplicativeType ((GroupScheme.baseChange (f ≫ U.ι)).obj G)) :
    IsMultiplicativeType G :=
  isMultiplicativeType_of_local fun s ↦ by
    obtain ⟨U, S', f, hs, _, _, _, h4⟩ := h s
    exact ⟨U, hs, isMultiplicativeType_of_baseChange f (h4.baseChange_of_eq rfl)⟩

/-- A group scheme which is locally of multiplicative type for the fpqc topology has at every point a neighbourhood
`U` and an fpqc morphism `S' ⟶ U` with `G_{S'}` locally diagonalizable; conversely such a group is of
multiplicative type. So in IX.1.1 one may ask that `G_{S'}` be locally diagonalizable. -/
theorem isMultiplicativeType_iff_locallyDiagonalizable : IsMultiplicativeType G ↔
    ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧
      QuasiCompact f ∧ IsLocallyDiagonalizable ((GroupScheme.baseChange (f ≫ U.ι)).obj G) := by
  refine ⟨fun h s ↦ ?_, fun h ↦ isMultiplicativeType_of_fpqc_local fun s ↦ ?_⟩
  · obtain ⟨U, S', f, hs, h1, h2, h3, h4⟩ := h s
    exact ⟨U, S', f, hs, h1, h2, h3, isLocallyDiagonalizable_of_isDiagonalizable h4⟩
  · obtain ⟨U, S', f, hs, h1, h2, h3, h4⟩ := h s
    exact ⟨U, S', f, hs, h1, h2, h3,
      (isLocallyIsotrivial_of_isLocallyDiagonalizable h4).isQuasiIsotrivial.isMultiplicativeType⟩

/-- IX.1.3: a torus is a group of multiplicative type whose types are the groups `ℤ ^ r`. -/
theorem isTorus_iff : IsTorus G ↔ IsMultiplicativeType G ∧
    ∀ s : S, ∃ r : ℕ, HasType G s (Multiplicative (ULift.{u} (Fin r) → ℤ)) := by
  refine ⟨fun h ↦ ⟨h.isMultiplicativeType, fun s ↦ ?_⟩, fun ⟨h, hr⟩ s ↦ ?_⟩
  · obtain ⟨U, S', f, r, hs, _, _, _, hG⟩ := h s
    obtain ⟨y, hy⟩ := f.surjective ⟨s, hs⟩
    have := hG.hasType y
    rw [Scheme.Hom.comp_apply, hy] at this
    exact ⟨r, this⟩
  · obtain ⟨U, S', f, hs, h1, h2, h3, M, _, hM⟩ := h s
    have hM' : IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj G) M := hM
    obtain ⟨r, hr⟩ := hr s
    obtain ⟨y, hy⟩ := f.surjective ⟨s, hs⟩
    have := hM'.hasType y
    rw [Scheme.Hom.comp_apply, hy] at this
    obtain ⟨e⟩ := this.unique hr
    exact ⟨U, S', f, r, hs, h1, h2, h3, hM'.of_mulEquiv e⟩

/-- IX.1.5 b): let `f : T ⟶ S` be faithfully flat and quasi-compact. If `G_T` is a torus, so is `G`. -/
theorem isTorus_of_baseChange {T : Scheme.{u}} (f : T ⟶ S) [Flat f] [Surjective f]
    [QuasiCompact f] (h : IsTorus ((GroupScheme.baseChange f).obj G)) : IsTorus G := by
  rw [isTorus_iff] at h ⊢
  refine ⟨isMultiplicativeType_of_baseChange f h.1, fun s ↦ ?_⟩
  obtain ⟨t, rfl⟩ := f.surjective s
  obtain ⟨r, hr⟩ := h.2 t
  exact ⟨r, (hasType_baseChange_iff f t).mp hr⟩

/-- IX.1.5 b): let `f : T ⟶ S` be étale and surjective. If `G_T` is quasi-isotrivial, so is `G`. -/
theorem isQuasiIsotrivial_of_baseChange {T : Scheme.{u}} (f : T ⟶ S) [Etale f] [Surjective f]
    (h : IsQuasiIsotrivial ((GroupScheme.baseChange f).obj G)) : IsQuasiIsotrivial G := by
  obtain ⟨S', g, _, _, hG⟩ := h
  refine ⟨S', g ≫ f, inferInstance, inferInstance, fun x ↦ ?_⟩
  obtain ⟨U, hx, hU⟩ := hG x
  exact ⟨U, hx, ((hU.of_comp' rfl).of_comp' rfl).baseChange_of_eq (Category.assoc _ _ _).symm⟩

/-- IX.1.5 b): let `f : T ⟶ S` be finite, étale and surjective. If `G_T` is isotrivial, so is `G`. -/
theorem isIsotrivial_of_baseChange {T : Scheme.{u}} (f : T ⟶ S) [Etale f] [IsFinite f] [Surjective f]
    (h : IsIsotrivial ((GroupScheme.baseChange f).obj G)) : IsIsotrivial G := by
  obtain ⟨S', g, _, _, _, hG⟩ := h
  exact ⟨S', g ≫ f, inferInstance, inferInstance, inferInstance, hG.of_comp' rfl⟩

/-- IX.1.5 a): being quasi-isotrivial is stable under base change. -/
theorem IsQuasiIsotrivial.baseChange (h : IsQuasiIsotrivial G) {T : Scheme.{u}} (f : T ⟶ S) :
    IsQuasiIsotrivial ((GroupScheme.baseChange f).obj G) := by
  obtain ⟨S', g, _, _, hG⟩ := h
  refine ⟨pullback g f, pullback.snd g f, inferInstance, inferInstance, fun x ↦ ?_⟩
  obtain ⟨U, hx, hU⟩ := hG (pullback.fst g f x)
  refine ⟨pullback.fst g f ⁻¹ᵁ U, hx, IsDiagonalizable.baseChange_of_eq
    (k := (pullback.fst g f ∣_ U) ≫ U.ι ≫ g) ?_ ?_ |>.baseChange_of_eq rfl⟩
  · exact (hU.of_comp' rfl).of_comp _ rfl
  · rw [morphismRestrict_ι_assoc, pullback.condition, Category.assoc]

/-- IX.1.5 a): being isotrivial is stable under base change. -/
theorem IsIsotrivial.baseChange (h : IsIsotrivial G) {T : Scheme.{u}} (f : T ⟶ S) :
    IsIsotrivial ((GroupScheme.baseChange f).obj G) := by
  obtain ⟨S', g, _, _, _, hG⟩ := h
  exact ⟨pullback g f, pullback.snd g f, inferInstance, inferInstance, inferInstance,
    (hG.of_comp (pullback.fst g f) pullback.condition).baseChange_of_eq rfl⟩

end Descent

end SGA.SGA3.ExposeIX
