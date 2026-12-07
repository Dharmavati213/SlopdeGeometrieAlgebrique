/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.MaximalTori

/-!
# SGA 3, Exposé XII, 1.7 b), c) and 1.10: maximal tori exist locally, are conjugate locally, and form a scheme

Let `G` be a smooth affine group over `S`.

* `locallyConstant_reductiveRank_tfae`: 1.7 b). The reductive rank is locally constant iff `G` has a maximal torus locally for the étale topology, iff it
  has one locally for the topology fpqc.
* `isEtaleLocallyConjugate_of_isMaximalTorus`: 1.7 c). Two maximal tori are conjugate locally for the étale topology.
* `exists_maximalTorusScheme`: 1.10. If the reductive rank is locally constant, the functor of the maximal tori is represented by a scheme which is
  smooth, separated and of finite type over `S`.

The implication "maximal tori exist locally ⇒ the rank is locally constant", and the statements 1.7 c) and 1.10, use Borel's theorem, as in SGA. Here it
is the hypothesis `MaximalToriConjugateStatement`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S} [IsAffineHom G.X.hom] [Smooth G.X.hom]

section Existence

/-- XII 1.7 b), (i) ⇒ (ii): if the reductive rank is constant near `s`, then `G` has a maximal torus over an étale neighbourhood of `s`. Moreover this
neighbourhood can be taken affine and over a given open neighbourhood of `s`. This does not use Borel's theorem. -/
theorem exists_etale_maximalTorus {s : S} (h : ∃ U : S.Opens, s ∈ U ∧ ∀ s' ∈ U, reductiveRank G s' = reductiveRank G s) (O : S.Opens) (hO : s ∈ O) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S) (K : SubgroupSections G (Over.mk f)), Etale f ∧ IsAffine V ∧ s ∈ Set.range f ∧ Set.range f ⊆ O ∧
      IsMaximalTorus K := by
  obtain ⟨U, hs, hU⟩ := h
  obtain ⟨W, f, K, hf, ⟨w, rfl⟩, hK, hr⟩ := exists_etale_subtorus (G := G) s
  -- shrink the étale neighbourhood
  obtain ⟨A, hA, hwA, hAU⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := w) (U := f ⁻¹ᵁ (U ⊓ O)) ⟨hs, hO⟩
  let a : Over.mk (A.ι ≫ f) ⟶ Over.mk f := Over.homMk A.ι rfl
  have hfA : Etale (A.ι ≫ f) := inferInstance
  have haff : IsAffine A := hA
  refine ⟨A, A.ι ≫ f, K.res a, hfA, haff, ⟨⟨w, hwA⟩, rfl⟩, ?_, isMaximalTorus_of_hasRankAt (hK.1.res a) fun t ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (hAU x.2).2
  · refine (hasTypeAt_res_iff (T' := Over.mk (A.ι ≫ f)) a t).mpr ?_
    have h1 : reductiveRank G ((Over.mk (A.ι ≫ f)).hom t) = reductiveRank G (f w) := hU _ (hAU t.2).1
    rw [h1]
    exact hr _

/-- If `G` has a maximal torus over `T`, the reductive rank is locally constant on `T`. (This uses Borel's theorem.) -/
theorem isLocallyConstant_reductiveRank_comp (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections G T} (hK : IsMaximalTorus K) :
    IsLocallyConstant fun t : T.left ↦ reductiveRank G (T.hom t) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun t ↦ ⟨_, (isClopen_hasRankAt hK.1.1 (reductiveRank G (T.hom t))).isOpen,
    hasRankAt_of_isMaximalTorus hB hK t, fun t' ht' ↦ ?_⟩
  exact HasRankAt.eq (hasRankAt_of_isMaximalTorus hB hK t') ht'

variable (G) in
/-- XII 1.7 b): let `G` be a smooth affine group over `S`. The following conditions are equivalent:
(i) the reductive rank of `G` is locally constant;
(ii) `G` has a maximal torus locally for the étale topology: every point of `S` is in the image of an étale morphism `V ⟶ S` over which `G` has a maximal
torus;
(ii bis) `G` has a maximal torus locally for the topology fpqc: every point of `S` has an open neighbourhood `U` with a faithfully flat and quasi-compact
morphism `V ⟶ U` such that `G` has a maximal torus over `V`.
The implication (ii bis) ⇒ (i) uses Borel's theorem. -/
theorem locallyConstant_reductiveRank_tfae (hB : MaximalToriConjugateStatement.{u}) : List.TFAE [IsLocallyConstant (reductiveRank G),
    ∀ s : S, ∃ (V : Scheme.{u}) (f : V ⟶ S), Etale f ∧ s ∈ Set.range f ∧ ∃ K : SubgroupSections G (Over.mk f), IsMaximalTorus K,
    ∀ s : S, ∃ (U : S.Opens) (V : Scheme.{u}) (f : V ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧ QuasiCompact f ∧
      ∃ K : SubgroupSections G (Over.mk (f ≫ U.ι)), IsMaximalTorus K] := by
  tfae_have 1 → 2 := fun h s ↦ by
    obtain ⟨U, hU, hs, hU'⟩ := (IsLocallyConstant.iff_exists_open _).mp h s
    obtain ⟨V, f, K, hf, -, hsf, -, hK⟩ := exists_etale_maximalTorus (G := G) ⟨⟨U, hU⟩, hs, hU'⟩ ⊤ trivial
    exact ⟨V, f, hf, hsf, K, hK⟩
  tfae_have 2 → 3 := fun h s ↦ by
    obtain ⟨V, f, hf, ⟨v, rfl⟩, K, hK⟩ := h s
    -- an affine neighbourhood of `v`, over its image
    obtain ⟨O, hO, hfO, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (x := f v) (U := ⊤) trivial
    obtain ⟨A, hA, hvA, hAO⟩ := exists_isAffineOpen_mem_and_subset (X := V) (x := v) (U := f ⁻¹ᵁ O) hfO
    have hfl : Flat f := inferInstance
    have hfp : LocallyOfFinitePresentation f := inferInstance
    let U : S.Opens := ⟨f '' A, f.isOpenMap _ A.isOpen⟩
    have hAU : Set.range (A.ι ≫ f) ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    let g : (A : Scheme.{u}) ⟶ U := IsOpenImmersion.lift U.ι (A.ι ≫ f) hAU
    have hg : g ≫ U.ι = A.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
    have hgf : Flat g := by
      have : Flat (g ≫ U.ι) := by
        rw [hg]
        infer_instance
      exact MorphismProperty.of_postcomp @Flat (W' := @IsOpenImmersion) g U.ι inferInstance this
    have hgs : Surjective g := ⟨fun x ↦ by
      obtain ⟨y, hy, hyx⟩ := x.2
      refine ⟨⟨y, hy⟩, U.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hg]
      exact hyx⟩
    have hgq : QuasiCompact g := by
      have hAc : IsAffine A := hA
      -- the map factors through the affine scheme `O`
      have hAO' : Set.range (A.ι ≫ f) ⊆ Set.range O.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x, rfl⟩
        exact hAO x.2
      have hOc : IsAffine O := hO
      have hUO : Set.range U.ι ⊆ Set.range O.ι := by
        rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
        rintro _ ⟨x, hx, rfl⟩
        exact hAO hx
      let j : (U : Scheme.{u}) ⟶ O := IsOpenImmersion.lift O.ι U.ι hUO
      have hj : j ≫ O.ι = U.ι := IsOpenImmersion.lift_fac _ _ _
      have hjm : Mono j := by
        have : Mono (j ≫ O.ι) := by
          rw [hj]
          infer_instance
        exact mono_of_mono j O.ι
      have hjs : IsSeparated j := inferInstance
      have : QuasiCompact (g ≫ j) := inferInstance
      exact QuasiCompact.of_comp g j
    have e : g ≫ U.ι = A.ι ≫ f := hg
    let a : Over.mk (g ≫ U.ι) ⟶ Over.mk f := Over.homMk A.ι hg.symm
    exact ⟨U, A, g, ⟨v, hvA, rfl⟩, hgf, hgs, hgq, K.res a, hK.res a⟩
  tfae_have 3 → 1 := fun h ↦ by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun s ↦ ?_
    obtain ⟨U, V, f, hs, hf, hfs, hfq, K, hK⟩ := h s
    have h1 := isLocallyConstant_reductiveRank_comp hB hK
    let Z : Set U := {x | reductiveRank G x.1 = reductiveRank G s}
    have hZ : IsOpen Z := by
      rw [← (Flat.isQuotientMap_of_surjective f).isOpen_preimage]
      exact h1.isOpen_fiber (reductiveRank G s)
    refine ⟨U.ι '' Z, U.ι.isOpenEmbedding.isOpenMap _ hZ, ⟨⟨s, hs⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  tfae_finish

end Existence

section Conjugacy

/-- XII 1.7 c): two maximal tori of a smooth affine group over `S` are conjugate locally for the étale topology. (This uses Borel's theorem.) -/
theorem subgroupsConjugate_of_isMaximalTorus (hB : MaximalToriConjugateStatement.{u}) {K K' : SubgroupSections G (𝟙_ (Over S))}
    (hK : IsMaximalTorus K) (hK' : IsMaximalTorus K') (s : S) :
    ∃ (U : Scheme.{u}) (f : U ⟶ S), Etale f ∧ s ∈ Set.range f ∧ SubgroupsConjugateOver K K' (Over.mk f) := by
  have h1 := (subgroupConjugate_tfae hK.1.1 hK'.1.1).out 1 3
  refine h1.mpr (fun s ↦ ?_) s
  exact exists_conj_of_maximal hB (hK.2 _ _ (toUnit _)) (hK'.2 _ _ (toUnit _))

/-- XII 1.7 c): a maximal torus over `T` is conjugate to a given maximal torus over `S` locally for the étale topology. (This uses Borel's theorem.) -/
theorem isEtaleLocallyConjugate_of_isMaximalTorus (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections G (𝟙_ (Over S))}
    (hK : IsMaximalTorus K) {L : SubgroupSections G T} (hL : IsMaximalTorus L) : IsEtaleLocallyConjugate K L := by
  obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
  obtain ⟨f, hf, -⟩ := existsUnique_toSubgroupScheme y hy hL.1.1
  have hf : y.1.res f = L := hf
  rw [← hf]
  refine (mem_subgroupOrbit_iff y hy hK.1.1 f).mp ?_
  rintro _ ⟨t, rfl⟩
  let c : Over.mk (geomPointOver t ≫ T.hom) ⟶ T := Over.homMk (geomPointOver t) rfl
  have hc : c.left (closedPoint _) = t := geomPointOver_apply t
  obtain ⟨g, hg⟩ := exists_conj_of_maximal hB (hK.2 _ _ (toUnit _)) (hL.2 _ _ c)
  have e : g ≫ subgroupOrbitMap y hy hK.1.1 = c ≫ f := (hy _).1 (Subtype.ext (by
    change y.1.res (g ≫ subgroupOrbitMap y hy hK.1.1) = y.1.res (c ≫ f)
    rw [res_comp_subgroupOrbitMap, hg, SubgroupSections.res_comp, hf]))
  refine ⟨g.left (closedPoint _), ?_⟩
  rw [← Scheme.Hom.comp_apply]
  refine (congrArg (fun m : _ ⟶ Y ↦ m.left (closedPoint _)) e).trans ?_
  change f.left (c.left (closedPoint _)) = f.left t
  rw [hc]

end Conjugacy

section Representability

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- If the reductive rank is locally constant, the points where a subgroup of multiplicative type is a torus of this rank form an open set. -/
lemma isOpen_hasRankAt_reductiveRank (hr : IsLocallyConstant (reductiveRank G)) {K : SubgroupSections G T} (hK : IsMultSubgroup K) :
    IsOpen {t : T.left | HasRankAt K t (reductiveRank G (T.hom t))} := by
  refine isOpen_iff_forall_mem_open.mpr fun t ht ↦ ?_
  refine ⟨{t' | HasRankAt K t' (reductiveRank G (T.hom t))} ∩ T.hom ⁻¹' (reductiveRank G ⁻¹' {reductiveRank G (T.hom t)}), fun t' ht' ↦ ?_,
    (isClopen_hasRankAt hK _).isOpen.inter ((hr.isOpen_fiber _).preimage T.hom.continuous), ht, rfl⟩
  have h1 : reductiveRank G (T.hom t') = reductiveRank G (T.hom t) := ht'.2
  change HasRankAt K t' (reductiveRank G (T.hom t'))
  rw [h1]
  exact ht'.1

/-- The functor of the maximal tori is represented by an open part of the scheme of the subgroups of multiplicative type. -/
lemma exists_open_representing (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G)) :
    ∃ (Z : Over S) (z : SubgroupSections G Z), Smooth Z.hom ∧ IsSeparated Z.hom ∧ IsMaximalTorus z ∧
      ∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_subgroupScheme G
  let O : Y.left.Opens := ⟨_, isOpen_hasRankAt_reductiveRank hr y.2⟩
  have hm : Mono (openIncl O) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono O.ι))
  have hz : IsMaximalTorus (y.1.res (openIncl O)) := isMaximalTorus_of_hasRankAt (y.2.res _) fun w ↦
    (hasTypeAt_res_iff (T' := Over.mk (O.ι ≫ Y.hom)) (openIncl O) w).mpr w.2
  refine ⟨Over.mk (O.ι ≫ Y.hom), y.1.res (openIncl O), inferInstanceAs (Smooth (O.ι ≫ Y.hom)), inferInstanceAs (IsSeparated (O.ι ≫ Y.hom)),
    hz, fun T K hK ↦ ?_⟩
  obtain ⟨f, hf, hf'⟩ := existsUnique_toSubgroupScheme y hy hK.1.1
  have hf : y.1.res f = K := hf
  obtain ⟨g, hg⟩ := exists_lift_openIncl f O fun t ↦ by
    change HasRankAt y.1 (f.left t) (reductiveRank G (Y.hom (f.left t)))
    refine (hasTypeAt_res_iff f t).mp ?_
    rw [hf, ← Scheme.Hom.comp_apply, Over.w f]
    exact hasRankAt_of_isMaximalTorus hB hK t
  refine ⟨g, ?_, fun g' hg' ↦ ?_⟩
  · change (y.1.res (openIncl O)).res g = K
    rw [← hf, ← hg, SubgroupSections.res_comp]
  · rw [← cancel_mono (openIncl O), hg]
    refine hf' _ ?_
    change y.1.res (g' ≫ openIncl O) = K
    rw [SubgroupSections.res_comp]
    exact hg'

variable {Z : Over S} {z : SubgroupSections G Z}

/-- Let `z` be a maximal torus over `Z` such that every maximal torus over `T` comes from one map `T ⟶ Z`. Let `K` be a maximal torus over `V`, where
`f : V ⟶ S` is affine. The part of `Z` over the image of `V` is contained in a quasi-compact set over this image. -/
lemma exists_isCompact_of_represents (hB : MaximalToriConjugateStatement.{u}) (hz : IsMaximalTorus z)
    (hrep : ∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K) {V : Over S} [CompactSpace V.left]
    {K : SubgroupSections G V} (hK : IsMaximalTorus K) :
    ∃ C : Set Z.left, IsCompact C ∧ Z.hom ⁻¹' Set.range V.hom ⊆ C ∧ C ⊆ Z.hom ⁻¹' Set.range V.hom := by
  -- the conjugates of `K`
  obtain ⟨a, ha, -⟩ := hrep (conjSubgroup (fst G.X V) (K.res (snd G.X V))) ((hK.res _).conj _)
  have ha : z.res a = conjSubgroup (fst G.X V) (K.res (snd G.X V)) := ha
  have hPc : CompactSpace (G.X ⊗ V).left := by
    have h1 : IsAffineHom (pullback.snd G.X.hom V.hom) := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom V.hom inferInstance
    have h3 : CompactSpace (pullback G.X.hom V.hom : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd G.X.hom V.hom)
    exact h3
  refine ⟨Set.range a.left, isCompact_range a.left.continuous, ?_, ?_⟩
  · rintro w ⟨v, hv⟩
    obtain ⟨l, _, p, d, d', hdd, hd, hd'⟩ := exists_common_point (toUnit Z) (toUnit V) w v (by
      rw [← Over.w (toUnit Z), ← Over.w (toUnit V)] at hv
      exact hv.symm)
    let b : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap l (AlgebraicClosure l))) ≫ p) ⟶ Over.mk p := Over.homMk (Spec.map _) rfl
    obtain ⟨g, hg⟩ := exists_conj_of_maximal hB (hK.2 _ _ (b ≫ d')) (hz.2 _ _ (b ≫ d))
    have e : lift g (b ≫ d') ≫ a = b ≫ d := by
      refine (hrep _ (hz.res (b ≫ d))).unique (y₁ := lift g (b ≫ d') ≫ a) (y₂ := b ≫ d) ?_ rfl
      rw [SubgroupSections.res_comp, ha, res_conjSubgroup, lift_fst, ← SubgroupSections.res_comp, lift_snd, hg]
    have h1 : b.left (closedPoint (AlgebraicClosure l)) = closedPoint l := Subsingleton.elim (α := PrimeSpectrum l) _ _
    have h2 : (b ≫ d).left (closedPoint (AlgebraicClosure l)) = w := by
      change d.left (b.left (closedPoint _)) = w
      rw [h1, hd]
    rw [← e] at h2
    exact ⟨(lift g (b ≫ d')).left (closedPoint (AlgebraicClosure l)), h2⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨(snd G.X V).left x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Over.w a]
    exact congrArg (fun m : (G.X ⊗ V).left ⟶ S ↦ m x) (Over.w (snd G.X V))

/-- The scheme of the maximal tori is quasi-compact over `S`. -/
lemma quasiCompact_of_represents (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G)) (hz : IsMaximalTorus z)
    (hrep : ∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K) : QuasiCompact Z.hom := by
  refine quasiCompact_iff_forall_isAffineOpen.mpr fun U hU ↦ ?_
  have key (s : S) (hs : s ∈ U) : ∃ (B : S.Opens) (C : Set Z.left), s ∈ B ∧ IsCompact C ∧ Z.hom ⁻¹' B ⊆ C ∧ C ⊆ Z.hom ⁻¹' U := by
    obtain ⟨B₀, hB₀, hsB₀, hB₀'⟩ := (IsLocallyConstant.iff_exists_open _).mp hr s
    obtain ⟨V, f, K, hf, hV, hsf, hfU, hK⟩ := exists_etale_maximalTorus (G := G) ⟨⟨B₀, hB₀⟩, hsB₀, hB₀'⟩ U hs
    have hVc : CompactSpace (Over.mk f).left := inferInstanceAs (CompactSpace V)
    obtain ⟨C, hC, h1, h2⟩ := exists_isCompact_of_represents (V := Over.mk f) hB hz hrep hK
    exact ⟨⟨Set.range f, f.isOpenMap.isOpen_range⟩, C, hsf, hC, h1, fun w hw ↦ hfU (h2 hw)⟩
  choose! B C hsB hC hBC hCU using key
  obtain ⟨t, htU, ht⟩ := hU.isCompact.elim_nhds_subcover (fun s ↦ (B s : Set S)) fun s hs ↦ (B s).isOpen.mem_nhds (hsB s hs)
  have e : (Z.hom ⁻¹' U : Set Z.left) = ⋃ s ∈ t, C s := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.iUnion₂_subset fun s hs ↦ hCU s (htU s hs))
    obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.mp (ht hw)
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hBC s (htU s hs) hws⟩
  change IsCompact (Z.hom ⁻¹' U : Set Z.left)
  rw [e]
  exact t.isCompact_biUnion fun s hs ↦ hC s (htU s hs)

variable (G) in
/-- XII 1.10: let `G` be a smooth affine group over `S` whose reductive rank is locally constant. The functor of the maximal tori of `G` is represented by
a scheme `Z` which is smooth, separated and of finite type over `S`: there is a maximal torus `z` over `Z` such that every maximal torus over `T` comes
from exactly one map `T ⟶ Z`. (This uses Borel's theorem. "Of finite type": `Z` is smooth and quasi-compact over `S`.) -/
theorem exists_maximalTorusScheme (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G)) :
    ∃ (Z : Over S) (z : SubgroupSections G Z), Smooth Z.hom ∧ IsSeparated Z.hom ∧ QuasiCompact Z.hom ∧ IsMaximalTorus z ∧
      ∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K := by
  obtain ⟨Z, z, hs, hsep, hz, hrep⟩ := exists_open_representing hB hr
  exact ⟨Z, z, hs, hsep, quasiCompact_of_represents hB hr hz hrep, hz, hrep⟩

end Representability

end SGA.SGA3.ExposeXII
