/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FibreCriterion
import SGA.SGA3.ExposeXI.SubgroupTorsion
import SGA.SGA3.ExposeXII.SubgroupTransfer

/-!
# SGA 3, Exposé XII, 3.1, 3.2 and 3.4: Cartan subgroups

Let `G` be a smooth affine group over `S`.

* `IsCartanSubgroup c`: 3.1. A closed smooth subgroup `c : C ⟶ G` is a Cartan subgroup if its geometric fibres are the centralizers of maximal subtori.
* `centralizerSections_injective`: two maximal tori with the same centralizer are equal.
* `exists_isCartanSubgroup`: 3.2. The centralizer of a maximal torus is a Cartan subgroup.
* `existsUnique_maximalTorus`: 3.2. If the reductive rank is locally constant, every Cartan subgroup is the centralizer of exactly one maximal torus.
* `isLargestTorus_comapSections`: 3.2. This torus is the only maximal torus of the Cartan subgroup.
* `conjSubgroup_centralizer_eq_iff`: 3.4. A maximal torus and its centralizer have the same normalizer.

Borel's theorem (`MaximalToriConjugateStatement`) is used for `existsUnique_maximalTorus`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section Lifting

/-- A map which factors through a monomorphism on a covering factors through it. -/
lemma exists_lift_of_sieve {X Y Z : Over S} (i : Z ⟶ Y) [Mono i] (a : X ⟶ Y) {R : Sieve X} (hR : R ∈ fpqc S X)
    (h : ∀ ⦃W : Over S⦄ (k : W ⟶ X), R k → ∃ l : W ⟶ Z, l ≫ i = k ≫ a) : ∃ l : X ⟶ Z, l ≫ i = a := by
  choose l hl using h
  obtain ⟨m, hm, -⟩ := isSheaf_yoneda Z R hR (fun W k hk ↦ l k hk) ((Presieve.compatible_iff_sieveCompatible _).mpr fun W W' k g hk ↦ by
    change l (g ≫ k) _ = g ≫ l k hk
    rw [← cancel_mono i, hl, Category.assoc, Category.assoc, hl])
  refine ⟨m, (isSheaf_yoneda Y R hR).isSeparatedFor.ext fun W k hk ↦ ?_⟩
  change k ≫ m ≫ i = k ≫ a
  rw [← hl k hk, ← Category.assoc]
  exact congrArg (· ≫ i) (hm k hk)

/-- A map which factors through a monomorphism after a faithfully flat and quasi-compact base change factors through it. -/
lemma exists_lift_of_fpqc {X Y Z W : Over S} (i : Z ⟶ Y) [Mono i] (a : X ⟶ Y) (q : W ⟶ X) [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (l : W ⟶ Z) (h : l ≫ i = q ≫ a) : ∃ l : X ⟶ Z, l ≫ i = a := by
  have hq : IsFpqcCoequalizer (pullback.fst q q) (pullback.snd q q) q := ⟨inferInstance, inferInstance, inferInstance, IsPullback.of_hasPullback q q⟩
  refine exists_lift_of_sieve i a hq.generate_singleton_mem fun W' k hk ↦ ?_
  obtain ⟨_, g, _, ⟨⟩, rfl⟩ := hk
  exact ⟨g ≫ l, by rw [Category.assoc, h, Category.assoc]⟩

/-- A map which factors through a monomorphism near every point factors through it. -/
lemma exists_lift_of_opens {X Y Z : Over S} (i : Z ⟶ Y) [Mono i] (a : X ⟶ Y) (h : ∀ x : X.left, ∃ O : X.left.Opens, x ∈ O ∧
    ∃ l : Over.mk (O.ι ≫ X.hom) ⟶ Z, l ≫ i = openIncl O ≫ a) : ∃ l : X ⟶ Z, l ≫ i = a := by
  let R : Sieve X :=
    { arrows W k := ∃ l : W ⟶ Z, l ≫ i = k ≫ a
      downward_closed := by
        rintro W W' k ⟨l, hl⟩ g
        exact ⟨g ≫ l, by rw [Category.assoc, hl, Category.assoc]⟩ }
  refine exists_lift_of_sieve i a (R := R) (mem_fpqc_of_flat R fun x ↦ ?_) fun W k hk ↦ hk
  obtain ⟨O, hO, l, hl⟩ := h x
  exact ⟨_, openIncl O, ⟨x, hO⟩, rfl, inferInstanceAs (Flat O.ι), inferInstanceAs (LocallyOfFinitePresentation O.ι), l, hl⟩

end Lifting

section Points

/-- The points of the base change along the identity. -/
lemma comp_baseChangeId_left (A : Grp (Over S)) {Z : Over S} (y : Z ⟶ ((GroupScheme.baseChange (𝟙 S)).obj A).X) :
    (y ≫ (GroupScheme.baseChangeId A).hom.hom.hom).left = (GroupScheme.pointsMulEquiv (𝟙 S) A.X Z y).left := by
  have h := yonedaGrpFullyFaithful.map_preimage (X := (GroupScheme.baseChange (𝟙 S)).obj A) (Y := A) (yonedaGrpObjPullbackIso (𝟙 S) A.X ≪≫
    Functor.isoWhiskerRight (NatIso.op (Over.mapId S)).symm (yonedaGrpObj A.X) ≪≫ Functor.leftUnitor _).hom
  have h' := congr(($(h).app (op Z)).hom y)
  refine (congrArg CommaMorphism.left h').trans ?_
  exact Category.id_comp _

/-- The image of a homomorphism to the base change along the identity, as a subgroup over `S`. -/
lemma image_eq_rangeSections {C : Grp (Over S)} (c : C ⟶ (GroupScheme.baseChange (𝟙 S)).obj G) :
    SubgroupSections.image (T := Over.mk (𝟙 S)) c = rangeSections (c ≫ (GroupScheme.baseChangeId G).hom) (Over.mk (𝟙 S)) :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    rw [SubgroupSections.mem_image, mem_rangeSections]
    have hf : f.left = Z.hom := (Category.comp_id _).symm.trans (Over.w f)
    let j : Z ≅ overLeft f := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hf)
    have key (y : overLeft f ⟶ C.X) : (j.hom ≫ y) ≫ c.hom.hom ≫ (GroupScheme.baseChangeId G).hom.hom.hom = x ↔ y ≫ c.hom.hom = leftPoints G f x := by
      have h1 : (y ≫ c.hom.hom = leftPoints G f x) ↔ GroupScheme.pointsMulEquiv (𝟙 S) G.X (overLeft f) (y ≫ c.hom.hom) = (overLeftIso f).hom ≫ x := by
        rw [← pointsMulEquiv_leftPoints (H := G) f x]
        exact (GroupScheme.pointsMulEquiv (𝟙 S) G.X (overLeft f)).injective.eq_iff.symm
      rw [h1]
      have h2 := comp_baseChangeId_left G (y ≫ c.hom.hom)
      have e1 : ((j.hom ≫ y) ≫ c.hom.hom ≫ (GroupScheme.baseChangeId G).hom.hom.hom).left = ((y ≫ c.hom.hom) ≫ (GroupScheme.baseChangeId G).hom.hom.hom).left := by
        rw [Category.assoc, ← Category.assoc y]
        exact Category.id_comp _
      have e2 : ((overLeftIso f).hom ≫ x).left = x.left := Category.id_comp _
      constructor
      · intro h
        refine Over.OverMorphism.ext ?_
        exact h2.symm.trans (e1.symm.trans ((congrArg CommaMorphism.left h).trans e2.symm))
      · intro h
        refine Over.OverMorphism.ext ?_
        exact e1.trans (h2.trans ((congrArg CommaMorphism.left h).trans e2))
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨j.hom ≫ y, (key y).mpr hy⟩
    · rintro ⟨z, hz⟩
      refine ⟨j.inv ≫ z, (key _).mp ?_⟩
      rw [Iso.hom_inv_id_assoc]
      exact hz

/-- A point of the image of `h : H ⟶ G_T` with values in a scheme over `T`. -/
lemma pointsMulEquiv_mem_image {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) {Z : Over T.left} (y : Z ⟶ H.X) :
    GroupScheme.pointsMulEquiv T.hom G.X Z (y ≫ h.hom.hom) ∈ (SubgroupSections.image h).carrier (mapHom Z) := by
  refine ⟨y, ?_⟩
  refine ((GroupScheme.pointsMulEquiv T.hom G.X _).injective ((MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X _) _).trans ?_)).symm
  refine Over.OverMorphism.ext ?_
  change 𝟙 _ ≫ (GroupScheme.pointsMulEquiv T.hom G.X Z (y ≫ h.hom.hom)).left = _
  rw [Category.id_comp]
  rfl

/-- The image of the base change of a homomorphism. -/
lemma image_baseChange_map {C : Grp (Over S)} (c : C ⟶ G) (T : Over S) :
    SubgroupSections.image ((GroupScheme.baseChange T.hom).map c) = rangeSections c T := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [SubgroupSections.mem_image, mem_rangeSections]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(leftPoints C f).symm y, (leftPoints G f).injective ?_⟩
    refine (leftPoints_comp_map c f _).symm.trans ?_
    exact (congrArg (· ≫ ((GroupScheme.baseChange T.hom).map c).hom.hom) (MulEquiv.apply_symm_apply (leftPoints C f) y)).trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨leftPoints C f y, leftPoints_comp_map c f y⟩

end Points

section Centralizers

/-- A subgroup of multiplicative type is contained in its centralizer. -/
lemma le_centralizerSections {K : SubgroupSections G T} (hK : IsMultSubgroup K) : K ≤ centralizerSections K :=
  fun _ f _ hx _ k _ hy ↦ hK.commute (K.comp_mem f k _ hx) hy

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- A maximal subtorus over an algebraically closed field is a maximal torus in the sense of 1.3. -/
lemma isMaximalTorus_of_maximal {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S} {L : SubgroupSections G (Over.mk q)}
    (h : Maximal IsTorusSubgroup L) : IsMaximalTorus L :=
  isMaximalTorus_iff.mpr ⟨h.1, fun _ ↦ ⟨Ω, inferInstance, inferInstance, q, 𝟙 _, Subsingleton.elim (α := PrimeSpectrum Ω) _ _, by
    rw [SubgroupSections.res_id]
    exact h⟩⟩

omit [Smooth G.X.hom] in
/-- A maximal torus which centralizes another maximal torus is equal to it. -/
lemma eq_of_le_centralizerSections [LocallyOfFinitePresentation G.X.hom] {K K' : SubgroupSections G T} (hK : IsMaximalTorus K) (hK' : IsMaximalTorus K')
    (h : K' ≤ centralizerSections K) : K = K' := by
  have h1 : K' ≤ K := le_of_commute hK hK'.1 fun Z f x y hx hy ↦ by
    have h2 : Centralizes K f x := h f hx
    have h3 := h2 (𝟙 Z) y (by rwa [Category.id_comp])
    rw [Category.id_comp] at h3
    exact h3
  exact (hK'.eq_of_le hK.1 h1).symm

/-- XII 3.2: two maximal tori with the same centralizer are equal. -/
theorem centralizerSections_injective {K K' : SubgroupSections G T} (hK : IsMaximalTorus K) (hK' : IsMaximalTorus K')
    (h : centralizerSections K = centralizerSections K') : K = K' :=
  eq_of_le_centralizerSections hK hK' ((le_centralizerSections hK'.1.1).trans h.ge)

/-- XII 3.4: let `K` be a maximal torus of `G_T`. A point of `G` normalizes `K` iff it normalizes the centralizer of `K`. -/
theorem conjSubgroup_centralizer_eq_iff {K : SubgroupSections G T} (hK : IsMaximalTorus K) (g : T ⟶ G.X) :
    conjSubgroup g (centralizerSections K) = centralizerSections K ↔ conjSubgroup g K = K := by
  rw [← centralizerSections_conj]
  exact ⟨fun h ↦ centralizerSections_injective (hK.conj g) hK h, fun h ↦ by rw [h]⟩

end Centralizers

section Cartan

variable {C : Grp (Over S)} (c : C ⟶ G)

/-- XII 3.1: a closed smooth subgroup `c : C ⟶ G` is a Cartan subgroup of `G` if its geometric fibres are Cartan subgroups: the centralizers of maximal
subtori. (SGA does not ask that `C` is closed. SGA's proof of 3.2 uses this; it is true by 7.1 a). SGA takes the algebraic closures of the residue
fields only; by 1.2 this is the same.) -/
def IsCartanSubgroup : Prop :=
  IsClosedImmersion c.hom.hom.left ∧ Smooth C.X.hom ∧ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S),
    ∃ L : SubgroupSections G (Over.mk q), Maximal IsTorusSubgroup L ∧ rangeSections c (Over.mk q) = centralizerSections L

/-- XII 3.2: the centralizer of a maximal torus is a Cartan subgroup. -/
theorem exists_isCartanSubgroup [IsAffineHom G.X.hom] [Smooth G.X.hom] {K : SubgroupSections G (Over.mk (𝟙 S))} (hK : IsMaximalTorus K) :
    ∃ (C : Grp (Over S)) (c : C ⟶ G), IsCartanSubgroup c ∧ rangeSections c (Over.mk (𝟙 S)) = centralizerSections K := by
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hK.1.1
  let C' : Grp (Over S) := C
  let c' : C' ⟶ (GroupScheme.baseChange (𝟙 S)).obj G := c
  let c₁ : C' ⟶ G := c' ≫ (GroupScheme.baseChangeId G).hom
  have e₁ : rangeSections c₁ (Over.mk (𝟙 S)) = centralizerSections K := (image_eq_rangeSections c').symm.trans e
  have hiso : IsIso (GroupScheme.baseChangeId G).hom.hom.hom.left := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom)
    exact inferInstanceAs (IsIso ((Over.forget S).map (GroupScheme.baseChangeId G).hom.hom.hom))
  have hc' : IsClosedImmersion c'.hom.hom.left := hc
  refine ⟨C', c₁, ⟨inferInstanceAs (IsClosedImmersion (c'.hom.hom.left ≫ (GroupScheme.baseChangeId G).hom.hom.hom.left)), hs, fun Ω _ _ q ↦ ?_⟩, e₁⟩
  let a : Over.mk q ⟶ Over.mk (𝟙 S) := Over.homMk q (Category.comp_id q)
  refine ⟨K.res a, hK.2 Ω q a, ?_⟩
  rw [← res_centralizerSections, ← e₁, res_rangeSections]

variable {c} [IsAffineHom G.X.hom] [Smooth G.X.hom]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma IsCartanSubgroup.mono (hc : IsCartanSubgroup c) : Mono c.hom.hom :=
  have := hc.1
  mono_of_isClosedImmersion c.hom.hom

omit [Smooth G.X.hom] in
lemma IsCartanSubgroup.isAffineHom (hc : IsCartanSubgroup c) : IsAffineHom C.X.hom := by
  have := hc.1
  rw [← Over.w c.hom.hom]
  infer_instance

/-- A Cartan subgroup has the same reductive rank as the group. (This uses Borel's theorem.) -/
lemma IsCartanSubgroup.reductiveRank_eq (hB : MaximalToriConjugateStatement.{u}) (hc : IsCartanSubgroup c) : reductiveRank C = reductiveRank G := by
  have := hc.mono
  have := hc.isAffineHom
  have := hc.2.1
  funext s
  refine le_antisymm (reductiveRank_le_of_mono c s) ?_
  obtain ⟨L, hL, e⟩ := hc.2.2 _ (geomPointOver s)
  have hle : L ≤ rangeSections c _ := by
    rw [e]
    exact le_centralizerSections hL.1.1
  have hm := IsMultSubgroup.comapSections c hL.1.1 hle
  have h1 := hasRankAt_of_maximal hB hL
  rw [geomPointOver_apply, ← mapSections_comap hle] at h1
  have h2 := (hasTypeAt_mapSections_iff c hm).mp h1
  have h3 := HasRankAt.le_reductiveRank (T := Over.mk (geomPointOver s)) hm h2
  have h4 : (Over.mk (geomPointOver s)).hom (closedPoint _) = s := geomPointOver_apply s
  rwa [h4] at h3

/-- Let `K` be a maximal torus of a Cartan subgroup `C` of `G_V`, which is also a maximal torus of `G_V`. On the geometric fibres, `C` is the centralizer of
`K`. -/
lemma IsCartanSubgroup.rangeSections_eq_of_field (hc : IsCartanSubgroup c) {V : Over S} {K : SubgroupSections C V} (hK : IsMaximalTorus (mapSections c K))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S} (a : Over.mk q ⟶ V) :
    rangeSections c (Over.mk q) = centralizerSections ((mapSections c K).res a) := by
  obtain ⟨L, hL, e⟩ := hc.2.2 Ω q
  have h1 : L = (mapSections c K).res a := eq_of_le_centralizerSections (isMaximalTorus_of_maximal hL) (hK.res a) (by
    rw [← e]
    exact mapSections_le_range c (K.res a))
  rw [e, h1]

/-- A maximal torus of `G` which is contained in a Cartan subgroup is central in it. -/
lemma IsCartanSubgroup.range_le_centralizer (hc : IsCartanSubgroup c) {V : Over S} {K : SubgroupSections C V} (hKm : IsMultSubgroup K)
    (hK : IsMaximalTorus (mapSections c K)) : rangeSections c V ≤ centralizerSections (mapSections c K) := by
  have i0 := hc.mono
  have i1 := hc.isAffineHom
  have i2 := hc.2.1
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hKm
  have i3 : IsAffineHom ((GroupScheme.baseChange V.hom).obj C).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) C.X.hom V.hom i1
  have i4 : LocallyOfFinitePresentation ((GroupScheme.baseChange V.hom).obj C).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd C.X.hom V.hom))
  have hcentral : IsCentralHom h := isCentralHom_of_forall_of_finitePresentation hH h fun v ↦ by
    -- it is enough to look at a geometric point
    let φ : Spec (.of (AlgebraicClosure (V.left.residueField v))) ⟶ Spec (V.left.residueField v) :=
      Spec.map (CommRingCat.ofHom (algebraMap (V.left.residueField v) (AlgebraicClosure (V.left.residueField v))))
    have g1 : Flat φ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have g2 : Surjective φ := ⟨fun x ↦ ⟨closedPoint _, Subsingleton.elim (α := PrimeSpectrum (V.left.residueField v)) _ _⟩⟩
    let P : Over V.left := Over.mk (geomPointOver v)
    let m : P ⟶ fibreOver v := Over.homMk φ rfl
    have m1 : Flat m.left := g1
    have m2 : Surjective m.left := g2
    have m3 : QuasiCompact m.left := inferInstanceAs (QuasiCompact φ)
    refine centralOver_of_fpqc m fun Z z y g ↦ ?_
    let a : Over.mk (geomPointOver v ≫ V.hom) ⟶ V := Over.homMk (geomPointOver v) rfl
    let w : (Over.map V.hom).obj Z ⟶ Over.mk (geomPointOver v ≫ V.hom) := (Over.map V.hom).map z
    have hwa : w ≫ a = mapHom Z := Over.OverMorphism.ext (Over.w z)
    let g' := GroupScheme.pointsMulEquiv V.hom C.X Z g
    let y' := GroupScheme.pointsMulEquiv V.hom C.X Z (y ≫ h.hom.hom)
    have h1 : g' ≫ c.hom.hom ∈ (rangeSections c (Over.mk (geomPointOver v ≫ V.hom))).carrier w := ⟨g', rfl⟩
    rw [hc.rangeSections_eq_of_field hK a] at h1
    have h2 : y' ∈ (SubgroupSections.image h).carrier (mapHom Z) := pointsMulEquiv_mem_image h y
    have h3 := h1 (𝟙 _) (y' ≫ c.hom.hom) (by
      rw [SubgroupSections.mem_res, Category.id_comp, hwa]
      exact ⟨y', h2, rfl⟩)
    rw [Category.id_comp] at h3
    have h4 : g' * y' = y' * g' := by
      rw [← cancel_mono c.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
      exact h3
    refine (GroupScheme.pointsMulEquiv V.hom C.X Z).injective ?_
    exact (map_mul (GroupScheme.pointsMulEquiv V.hom C.X Z) g (y ≫ h.hom.hom)).trans
      (h4.trans (map_mul (GroupScheme.pointsMulEquiv V.hom C.X Z) (y ≫ h.hom.hom) g).symm)
  rintro Z f _ ⟨g, rfl⟩ Z' k _ ⟨y, ⟨z, hz⟩, rfl⟩
  have h1 := hcentral z (leftPoints C (k ≫ f) (k ≫ g))
  have h2 : (k ≫ g) * y = y * (k ≫ g) := by
    refine (leftPoints C (k ≫ f)).injective ?_
    rw [map_mul, map_mul, ← hz]
    exact h1
  have h3 := congrArg (· ≫ c.hom.hom) h2
  dsimp only at h3
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc] at h3
  exact h3

/-- A Cartan subgroup is the centralizer of a maximal torus of `G` contained in it. -/
lemma IsCartanSubgroup.centralizer_le_range (hc : IsCartanSubgroup c) {V : Over S} {K : SubgroupSections C V} (hKm : IsMultSubgroup K)
    (hK : IsMaximalTorus (mapSections c K)) : centralizerSections (mapSections c K) ≤ rangeSections c V := by
  have i0 := hc.mono
  have i1 := hc.isAffineHom
  have i2 := hc.2.1
  have i3 := hc.1
  let cV := (GroupScheme.baseChange V.hom).map c
  have hcV : IsClosedImmersion cV.hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pullback_map_left V.hom c.hom.hom) i3
  obtain ⟨C₁, c₁, hc₁, hs₁, e₁⟩ := exists_centralizerScheme hK.1.1
  have hm₁ := mono_of_isClosedImmersion c₁.hom.hom
  have hmV := mono_of_isClosedImmersion cV.hom.hom
  obtain ⟨i, hi⟩ := exists_hom_of_image_le cV c₁ fun Z f x hx ↦ by
    rw [image_baseChange_map] at hx
    rw [e₁]
    exact hc.range_le_centralizer hKm hK f hx
  have hic : i.hom.hom ≫ c₁.hom.hom = cV.hom.hom := congrArg (fun m ↦ m.hom.hom) hi
  have hil : IsClosedImmersion i.hom.hom.left := by
    have h1 : IsClosedImmersion (i.hom.hom.left ≫ c₁.hom.hom.left) := by
      have h2 : i.hom.hom.left ≫ c₁.hom.hom.left = cV.hom.hom.left := congrArg CommaMorphism.left hic
      rw [h2]
      exact hcV
    exact IsClosedImmersion.of_comp i.hom.hom.left c₁.hom.hom.left
  have him := mono_of_isClosedImmersion i.hom.hom
  have hsV : Smooth ((GroupScheme.baseChange V.hom).obj C).X.hom := inferInstanceAs (Smooth (pullback.snd C.X.hom V.hom))
  have hifp : LocallyOfFinitePresentation i.hom.hom.left := by
    have : LocallyOfFinitePresentation (i.hom.hom.left ≫ C₁.X.hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp _ C₁.X.hom
  have hifl : Flat (i.hom.hom.left ≫ C₁.X.hom) := by
    rw [Over.w]
    infer_instance
  -- the two groups agree on the fibres, so they agree near every point
  have hopen (y : C₁.X.left) : ∃ O : C₁.X.left.Opens, y ∈ O ∧ ∃ l : (O : Scheme.{u}) ⟶ ((GroupScheme.baseChange V.hom).obj C).X.left,
      l ≫ i.hom.hom.left = O.ι := by
    refine exists_opens_factor C₁.X.hom i.hom.hom.left y _ rfl fun T₀ a b hab ↦ ?_
    let v := C₁.X.hom y
    let φ : Spec (.of (AlgebraicClosure (V.left.residueField v))) ⟶ Spec (V.left.residueField v) :=
      Spec.map (CommRingCat.ofHom (algebraMap (V.left.residueField v) (AlgebraicClosure (V.left.residueField v))))
    have g1 : Flat φ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have g2 : Surjective φ := ⟨fun x ↦ ⟨closedPoint _, Subsingleton.elim (α := PrimeSpectrum (V.left.residueField v)) _ _⟩⟩
    let X : Over V.left := Over.mk (a ≫ C₁.X.hom)
    let a' : X ⟶ C₁.X := Over.homMk a rfl
    let W : Over V.left := Over.mk (pullback.fst b φ ≫ a ≫ C₁.X.hom)
    let q' : W ⟶ X := Over.homMk (pullback.fst b φ) rfl
    have q1 : Flat q'.left := inferInstanceAs (Flat (pullback.fst b φ))
    have q2 : Surjective q'.left := inferInstanceAs (Surjective (pullback.fst b φ))
    have q3 : QuasiCompact q'.left := inferInstanceAs (QuasiCompact (pullback.fst b φ))
    -- over the geometric point, the lift exists
    let x := GroupScheme.pointsMulEquiv V.hom G.X W ((q' ≫ a') ≫ c₁.hom.hom)
    have hx : x ∈ (centralizerSections (mapSections c K)).carrier (mapHom W) := by
      rw [← e₁]
      exact pointsMulEquiv_mem_image c₁ (q' ≫ a')
    let α : Over.mk (geomPointOver v ≫ V.hom) ⟶ V := Over.homMk (geomPointOver v) rfl
    let w : (Over.map V.hom).obj W ⟶ Over.mk (geomPointOver v ≫ V.hom) := Over.homMk (pullback.snd b φ) (by
      change pullback.snd b φ ≫ (φ ≫ V.left.fromSpecResidueField v) ≫ V.hom = (pullback.fst b φ ≫ a ≫ C₁.X.hom) ≫ V.hom
      rw [hab, Category.assoc, Category.assoc, Category.assoc, pullback.condition_assoc])
    have hwα : w ≫ α = mapHom W := Over.OverMorphism.ext (by
      change pullback.snd b φ ≫ φ ≫ V.left.fromSpecResidueField v = pullback.fst b φ ≫ a ≫ C₁.X.hom
      rw [hab, pullback.condition_assoc])
    have hx' : x ∈ (rangeSections c (Over.mk (geomPointOver v ≫ V.hom))).carrier w := by
      rw [hc.rangeSections_eq_of_field hK α, ← res_centralizerSections, SubgroupSections.mem_res, hwα]
      exact hx
    obtain ⟨g, hg⟩ := hx'
    let l : W ⟶ ((GroupScheme.baseChange V.hom).obj C).X := (GroupScheme.pointsMulEquiv V.hom C.X W).symm g
    have hl : l ≫ i.hom.hom = q' ≫ a' := by
      rw [← cancel_mono c₁.hom.hom, Category.assoc, hic]
      refine (GroupScheme.pointsMulEquiv V.hom G.X W).injective ?_
      refine (GroupScheme.pointsMulEquiv_comp_map V.hom c l).trans ?_
      refine Eq.trans ?_ hg
      exact congrArg (· ≫ c.hom.hom) (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv V.hom C.X W) g)
    obtain ⟨l', hl'⟩ := exists_lift_of_fpqc i.hom.hom a' q' l hl
    exact ⟨l'.left, congrArg CommaMorphism.left hl'⟩
  intro Z f x hx
  rw [← e₁] at hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨l, hl⟩ := exists_lift_of_opens i.hom.hom y fun z ↦ by
    obtain ⟨O, hO, l, hl⟩ := hopen (y.left z)
    let O' : (overLeft f).left.Opens := y.left ⁻¹ᵁ O
    refine ⟨O', hO, Over.homMk ((y.left ∣_ O) ≫ l) ?_, Over.OverMorphism.ext ?_⟩
    · change ((y.left ∣_ O) ≫ l) ≫ ((GroupScheme.baseChange V.hom).obj C).X.hom = O'.ι ≫ (overLeft f).hom
      rw [← Over.w i.hom.hom, Category.assoc, reassoc_of% hl, ← Over.w y]
      exact morphismRestrict_ι_assoc y.left O _
    · change ((y.left ∣_ O) ≫ l) ≫ i.hom.hom.left = O'.ι ≫ y.left
      rw [Category.assoc, hl]
      exact morphismRestrict_ι y.left O
  rw [← image_baseChange_map]
  refine ⟨l, ?_⟩
  rw [← hy, ← hl, Category.assoc]
  exact congrArg (l ≫ ·) hic.symm

/-- XII 3.2: let `G` be a smooth affine group over `S` whose reductive rank is locally constant. Every Cartan subgroup `C` of `G` (closed in `G`) is the
centralizer of exactly one maximal torus of `G`. With `exists_isCartanSubgroup`, this is the bijection of 3.2. (This uses Borel's theorem, as in SGA.) -/
theorem IsCartanSubgroup.existsUnique_maximalTorus (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G))
    (hc : IsCartanSubgroup c) : ∃! K : SubgroupSections G (Over.mk (𝟙 S)), IsMaximalTorus K ∧ rangeSections c (Over.mk (𝟙 S)) = centralizerSections K := by
  have i0 := hc.mono
  have i1 := hc.isAffineHom
  have i2 := hc.2.1
  have huniq {T : Over S} {K K' : SubgroupSections G T} (h : IsMaximalTorus K ∧ rangeSections c T = centralizerSections K)
      (h' : IsMaximalTorus K' ∧ rangeSections c T = centralizerSections K') : K = K' :=
    centralizerSections_injective h.1 h'.1 (h.2.symm.trans h'.2)
  -- the torus exists locally for the étale topology
  let R : Sieve (Over.mk (𝟙 S)) :=
    { arrows T m := ∃ K : SubgroupSections G T, IsMaximalTorus K ∧ rangeSections c T = centralizerSections K
      downward_closed := by
        rintro T T' m ⟨K, hK, e⟩ g
        exact ⟨K.res g, hK.res g, by rw [← res_centralizerSections, ← e, res_rangeSections]⟩ }
  have hR : R ∈ fpqc S (Over.mk (𝟙 S)) := mem_fpqc_of_flat R fun s ↦ by
    have hrC : IsLocallyConstant (reductiveRank C) := by rwa [hc.reductiveRank_eq hB]
    obtain ⟨U, hU, hs, hU'⟩ := (IsLocallyConstant.iff_exists_open _).mp hrC s
    obtain ⟨V, f, K, hf, -, ⟨v, hv⟩, -, hK⟩ := exists_etale_maximalTorus (G := C) ⟨⟨U, hU⟩, hs, hU'⟩ ⊤ trivial
    have hK₁ : IsMaximalTorus (mapSections c K) := (isMaximalTorus_iff_of_le c hB hK.1).mpr ⟨hK, fun t ↦ by rw [hc.reductiveRank_eq hB]⟩
    refine ⟨Over.mk f, Over.homMk f (Category.comp_id f), v, hv, inferInstanceAs (Flat f), inferInstanceAs (LocallyOfFinitePresentation f),
      mapSections c K, hK₁, ?_⟩
    exact le_antisymm (hc.range_le_centralizer hK.1.1 hK₁) (hc.centralizer_le_range hK.1.1 hK₁)
  -- and the local tori agree
  choose K hK using fun (T : Over S) (m : T ⟶ Over.mk (𝟙 S)) (hm : R m) ↦
    (show ∃ K : SubgroupSections G T, IsMaximalTorus K ∧ rangeSections c T = centralizerSections K from hm)
  have hKres {T T' : Over S} (m : T ⟶ Over.mk (𝟙 S)) (hm : R m) (g : T' ⟶ T) : K T' (g ≫ m) (R.downward_closed hm g) = (K T m hm).res g :=
    huniq (hK _ _ _) ⟨(hK T m hm).1.res g, by rw [← res_centralizerSections, ← (hK T m hm).2, res_rangeSections]⟩
  obtain ⟨⟨L, hLm⟩, hL, -⟩ := isSheaf_multSubgroupFunctor (G := G) R hR (fun T m hm ↦ ⟨K T m hm, (hK T m hm).1.1.1⟩)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun T T' m g hm ↦ Subtype.ext (hKres m hm g))
  have hL' {T : Over S} (m : T ⟶ Over.mk (𝟙 S)) (hm : R m) : L.res m = K T m hm := congrArg Subtype.val (hL m hm)
  have hLt : IsTorusSubgroup L := ⟨hLm, fun t ↦ by
    obtain ⟨T', m, t', hm, rfl⟩ := exists_point_of_mem hR t
    obtain ⟨r, hr⟩ := (hK T' m hm).1.1.2 t'
    refine ⟨r, (hasTypeAt_res_iff m t').mp ?_⟩
    rw [hL' m hm]
    exact hr⟩
  have hLmax : IsMaximalTorus L := isMaximalTorus_iff.mpr ⟨hLt, fun t ↦ by
    obtain ⟨T', m, t', hm, rfl⟩ := exists_point_of_mem hR t
    let a : Over.mk (geomPointOver t' ≫ T'.hom) ⟶ T' := Over.homMk (geomPointOver t') rfl
    refine ⟨_, inferInstance, inferInstance, _, a ≫ m, ?_, ?_⟩
    · change m.left (geomPointOver t' (closedPoint _)) = m.left t'
      rw [geomPointOver_apply]
    · rw [SubgroupSections.res_comp, hL' m hm]
      exact (hK T' m hm).1.2 _ _ a⟩
  refine ⟨L, ⟨hLmax, ?_⟩, fun L' hL'' ↦ huniq hL'' ⟨hLmax, ?_⟩⟩
  all_goals
    refine le_antisymm ?_ ?_
    · rintro Z f _ ⟨g, rfl⟩ Z' k x hx
      refine (isSheaf_yoneda G.X _ (GrothendieckTopology.pullback_stable _ (k ≫ f) hR)).isSeparatedFor.ext fun W j hj ↦ ?_
      have hj' : R (j ≫ k ≫ f) := hj
      change j ≫ ((k ≫ g ≫ c.hom.hom) * x) = j ≫ (x * (k ≫ g ≫ c.hom.hom))
      rw [MonObj.comp_mul, MonObj.comp_mul]
      have h1 : (j ≫ k ≫ g) ≫ c.hom.hom ∈ (rangeSections c W).carrier (𝟙 W) := ⟨j ≫ k ≫ g, rfl⟩
      rw [(hK W _ hj').2] at h1
      have h2 := h1 (𝟙 W) (j ≫ x) (by
        rw [← hL' _ hj', SubgroupSections.mem_res, Category.id_comp, Category.id_comp]
        exact L.comp_mem (k ≫ f) j x hx)
      rw [Category.id_comp] at h2
      simpa only [Category.assoc] using h2.eq
    · intro Z f x hx
      obtain ⟨g, hg⟩ := exists_lift_of_sieve c.hom.hom x (GrothendieckTopology.pullback_stable _ f hR) fun W k hk ↦ by
        have hk' : R (k ≫ f) := hk
        have h1 : k ≫ x ∈ (centralizerSections (K W _ hk')).carrier (𝟙 W) := by
          rw [← hL' _ hk', ← res_centralizerSections, SubgroupSections.mem_res, Category.id_comp]
          exact (centralizerSections L).comp_mem f k x hx
        rw [← (hK W _ hk').2] at h1
        exact h1
      exact ⟨g, hg⟩

omit [Smooth G.X.hom] in
/-- XII 3.2: let `K` be a maximal torus of `G_T`, whose centralizer is the Cartan subgroup `C`. Then `K` is the only maximal torus of `C_T`, and it contains
every subtorus of `C_T`. -/
theorem IsCartanSubgroup.isLargestTorus_comapSections (hc : IsCartanSubgroup c) {K : SubgroupSections G T} (hK : IsMaximalTorus K)
    (e : rangeSections c T = centralizerSections K) : IsLargestTorus (comapSections c K) := by
  have i0 := hc.mono
  have i1 := hc.isAffineHom
  have i2 := hc.2.1
  have hle : K ≤ rangeSections c T := by
    rw [e]
    exact le_centralizerSections hK.1.1
  refine IsMaximalTorus.isLargestTorus (IsMaximalTorus.comapSections c hK hle) fun Z f x y hy ↦ ?_
  have h1 : x ≫ c.hom.hom ∈ (rangeSections c T).carrier f := ⟨x, rfl⟩
  rw [e] at h1
  have h2 := h1 (𝟙 Z) (y ≫ c.hom.hom) (by
    rw [Category.id_comp]
    exact hy)
  rw [Category.id_comp] at h2
  rw [← cancel_mono c.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
  exact h2

end Cartan

end SGA.SGA3.ExposeXII
