/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FibreCriterion
import SGA.SGA3.ExposeXII.ConnectedFibres

/-!
# SGA 3, Exposé XII: a subgroup that is central at one point is central near this point

Let `G` be a smooth affine group over `S` with connected geometric fibres, and `K` a subgroup of multiplicative type of `G_T`.

* `exists_opens_isCentralSubgroup`: IX 5.6 a) for subgroups of such a group. If `K` is central on the geometric fibre at a point `t`, it is central over an open
  neighbourhood of `t`.

The proof: the centralizer of `K` is a closed smooth subgroup (XI 5.3). It contains the fibre at `t`, so it contains a neighbourhood of the unit element of this
fibre. Near `t`, it contains a nonempty open set of every fibre. The fibres are irreducible and reduced, so it contains them.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}

/-- A point of `G_T` that is in the image of `h : H ⟶ G_T` is the image of a point of `H`. -/
lemma exists_lift_of_mem_image {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) {Z : Over T.left}
    (z : Z ⟶ ((GroupScheme.baseChange T.hom).obj G).X) (hz : GroupScheme.pointsMulEquiv T.hom G.X Z z ∈ (SubgroupSections.image h).carrier (mapHom Z)) :
    ∃ y : Z ⟶ H.X, y ≫ h.hom.hom = z := by
  obtain ⟨y, hy⟩ := hz
  refine ⟨y, Eq.trans hy ?_⟩
  refine (GroupScheme.pointsMulEquiv T.hom G.X _).injective ((MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X _) _).trans ?_)
  refine Over.OverMorphism.ext ?_
  change 𝟙 _ ≫ (GroupScheme.pointsMulEquiv T.hom G.X Z z).left = _
  rw [Category.id_comp]
  rfl

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- IX 5.6 a) for subgroups of a smooth affine group `G` with connected geometric fibres: if a subgroup `K` of multiplicative type of `G_T` is central on the
geometric fibre at a point `t`, it is central over an open neighbourhood of `t`. (SGA: homomorphisms `u : H ⟶ G`, with `H` of multiplicative type and of finite
type, `G` of finite presentation with connected fibres.) -/
theorem exists_opens_isCentralSubgroup (hG : HasConnectedGeometricFibres G) {K : SubgroupSections G T} (hK : IsMultSubgroup K) (t : T.left)
    (h : IsCentralSubgroup (K.res (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T))) :
    ∃ U : T.left.Opens, t ∈ U ∧ IsCentralSubgroup (K.res (openIncl U)) := by
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hK
  let GT := (GroupScheme.baseChange T.hom).obj G
  have i1 : Smooth GT.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom T.hom))
  have hmono : Mono c.hom.hom := mono_of_isClosedImmersion c.hom.hom
  let u : T.left ⟶ GT.X.left := (η[GT.X] : 𝟙_ (Over T.left) ⟶ GT.X).left
  have hu : u ≫ GT.X.hom = 𝟙 _ := Over.w (η[GT.X] : 𝟙_ (Over T.left) ⟶ GT.X)
  have hut (t : T.left) : GT.X.hom (u t) = t := congr($hu t)
  have hfp : LocallyOfFinitePresentation c.hom.hom.left := by
    have h1 : LocallyOfFinitePresentation (c.hom.hom.left ≫ GT.X.hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp _ GT.X.hom
  have hfl : Flat (c.hom.hom.left ≫ GT.X.hom) := by
    rw [Over.w]
    infer_instance
  -- a neighbourhood of the unit element of the fibre at `t`
  obtain ⟨O, hO, l, hl⟩ := exists_opens_factor GT.X.hom c.hom.hom.left (u t) t (hut t) fun T₀ a b hab ↦ by
    let φ : Spec (.of (AlgebraicClosure (T.left.residueField t))) ⟶ Spec (T.left.residueField t) :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField t) (AlgebraicClosure (T.left.residueField t))))
    have g1 : Flat φ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have g2 : Surjective φ := ⟨fun x ↦ ⟨closedPoint _, Subsingleton.elim (α := PrimeSpectrum (T.left.residueField t)) _ _⟩⟩
    let X : Over T.left := Over.mk (a ≫ GT.X.hom)
    let a' : X ⟶ GT.X := Over.homMk a rfl
    let W : Over T.left := Over.mk (pullback.fst b φ ≫ a ≫ GT.X.hom)
    let q' : W ⟶ X := Over.homMk (pullback.fst b φ) rfl
    have q1 : Flat q'.left := inferInstanceAs (Flat (pullback.fst b φ))
    have q2 : Surjective q'.left := inferInstanceAs (Surjective (pullback.fst b φ))
    have q3 : QuasiCompact q'.left := inferInstanceAs (QuasiCompact (pullback.fst b φ))
    let x := GroupScheme.pointsMulEquiv T.hom G.X W (q' ≫ a')
    let α : Over.mk (geomPointOver t ≫ T.hom) ⟶ T := Over.homMk (geomPointOver t) rfl
    let w : (Over.map T.hom).obj W ⟶ Over.mk (geomPointOver t ≫ T.hom) := Over.homMk (pullback.snd b φ) (by
      change pullback.snd b φ ≫ (φ ≫ T.left.fromSpecResidueField t) ≫ T.hom = (pullback.fst b φ ≫ a ≫ GT.X.hom) ≫ T.hom
      rw [hab, Category.assoc, Category.assoc, Category.assoc, pullback.condition_assoc])
    have hwα : w ≫ α = mapHom W := Over.OverMorphism.ext (by
      change pullback.snd b φ ≫ φ ≫ T.left.fromSpecResidueField t = pullback.fst b φ ≫ a ≫ GT.X.hom
      rw [hab, pullback.condition_assoc])
    have hx : x ∈ (SubgroupSections.image c).carrier (mapHom W) := by
      rw [e]
      intro Z' k y hy
      refine h (k ≫ w) (k ≫ x) y ?_
      rw [SubgroupSections.mem_res, Category.assoc, hwα]
      exact hy
    obtain ⟨y, hy⟩ := exists_lift_of_mem_image c (q' ≫ a') hx
    obtain ⟨y', hy'⟩ := exists_lift_of_fpqc c.hom.hom a' q' y hy
    exact ⟨y'.left, congrArg CommaMorphism.left hy'⟩
  refine ⟨u ⁻¹ᵁ O, hO, isCentralSubgroup_of_geometric (hK.res _) fun t₁ ↦ ?_⟩
  -- a geometric point near `t`
  let t' : T.left := (u ⁻¹ᵁ O).ι t₁
  have ht' : u t' ∈ O := t₁.2
  let Ω := AlgebraicClosure (Scheme.residueField _ t₁)
  let q : Spec (.of Ω) ⟶ T.left := geomPointOver t₁ ≫ (u ⁻¹ᵁ O).ι
  have hq : q (closedPoint Ω) = t' := by
    change (u ⁻¹ᵁ O).ι (geomPointOver t₁ (closedPoint _)) = _
    rw [geomPointOver_apply]
  -- the fibre of `G`
  let GΩ := (GroupScheme.baseChange q).obj GT
  have j1 : Smooth GΩ.X.hom := inferInstanceAs (Smooth (pullback.snd GT.X.hom q))
  have j2 : ConnectedSpace GΩ.X.left := by
    have h1 : ConnectedSpace ↥(pullback G.X.hom (q ≫ T.hom)) := hG Ω (q ≫ T.hom)
    exact (pullbackLeftPullbackSndIso G.X.hom T.hom q).inv.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)
  have j3 : IrreducibleSpace GΩ.X.left := ExposeVIA.irreducibleSpace_of_connectedSpace GΩ.X
  have j4 : IsReduced GΩ.X.left := isReduced_of_smooth GΩ.X.hom
  let pr : GΩ.X.left ⟶ GT.X.left := pullback.fst GT.X.hom q
  -- the centralizer contains it
  let i := pullback.snd c.hom.hom.left pr
  have hisurj : Surjective i := by
    have h1 : (pr ⁻¹ᵁ O : Set GΩ.X.left) ⊆ Set.range i := fun z hz ↦ by
      obtain ⟨z', hz', hz''⟩ := Scheme.Pullback.exists_preimage_pullback (f := c.hom.hom.left) (g := pr) (l ⟨pr z, hz⟩) z (by
        have h2 : (l ≫ c.hom.hom.left) ⟨pr z, hz⟩ = O.ι ⟨pr z, hz⟩ := by rw [hl]
        exact h2)
      exact ⟨z', hz''⟩
    have h2 : (pr ⁻¹ᵁ O : Set GΩ.X.left).Nonempty := by
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := GT.X.hom) (g := q) (u t') (closedPoint Ω) (by rw [hut, hq])
      refine ⟨z, ?_⟩
      change pr z ∈ O
      rw [show pr z = u t' from hz]
      exact ht'
    have h3 : Dense (pr ⁻¹ᵁ O : Set GΩ.X.left) := (pr ⁻¹ᵁ O).isOpen.dense h2
    have h4 : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
    have h5 : Set.range i = Set.univ := h4.closure_eq.symm.trans (h3.mono h1).closure_eq
    exact ⟨Set.range_eq_univ.mp h5⟩
  have hiso : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  let s : GΩ.X.left ⟶ C.X.left := inv i ≫ pullback.fst c.hom.hom.left pr
  have hsc : s ≫ c.hom.hom.left = pr := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  -- so all points commute with `K`
  intro Z f x y hy
  let g : Z ⟶ T := (f ≫ Over.homMk (geomPointOver t₁) rfl) ≫ openIncl (u ⁻¹ᵁ O)
  have hx : x ∈ (SubgroupSections.image c).carrier g := by
    let m : Z.left ⟶ GΩ.X.left := pullback.lift (leftPoints G g x).left f.left (Over.w (leftPoints G g x))
    have hm : m ≫ pr = (leftPoints G g x).left := pullback.lift_fst _ _ _
    refine ⟨Over.homMk (m ≫ s) ?_, Over.OverMorphism.ext ?_⟩
    · rw [← Over.w c.hom.hom, Category.assoc, reassoc_of% hsc]
      change m ≫ pr ≫ GT.X.hom = g.left
      rw [← Category.assoc, hm]
      exact Over.w (leftPoints G g x)
    · change (m ≫ s) ≫ c.hom.hom.left = (leftPoints G g x).left
      rw [Category.assoc, hsc, hm]
  rw [e] at hx
  have h1 := hx (𝟙 Z) y (by
    rw [Category.id_comp]
    exact hy)
  rw [Category.id_comp] at h1
  exact h1

end SGA.SGA3.ExposeXII
