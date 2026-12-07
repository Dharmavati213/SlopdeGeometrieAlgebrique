/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.CartanSubgroups

/-!
# SGA 3, Exposé XII, 4.1–4.3: the reductive centre

Let `G` be a group scheme over `S`, affine and of finite presentation. (SGA: of finite presentation, with affine fibres.)

* `IsReductiveCentre K`: 4.1. The subgroup `K` of `G_T` is of multiplicative type and central, and it contains every central subgroup of multiplicative
  type, also after every base change.
* `IsReductiveCentre.image_le`: so every central homomorphism from a group of multiplicative type and of finite type has its values in `K`. This is SGA's
  definition.
* `exists_isReductiveCentre_of_sieve`, `isReductiveCentre_of_sieve`: 4.2. A reductive centre exists, and can be recognized, locally for the topology fpqc.
* `isReductiveCentre_of_geometric`: 4.3. A subgroup of multiplicative type is a reductive centre iff it is one on the geometric fibres.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section Image

variable [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- IX 6.8 for subgroups: let `u : H ⟶ G_T` be a homomorphism, with `H` of multiplicative type and of finite type. There is a subgroup `I` of multiplicative
type of `G_T` that contains the values of `u`, and such that every point of `I` is a value of `u` after an epimorphism. -/
theorem exists_multImage {H : Grp (Over T.left)} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    ∃ I : SubgroupSections G T, IsMultSubgroup I ∧ SubgroupSections.image u ≤ I ∧ ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (x : Z ⟶ G.X), x ∈ I.carrier k →
      ∃ (Z' : Over S) (j : Z' ⟶ Z), Epi j ∧ j ≫ x ∈ (SubgroupSections.image u).carrier (j ≫ k) := by
  have i2 : IsAffineHom ((GroupScheme.baseChange T.hom).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom inferInstance
  have i3 : LocallyOfFinitePresentation ((GroupScheme.baseChange T.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom T.hom))
  obtain ⟨-, C, -, q₀, w, hqw, -, -, -, -, hC, hCft, q1, q2, q3, hw⟩ := exists_factorization_of_finitePresentation hH u
  have hwm : Mono w.hom.hom := by
    refine ⟨fun {Z} x y hxy ↦ ?_⟩
    have h1 : (x * y⁻¹) ≫ w.hom.hom = 1 := by rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hw (toUnit Z) _ h1)
  have hqw' : q₀.hom.hom ≫ w.hom.hom = u.hom.hom := congrArg (fun m ↦ m.hom.hom) hqw
  refine ⟨SubgroupSections.image w, ⟨C, w, hC, hCft, hwm, rfl⟩, fun Z f x ⟨y, hy⟩ ↦ ⟨y ≫ q₀.hom.hom, ?_⟩, fun Z k x ⟨y, hy⟩ ↦ ?_⟩
  · rw [Category.assoc, hqw']
    exact hy
  · obtain ⟨Z₁, j, z, j1, j2, j3, hz⟩ := exists_lift_fpqc q₀.hom.hom y
    let Z' : Over S := (Over.map T.hom).obj Z₁
    let j' : Z' ⟶ Z := (Over.map T.hom).map j ≫ (overLeftIso k).hom
    have hj' : Epi j' := by
      have h1 : Epi ((Over.map T.hom).map j) := by
        have g1 : Flat ((Over.map T.hom).map j).left := j1
        have g2 : Surjective ((Over.map T.hom).map j).left := j2
        have g3 : QuasiCompact ((Over.map T.hom).map j).left := j3
        exact epi_of_fpqc _
      infer_instance
    refine ⟨Z', j', hj', ?_⟩
    have h4 : j' ≫ k = mapHom Z₁ := by
      refine Over.OverMorphism.ext ?_
      have e1 : j.left ≫ (overLeft k).hom = Z₁.hom := Over.w j
      change (j.left ≫ 𝟙 _) ≫ k.left = Z₁.hom
      rw [Category.comp_id]
      exact e1
    have h5 : j' ≫ x = GroupScheme.pointsMulEquiv T.hom G.X Z₁ (z ≫ u.hom.hom) := by
      have h1 : z ≫ u.hom.hom = j ≫ leftPoints G k x := by
        rw [← hqw', ← Category.assoc, hz, Category.assoc, hy]
        rfl
      have h2 := congrArg (GroupScheme.pointsMulEquiv T.hom G.X Z₁) h1
      refine Eq.trans ?_ h2.symm
      refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp T.hom G.X j _).symm
      rw [pointsMulEquiv_leftPoints, ← Category.assoc]
    rw [h4, h5]
    exact pointsMulEquiv_mem_image u z

end Image

section Central

/-- The subgroup `K` of `G_T` is central: its points commute with all points of `G`. -/
def IsCentralSubgroup (K : SubgroupSections G T) : Prop := ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x y : Z ⟶ G.X), y ∈ K.carrier f → Commute x y

lemma IsCentralSubgroup.res {K : SubgroupSections G T} (h : IsCentralSubgroup K) (g : T' ⟶ T) : IsCentralSubgroup (K.res g) :=
  fun _ f x y hy ↦ h (f ≫ g) x y hy

lemma IsCentralSubgroup.of_le {K K' : SubgroupSections G T} (h : IsCentralSubgroup K') (hle : K ≤ K') : IsCentralSubgroup K :=
  fun _ f x y hy ↦ h f x y (hle f hy)

/-- A subgroup whose points are in a central subgroup after epimorphisms is central. -/
lemma isCentralSubgroup_of_epi {I : SubgroupSections G T} (h : ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (x : Z ⟶ G.X), x ∈ I.carrier k →
    ∃ (Z' : Over S) (j : Z' ⟶ Z), Epi j ∧ ∀ z : Z' ⟶ G.X, Commute z (j ≫ x)) : IsCentralSubgroup I := fun Z f x y hy ↦ by
  obtain ⟨Z', j, hj, hc⟩ := h f y hy
  have h1 := (hc (j ≫ x)).eq
  rw [← MonObj.comp_mul, ← MonObj.comp_mul] at h1
  exact (cancel_epi j).mp h1

variable [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- IX 5.6 b) for subgroups: a subgroup of multiplicative type which is central on the geometric fibres is central. -/
theorem isCentralSubgroup_of_geometric {K : SubgroupSections G T} (hK : IsMultSubgroup K)
    (h : ∀ t : T.left, IsCentralSubgroup (K.res (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T))) : IsCentralSubgroup K := by
  obtain ⟨H, u, hH, hft, hm, rfl⟩ := hK
  have i3 : IsAffineHom ((GroupScheme.baseChange T.hom).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom inferInstance
  have i4 : LocallyOfFinitePresentation ((GroupScheme.baseChange T.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom T.hom))
  have hcentral : IsCentralHom u := isCentralHom_of_forall_of_finitePresentation hH u fun v ↦ by
    let φ : Spec (.of (AlgebraicClosure (T.left.residueField v))) ⟶ Spec (T.left.residueField v) :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField v) (AlgebraicClosure (T.left.residueField v))))
    have g1 : Flat φ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have g2 : Surjective φ := ⟨fun x ↦ ⟨closedPoint _, Subsingleton.elim (α := PrimeSpectrum (T.left.residueField v)) _ _⟩⟩
    let P : Over T.left := Over.mk (geomPointOver v)
    let m : P ⟶ fibreOver v := Over.homMk φ rfl
    have m1 : Flat m.left := g1
    have m2 : Surjective m.left := g2
    have m3 : QuasiCompact m.left := inferInstanceAs (QuasiCompact φ)
    refine centralOver_of_fpqc m fun Z z y g ↦ ?_
    let w : (Over.map T.hom).obj Z ⟶ Over.mk (geomPointOver v ≫ T.hom) := (Over.map T.hom).map z
    have hwa : w ≫ (Over.homMk (geomPointOver v) rfl : Over.mk (geomPointOver v ≫ T.hom) ⟶ T) = mapHom Z := Over.OverMorphism.ext (Over.w z)
    have h3 := h v w (GroupScheme.pointsMulEquiv T.hom G.X Z g) (GroupScheme.pointsMulEquiv T.hom G.X Z (y ≫ u.hom.hom)) (by
      rw [SubgroupSections.mem_res, hwa]
      exact pointsMulEquiv_mem_image u y)
    refine (GroupScheme.pointsMulEquiv T.hom G.X Z).injective ?_
    exact (map_mul (GroupScheme.pointsMulEquiv T.hom G.X Z) g (y ≫ u.hom.hom)).trans
      (h3.eq.trans (map_mul (GroupScheme.pointsMulEquiv T.hom G.X Z) (y ≫ u.hom.hom) g).symm)
  rintro Z f x y ⟨z, hz⟩
  have h1 := hcentral z (leftPoints G f x)
  refine (leftPoints G f).injective ?_
  rw [map_mul, map_mul, ← hz]
  exact h1.eq

end Central

section Centre

/-- XII 4.1: the subgroup `K` of `G_T` is a reductive centre: it is of multiplicative type and central, and after every base change it contains the central
subgroups of multiplicative type (and of finite type). For SGA's condition on central homomorphisms, see `IsReductiveCentre.image_le`. -/
def IsReductiveCentre (K : SubgroupSections G T) : Prop :=
  IsMultSubgroup K ∧ IsCentralSubgroup K ∧ ∀ ⦃T' : Over S⦄ (g : T' ⟶ T) (L : SubgroupSections G T'), IsMultSubgroup L → IsCentralSubgroup L → L ≤ K.res g

/-- XII 4.1: a reductive centre is stable under base change. -/
lemma IsReductiveCentre.res {K : SubgroupSections G T} (h : IsReductiveCentre K) (g : T' ⟶ T) : IsReductiveCentre (K.res g) :=
  ⟨h.1.res g, h.2.1.res g, fun T'' g' L hL hLc ↦ by
    rw [← SubgroupSections.res_comp]
    exact h.2.2 (g' ≫ g) L hL hLc⟩

/-- XII 4.1: a reductive centre is unique. -/
lemma IsReductiveCentre.eq {K K' : SubgroupSections G T} (h : IsReductiveCentre K) (h' : IsReductiveCentre K') : K = K' := by
  have h1 := h.2.2 (𝟙 T) K' h'.1 h'.2.1
  have h2 := h'.2.2 (𝟙 T) K h.1 h.2.1
  rw [SubgroupSections.res_id] at h1 h2
  exact le_antisymm h2 h1

/-- XII 4.1 (ii): the values of a central homomorphism `u : H ⟶ G_T` lie in the reductive centre, if `H` is of multiplicative type and of finite type. -/
theorem IsReductiveCentre.image_le [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom] {K : SubgroupSections G T} (hK : IsReductiveCentre K)
    {H : Grp (Over T.left)} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (hu : IsCentralSubgroup (SubgroupSections.image u)) : SubgroupSections.image u ≤ K := by
  obtain ⟨I, hI, hle, hepi⟩ := exists_multImage hH u
  have hIc : IsCentralSubgroup I := isCentralSubgroup_of_epi fun Z k x hx ↦ by
    obtain ⟨Z', j, hj, hmem⟩ := hepi k x hx
    exact ⟨Z', j, hj, fun z ↦ hu (j ≫ k) z _ hmem⟩
  have h1 := hK.2.2 (𝟙 T) I hI hIc
  rw [SubgroupSections.res_id] at h1
  exact hle.trans h1

/-- XII 4.2, second part: a subgroup functor `K` of multiplicative type is a reductive centre if it is so on a covering for the topology fpqc. -/
theorem isReductiveCentre_of_sieve {K : SubgroupSections G T} (hK : IsMultSubgroup K) {R : Sieve T} (hR : R ∈ fpqc S T)
    (h : ∀ ⦃T' : Over S⦄ (m : T' ⟶ T), R m → IsReductiveCentre (K.res m)) : IsReductiveCentre K := by
  refine ⟨hK, fun Z f x y hy ↦ ?_, fun T' g L hL hLc ↦ le_of_sieve (hK.res g) (GrothendieckTopology.pullback_stable _ g hR) fun Z k hk ↦ ?_⟩
  · refine (isSheaf_yoneda G.X _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext fun W j hj ↦ ?_
    have hj' : R (j ≫ f) := hj
    have h1 := (h (j ≫ f) hj').2.1 (𝟙 W) (j ≫ x) (j ≫ y) (by
      rw [SubgroupSections.mem_res, Category.id_comp]
      exact K.comp_mem f j y hy)
    change j ≫ (x * y) = j ≫ (y * x)
    rw [MonObj.comp_mul, MonObj.comp_mul]
    exact h1
  · have hk' : R (k ≫ g) := hk
    rw [← SubgroupSections.res_comp]
    have h1 := (h (k ≫ g) hk').2.2 (𝟙 Z) (L.res k) (hL.res k) (hLc.res k)
    rwa [SubgroupSections.res_id] at h1

/-- XII 4.2, first part: if `G_T` has a reductive centre on a covering for the topology fpqc, it has one over `T`. -/
theorem exists_isReductiveCentre_of_sieve [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {R : Sieve T} (hR : R ∈ fpqc S T)
    (h : ∀ ⦃T' : Over S⦄ (m : T' ⟶ T), R m → ∃ K : SubgroupSections G T', IsReductiveCentre K) : ∃ K : SubgroupSections G T, IsReductiveCentre K := by
  choose K hK using h
  obtain ⟨⟨L, hLm⟩, hL, -⟩ := isSheaf_multSubgroupFunctor (G := G) R hR (fun T' m hm ↦ ⟨K m hm, (hK m hm).1⟩)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun T' T'' m g hm ↦ Subtype.ext
      ((hK _ (R.downward_closed hm g)).eq ((hK m hm).res g)))
  refine ⟨L, isReductiveCentre_of_sieve hLm hR fun T' m hm ↦ ?_⟩
  have h1 : L.res m = K m hm := congrArg Subtype.val (hL m hm)
  rw [h1]
  exact hK m hm

variable [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- XII 4.3: let `K` be a subgroup of multiplicative type of `G_T`. If it is a reductive centre on the geometric fibres, it is a reductive centre. (The
converse is `IsReductiveCentre.res`. SGA: `G` is of finite presentation, with affine fibres; the fibres over the residue fields.) -/
theorem isReductiveCentre_of_geometric {K : SubgroupSections G T} (hK : IsMultSubgroup K)
    (h : ∀ t : T.left, IsReductiveCentre (K.res (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T))) : IsReductiveCentre K := by
  have hKc : IsCentralSubgroup K := isCentralSubgroup_of_geometric hK fun t ↦ (h t).2.1
  refine ⟨hK, hKc, fun T' g R hR hRc ↦ le_of_flat (hK.res g) fun t ↦ ?_⟩
  -- split both subgroups over an étale neighbourhood
  obtain ⟨V₁, f₁, v₁, M₁, _, _, φ₁, hf₁, hv₁, hφ₁, e₁⟩ := hR.exists_etale t
  obtain ⟨V₂, f₂, v₂, M₂, _, _, φ₂, hf₂, hv₂, hφ₂, e₂⟩ := (hK.res g).exists_etale t
  obtain ⟨p, hp₁, hp₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := f₁.left) (g := f₂.left) v₁ v₂ (hv₁.trans hv₂.symm)
  let V : Over S := Over.mk (pullback.fst f₁.left f₂.left ≫ V₁.hom)
  let a₁ : V ⟶ V₁ := Over.homMk (pullback.fst f₁.left f₂.left) rfl
  let a₂ : V ⟶ V₂ := Over.homMk (pullback.snd f₁.left f₂.left) (by
    change _ = pullback.fst f₁.left f₂.left ≫ V₁.hom
    rw [← Over.w f₁, ← Over.w f₂, pullback.condition_assoc])
  have ha : a₁ ≫ f₁ = a₂ ≫ f₂ := Over.OverMorphism.ext pullback.condition
  let f : V ⟶ T' := a₁ ≫ f₁
  have hf : Etale f.left := inferInstanceAs (Etale (pullback.fst f₁.left f₂.left ≫ f₁.left))
  let φ := φ₁.res a₁
  let ψ := φ₂.res a₂
  have eR : R.res f = imageSections φ := by
    change R.res (a₁ ≫ f₁) = _
    rw [SubgroupSections.res_comp, e₁, res_imageSections]
  have eK : (K.res g).res f = imageSections ψ := by
    change (K.res g).res (a₁ ≫ f₁) = _
    rw [ha, SubgroupSections.res_comp, e₂, res_imageSections]
  have hcφ : IsCentralSubgroup (imageSections φ) := by
    rw [← eR]
    exact hRc.res f
  have hcψ : IsCentralSubgroup (imageSections ψ) := by
    rw [← eK]
    exact (hKc.res g).res f
  -- the subgroup generated by both
  let u := prodSections φ ψ fun Z k x y ↦ (hcψ k (φ.app k x) (ψ.app k y) ⟨y, rfl⟩).eq
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S (M₁ × M₂))
  have hD : IsMultiplicativeType ((GroupScheme.baseChange V.hom).obj D) := (isMultiplicativeType_diagonalizableGroup S _).baseChange _
  have i1 : LocallyOfFiniteType ((GroupScheme.baseChange V.hom).obj D).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (diagonalizableGroup S (M₁ × M₂)).hom V.hom))
  obtain ⟨I, hI, hle, hepi⟩ := exists_multImage hD (homOfSectionsOver u)
  rw [image_homOfSectionsOver] at hle
  have hIc : IsCentralSubgroup I := isCentralSubgroup_of_epi fun Z k x hx ↦ by
    obtain ⟨Z', j, hj, hmem⟩ := hepi k x hx
    rw [image_homOfSectionsOver] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨Z', j, hj, fun z ↦ ?_⟩
    rw [← hy]
    exact (hcφ (j ≫ k) z _ ⟨y ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂), rfl⟩).mul_right
      (hcψ (j ≫ k) z _ ⟨y ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂), rfl⟩)
  have hchar {N N' N'' : Type u} [CommGroup N] [CommGroup N'] [CommGroup N''] {Z : Over S} (y : Z ⟶ diagonalizableGroup S N) (a : N' →* N) (b : N'' →* N') :
      (y ≫ diagonalizableMap S a) ≫ diagonalizableMap S b = y ≫ diagonalizableMap S (a.comp b) := by
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
      MonoidHom.comp_assoc]
  have hid {N : Type u} [CommGroup N] {Z : Over S} (y : Z ⟶ diagonalizableGroup S N) : y ≫ diagonalizableMap S (MonoidHom.id N) = y := by
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_id]
  have hone {N N' : Type u} [CommGroup N] [CommGroup N'] {Z : Over S} (y : Z ⟶ diagonalizableGroup S N) : y ≫ diagonalizableMap S (1 : N' →* N) = 1 := by
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, map_one]
    exact MonoidHom.ext fun a ↦ map_one (diagonalizableGroupPoints Z y)
  have hφI : imageSections φ ≤ I := fun Z k x ⟨y, hy⟩ ↦ hle k ⟨y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂), by
    change φ.app k ((y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂)) *
      ψ.app k ((y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂)) = x
    rw [hchar, hchar, MonoidHom.fst_comp_inl, MonoidHom.fst_comp_inr, hid, hone]
    have e5 : ψ.app k (1 : Z ⟶ diagonalizableGroup S M₂) = 1 := map_one (ψ.1 (op Z) k.op)
    rw [e5, _root_.mul_one]
    exact hy⟩
  have hψI : imageSections ψ ≤ I := fun Z k x ⟨y, hy⟩ ↦ hle k ⟨y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂), by
    change φ.app k ((y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂)) *
      ψ.app k ((y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂)) = x
    rw [hchar, hchar, MonoidHom.snd_comp_inl, MonoidHom.snd_comp_inr, hid, hone]
    have e5 : φ.app k (1 : Z ⟶ diagonalizableGroup S M₁) = 1 := map_one (φ.1 (op Z) k.op)
    rw [e5, _root_.one_mul]
    exact hy⟩
  -- on the geometric fibres it is contained in `K`, so it is equal to `K`
  have hKm : IsMultSubgroup (imageSections ψ) := by
    rw [← eK]
    exact (hK.res g).res f
  have hKI : (K.res g).res f = I := by
    rw [eK]
    refine eq_of_le_of_hasTypeAt hKm hI hψI fun v ↦ ?_
    let c : Over.mk (geomPointOver v ≫ V.hom) ⟶ V := Over.homMk (geomPointOver v) rfl
    have hcv : c.left (closedPoint _) = v := geomPointOver_apply v
    -- the geometric point of `T` below
    let t₀ : T.left := (f ≫ g).left v
    obtain ⟨l, _, r, d, d', hdd, hd, hd'⟩ := exists_common_point (c ≫ f ≫ g) (Over.homMk (geomPointOver t₀) rfl : Over.mk (geomPointOver t₀ ≫ T.hom) ⟶ T)
      (closedPoint _) (closedPoint _) (by
        change (f ≫ g).left (c.left (closedPoint _)) = geomPointOver t₀ (closedPoint _)
        rw [hcv, geomPointOver_apply])
    have h1 : (imageSections ψ).res (d ≫ c) = I.res (d ≫ c) := by
      refine le_antisymm (res_mono hψI _) ?_
      have h2 := (h t₀).2.2 d' (I.res (d ≫ c)) (hI.res _) (hIc.res _)
      have e5 : (imageSections ψ).res (d ≫ c) = K.res ((d ≫ c) ≫ f ≫ g) := by
        rw [← eK, SubgroupSections.res_comp (f ≫ g) (d ≫ c), SubgroupSections.res_comp g f]
      have e6 : (d ≫ c) ≫ f ≫ g = d ≫ c ≫ f ≫ g := Category.assoc _ _ _
      rw [← SubgroupSections.res_comp, ← hdd, ← e6, ← e5] at h2
      exact h2
    obtain ⟨M, _, _, hM⟩ := hI.exists_hasTypeAt v
    refine ⟨M, inferInstance, inferInstance, ?_, hM⟩
    have hdv : (d ≫ c).left (closedPoint l) = v := by
      change c.left (d.left (closedPoint l)) = v
      rw [hd, hcv]
    rw [← hdv] at hM ⊢
    refine (hasTypeAt_res_iff (d ≫ c) _).mp ?_
    rw [h1]
    exact (hasTypeAt_res_iff (d ≫ c) _).mpr hM
  refine ⟨V, f, p, ?_, inferInstance, inferInstance, ?_⟩
  · change f₁.left (pullback.fst f₁.left f₂.left p) = t
    rw [hp₁, hv₁]
  · rw [hKI, eR]
    exact hφI

end Centre

end SGA.SGA3.ExposeXII
