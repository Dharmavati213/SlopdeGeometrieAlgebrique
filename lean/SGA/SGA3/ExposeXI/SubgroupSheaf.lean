/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.FreeQuotients
import SGA.SGA3.ExposeX.QuasiIsotrivial
import SGA.SGA3.ExposeXI.ClosedConditionDescent
import SGA.SGA3.ExposeXI.LimitModels
import SGA.SGA3.ExposeXI.SubgroupFunctor

/-!
# SGA 3, Exposé XI, 4.1: the sheaf of subgroups of multiplicative type

Let `G` be a group scheme over `S`, and `M` the functor of the subgroups of multiplicative type of `G` (`multSubgroupFunctor G`).

* `imageSections φ`: the image of a homomorphism `φ : H ⟶ G` over `T`, as a subgroup functor of `G_T`.
* `IsMultSubgroup.exists_etale`: over an étale neighbourhood of a point of `T`, every subgroup of multiplicative type is the image of a monomorphism
  from a diagonalizable group.
* `IsMultSubgroup.exists_closed`: if `G` is affine, a subgroup of multiplicative type is given by a closed subscheme.
* `exists_closed_le`, `exists_closed_eq`: the condition that two subgroups of multiplicative type are contained in each other (or equal) defines a
  closed subscheme of `T`.
* `isSheaf_multSubgroupFunctor`: if `G` is affine and of finite type over `S`, the functor `M` is a sheaf for the topology fpqc. This is the
  first part of condition a) in the proof of 4.1.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)} {T T' : Over S}

section Image

/-- The image of a homomorphism over `T`, as a subgroup functor of `G_T`. -/
noncomputable def imageSections (φ : HomSections H G T) : SubgroupSections G T where
  carrier Z f :=
    { carrier := {x | ∃ y : Z ⟶ H.X, φ.app f y = x}
      mul_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨y * z, φ.app_mul f y z⟩
      one_mem' := ⟨1, map_one (φ.1 (op Z) f.op)⟩
      inv_mem' := by
        rintro _ ⟨y, rfl⟩
        exact ⟨y⁻¹, map_inv (φ.1 (op Z) f.op) y⟩ }
  comp_mem Z Z' f k x := by
    rintro ⟨y, rfl⟩
    exact ⟨k ≫ y, φ.app_comp f k y⟩

lemma mem_imageSections (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) :
    x ∈ (imageSections φ).carrier f ↔ ∃ y : Z ⟶ H.X, φ.app f y = x := Iff.rfl

lemma res_imageSections (φ : HomSections H G T) (g : T' ⟶ T) : (imageSections φ).res g = imageSections (φ.res g) := rfl

/-- A homomorphism over `T` is a monomorphism if it is injective on points. -/
def IsMonoSections (φ : HomSections H G T) : Prop := ∀ ⦃Z : Over S⦄ (f : Z ⟶ T), Function.Injective (φ.app f)

lemma IsMonoSections.res {φ : HomSections H G T} (hφ : IsMonoSections φ) (g : T' ⟶ T) : IsMonoSections (φ.res g) :=
  fun _ f ↦ hφ (f ≫ g)

lemma image_homOfSectionsOver (φ : HomSections H G T) : SubgroupSections.image (homOfSectionsOver φ) = imageSections φ :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    rw [SubgroupSections.mem_image, mem_imageSections]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(leftPoints H f).symm y, (leftPoints G f).injective ?_⟩
      rw [← leftPoints_app, MulEquiv.apply_symm_apply]
      exact hy
    · rintro ⟨y, rfl⟩
      exact ⟨leftPoints H f y, leftPoints_app φ f y⟩

lemma mono_homOfSectionsOver {φ : HomSections H G T} (hφ : IsMonoSections φ) : Mono (homOfSectionsOver φ).hom.hom := ⟨fun {Z} a b hab ↦ by
  refine (GroupScheme.pointsMulEquiv T.hom H.X Z).injective (hφ (mapHom Z) ?_)
  exact (comp_homOfSectionsOver φ a).symm.trans ((congrArg _ hab).trans (comp_homOfSectionsOver φ b))⟩

lemma isMonoSections_sectionsOfHom (u : (GroupScheme.baseChange T.hom).obj H ⟶ (GroupScheme.baseChange T.hom).obj G) [Mono u.hom.hom] :
    IsMonoSections (sectionsOfHom u) := fun _ f _ _ hxy ↦
  (leftPoints H f).injective ((cancel_mono u.hom.hom).mp ((leftPoints G f).symm.injective hxy))

/-- The image of a monomorphism from a group of multiplicative type and of finite type is a subgroup of multiplicative type. -/
lemma isMultSubgroup_imageSections (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] {φ : HomSections H G T} (hφ : IsMonoSections φ) :
    IsMultSubgroup (imageSections φ) :=
  ⟨(GroupScheme.baseChange T.hom).obj H, homOfSectionsOver φ, hH.baseChange _, inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom T.hom)),
    mono_homOfSectionsOver hφ, image_homOfSectionsOver φ⟩

/-- Over an étale neighbourhood of a point of `T`, a subgroup of multiplicative type of `G_T` is the image of a monomorphism from a diagonalizable
group. -/
theorem IsMultSubgroup.exists_etale {K : SubgroupSections G T} (hK : IsMultSubgroup K) (t : T.left) :
    ∃ (V : Over S) (f : V ⟶ T) (v : V.left) (M : Type u) (_ : CommGroup M) (_ : Group.FG M)
      (φ : HomSections (Grp.mk (diagonalizableGroup S M)) G V), Etale f.left ∧ f.left v = t ∧ IsMonoSections φ ∧ K.res f = imageSections φ := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  obtain ⟨V₀, f, v, hf, hv, M, _, hM⟩ := exists_etale_isDiagonalizable hH t
  have hne : Nonempty V₀ := ⟨v⟩
  have hfg : Group.FG M := IsSplitBy.fg f hM
  obtain ⟨e⟩ := hM
  let V : Over S := Over.mk (f ≫ T.hom)
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S M)
  let i : (GroupScheme.baseChange V.hom).obj D ≅ (GroupScheme.baseChange f).obj H := baseChangeDiagonalizableGroupIso V.hom ≪≫ e.symm
  let u : (GroupScheme.baseChange V.hom).obj D ⟶ (GroupScheme.baseChange V.hom).obj G := i.hom ≫ pullHom f h
  have hmp : Mono (pullHom f h).hom.hom := mono_pullHom f h
  have hmi : Mono i.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).hom)
  have hmu : Mono u.hom.hom := inferInstanceAs (Mono (i.hom.hom.hom ≫ (pullHom f h).hom.hom))
  refine ⟨V, Over.homMk f rfl, v, M, inferInstance, hfg, sectionsOfHom u, hf, hv, isMonoSections_sectionsOfHom u, ?_⟩
  rw [← image_homOfSectionsOver, homOfSectionsOver_sectionsOfHom, image_comp_iso (T := V) i, image_pullHom]

end Image

section Closed

/-- A subgroup of multiplicative type of `G_T` is given by a monomorphism `C ⟶ T × G`. If `G` is affine over `S`, it is a closed immersion
(IX 2.5). -/
theorem IsMultSubgroup.exists_mono {K : SubgroupSections G T} (hK : IsMultSubgroup K) : ∃ (C : Over S) (c : C ⟶ T ⊗ G.X), Mono c ∧
    (IsAffineHom G.X.hom → IsClosedImmersion c.left) ∧
    ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ G.X), x ∈ K.carrier f ↔ ∃ l : Z ⟶ C, l ≫ c = lift f x := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  let C : Over S := (Over.map T.hom).obj H.X
  let p : C ⟶ G.X := GroupScheme.pointsMulEquiv T.hom G.X H.X h.hom.hom
  let c : C ⟶ T ⊗ G.X := lift (mapHom H.X) p
  have key {Z : Over S} (f : Z ⟶ T) (y : overLeft f ⟶ H.X) (x : Z ⟶ G.X) :
      y ≫ h.hom.hom = leftPoints G f x ↔ (Over.map T.hom).map y ≫ p = (overLeftIso f).hom ≫ x := by
    rw [← pointsMulEquiv_leftPoints, ← GroupScheme.pointsMulEquiv_comp]
    exact (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective.eq_iff.symm
  have hcm {Z : Over S} (f : Z ⟶ T) (y : overLeft f ⟶ H.X) : (overLeftIso f).inv ≫ (Over.map T.hom).map y ≫ mapHom H.X = f := by
    rw [Iso.inv_comp_eq]
    refine Over.OverMorphism.ext ?_
    change y.left ≫ H.X.hom = 𝟙 _ ≫ f.left
    rw [Category.id_comp]
    exact Over.w y
  have hmem {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) : x ∈ (SubgroupSections.image h).carrier f ↔ ∃ l : Z ⟶ C, l ≫ c = lift f x := by
    rw [SubgroupSections.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(overLeftIso f).inv ≫ (Over.map T.hom).map y, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
      · rw [Category.assoc, lift_fst, lift_fst, Category.assoc]
        exact hcm f y
      · rw [Category.assoc, lift_snd, lift_snd, Category.assoc, (key f y x).mp hy, Iso.inv_hom_id_assoc]
    · rintro ⟨l, hl⟩
      have h1 : l ≫ mapHom H.X = f := by
        have := congrArg (· ≫ fst _ _) hl
        simpa only [Category.assoc, c, lift_fst] using this
      have h2 : l ≫ p = x := by
        have := congrArg (· ≫ snd _ _) hl
        simpa only [Category.assoc, c, lift_snd] using this
      let y : overLeft f ⟶ H.X := Over.homMk l.left congr(($h1).left)
      have hy : (Over.map T.hom).map y = (overLeftIso f).hom ≫ l := Over.OverMorphism.ext (Category.id_comp _).symm
      exact ⟨y, (key f y x).mpr (by rw [hy, Category.assoc, h2])⟩
  let h' : H.X.left ⟶ pullback G.X.hom T.hom := h.hom.hom.left
  have hc : c.left = h' ≫ (pullbackSymmetry G.X.hom T.hom).hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
      have h1 : c.left ≫ pullback.fst T.hom G.X.hom = H.X.hom := congrArg CommaMorphism.left (lift_fst (mapHom H.X) p)
      exact h1.trans (Over.w h.hom.hom).symm
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
      exact congrArg CommaMorphism.left (lift_snd (mapHom H.X) p)
  have hml : Mono h' := inferInstanceAs (Mono ((Over.forget T.left).map h.hom.hom))
  refine ⟨C, c, ?_, fun hG ↦ ?_, fun Z f x ↦ hmem f x⟩
  · have : Mono c.left := by
      rw [hc]
      infer_instance
    exact (Over.forget S).mono_of_mono_map this
  · have hG' : IsAffineHom ((GroupScheme.baseChange T.hom).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom hG
    have : IsClosedImmersion h' := (exists_quotient_of_mono_affine hH h).1
    rw [hc]
    infer_instance

/-- A point lies in a subgroup of multiplicative type if it does so locally for the topology fpqc. -/
lemma IsMultSubgroup.mem_of_sieve {K : SubgroupSections G T} (hK : IsMultSubgroup K) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) {R : Sieve Z}
    (hR : R ∈ fpqc S Z) (h : ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R k → k ≫ x ∈ K.carrier (k ≫ f)) : x ∈ K.carrier f := by
  obtain ⟨C, c, hc, -, hmem⟩ := hK.exists_mono
  have hl ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (hk : R k) : ∃ l : Z' ⟶ C, l ≫ c = k ≫ lift f x := by
    rw [comp_lift]
    exact (hmem _ _).mp (h k hk)
  choose l hl using hl
  obtain ⟨m, hm, -⟩ := isSheaf_yoneda C R hR (fun Z' k hk ↦ l k hk) ((Presieve.compatible_iff_sieveCompatible _).mpr fun Z' Z'' k g hk ↦ by
    change l (g ≫ k) _ = g ≫ l k hk
    rw [← cancel_mono c, hl, Category.assoc, Category.assoc, hl])
  refine (hmem f x).mpr ⟨m, ?_⟩
  refine (isSheaf_yoneda (T ⊗ G.X) R hR).isSeparatedFor.ext fun Z' k hk ↦ ?_
  change k ≫ m ≫ c = k ≫ lift f x
  rw [← hl k hk, ← Category.assoc]
  exact congrArg (· ≫ c) (hm k hk)

/-- Two subgroups of multiplicative type are equal if they are equal on a covering for the topology fpqc. -/
lemma IsMultSubgroup.eq_of_sieve {K K' : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K') {R : Sieve T}
    (hR : R ∈ fpqc S T) (h : ∀ ⦃T' : Over S⦄ (k : T' ⟶ T), R k → K.res k = K'.res k) : K = K' := by
  have key (Z : Over S) (f : Z ⟶ T) (x : Z ⟶ G.X) (Z' : Over S) (k : Z' ⟶ Z) (hk : R (k ≫ f)) :
      k ≫ x ∈ K.carrier (k ≫ f) ↔ k ≫ x ∈ K'.carrier (k ≫ f) := by
    have h1 := congrArg (fun L : SubgroupSections G Z' ↦ k ≫ x ∈ L.carrier (𝟙 Z')) (h (k ≫ f) hk)
    simp only [SubgroupSections.mem_res, Category.id_comp] at h1
    exact iff_of_eq h1
  refine SubgroupSections.ext_mem fun Z f x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · exact hK'.mem_of_sieve f x (GrothendieckTopology.pullback_stable _ f hR) fun Z' k hk ↦ (key Z f x Z' k hk).mp (K.comp_mem f k x hx)
  · exact hK.mem_of_sieve f x (GrothendieckTopology.pullback_stable _ f hR) fun Z' k hk ↦ (key Z f x Z' k hk).mpr (K'.comp_mem f k x hx)

/-- The condition that one subgroup of multiplicative type is contained in another one defines a closed subscheme of `T`. -/
theorem exists_closed_le {K K' : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K') [IsAffineHom G.X.hom] :
    ∃ (C : Over S) (c : C ⟶ T), IsClosedImmersion c.left ∧ ∀ ⦃Z : Over S⦄ (f : Z ⟶ T),
      (∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (x : Z' ⟶ G.X), x ∈ K.carrier (k ≫ f) → x ∈ K'.carrier (k ≫ f)) ↔ ∃ l : Z ⟶ C, l ≫ c = f := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  obtain ⟨D, d, hdm, hd, hmem⟩ := hK'.exists_mono
  have := hd inferInstance
  -- the universal point of `H`, as a point of `G`
  let P : Over S := (Over.map T.hom).obj H.X
  let p : P ⟶ G.X := GroupScheme.pointsMulEquiv T.hom G.X H.X h.hom.hom
  have hp {Z : Over S} (l : Z ⟶ P) : l ≫ p ∈ (SubgroupSections.image h).carrier (l ≫ mapHom H.X) := by
    let y : overLeft (l ≫ mapHom H.X) ⟶ H.X := Over.homMk l.left rfl
    refine ⟨y, (GroupScheme.pointsMulEquiv T.hom G.X _).injective ?_⟩
    refine (GroupScheme.pointsMulEquiv_comp T.hom G.X y h.hom.hom).trans (Eq.trans ?_ (pointsMulEquiv_leftPoints _ _).symm)
    rw [← Category.assoc]
    exact congrArg (· ≫ p) (Over.OverMorphism.ext (Category.id_comp _).symm)
  have hp' {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) (hx : x ∈ (SubgroupSections.image h).carrier f) :
      ∃ l : Z ⟶ P, l ≫ mapHom H.X = f ∧ l ≫ p = x := by
    obtain ⟨y, hy⟩ := hx
    refine ⟨(overLeftIso f).inv ≫ (Over.map T.hom).map y, ?_, ?_⟩
    · rw [Category.assoc, Iso.inv_comp_eq]
      refine Over.OverMorphism.ext ?_
      change y.left ≫ H.X.hom = 𝟙 _ ≫ f.left
      rw [Category.id_comp]
      exact Over.w y
    · rw [Category.assoc, Iso.inv_comp_eq, ← GroupScheme.pointsMulEquiv_comp, ← pointsMulEquiv_leftPoints]
      exact congrArg _ hy
  -- transport to schemes over `T`
  let Y : Over T.left := H.X
  let Q : Over T.left := Over.mk (fst T G.X).left
  let j : Over.mk (d.left ≫ (fst T G.X).left) ⟶ Q := Over.homMk d.left rfl
  have hj : IsClosedImmersion j.left := ‹IsClosedImmersion d.left›
  let q : P ⟶ T ⊗ G.X := lift (mapHom H.X) p
  let r₀ : Y ⟶ Q := Over.homMk q.left (congrArg CommaMorphism.left (lift_fst (mapHom H.X) p))
  obtain ⟨X', t, ht, hX'⟩ := ExposeVIII.exists_closed_transporter (X := 𝟙_ (Over T.left)) hH.isEssentiallyFree.isEssentiallyProjective
    (snd _ _ ≫ r₀) j
  have htl : t.left = X'.hom := by simpa using! Over.w t
  let c : (Over.map T.hom).obj X' ⟶ T := mapHom X'
  have hcl : IsClosedImmersion c.left := by
    rw [htl] at ht
    exact ht
  refine ⟨(Over.map T.hom).obj X', c, hcl, fun Z f ↦ ?_⟩
  let Z₁ : Over T.left := overLeft f
  have h1 : (∃ l : Z₁ ⊗ Y ⟶ Over.mk (d.left ≫ (fst T G.X).left), l ≫ j = toUnit Z₁ ▷ Y ≫ snd _ _ ≫ r₀) ↔ ∃ x' : Z₁ ⟶ X', x' ≫ t = toUnit Z₁ := hX' (toUnit Z₁)
  have h2 : (∃ x' : Z₁ ⟶ X', x' ≫ t = toUnit Z₁) ↔ ∃ l : Z ⟶ (Over.map T.hom).obj X', l ≫ c = f := by
    constructor
    · rintro ⟨x', -⟩
      refine ⟨(overLeftIso f).inv ≫ (Over.map T.hom).map x', ?_⟩
      rw [Category.assoc, Iso.inv_comp_eq]
      refine Over.OverMorphism.ext ?_
      change x'.left ≫ X'.hom = 𝟙 _ ≫ f.left
      rw [Category.id_comp]
      exact Over.w x'
    · rintro ⟨l, hl⟩
      exact ⟨Over.homMk l.left congr(($hl).left), toUnit_unique _ _⟩
  rw [← h2, ← h1]
  rw [← Category.assoc, whiskerRight_snd]
  constructor
  · intro hle
    -- the universal point of `H` over `Z`
    let W : Over S := (Over.map T.hom).obj (Z₁ ⊗ Y)
    let k : W ⟶ Z := (Over.map T.hom).map (fst Z₁ Y) ≫ (overLeftIso f).hom
    let l : W ⟶ P := (Over.map T.hom).map (snd Z₁ Y)
    have hkl : l ≫ mapHom H.X = k ≫ f := by
      refine Over.OverMorphism.ext ?_
      have e1 : (snd Z₁ Y).left ≫ H.X.hom = (Z₁ ⊗ Y).hom := Over.w (snd Z₁ Y)
      have e2 : (fst Z₁ Y).left ≫ f.left = (Z₁ ⊗ Y).hom := Over.w (fst Z₁ Y)
      change (snd Z₁ Y).left ≫ H.X.hom = ((fst Z₁ Y).left ≫ 𝟙 _) ≫ f.left
      rw [Category.comp_id, e1, e2]
    have hx : l ≫ p ∈ (SubgroupSections.image h).carrier (k ≫ f) := hkl ▸ hp l
    obtain ⟨m, hm⟩ := (hmem _ _).mp (hle k (l ≫ p) hx)
    refine ⟨Over.homMk m.left ?_, Over.OverMorphism.ext ?_⟩
    · have e1 := congrArg (fun z : W ⟶ T ⊗ G.X ↦ (z ≫ fst T G.X).left) hm
      simp only [lift_fst] at e1
      have e2 : (k ≫ f).left = (Z₁ ⊗ Y).hom := by
        rw [← hkl]
        exact Over.w (snd Z₁ Y)
      exact ((Category.assoc _ _ _).symm.trans e1).trans e2
    · have e1 : m ≫ d = l ≫ q := by
        rw [hm, comp_lift, hkl]
      have e2 : m.left ≫ d.left = l.left ≫ q.left := congrArg CommaMorphism.left e1
      exact e2
  · rintro ⟨m, hm⟩ Z' k x hx
    obtain ⟨l, hl1, hl2⟩ := hp' (k ≫ f) x hx
    let z : overLeft (k ≫ f) ⟶ Z₁ := Over.homMk k.left rfl
    let y : overLeft (k ≫ f) ⟶ Y := Over.homMk l.left congr(($hl1).left)
    have e1 : lift z y ≫ m ≫ j = y ≫ r₀ := by rw [hm, lift_snd_assoc]
    rw [← Category.assoc] at e1
    refine (hmem _ _).mpr ⟨(overLeftIso (k ≫ f)).inv ≫ (Over.homMk (lift z y ≫ m).left (by
      have e2 : (lift z y ≫ m).left ≫ d.left ≫ (fst T G.X).left = (k ≫ f).left := Over.w (lift z y ≫ m)
      have e3 : D.hom = d.left ≫ (fst T G.X).left ≫ T.hom := by rw [Over.w, Over.w]
      change (lift z y ≫ m).left ≫ D.hom = (k ≫ f).left ≫ T.hom
      rw [e3, reassoc_of% e2]) : (Over.map T.hom).obj (overLeft (k ≫ f)) ⟶ D), ?_⟩
    rw [Category.assoc, Iso.inv_comp_eq]
    refine Over.OverMorphism.ext ?_
    have e2 : l ≫ q = lift (k ≫ f) x := by rw [comp_lift, hl1, hl2]
    have e3 : (lift z y ≫ m).left ≫ d.left = l.left ≫ q.left := by
      have := congrArg CommaMorphism.left e1
      exact this
    change (lift z y ≫ m).left ≫ d.left = 𝟙 _ ≫ (lift (k ≫ f) x).left
    rw [Category.id_comp, e3, ← e2]
    rfl

/-- The condition that two subgroups of multiplicative type are equal defines a closed subscheme of `T`. -/
theorem exists_closed_eq {K K' : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K') [IsAffineHom G.X.hom] :
    ∃ (C : Over S) (c : C ⟶ T), IsClosedImmersion c.left ∧ ∀ ⦃Z : Over S⦄ (f : Z ⟶ T), K.res f = K'.res f ↔ ∃ l : Z ⟶ C, l ≫ c = f := by
  obtain ⟨C₁, c₁, h₁, hc₁⟩ := exists_closed_le hK hK'
  obtain ⟨C₂, c₂, h₂, hc₂⟩ := exists_closed_le hK' hK
  let C : Over S := Over.mk (pullback.fst c₁.left c₂.left ≫ C₁.hom)
  let a : C ⟶ C₁ := Over.homMk (pullback.fst c₁.left c₂.left) rfl
  let b : C ⟶ C₂ := Over.homMk (pullback.snd c₁.left c₂.left) (by
    change _ = pullback.fst c₁.left c₂.left ≫ C₁.hom
    rw [← Over.w c₁, pullback.condition_assoc, Over.w c₂])
  have hab : a ≫ c₁ = b ≫ c₂ := Over.OverMorphism.ext pullback.condition
  refine ⟨C, a ≫ c₁, inferInstanceAs (IsClosedImmersion (pullback.fst c₁.left c₂.left ≫ c₁.left)), fun Z f ↦ ?_⟩
  have key : K.res f = K'.res f ↔ (∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (x : Z' ⟶ G.X), x ∈ K.carrier (k ≫ f) → x ∈ K'.carrier (k ≫ f)) ∧
      ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (x : Z' ⟶ G.X), x ∈ K'.carrier (k ≫ f) → x ∈ K.carrier (k ≫ f) := by
    constructor
    · intro e
      have h (Z' : Over S) (k : Z' ⟶ Z) (x : Z' ⟶ G.X) : x ∈ K.carrier (k ≫ f) ↔ x ∈ K'.carrier (k ≫ f) :=
        iff_of_eq (congrArg (fun L : SubgroupSections G Z ↦ x ∈ L.carrier k) e)
      exact ⟨fun Z' k x ↦ (h Z' k x).mp, fun Z' k x ↦ (h Z' k x).mpr⟩
    · rintro ⟨e, e'⟩
      exact SubgroupSections.ext_mem fun Z' k x ↦ ⟨e k x, e' k x⟩
  rw [key, hc₁, hc₂]
  constructor
  · rintro ⟨⟨l₁, rfl⟩, l₂, hl₂⟩
    refine ⟨Over.homMk (pullback.lift l₁.left l₂.left (congrArg CommaMorphism.left hl₂.symm)) ?_, ?_⟩
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ C₁.hom = _
      rw [pullback.lift_fst_assoc, Over.w]
    · rw [← Category.assoc]
      congr 1
      exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  · rintro ⟨l, rfl⟩
    exact ⟨⟨l ≫ a, Category.assoc _ _ _⟩, l ≫ b, by rw [hab, Category.assoc]⟩

end Closed

end SGA.SGA3.ExposeXI
