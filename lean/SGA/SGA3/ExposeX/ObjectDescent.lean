/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.GroupDescent

/-!
# Descent of affine schemes, in terms of points

Let `P ⟶ S` be a morphism which has sections locally for the fpqc topology, and let `Y'` be a scheme over `P`. A descent datum
(`ObjDescent`) identifies, for every `S`-scheme `Z` with two maps `a, b : Z ⟶ P`, the points of `Y'` over `a` and over `b`. This is
`SGA.SGA3.ExposeX.GroupDescent` without group structures.

* `ObjDescent.exists_over`: if `Y'` is affine over `P`, the descent datum comes from a scheme over `S`, affine over `S` (SGA 1 VIII 2.1).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open SGA.SGA3.ExposeVIII SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {P : Over S} {Y' : Over P.left}

/-- The points of `Y'` over a map `a : Z ⟶ P`. -/
abbrev OPts (Y' : Over P.left) {Z : Over S} (a : Z ⟶ P) : Type u := overLeft a ⟶ Y'

section Pull

variable {Z Z' Z'' : Over S} {a : Z ⟶ P} {a' : Z' ⟶ P} {a'' : Z'' ⟶ P}

/-- The inverse image of a point along a map `h : Z' ⟶ Z`. -/
noncomputable def pullO (h : Z' ⟶ Z) (e : h ≫ a = a') (x : OPts Y' a) : OPts Y' a' :=
  (Over.homMk h.left congr(($e).left) : overLeft a' ⟶ overLeft a) ≫ x

lemma pullO_left (h : Z' ⟶ Z) (e : h ≫ a = a') (x : OPts Y' a) : (pullO h e x).left = h.left ≫ x.left := rfl

lemma oPts_ext {x y : OPts Y' a} (h : x.left = y.left) : x = y := Over.OverMorphism.ext h

lemma pullO_pullO (h : Z' ⟶ Z) (e : h ≫ a = a') (h' : Z'' ⟶ Z') (e' : h' ≫ a' = a'') (x : OPts Y' a) :
    pullO h' e' (pullO h e x) = pullO (h' ≫ h) (by rw [Category.assoc, e, e']) x :=
  oPts_ext (Category.assoc _ _ _).symm

lemma pullO_id (e : 𝟙 Z ≫ a = a) (x : OPts Y' a) : pullO (𝟙 Z) e x = x := oPts_ext (Category.id_comp _)

lemma pullO_congr {h h' : Z' ⟶ Z} (hh : h = h') (e : h ≫ a = a') (x : OPts Y' a) :
    pullO h e x = pullO h' (hh ▸ e) x := by
  subst hh
  rfl

end Pull

section Raw

variable (Y') in
/-- The scheme `Y'`, as a scheme over `S`. -/
noncomputable abbrev totalO : Over S := Over.mk (Y'.hom ≫ P.hom)

variable (Y') in
/-- The structure morphism of `Y'`, over `S`. -/
noncomputable abbrev projO : totalO Y' ⟶ P := Over.homMk Y'.hom rfl

variable {Z Z' : Over S} {a : Z ⟶ P}

/-- A point of `Y'` over `a`, as a map to the scheme `Y'`. -/
noncomputable def rawO (x : OPts Y' a) : Z ⟶ totalO Y' := Over.homMk x.left (by
  change x.left ≫ Y'.hom ≫ P.hom = Z.hom
  have h : x.left ≫ Y'.hom = a.left := Over.w x
  rw [reassoc_of% h, Over.w])

lemma rawO_proj (x : OPts Y' a) : rawO x ≫ projO Y' = a := Over.OverMorphism.ext (Over.w x)

lemma rawO_injective {x y : OPts Y' a} (h : rawO x = rawO y) : x = y := oPts_ext congr(($h).left)

/-- A map to the scheme `Y'`, as a point of `Y'`. -/
noncomputable def ofRawO (x : Z ⟶ totalO Y') (e : x ≫ projO Y' = a) : OPts Y' a :=
  Over.homMk x.left congr(($e).left)

lemma rawO_ofRawO (x : Z ⟶ totalO Y') (e : x ≫ projO Y' = a) : rawO (ofRawO x e) = x := Over.OverMorphism.ext rfl

lemma ofRawO_rawO (x : OPts Y' a) : ofRawO (rawO x) (rawO_proj x) = x := oPts_ext rfl

lemma rawO_pullO {a' : Z' ⟶ P} (h : Z' ⟶ Z) (e : h ≫ a = a') (x : OPts Y' a) : rawO (pullO h e x) = h ≫ rawO x :=
  Over.OverMorphism.ext rfl

end Raw

variable (Y') in
/-- A descent datum on the group scheme `Y'` over `P`. -/
structure ObjDescent where
  /-- The identification of the points of `Y'` over two maps to `P`. -/
  tr {Z : Over S} (a b : Z ⟶ P) : OPts Y' a → OPts Y' b
  tr_pull {Z Z' : Over S} {a b : Z ⟶ P} {a' b' : Z' ⟶ P} (h : Z' ⟶ Z) (e : h ≫ a = a') (e' : h ≫ b = b')
    (x : OPts Y' a) : tr a' b' (pullO h e x) = pullO h e' (tr a b x)
  tr_tr {Z : Over S} (a b c : Z ⟶ P) (x : OPts Y' a) : tr b c (tr a b x) = tr a c x
  tr_self {Z : Over S} (a : Z ⟶ P) (x : OPts Y' a) : tr a a x = x

namespace ObjDescent

variable (D : ObjDescent Y')

/-- The points of `Y'` with values in `T × P` which are compatible with the descent datum. -/
def sections (T : Over S) : Set (OPts Y' (snd T P)) :=
  {y | ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (a b : Z ⟶ P),
    D.tr a b (pullO (lift k a) (lift_snd k a) y) = pullO (lift k b) (lift_snd k b) y}

lemma mem_sections {T : Over S} {y : OPts Y' (snd T P)} : y ∈ D.sections T ↔ ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (a b : Z ⟶ P),
    D.tr a b (pullO (lift k a) (lift_snd k a) y) = pullO (lift k b) (lift_snd k b) y := Iff.rfl

lemma pull_mem {T T' : Over S} (g : T' ⟶ T) {y : OPts Y' (snd T P)} (hy : y ∈ D.sections T) :
    pullO (g ▷ P) (whiskerRight_snd g P) y ∈ D.sections T' := fun Z k a b ↦ by
  rw [pullO_pullO, pullO_pullO, pullO_congr (lift_whiskerRight k a g), pullO_congr (lift_whiskerRight k b g)]
  exact hy (k ≫ g) a b

/-- The functor defined by the descent datum. -/
noncomputable def setFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := D.sections T.unop
  map {T T'} g := TypeCat.ofHom fun y ↦ ⟨pullO (g.unop ▷ P) (whiskerRight_snd g.unop P) y.1, D.pull_mem g.unop y.2⟩
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext ?_
    exact (pullO_congr (id_whiskerRight _ _) (whiskerRight_snd (𝟙 T.unop) P) y.1).trans (pullO_id (Category.id_comp _) y.1)
  map_comp {T T' T''} g g' := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext ?_
    have h1 := pullO_pullO (g.unop ▷ P) (whiskerRight_snd g.unop P) (g'.unop ▷ P) (whiskerRight_snd g'.unop P) y.1
    have h2 := pullO_congr (comp_whiskerRight g'.unop g.unop P) (whiskerRight_snd (g'.unop ≫ g.unop) P) y.1
    exact h2.trans h1.symm

/-- The identity of `Y'`, as a point. -/
noncomputable def idPt : OPts Y' (projO Y') := ofRawO (𝟙 _) (Category.id_comp _)

lemma pull_idPt {Z : Over S} {a : Z ⟶ P} (x : OPts Y' a) : pullO (rawO x) (rawO_proj x) idPt = x :=
  oPts_ext (Category.comp_id _)

/-- The universal section. -/
noncomputable def univ : D.sections (totalO Y') :=
  ⟨D.tr (fst _ P ≫ projO Y') (snd _ P) (pullO (fst _ P) rfl idPt), fun Z k a b ↦ by
    rw [← D.tr_pull (lift k a) (a' := k ≫ projO Y') (by rw [lift_fst_assoc]) (lift_snd k a),
      ← D.tr_pull (lift k b) (a' := k ≫ projO Y') (by rw [lift_fst_assoc]) (lift_snd k b), D.tr_tr, pullO_pullO, pullO_pullO,
      pullO_congr (lift_fst k a), pullO_congr (lift_fst k b)]⟩

/-- The point of `Y'` over `a` defined by a section over `Z`. -/
noncomputable def sectionPt {Z : Over S} (a : Z ⟶ P) (s : D.sections Z) : OPts Y' a := pullO (lift (𝟙 Z) a) (lift_snd _ _) s.1

lemma sectionPt_apply {Z : Over S} (a : Z ⟶ P) (s : D.sections Z) :
    D.sectionPt a s = pullO (lift (𝟙 Z) a) (lift_snd _ _) s.1 := rfl

lemma tr_sectionPt {Z : Over S} (a b : Z ⟶ P) (s : D.sections Z) : D.tr a b (D.sectionPt a s) = D.sectionPt b s :=
  s.2 (𝟙 Z) a b

lemma sectionPt_map {Z Z' : Over S} (a : Z ⟶ P) (h : Z' ⟶ Z) (s : D.sections Z) :
    D.sectionPt (h ≫ a) ⟨pullO (h ▷ P) (whiskerRight_snd h P) s.1, D.pull_mem h s.2⟩ = pullO h rfl (D.sectionPt a s) := by
  rw [sectionPt_apply, sectionPt_apply, pullO_pullO, pullO_pullO]
  refine pullO_congr ?_ _ _
  ext1 <;> simp

/-- The section defined by a point of `Y'`. -/
noncomputable def ptSection {Z : Over S} {a : Z ⟶ P} (x : OPts Y' a) : D.sections Z :=
  ⟨pullO (rawO x ▷ P) (whiskerRight_snd (rawO x) P) D.univ.1, D.pull_mem (rawO x) D.univ.2⟩

lemma ptSection_coe {Z : Over S} {a : Z ⟶ P} (x : OPts Y' a) :
    (D.ptSection x).1 = D.tr (fst Z P ≫ a) (snd Z P) (pullO (fst Z P) rfl x) := by
  change pullO (rawO x ▷ P) (whiskerRight_snd (rawO x) P) (D.tr _ _ _) = _
  rw [← D.tr_pull (rawO x ▷ P) (a' := fst Z P ≫ a) (by rw [whiskerRight_fst_assoc, rawO_proj]) (whiskerRight_snd _ P),
    pullO_pullO, pullO_congr (whiskerRight_fst (rawO x) P)]
  congr 1

lemma sectionPt_ptSection {Z : Over S} {a : Z ⟶ P} (x : OPts Y' a) : D.sectionPt a (D.ptSection x) = x := by
  rw [sectionPt_apply, ptSection_coe, ← D.tr_pull (lift (𝟙 Z) a) (a' := a) (by rw [lift_fst_assoc, Category.id_comp])
    (lift_snd _ _), D.tr_self, pullO_pullO, pullO_congr (lift_fst (𝟙 Z) a), pullO_id]

lemma ptSection_sectionPt {Z : Over S} (a : Z ⟶ P) (s : D.sections Z) : D.ptSection (D.sectionPt a s) = s := by
  refine Subtype.ext ?_
  have h1 : pullO (fst Z P) rfl (D.sectionPt a s) = pullO (lift (fst Z P) (fst Z P ≫ a)) (lift_snd _ _) s.1 := by
    rw [sectionPt_apply, pullO_pullO]
    refine pullO_congr ?_ _ _
    ext1 <;> simp
  rw [ptSection_coe, h1, s.2 (fst Z P) (fst Z P ≫ a) (snd Z P), pullO_congr (lift_fst_snd (X := Z) (Y := P)), pullO_id]

/-- The sections over `Z` are the points of `Y'` over any map `a : Z ⟶ P`. -/
noncomputable def sectionPtEquiv {Z : Over S} (a : Z ⟶ P) : D.sections Z ≃ OPts Y' a :=
  { toFun := D.sectionPt a
    invFun := D.ptSection
    left_inv := D.ptSection_sectionPt a
    right_inv := D.sectionPt_ptSection }

/-- The universal section, as a section of the functor. -/
noncomputable def univ' : D.setFunctor.obj (op (totalO Y')) := D.univ

/-- The restriction of the functor to schemes over `P` is represented by `Y'`. -/
theorem representsOver_univ : RepresentsOver D.setFunctor (projO Y') D.univ' := by
  intro Z t
  have key (x : OPts Y' t) : D.setFunctor.map (rawO x).op D.univ' = D.ptSection x := rfl
  constructor
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
    have h1 : D.setFunctor.map φ.op D.univ' = D.setFunctor.map ψ.op D.univ' := h
    rw [← rawO_ofRawO φ hφ, ← rawO_ofRawO ψ hψ, key, key] at h1
    have h2 := congrArg (D.sectionPt t) h1
    rw [sectionPt_ptSection, sectionPt_ptSection] at h2
    refine Subtype.ext ?_
    change φ = ψ
    rw [← rawO_ofRawO φ hφ, ← rawO_ofRawO ψ hψ, h2]
  · intro s
    exact ⟨⟨rawO (D.sectionPt t s), rawO_proj _⟩, D.ptSection_sectionPt t s⟩

/-- The group functor defined by a descent datum is a sheaf for the fpqc topology. -/
theorem isSheaf : Presieve.IsSheaf (fpqc S) D.setFunctor := by
  intro T R hR
  -- separatedness for maps to the scheme `Y'`
  have hsep {Z : Over S} (f : Z ⟶ T) {y y' : Z ⟶ totalO Y'} (h : ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R (k ≫ f) → k ≫ y = k ≫ y') :
      y = y' := (isSheaf_yoneda (totalO Y') _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext
        fun Z' k hk ↦ h k hk
  have hsepP {Z : Over S} (f : Z ⟶ T) {y y' : Z ⟶ P} (h : ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R (k ≫ f) → k ≫ y = k ≫ y') :
      y = y' := (isSheaf_yoneda P _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext
        fun Z' k hk ↦ h k hk
  intro y hy
  -- the value of a section at a point of `Z × P`
  obtain ⟨val, hdef⟩ : ∃ val : ∀ {Z : Over S} (f : Z ⟶ T) (_ : R f) (a : Z ⟶ P), OPts Y' a,
      ∀ {Z : Over S} (f : Z ⟶ T) (hf : R f) (a : Z ⟶ P),
        val f hf a = pullO (lift (𝟙 Z) a) (lift_snd _ _) (show D.sections Z from y f hf).1 :=
    ⟨fun {Z} f hf a ↦ pullO (lift (𝟙 Z) a) (lift_snd _ _) (show D.sections Z from y f hf).1, fun _ _ _ ↦ rfl⟩
  have hyc {Z Z' : Over S} (f : Z ⟶ T) (hf : R f) (k : Z' ⟶ Z) (hf' : R (k ≫ f)) :
      (show D.sections Z' from y (k ≫ f) hf').1 =
        pullO (k ▷ P) (whiskerRight_snd k P) (show D.sections Z from y f hf).1 :=
    congrArg Subtype.val ((Presieve.compatible_iff_sieveCompatible y).mp hy f k hf)
  have hres {Z Z' : Over S} (f : Z ⟶ T) (hf : R f) (m : Z' ⟶ Z ⊗ P) (hm : R ((m ≫ fst Z P) ≫ f)) (c : Z' ⟶ P)
      (e : m ≫ snd Z P = c) : pullO m e (show D.sections Z from y f hf).1 = val ((m ≫ fst Z P) ≫ f) hm c := by
    subst e
    rw [hdef, hyc f hf (m ≫ fst Z P) hm, pullO_pullO]
    refine pullO_congr ?_ _ _
    ext1 <;> simp
  have hval {Z Z' : Over S} (f : Z ⟶ T) (hf : R f) (a : Z ⟶ P) (k : Z' ⟶ Z) (f' : Z' ⟶ T) (hf' : R f') (e : k ≫ f = f')
      (a' : Z' ⟶ P) (ea : k ≫ a = a') : pullO k ea (val f hf a) = val f' hf' a' := by
    subst e ea
    rw [hdef, hdef, hyc f hf k hf', pullO_pullO, pullO_pullO]
    refine pullO_congr ?_ _ _
    ext1 <;> simp
  have htr {Z : Over S} (f : Z ⟶ T) (hf : R f) (a b : Z ⟶ P) : D.tr a b (val f hf a) = val f hf b := by
    rw [hdef, hdef]
    exact (show D.sections Z from y f hf).2 (𝟙 Z) a b
  -- glue on `T × P`
  let fam : Presieve.FamilyOfElements (yoneda.obj (totalO Y')) (R.pullback (fst T P)).arrows :=
    fun Z m hm ↦ rawO (val (m ≫ fst T P) hm (m ≫ snd T P))
  have hfam : fam.Compatible := by
    refine (Presieve.compatible_iff_sieveCompatible fam).mpr fun Z Z' m k hm ↦ ?_
    change rawO (val ((k ≫ m) ≫ fst T P) _ ((k ≫ m) ≫ snd T P)) = k ≫ rawO (val (m ≫ fst T P) hm (m ≫ snd T P))
    rw [← rawO_pullO k (a' := (k ≫ m) ≫ snd T P) (Category.assoc _ _ _).symm]
    exact congrArg rawO (hval _ _ _ k _ _ (Category.assoc _ _ _).symm _ (Category.assoc _ _ _).symm).symm
  obtain ⟨z, hz, -⟩ := isSheaf_yoneda (totalO Y') (R.pullback (fst T P))
    (GrothendieckTopology.pullback_stable _ (fst T P) hR) fam hfam
  have hz' {Z : Over S} (m : Z ⟶ T ⊗ P) (hm : R (m ≫ fst T P)) : m ≫ z = rawO (val (m ≫ fst T P) hm (m ≫ snd T P)) :=
    hz m hm
  have hzp : z ≫ projO Y' = snd T P := hsepP (fst T P) fun Z m hm ↦ by
    rw [← Category.assoc, hz' m hm, rawO_proj]
  let w : OPts Y' (snd T P) := ofRawO z hzp
  have hw {Z : Over S} (m : Z ⟶ T ⊗ P) (hm : R (m ≫ fst T P)) : rawO (pullO m rfl w) = rawO (val (m ≫ fst T P) hm (m ≫ snd T P)) := by
    rw [rawO_pullO, rawO_ofRawO, hz' m hm]
  have hwval {Z : Over S} (f : Z ⟶ T) (hf : R f) (a : Z ⟶ P) : pullO (lift f a) (lift_snd f a) w = val f hf a := by
    have e1 : lift f a ≫ fst T P = f := lift_fst f a
    have hm : R (lift f a ≫ fst T P) := by rwa [e1]
    have h1 := hw (lift f a) hm
    have h2 : rawO (val (lift f a ≫ fst T P) hm (lift f a ≫ snd T P)) = rawO (val f hf a) := by
      have h3 := hval _ hm (lift f a ≫ snd T P) (𝟙 Z) f hf (by rw [Category.id_comp, e1]) a (by rw [Category.id_comp, lift_snd])
      rw [← h3, rawO_pullO, Category.id_comp]
    exact rawO_injective ((rawO_pullO _ _ _).trans ((rawO_pullO _ _ _).symm.trans (h1.trans h2)))
  have hwmem : w ∈ D.sections T := fun Z k a b ↦ rawO_injective (hsep k fun Z' m hm ↦ by
    rw [← rawO_pullO m (a' := m ≫ b) rfl, ← rawO_pullO m (a' := m ≫ b) rfl, ← D.tr_pull m (a' := m ≫ a) rfl rfl, pullO_pullO, pullO_pullO]
    have e (c : Z ⟶ P) : pullO (m ≫ lift k c) (by rw [Category.assoc, lift_snd]) w = val (m ≫ k) hm (m ≫ c) :=
      (pullO_congr (comp_lift m k c) _ w).trans (hwval (m ≫ k) hm (m ≫ c))
    rw [e a, e b, htr])
  refine ⟨⟨w, hwmem⟩, fun Z f hf ↦ Subtype.ext ?_, fun v hv ↦ Subtype.ext (rawO_injective (hsep (fst T P) fun Z m hm ↦ ?_))⟩
  · -- the restriction of `w` along `f`
    refine rawO_injective (hsep (fst Z P ≫ f) fun Z' m hm ↦ ?_)
    have hm' : R ((m ≫ fst Z P) ≫ f) := by rwa [Category.assoc]
    have e1 : m ≫ f ▷ P = lift ((m ≫ fst Z P) ≫ f) (m ≫ snd Z P) := by ext1 <;> simp
    have h1 := hres f hf m hm' _ rfl
    have h2 := hwval _ hm' (m ≫ snd Z P)
    have h3 : pullO (m ≫ f ▷ P) (by rw [Category.assoc, whiskerRight_snd]) w = pullO m rfl (show D.sections Z from y f hf).1 :=
      (pullO_congr e1 _ w).trans (h2.trans h1.symm)
    have h4 := congrArg rawO h3
    rw [rawO_pullO, rawO_pullO, Category.assoc] at h4
    exact h4
  · have h1 : pullO ((m ≫ fst T P) ▷ P) (whiskerRight_snd _ P) (show D.sections T from v).1 =
        (show D.sections Z from y (m ≫ fst T P) hm).1 := congrArg Subtype.val (hv (m ≫ fst T P) hm)
    have e1 : m = lift (𝟙 Z) (m ≫ snd T P) ≫ (m ≫ fst T P) ▷ P := by ext1 <;> simp
    have h2 : pullO m rfl (show D.sections T from v).1 = val (m ≫ fst T P) hm (m ≫ snd T P) := by
      rw [hdef, ← h1, pullO_pullO]
      exact pullO_congr e1 _ _
    have h3 := (congrArg rawO h2).trans (hw m hm).symm
    rw [rawO_pullO, rawO_pullO] at h3
    exact h3

/-- The functor of a descent datum on an affine scheme is represented by a scheme. -/
theorem exists_representableBy [IsAffineHom Y'.hom] (hP : HasLocalSections P) :
    ∃ X : Over S, IsAffineHom X.hom ∧ Nonempty (D.setFunctor.RepresentableBy X) := by
  refine exists_representableBy_of_localRepresentation D.isSheaf fun s ↦ ?_
  obtain ⟨U, B, f, σ, hs, h1, h2, h3, hσ⟩ := hP s
  let B₁ : Over S := Over.mk (f ≫ U.ι)
  let σ₁ : B₁ ⟶ P := Over.homMk σ hσ
  let W : Over S := Over.mk (pullback.snd Y'.hom σ ≫ f ≫ U.ι)
  let π : W ⟶ B₁ := Over.homMk (pullback.snd Y'.hom σ) rfl
  let q : W ⟶ totalO Y' := Over.homMk (pullback.fst Y'.hom σ) (by
    change pullback.fst Y'.hom σ ≫ Y'.hom ≫ P.hom = pullback.snd Y'.hom σ ≫ f ≫ U.ι
    rw [pullback.condition_assoc, hσ])
  have haff : IsAffineHom (pullback.snd Y'.hom σ) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback Y'.hom σ) ‹IsAffineHom Y'.hom›
  have hq : q ≫ projO Y' = π ≫ σ₁ := Over.OverMorphism.ext pullback.condition
  have hrep : RepresentsOver D.setFunctor π (D.setFunctor.map q.op D.univ') := by
    intro Z t
    have hmap (φ : Z ⟶ W) : D.setFunctor.map φ.op (D.setFunctor.map q.op D.univ') = D.setFunctor.map (φ ≫ q).op D.univ' :=
      (map_comp_op_apply (F := D.setFunctor) φ q D.univ').symm
    constructor
    · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
      have h4 : D.setFunctor.map (φ ≫ q).op D.univ' = D.setFunctor.map (ψ ≫ q).op D.univ' :=
        (hmap φ).symm.trans (Eq.trans h (hmap ψ))
      have h5 : φ ≫ q = ψ ≫ q := D.representsOver_univ.ext (by
        rw [Category.assoc, Category.assoc, hq, reassoc_of% hφ, reassoc_of% hψ]) h4
      refine Subtype.ext (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
      · exact congr(($h5).left)
      · exact congr(($(hφ.trans hψ.symm)).left)
    · intro x
      obtain ⟨φ, hφ, hx⟩ := D.representsOver_univ.exists_eq (t ≫ σ₁) x
      let ψ : Z ⟶ W := Over.homMk (pullback.lift φ.left t.left congr(($hφ).left)) (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ f ≫ U.ι = Z.hom
        rw [pullback.lift_snd_assoc]
        exact Over.w t)
      have hψ : ψ ≫ q = φ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      refine ⟨⟨ψ, Over.OverMorphism.ext (pullback.lift_snd _ _ _)⟩, ?_⟩
      refine (hmap ψ).trans ?_
      rw [hψ]
      exact hx
  exact ⟨U, hs, ⟨⟨B₁, Over.homMk f rfl, h1, h2, h3, W, π, haff, _, hrep⟩⟩⟩

/-- The point of `X_P` over `a : Z ⟶ P` defined by a point of `X`. -/
noncomputable def _root_.SGA.SGA3.ExposeX.lpt {X Z : Over S} (a : Z ⟶ P) (x : Z ⟶ X) : OPts ((Over.pullback P.hom).obj X) a :=
  Over.homMk (pullback.lift x.left a.left ((Over.w x).trans (Over.w a).symm)) (pullback.lift_snd _ _ _)

lemma _root_.SGA.SGA3.ExposeX.lpt_left_fst {X Z : Over S} (a : Z ⟶ P) (x : Z ⟶ X) :
    (lpt a x).left ≫ pullback.fst X.hom P.hom = x.left := pullback.lift_fst _ _ _

lemma _root_.SGA.SGA3.ExposeX.lpt_comp {X Z Z' : Over S} (a : Z ⟶ P) (k : Z' ⟶ Z) (x : Z ⟶ X) :
    lpt (k ≫ a) (k ≫ x) = pullO k rfl (lpt a x) := by
  refine oPts_ext (pullback.hom_ext ?_ ?_)
  · refine (lpt_left_fst (k ≫ a) (k ≫ x)).trans ?_
    rw [pullO_left, Category.assoc, lpt_left_fst]
    rfl
  · exact (Over.w (lpt (k ≫ a) (k ≫ x))).trans (Over.w (pullO k rfl (lpt a x))).symm

/-- Descent of affine schemes (SGA 1 VIII 2.1). Let `P ⟶ S` have sections locally for the fpqc topology, and let `Y'` be an affine
scheme over `P`, with a descent datum. Then `Y'` is the base change of a scheme `Y`, affine over `S`, in a way that is compatible with
the descent datum. -/
theorem exists_over [IsAffineHom Y'.hom] (hP : HasLocalSections P) :
    ∃ (Y : Over S) (e : (Over.pullback P.hom).obj Y ≅ Y'), IsAffineHom Y.hom ∧
      ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ Y), D.tr a b (lpt a x ≫ e.hom) = lpt b x ≫ e.hom := by
  obtain ⟨X, hX, ⟨r⟩⟩ := D.exists_representableBy hP
  let β {Z : Over S} (a : Z ⟶ P) : (Z ⟶ X) ≃ OPts Y' a := r.homEquiv.trans (D.sectionPtEquiv a)
  have hβ {Z Z' : Over S} (a : Z ⟶ P) (h : Z' ⟶ Z) (x : Z ⟶ X) : β (h ≫ a) (h ≫ x) = pullO h rfl (β a x) :=
    (congrArg (D.sectionPt (h ≫ a)) (r.homEquiv_comp h x)).trans (D.sectionPt_map a h _)
  have htr {Z : Over S} (a b : Z ⟶ P) (x : Z ⟶ X) : D.tr a b (β a x) = β b x := D.tr_sectionPt a b _
  let toP (Z : Over P.left) : (Over.map P.hom).obj Z ⟶ P := Over.homMk Z.hom rfl
  let ε : yoneda.obj ((Over.pullback P.hom).obj X) ≅ yoneda.obj Y' :=
    NatIso.ofComponents (fun Z ↦ (((Over.mapPullbackAdj P.hom).homEquiv Z.unop X).symm.trans (β (toP Z.unop))).toIso)
      fun {Z Z'} g ↦ by
        refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
        let y' : Z.unop ⟶ (Over.pullback P.hom).obj X := y
        have e1 : toP Z'.unop = (Over.map P.hom).map g.unop ≫ toP Z.unop := Over.OverMorphism.ext (Over.w g.unop).symm
        have h2 := hβ (toP Z.unop) ((Over.map P.hom).map g.unop) (((Over.mapPullbackAdj P.hom).homEquiv Z.unop X).symm y')
        have h3 {a a' : (Over.map P.hom).obj Z'.unop ⟶ P} (e : a = a') (x : (Over.map P.hom).obj Z'.unop ⟶ X) :
            (β a x).left = (β a' x).left := by rw [e]
        have h4 := congrArg (β (toP Z'.unop)) ((Over.mapPullbackAdj P.hom).homEquiv_naturality_left_symm g.unop y')
        refine Eq.trans h4 (oPts_ext (a := toP Z'.unop) ((h3 e1 _).trans ?_))
        rw [h2]
        rfl
  let e : (Over.pullback P.hom).obj X ≅ Y' := Yoneda.fullyFaithful.preimageIso ε
  have he {Z : Over P.left} (y : Z ⟶ (Over.pullback P.hom).obj X) :
      y ≫ e.hom = β (toP Z) (((Over.mapPullbackAdj P.hom).homEquiv Z X).symm y) := by
    have h4 := Yoneda.fullyFaithful.map_preimage (X := (Over.pullback P.hom).obj X) (Y := Y') ε.hom
    have h5 := congr(($(h4).app (op Z)) y)
    exact h5
  refine ⟨X, e, hX, ?_⟩
  have key {Z : Over S} (a : Z ⟶ P) (x : Z ⟶ X) : lpt a x ≫ e.hom = β a x := by
    have h5 : ((Over.mapPullbackAdj P.hom).homEquiv (overLeft a) X).symm (lpt a x) = (overLeftIso a).hom ≫ x := by
      ext1
      have h6 : (((Over.mapPullbackAdj P.hom).homEquiv (overLeft a) X).symm (lpt a x)).left =
          (lpt a x).left ≫ pullback.fst X.hom P.hom := by simp [Over.mapPullbackAdj]
      rw [h6, lpt_left_fst]
      exact (Category.id_comp _).symm
    refine (he (lpt a x)).trans ((congrArg (β (toP (overLeft a))) h5).trans ?_)
    have e1 : toP (overLeft a) = (overLeftIso a).hom ≫ a := Over.OverMorphism.ext (Category.id_comp _).symm
    have h3 {b b' : (Over.map P.hom).obj (overLeft a) ⟶ P} (e : b = b') (x : (Over.map P.hom).obj (overLeft a) ⟶ X) :
        (β b x).left = (β b' x).left := by rw [e]
    refine oPts_ext (a := a) ((h3 e1 _).trans ?_)
    rw [hβ, pullO_left]
    exact Category.id_comp _
  intro Z a b x
  rw [key, key]
  exact htr a b x

end ObjDescent

end SGA.SGA3.ExposeX
