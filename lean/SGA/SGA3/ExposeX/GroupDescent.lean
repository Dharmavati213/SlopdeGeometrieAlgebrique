/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIII.LocalRepresentability
import SGA.SGA3.ExposeX.HomDescent

/-!
# Descent of affine group schemes, in terms of points

Let `P ⟶ S` be a morphism which has sections locally for the fpqc topology, and let `G'` be a group scheme over `P`. A descent
datum (`GroupDescent`) identifies, for every `S`-scheme `Z` with two maps `a, b : Z ⟶ P`, the points of `G'` over `a` and over `b`.
These identifications are homomorphisms, functorial in `Z`, and transitive.

* `GroupDescent.functor`: the group functor on `S`-schemes which is defined by the descent datum. A point with values in `T` is a
  point of `G'` with values in `T × P` which is compatible with the identifications.
* `GroupDescent.isSheaf`: it is a sheaf for the fpqc topology.
* `GroupDescent.exists_grp`: if `G'` is affine over `P`, the descent datum comes from a group scheme over `S`, affine over `S`
  (SGA 1 VIII 2.1 for group schemes).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {P : Over S} {G' : Grp (Over P.left)}

/-- The points of `G'` over a map `a : Z ⟶ P`. -/
abbrev PtsOver (G' : Grp (Over P.left)) {Z : Over S} (a : Z ⟶ P) : Type u := overLeft a ⟶ G'.X

section Pull

variable {Z Z' Z'' : Over S} {a : Z ⟶ P} {a' : Z' ⟶ P} {a'' : Z'' ⟶ P}

/-- The inverse image of a point along a map `h : Z' ⟶ Z`. -/
noncomputable def pull (h : Z' ⟶ Z) (e : h ≫ a = a') : PtsOver G' a →* PtsOver G' a' where
  toFun x := (Over.homMk h.left congr(($e).left) : overLeft a' ⟶ overLeft a) ≫ x
  map_one' := MonObj.comp_one _
  map_mul' _ _ := MonObj.comp_mul _ _ _

lemma pull_left (h : Z' ⟶ Z) (e : h ≫ a = a') (x : PtsOver G' a) : (pull h e x).left = h.left ≫ x.left := rfl

lemma ptsOver_ext {x y : PtsOver G' a} (h : x.left = y.left) : x = y := Over.OverMorphism.ext h

lemma pull_pull (h : Z' ⟶ Z) (e : h ≫ a = a') (h' : Z'' ⟶ Z') (e' : h' ≫ a' = a'') (x : PtsOver G' a) :
    pull h' e' (pull h e x) = pull (h' ≫ h) (by rw [Category.assoc, e, e']) x :=
  ptsOver_ext (Category.assoc _ _ _).symm

lemma pull_id (e : 𝟙 Z ≫ a = a) (x : PtsOver G' a) : pull (𝟙 Z) e x = x := ptsOver_ext (Category.id_comp _)

lemma pull_congr {h h' : Z' ⟶ Z} (hh : h = h') (e : h ≫ a = a') (x : PtsOver G' a) :
    pull h e x = pull h' (hh ▸ e) x := by
  subst hh
  rfl

end Pull

section Raw

variable (G') in
/-- The scheme `G'`, as a scheme over `S`. -/
noncomputable abbrev totalOver : Over S := Over.mk (G'.X.hom ≫ P.hom)

variable (G') in
/-- The structure morphism of `G'`, over `S`. -/
noncomputable abbrev totalProj : totalOver G' ⟶ P := Over.homMk G'.X.hom rfl

variable {Z Z' : Over S} {a : Z ⟶ P}

/-- A point of `G'` over `a`, as a map to the scheme `G'`. -/
noncomputable def raw (x : PtsOver G' a) : Z ⟶ totalOver G' := Over.homMk x.left (by
  change x.left ≫ G'.X.hom ≫ P.hom = Z.hom
  have h : x.left ≫ G'.X.hom = a.left := Over.w x
  rw [reassoc_of% h, Over.w])

lemma raw_proj (x : PtsOver G' a) : raw x ≫ totalProj G' = a := Over.OverMorphism.ext (Over.w x)

lemma raw_injective {x y : PtsOver G' a} (h : raw x = raw y) : x = y := ptsOver_ext congr(($h).left)

/-- A map to the scheme `G'`, as a point of `G'`. -/
noncomputable def ofRaw (x : Z ⟶ totalOver G') (e : x ≫ totalProj G' = a) : PtsOver G' a :=
  Over.homMk x.left congr(($e).left)

lemma raw_ofRaw (x : Z ⟶ totalOver G') (e : x ≫ totalProj G' = a) : raw (ofRaw x e) = x := Over.OverMorphism.ext rfl

lemma ofRaw_raw (x : PtsOver G' a) : ofRaw (raw x) (raw_proj x) = x := ptsOver_ext rfl

lemma raw_pull {a' : Z' ⟶ P} (h : Z' ⟶ Z) (e : h ≫ a = a') (x : PtsOver G' a) : raw (pull h e x) = h ≫ raw x :=
  Over.OverMorphism.ext rfl

end Raw

variable (G') in
/-- A descent datum on the group scheme `G'` over `P`. -/
structure GroupDescent where
  /-- The identification of the points of `G'` over two maps to `P`. -/
  tr {Z : Over S} (a b : Z ⟶ P) : PtsOver G' a →* PtsOver G' b
  tr_pull {Z Z' : Over S} {a b : Z ⟶ P} {a' b' : Z' ⟶ P} (h : Z' ⟶ Z) (e : h ≫ a = a') (e' : h ≫ b = b')
    (x : PtsOver G' a) : tr a' b' (pull h e x) = pull h e' (tr a b x)
  tr_tr {Z : Over S} (a b c : Z ⟶ P) (x : PtsOver G' a) : tr b c (tr a b x) = tr a c x
  tr_self {Z : Over S} (a : Z ⟶ P) (x : PtsOver G' a) : tr a a x = x

namespace GroupDescent

variable (D : GroupDescent G')

/-- The points of `G'` with values in `T × P` which are compatible with the descent datum. -/
noncomputable def sections (T : Over S) : Subgroup (PtsOver G' (snd T P)) where
  carrier := {y | ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (a b : Z ⟶ P),
    D.tr a b (pull (lift k a) (lift_snd k a) y) = pull (lift k b) (lift_snd k b) y}
  mul_mem' {x y} hx hy Z k a b := by rw [map_mul, map_mul, map_mul, hx, hy]
  one_mem' Z k a b := by rw [map_one, map_one, map_one]
  inv_mem' {x} hx Z k a b := by rw [map_inv, map_inv, map_inv, hx]

lemma mem_sections {T : Over S} {y : PtsOver G' (snd T P)} : y ∈ D.sections T ↔ ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (a b : Z ⟶ P),
    D.tr a b (pull (lift k a) (lift_snd k a) y) = pull (lift k b) (lift_snd k b) y := Iff.rfl

lemma pull_mem {T T' : Over S} (g : T' ⟶ T) {y : PtsOver G' (snd T P)} (hy : y ∈ D.sections T) :
    pull (g ▷ P) (whiskerRight_snd g P) y ∈ D.sections T' := fun Z k a b ↦ by
  rw [pull_pull, pull_pull, pull_congr (lift_whiskerRight k a g), pull_congr (lift_whiskerRight k b g)]
  exact hy (k ≫ g) a b

/-- The group functor defined by the descent datum. -/
noncomputable def functor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (D.sections T.unop)
  map {T T'} g := GrpCat.ofHom (((pull (g.unop ▷ P) (whiskerRight_snd g.unop P)).comp (D.sections T.unop).subtype).codRestrict
    (D.sections T'.unop) fun y ↦ D.pull_mem g.unop y.2)
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun y ↦ Subtype.ext ?_)
    exact (pull_congr (id_whiskerRight _ _) (whiskerRight_snd (𝟙 T.unop) P) y.1).trans (pull_id (Category.id_comp _) y.1)
  map_comp {T T' T''} g g' := by
    refine GrpCat.hom_ext (MonoidHom.ext fun y ↦ Subtype.ext ?_)
    have h1 := pull_pull (g.unop ▷ P) (whiskerRight_snd g.unop P) (g'.unop ▷ P) (whiskerRight_snd g'.unop P) y.1
    have h2 := pull_congr (comp_whiskerRight g'.unop g.unop P) (whiskerRight_snd (g'.unop ≫ g.unop) P) y.1
    exact h2.trans h1.symm

/-- The underlying functor of sets. -/
noncomputable abbrev setFunctor : (Over S)ᵒᵖ ⥤ Type u := D.functor ⋙ forget GrpCat

/-- The identity of `G'`, as a point. -/
noncomputable def idPt : PtsOver G' (totalProj G') := ofRaw (𝟙 _) (Category.id_comp _)

lemma pull_idPt {Z : Over S} {a : Z ⟶ P} (x : PtsOver G' a) : pull (raw x) (raw_proj x) idPt = x :=
  ptsOver_ext (Category.comp_id _)

/-- The universal section. -/
noncomputable def univ : D.sections (totalOver G') :=
  ⟨D.tr (fst _ P ≫ totalProj G') (snd _ P) (pull (fst _ P) rfl idPt), fun Z k a b ↦ by
    rw [← D.tr_pull (lift k a) (a' := k ≫ totalProj G') (by rw [lift_fst_assoc]) (lift_snd k a),
      ← D.tr_pull (lift k b) (a' := k ≫ totalProj G') (by rw [lift_fst_assoc]) (lift_snd k b), D.tr_tr, pull_pull, pull_pull,
      pull_congr (lift_fst k a), pull_congr (lift_fst k b)]⟩

/-- The point of `G'` over `a` defined by a section over `Z`. -/
noncomputable def sectionPt {Z : Over S} (a : Z ⟶ P) : D.sections Z →* PtsOver G' a :=
  (pull (lift (𝟙 Z) a) (lift_snd _ _)).comp (D.sections Z).subtype

lemma sectionPt_apply {Z : Over S} (a : Z ⟶ P) (s : D.sections Z) :
    D.sectionPt a s = pull (lift (𝟙 Z) a) (lift_snd _ _) s.1 := rfl

lemma tr_sectionPt {Z : Over S} (a b : Z ⟶ P) (s : D.sections Z) : D.tr a b (D.sectionPt a s) = D.sectionPt b s :=
  s.2 (𝟙 Z) a b

lemma sectionPt_map {Z Z' : Over S} (a : Z ⟶ P) (h : Z' ⟶ Z) (s : D.sections Z) :
    D.sectionPt (h ≫ a) ⟨pull (h ▷ P) (whiskerRight_snd h P) s.1, D.pull_mem h s.2⟩ = pull h rfl (D.sectionPt a s) := by
  rw [sectionPt_apply, sectionPt_apply, pull_pull, pull_pull]
  refine pull_congr ?_ _ _
  ext1 <;> simp

/-- The section defined by a point of `G'`. -/
noncomputable def ptSection {Z : Over S} {a : Z ⟶ P} (x : PtsOver G' a) : D.sections Z :=
  ⟨pull (raw x ▷ P) (whiskerRight_snd (raw x) P) D.univ.1, D.pull_mem (raw x) D.univ.2⟩

lemma ptSection_coe {Z : Over S} {a : Z ⟶ P} (x : PtsOver G' a) :
    (D.ptSection x).1 = D.tr (fst Z P ≫ a) (snd Z P) (pull (fst Z P) rfl x) := by
  change pull (raw x ▷ P) (whiskerRight_snd (raw x) P) (D.tr _ _ _) = _
  rw [← D.tr_pull (raw x ▷ P) (a' := fst Z P ≫ a) (by rw [whiskerRight_fst_assoc, raw_proj]) (whiskerRight_snd _ P),
    pull_pull, pull_congr (whiskerRight_fst (raw x) P)]
  congr 1

lemma sectionPt_ptSection {Z : Over S} {a : Z ⟶ P} (x : PtsOver G' a) : D.sectionPt a (D.ptSection x) = x := by
  rw [sectionPt_apply, ptSection_coe, ← D.tr_pull (lift (𝟙 Z) a) (a' := a) (by rw [lift_fst_assoc, Category.id_comp])
    (lift_snd _ _), D.tr_self, pull_pull, pull_congr (lift_fst (𝟙 Z) a), pull_id]

lemma ptSection_sectionPt {Z : Over S} (a : Z ⟶ P) (s : D.sections Z) : D.ptSection (D.sectionPt a s) = s := by
  refine Subtype.ext ?_
  have h1 : pull (fst Z P) rfl (D.sectionPt a s) = pull (lift (fst Z P) (fst Z P ≫ a)) (lift_snd _ _) s.1 := by
    rw [sectionPt_apply, pull_pull]
    refine pull_congr ?_ _ _
    ext1 <;> simp
  rw [ptSection_coe, h1, s.2 (fst Z P) (fst Z P ≫ a) (snd Z P), pull_congr (lift_fst_snd (X := Z) (Y := P)), pull_id]

/-- The sections over `Z` are the points of `G'` over any map `a : Z ⟶ P`. -/
noncomputable def sectionPtEquiv {Z : Over S} (a : Z ⟶ P) : D.sections Z ≃* PtsOver G' a :=
  { D.sectionPt a with
    invFun := D.ptSection
    left_inv := D.ptSection_sectionPt a
    right_inv := D.sectionPt_ptSection }

/-- The universal section, as a section of the functor. -/
noncomputable def univ' : D.setFunctor.obj (op (totalOver G')) := D.univ

/-- The restriction of the functor to schemes over `P` is represented by `G'`. -/
theorem representsOver_univ : RepresentsOver D.setFunctor (totalProj G') D.univ' := by
  intro Z t
  have key (x : PtsOver G' t) : D.setFunctor.map (raw x).op D.univ' = D.ptSection x := rfl
  constructor
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
    have h1 : D.setFunctor.map φ.op D.univ' = D.setFunctor.map ψ.op D.univ' := h
    rw [← raw_ofRaw φ hφ, ← raw_ofRaw ψ hψ, key, key] at h1
    have h2 := congrArg (D.sectionPt t) h1
    rw [sectionPt_ptSection, sectionPt_ptSection] at h2
    refine Subtype.ext ?_
    change φ = ψ
    rw [← raw_ofRaw φ hφ, ← raw_ofRaw ψ hψ, h2]
  · intro s
    exact ⟨⟨raw (D.sectionPt t s), raw_proj _⟩, D.ptSection_sectionPt t s⟩

/-- The group functor defined by a descent datum is a sheaf for the fpqc topology. -/
theorem isSheaf : Presieve.IsSheaf (fpqc S) D.setFunctor := by
  intro T R hR
  -- separatedness for maps to the scheme `G'`
  have hsep {Z : Over S} (f : Z ⟶ T) {y y' : Z ⟶ totalOver G'} (h : ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R (k ≫ f) → k ≫ y = k ≫ y') :
      y = y' := (isSheaf_yoneda (totalOver G') _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext
        fun Z' k hk ↦ h k hk
  have hsepP {Z : Over S} (f : Z ⟶ T) {y y' : Z ⟶ P} (h : ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R (k ≫ f) → k ≫ y = k ≫ y') :
      y = y' := (isSheaf_yoneda P _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext
        fun Z' k hk ↦ h k hk
  intro y hy
  -- the value of a section at a point of `Z × P`
  obtain ⟨val, hdef⟩ : ∃ val : ∀ {Z : Over S} (f : Z ⟶ T) (_ : R f) (a : Z ⟶ P), PtsOver G' a,
      ∀ {Z : Over S} (f : Z ⟶ T) (hf : R f) (a : Z ⟶ P),
        val f hf a = pull (lift (𝟙 Z) a) (lift_snd _ _) (show D.sections Z from y f hf).1 :=
    ⟨fun {Z} f hf a ↦ pull (lift (𝟙 Z) a) (lift_snd _ _) (show D.sections Z from y f hf).1, fun _ _ _ ↦ rfl⟩
  have hyc {Z Z' : Over S} (f : Z ⟶ T) (hf : R f) (k : Z' ⟶ Z) (hf' : R (k ≫ f)) :
      (show D.sections Z' from y (k ≫ f) hf').1 =
        pull (k ▷ P) (whiskerRight_snd k P) (show D.sections Z from y f hf).1 :=
    congrArg Subtype.val ((Presieve.compatible_iff_sieveCompatible y).mp hy f k hf)
  have hres {Z Z' : Over S} (f : Z ⟶ T) (hf : R f) (m : Z' ⟶ Z ⊗ P) (hm : R ((m ≫ fst Z P) ≫ f)) (c : Z' ⟶ P)
      (e : m ≫ snd Z P = c) : pull m e (show D.sections Z from y f hf).1 = val ((m ≫ fst Z P) ≫ f) hm c := by
    subst e
    rw [hdef, hyc f hf (m ≫ fst Z P) hm, pull_pull]
    refine pull_congr ?_ _ _
    ext1 <;> simp
  have hval {Z Z' : Over S} (f : Z ⟶ T) (hf : R f) (a : Z ⟶ P) (k : Z' ⟶ Z) (f' : Z' ⟶ T) (hf' : R f') (e : k ≫ f = f')
      (a' : Z' ⟶ P) (ea : k ≫ a = a') : pull k ea (val f hf a) = val f' hf' a' := by
    subst e ea
    rw [hdef, hdef, hyc f hf k hf', pull_pull, pull_pull]
    refine pull_congr ?_ _ _
    ext1 <;> simp
  have htr {Z : Over S} (f : Z ⟶ T) (hf : R f) (a b : Z ⟶ P) : D.tr a b (val f hf a) = val f hf b := by
    rw [hdef, hdef]
    exact (show D.sections Z from y f hf).2 (𝟙 Z) a b
  -- glue on `T × P`
  let fam : Presieve.FamilyOfElements (yoneda.obj (totalOver G')) (R.pullback (fst T P)).arrows :=
    fun Z m hm ↦ raw (val (m ≫ fst T P) hm (m ≫ snd T P))
  have hfam : fam.Compatible := by
    refine (Presieve.compatible_iff_sieveCompatible fam).mpr fun Z Z' m k hm ↦ ?_
    change raw (val ((k ≫ m) ≫ fst T P) _ ((k ≫ m) ≫ snd T P)) = k ≫ raw (val (m ≫ fst T P) hm (m ≫ snd T P))
    rw [← raw_pull k (a' := (k ≫ m) ≫ snd T P) (Category.assoc _ _ _).symm]
    exact congrArg raw (hval _ _ _ k _ _ (Category.assoc _ _ _).symm _ (Category.assoc _ _ _).symm).symm
  obtain ⟨z, hz, -⟩ := isSheaf_yoneda (totalOver G') (R.pullback (fst T P))
    (GrothendieckTopology.pullback_stable _ (fst T P) hR) fam hfam
  have hz' {Z : Over S} (m : Z ⟶ T ⊗ P) (hm : R (m ≫ fst T P)) : m ≫ z = raw (val (m ≫ fst T P) hm (m ≫ snd T P)) :=
    hz m hm
  have hzp : z ≫ totalProj G' = snd T P := hsepP (fst T P) fun Z m hm ↦ by
    rw [← Category.assoc, hz' m hm, raw_proj]
  let w : PtsOver G' (snd T P) := ofRaw z hzp
  have hw {Z : Over S} (m : Z ⟶ T ⊗ P) (hm : R (m ≫ fst T P)) : raw (pull m rfl w) = raw (val (m ≫ fst T P) hm (m ≫ snd T P)) := by
    rw [raw_pull, raw_ofRaw, hz' m hm]
  have hwval {Z : Over S} (f : Z ⟶ T) (hf : R f) (a : Z ⟶ P) : pull (lift f a) (lift_snd f a) w = val f hf a := by
    have e1 : lift f a ≫ fst T P = f := lift_fst f a
    have hm : R (lift f a ≫ fst T P) := by rwa [e1]
    have h1 := hw (lift f a) hm
    have h2 : raw (val (lift f a ≫ fst T P) hm (lift f a ≫ snd T P)) = raw (val f hf a) := by
      have h3 := hval _ hm (lift f a ≫ snd T P) (𝟙 Z) f hf (by rw [Category.id_comp, e1]) a (by rw [Category.id_comp, lift_snd])
      rw [← h3, raw_pull, Category.id_comp]
    exact raw_injective ((raw_pull _ _ _).trans ((raw_pull _ _ _).symm.trans (h1.trans h2)))
  have hwmem : w ∈ D.sections T := fun Z k a b ↦ raw_injective (hsep k fun Z' m hm ↦ by
    rw [← raw_pull m (a' := m ≫ b) rfl, ← raw_pull m (a' := m ≫ b) rfl, ← D.tr_pull m (a' := m ≫ a) rfl rfl, pull_pull, pull_pull]
    have e (c : Z ⟶ P) : pull (m ≫ lift k c) (by rw [Category.assoc, lift_snd]) w = val (m ≫ k) hm (m ≫ c) :=
      (pull_congr (comp_lift m k c) _ w).trans (hwval (m ≫ k) hm (m ≫ c))
    rw [e a, e b, htr])
  refine ⟨⟨w, hwmem⟩, fun Z f hf ↦ Subtype.ext ?_, fun v hv ↦ Subtype.ext (raw_injective (hsep (fst T P) fun Z m hm ↦ ?_))⟩
  · -- the restriction of `w` along `f`
    refine raw_injective (hsep (fst Z P ≫ f) fun Z' m hm ↦ ?_)
    have hm' : R ((m ≫ fst Z P) ≫ f) := by rwa [Category.assoc]
    have e1 : m ≫ f ▷ P = lift ((m ≫ fst Z P) ≫ f) (m ≫ snd Z P) := by ext1 <;> simp
    have h1 := hres f hf m hm' _ rfl
    have h2 := hwval _ hm' (m ≫ snd Z P)
    have h3 : pull (m ≫ f ▷ P) (by rw [Category.assoc, whiskerRight_snd]) w = pull m rfl (show D.sections Z from y f hf).1 :=
      (pull_congr e1 _ w).trans (h2.trans h1.symm)
    have h4 := congrArg raw h3
    rw [raw_pull, raw_pull, Category.assoc] at h4
    exact h4
  · have h1 : pull ((m ≫ fst T P) ▷ P) (whiskerRight_snd _ P) (show D.sections T from v).1 =
        (show D.sections Z from y (m ≫ fst T P) hm).1 := congrArg Subtype.val (hv (m ≫ fst T P) hm)
    have e1 : m = lift (𝟙 Z) (m ≫ snd T P) ≫ (m ≫ fst T P) ▷ P := by ext1 <;> simp
    have h2 : pull m rfl (show D.sections T from v).1 = val (m ≫ fst T P) hm (m ≫ snd T P) := by
      rw [hdef, ← h1, pull_pull]
      exact pull_congr e1 _ _
    have h3 := (congrArg raw h2).trans (hw m hm).symm
    rw [raw_pull, raw_pull] at h3
    exact h3

/-- A morphism `P ⟶ S` has sections locally for the fpqc topology. -/
def _root_.SGA.SGA3.ExposeX.HasLocalSections (P : Over S) : Prop :=
  ∀ s : S, ∃ (U : S.Opens) (B : Scheme.{u}) (f : B ⟶ U) (σ : B ⟶ P.left), s ∈ U ∧ Flat f ∧ Surjective f ∧ QuasiCompact f ∧
    σ ≫ P.hom = f ≫ U.ι

/-- The group functor of a descent datum on an affine group is represented by a scheme. -/
theorem exists_representableBy [IsAffineHom G'.X.hom] (hP : HasLocalSections P) :
    ∃ X : Over S, IsAffineHom X.hom ∧ Nonempty (D.setFunctor.RepresentableBy X) := by
  refine exists_representableBy_of_localRepresentation D.isSheaf fun s ↦ ?_
  obtain ⟨U, B, f, σ, hs, h1, h2, h3, hσ⟩ := hP s
  let B₁ : Over S := Over.mk (f ≫ U.ι)
  let σ₁ : B₁ ⟶ P := Over.homMk σ hσ
  let W : Over S := Over.mk (pullback.snd G'.X.hom σ ≫ f ≫ U.ι)
  let π : W ⟶ B₁ := Over.homMk (pullback.snd G'.X.hom σ) rfl
  let q : W ⟶ totalOver G' := Over.homMk (pullback.fst G'.X.hom σ) (by
    change pullback.fst G'.X.hom σ ≫ G'.X.hom ≫ P.hom = pullback.snd G'.X.hom σ ≫ f ≫ U.ι
    rw [pullback.condition_assoc, hσ])
  have haff : IsAffineHom (pullback.snd G'.X.hom σ) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback G'.X.hom σ) ‹IsAffineHom G'.X.hom›
  have hq : q ≫ totalProj G' = π ≫ σ₁ := Over.OverMorphism.ext pullback.condition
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

/-- Descent of affine group schemes (SGA 1 VIII 2.1 for group schemes). Let `P ⟶ S` have sections locally for the fpqc
topology, and let `G'` be a group scheme which is affine over `P`, with a descent datum. Then `G'` is the base change of a group
scheme `G`, affine over `S`, in a way that is compatible with the descent datum. -/
theorem exists_grp [IsAffineHom G'.X.hom] (hP : HasLocalSections P) :
    ∃ (G : Grp (Over S)) (e : (GroupScheme.baseChange P.hom).obj G ≅ G'), IsAffineHom G.X.hom ∧
      ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ G.X),
        D.tr a b (leftPoints G a x ≫ e.hom.hom.hom) = leftPoints G b x ≫ e.hom.hom.hom := by
  obtain ⟨X, hX, ⟨r⟩⟩ := D.exists_representableBy hP
  let _ : GrpObj X := GrpObj.ofRepresentableBy X D.functor r
  let G : Grp (Over S) := Grp.mk X
  let ρ : yonedaGrpObj X ≅ D.functor := yonedaGrpObjIsoOfRepresentableBy X D.functor r
  -- the points of `G` with values in `Z` are the points of `G'` over any map `a : Z ⟶ P`
  let β {Z : Over S} (a : Z ⟶ P) : (Z ⟶ G.X) ≃* PtsOver G' a :=
    (show (Z ⟶ X) ≃* D.sections Z from (ρ.app (op Z)).groupIsoToMulEquiv).trans (D.sectionPtEquiv a)
  have hβ {Z Z' : Over S} (a : Z ⟶ P) (h : Z' ⟶ Z) (x : Z ⟶ G.X) : β (h ≫ a) (h ≫ x) = pull h rfl (β a x) := by
    have h1 : (ρ.hom.app (op Z')).hom (h ≫ x) = (D.functor.map h.op).hom ((ρ.hom.app (op Z)).hom x) :=
      congr(($(ρ.hom.naturality h.op)).hom x)
    exact (congrArg (D.sectionPt (h ≫ a)) h1).trans (D.sectionPt_map a h _)
  have htr {Z : Over S} (a b : Z ⟶ P) (x : Z ⟶ G.X) : D.tr a b (β a x) = β b x := D.tr_sectionPt a b _
  -- the isomorphism of the base change of `G` with `G'`
  let toP (Z : Over P.left) : (Over.map P.hom).obj Z ⟶ P := Over.homMk Z.hom rfl
  let ε : yonedaGrpObj ((GroupScheme.baseChange P.hom).obj G).X ≅ yonedaGrpObj G'.X :=
    NatIso.ofComponents (fun Z ↦ ((GroupScheme.pointsMulEquiv P.hom G.X Z.unop).trans (β (toP Z.unop))).toGrpIso) fun {Z Z'} g ↦ by
      ext y
      let y' : Z.unop ⟶ (Over.pullback P.hom).obj G.X := y
      have e1 : toP Z'.unop = (Over.map P.hom).map g.unop ≫ toP Z.unop := Over.OverMorphism.ext (Over.w g.unop).symm
      have h2 := hβ (toP Z.unop) ((Over.map P.hom).map g.unop) (GroupScheme.pointsMulEquiv P.hom G.X Z.unop y')
      have h3 {a a' : (Over.map P.hom).obj Z'.unop ⟶ P} (e : a = a') (x : (Over.map P.hom).obj Z'.unop ⟶ G.X) :
          (β a x).left = (β a' x).left := by rw [e]
      have h4 := congrArg (β (toP Z'.unop)) (GroupScheme.pointsMulEquiv_comp P.hom G.X g.unop y')
      refine Eq.trans h4 (ptsOver_ext (a := toP Z'.unop) ((h3 e1 _).trans ?_))
      rw [h2]
      rfl
  let e : (GroupScheme.baseChange P.hom).obj G ≅ G' := yonedaGrpFullyFaithful.preimageIso ε
  have he {Z : Over P.left} (y : Z ⟶ ((GroupScheme.baseChange P.hom).obj G).X) :
      y ≫ e.hom.hom.hom = β (toP Z) (GroupScheme.pointsMulEquiv P.hom G.X Z y) := by
    have h4 := yonedaGrpFullyFaithful.map_preimage (X := (GroupScheme.baseChange P.hom).obj G) (Y := G') ε.hom
    exact congr(($(h4).app (op Z)).hom y)
  refine ⟨G, e, hX, ?_⟩
  have key {Z : Over S} (a : Z ⟶ P) (x : Z ⟶ G.X) : leftPoints G a x ≫ e.hom.hom.hom = β a x := by
    have h5 : GroupScheme.pointsMulEquiv P.hom G.X (overLeft a) (leftPoints G a x) = (overLeftIso a).hom ≫ x :=
      MulEquiv.apply_symm_apply _ _
    refine (he (leftPoints G a x)).trans ((congrArg (β (toP (overLeft a))) h5).trans ?_)
    have e1 : toP (overLeft a) = (overLeftIso a).hom ≫ a := Over.OverMorphism.ext (Category.id_comp _).symm
    have h3 {b b' : (Over.map P.hom).obj (overLeft a) ⟶ P} (e : b = b') (x : (Over.map P.hom).obj (overLeft a) ⟶ G.X) :
        (β b x).left = (β b' x).left := by rw [e]
    refine ptsOver_ext (a := a) ((h3 e1 _).trans ?_)
    rw [hβ, pull_left]
    exact Category.id_comp _
  intro Z a b x
  rw [key, key]
  exact htr a b x

end GroupDescent

end SGA.SGA3.ExposeX
