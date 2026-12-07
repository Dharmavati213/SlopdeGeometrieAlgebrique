/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapSheafify
import SGA.Foundations.Etale.TorsorClassSmall
import SGA.SGA1.ExposeXIII.DirectImageR1

/-!
# SGA 1, Exposé XIII, §1: the sheaf `R¹f_* F` exists

Let `f : X ⟶ S`, and `F` a sheaf of groups on `X`.

* `directImageR1Presheaf`: the presheaf `U ↦ H¹(X ×_S U, F)` on the étale site of `S`.
* `directImageR1`: the sheaf `R¹f_* F` associated with it, with the class `directImageR1Class U P` of each torsor `P` on `X ×_S U`.
* `isDirectImageR1_directImageR1`: it is `R¹f_* F` in the sense of `IsDirectImageR1`.
* `IsDirectImageR1.existsUnique_hom`, `IsDirectImageR1.existsUnique_iso`: the universal property, so `R¹f_* F` is unique.

The sets `H¹(X ×_S U, F)` are small (`AlgebraicGeometry.Scheme.small_H1`), so `R¹f_* F` is a sheaf in the same universe as `F`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} (f : X ⟶ S) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

section Presheaf

variable {U V W : S.Etale}

/-- The set `H¹(X ×_S U, F)` of classes of torsors. -/
abbrev R1Classes (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (U : S.Etale) : Type (u + 1) :=
  H1 (overEtale f U).smallEtaleTopology (restrictGroup F (overProj f U))

/-- The map of sections of the group `F`, for a map `V ⟶ U` of schemes étale over `S`. -/
abbrev r1SectionMap (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (a : V ⟶ U) : SectionMap (overMap f a) (restrictGroup F (overProj f U) ⋙ forget GrpCat)
    (restrictGroup F (overProj f V) ⋙ forget GrpCat) :=
  (idOn F (overProj f V)).restrictSource (overProj f U) (overMap f a) (overMap_proj f a)

variable {f}

lemma isInverseImage_r1SectionMap (a : V ⟶ U) : (r1SectionMap f F a).IsInverseImage :=
  (isInverseImage_idOn (F := F) (overProj f V)).restrictSource (overProj f U) _ (overMap_proj f _)

lemma isGroupMap_r1SectionMap (a : V ⟶ U) : SectionMap.IsGroupMap (G := restrictGroup F (overProj f U))
    (G' := restrictGroup F (overProj f V)) (r1SectionMap f F a) :=
  (isGroupMap_idOn (F := F) (overProj f V)).restrictSource (overProj f U) _ (overMap_proj f _)

variable (f) in
/-- The restriction of classes of torsors. -/
def r1Restrict (a : V ⟶ U) (c : R1Classes f F U) : R1Classes f F V :=
  SectionMap.classMap (isSheaf_restrictGroup hF _) (isSheaf_restrictGroup hF _) (isInverseImage_r1SectionMap a)
    (isGroupMap_r1SectionMap a) c

lemma r1Restrict_class {a : V ⟶ U} {P : R1Torsor f F U} {Q : R1Torsor f F V} (h : IsRestriction a P Q) :
    r1Restrict f hF a P.class = Q.class :=
  SectionMap.classMap_class _ _ _ _ h

lemma r1Restrict_id (c : R1Classes f F U) : r1Restrict f hF (𝟙 U) c = c := by
  refine SectionMap.classMap_eq_self ?_ _ _ _ _ (fun W N j hj x ↦ rfl) c
  apply pullback.hom_ext
  · refine (overMap_base f (𝟙 U)).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (overMap_proj f (𝟙 U)).trans (Category.id_comp _).symm

lemma r1Restrict_comp (a : V ⟶ U) (b : W ⟶ V) (c : R1Classes f F U) :
    r1Restrict f hF (b ≫ a) c = r1Restrict f hF b (r1Restrict f hF a c) := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF a P
  obtain ⟨R, hR⟩ := exists_isRestriction hF b Q
  rw [r1Restrict_class hF hQ, r1Restrict_class hF hR, r1Restrict_class hF (hQ.comp hR)]

variable (f)

/-- The presheaf `U ↦ H¹(X ×_S U, F)` on the étale site of `S`. -/
def directImageR1Presheaf : S.Etaleᵒᵖ ⥤ Type (u + 1) where
  obj U := R1Classes f F U.unop
  map a := ↾(r1Restrict f hF a.unop)
  map_id U := ConcreteCategory.hom_ext _ _ fun c ↦ r1Restrict_id hF c
  map_comp a b := ConcreteCategory.hom_ext _ _ fun c ↦ r1Restrict_comp hF a.unop b.unop c

/-- The presheaf `U ↦ H¹(X ×_S U, F)`, with values in small sets. -/
def directImageR1SmallPresheaf : S.Etaleᵒᵖ ⥤ Type u where
  obj U := Shrink.{u} (R1Classes f F U.unop)
  map a := ↾(fun c ↦ equivShrink _ (r1Restrict f hF a.unop ((equivShrink _).symm c)))
  map_id _ := ConcreteCategory.hom_ext _ _ fun c ↦ by
    change equivShrink _ (r1Restrict f hF (𝟙 _) ((equivShrink _).symm c)) = c
    rw [r1Restrict_id, Equiv.apply_symm_apply]
  map_comp a b := ConcreteCategory.hom_ext _ _ fun c ↦ by
    change equivShrink _ (r1Restrict f hF (b.unop ≫ a.unop) ((equivShrink _).symm c)) =
      equivShrink _ (r1Restrict f hF b.unop ((equivShrink _).symm (equivShrink _ (r1Restrict f hF a.unop ((equivShrink _).symm c)))))
    rw [r1Restrict_comp, Equiv.symm_apply_apply]

end Presheaf

section Sheaf

/-- XIII §1: the sheaf of sets `R¹f_* F` on `S`, associated with the presheaf `U ↦ H¹(X ×_S U, F)`. -/
def directImageR1 : Sheaf S.smallEtaleTopology (Type u) :=
  (presheafToSheaf S.smallEtaleTopology (Type u)).obj (directImageR1SmallPresheaf f hF)

/-- The map from the presheaf `U ↦ H¹(X ×_S U, F)` to the sheaf `R¹f_* F`. -/
def toDirectImageR1 : directImageR1SmallPresheaf f hF ⟶ (directImageR1 f hF).obj :=
  toSheafify S.smallEtaleTopology (directImageR1SmallPresheaf f hF)

/-- The class in `R¹f_* F` of a torsor on `X ×_S U`. -/
def directImageR1Class (U : S.Etale) (P : R1Torsor f F U) : (directImageR1 f hF).obj.obj (op U) :=
  (toDirectImageR1 f hF).app (op U) (equivShrink _ P.class)

/-- XIII §1: the sheaf `directImageR1 f hF`, with the classes of torsors, is `R¹f_* F`. So the sheaf `R¹f_* F` exists. -/
theorem isDirectImageR1_directImageR1 : IsDirectImageR1 f F (directImageR1 f hF) (directImageR1Class f hF) where
  map_eq {_ V} a P Q h := by
    refine (NatTrans.naturality_apply (toDirectImageR1 f hF) a.op _).symm.trans (congrArg ((toDirectImageR1 f hF).app (op V)) ?_)
    change equivShrink _ (r1Restrict f hF a ((equivShrink _).symm (equivShrink _ P.class))) = _
    rw [Equiv.symm_apply_apply, r1Restrict_class hF h]
  exists_local U x u := by
    have hs : Presheaf.IsLocallySurjective S.smallEtaleTopology (toDirectImageR1 f hF) :=
      (S.smallEtaleTopology.W_toSheafify (directImageR1SmallPresheaf f hF)).isLocallySurjective
    obtain ⟨V, a, v, ⟨y, hy⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
      (Presheaf.imageSieve_mem S.smallEtaleTopology (toDirectImageR1 f hF) x) u
    obtain ⟨P, hP⟩ := H1.mk_surjective ((equivShrink _).symm y)
    refine ⟨V, a, P, ⟨v, hv⟩, hy.symm.trans (congrArg ((toDirectImageR1 f hF).app (op V)) ?_)⟩
    rw [hP, Equiv.apply_symm_apply]
  eq_local U P Q h u := by
    have hs : Presheaf.IsLocallyInjective S.smallEtaleTopology (toDirectImageR1 f hF) :=
      (S.smallEtaleTopology.W_toSheafify (directImageR1SmallPresheaf f hF)).isLocallyInjective
    obtain ⟨V, a, v, ha, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
      (Presheaf.equalizerSieve_mem S.smallEtaleTopology (toDirectImageR1 f hF) (equivShrink _ P.class) (equivShrink _ Q.class) h) u
    obtain ⟨R, hR⟩ := exists_isRestriction hF a P
    obtain ⟨R', hR'⟩ := exists_isRestriction hF a Q
    have ha' : r1Restrict f hF a P.class = r1Restrict f hF a Q.class := by
      have h₁ := (equivShrink _).injective ha
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h₁
    rw [r1Restrict_class hF hR, r1Restrict_class hF hR', Torsor.class_eq_class_iff] at ha'
    obtain ⟨i⟩ := ha'
    have hae := Scheme.etale_etaleHom_left a
    -- the scheme `V`, as a scheme étale over `U`
    let j : etaleOver U a.left ⟶ V := MorphismProperty.Over.homMk (𝟙 _) (by
      have h₁ : a.left ≫ U.hom = V.hom := MorphismProperty.Over.w a
      change 𝟙 _ ≫ V.hom = a.left ≫ U.hom
      rw [Category.id_comp, h₁])
    have hj : j ≫ a = etaleOverHom U a.left := MorphismProperty.Over.Hom.ext (Category.id_comp _)
    obtain ⟨T, hT⟩ := exists_isRestriction hF j R
    have h₁ : IsRestriction (etaleOverHom U a.left) P T := hj ▸ hR.comp hT
    have h₂ : IsRestriction (etaleOverHom U a.left) Q T := hj ▸ hR'.comp (hT.of_iso i (Iso.refl _))
    exact ⟨V.left, a.left, hae, ⟨v, hv⟩, h₁.nonempty_etaleRestrictTorsor_iso hF h₂ (Iso.refl _)⟩

end Sheaf

section Universal

variable {f} {A B : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}
  (d : ∀ U : S.Etale, R1Torsor f F U → B.obj.obj (op U))
  (hd : ∀ ⦃U V : S.Etale⦄ (a : V ⟶ U) (P : R1Torsor f F U) (Q : R1Torsor f F V), IsRestriction a P Q → B.obj.map a.op (d U P) = d V Q)

include hF in
/-- The classes in `R¹f_* F` of two torsors are equal if and only if the torsors are locally isomorphic. -/
theorem IsDirectImageR1.class_eq_iff (hA : IsDirectImageR1 f F A c) {U : S.Etale} {P Q : R1Torsor f F U} :
    c U P = c U Q ↔ ∀ u : U.left, IsLocallyIsoOverAt (overBase f U) P Q u := by
  refine ⟨hA.eq_local U P Q, fun h ↦ Scheme.eq_of_etaleAgreementLocus_eq_univ fun u ↦ ?_⟩
  obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := hA.exists_map_eq (hF := hF) (h u)
  exact ⟨V, a, v, ha, hv⟩

include hF hd in
/-- A function on torsors which is compatible with restrictions has the same value at isomorphic torsors. -/
lemma eq_of_iso_of_compatible {U : S.Etale} {P P' : R1Torsor f F U} (i : P ≅ P') : d U P = d U P' := by
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF (𝟙 U) P
  have h₃ := (hd (𝟙 U) P Q hQ).trans (hd (𝟙 U) P' Q (hQ.of_iso i (Iso.refl _))).symm
  rwa [op_id, Functor.map_id_apply, Functor.map_id_apply] at h₃

include hF in
/-- The function on classes given by a function on torsors. -/
def r1ClassLift (U : S.Etale) : R1Classes f F U → B.obj.obj (op U) :=
  _root_.Quotient.lift (d U) fun _ _ h ↦ eq_of_iso_of_compatible hF d hd h.some

/-- The map of presheaves from `U ↦ H¹(X ×_S U, F)` given by a function on torsors. -/
def directImageR1PresheafLift : directImageR1SmallPresheaf f hF ⟶ B.obj where
  app U := ↾(fun c ↦ r1ClassLift hF d hd U.unop ((equivShrink _).symm c))
  naturality U V a := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    change r1ClassLift hF d hd V.unop ((equivShrink _).symm (equivShrink _ (r1Restrict f hF a.unop ((equivShrink _).symm c)))) =
      B.obj.map a (r1ClassLift hF d hd U.unop ((equivShrink _).symm c))
    rw [Equiv.symm_apply_apply]
    obtain ⟨P, hP⟩ := H1.mk_surjective ((equivShrink _).symm c)
    obtain ⟨Q, hQ⟩ := exists_isRestriction hF a.unop P
    rw [← hP, r1Restrict_class hF hQ]
    exact (hd a.unop P Q hQ).symm

/-- The map from `R¹f_* F` given by a function on torsors. -/
def directImageR1Lift : directImageR1 f hF ⟶ B :=
  ⟨sheafifyLift S.smallEtaleTopology (directImageR1PresheafLift hF d hd) B.property⟩

lemma directImageR1Lift_class (U : S.Etale) (P : R1Torsor f F U) :
    (directImageR1Lift hF d hd).hom.app (op U) (directImageR1Class f hF U P) = d U P := by
  have h₁ : toDirectImageR1 f hF ≫ (directImageR1Lift hF d hd).hom = directImageR1PresheafLift hF d hd :=
    toSheafify_sheafifyLift S.smallEtaleTopology (directImageR1PresheafLift hF d hd) B.property
  refine (congrArg (fun a : directImageR1SmallPresheaf f hF ⟶ B.obj ↦ a.app (op U) (equivShrink _ P.class)) h₁).trans ?_
  change r1ClassLift hF d hd U ((equivShrink _).symm (equivShrink _ P.class)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Two maps from `R¹f_* F` are equal if they have the same values at the classes of torsors. -/
lemma IsDirectImageR1.hom_ext (hA : IsDirectImageR1 f F A c) {φ ψ : A ⟶ B}
    (h : ∀ (U : S.Etale) (P : R1Torsor f F U), φ.hom.app (op U) (c U P) = ψ.hom.app (op U) (c U P)) : φ = ψ := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  refine Scheme.eq_of_etaleAgreementLocus_eq_univ fun u ↦ ?_
  obtain ⟨V, a, P, ⟨v, hv⟩, hP⟩ := hA.exists_local U.unop x u
  refine ⟨V, a, v, ?_, hv⟩
  have e₁ := NatTrans.naturality_apply φ.hom a.op x
  have e₂ := NatTrans.naturality_apply ψ.hom a.op x
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  exact (congrArg (φ.hom.app (op V)) hP).trans ((h V P).trans (congrArg (ψ.hom.app (op V)) hP).symm)

include hF in
/-- A map between two sheaves which are `R¹f_* F`, compatible with the classes, is an isomorphism. -/
theorem IsDirectImageR1.isIso {d : ∀ U : S.Etale, R1Torsor f F U → B.obj.obj (op U)} (hA : IsDirectImageR1 f F A c)
    (hB : IsDirectImageR1 f F B d) (φ : A ⟶ B) (hφ : ∀ (U : S.Etale) (P : R1Torsor f F U), φ.hom.app (op U) (c U P) = d U P) : IsIso φ := by
  refine (S.smallEtaleTopology.W_sheafToPresheaf_map_iff_isIso φ).1 ((S.smallEtaleTopology.W_iff_isLocallyBijective _).2 ⟨?_, ?_⟩)
  · refine ⟨fun {U} x y h ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, P, ⟨v, rfl⟩, hP⟩ := hA.exists_local U.unop x u
    obtain ⟨W, b, Q, ⟨w, rfl⟩, hQ⟩ := hA.exists_local V (A.obj.map a.op y) v
    obtain ⟨P', hP'⟩ := exists_isRestriction hF b P
    have hx : A.obj.map (b ≫ a).op x = c W P' := by
      rw [op_comp, Functor.map_comp_apply, hP, hA.map_eq b P P' hP']
    have hy : A.obj.map (b ≫ a).op y = c W Q := by rw [op_comp, Functor.map_comp_apply, hQ]
    have h₁ : φ.hom.app (op W) (c W P') = φ.hom.app (op W) (c W Q) := by
      rw [← hx, ← hy]
      have e₁ := NatTrans.naturality_apply φ.hom (b ≫ a).op x
      have e₂ := NatTrans.naturality_apply φ.hom (b ≫ a).op y
      exact e₁.trans ((congrArg (B.obj.map (b ≫ a).op) h).trans e₂.symm)
    rw [hφ, hφ] at h₁
    refine ⟨W, b ≫ a, w, ?_, Scheme.Hom.comp_apply _ _ _⟩
    exact hx.trans (((hA.class_eq_iff hF).2 (hB.eq_local W P' Q h₁)).trans hy.symm)
  · refine ⟨fun {U} y ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, P, ⟨v, hv⟩, hP⟩ := hB.exists_local U y u
    exact ⟨V, a, v, ⟨c V P, (hφ V P).trans hP.symm⟩, hv⟩

include hF hd in
/-- **The universal property of `R¹f_* F`**: a function on torsors with values in a sheaf `B`, compatible with restrictions, gives exactly one map
`R¹f_* F ⟶ B`. -/
theorem IsDirectImageR1.existsUnique_hom (hA : IsDirectImageR1 f F A c) :
    ∃! φ : A ⟶ B, ∀ (U : S.Etale) (P : R1Torsor f F U), φ.hom.app (op U) (c U P) = d U P := by
  let φ₀ : directImageR1 f hF ⟶ A := directImageR1Lift hF c fun _ _ ↦ hA.map_eq
  have hφ₀ (U : S.Etale) (P : R1Torsor f F U) : φ₀.hom.app (op U) (directImageR1Class f hF U P) = c U P :=
    directImageR1Lift_class hF c _ U P
  have : IsIso φ₀ := (isDirectImageR1_directImageR1 f hF).isIso hF hA φ₀ hφ₀
  refine ⟨inv φ₀ ≫ directImageR1Lift hF d hd, fun U P ↦ ?_, fun ψ hψ ↦ hA.hom_ext fun U P ↦ ?_⟩
  · have h₁ : (inv φ₀).hom.app (op U) (c U P) = directImageR1Class f hF U P := by
      rw [← hφ₀]
      exact congrArg (fun a : directImageR1 f hF ⟶ directImageR1 f hF ↦ a.hom.app (op U) (directImageR1Class f hF U P)) (IsIso.hom_inv_id φ₀)
    exact (congrArg ((directImageR1Lift hF d hd).hom.app (op U)) h₁).trans (directImageR1Lift_class hF d hd U P)
  · rw [hψ]
    have h₁ : (inv φ₀).hom.app (op U) (c U P) = directImageR1Class f hF U P := by
      rw [← hφ₀]
      exact congrArg (fun a : directImageR1 f hF ⟶ directImageR1 f hF ↦ a.hom.app (op U) (directImageR1Class f hF U P)) (IsIso.hom_inv_id φ₀)
    exact ((congrArg ((directImageR1Lift hF d hd).hom.app (op U)) h₁).trans (directImageR1Lift_class hF d hd U P)).symm

include hF in
/-- The sheaf `R¹f_* F` is unique: there is exactly one isomorphism which is compatible with the classes of torsors. -/
theorem IsDirectImageR1.existsUnique_iso {d : ∀ U : S.Etale, R1Torsor f F U → B.obj.obj (op U)} (hA : IsDirectImageR1 f F A c)
    (hB : IsDirectImageR1 f F B d) : ∃! φ : A ≅ B, ∀ (U : S.Etale) (P : R1Torsor f F U), φ.hom.hom.app (op U) (c U P) = d U P := by
  obtain ⟨φ, hφ, huniq⟩ := hA.existsUnique_hom hF d fun _ _ ↦ hB.map_eq
  have : IsIso φ := hA.isIso hF hB φ hφ
  exact ⟨asIso φ, hφ, fun ψ hψ ↦ Iso.ext (huniq ψ.hom hψ)⟩

end Universal

end SGA.SGA1.ExposeXIII
