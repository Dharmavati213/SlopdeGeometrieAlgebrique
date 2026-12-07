/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AssociatedBundle
import SGA.SGA1.ExposeXI.BundleOver

/-!
# SGA 1, Exposé XI.2: torsors under an affine group are principal bundles

Let `G` be a group scheme over `S`, and let `A` be an `S`-scheme.

* `isBundleOver_of_representableBy`: a torsor on `A` under `G` that is represented by a scheme `E ⟶ A` is the torsor of the
  points of a principal bundle.
* `exists_isBundleOver_of_isAffineHom`: if `G` is affine and flat over `S`, every class in `H¹(A, G)` is the class of a
  principal bundle `E ⟶ A`, and `E ⟶ A` is affine and faithfully flat.

The second result is XI.4.3 and footnote 296 (`exists_representableBy_of_torsor`), for the group `G × A` over `A`.
-/

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

section Abstract

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C} {G : C} [GrpObj G]
  {E A : C} {π : E ⟶ A} {P : Torsor (J.over A) (PresheafOfGroups.over (yonedaGrpObj G) A)}
  (r : P.obj.RepresentableBy (Over.mk π))

/-- The action of a point of `G` on a point of a representing object, over `A`. -/
def overAct {U : Over A} (g : U.left ⟶ G) (x : U ⟶ Over.mk π) : U ⟶ Over.mk π :=
  r.homEquiv.symm (P.smul (op U) g (r.homEquiv x))

lemma comp_overAct {U V : Over A} (a : V ⟶ U) (g : U.left ⟶ G) (x : U ⟶ Over.mk π) :
    a ≫ overAct r g x = overAct r (a.left ≫ g) (a ≫ x) := by
  rw [overAct, r.comp_homEquiv_symm]
  refine congrArg r.homEquiv.symm ((P.map_smul a.op _ _).trans ?_)
  rw [r.homEquiv_comp]
  rfl

/-- The action of `G` on a representing object. -/
def bundleAct : G ⊗ E ⟶ E :=
  (overAct r (U := Over.mk (snd G E ≫ π)) (fst G E) (Over.homMk (snd G E))).left

lemma lift_bundleAct {U : Over A} (g : U.left ⟶ G) (x : U ⟶ Over.mk π) :
    lift g x.left ≫ bundleAct r = (overAct r g x).left := by
  let a : U ⟶ Over.mk (snd G E ≫ π) := Over.homMk (lift g x.left) ((lift_snd_assoc _ _ _).trans (Over.w x))
  have h := congrArg CommaMorphism.left (comp_overAct r a (fst G E) (Over.homMk (snd G E)))
  have e₁ : a.left ≫ fst G E = g := lift_fst _ _
  have e₂ : a ≫ (Over.homMk (snd G E) : Over.mk (snd G E ≫ π) ⟶ Over.mk π) = x :=
    Over.OverMorphism.ext (lift_snd _ _)
  rw [e₁, e₂] at h
  exact h

/-- The action of `G` on a representing object. -/
@[instance_reducible]
def bundleModObj : ModObj G E where
  smul := bundleAct r
  one_smul := by
    change η[G] ▷ E ≫ bundleAct r = (λ_ E).hom
    let U : Over A := Over.mk (snd (𝟙_ C) E ≫ π)
    let x : U ⟶ Over.mk π := Over.homMk (snd (𝟙_ C) E)
    have h₁ : η[G] ▷ E = lift (1 : 𝟙_ C ⊗ E ⟶ G) x.left := by
      ext1
      · rw [whiskerRight_fst]
        refine Eq.trans ?_ (lift_fst _ _).symm
        rw [Hom.one_def]
        exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
      · rw [whiskerRight_snd]
        exact (lift_snd _ _).symm
    have h₂ : overAct r (U := U) 1 x = x := by
      rw [overAct]
      exact (congrArg r.homEquiv.symm (P.one_smul (op U) _)).trans (r.homEquiv.symm_apply_apply x)
    rw [h₁, lift_bundleAct (U := U), h₂, leftUnitor_hom]
    rfl
  mul_smul := by
    change μ[G] ▷ E ≫ bundleAct r = (α_ G G E).hom ≫ G ◁ bundleAct r ≫ bundleAct r
    let U : Over A := Over.mk (snd (G ⊗ G) E ≫ π)
    let x : U ⟶ Over.mk π := Over.homMk (snd (G ⊗ G) E)
    let g : U.left ⟶ G := fst (G ⊗ G) E ≫ fst G G
    let g' : U.left ⟶ G := fst (G ⊗ G) E ≫ snd G G
    have h₁ : μ[G] ▷ E = lift (g * g') x.left := by
      ext1
      · rw [whiskerRight_fst]
        refine Eq.trans ?_ (lift_fst _ _).symm
        rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
      · rw [whiskerRight_snd]
        exact (lift_snd _ _).symm
    have h₂ : (α_ G G E).hom ≫ G ◁ bundleAct r = lift g (overAct r (U := U) g' x).left := by
      rw [← lift_bundleAct (U := U)]
      ext1
      · simp [g, U]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        rw [← Category.assoc]
        congr 1
        ext1 <;> simp [g', x, U]
    have h₃ : overAct r (U := U) (g * g') x = overAct r g (overAct r (U := U) g' x) := by
      rw [overAct, overAct, overAct, Equiv.apply_symm_apply]
      exact congrArg r.homEquiv.symm (P.mul_smul (op U) _ _ _)
    rw [h₁, lift_bundleAct (U := U), h₃, reassoc_of% h₂, lift_bundleAct (U := U)]

/-- A torsor that is represented by `π : E ⟶ A` makes `π` a principal bundle. -/
theorem isBundleOver_of_representableBy :
    letI := bundleModObj r
    IsBundleOver J G π := by
  let _ := bundleModObj r
  have key {T : C} (g : T ⟶ G) (x : T ⟶ E) :
      g • x = (overAct r (U := Over.mk (x ≫ π)) g (Over.homMk x)).left :=
    lift_bundleAct r (U := Over.mk (x ≫ π)) g (Over.homMk x)
  have hsmul {T : C} (g : T ⟶ G) (x : T ⟶ E) : (g • x) ≫ π = x ≫ π := by
    rw [key]
    exact Over.w (overAct r (U := Over.mk (x ≫ π)) g (Over.homMk x))
  refine ⟨hsmul, fun {T} x y hxy ↦ ?_, fun T a ↦ ?_⟩
  · let U : Over A := Over.mk (x ≫ π)
    let x' : U ⟶ Over.mk π := Over.homMk x
    let y' : U ⟶ Over.mk π := Over.homMk y hxy.symm
    obtain ⟨g, hg, huniq⟩ := P.existsUnique_smul (op U) (r.homEquiv x') (r.homEquiv y')
    let g₁ : T ⟶ G := g
    refine ⟨g₁, ?_, fun g' hg' ↦ huniq g' ?_⟩
    · change g₁ • x = y
      rw [key]
      have : overAct r (U := U) g₁ x' = y' := by rw [overAct, hg, Equiv.symm_apply_apply]
      exact congrArg CommaMorphism.left this
    · change g' • x = y at hg'
      rw [key] at hg'
      have : overAct r (U := U) g' x' = y' := Over.OverMorphism.ext hg'
      rw [overAct, Equiv.symm_apply_eq] at this
      exact this
  · obtain ⟨R, hR, hz⟩ := P.locallyNonempty (Over.mk a)
    refine ⟨Sieve.overEquiv (Over.mk a) R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨z⟩ := hz _ ((Sieve.overEquiv_iff _ _).1 hf)
    let z' : Over.mk (f ≫ a) ⟶ Over.mk π := r.homEquiv.symm z
    exact ⟨z'.left, Over.w z'⟩

/-- The bundle of a representable torsor has the class of the torsor. -/
theorem class_isBundleOver_of_representableBy [J.Subcanonical] :
    letI := bundleModObj r
    (isBundleOver_of_representableBy r).class = (P.class : H1 _ _) := by
  let _ := bundleModObj r
  refine (Torsor.class_eq_class_iff _ _).2 ⟨asIso ?_⟩
  exact
    { hom := r.toIso.hom
      map_smul U g x := by
        have h : (isBundleOver_of_representableBy r).torsor.smul U g x = overAct r (U := U.unop) g x :=
          Over.OverMorphism.ext (lift_bundleAct r (U := U.unop) g x)
        change r.homEquiv ((isBundleOver_of_representableBy r).torsor.smul U g x) = P.smul U g (r.homEquiv x)
        rw [h]
        exact r.homEquiv.apply_symm_apply _ }

end Abstract

/-- A torsor under `K`, as a torsor under an isomorphic group. -/
def Torsor.ofGroupIso {C : Type*} [Category* C] {J : GrothendieckTopology C} {H K : Cᵒᵖ ⥤ GrpCat} (φ : H ≅ K)
    (P : Torsor J K) : Torsor J H where
  obj := P.obj
  isSheaf := P.isSheaf
  smul U g x := P.smul U (φ.hom.app U g) x
  one_smul U x := by rw [map_one, P.one_smul]
  mul_smul U g g' x := by rw [map_mul, P.mul_smul]
  map_smul f g x := by
    rw [P.map_smul]
    exact congrArg (fun a ↦ P.smul _ a _) (NatTrans.naturality_apply φ.hom f g).symm
  existsUnique_smul U x y := by
    obtain ⟨g, hg, huniq⟩ := P.existsUnique_smul U x y
    have h (a : K.obj U) : φ.hom.app U (φ.inv.app U a) = a := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, φ.inv_hom_id]; rfl
    have h' (a : H.obj U) : φ.inv.app U (φ.hom.app U a) = a := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, φ.hom_inv_id]; rfl
    refine ⟨φ.inv.app U g, (congrArg (fun a ↦ P.smul U a x) (h g)).trans hg, fun g' hg' ↦ ?_⟩
    rw [← huniq _ hg', h']
  locallyNonempty := P.locallyNonempty

section Scheme

variable {S : Scheme.{u}} {A G : Over S} [GrpObj G]

/-- The group `G × A` over `A`. -/
noncomputable abbrev groupOver (A G : Over S) : Over A.left := Over.mk (snd G A).left

/-- The points of `G × A` over `A` are the points of `G`. -/
noncomputable def groupOverRepresentableBy : (((Over.iteratedSliceBackward A).op ⋙
    PresheafOfGroups.over (yonedaGrpObj G) A) ⋙ CategoryTheory.forget GrpCat).RepresentableBy (groupOver A G) where
  homEquiv {T} :=
    { toFun f := (Over.homMk (f.left ≫ (fst G A).left) (by
        rw [Category.assoc, Over.w (fst G A), ← Over.w (snd G A), ← Category.assoc]
        exact congrArg (· ≫ A.hom) (Over.w f)) : Over.mk (T.hom ≫ A.hom) ⟶ G)
      invFun g := Over.homMk (lift (show Over.mk (T.hom ≫ A.hom) ⟶ G from g) (Over.homMk T.hom)).left
        (congrArg CommaMorphism.left (lift_snd (show Over.mk (T.hom ≫ A.hom) ⟶ G from g) (Over.homMk T.hom)))
      left_inv f := by
        have hf : f.left ≫ (snd G A).left = T.hom := Over.w f
        have hw : f.left ≫ (G ⊗ A).hom = T.hom ≫ A.hom := by rw [← Over.w (snd G A), ← Category.assoc, hf]
        let f' : Over.mk (T.hom ≫ A.hom) ⟶ G ⊗ A := Over.homMk f.left hw
        have h : lift (f' ≫ fst G A) (f' ≫ snd G A) = f' := by rw [← comp_lift, lift_fst_snd, Category.comp_id]
        have h₂ : f' ≫ snd G A = Over.homMk T.hom := Over.OverMorphism.ext hf
        rw [h₂] at h
        refine Over.OverMorphism.ext ?_
        change (lift (f' ≫ fst G A) (Over.homMk T.hom)).left = f.left
        rw [h]
        rfl
      right_inv g := by
        let g' : Over.mk (T.hom ≫ A.hom) ⟶ G := g
        exact Over.OverMorphism.ext (congrArg CommaMorphism.left (lift_fst g' (Over.homMk T.hom))) }
  homEquiv_comp f g := Over.OverMorphism.ext (Category.assoc _ _ _)

variable [IsAffineHom G.hom] [Flat G.hom]

omit [GrpObj G] [Flat G.hom] in
set_option backward.isDefEq.respectTransparency.types false in
lemma isAffineHom_groupOver : IsAffineHom (groupOver A G).hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.hom A.hom ‹IsAffineHom G.hom›

/-- XI.2, XI.4.3: let `G` be affine and flat over `S`. Every class in `H¹(A, G)` is the class of a principal bundle
`π : E ⟶ A`, and `π` is affine and faithfully flat. -/
theorem exists_isBundleOver_of_isAffineHom (c : BundleH1 (fpqc S) G A) :
    ∃ (E : Over S) (_ : ModObj G E) (π : E ⟶ A) (h : IsBundleOver (fpqc S) G π), IsAffineHom π.left ∧ Flat π.left ∧
      Surjective π.left ∧ h.class = c := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  let G' : Over A.left := groupOver A G
  have : IsAffineHom G'.hom := isAffineHom_groupOver
  have : Flat G'.hom := inferInstanceAs (Flat (pullback.snd G.hom A.hom))
  let _ : GrpObj G' := GrpObj.ofRepresentableBy G' _ groupOverRepresentableBy
  let Q : Torsor (fpqc A.left) (yonedaGrpObj G') :=
    Torsor.ofGroupIso (yonedaGrpObjIsoOfRepresentableBy G' _ groupOverRepresentableBy)
      (P.restrict (fpqc A.left) (Over.iteratedSliceBackward A))
  obtain ⟨X, hX, ⟨e⟩⟩ := exists_representableBy_of_torsor Q
  have hflat : Flat X.hom ∧ Surjective X.hom ∧ QuasiCompact X.hom := by
    let _ := modObjOfRepresentableBy e
    exact (isPrincipalBundle_iff.1 (isPrincipalBundle_of_isTorsorObj (isTorsorObj_of_representableBy e))).2
  let π : Over.mk (X.hom ≫ A.hom) ⟶ A := Over.homMk X.hom
  -- points over `A` of the scheme `X`
  let i₁ : yoneda.obj (Over.mk π) ≅ (Over.iteratedSliceForward A).op ⋙ yoneda.obj X :=
    NatIso.ofComponents (fun U ↦ Equiv.toIso
      { toFun f := (Over.homMk (f : U.unop ⟶ Over.mk π).left.left
          (congrArg CommaMorphism.left (Over.w (f : U.unop ⟶ Over.mk π))) :
            (Over.iteratedSliceForward A).obj U.unop ⟶ X)
        invFun f := (Over.homMk (Over.homMk (f : (Over.iteratedSliceForward A).obj U.unop ⟶ X).left (by
            have h := Over.w (f : (Over.iteratedSliceForward A).obj U.unop ⟶ X)
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.hom) h).trans ?_)
            exact Over.w U.unop.hom) : U.unop.left ⟶ Over.mk (X.hom ≫ A.hom))
          (Over.OverMorphism.ext (Over.w (f : (Over.iteratedSliceForward A).obj U.unop ⟶ X))) : U.unop ⟶ Over.mk π)
        left_inv f := rfl
        right_inv f := rfl })
      fun f ↦ rfl
  let i₂ : (Over.iteratedSliceForward A).op ⋙ yoneda.obj X ≅ (Over.iteratedSliceForward A).op ⋙ Q.obj :=
    Functor.isoWhiskerLeft (Over.iteratedSliceForward A).op e.toIso
  let i₃ : (Over.iteratedSliceForward A).op ⋙ Q.obj ≅ P.obj :=
    Functor.isoWhiskerRight (NatIso.op A.iteratedSliceEquiv.unitIso) P.obj
  let r : P.obj.RepresentableBy (Over.mk π) := Functor.representableByEquiv.symm (i₁ ≪≫ i₂ ≪≫ i₃)
  let _ := bundleModObj r
  exact ⟨_, _, π, isBundleOver_of_representableBy r, hX, hflat.1, hflat.2.1, class_isBundleOver_of_representableBy r⟩

end Scheme

end SGA.SGA1.ExposeXI
