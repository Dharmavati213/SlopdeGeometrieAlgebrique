/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GenericFiniteSection
import SGA.SGA1.ExposeXI.AbelianVarietyPrimitive
import SGA.SGA1.ExposeXI.RepresentabilityGeneral
import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiProjective

/-!
# SGA 1, Exposé XI.2: the group `Ext(A, G)`, for every commutative group scheme `G` of finite type

Let `A` be an abelian variety over an algebraically closed field `k`, and let `G` be a commutative group scheme of finite
type over `k`. The file `AbelianVarietyPrimitive` identifies `Ext(A, G)` with a set of classes in `H¹(A, G)`: the primitive
classes of principal bundles. (A principal bundle is a torsor that is a scheme.) Here we prove that this set is a subgroup.
So `Ext(A, G)` is a group, and its law is the Baer sum. If `G` is affine, this was known, because every torsor is then a
scheme.

The main point is `exists_isBundleOver_of_primitive`: if a primitive class becomes trivial on a scheme `Z` of finite type over
`A`, with `Z ⟶ A` surjective, then it is the class of a principal bundle. The proof:

1. `Z ⟶ A` has a section over a finite flat covering of a nonempty open subset `V` of `A`. Finite sets of points of `G` lie in
   affine open subsets, because `G` is quasi-projective. So the torsor is a scheme over `V` (VIII.7.6).
2. The class is primitive, so it does not change under translations of `A`. So the torsor is a scheme over every translate of
   `V`. The translates cover `A`.

Results:

* `primitiveBundleClasses A G`: the group of primitive classes of principal bundles.
* `GroupExt.commGroupOfFiniteType`: the group `Ext(A, G)`.
* `groupExtMulEquivOfFiniteType`: the isomorphism of `Ext(A, G)` with the group of primitive classes of principal bundles.
* `GroupExt.mk_mul_mk_eq_iff_of_finiteType`: the law of `Ext(A, G)` is the Baer sum.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

section Translation

variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}

lemma overMk_ι_hom_ext {U : S.Opens} {Z : Over S} (a b : Z ⟶ Over.mk U.ι) : a = b :=
  Over.OverMorphism.ext (by
    rw [← cancel_mono U.ι]
    exact (Over.w a).trans (Over.w b).symm)

/-- If a sheaf is isomorphic to its inverse image by an automorphism `τ` of `S`, and if it is represented over `V`, then it
is represented over `τ⁻¹(V)`. -/
lemma IsRepresentedOn.preimage (τ : S ≅ S) (e : F ≅ (Over.map τ.hom).op ⋙ F) {V : S.Opens} (h : IsRepresentedOn F V) :
    IsRepresentedOn F (τ.hom ⁻¹ᵁ V) := by
  obtain ⟨X, f, u, hf⟩ := h
  let X' : Over S := Over.mk (X.hom ≫ τ.inv)
  let c : (Over.map τ.hom).obj X' ≅ X := Over.isoMk (Iso.refl _) (by simp [X'])
  have hfX (x : X.left) : X.hom x ∈ V := by
    have := congr($(Over.w f) x)
    rw [← this]
    exact (f.left x).2
  have hrange : Set.range X'.hom ⊆ Set.range (τ.hom ⁻¹ᵁ V).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change τ.hom (X'.hom x) ∈ V
    have h1 : X'.hom ≫ τ.hom = X.hom := by simp [X']
    have h2 : τ.hom (X'.hom x) = X.hom x := congr($h1 x)
    rw [h2]
    exact hfX x
  let f' : X' ⟶ Over.mk (τ.hom ⁻¹ᵁ V).ι :=
    Over.homMk (IsOpenImmersion.lift (τ.hom ⁻¹ᵁ V).ι X'.hom hrange) (IsOpenImmersion.lift_fac _ _ _)
  let u' : F.obj (op X') := e.inv.app (op X') (F.map c.hom.op u)
  have key {Z : Over S} (φ : Z ⟶ X') :
      e.hom.app (op Z) (F.map φ.op u') = F.map ((Over.map τ.hom).map φ ≫ c.hom).op u := by
    have h1 : e.hom.app (op X') u' = F.map c.hom.op u := by
      change (e.inv.app (op X') ≫ e.hom.app (op X')) (F.map c.hom.op u) = _
      rw [← NatTrans.comp_app, e.inv_hom_id]
      rfl
    have h2 := NatTrans.naturality_apply e.hom φ.op u'
    rw [h2, h1, map_comp_op_apply]
    rfl
  refine ⟨X', f', u', fun Z t ↦ ?_⟩
  let t₁ : (Over.map τ.hom).obj Z ⟶ Over.mk V.ι :=
    Over.homMk (t.left ≫ (τ.hom ∣_ V)) (by
      have h1 : t.left ≫ (τ.hom ⁻¹ᵁ V).ι = Z.hom := Over.w t
      change (t.left ≫ (τ.hom ∣_ V)) ≫ V.ι = Z.hom ≫ τ.hom
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, h1])
  refine ⟨fun φ ψ hφψ ↦ ?_, fun s ↦ ?_⟩
  · have h1 : F.map ((Over.map τ.hom).map φ.1 ≫ c.hom).op u = F.map ((Over.map τ.hom).map ψ.1 ≫ c.hom).op u := by
      rw [← key, ← key]
      exact congrArg _ hφψ
    have h2 := hf.ext (overMk_ι_hom_ext _ _) h1
    have h3 := congrArg CommaMorphism.left h2
    refine Subtype.ext (Over.OverMorphism.ext ?_)
    simpa [c] using h3
  · obtain ⟨φ₁, -, hφ₁⟩ := hf.exists_eq t₁ (e.hom.app (op Z) s)
    have hw : φ₁.left ≫ X.hom = Z.hom ≫ τ.hom := Over.w φ₁
    let φ : Z ⟶ X' := Over.homMk φ₁.left (by
      change φ₁.left ≫ X.hom ≫ τ.inv = Z.hom
      rw [← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    have h1 : (Over.map τ.hom).map φ ≫ c.hom = φ₁ := Over.OverMorphism.ext (by simp [φ, c])
    refine ⟨⟨φ, overMk_ι_hom_ext _ _⟩, ?_⟩
    have h2 : e.hom.app (op Z) (F.map φ.op u') = e.hom.app (op Z) s := by rw [key, h1, hφ₁]
    have hinj : Function.Injective (e.hom.app (op Z)) := (isIso_iff_bijective _).1 inferInstance |>.1
    exact hinj h2

end Translation

section FiniteCover

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- A torsor with a section over a finite flat covering `T` of an open subset `V` is represented over `V`, if every finite
set of points of `G ×_S T` lies in an affine open subset. -/
lemma isRepresentedOn_of_finite_flat (P : Torsor (fpqc S) (yonedaGrpObj G)) {V : S.Opens} {T : Scheme.{u}}
    (π : T ⟶ V.toScheme) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (p : P.obj.obj (op (Over.mk (π ≫ V.ι))))
    (hfin : ∀ E : Set (G ⊗ Over.mk (π ≫ V.ι)).left, E.Finite →
      ∃ U : (G ⊗ Over.mk (π ≫ V.ι)).left.Opens, IsAffineOpen U ∧ E ⊆ U) : IsRepresentedOn P.obj V := by
  let g : Over.mk (π ≫ V.ι) ⟶ Over.mk V.ι := Over.homMk π
  have : IsFinite g.left := ‹IsFinite π›
  have : Flat g.left := ‹Flat π›
  have : LocallyOfFinitePresentation g.left := ‹LocallyOfFinitePresentation π›
  have : Surjective g.left := ‹Surjective π›
  obtain ⟨X, f, u, k, hrep, -, -⟩ := exists_descend_of_isEffective P.isSheaf g (a := snd G (Over.mk (π ≫ V.ι)))
    (fun D e hD ↦ by
      rw [D.isEffective_iff_forall_exists_isAffineOpen_orbit_subset]
      intro x
      have hfin' : ∀ E : Set D.X', E.Finite → ∃ U : D.X'.Opens, IsAffineOpen U ∧ E ⊆ U := by
        rw [e]
        exact hfin
      exact hfin' _ (D.orbit_finite x)) (representsOver_smul P p)
  exact ⟨X, f, u, hrep⟩

end FiniteCover

variable {k : Type u} [Field k]

/-- A finite set of points of a group scheme of finite type over a field lies in an affine open subset. -/
lemma exists_isAffineOpen_of_finite_groupScheme (G : Over (Spec (.of k))) [GrpObj G] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] (E : Set G.left) (hE : E.Finite) : ∃ U : G.left.Opens, IsAffineOpen U ∧ E ⊆ U := by
  have hq := isQuasiProjective_of_groupScheme_over_field (Grp.mk G)
  obtain ⟨M, hM, hamp⟩ := (isQuasiProjective_groupScheme_iff_exists_isAmple (Grp.mk G)).mp hq
  exact Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample M
    ((Stacks.AmpleBridge.isAmple_iff_isAmple _ M).mpr hamp) hE

/-- Let `G` be a group scheme of finite type over `k`, and let `T` be an affine scheme over a `k`-scheme `A`. A finite set of
points of `(G × A) ×_A T` lies in an affine open subset. -/
lemma exists_isAffineOpen_of_finite_groupOver (A G : Over (Spec (.of k))) [GrpObj G] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] (T : Over A.left) [IsAffine T.left] (E : Set (groupOver A G ⊗ T).left) (hE : E.Finite) :
    ∃ U : (groupOver A G ⊗ T).left.Opens, IsAffineOpen U ∧ E ⊆ U := by
  let q : (groupOver A G ⊗ T).left ⟶ G.left := (fst (groupOver A G) T).left ≫ (fst G A).left
  have h₁ : IsPullback (fst (groupOver A G) T).left (snd (groupOver A G) T).left (groupOver A G).hom T.hom :=
    IsPullback.of_hasPullback _ _
  have h₂ : IsPullback (fst G A).left (snd G A).left G.hom A.hom := IsPullback.of_hasPullback _ _
  have h₃ : IsPullback q (snd (groupOver A G) T).left G.hom (T.hom ≫ A.hom) := h₁.paste_horiz h₂
  have hq : IsAffineHom q := by
    have : IsAffineHom (T.hom ≫ A.hom) := isAffineHom_of_isAffine _
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) h₃.flip this
  obtain ⟨U, hU, hEU⟩ := exists_isAffineOpen_of_finite_groupScheme G (q '' E) (hE.image _)
  exact ⟨q ⁻¹ᵁ U, hU.preimage q, fun x hx ↦ hEU ⟨x, hx, rfl⟩⟩

section Representing

variable {S : Scheme.{u}} {A G : Over S} [GrpObj G]

/-- The torsor on the category of schemes over the scheme `A` defined by a torsor on `A`. -/
noncomputable def sliceTorsor (P : Torsor ((fpqc S).over A) (PresheafOfGroups.over (yonedaGrpObj G) A)) :
    letI : GrpObj (groupOver A G) := GrpObj.ofRepresentableBy (groupOver A G) _ groupOverRepresentableBy
    Torsor (fpqc A.left) (yonedaGrpObj (groupOver A G)) :=
  letI : GrpObj (groupOver A G) := GrpObj.ofRepresentableBy (groupOver A G) _ groupOverRepresentableBy
  Torsor.ofGroupIso (yonedaGrpObjIsoOfRepresentableBy (groupOver A G) _ groupOverRepresentableBy)
    (P.restrict (fpqc A.left) (Over.iteratedSliceBackward A))

/-- A torsor on `A` is a principal bundle, if it is represented by a scheme. -/
lemma exists_isBundleOver_of_representableBy [Flat G.hom] [QuasiCompact G.hom]
    (P : Torsor ((fpqc S).over A) (PresheafOfGroups.over (yonedaGrpObj G) A)) {X : Over A.left}
    (e : ((Over.iteratedSliceBackward A).op ⋙ P.obj).RepresentableBy X) :
    ∃ (E : Over S) (_ : ModObj G E) (π : E ⟶ A) (h : IsBundleOver (fpqc S) G π), Flat π.left ∧
      Surjective π.left ∧ QuasiCompact π.left ∧ h.class = (P.class : H1 _ _) := by
  let G' : Over A.left := groupOver A G
  have : QuasiCompact G'.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom A.hom))
  have : Flat G'.hom := inferInstanceAs (Flat (pullback.snd G.hom A.hom))
  let _ : GrpObj G' := GrpObj.ofRepresentableBy G' _ groupOverRepresentableBy
  let Q : Torsor (fpqc A.left) (yonedaGrpObj G') := sliceTorsor P
  let e' : Q.obj.RepresentableBy X := e
  have hflat : Flat X.hom ∧ Surjective X.hom ∧ QuasiCompact X.hom := by
    let _ := modObjOfRepresentableBy e'
    exact (isPrincipalBundle_iff.1 (isPrincipalBundle_of_isTorsorObj (isTorsorObj_of_representableBy e'))).2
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
    Functor.isoWhiskerLeft (Over.iteratedSliceForward A).op e'.toIso
  let i₃ : (Over.iteratedSliceForward A).op ⋙ Q.obj ≅ P.obj :=
    Functor.isoWhiskerRight (NatIso.op A.iteratedSliceEquiv.unitIso) P.obj
  let r : P.obj.RepresentableBy (Over.mk π) := Functor.representableByEquiv.symm (i₁ ≪≫ i₂ ≪≫ i₃)
  let _ := bundleModObj r
  exact ⟨_, _, π, isBundleOver_of_representableBy r, hflat.1, hflat.2.1, hflat.2.2, class_isBundleOver_of_representableBy r⟩

/-- An isomorphism of a torsor on `A` with its inverse image by an automorphism `t` of `A`, for the corresponding sheaf on
schemes over `A`. -/
noncomputable def sliceIso (P : (Over A)ᵒᵖ ⥤ Type u) (t : A ⟶ A) (φ : P ≅ (Over.map t).op ⋙ P) :
    (Over.iteratedSliceBackward A).op ⋙ P ≅ (Over.map t.left).op ⋙ (Over.iteratedSliceBackward A).op ⋙ P :=
  Functor.isoWhiskerLeft (Over.iteratedSliceBackward A).op φ ≪≫
    Functor.isoWhiskerRight (NatIso.op (NatIso.ofComponents (fun T ↦ Over.isoMk (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ T.hom ≫ A.hom = (T.hom ≫ t.left) ≫ A.hom
      rw [Category.id_comp, Category.assoc, Over.w t])) (Over.OverMorphism.ext (by
      change 𝟙 _ ≫ T.hom ≫ t.left = T.hom ≫ t.left
      rw [Category.id_comp])))
      (fun f ↦ Over.OverMorphism.ext (Over.OverMorphism.ext (by
        change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
        rw [Category.comp_id, Category.id_comp]))) :
      Over.map t.left ⋙ Over.iteratedSliceBackward A ≅ Over.iteratedSliceBackward A ⋙ Over.map t)) P

end Representing

section Functoriality

variable {C : Type*} [Category.{u} C] [CartesianMonoidalCategory C] [BraidedCategory C] {J : GrothendieckTopology C}
  [J.Subcanonical] {G : C} [GrpObj G] [IsCommMonObj G]

omit [BraidedCategory C] [J.Subcanonical] [IsCommMonObj G] in
lemma bundleH1Map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (c : BundleH1 J G Z) :
    bundleH1Map J G (f ≫ g) c = bundleH1Map J G f (bundleH1Map J G g c) := by
  exact Functor.map_comp_apply (H1.presheaf J (yonedaGrpObj G)) g.op f.op c

omit [BraidedCategory C] [J.Subcanonical] [IsCommMonObj G] in
lemma bundleH1Map_id {X : C} (c : BundleH1 J G X) : bundleH1Map J G (𝟙 X) c = c := by
  exact Functor.map_id_apply (H1.presheaf J (yonedaGrpObj G)) (op X) c

lemma bundleH1Map_one {X Y : C} (f : X ⟶ Y) : bundleH1Map J G f (1 : BundleH1 J G Y) = 1 := by
  rw [← bundleH1Hom_apply, map_one]

/-- A class that becomes trivial on `Z` has a section over `Z`. -/
lemma nonempty_of_bundleH1Map_eq_one {A Z : C} (ρ : Z ⟶ A)
    (P : Torsor (J.over A) (PresheafOfGroups.over (yonedaGrpObj G) A))
    (h : bundleH1Map J G ρ (bundleClass P) = 1) : Nonempty (P.obj.obj (op (Over.mk ρ))) := by
  have h1 : (P.overMap ρ).class = H1.trivialClass _ _ (H1.isSheaf_over (isSheaf_yonedaGrpObj G) Z) := h
  obtain ⟨x⟩ := (Torsor.class_eq_trivialClass_iff_of_isTerminal (Over.mkIdTerminal (X := Z)) _ _).1 h1
  exact ⟨P.obj.map (Over.homMk (𝟙 Z) (by simp) : Over.mk ρ ⟶ (Over.map ρ).obj (Over.mk (𝟙 Z))).op x⟩

end Functoriality

variable [IsAlgClosed k] {A G : Over (Spec (.of k))} [GrpObj A] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]
  [GrpObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsCommMonObj G]

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType G.hom]
  [QuasiCompact G.hom] in
/-- A primitive class does not change under the translation by a point `a`, if it is trivial at `a`. -/
lemma bundleH1Map_translation {c : BundleH1 (fpqc (Spec (.of k))) G A} (hc : c ∈ primitiveClasses A G)
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) (ha : bundleH1Map _ G a c = 1) :
    bundleH1Map _ G (lift (𝟙 A) (toUnit A ≫ a) ≫ μ[A]) c = c := by
  rw [bundleH1Map_comp, mem_primitiveClasses.1 hc, ← bundleH1Hom_apply, map_mul, bundleH1Hom_apply, bundleH1Hom_apply,
    ← bundleH1Map_comp, ← bundleH1Map_comp, lift_fst, lift_snd, bundleH1Map_id, bundleH1Map_comp, ha, bundleH1Map_one,
    _root_.mul_one]

/-- The translation by a point of a group. -/
noncomputable def translationIso {C : Type*} [Category* C] [CartesianMonoidalCategory C] {A : C} [GrpObj A]
    (a : 𝟙_ C ⟶ A) : A ≅ A where
  hom := lift (𝟙 A) (toUnit A ≫ a) ≫ μ[A]
  inv := lift (𝟙 A) (toUnit A ≫ a⁻¹) ≫ μ[A]
  hom_inv_id := by
    rw [← Hom.mul_def, ← Hom.mul_def, MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, _root_.mul_assoc,
      ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, _root_.mul_one]
  inv_hom_id := by
    rw [← Hom.mul_def, ← Hom.mul_def, MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, _root_.mul_assoc,
      ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, _root_.mul_one]

/-- XI.2: let `c` be a primitive class in `H¹(A, G)` that becomes trivial on a scheme `Z`, where `Z ⟶ A` is surjective and
locally of finite type. Then `c` is the class of a principal bundle. -/
theorem exists_isBundleOver_of_primitive {Z : Over (Spec (.of k))} (ρ : Z ⟶ A) [LocallyOfFiniteType ρ.left]
    [Surjective ρ.left] {c : BundleH1 (fpqc (Spec (.of k))) G A} (hc : c ∈ primitiveClasses A G)
    (hρ : bundleH1Map _ G ρ c = 1) : ∃ (E : Over (Spec (.of k))) (_ : ModObj G E) (π : E ⟶ A)
      (h : IsBundleOver (fpqc (Spec (.of k))) G π), Flat π.left ∧ Surjective π.left ∧ QuasiCompact π.left ∧
        h.class = c := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  have : IsIntegral A.left := isIntegral_abelianVariety (A := A)
  have : LocallyOfFiniteType A.hom := inferInstance
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨p⟩ := nonempty_of_bundleH1Map_eq_one ρ P hρ
  -- a section over a finite flat covering of an open subset
  obtain ⟨z, hz⟩ := ρ.left.surjective (genericPoint A.left)
  obtain ⟨V, T, π, σ, hV, hVne, hfin, hflat, hlfp, hsurj, hσ⟩ := exists_finite_flat_section ρ.left z hz
  let T₁ : Over A.left := Over.mk (π ≫ V.ι)
  have hσ' : σ ≫ Z.hom = (π ≫ V.ι) ≫ A.hom := by rw [← Over.w ρ, ← Category.assoc, hσ]
  let σ₁ : (Over.iteratedSliceBackward A).obj T₁ ⟶ Over.mk ρ :=
    Over.homMk (Over.homMk σ hσ' : Over.mk ((π ≫ V.ι) ≫ A.hom) ⟶ Z) (Over.OverMorphism.ext hσ)
  let _ : GrpObj (groupOver A G) := GrpObj.ofRepresentableBy (groupOver A G) _ groupOverRepresentableBy
  have hrep : IsRepresentedOn (sliceTorsor P).obj V := by
    have : IsAffine V.toScheme := hV
    have : IsAffine T := isAffine_of_isAffineHom π
    have : IsAffine T₁.left := ‹IsAffine T›
    exact isRepresentedOn_of_finite_flat (sliceTorsor P) π (P.obj.map σ₁.op p)
      (exists_isAffineOpen_of_finite_groupOver A G T₁)
  -- the translates
  have htrans (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
      IsRepresentedOn (sliceTorsor P).obj ((translationIso a).hom.left ⁻¹ᵁ V) := by
    obtain ⟨z₀, hz₀⟩ := exists_point_lift (π := ρ) a
    have ha : bundleH1Map (fpqc (Spec (.of k))) G a (bundleClass P) = 1 := by
      rw [← hz₀, bundleH1Map_comp]
      exact (congrArg _ hρ).trans (bundleH1Map_one z₀)
    have h1 := bundleH1Map_translation hc a ha
    obtain ⟨φ⟩ := (Torsor.class_eq_class_iff _ _).1
      (show P.class = (P.overMap (translationIso a).hom).class from h1.symm)
    let φ' : P.obj ≅ (Over.map (translationIso a).hom).op ⋙ P.obj :=
      { hom := φ.hom.hom
        inv := φ.inv.hom
        hom_inv_id := congrArg Torsor.Hom.hom φ.hom_inv_id
        inv_hom_id := congrArg Torsor.Hom.hom φ.inv_hom_id }
    exact IsRepresentedOn.preimage ((Over.forget _).mapIso (translationIso a))
      (sliceIso P.obj (translationIso a).hom φ') hrep
  have hclosed (x : A.left) (hx : IsClosed {x}) : ∃ W : A.left.Opens, x ∈ W ∧ IsRepresentedOn (sliceTorsor P).obj W := by
    obtain ⟨y, hyV, hy⟩ := nonempty_inter_closedPoints hVne V.2.isLocallyClosed
    let b : 𝟙_ (Over (Spec (.of k))) ⟶ A := Over.homMk (pointOfClosedPoint A.hom x hx) (pointOfClosedPoint_comp _ _ _)
    let b' : 𝟙_ (Over (Spec (.of k))) ⟶ A := Over.homMk (pointOfClosedPoint A.hom y hy) (pointOfClosedPoint_comp _ _ _)
    refine ⟨_, ?_, htrans (b⁻¹ * b')⟩
    have h1 : b ≫ (translationIso (b⁻¹ * b')).hom = b' := by
      change b ≫ lift (𝟙 A) (toUnit A ≫ (b⁻¹ * b')) ≫ μ[A] = b'
      rw [← Hom.mul_def, MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (b ≫ toUnit A) (𝟙 _),
        Category.id_comp, mul_inv_cancel_left]
    have h2 := congrArg CommaMorphism.left h1
    let s : Spec (.of k) := IsLocalRing.closedPoint k
    have h3 : (translationIso (b⁻¹ * b')).hom.left (b.left s) = b'.left s := congr($h2 s)
    have h4 : b.left s = x := pointOfClosedPoint_apply A.hom x hx s
    have h5 : b'.left s = y := pointOfClosedPoint_apply A.hom y hy s
    change (translationIso (b⁻¹ * b')).hom.left x ∈ V
    rw [h4, h5] at h3
    rw [h3]
    exact hyV
  have hall (x : A.left) : ∃ W : A.left.Opens, x ∈ W ∧ IsRepresentedOn (sliceTorsor P).obj W := by
    let W : A.left.Opens := sSup {W | IsRepresentedOn (sliceTorsor P).obj W}
    have hW : x ∈ W := by
      by_contra hx
      obtain ⟨y, hyW, hy⟩ := nonempty_inter_closedPoints (Z := (W : Set A.left)ᶜ) ⟨x, hx⟩ W.2.isClosed_compl.isLocallyClosed
      obtain ⟨W', hyW', hW'⟩ := hclosed y hy
      exact hyW (TopologicalSpace.Opens.mem_sSup.2 ⟨W', hW', hyW'⟩)
    obtain ⟨W', hW', hx⟩ := TopologicalSpace.Opens.mem_sSup.1 hW
    exact ⟨W', hx, hW'⟩
  obtain ⟨X, ⟨e⟩⟩ := exists_representableBy_of_isRepresentedOn (sliceTorsor P).isSheaf hall
  exact exists_isBundleOver_of_representableBy P e

section Group

omit [IsAlgClosed k] in
/-- The class of a principal bundle becomes trivial on the bundle. -/
lemma IsBundleOver.bundleH1Map_class_self {A G E : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G] [ModObj G E] {π : E ⟶ A}
    (h : IsBundleOver (fpqc (Spec (.of k))) G π) : bundleH1Map (fpqc (Spec (.of k))) G π h.class = 1 := by
  rw [h.bundleH1Map_class]
  refine (Torsor.class_eq_trivialClass_iff_of_isTerminal (Over.mkIdTerminal (X := E)) _ _).2 ⟨?_⟩
  exact (Over.homMk (𝟙 E) : (Over.map π).obj (Over.mk (𝟙 E)) ⟶ Over.mk π)

variable (A G) in
/-- XI.2: the group of primitive classes of principal bundles on `A` with group `G`. A principal bundle is a torsor that is a
scheme, faithfully flat and quasi-compact over `A`. -/
noncomputable def primitiveBundleClasses : Subgroup (BundleH1 (fpqc (Spec (.of k))) G A) where
  carrier := {c | c ∈ primitiveClasses A G ∧ ∃ (E : Over (Spec (.of k))) (_ : ModObj G E) (π : E ⟶ A)
      (h : IsBundleOver (fpqc (Spec (.of k))) G π), Flat π.left ∧ Surjective π.left ∧ QuasiCompact π.left ∧
        h.class = c}
  mul_mem' := by
    rintro a b ⟨ha, E, _, π, h, _, _, _, rfl⟩ ⟨hb, E', _, π', h', _, _, _, rfl⟩
    have hmem := (primitiveClasses A G).mul_mem ha hb
    have : LocallyOfFiniteType π.left := locallyOfFiniteType_of_isBundleOver h
    have : LocallyOfFiniteType π'.left := locallyOfFiniteType_of_isBundleOver h'
    let ρ : pullback π π' ⟶ A := pullback.fst π π' ≫ π
    have hsq : IsPullback (pullback.fst π π').left (pullback.snd π π').left π.left π'.left :=
      (IsPullback.of_hasPullback π π').map (Over.forget _)
    have : LocallyOfFiniteType (pullback.fst π π').left :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq.flip ‹_›
    have : Surjective (pullback.fst π π').left := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip ‹_›
    have : LocallyOfFiniteType ρ.left := inferInstanceAs (LocallyOfFiniteType ((pullback.fst π π').left ≫ π.left))
    have : Surjective ρ.left := inferInstanceAs (Surjective ((pullback.fst π π').left ≫ π.left))
    refine ⟨hmem, exists_isBundleOver_of_primitive ρ hmem ?_⟩
    rw [← bundleH1Hom_apply, map_mul, bundleH1Hom_apply, bundleH1Hom_apply, bundleH1Map_comp, h.bundleH1Map_class_self,
      bundleH1Map_one]
    have hρ : ρ = pullback.snd π π' ≫ π' := pullback.condition
    rw [hρ, bundleH1Map_comp, h'.bundleH1Map_class_self, bundleH1Map_one, _root_.one_mul]
  one_mem' := by
    have hmem := (primitiveClasses A G).one_mem
    have : LocallyOfFiniteType (𝟙 A : A ⟶ A).left := inferInstanceAs (LocallyOfFiniteType (𝟙 A.left))
    have : Surjective (𝟙 A : A ⟶ A).left := inferInstanceAs (Surjective (𝟙 A.left))
    exact ⟨hmem, exists_isBundleOver_of_primitive (𝟙 A) hmem (bundleH1Map_one _)⟩
  inv_mem' := by
    rintro a ⟨ha, E, _, π, h, _, _, _, rfl⟩
    have hmem := (primitiveClasses A G).inv_mem ha
    have : LocallyOfFiniteType π.left := locallyOfFiniteType_of_isBundleOver h
    refine ⟨hmem, exists_isBundleOver_of_primitive π hmem ?_⟩
    rw [← bundleH1Hom_apply, map_inv, bundleH1Hom_apply, h.bundleH1Map_class_self, inv_one]

/-- The primitive classes of principal bundles are the classes of the extensions. -/
lemma mem_primitiveBundleClasses {c : BundleH1 (fpqc (Spec (.of k))) G A} :
    c ∈ primitiveBundleClasses A G ↔ c ∈ Set.range (groupExtToH1 (A := A) (G := G)) := by
  rw [range_groupExtToH1]
  rfl

/-- XI.2 (Serre): `Ext(A, G)` is in bijection with the primitive classes of principal bundles. -/
noncomputable def groupExtEquivOfFiniteType : GroupExt A G ≃ primitiveBundleClasses A G :=
  Equiv.ofBijective (fun x ↦ ⟨groupExtToH1 x, mem_primitiveBundleClasses.2 ⟨x, rfl⟩⟩)
    ⟨fun x y h ↦ injective_groupExtToH1 (congrArg Subtype.val h), fun ⟨c, hc⟩ ↦ by
      obtain ⟨x, hx⟩ := mem_primitiveBundleClasses.1 hc
      exact ⟨x, Subtype.ext hx⟩⟩

/-- XI.2: `Ext(A, G)` is a commutative group, for every commutative group scheme `G` of finite type. (If `G` is affine, this
is the group law of `AbelianVarietyPrimitive`, by `GroupExt.mk_mul_mk_eq_iff` and
`GroupExt.mk_mul_mk_eq_iff_of_finiteType`.) -/
@[instance_reducible]
noncomputable def GroupExt.commGroupOfFiniteType : CommGroup (GroupExt A G) := groupExtEquivOfFiniteType.commGroup

/-- XI.2 (Serre): for every commutative group scheme `G` of finite type, the map `Ext(A, G) → H¹(A, G)` is an isomorphism of
the group `Ext(A, G)` with the group of primitive classes of principal bundles. -/
noncomputable def groupExtMulEquivOfFiniteType :
    letI : CommGroup (GroupExt A G) := GroupExt.commGroupOfFiniteType
    GroupExt A G ≃* primitiveBundleClasses A G :=
  groupExtEquivOfFiniteType.mulEquiv

lemma coe_groupExtMulEquivOfFiniteType (x : GroupExt A G) :
    (groupExtMulEquivOfFiniteType x : BundleH1 (fpqc (Spec (.of k))) G A) = groupExtToH1 x := rfl

/-- XI.2 (Serre): the canonical map `Ext(A, G) → H¹(A, G)` is an injective homomorphism, and its image is the set of primitive
classes of principal bundles. -/
theorem exists_injective_hom_range_eq_primitiveBundleClasses :
    letI : CommGroup (GroupExt A G) := GroupExt.commGroupOfFiniteType
    ∃ f : GroupExt A G →* BundleH1 (fpqc (Spec (.of k))) G A, (∀ T : GroupExtension A G, f (GroupExt.mk T) = T.bundleClass) ∧
      Function.Injective f ∧ f.range = primitiveBundleClasses A G := by
  let _ : CommGroup (GroupExt A G) := GroupExt.commGroupOfFiniteType
  refine ⟨(primitiveBundleClasses A G).subtype.comp groupExtMulEquivOfFiniteType.toMonoidHom, fun T ↦ rfl,
    injective_groupExtToH1, ?_⟩
  ext c
  rw [mem_primitiveBundleClasses]
  rfl

/-- XI.2: the law of `Ext(A, G)` is the Baer sum. -/
theorem GroupExt.mk_mul_mk_eq_iff_of_finiteType (T T' T'' : GroupExtension A G) :
    letI : CommGroup (GroupExt A G) := GroupExt.commGroupOfFiniteType
    GroupExt.mk T * GroupExt.mk T' = GroupExt.mk T'' ↔ T.IsBaerSum T' T'' := by
  let _ : CommGroup (GroupExt A G) := GroupExt.commGroupOfFiniteType
  rw [← T.mul_bundleClass_eq_iff T' T'', ← groupExtMulEquivOfFiniteType.injective.eq_iff, map_mul, Subtype.ext_iff]
  rfl

/-- XI.2: two extensions of `A` by `G` have a Baer sum. -/
theorem GroupExtension.exists_isBaerSum (T T' : GroupExtension A G) : ∃ T'' : GroupExtension A G, T.IsBaerSum T' T'' := by
  let _ : CommGroup (GroupExt A G) := GroupExt.commGroupOfFiniteType
  obtain ⟨T'', hT''⟩ : ∃ T'', GroupExt.mk T'' = GroupExt.mk T * GroupExt.mk T' := _root_.Quotient.exists_rep _
  exact ⟨T'', (GroupExt.mk_mul_mk_eq_iff_of_finiteType T T' T'').1 hT''.symm⟩

end Group

end SGA.SGA1.ExposeXI
