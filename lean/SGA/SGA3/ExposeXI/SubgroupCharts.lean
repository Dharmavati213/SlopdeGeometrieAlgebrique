/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.ImagesCokernels
import SGA.SGA3.ExposeXI.HomCharts
import SGA.SGA3.ExposeXI.SubgroupGluing

/-!
# SGA 3, Exposé XI, 4.1: subgroups of multiplicative type near a point

* `compSections`, `exists_factor_sections`: the composite of two homomorphisms over `T`; a homomorphism whose values lie in the image of a
  monomorphism factors through it.
* `exists_opens_eq_diagonalizable`: a homomorphism `D(M) ⟶ D(M')` over `T` is of the form `D(v)` near every point.
* `exists_opens_res_eq_of_isMultiplicativeType`: two homomorphisms between groups of multiplicative type and of finite type which agree at a point
  agree near this point.
* `IsMultSubgroup.exists_etale_of_field`: let `K` be a subgroup of multiplicative type of `G_T`, which is the image of a monomorphism `φ₀` from
  `H = D(M)` over a field-valued point of `T`. Then over an étale neighbourhood `K` is the image of a monomorphism from `H`, with the value `φ₀` at
  the point, after an extension of the field.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H H₀ H₁ G : Grp (Over S)} {T T' : Over S}

section Comp

/-- The composite of two homomorphisms over `T`. -/
noncomputable def compSections (φ : HomSections H G T) (κ : HomSections H₀ H T) : HomSections H₀ G T :=
  HomSections.mk' (fun _ f y ↦ φ.app f (κ.app f y)) (fun _ f x y ↦ by rw [κ.app_mul, φ.app_mul]) fun _ _ f h x ↦ by
    rw [κ.app_comp, φ.app_comp]

lemma compSections_app (φ : HomSections H G T) (κ : HomSections H₀ H T) {Z : Over S} (f : Z ⟶ T) (y : Z ⟶ H₀.X) :
    (compSections φ κ).app f y = φ.app f (κ.app f y) := rfl

lemma res_compSections (φ : HomSections H G T) (κ : HomSections H₀ H T) (g : T' ⟶ T) :
    (compSections φ κ).res g = compSections (φ.res g) (κ.res g) := rfl

lemma compSections_constSections (φ : HomSections H G T) (w : H₀ ⟶ H) : compSections φ (constSections w T) = precompSections w φ := rfl

/-- A homomorphism whose values lie in the image of a monomorphism factors through it. -/
lemma exists_factor_sections {φ : HomSections H G T} (hφ : IsMonoSections φ) (ψ : HomSections H₀ G T)
    (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (y : Z ⟶ H₀.X), ψ.app f y ∈ (imageSections φ).carrier f) :
    ∃ κ : HomSections H₀ H T, compSections φ κ = ψ := by
  choose a ha using h
  refine ⟨HomSections.mk' (fun Z f y ↦ a f y) (fun Z f x y ↦ hφ f ?_) (fun Z Z' f k y ↦ hφ (k ≫ f) ?_), HomSections.ext_app fun Z f y ↦ ha f y⟩
  · rw [ha, φ.app_mul, ha, ha, ψ.app_mul]
  · rw [ha, φ.app_comp, ha, ψ.app_comp]

lemma compSections_injective {φ : HomSections H G T} (hφ : IsMonoSections φ) {κ κ' : HomSections H₀ H T}
    (h : compSections φ κ = compSections φ κ') : κ = κ' := HomSections.ext_app fun _ f y ↦
  hφ f (congrArg (fun χ : HomSections H₀ G T ↦ χ.app f y) h)

lemma IsMonoSections.precomp {φ : HomSections H G T} (hφ : IsMonoSections φ) (w : H₀ ⟶ H) [Mono w.hom.hom] : IsMonoSections (precompSections w φ) :=
  fun _ f _ _ hxy ↦ (cancel_mono w.hom.hom).mp (hφ f hxy)

lemma imageSections_precomp_iso (φ : HomSections H G T) (e : H₀ ≅ H) : imageSections (precompSections e.hom φ) = imageSections φ :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    rw [mem_imageSections, mem_imageSections]
    have h1 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ e.hom.hom.hom, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ e.inv.hom.hom, ?_⟩
      rw [precompSections_app, Category.assoc, h1, Category.comp_id]

end Comp

section Diagonalizable

variable {M M' : Type u} [CommGroup M] [CommGroup M']

/-- Two homomorphisms of the groups of characters are equal if they define the same homomorphism over a nonempty scheme. -/
lemma eq_of_constSections_diagonalizable [Nonempty T.left] {v v' : M' →* M} (h : constSections (Grp.ofHom (diagonalizableMap S v)) T =
    constSections (Grp.ofHom (diagonalizableMap S v')) T) : v = v' := by
  refine diagonalizableMap_injective (S := T.left) (yoneda.map_injective (NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)))
  refine (diagonalizableGroupPoints X.unop).injective ?_
  change diagonalizableGroupPoints X.unop ((show X.unop ⟶ diagonalizableGroup T.left M from x) ≫ diagonalizableMap T.left v) =
    diagonalizableGroupPoints X.unop ((show X.unop ⟶ diagonalizableGroup T.left M from x) ≫ diagonalizableMap T.left v')
  rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap]
  let χ := diagonalizableGroupPoints X.unop x
  let Z : Over S := (Over.map T.hom).obj X.unop
  let z : Z ⟶ diagonalizableGroup S M := (diagonalizableGroupPoints Z).symm χ
  have h1 := congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup S M)) (Grp.mk (diagonalizableGroup S M')) T ↦
    diagonalizableGroupPoints Z (κ.app (mapHom X.unop) z)) h
  have h2 (v : M' →* M) : diagonalizableGroupPoints Z ((constSections (Grp.ofHom (diagonalizableMap S v)) T).app (mapHom X.unop) z) = χ.comp v := by
    refine (diagonalizableGroupPoints_diagonalizableMap v z).trans ?_
    rw [MulEquiv.apply_symm_apply]
  exact (h2 v).symm.trans (h1.trans (h2 v'))

/-- A homomorphism `D(M) ⟶ D(M')` over `T`, with `M'` finitely generated, is of the form `D(v)` near every point of `T`. -/
theorem exists_opens_eq_diagonalizable [Group.FG M'] (θ : HomSections (Grp.mk (diagonalizableGroup S M)) (Grp.mk (diagonalizableGroup S M')) T)
    (t : T.left) : ∃ (W : T.left.Opens) (v : M' →* M), t ∈ W ∧
      θ.res (openIncl W) = constSections (Grp.ofHom (diagonalizableMap S v)) (Over.mk (W.ι ≫ T.hom)) := by
  obtain ⟨ψ, hψ⟩ := (bijective_sectionsOfLocallyConstant (H := Grp.mk (diagonalizableGroup S M)) (G := Grp.mk (diagonalizableGroup S M'))
    (baseChangeDiagonalizableGroupIso T.hom) (baseChangeDiagonalizableGroupIso T.hom) (𝟙 T)).2 θ
  obtain ⟨s, hs⟩ := (Group.fg_iff (G := M')).mp inferInstance
  obtain ⟨hs, hfin⟩ := hs
  let v : M' →* M := (Pi.evalMonoidHom (fun _ : T.left ↦ M) t).comp (LocallyConstant.coeFnMonoidHom.comp ψ)
  have hv (n : M') : v n = ψ n t := rfl
  have hW : IsOpen {z : T.left | ∀ n ∈ s, ψ n z = ψ n t} := by
    have e : {z : T.left | ∀ n ∈ s, ψ n z = ψ n t} = ⋂ n ∈ s, (ψ n) ⁻¹' {ψ n t} := by
      ext z
      simp
    rw [e]
    exact hfin.isOpen_biInter fun n _ ↦ (ψ n).isLocallyConstant.isOpen_fiber _
  let W : T.left.Opens := ⟨_, hW⟩
  have hWv (z : T.left) (hz : z ∈ W) (n : M') : ψ n z = v n := by
    have h1 : (Pi.evalMonoidHom (fun _ : T.left ↦ M) z).comp (LocallyConstant.coeFnMonoidHom.comp ψ) = v :=
      MonoidHom.eq_of_eqOn_dense hs fun n hn ↦ hz n hn
    exact DFunLike.congr_fun h1 n
  refine ⟨W, v, fun n _ ↦ rfl, HomSections.ext_app fun Z f x ↦ (diagonalizableGroupPoints Z).injective ?_⟩
  refine Eq.trans ?_ (diagonalizableGroupPoints_diagonalizableMap v x).symm
  rw [← hψ, HomSections.res_app]
  have h1 := pointCharEquiv_baseChange (M := M') ((f ≫ openIncl W) ≫ 𝟙 T)
    ((sectionsOfLocallyConstant (H := Grp.mk (diagonalizableGroup S M)) (G := Grp.mk (diagonalizableGroup S M')) (baseChangeDiagonalizableGroupIso T.hom)
      (baseChangeDiagonalizableGroupIso T.hom) (𝟙 T) ψ).app (f ≫ openIncl W) x)
  refine h1.symm.trans ?_
  refine (MulEquiv.apply_symm_apply _ _).trans (MonoidHom.ext fun n ↦ ?_)
  rw [charApp_equiv]
  have h2 := pointCharEquiv_baseChange (M := M) ((f ≫ openIncl W) ≫ 𝟙 T) x
  have h3 : Scheme.pullbackLocallyConstant (f ≫ openIncl W).left (ψ n) = LocallyConstant.const Z.left (v n) := LocallyConstant.ext fun z ↦ by
    have hz : (f ≫ openIncl W).left z ∈ W := by
      change (f.left ≫ W.ι) z ∈ W
      rw [Scheme.Hom.comp_apply]
      exact (f.left z).2
    exact hWv _ hz n
  refine (congrArg (fun l ↦ Scheme.evalUnit l (pointCharEquiv (H := Grp.mk (diagonalizableGroup S M)) (baseChangeDiagonalizableGroupIso T.hom)
    ((f ≫ openIncl W) ≫ 𝟙 T) x)) h3).trans ?_
  rw [Scheme.evalUnit_const]
  exact congr($h2 (v n))

/-- Two homomorphisms between groups of multiplicative type and of finite type which agree at a field-valued point agree near this point. -/
theorem exists_opens_res_eq_of_isMultiplicativeType (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (hH₁ : IsMultiplicativeType H₁)
    [LocallyOfFiniteType H₁.X.hom] (φ ψ : HomSections H H₁ T) {k : Type u} [Field k] (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) (t : T.left)
    (ht : c.left (closedPoint k) = t) (h : φ.res c = ψ.res c) : ∃ W : T.left.Opens, t ∈ W ∧ φ.res (openIncl W) = ψ.res (openIncl W) := by
  have h1 := res_residuePoint_eq_of_field q c t ht h
  have i1 : LocallyOfFiniteType ((GroupScheme.baseChange T.hom).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom T.hom))
  have hm₁ := hH₁.baseChange T.hom
  have i2 : LocallyOfFiniteType ((GroupScheme.baseChange T.hom).obj H₁).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H₁.X.hom T.hom))
  have i3 := hm₁.locallyOfFinitePresentation
  have i4 := hm₁.isAffineHom
  have i5 := hm₁.isCommMonObj
  have hc : CentralOver (homOfSectionsOver φ) (fibreOver t) := fun Z _ x g ↦ mul_comm _ _
  have e1 := (agreeOver_homOfSectionsOver φ ψ (fibreOver t)).mpr h1
  obtain ⟨W, hW, hWa⟩ := exists_opens_agreeOver_of_finitePresentation (hH.baseChange T.hom) t e1 hc
  exact ⟨W, hW, (agreeOver_homOfSectionsOver φ ψ (Over.mk W.ι)).mp hWa⟩

end Diagonalizable

section Field

variable {M : Type u} [CommGroup M] [Group.FG M]

/-- Let `S`-schemes `T'` and `V` over `T` have points with the same image in `T`. There is a field-valued point of both. -/
lemma exists_common_point {V : Over S} (a : T' ⟶ T) (f : V ⟶ T) (t' : T'.left) (v : V.left) (h : a.left t' = f.left v) :
    ∃ (k : Type u) (_ : Field k) (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T') (d : Over.mk q ⟶ V), c ≫ a = d ≫ f ∧
      c.left (closedPoint k) = t' ∧ d.left (closedPoint k) = v := by
  obtain ⟨p, hp₁, hp₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := a.left) (g := f.left) t' v h
  let P := pullback a.left f.left
  let k : Type u := P.residueField p
  let c₀ : Spec (.of k) ⟶ T'.left := P.fromSpecResidueField p ≫ pullback.fst a.left f.left
  let d₀ : Spec (.of k) ⟶ V.left := P.fromSpecResidueField p ≫ pullback.snd a.left f.left
  have hcd : c₀ ≫ a.left = d₀ ≫ f.left := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  refine ⟨k, inferInstance, c₀ ≫ T'.hom, Over.homMk c₀ rfl, Over.homMk d₀ ?_, Over.OverMorphism.ext hcd, ?_, ?_⟩
  · change d₀ ≫ V.hom = c₀ ≫ T'.hom
    rw [← Over.w f, ← Over.w a, ← Category.assoc, ← hcd, Category.assoc]
  · change (P.fromSpecResidueField p ≫ pullback.fst a.left f.left) (closedPoint k) = t'
    rw [Scheme.Hom.comp_apply, P.fromSpecResidueField_apply, hp₁]
  · change (P.fromSpecResidueField p ≫ pullback.snd a.left f.left) (closedPoint k) = v
    rw [Scheme.Hom.comp_apply, P.fromSpecResidueField_apply, hp₂]

omit [Group.FG M] in
/-- Over the spectrum of a field, a homomorphism `D(M) ⟶ D(M')` is of the form `D(v)`. -/
lemma exists_eq_diagonalizable_of_field {M' : Type u} [CommGroup M'] [Group.FG M'] {k : Type u} [Field k] (q : Spec (.of k) ⟶ S)
    (θ : HomSections (Grp.mk (diagonalizableGroup S M)) (Grp.mk (diagonalizableGroup S M')) (Over.mk q)) :
    ∃ v : M' →* M, θ = constSections (Grp.ofHom (diagonalizableMap S v)) (Over.mk q) := by
  obtain ⟨W, v, hW, hv⟩ := exists_opens_eq_diagonalizable θ (closedPoint k)
  refine ⟨v, HomSections.ext_opens fun t ↦ ⟨W, ?_, hv⟩⟩
  rwa [Subsingleton.elim (α := PrimeSpectrum k) t (closedPoint k)]

/-- Let `K` be a subgroup of multiplicative type of `G_T`, which is the image of a monomorphism `φ₀ : H ⟶ G` over a field-valued point `c` of `T`,
where `H` is isomorphic to `D(M)`. Then over an étale neighbourhood `V` of the point, `K` is the image of a monomorphism `φ : H ⟶ G`, and `φ` and
`φ₀` agree at a field-valued point of `V` over the given one. -/
theorem IsMultSubgroup.exists_etale_of_field (hH : IsSplitBy H M) {K : SubgroupSections G T} (hK : IsMultSubgroup K) {k : Type u} [Field k]
    (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) {φ₀ : HomSections H G (Over.mk q)} (hφ₀ : IsMonoSections φ₀) (h₀ : K.res c = imageSections φ₀) :
    ∃ (V : Over S) (f : V ⟶ T) (φ : HomSections H G V) (k' : Type u) (_ : Field k') (q' : Spec (.of k') ⟶ S) (c' : Over.mk q' ⟶ V)
      (j : Over.mk q' ⟶ Over.mk q), Etale f.left ∧ c' ≫ f = j ≫ c ∧ IsMonoSections φ ∧ K.res f = imageSections φ ∧ φ.res c' = φ₀.res j := by
  obtain ⟨eH⟩ := hH
  obtain ⟨V, f, v, M', _, _, φ', hf, hv, hφ', hK'⟩ := hK.exists_etale (c.left (closedPoint k))
  obtain ⟨k', _, q', j, c', hjc, hj, hc'⟩ := exists_common_point c f (closedPoint k) v hv.symm
  -- the two homomorphisms over the new field differ by an automorphism of the source
  have himg : imageSections (φ₀.res j) = imageSections (φ'.res c') := by
    rw [← res_imageSections, ← h₀, ← SubgroupSections.res_comp, hjc, SubgroupSections.res_comp, hK', res_imageSections]
  have hm₀ := hφ₀.res j
  have hm' := hφ'.res c'
  obtain ⟨θ, hθ⟩ := exists_factor_sections hm' (φ₀.res j) fun Z g y ↦ by
    rw [← himg]
    exact ⟨y, rfl⟩
  obtain ⟨θ', hθ'⟩ := exists_factor_sections hm₀ (φ'.res c') fun Z g y ↦ by
    rw [himg]
    exact ⟨y, rfl⟩
  have hi1 : eH.hom.hom.hom ≫ eH.inv.hom.hom = 𝟙 _ := congr(($(eH.hom_inv_id)).hom.hom)
  have hi2 : eH.inv.hom.hom ≫ eH.hom.hom.hom = 𝟙 _ := congr(($(eH.inv_hom_id)).hom.hom)
  obtain ⟨w, hw⟩ := exists_eq_diagonalizable_of_field q' (precompSections eH.inv θ)
  obtain ⟨w', hw'⟩ := exists_eq_diagonalizable_of_field q' (postcompSections eH.hom θ')
  have happ ⦃Z : Over S⦄ (g : Z ⟶ Over.mk q') (y : Z ⟶ H.X) : θ.app g y = (y ≫ eH.hom.hom.hom) ≫ diagonalizableMap S w := by
    have h1 := congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup S M)) (Grp.mk (diagonalizableGroup S M')) (Over.mk q') ↦
      κ.app g (y ≫ eH.hom.hom.hom)) hw
    dsimp only at h1
    rw [precompSections_app, Category.assoc, hi1, Category.comp_id] at h1
    exact h1
  have happ' ⦃Z : Over S⦄ (g : Z ⟶ Over.mk q') (y : Z ⟶ diagonalizableGroup S M') : θ'.app g y ≫ eH.hom.hom.hom = y ≫ diagonalizableMap S w' :=
    congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup S M')) (Grp.mk (diagonalizableGroup S M)) (Over.mk q') ↦ κ.app g y) hw'
  have h1 : compSections θ θ' = constSections (𝟙 _) (Over.mk q') := compSections_injective hm' (HomSections.ext_app fun Z g y ↦ by
    have e1 := congrArg (fun χ : HomSections H G (Over.mk q') ↦ χ.app g (θ'.app g y)) hθ
    have e2 := congrArg (fun χ : HomSections (Grp.mk (diagonalizableGroup S M')) G (Over.mk q') ↦ χ.app g y) hθ'
    refine e1.trans (e2.trans ?_)
    change _ = (φ'.res c').app g (y ≫ 𝟙 _)
    rw [Category.comp_id])
  have h2 : compSections θ' θ = constSections (𝟙 _) (Over.mk q') := compSections_injective hm₀ (HomSections.ext_app fun Z g y ↦ by
    have e1 := congrArg (fun χ : HomSections (Grp.mk (diagonalizableGroup S M')) G (Over.mk q') ↦ χ.app g (θ.app g y)) hθ'
    have e2 := congrArg (fun χ : HomSections H G (Over.mk q') ↦ χ.app g y) hθ
    refine e1.trans (e2.trans ?_)
    change _ = (φ₀.res j).app g (y ≫ 𝟙 _)
    rw [Category.comp_id])
  have hne : Nonempty (Over.mk q').left := ⟨closedPoint k'⟩
  have hww : w'.comp w = MonoidHom.id M' := eq_of_constSections_diagonalizable (S := S) (T := Over.mk q') (HomSections.ext_app fun Z g y ↦ by
    have e1 := congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup S M')) (Grp.mk (diagonalizableGroup S M')) (Over.mk q') ↦ κ.app g y) h1
    have e2 : θ.app g (θ'.app g y) = y := e1.trans (Category.comp_id y)
    rw [happ, happ'] at e2
    refine (diagonalizableGroupPoints Z).injective ?_
    have e3 := congrArg (diagonalizableGroupPoints Z) e2
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap] at e3
    refine (diagonalizableGroupPoints_diagonalizableMap _ y).trans (e3.trans (Eq.trans ?_ (diagonalizableGroupPoints_diagonalizableMap _ y).symm))
    rfl)
  have hww' : w.comp w' = MonoidHom.id M := eq_of_constSections_diagonalizable (S := S) (T := Over.mk q') (HomSections.ext_app fun Z g y ↦ by
    have e1 := congrArg (fun κ : HomSections H H (Over.mk q') ↦ κ.app g (y ≫ eH.inv.hom.hom)) h2
    have e2 : θ'.app g (θ.app g (y ≫ eH.inv.hom.hom)) = y ≫ eH.inv.hom.hom := by
      refine e1.trans ?_
      change (y ≫ eH.inv.hom.hom) ≫ 𝟙 H.X = _
      rw [Category.comp_id]
    have e3 := congrArg (· ≫ eH.hom.hom.hom) e2
    dsimp only at e3
    rw [happ', happ, Category.assoc y, hi2, Category.comp_id] at e3
    refine (diagonalizableGroupPoints Z).injective ?_
    have e4 := congrArg (diagonalizableGroupPoints Z) e3
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap] at e4
    refine (diagonalizableGroupPoints_diagonalizableMap _ y).trans (e4.trans (Eq.trans ?_ (diagonalizableGroupPoints_diagonalizableMap _ y).symm))
    rfl)
  -- the isomorphism `H ≅ D(M')`
  have hD : diagonalizableMap S w ≫ diagonalizableMap S w' = 𝟙 (diagonalizableGroup S M) := by
    refine yoneda.map_injective (NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (diagonalizableGroupPoints X.unop).injective ?_))
    change diagonalizableGroupPoints X.unop ((show X.unop ⟶ diagonalizableGroup S M from x) ≫ diagonalizableMap S w ≫ diagonalizableMap S w') =
      diagonalizableGroupPoints X.unop ((show X.unop ⟶ diagonalizableGroup S M from x) ≫ 𝟙 _)
    rw [← Category.assoc, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc, hww',
      MonoidHom.comp_id, Category.comp_id]
  have hD' : diagonalizableMap S w' ≫ diagonalizableMap S w = 𝟙 (diagonalizableGroup S M') := by
    refine yoneda.map_injective (NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (diagonalizableGroupPoints X.unop).injective ?_))
    change diagonalizableGroupPoints X.unop ((show X.unop ⟶ diagonalizableGroup S M' from x) ≫ diagonalizableMap S w' ≫ diagonalizableMap S w) =
      diagonalizableGroupPoints X.unop ((show X.unop ⟶ diagonalizableGroup S M' from x) ≫ 𝟙 _)
    rw [← Category.assoc, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc, hww,
      MonoidHom.comp_id, Category.comp_id]
  let β : Grp.mk (diagonalizableGroup S M) ≅ Grp.mk (diagonalizableGroup S M') :=
    ⟨Grp.ofHom (diagonalizableMap S w), Grp.ofHom (diagonalizableMap S w'), Grp.hom_ext _ _ hD, Grp.hom_ext _ _ hD'⟩
  let e : H ≅ Grp.mk (diagonalizableGroup S M') := eH ≪≫ β
  have hme : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
  refine ⟨V, f, precompSections e.hom φ', k', inferInstance, q', c', j, hf, hjc.symm, hφ'.precomp e.hom, ?_, ?_⟩
  · rw [imageSections_precomp_iso, hK']
  · refine HomSections.ext_app fun Z g y ↦ ?_
    have e1 := congrArg (fun χ : HomSections H G (Over.mk q') ↦ χ.app g y) hθ
    refine Eq.trans ?_ e1
    change (φ'.res c').app g (y ≫ eH.hom.hom.hom ≫ diagonalizableMap S w) = (φ'.res c').app g (θ.app g y)
    rw [happ, Category.assoc]

end Field

end SGA.SGA3.ExposeXI
