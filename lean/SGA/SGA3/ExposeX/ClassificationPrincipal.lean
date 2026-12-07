/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import SGA.SGA3.ExposeX.PrincipalCoverings

/-!
# SGA 3, Exposé X, 1.1: groups which are diagonalizable over a given principal covering

Let `P ⟶ S` be a morphism with a principal action of a group `Δ`, and with sections locally for the fpqc topology.

* `charModule act`: the functor which sends a group scheme `H` over `S` to the group of its characters over `P`, with the action of
  `Δ`.
* `homOfEquivariant`: the homomorphisms `H ⟶ G` over `S` are the homomorphisms over `P` which are invariant under `Δ`.
* 1.1: `isEquivalence_charModule`: if `P` is connected, the groups over `S` which are diagonalizable over `P` are anti-equivalent to
  the commutative groups with an action of `Δ`.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {H G K : Grp (Over S)}

section OfHom

/-- A homomorphism over `S`, as a homomorphism over `T`. -/
noncomputable def sectionOf (T : Over S) (u : H ⟶ G) : HomSections H G T :=
  HomSections.mk' (fun _ _ x ↦ x ≫ u.hom.hom) (fun _ _ _ _ ↦ MonObj.mul_comp _ _ _) fun _ _ _ _ _ ↦ Category.assoc _ _ _

lemma sectionOf_app (T : Over S) (u : H ⟶ G) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) :
    (sectionOf T u).app f x = x ≫ u.hom.hom := rfl

lemma res_sectionOf {T T₀ : Over S} (g : T₀ ⟶ T) (u : H ⟶ G) : (sectionOf T u).res g = sectionOf T₀ u := rfl

lemma sectionOf_homOfSections (φ : HomSections H G (𝟙_ (Over S))) : sectionOf (𝟙_ (Over S)) (homOfSections φ) = φ :=
  HomSections.ext_app fun Z f x ↦ by
    rw [sectionOf_app, comp_homOfSections]
    congr 1
    exact toUnit_unique _ _

lemma sectionOf_unit_injective : Function.Injective (sectionOf (H := H) (G := G) (𝟙_ (Over S))) := fun u v h ↦ by
  refine Grp.hom_ext _ _ ?_
  have h1 := congrArg (fun φ : HomSections H G (𝟙_ (Over S)) ↦ φ.app (toUnit H.X) (𝟙 H.X)) h
  have hid (w : H ⟶ G) : (sectionOf (𝟙_ (Over S)) w).app (toUnit H.X) (𝟙 H.X) = w.hom.hom := Category.id_comp w.hom.hom
  exact (hid u).symm.trans (h1.trans (hid v))

lemma HomSections.res_res {T T₀ T₁ : Over S} (g : T₀ ⟶ T) (g' : T₁ ⟶ T₀) (φ : HomSections H G T) :
    (φ.res g).res g' = φ.res (g' ≫ g) :=
  HomSections.ext_app fun Z f x ↦ by
    rw [HomSections.res_app, HomSections.res_app, HomSections.res_app, Category.assoc]

end OfHom

section Covering

variable {P : Over S}

/-- A morphism with sections locally for the fpqc topology is a covering for that topology. -/
lemma HasLocalSections.generate_mem (hP : HasLocalSections P) :
    Sieve.generate (Presieve.singleton (toUnit P)) ∈ SGA.SGA1.ExposeXI.fpqc S (𝟙_ (Over S)) := by
  choose U B f σ hs h1 h2 h3 hσ using hP
  rw [GrothendieckTopology.mem_over_iff]
  let 𝒰 : (𝟙_ (Over S)).left.OpenCover := Scheme.openCoverOfIsOpenCover S U (top_unique fun s _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hs _⟩)
  refine SGA.SGA1.ExposeXI.mem_fpqcTopology_of_openCover _ 𝒰 B f (fun s ↦ ⟨⟨h2 s, h1 s⟩, h3 s⟩) fun (s : S) ↦ ?_
  rw [Sieve.overEquiv_iff]
  refine ⟨P, Over.homMk (σ s) ?_, toUnit P, Presieve.singleton_self _, toUnit_unique _ _⟩
  exact (hσ s).trans (Category.comp_id (f s ≫ (U s).ι)).symm

variable (hP : HasLocalSections P)
include hP

/-- Homomorphisms over `S` are determined by their restriction to a covering. -/
lemma sectionOf_injective : Function.Injective (sectionOf (H := H) (G := G) P) := fun u v h ↦ by
  refine sectionOf_unit_injective (HomSections.ext_of_sieve _ hP.generate_mem fun T f hf ↦ ?_)
  obtain ⟨Y, g, _, ⟨rfl⟩, rfl⟩ := hf
  have e : sectionOf T u = sectionOf T v := by rw [← res_sectionOf g u, ← res_sectionOf g v, h]
  exact e

/-- A homomorphism over a covering `P`, whose two restrictions to `P × P` are equal, comes from a homomorphism over `S`. -/
lemma exists_sectionOf_eq (φ : HomSections H G P) (hφ : φ.res (fst P P) = φ.res (snd P P)) :
    ∃ u : H ⟶ G, sectionOf P u = φ := by
  have hfac {T : Over S} (f : T ⟶ 𝟙_ (Over S)) (hf : Sieve.generate (Presieve.singleton (toUnit P)) f) : Nonempty (T ⟶ P) := by
    obtain ⟨Y, g, _, ⟨rfl⟩, rfl⟩ := hf
    exact ⟨g⟩
  have hind {T : Over S} (a b : T ⟶ P) : φ.res a = φ.res b := by
    have h1 := congrArg (HomSections.res (lift a b)) hφ
    rwa [HomSections.res_res, HomSections.res_res, lift_fst, lift_snd] at h1
  obtain ⟨ψ, hψ⟩ := HomSections.exists_glue (H := H) (G := G) _ hP.generate_mem (fun T f hf ↦ φ.res (hfac f hf).some)
    fun T T' f hf g ↦ by rw [HomSections.res_res]; exact hind _ _
  refine ⟨homOfSections ψ, ?_⟩
  have h1 := hψ (toUnit P) ⟨P, 𝟙 P, toUnit P, Presieve.singleton_self _, Category.id_comp _⟩
  rw [← res_sectionOf (toUnit P), sectionOf_homOfSections, h1, hind _ (𝟙 P)]
  exact HomSections.ext_app fun Z k x ↦ by rw [HomSections.res_app, Category.comp_id]

end Covering

section Invariant

variable {P : Over S} {Δ : Type w} [Group Δ] {act : Δ →* Aut P}

/-- The two restrictions to `P × P` of a homomorphism over `P` are equal if it is invariant under `Δ`. -/
lemma IsPrincipalAction.res_fst_eq_res_snd (hP : IsPrincipalAction act) (φ : HomSections H G P)
    (h : ∀ σ, φ.res (act σ).hom = φ) : φ.res (fst P P) = φ.res (snd P P) := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  rw [HomSections.res_app, HomSections.res_app]
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun z ↦ ?_
  let l := hP.diff (f ≫ fst P P) (f ≫ snd P P)
  let V : Z.left.Opens := ⟨l ⁻¹' {l z}, l.isLocallyConstant _⟩
  refine ⟨V, rfl, ?_⟩
  let Z' : Over S := Over.mk (V.ι ≫ Z.hom)
  let k : Z' ⟶ Z := Over.homMk V.ι
  have h1 : k ≫ f ≫ snd P P = k ≫ (f ≫ fst P P) ≫ (act (l z)).hom :=
    hP.comp_eq_of_diff (f ≫ fst P P) (f ≫ snd P P) k fun y ↦ y.2
  have h2 : k ≫ φ.app (f ≫ snd P P) x = k ≫ φ.app (f ≫ fst P P) x := by
    rw [← HomSections.app_comp, h1, ← HomSections.app_comp]
    have h3 := congrArg (fun ψ : HomSections H G P ↦ ψ.app (k ≫ f ≫ fst P P) (k ≫ x)) (h (l z))
    refine Eq.trans ?_ h3
    rw [HomSections.res_app, Category.assoc, Category.assoc]
    simp only [Category.assoc]
  exact congr(($h2).left).symm

/-- X.1.1: the homomorphisms `H ⟶ G` over `S` are the homomorphisms over `P` which are invariant under `Δ`. -/
theorem homOfEquivariant (hP : IsPrincipalAction act) (hloc : HasLocalSections P) (φ : HomSections H G P)
    (h : ∀ σ, φ.res (act σ).hom = φ) : ∃! u : H ⟶ G, sectionOf P u = φ := by
  obtain ⟨u, hu⟩ := exists_sectionOf_eq hloc φ (hP.res_fst_eq_res_snd φ h)
  exact ⟨u, hu, fun v hv ↦ sectionOf_injective hloc (hv.trans hu.symm)⟩

end Invariant

section Functor

variable {P : Over S} {Δ : Type w} [Group Δ] (act : Δ →* Aut P)

/-- The action of `σ ∈ Δ` on the characters of `H` over `P`. -/
noncomputable def charAct (H : Grp (Over S)) (σ : Δ) : Chars H P →* Chars H P := Chars.res (act σ⁻¹).hom

lemma charAct_mul (σ τ : Δ) (χ : Chars H P) : charAct act H (σ * τ) χ = charAct act H σ (charAct act H τ χ) := by
  rw [charAct, charAct, charAct, Chars.res_res, mul_inv_rev, act_mul_hom]

lemma charAct_one (χ : Chars H P) : charAct act H 1 χ = χ := by
  rw [charAct, inv_one, act_one_hom, Chars.res_id]

lemma charAct_charsMap (u : H ⟶ G) (σ : Δ) (χ : Chars G P) :
    charAct act H σ (charsMap (sectionOf P u) χ) = charsMap (sectionOf P u) (charAct act G σ χ) := rfl

/-- The group of characters of `H` over `P`, in the universe of `S`. -/
abbrev SmallChars (H : Grp (Over S)) (P : Over S) : Type u := Shrink.{u} (Chars H P)

/-- A homomorphism between groups of characters, in the universe of `S`. -/
noncomputable def smallHom {H G : Grp (Over S)} (f : Chars G P →* Chars H P) : SmallChars G P →* SmallChars H P :=
  ((Shrink.mulEquiv (α := Chars H P)).symm.toMonoidHom.comp f).comp (Shrink.mulEquiv (α := Chars G P)).toMonoidHom

lemma mulEquiv_smallHom (f : Chars G P →* Chars H P) (x : SmallChars G P) :
    Shrink.mulEquiv (smallHom f x) = f (Shrink.mulEquiv x) := MulEquiv.apply_symm_apply (Shrink.mulEquiv (α := Chars H P)) _

lemma smallHom_comp {K : Grp (Over S)} (f : Chars G P →* Chars H P) (g : Chars H P →* Chars K P) :
    (smallHom g).comp (smallHom f) = smallHom (g.comp f) :=
  MonoidHom.ext fun x ↦ (Shrink.mulEquiv (α := Chars K P)).injective (by
    rw [MonoidHom.comp_apply, mulEquiv_smallHom, mulEquiv_smallHom, mulEquiv_smallHom, MonoidHom.comp_apply])

lemma smallHom_id : smallHom (MonoidHom.id (Chars H P)) = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ (Shrink.mulEquiv (α := Chars H P)).injective (mulEquiv_smallHom _ x)

lemma smallHom_injective : Function.Injective (smallHom (H := H) (G := G) (P := P)) := fun f f' h ↦ by
  refine MonoidHom.ext fun χ ↦ ?_
  obtain ⟨x, rfl⟩ := (Shrink.mulEquiv (α := Chars G P)).surjective χ
  rw [← mulEquiv_smallHom, ← mulEquiv_smallHom, h]

lemma smallHom_surjective (f : SmallChars G P →* SmallChars H P) : ∃ f', smallHom f' = f :=
  ⟨((Shrink.mulEquiv (α := Chars H P)).toMonoidHom.comp f).comp (Shrink.mulEquiv (α := Chars G P)).symm.toMonoidHom,
    MonoidHom.ext fun x ↦ (Shrink.mulEquiv (α := Chars H P)).injective (by
      rw [mulEquiv_smallHom]
      exact congrArg (fun y ↦ Shrink.mulEquiv (f y)) (MulEquiv.symm_apply_apply (Shrink.mulEquiv (α := Chars G P)) x))⟩

/-- X.1.1: the group of characters of `H` over `P`, with the action of `Δ`. -/
noncomputable def charModuleObj (H : Grp (Over S)) : Action CommGrpCat.{u} Δ where
  V := CommGrpCat.of (SmallChars H P)
  ρ :=
    { toFun σ := CommGrpCat.ofHom (smallHom (charAct act H σ))
      map_one' := CommGrpCat.hom_ext (Eq.trans (congrArg smallHom (MonoidHom.ext (charAct_one act))) smallHom_id)
      map_mul' σ τ := CommGrpCat.hom_ext (Eq.trans (congrArg smallHom (MonoidHom.ext (charAct_mul act σ τ)))
        (smallHom_comp _ _).symm) }

/-- X.1.1: the functor which sends `H` to the group of its characters over `P`, with the action of `Δ`. -/
noncomputable def charModule : (Grp (Over S))ᵒᵖ ⥤ Action CommGrpCat.{u} Δ where
  obj H := charModuleObj act H.unop
  map {H G} u :=
    { hom := CommGrpCat.ofHom (smallHom (charsMap (sectionOf P u.unop)))
      comm σ := CommGrpCat.hom_ext (((smallHom_comp (charAct act H.unop σ) (charsMap (sectionOf P u.unop)))).trans
        (smallHom_comp (charsMap (sectionOf P u.unop)) (charAct act G.unop σ)).symm) }
  map_id H := by
    refine Action.Hom.ext (CommGrpCat.hom_ext (Eq.trans (congrArg smallHom ?_) smallHom_id))
    refine MonoidHom.ext fun χ ↦ Chars.ext_app fun Z f y ↦ ?_
    rw [charsMap_app, sectionOf_app]
    exact congrArg _ (Category.comp_id y)
  map_comp {H G K} u v := by
    refine Action.Hom.ext (CommGrpCat.hom_ext (Eq.trans (congrArg smallHom ?_) (smallHom_comp _ _).symm))
    refine MonoidHom.ext fun χ ↦ Chars.ext_app fun Z f y ↦ ?_
    rw [MonoidHom.comp_apply, charsMap_app, charsMap_app, charsMap_app, sectionOf_app, sectionOf_app, sectionOf_app]
    exact congrArg _ (Category.assoc _ _ _).symm

variable (P) in
/-- The group schemes over `S` which are diagonalizable over `P`. -/
abbrev splitOver : ObjectProperty (Grp (Over S)) := fun H ↦ IsDiagonalizable ((GroupScheme.baseChange P.hom).obj H)

/-- The functor of X.1.1, on the group schemes which are diagonalizable over `P`. -/
noncomputable abbrev splitCharModule : (splitOver P).FullSubcategoryᵒᵖ ⥤ Action CommGrpCat.{u} Δ :=
  (splitOver P).ι.op ⋙ charModule act

variable {act} (hP : IsPrincipalAction act) (hloc : HasLocalSections P) [ConnectedSpace P.left]

include hloc in
lemma faithful_splitCharModule : (splitCharModule act).Faithful where
  map_injective {H G} u v h := by
    refine Quiver.Hom.unop_inj ((splitOver P).hom_ext ?_)
    refine sectionOf_injective hloc ((bijective_charsMap G.unop.property H.unop.property).1 (smallHom_injective ?_))
    exact congrArg (fun k : (splitCharModule act).obj H ⟶ (splitCharModule act).obj G ↦ k.hom.hom) h

include hP hloc in
lemma full_splitCharModule : (splitCharModule act).Full where
  map_surjective {H G} k := by
    let k' : SmallChars H.unop.obj P →* SmallChars G.unop.obj P := k.hom.hom
    have hk (σ : Δ) : k'.comp (smallHom (charAct act H.unop.obj σ)) = (smallHom (charAct act G.unop.obj σ)).comp k' :=
      congrArg CommGrpCat.Hom.hom (k.comm σ)
    obtain ⟨ψ, hψ⟩ := smallHom_surjective k'
    obtain ⟨φ, hφ⟩ := (bijective_charsMap G.unop.property H.unop.property).2 ψ
    have hcomm (σ : Δ) (χ : Chars H.unop.obj P) : ψ (charAct act H.unop.obj σ χ) = charAct act G.unop.obj σ (ψ χ) := by
      have h1 := hk σ
      rw [← hψ, smallHom_comp, smallHom_comp] at h1
      exact DFunLike.congr_fun (smallHom_injective h1) χ
    have hinv (σ : Δ) : φ.res (act σ).hom = φ := by
      refine (bijective_charsMap G.unop.property H.unop.property).1 (MonoidHom.ext fun χ ↦ ?_)
      have e : χ = charAct act H.unop.obj σ⁻¹ (charAct act H.unop.obj σ χ) := by
        rw [← charAct_mul, inv_mul_cancel, charAct_one]
      have h1 : charsMap (φ.res (act σ).hom) (Chars.res (act σ).hom (charAct act H.unop.obj σ χ)) =
        Chars.res (act σ).hom (charsMap φ (charAct act H.unop.obj σ χ)) := rfl
      have h2 (K : Grp (Over S)) (c : Chars K P) : Chars.res (act σ).hom c = charAct act K σ⁻¹ c := by
        rw [charAct, inv_inv]
      rw [h2, h2, ← e, hφ, hcomm, ← charAct_mul, inv_mul_cancel, charAct_one] at h1
      rw [h1, hφ]
    obtain ⟨u, hu, -⟩ := homOfEquivariant hP hloc φ hinv
    refine ⟨((splitOver P).homMk u).op, Action.Hom.ext (CommGrpCat.hom_ext ?_)⟩
    refine Eq.trans ?_ hψ
    change smallHom (charsMap (sectionOf P u)) = smallHom ψ
    rw [hu, hφ]

include hP hloc in
lemma essSurj_splitCharModule : (splitCharModule act).EssSurj where
  mem_essImage A := by
    let _ : MulDistribMulAction Δ A.V :=
      { smul σ m := (A.ρ σ).hom m
        one_smul m := by
          change (A.ρ 1).hom m = m
          rw [map_one]
          rfl
        mul_smul σ τ m := by
          change (A.ρ (σ * τ)).hom m = (A.ρ σ).hom ((A.ρ τ).hom m)
          rw [map_mul]
          rfl
        smul_mul σ m m' := map_mul (A.ρ σ).hom m m'
        smul_one σ := map_one (A.ρ σ).hom }
    obtain ⟨H, e, -, he⟩ := exists_grp_of_module hP A.V hloc
    let ε : SmallChars H P ≃* A.V := Shrink.mulEquiv.trans (charEquiv e (𝟙 P)).symm
    refine ⟨op ⟨H, A.V, inferInstance, ⟨e⟩⟩, ⟨Action.mkIso (MulEquiv.toCommGrpIso ε) fun σ ↦ ?_⟩⟩
    have h1 (y : SmallChars H P) : charEquiv e (𝟙 P) (ε y) = Shrink.mulEquiv y := MulEquiv.apply_symm_apply _ _
    have hε (x : SmallChars H P) : ε (smallHom (charAct act H σ) x) = σ • ε x := by
      refine (charEquiv e (𝟙 P)).injective ?_
      rw [h1, mulEquiv_smallHom, charEquiv_apply, ← he, ← charEquiv_apply, h1]
      rfl
    exact CommGrpCat.hom_ext (MonoidHom.ext hε)

include hP hloc in
/-- X.1.1: let `P ⟶ S` be a morphism with a principal action of a group `Δ`, with sections locally for the fpqc topology, and `P`
connected. The group schemes over `S` which are diagonalizable over `P` are anti-equivalent to the commutative groups with an
action of `Δ`; to `H` corresponds the group of characters of `H` over `P`. (SGA: `S` connected, `Δ` finite, so that `P` is a principal
covering. Neither is needed.) -/
theorem isEquivalence_splitCharModule : (splitCharModule act).IsEquivalence where
  faithful := faithful_splitCharModule hloc
  full := full_splitCharModule hP hloc
  essSurj := essSurj_splitCharModule hP hloc

end Functor

end SGA.SGA3.ExposeX
