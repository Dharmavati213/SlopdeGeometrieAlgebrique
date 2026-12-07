/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.UniverseChange.Spec
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Copies of a scheme in another universe

Let `Y` be a locally ringed space. A `UniverseModel Y` is a topological space homeomorphic to `Y`,
in some other universe, with a presheaf of rings isomorphic to the one of `Y`. It is again a locally
ringed space (`UniverseModel.toLocallyRingedSpace`), and a scheme if `Y` is one
(`UniverseModel.toScheme`).

* `Scheme.up Y : Scheme.{max u v}`, for `Y : Scheme.{u}`: the copy of `Y` in a larger universe; it
  is a fully faithful functor (`Scheme.upFunctor`);
* `Scheme.exists_universeIso_of_small`: if the points and the sections of `Y` are small, then `Y`
  has a copy in the smaller universe.
-/

open CategoryTheory TopologicalSpace Opposite

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

/-- A copy of the locally ringed space `Y` in another universe, as a space with a presheaf. -/
structure UniverseModel (Y : LocallyRingedSpace.{v}) where
  /-- The space. -/
  carrier : TopCat.{u}
  /-- The presheaf. -/
  presheaf : carrier.Presheaf CommRingCat.{u}
  /-- The homeomorphism. -/
  homeo : carrier ≃ₜ Y
  /-- The isomorphisms of rings of sections. -/
  sections (U : Opens Y) : Y.presheaf.obj (op U) ≃+*
    presheaf.obj (op (Opens.comap (homeo : C(carrier, Y)) U))
  sections_res (U V : Opens Y) (h : V ≤ U) (s : Y.presheaf.obj (op U)) :
    sections V (Y.res h s) = presheaf.map (homOfLE (show Opens.comap (homeo : C(carrier, Y)) V ≤
      Opens.comap (homeo : C(carrier, Y)) U from fun _ hx ↦ h hx)).op (sections U s)

namespace UniverseModel

variable {Y : LocallyRingedSpace.{v}} (M : UniverseModel.{u} Y)

/-- The restriction maps. -/
abbrev res {U V : Opens M.carrier} (h : V ≤ U) :
    M.presheaf.obj (op U) →+* M.presheaf.obj (op V) :=
  (M.presheaf.map (homOfLE h).op).hom

lemma res_res {U V W : Opens M.carrier} (h : V ≤ U) (h' : W ≤ V) (s : M.presheaf.obj (op U)) :
    M.res h' (M.res h s) = M.res (h'.trans h) s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma res_self {U : Opens M.carrier} (s : M.presheaf.obj (op U)) : M.res le_rfl s = s := by
  simp [res]

/-- The open subset of `Y` corresponding to an open subset of the model. -/
abbrev image (W : Opens M.carrier) : Opens Y := Opens.comap (M.homeo.symm : C(Y, M.carrier)) W

lemma comap_image_le (W : Opens M.carrier) :
    Opens.comap (M.homeo : C(M.carrier, Y)) (M.image W) ≤ W := fun x hx ↦ by
  have : M.homeo.symm (M.homeo x) ∈ W := hx
  simpa using this

lemma le_comap_image (W : Opens M.carrier) :
    W ≤ Opens.comap (M.homeo : C(M.carrier, Y)) (M.image W) := fun x hx ↦ by
  change M.homeo.symm (M.homeo x) ∈ W
  simpa using hx

/-- The isomorphisms of rings of sections, indexed by the open subsets of the model. -/
def sectionsImage (W : Opens M.carrier) :
    M.presheaf.obj (op W) ≃+* Y.presheaf.obj (op (M.image W)) where
  __ := ((M.sections (M.image W)).symm : _ →+* _).comp (M.res (M.comap_image_le W))
  invFun := (M.res (M.le_comap_image W)).comp (M.sections (M.image W) : _ →+* _)
  left_inv s := by
    change M.res _ (M.sections _ ((M.sections _).symm (M.res _ s))) = s
    rw [RingEquiv.apply_symm_apply]
    exact (M.res_res _ _ _).trans (M.res_self s)
  right_inv s := by
    change (M.sections _).symm (M.res _ (M.res _ (M.sections _ s))) = s
    rw [RingEquiv.symm_apply_eq]
    exact (M.res_res _ _ _).trans (M.res_self _)

lemma sectionsImage_res {U V : Opens M.carrier} (h : V ≤ U) (s : M.presheaf.obj (op U)) :
    M.sectionsImage V (M.res h s) =
      Y.res (show M.image V ≤ M.image U from fun _ hx ↦ h hx) (M.sectionsImage U s) := by
  change (M.sections _).symm (M.res _ (M.res h s)) = Y.res _ ((M.sections _).symm (M.res _ s))
  rw [RingEquiv.symm_apply_eq, M.sections_res, RingEquiv.apply_symm_apply]
  exact (M.res_res _ _ _).trans (M.res_res _ _ _).symm

lemma isUnit_sectionsImage_iff {U : Opens M.carrier} (s : M.presheaf.obj (op U)) :
    IsUnit (M.sectionsImage U s) ↔ IsUnit s :=
  MulEquiv.isUnit_map (M.sectionsImage U)

/-- The presheaf of a model is a sheaf. -/
theorem isSheaf : M.presheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommRingCat)]
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U sf hsf ↦ ?_
  let tf (i : ι) : Y.presheaf.obj (op (M.image (U i))) := M.sectionsImage (U i) (sf i)
  have htf (i j : ι) : Y.res (U := M.image (U i)) (V := M.image (U i) ⊓ M.image (U j)) inf_le_left
      (tf i) = Y.res inf_le_right (tf j) := by
    have h : M.res (inf_le_left : U i ⊓ U j ≤ U i) (sf i) = M.res inf_le_right (sf j) := hsf i j
    have := congrArg (M.sectionsImage (U i ⊓ U j)) h
    rwa [M.sectionsImage_res, M.sectionsImage_res] at this
  obtain ⟨t, ht, htu⟩ := Y.sheaf.existsUnique_gluing' (fun i ↦ M.image (U i)) (M.image (iSup U))
    (fun i ↦ homOfLE fun _ hx ↦ le_iSup U i hx) (fun y hy ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
      exact Opens.mem_iSup.mpr ⟨i, hi⟩) tf htf
  refine ⟨(M.sectionsImage (iSup U)).symm t, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · change M.res (le_iSup U i) _ = _
    apply (M.sectionsImage (U i)).injective
    rw [M.sectionsImage_res, RingEquiv.apply_symm_apply]
    exact ht i
  · change _ = (M.sectionsImage (iSup U)).symm t
    rw [RingEquiv.eq_symm_apply]
    refine htu _ fun i ↦ ?_
    have : M.res (le_iSup U i) s = sf i := hs i
    change Y.res _ (M.sectionsImage (iSup U) s) = M.sectionsImage (U i) (sf i)
    rw [← this, M.sectionsImage_res]

/-- The sheafed space of a model. -/
@[simps toPresheafedSpace]
def toSheafedSpace : SheafedSpace CommRingCat.{u} where
  carrier := M.carrier
  presheaf := M.presheaf
  IsSheaf := M.isSheaf

/-- A germ of the model is a unit if the corresponding germ on `Y` is. -/
lemma isUnit_germ_of_isUnit {U : Opens M.carrier} {x : M.carrier} (hx : x ∈ U)
    (s : M.presheaf.obj (op U)) (hx' : M.homeo x ∈ M.image U)
    (h : IsUnit (Y.presheaf.germ (M.image U) (M.homeo x) hx' (M.sectionsImage U s))) :
    IsUnit (M.presheaf.germ U x hx s) := by
  obtain ⟨V, hV, hxV, hs⟩ := (Y.isUnit_germ_iff_exists hx' _).mp h
  let W : Opens M.carrier := Opens.comap (M.homeo : C(M.carrier, Y)) V
  have hW : W ≤ U := fun y hy ↦ M.comap_image_le U (hV hy)
  have hWV : M.image W ≤ V := fun y hy ↦ by
    have : M.homeo (M.homeo.symm y) ∈ V := hy
    simpa using this
  have : IsUnit (M.res hW s) := by
    rw [← M.isUnit_sectionsImage_iff, M.sectionsImage_res]
    have := hs.map (Y.res hWV)
    rwa [Y.res_res] at this
  rw [← M.presheaf.germ_res_apply (homOfLE hW) x hxV]
  exact this.map _

lemma mem_image {U : Opens M.carrier} {x : M.carrier} (h : x ∈ U) : M.homeo x ∈ M.image U := by
  change M.homeo.symm (M.homeo x) ∈ U
  simpa using h

lemma isLocalRing_stalk (x : M.carrier) : IsLocalRing (M.presheaf.stalk x) := by
  have : Nontrivial (M.presheaf.stalk x) := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have h' : M.presheaf.germ ⊤ x (Opens.mem_top x) 0 =
        M.presheaf.germ ⊤ x (Opens.mem_top x) 1 := by
      rw [map_zero, map_one]; exact h
    obtain ⟨W, hxW, i, j, e⟩ :=
      M.presheaf.germ_eq x (Opens.mem_top x) (Opens.mem_top x) _ _ h'
    have e' := congrArg (M.sectionsImage W) e
    rw [map_zero, map_one, map_zero, map_one] at e'
    have := congrArg (Y.presheaf.germ (M.image W) (M.homeo x) (M.mem_image hxW)) e'
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq a
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self
    (Y.presheaf.germ (M.image U) (M.homeo x) (M.mem_image hU) (M.sectionsImage U s)) with h | h
  · exact .inl (M.isUnit_germ_of_isUnit hU s (M.mem_image hU) h)
  · right
    have h' : IsUnit (Y.presheaf.germ (M.image U) (M.homeo x) (M.mem_image hU)
        (M.sectionsImage U (1 - s))) := by
      rw [map_sub, map_one, map_sub, map_one]
      exact h
    have := M.isUnit_germ_of_isUnit hU (1 - s) (M.mem_image hU) h'
    rw [map_sub, map_one] at this
    exact this

/-- The locally ringed space of a model. -/
def toLocallyRingedSpace : LocallyRingedSpace.{u} where
  toSheafedSpace := M.toSheafedSpace
  isLocalRing := M.isLocalRing_stalk

/-- A model is isomorphic to the locally ringed space it models. -/
def universeIso : UniverseIso M.toLocallyRingedSpace Y :=
  .ofHomeo M.homeo M.sections fun U V h s ↦ M.sections_res U V h s

end UniverseModel

/-- An isomorphism across universes restricts to open subsets. -/
def UniverseIso.restrict {X : LocallyRingedSpace.{u}} {Y : LocallyRingedSpace.{v}}
    (e : UniverseIso X Y) (U : Opens Y) (W : Opens X) (h : ∀ x, x ∈ W ↔ e.hom.base x ∈ U) :
    UniverseIso (X.restrict W.isOpenEmbedding) (Y.restrict U.isOpenEmbedding) :=
  .ofHomeo (e.homeo.subtype (p := (· ∈ W)) (q := (· ∈ U)) h)
    (fun O ↦ e.sections (U.isOpenEmbedding.functor.obj O) (W.isOpenEmbedding.functor.obj _) (by
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩
      · rintro ⟨z, hz, hzx⟩
        have hx : x ∈ W := (h x).mpr (hzx ▸ z.2)
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : (e.homeo.subtype (p := (· ∈ W)) (q := (· ∈ U)) h) ⟨x, hx⟩ = z :=
          Subtype.ext hzx.symm
        change (e.homeo.subtype (p := (· ∈ W)) (q := (· ∈ U)) h) ⟨x, hx⟩ ∈ O
        rw [this]
        exact hz))
    (fun O O' hO s ↦ e.hom.naturality (U := U.isOpenEmbedding.functor.obj O)
      (U' := U.isOpenEmbedding.functor.obj O')
      (W := W.isOpenEmbedding.functor.obj (Opens.comap
        (e.homeo.subtype (p := (· ∈ W)) (q := (· ∈ U)) h : C(W, U)) O))
      (W' := W.isOpenEmbedding.functor.obj (Opens.comap
        (e.homeo.subtype (p := (· ∈ W)) (q := (· ∈ U)) h : C(W, U)) O')) _ _
      (U.isOpenEmbedding.functor.map (homOfLE hO)).le
      (W.isOpenEmbedding.functor.map (homOfLE fun _ hx ↦ hO hx)).le s)

namespace UniverseModel

/-- A copy of a scheme in another universe is a scheme. -/
def toScheme {Y : Scheme.{v}} (M : UniverseModel.{u} Y.toLocallyRingedSpace) : Scheme.{u} where
  toLocallyRingedSpace := M.toLocallyRingedSpace
  local_affine x := by
    obtain ⟨U, R, ⟨φ⟩⟩ := Y.local_affine (M.homeo x)
    let W : OpenNhds (X := M.toLocallyRingedSpace.toTopCat) x :=
      ⟨Opens.comap (M.homeo : C(M.carrier, Y.toTopCat)) U.1, U.2⟩
    let ψ := (M.universeIso.restrict U.1 W.1 fun x ↦ show x ∈ W.1 ↔ M.homeo x ∈ U.1 from
      Iff.rfl).trans (.ofIso φ)
    let R' : CommRingCat.{u} :=
      (M.toLocallyRingedSpace.restrict W.isOpenEmbedding).presheaf.obj (op ⊤)
    let r : R ≃+* R' := (StructureSheaf.globalSectionsIso R).commRingCatIsoToRingEquiv.trans
      (ψ.sections ⊤ ⊤ fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
    exact ⟨W, R', ⟨(ψ.trans (.spec r.symm)).toIso⟩⟩

/-- A copy is isomorphic to the scheme of which it is a copy. -/
def schemeUniverseIso {Y : Scheme.{v}} (M : UniverseModel.{u} Y.toLocallyRingedSpace) :
    UniverseIso M.toScheme.toLocallyRingedSpace Y.toLocallyRingedSpace :=
  M.universeIso

/-- The copy of `Y` on a space homeomorphic to `Y`, with rings isomorphic to the rings of sections
of `Y`. -/
def ofRings {Y : LocallyRingedSpace.{v}} (T : TopCat.{u}) (e : T ≃ₜ Y)
    (A : Opens Y → CommRingCat.{u}) (ρ : ∀ U, Y.presheaf.obj (op U) ≃+* A U) :
    UniverseModel.{u} Y where
  carrier := T
  presheaf :=
    { obj W := A (Opens.comap (e.symm : C(Y, T)) W.unop)
      map {W W'} i := CommRingCat.ofHom (((ρ (Opens.comap (e.symm : C(Y, T)) W'.unop) :
        _ →+* _).comp (Y.res (show
        Opens.comap (e.symm : C(Y, T)) W'.unop ≤ Opens.comap (e.symm : C(Y, T)) W.unop from
          fun _ hx ↦ i.unop.le hx))).comp
        ((ρ (Opens.comap (e.symm : C(Y, T)) W.unop)).symm : _ →+* _))
      map_id W := by
        ext s
        exact (congrArg (ρ _) (Y.res_self _)).trans ((ρ _).apply_symm_apply s)
      map_comp {W W' W''} i j := by
        ext s
        refine congrArg (ρ _) ?_
        refine Eq.trans ?_ (congrArg (Y.res _) ((ρ _).symm_apply_apply _).symm)
        exact (Y.res_res _ _ _).symm }
  homeo := e
  sections U :=
    { __ := (ρ (Opens.comap (e.symm : C(Y, T)) (Opens.comap (e : C(T, Y)) U)) : _ →+* _).comp
        (Y.res (show Opens.comap (e.symm : C(Y, T)) (Opens.comap (e : C(T, Y)) U) ≤ U from
          fun x hx ↦ by
            have : e (e.symm x) ∈ U := hx
            simpa using this))
      invFun := (Y.res (show U ≤ Opens.comap (e.symm : C(Y, T)) (Opens.comap (e : C(T, Y)) U) from
          fun x hx ↦ by
            change e (e.symm x) ∈ U
            simpa using hx)).comp
        ((ρ (Opens.comap (e.symm : C(Y, T)) (Opens.comap (e : C(T, Y)) U))).symm : _ →+* _)
      left_inv s := by
        change Y.res _ ((ρ _).symm ((ρ _) (Y.res _ s))) = s
        rw [RingEquiv.symm_apply_apply]
        exact (Y.res_res _ _ _).trans (Y.res_self s)
      right_inv s := by
        change ρ _ (Y.res _ (Y.res _ ((ρ _).symm s))) = s
        refine (congrArg (ρ _) ((Y.res_res _ _ _).trans (Y.res_self _))).trans ?_
        exact (ρ _).apply_symm_apply s }
  sections_res U V h s := by
    change ρ _ (Y.res _ (Y.res h s)) = ρ _ (Y.res _ ((ρ _).symm (ρ _ (Y.res _ s))))
    refine congrArg (ρ _) ?_
    rw [RingEquiv.symm_apply_apply]
    exact (Y.res_res _ _ _).trans (Y.res_res _ _ _).symm

end UniverseModel

/-! ### Schemes -/

/-- An isomorphism between schemes in two universes. -/
abbrev Scheme.UniverseIso (X : Scheme.{u}) (Y : Scheme.{v}) :=
  AlgebraicGeometry.UniverseIso X.toLocallyRingedSpace Y.toLocallyRingedSpace

namespace Scheme

/-- A scheme all of whose points and sections form small types has a copy in the smaller
universe. -/
theorem exists_universeIso_of_small (Y : Scheme.{v}) [Small.{u} Y]
    (h : ∀ U : Y.Opens, Small.{u} Γ(Y, U)) :
    ∃ X : Scheme.{u}, Nonempty (X.UniverseIso Y) := by
  let t : TopologicalSpace (Shrink.{u} Y) := .induced (equivShrink Y).symm inferInstance
  let e : Shrink.{u} Y ≃ₜ Y :=
    (equivShrink Y).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  exact ⟨_, ⟨(UniverseModel.ofRings (TopCat.of (Shrink.{u} Y)) e
    (fun U ↦ CommRingCat.of (Shrink.{u} Γ(Y, U)))
    (fun U ↦ (Shrink.ringEquiv.{u} Γ(Y, U)).symm)).schemeUniverseIso⟩⟩

/-- The model of a scheme in a larger universe. -/
def upModel (Y : Scheme.{u}) : UniverseModel.{max u v} Y.toLocallyRingedSpace :=
  .ofRings (TopCat.of (ULift.{v} Y)) Homeomorph.ulift
    (fun U ↦ CommRingCat.of (ULift.{v} Γ(Y, U))) (fun _ ↦ ULift.ringEquiv.symm)

/-- The copy of a scheme in a larger universe. -/
def up (Y : Scheme.{u}) : Scheme.{max u v} := (upModel.{u, v} Y).toScheme

/-- The copy of `Y` in a larger universe is isomorphic to `Y`. -/
def upIso (Y : Scheme.{u}) : Y.UniverseIso (up.{u, v} Y) :=
  (upModel.{u, v} Y).schemeUniverseIso.symm

/-- If `X ≃ X'` and `Y ≃ Y'` across universes, then morphisms `X ⟶ Y` and `X' ⟶ Y'` correspond. -/
def UniverseIso.homEquiv {X Y : Scheme.{u}} {X' Y' : Scheme.{v}} (e : X.UniverseIso X')
    (e' : Y.UniverseIso Y') : (X ⟶ Y) ≃ (X' ⟶ Y') :=
  (fullyFaithfulForgetToLocallyRingedSpace.homEquiv.trans
    (AlgebraicGeometry.UniverseIso.homEquiv e e')).trans
    fullyFaithfulForgetToLocallyRingedSpace.homEquiv.symm

/-- The morphism of schemes as a `UniverseHom`. -/
def Hom.universeHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    UniverseHom X.toLocallyRingedSpace Y.toLocallyRingedSpace :=
  .ofHom f.toLRSHom

lemma Hom.universeHom_injective {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f.universeHom = g.universeHom) : f = g :=
  fullyFaithfulForgetToLocallyRingedSpace.map_injective
    (UniverseHom.equivHom.symm.injective h)

lemma Hom.universeHom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).universeHom = f.universeHom.comp g.universeHom :=
  UniverseHom.ofHom_comp _ _

lemma Hom.universeHom_id (X : Scheme.{u}) : (𝟙 X : X ⟶ X).universeHom = .id _ :=
  UniverseHom.ofHom_id

lemma UniverseIso.universeHom_homEquiv {X Y : Scheme.{u}} {X' Y' : Scheme.{v}}
    (e : X.UniverseIso X') (e' : Y.UniverseIso Y') (f : X ⟶ Y) :
    (e.homEquiv e' f).universeHom = e.inv.comp (f.universeHom.comp e'.hom) :=
  UniverseHom.ofHom_toHom _

lemma UniverseIso.homEquiv_eq_iff {X Y : Scheme.{u}} {X' Y' : Scheme.{v}}
    (e : X.UniverseIso X') (e' : Y.UniverseIso Y') (f : X ⟶ Y) (f' : X' ⟶ Y') :
    e.homEquiv e' f = f' ↔ f.universeHom.comp e'.hom = e.hom.comp f'.universeHom := by
  constructor
  · rintro rfl
    rw [universeHom_homEquiv, e.hom_inv_assoc]
  · intro h
    apply Hom.universeHom_injective
    rw [universeHom_homEquiv, h, e.inv_hom_assoc]

lemma UniverseIso.homEquiv_comp {X Y Z : Scheme.{u}} {X' Y' Z' : Scheme.{v}}
    (e : X.UniverseIso X') (e' : Y.UniverseIso Y') (e'' : Z.UniverseIso Z') (f : X ⟶ Y)
    (g : Y ⟶ Z) : e.homEquiv e'' (f ≫ g) = e.homEquiv e' f ≫ e'.homEquiv e'' g := by
  apply Hom.universeHom_injective
  simp only [universeHom_homEquiv, Hom.universeHom_comp, UniverseHom.comp_assoc,
    AlgebraicGeometry.UniverseIso.hom_inv_assoc]

lemma UniverseIso.homEquiv_id {X : Scheme.{u}} {X' : Scheme.{v}} (e : X.UniverseIso X') :
    e.homEquiv e (𝟙 X) = 𝟙 X' := by
  apply Hom.universeHom_injective
  rw [universeHom_homEquiv, Hom.universeHom_id, UniverseHom.id_comp, e.inv_hom,
    Hom.universeHom_id]

lemma UniverseIso.homEquiv_symm_apply {X Y : Scheme.{u}} {X' Y' : Scheme.{v}}
    (e : X.UniverseIso X') (e' : Y.UniverseIso Y') (f' : X' ⟶ Y') :
    (e.homEquiv e').symm f' =
      UniverseIso.homEquiv (AlgebraicGeometry.UniverseIso.symm e)
        (AlgebraicGeometry.UniverseIso.symm e') f' := rfl

/-- The functor which sends a scheme to its copy in a larger universe. -/
def upFunctor : Scheme.{u} ⥤ Scheme.{max u v} where
  obj Y := up.{u, v} Y
  map {X Y} f := (upIso.{u, v} X).homEquiv (upIso.{u, v} Y) f
  map_id _ := UniverseIso.homEquiv_id _
  map_comp f g := UniverseIso.homEquiv_comp _ _ _ f g

/-- The functor `upFunctor` is fully faithful. -/
def upFunctorFullyFaithful : (upFunctor.{u, v}).FullyFaithful where
  preimage {X Y} f := ((upIso.{u, v} X).homEquiv (upIso.{u, v} Y)).symm f
  map_preimage {X Y} f := ((upIso.{u, v} X).homEquiv (upIso.{u, v} Y)).apply_symm_apply f
  preimage_map {X Y} f := ((upIso.{u, v} X).homEquiv (upIso.{u, v} Y)).symm_apply_apply f

instance : (upFunctor.{u, v}).Full := upFunctorFullyFaithful.full
instance : (upFunctor.{u, v}).Faithful := upFunctorFullyFaithful.faithful

end Scheme

/-- A ring isomorphism across universes gives an isomorphism of spectra across universes. -/
noncomputable def Scheme.specUniverseIso {R : CommRingCat.{u}} {S : CommRingCat.{v}} (e : R ≃+* S) :
    (Spec S).UniverseIso (Spec R) :=
  .spec e

end AlgebraicGeometry
