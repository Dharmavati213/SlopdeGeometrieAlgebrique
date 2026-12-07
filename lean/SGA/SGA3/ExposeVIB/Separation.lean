/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.SGA3.ExposeVIB.IdentityComponentOpen

/-!
# SGA 3, Exposé VI_B, 5.3–5.7: groups with connected fibres are separated

Let `G` be a group scheme over `S` which acts on an `S`-scheme `X`.

* `isSeparated_of_translations`: `X` is separated over `S` if every pair of points of `X` in the same fibre can be moved into an open
  subset of `X` which is separated over `S`, by a point of an open subset of `G` which is universally open over `S`.
* `isSeparated_of_canMove`: the same if each single point can be moved by a point of the identity component.
* `isSeparated_of_dense`, `isSeparated_of_preconnected_fibres`: 5.3 and 5.4 (i).
* `isSeparated_of_connected_fibres`, `isSeparated_and_quasiCompact`: 5.5. A group scheme with connected fibres which is universally open over `S`
  is separated and quasi-compact over `S`.
* `isSeparated_of_le_translates`: 5.7. An open set of points which can be moved into a separated open subset by the identity component is
  separated.
* `isClosed_agreement`: 5.7.1.

SGA passes to a finite covering of an étale neighbourhood, over which the group has enough sections (5.6.1, 5.6.2). This is not needed: take
the base change along `G ⟶ S` itself, which is open and has the universal section.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}}

section Diagonal

variable (X : Over S)

/-- The diagonal of an `S`-scheme. -/
noncomputable abbrev diagOver : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)

lemma diagOver_left_fst : (diagOver X).left ≫ (fst X X).left = 𝟙 _ := by
  rw [← Over.comp_left, lift_fst]
  rfl

lemma diagOver_left_snd : (diagOver X).left ≫ (snd X X).left = 𝟙 _ := by
  rw [← Over.comp_left, lift_snd]
  rfl

variable {X}

/-- An `S`-scheme is separated if its diagonal is a closed subset. -/
lemma isSeparated_of_isClosed_diag (h : IsClosed (Set.range (diagOver X).left)) : IsSeparated X.hom :=
  ⟨@IsClosedImmersion.of_isPreimmersion _ _ (pullback.diagonal X.hom) inferInstance h⟩

/-- Let `U` be an open subset of `X` which is separated over `S`. The diagonal of `X` is closed in `U × U`. -/
lemma mem_range_diag_of_mem_closure (U : X.left.Opens) [hU : IsSeparated (U.ι ≫ X.hom)] {t : (X ⊗ X).left}
    (ht : t ∈ closure (Set.range (diagOver X).left)) (h₁ : (fst X X).left t ∈ U) (h₂ : (snd X X).left t ∈ U) :
    t ∈ Set.range (diagOver X).left := by
  let Ω : (X ⊗ X).left.Opens := (fst X X).left ⁻¹ᵁ U ⊓ (snd X X).left ⁻¹ᵁ U
  let a : Ω.toScheme ⟶ U := IsOpenImmersion.lift U.ι (Ω.ι ≫ (fst X X).left) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact z.2.1)
  let b : Ω.toScheme ⟶ U := IsOpenImmersion.lift U.ι (Ω.ι ≫ (snd X X).left) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact z.2.2)
  have ha : a ≫ U.ι = Ω.ι ≫ (fst X X).left := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ U.ι = Ω.ι ≫ (snd X X).left := IsOpenImmersion.lift_fac _ _ _
  have hab : a ≫ U.ι ≫ X.hom = b ≫ U.ι ≫ X.hom := by
    rw [reassoc_of% ha, reassoc_of% hb, Over.w, Over.w]
  let c : Ω.toScheme ⟶ pullback (U.ι ≫ X.hom) (U.ι ≫ X.hom) := pullback.lift a b hab
  have hcl : IsClosed (c ⁻¹' Set.range (pullback.diagonal (U.ι ≫ X.hom))) :=
    (pullback.diagonal (U.ι ≫ X.hom)).isClosedEmbedding.isClosed_range.preimage c.continuous
  -- the points of `Ω` which are in the diagonal
  have h1 : ∀ z : Ω.toScheme, c z ∈ Set.range (pullback.diagonal (U.ι ≫ X.hom)) → Ω.ι z ∈ Set.range (diagOver X).left := by
    rintro z ⟨x, hx⟩
    refine ⟨U.ι x, ?_⟩
    let q : pullback (U.ι ≫ X.hom) (U.ι ≫ X.hom) ⟶ (X ⊗ X).left :=
      pullback.lift (pullback.fst _ _ ≫ U.ι) (pullback.snd _ _ ≫ U.ι) (by
        rw [Category.assoc, Category.assoc, pullback.condition])
    have hq : c ≫ q = Ω.ι := by
      refine pullback.hom_ext ?_ ?_
      · exact (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ha]; rfl :
          (c ≫ q) ≫ pullback.fst X.hom X.hom = Ω.ι ≫ pullback.fst X.hom X.hom)
      · exact (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hb]; rfl :
          (c ≫ q) ≫ pullback.snd X.hom X.hom = Ω.ι ≫ pullback.snd X.hom X.hom)
    have hq2 : pullback.diagonal (U.ι ≫ X.hom) ≫ q = U.ι ≫ (diagOver X).left := by
      refine pullback.hom_ext ?_ ?_
      · exact (by rw [Category.assoc, pullback.lift_fst, pullback.diagonal_fst_assoc, Category.assoc,
          show (diagOver X).left ≫ pullback.fst X.hom X.hom = 𝟙 _ from diagOver_left_fst X, Category.comp_id] :
          (pullback.diagonal (U.ι ≫ X.hom) ≫ q) ≫ pullback.fst X.hom X.hom = (U.ι ≫ (diagOver X).left) ≫ pullback.fst X.hom X.hom)
      · exact (by rw [Category.assoc, pullback.lift_snd, pullback.diagonal_snd_assoc, Category.assoc,
          show (diagOver X).left ≫ pullback.snd X.hom X.hom = 𝟙 _ from diagOver_left_snd X, Category.comp_id] :
          (pullback.diagonal (U.ι ≫ X.hom) ≫ q) ≫ pullback.snd X.hom X.hom = (U.ι ≫ (diagOver X).left) ≫ pullback.snd X.hom X.hom)
    rw [← Scheme.Hom.comp_apply, ← hq2, Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, hq]
  have h2 : ∀ z : Ω.toScheme, Ω.ι z ∈ Set.range (diagOver X).left → c z ∈ Set.range (pullback.diagonal (U.ι ≫ X.hom)) := by
    rintro z ⟨x, hx⟩
    have hxU : x ∈ U := by
      have h3 : (fst X X).left ((diagOver X).left x) = x := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
        rfl
      rw [← h3, hx]
      exact z.2.1
    let d : U.toScheme ⟶ Ω := IsOpenImmersion.lift Ω.ι (U.ι ≫ (diagOver X).left) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      constructor
      · change (fst X X).left ((diagOver X).left (U.ι y)) ∈ U
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
        exact y.2
      · change (snd X X).left ((diagOver X).left (U.ι y)) ∈ U
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
        exact y.2)
    have hd : d ≫ Ω.ι = U.ι ≫ (diagOver X).left := IsOpenImmersion.lift_fac _ _ _
    have hda : d ≫ a = 𝟙 _ := by
      rw [← cancel_mono U.ι, Category.assoc, ha, reassoc_of% hd, ← Over.comp_left, lift_fst, Category.id_comp]
      exact Category.comp_id _
    have hdb : d ≫ b = 𝟙 _ := by
      rw [← cancel_mono U.ι, Category.assoc, hb, reassoc_of% hd, ← Over.comp_left, lift_snd, Category.id_comp]
      exact Category.comp_id _
    have hdc : d ≫ c = pullback.diagonal (U.ι ≫ X.hom) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, hda]
      · rw [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, hdb]
    refine ⟨⟨x, hxU⟩, ?_⟩
    have hz : d ⟨x, hxU⟩ = z := by
      refine Ω.ι.isOpenEmbedding.injective ?_
      rw [← Scheme.Hom.comp_apply, hd, ← hx]
      rfl
    rw [← hdc, Scheme.Hom.comp_apply, hz]
  let t' : Ω.toScheme := ⟨t, h₁, h₂⟩
  refine h1 t' ?_
  by_contra hc
  have hop : IsOpen (Ω.ι '' (c ⁻¹' Set.range (pullback.diagonal (U.ι ≫ X.hom)))ᶜ) :=
    Ω.ι.isOpenEmbedding.isOpenMap _ hcl.isOpen_compl
  obtain ⟨_, ⟨z, hz, rfl⟩, hz2⟩ := mem_closure_iff.mp ht _ hop ⟨t', hc, rfl⟩
  exact hz (h2 z hz2)

end Diagonal

variable {G X : Over S} [GrpObj G] [ModObj G X]

/-- The action of `G` on pairs of points of `X`. -/
noncomputable abbrev pairAct : G ⊗ (X ⊗ X) ⟶ X ⊗ X :=
  lift (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ fst X X)) (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ snd X X))

omit [GrpObj G] [ModObj G X] in
lemma isPullback_diag_snd : IsPullback (G ◁ diagOver X).left (snd G X).left (snd G (X ⊗ X)).left (diagOver X).left :=
  isPullback_whiskerLeft_snd_left G (diagOver X)

lemma isPullback_diag_act : IsPullback (G ◁ diagOver X).left (fst G X • snd G X).left (pairAct (G := G) (X := X)).left
    (diagOver X).left := by
  have : IsPullback (G ◁ diagOver X) (fst G X • snd G X) (pairAct (G := G) (X := X)) (diagOver X) := by
    refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ lift (s.fst ≫ fst _ _) (s.fst ≫ snd _ _ ≫ fst _ _))
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id, ModObj.comp_smul, whiskerLeft_fst,
          whiskerLeft_snd_assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, Category.comp_id, ModObj.comp_smul, whiskerLeft_fst,
          whiskerLeft_snd_assoc, lift_snd, Category.comp_id]
    · have h := s.condition
      have h1 : (s.fst ≫ fst G (X ⊗ X)) • (s.fst ≫ snd G (X ⊗ X) ≫ fst X X) = s.snd := by
        rw [← ModObj.comp_smul]
        simpa using congr($h ≫ fst X X)
      have h2 : (s.fst ≫ fst G (X ⊗ X)) • (s.fst ≫ snd G (X ⊗ X) ≫ snd X X) = s.snd := by
        rw [← ModObj.comp_smul]
        simpa using congr($h ≫ snd X X)
      have h3 : s.fst ≫ snd G (X ⊗ X) ≫ fst X X = s.fst ≫ snd G (X ⊗ X) ≫ snd X X :=
        MulAction.injective (s.fst ≫ fst G (X ⊗ X)) (h1.trans h2.symm)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd_assoc, lift_fst, Category.comp_id, lift_snd, Category.assoc]
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd_assoc, lift_snd, Category.comp_id, lift_snd, Category.assoc, h3]
    · have h := s.condition
      rw [ModObj.comp_smul, lift_fst, lift_snd, ← ModObj.comp_smul]
      simpa using congr($h ≫ fst X X)
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
      · rw [lift_snd, ← h₁, Category.assoc, whiskerLeft_snd_assoc, lift_fst, Category.comp_id]
  exact this.map (Over.forget _)

lemma mem_range_diag_iff (w : (G ⊗ (X ⊗ X)).left) :
    (pairAct (G := G) (X := X)).left w ∈ Set.range (diagOver X).left ↔ (snd G (X ⊗ X)).left w ∈ Set.range (diagOver X).left := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback isPullback_diag_act w x hx.symm
    refine ⟨(snd G X).left z, ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (isPullback_diag_snd (G := G) (X := X)).w]
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback isPullback_diag_snd w x hx.symm
    refine ⟨(fst G X • snd G X).left z, ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (isPullback_diag_act (G := G) (X := X)).w]

/-- The criterion behind VI_B 5.3 (it replaces 5.6.1–5.6.3), for one point `t` of `X ×_S X` in the closure of the diagonal. If both
components of `t` can be moved into a separated open subset `U` of `X`, by a point of an open subset `V` of `G` which is universally open over
`S` (with values in some extension of the residue field of `t`), then `t` is in the diagonal. -/
theorem mem_range_diag_of_translations {t : (X ⊗ X).left} (ht : t ∈ closure (Set.range (diagOver X).left)) (V : G.left.Opens)
    (U : X.left.Opens) [hV : UniversallyOpen (V.ι ≫ G.hom)] [hU : IsSeparated (U.ι ≫ X.hom)] (w : (G ⊗ (X ⊗ X)).left)
    (hw : (snd G (X ⊗ X)).left w = t) (hwV : (fst G (X ⊗ X)).left w ∈ V)
    (h1 : (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ fst X X)).left w ∈ U)
    (h2 : (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ snd X X)).left w ∈ U) : t ∈ Set.range (diagOver X).left := by
  subst hw
  rw [← mem_range_diag_iff]
  refine mem_range_diag_of_mem_closure U ?_ ?_ ?_
  · rw [mem_closure_iff]
    intro N hN hwN
    -- the projection from `V ×_S (X ×_S X)` is open
    let Vo : Over S := Over.mk (V.ι ≫ G.hom)
    let j : Vo ⟶ G := Over.homMk V.ι
    have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
    have hop : UniversallyOpen (snd Vo (X ⊗ X)).left :=
      inferInstanceAs (UniversallyOpen (pullback.snd (V.ι ≫ G.hom) (X ⊗ X).hom))
    obtain ⟨w', -, hw'⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback (isPullback_fst_left j (X ⊗ X))
      (⟨_, hwV⟩ : V) w rfl
    have hp : j ▷ (X ⊗ X) ≫ snd G (X ⊗ X) = snd Vo (X ⊗ X) := whiskerRight_snd _ _
    have hN' : IsOpen ((j ▷ (X ⊗ X)).left ⁻¹' ((pairAct (G := G) (X := X)).left ⁻¹' N)) :=
      (hN.preimage (pairAct (G := G) (X := X)).left.continuous).preimage (j ▷ (X ⊗ X)).left.continuous
    have himg := (snd Vo (X ⊗ X)).left.isOpenMap _ hN'
    have hmem : (snd G (X ⊗ X)).left w ∈ (snd Vo (X ⊗ X)).left ''
        ((j ▷ (X ⊗ X)).left ⁻¹' ((pairAct (G := G) (X := X)).left ⁻¹' N)) := by
      refine ⟨w', ?_, ?_⟩
      · change (pairAct (G := G) (X := X)).left ((j ▷ (X ⊗ X)).left w') ∈ N
        rw [hw']
        exact hwN
      · rw [← hp, Over.comp_left, Scheme.Hom.comp_apply, hw']
    obtain ⟨_, ⟨v, hv, rfl⟩, hv2⟩ := mem_closure_iff.mp ht _ himg hmem
    refine ⟨(pairAct (G := G) (X := X)).left ((j ▷ (X ⊗ X)).left v), hv, ?_⟩
    rw [mem_range_diag_iff, ← Scheme.Hom.comp_apply, ← Over.comp_left, hp]
    exact hv2
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
    exact h1
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
    exact h2

/-- The criterion behind VI_B 5.3. Let `G` act on `X`. Suppose that for every point `t` of `X ×_S X`, there are an open subset `V` of `G` which
is universally open over `S`, an open subset `U` of `X` which is separated over `S`, and a point of `G` in `V` (in some extension of the residue
field of `t`) which moves both components of `t` into `U`. Then `X` is separated over `S`. -/
theorem isSeparated_of_translations (h : ∀ t : (X ⊗ X).left, ∃ (V : G.left.Opens) (U : X.left.Opens) (w : (G ⊗ (X ⊗ X)).left),
    UniversallyOpen (V.ι ≫ G.hom) ∧ IsSeparated (U.ι ≫ X.hom) ∧ (snd G (X ⊗ X)).left w = t ∧ (fst G (X ⊗ X)).left w ∈ V ∧
      (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ fst X X)).left w ∈ U ∧ (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ snd X X)).left w ∈ U) :
    IsSeparated X.hom := by
  refine isSeparated_of_isClosed_diag (closure_subset_iff_isClosed.mp fun t ht ↦ ?_)
  obtain ⟨V, U, w, hV, hU, hw, hwV, h1, h2⟩ := h t
  exact mem_range_diag_of_translations ht V U w hw hwV h1 h2

section Neutral

omit [ModObj G X] in
/-- The points of `G ×_S T` over a point `t` of `T` which are in the identity component form an irreducible set. -/
lemma isPreirreducible_neutral (T : Over S) (t : T.left) :
    IsPreirreducible {w : (G ⊗ T).left | (snd G T).left w = t ∧ (fst G T).left w ∈ neutralLocus G} := by
  let s : S := T.hom t
  let ρ : Spec (T.left.residueField t) ⟶ Spec (S.residueField s) := Spec.map (T.hom.residueFieldMap t)
  let q : Spec (T.left.residueField t) ⟶ T.left := T.left.fromSpecResidueField t
  have hρ : ρ ≫ S.fromSpecResidueField s = q ≫ T.hom := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _
  let N := (ExposeVIA.neutralComponent (fibreGrp G s)).carrier.X
  let i : N ⟶ fibre G s := (ExposeVIA.neutralComponent (fibreGrp G s)).ι.hom.hom
  have hgi : GeometricallyIrreducible N.hom := ExposeVIA.geometricallyIrreducible_neutralComponent _
  have hir : Set.range i.left = connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) :=
    ExposeVIA.range_neutralComponent (fibreGrp G s)
  have hirr : IrreducibleSpace ↥(pullback N.hom ρ) :=
    hgi.geometrically_irreducibleSpace ρ (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  -- the fibre over `t`
  let R := pullback (fibre G s).hom ρ
  let ψ : R ⟶ (G ⊗ T).left := pullback.lift (pullback.fst (fibre G s).hom ρ ≫ fibreFst G s) (pullback.snd (fibre G s).hom ρ ≫ q) (by
    rw [Category.assoc, Category.assoc, ← hρ, ← pullback.condition_assoc]
    exact congrArg (pullback.fst (fibre G s).hom ρ ≫ ·) pullback.condition)
  have hψ1 : ψ ≫ (fst G T).left = pullback.fst (fibre G s).hom ρ ≫ fibreFst G s := pullback.lift_fst _ _ _
  have hψ2 : ψ ≫ (snd G T).left = pullback.snd (fibre G s).hom ρ ≫ q := pullback.lift_snd _ _ _
  have hsq : IsPullback ψ (pullback.snd (fibre G s).hom ρ) (snd G T).left q := by
    have h1 : IsPullback (pullback.fst (fibre G s).hom ρ ≫ fibreFst G s) (pullback.snd (fibre G s).hom ρ) G.hom
        (q ≫ T.hom) := by
      rw [← hρ]
      exact (IsPullback.of_hasPullback (fibre G s).hom ρ).paste_horiz (IsPullback.of_hasPullback G.hom (S.fromSpecResidueField s))
    have h2 : IsPullback (fst G T).left (snd G T).left G.hom T.hom := IsPullback.of_hasPullback G.hom T.hom
    rw [← hψ1] at h1
    exact IsPullback.of_right h1 hψ2 h2
  let b : pullback N.hom ρ ⟶ R := pullback.map N.hom ρ (fibre G s).hom ρ i.left (𝟙 _) (𝟙 _) (by rw [Over.w, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  have hb1 : b ≫ pullback.fst (fibre G s).hom ρ = pullback.fst N.hom ρ ≫ i.left := pullback.lift_fst _ _ _
  have hb2 : b ≫ pullback.snd (fibre G s).hom ρ = pullback.snd N.hom ρ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hbsq : IsPullback b (pullback.fst N.hom ρ) (pullback.fst (fibre G s).hom ρ) i.left := by
    have h1 : IsPullback (b ≫ pullback.snd (fibre G s).hom ρ) (pullback.fst N.hom ρ) ρ (i.left ≫ (fibre G s).hom) := by
      rw [hb2, Over.w]
      exact (IsPullback.of_hasPullback N.hom ρ).flip
    exact IsPullback.of_right h1 hb1 (IsPullback.of_hasPullback (fibre G s).hom ρ).flip
  have himg : {w : (G ⊗ T).left | (snd G T).left w = t ∧ (fst G T).left w ∈ neutralLocus G} = Set.range (b ≫ ψ) := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, rfl, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq w
        (⊥ : PrimeSpectrum (T.left.residueField t)) (h1.trans (T.left.fromSpecResidueField_apply t _).symm)
      rw [← Scheme.Hom.comp_apply, hψ1, Scheme.Hom.comp_apply, fibreFst_mem_neutralLocus_iff, ← hir] at h2
      obtain ⟨n, hn⟩ := h2
      obtain ⟨z, rfl, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hbsq r n hn.symm
      exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩
    · rintro ⟨z, rfl⟩
      constructor
      · rw [← Scheme.Hom.comp_apply, Category.assoc, hψ2, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact T.left.fromSpecResidueField_apply t _
      · rw [← Scheme.Hom.comp_apply, Category.assoc, hψ1, reassoc_of% hb1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
          fibreFst_mem_neutralLocus_iff, ← hir]
        exact ⟨_, rfl⟩
  rw [himg, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.image _ (b ≫ ψ).continuous.continuousOn

variable (G) in
/-- The point `x` of `X` can be moved into `U` by a point of the identity component of the fibre of `G`. -/
def CanMove (U : X.left.Opens) (x : X.left) : Prop :=
  ∃ w : (G ⊗ X).left, (snd G X).left w = x ∧ (fst G X).left w ∈ neutralLocus G ∧ (γ[G, X]).left w ∈ U

lemma smul_fst_snd_eq : fst G X • snd G X = γ[G, X] := by
  rw [Hom.smul_def, lift_fst_snd]
  exact Category.id_comp _

/-- If both components of a point `t` in the closure of the diagonal can be moved into a separated open subset of `X` by points of the identity
component, then `t` is in the diagonal. Here `V` is an open neighbourhood of the unit section which is universally open over `S`. -/
theorem mem_range_diag_of_canMove {t : (X ⊗ X).left} (ht : t ∈ closure (Set.range (diagOver X).left)) (V : G.left.Opens)
    [hV : UniversallyOpen (V.ι ≫ G.hom)] (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V) (U : X.left.Opens)
    [hU : IsSeparated (U.ι ≫ X.hom)] (h₁ : CanMove G U ((fst X X).left t)) (h₂ : CanMove G U ((snd X X).left t)) :
    t ∈ Set.range (diagOver X).left := by
  let Z := {w : (G ⊗ (X ⊗ X)).left | (snd G (X ⊗ X)).left w = t ∧ (fst G (X ⊗ X)).left w ∈ neutralLocus G}
  have hZ : IsPreirreducible Z := isPreirreducible_neutral (X ⊗ X) t
  -- every point can be moved, also after the extension of the residue field
  have hpt : ∀ p : X ⊗ X ⟶ X, CanMove G U (p.left t) → ∃ w ∈ Z, (fst G (X ⊗ X) • (snd G (X ⊗ X) ≫ p)).left w ∈ U := by
    rintro p ⟨w₀, h1, h2, h3⟩
    rw [← smul_fst_snd_eq] at h3
    obtain ⟨w, rfl, hw⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback (isPullback_whiskerLeft_snd_left G p) w₀ t h1
    refine ⟨w, ⟨hw, ?_⟩, ?_⟩
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_fst] at h2
      exact h2
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ModObj.comp_smul, whiskerLeft_fst, whiskerLeft_snd] at h3
      exact h3
  obtain ⟨w₁, hw₁, hU₁⟩ := hpt (fst X X) h₁
  obtain ⟨w₂, hw₂, hU₂⟩ := hpt (snd X X) h₂
  -- the unit
  let e : X ⊗ X ⟶ G ⊗ (X ⊗ X) := lift 1 (𝟙 _)
  have he : e.left t ∈ Z := by
    constructor
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
      rfl
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
      exact one_mem_neutralLocus t
  have heV : (fst G (X ⊗ X)).left (e.left t) ∈ V := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, Hom.one_def, Over.comp_left, Scheme.Hom.comp_apply]
    exact hε _
  have ho (f : G ⊗ (X ⊗ X) ⟶ X) : IsOpen (f.left ⁻¹' (U : Set X.left)) := U.isOpen.preimage f.left.continuous
  have hoV : IsOpen ((fst G (X ⊗ X)).left ⁻¹' (V : Set G.left)) := V.isOpen.preimage (fst G (X ⊗ X)).left.continuous
  obtain ⟨z, hzZ, hz1, hz2⟩ := hZ _ _ (ho _) (ho _) ⟨w₁, hw₁, hU₁⟩ ⟨w₂, hw₂, hU₂⟩
  obtain ⟨w, hwZ, ⟨hw1, hw2⟩, hwV⟩ := hZ _ _ ((ho _).inter (ho _)) hoV ⟨z, hzZ, hz1, hz2⟩ ⟨_, he, heV⟩
  exact mem_range_diag_of_translations ht V U w hwZ.1 hwV hw1 hw2

variable (G) in
/-- VI_B 5.3, second form: let `G` act on `X`, and let `V` be an open neighbourhood of the unit section of `G` which is universally open over
`S`. Suppose that for every point `s` of `S`, there is an open subset `U` of `X` which is separated over `S`, such that every point of `X` over
`s` can be moved into `U` by a point of the identity component of `G_s`. Then `X` is separated over `S`. Nothing is assumed on the finiteness
of `G` and `X`. -/
theorem isSeparated_of_canMove (V : G.left.Opens) [hV : UniversallyOpen (V.ι ≫ G.hom)]
    (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V) (h : ∀ s : S, ∃ U : X.left.Opens, IsSeparated (U.ι ≫ X.hom) ∧
      ∀ x : X.left, X.hom x = s → CanMove G U x) : IsSeparated X.hom := by
  refine isSeparated_of_isClosed_diag (closure_subset_iff_isClosed.mp fun t ht ↦ ?_)
  obtain ⟨U, hU, hmv⟩ := h ((X ⊗ X).hom t)
  exact mem_range_diag_of_canMove ht V hε U (hmv _ (by rw [← Scheme.Hom.comp_apply, Over.w]))
    (hmv _ (by rw [← Scheme.Hom.comp_apply, Over.w]))

variable (G) in
/-- VI_B 5.7, "separated": let `U` be an open subset of `X` which is separated over `S`, and `W` an open subset of `X`, all of whose points can
be moved into `U` by points of the identity component of `G`. Then `W` is separated over `S`. (SGA takes for `W` the set `G⁰ U` of all these
points, and proves that it is open in 4.2. SGA's hypothesis, "the dimension of the fibres is locally constant", is replaced by what it is used
for: an open neighbourhood `V` of the unit section is universally open over `S`.) -/
theorem isSeparated_of_le_translates (V : G.left.Opens) [hV : UniversallyOpen (V.ι ≫ G.hom)]
    (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V) (U : X.left.Opens) [hU : IsSeparated (U.ι ≫ X.hom)] (W : X.left.Opens)
    (hW : ∀ x ∈ W, CanMove G U x) : IsSeparated (W.ι ≫ X.hom) := by
  let Wo : Over S := Over.mk (W.ι ≫ X.hom)
  let j : Wo ⟶ X := Over.homMk W.ι
  have hjm : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono W.ι))
  have hdiag : diagOver Wo ≫ (j ⊗ₘ j) = j ≫ diagOver X := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hsq : IsPullback (diagOver Wo).left j.left (j ⊗ₘ j).left (diagOver X).left := by
    have : IsPullback (diagOver Wo) j (j ⊗ₘ j) (diagOver X) := by
      refine IsPullback.of_isLimit' ⟨hdiag⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst _ _) (fun s ↦ ?_) (fun s ↦ ?_)
        (fun s m h₁ h₂ ↦ ?_))
      · have h1 : s.fst ≫ fst Wo Wo ≫ j = s.snd := by simpa using congr($(s.condition) ≫ fst X X)
        have h2 : s.fst ≫ snd Wo Wo ≫ j = s.snd := by simpa using congr($(s.condition) ≫ snd X X)
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · rw [← cancel_mono j]
          simp [h1, h2]
      · simpa using congr($(s.condition) ≫ fst X X)
      · rw [← h₁]
        simp
    exact this.map (Over.forget _)
  refine isSeparated_of_isClosed_diag (X := Wo) (closure_subset_iff_isClosed.mp fun t ht ↦ ?_)
  have ht' : (j ⊗ₘ j).left t ∈ closure (Set.range (diagOver X).left) := by
    refine map_mem_closure (j ⊗ₘ j).left.continuous ht ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨j.left x, by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← hdiag]; rfl⟩
  have hmv (p : X ⊗ X ⟶ X) (q : Wo ⊗ Wo ⟶ Wo) (hpq : (j ⊗ₘ j) ≫ p = q ≫ j) : CanMove G U (p.left ((j ⊗ₘ j).left t)) := by
    refine hW _ ?_
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hpq]
    exact (q.left t).2
  obtain ⟨x, hx⟩ := mem_range_diag_of_canMove ht' V hε U (hmv (fst X X) (fst _ _) (by simp)) (hmv (snd X X) (snd _ _) (by simp))
  obtain ⟨y, rfl, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq t x hx.symm
  exact ⟨y, rfl⟩

end Neutral

section ConnectedFibres

omit [ModObj G X] in
/-- If the fibres of `G` are connected, the identity component is everything. -/
lemma neutralLocus_eq_univ (hG : ∀ s, ConnectedSpace (fibre G s).left) : neutralLocus G = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
  have := hG (G.hom x)
  rw [← hy, fibreFst_mem_neutralLocus_iff]
  have h1 : ConnectedSpace (fibreGrp G (G.hom x)).X.left := this
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

omit [ModObj G X] in
/-- The inverse of `x` moves `x` to the unit section. -/
lemma lift_inv_mem (W : G.left.Opens) {T : S.Opens} (hT : ∀ t ∈ T, (η[G] : 𝟙_ (Over S) ⟶ G).left t ∈ W) {x : G.left} {s : S} (hsT : s ∈ T)
    (hx : G.hom x = s) : (μ[G]).left ((lift ι (𝟙 G)).left x) ∈ W := by
  have h2 : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  have h3 : lift ι (𝟙 G) ≫ μ[G] = toUnit G ≫ η[G] := GrpObj.left_inv G
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h3, Over.comp_left, Scheme.Hom.comp_apply, h2, hx]
  exact hT s hsT

omit [GrpObj G] [ModObj G X] in
/-- An affine chart of the unit section is separated over `S`. -/
lemma isSeparated_chart {T : S.Opens} {W : G.left.Opens} (hTa : IsAffineOpen T) (hWa : IsAffineOpen W) (hWT : W ≤ G.hom ⁻¹ᵁ T) :
    IsSeparated (W.ι ≫ G.hom) := by
  have : IsAffine W.toScheme := hWa
  have : IsAffine T.toScheme := hTa
  let q : W.toScheme ⟶ T := IsOpenImmersion.lift T.ι (W.ι ≫ G.hom) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact hWT z.2)
  rw [← show q ≫ T.ι = W.ι ≫ G.hom from IsOpenImmersion.lift_fac _ _ _]
  infer_instance

variable (G) in
/-- VI_B 5.5, "separated": let `G` be a group scheme over `S` with connected fibres, and suppose that an open neighbourhood of the unit section
is universally open over `S` (SGA: `G` is universally open over `S`, and locally of finite presentation). Then `G` is separated over `S`. -/
theorem isSeparated_of_connected_fibres (V : G.left.Opens) [UniversallyOpen (V.ι ≫ G.hom)]
    (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V) (hG : ∀ s, ConnectedSpace (fibre G s).left) : IsSeparated G.hom := by
  let _ : ModObj G G := ModObj.regular G
  refine isSeparated_of_canMove (X := G) G V hε fun s ↦ ?_
  obtain ⟨T, W, hTa, hsT, hWa, -, hWT, hT⟩ := exists_chart G ⊤ s trivial
  refine ⟨W, isSeparated_chart hTa hWa hWT, fun x hx ↦ ⟨(lift ι (𝟙 G)).left x, ?_, ?_, ?_⟩⟩
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
    rfl
  · rw [neutralLocus_eq_univ hG]
    trivial
  · exact lift_inv_mem W hT hsT hx

variable (G) in
/-- VI_B 5.5: let `G` be a group scheme over `S`, locally of finite presentation and universally open over `S`, with connected fibres. Then `G`
is separated and quasi-compact over `S`, so it is of finite presentation over `S`. -/
theorem isSeparated_and_quasiCompact [UniversallyOpen G.hom] (hG : ∀ s, ConnectedSpace (fibre G s).left) :
    IsSeparated G.hom ∧ QuasiCompact G.hom := by
  have : UniversallyOpen ((⊤ : G.left.Opens).ι ≫ G.hom) := inferInstance
  exact ⟨isSeparated_of_connected_fibres G ⊤ (fun _ ↦ trivial) hG, quasiCompact_of_connected_fibres G hG⟩

variable (G) in
/-- VI_B 5.5 for flat groups: a flat group scheme, locally of finite presentation, with connected fibres, is separated and quasi-compact. -/
theorem isSeparated_and_quasiCompact_of_flat [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (hG : ∀ s, ConnectedSpace (fibre G s).left) : IsSeparated G.hom ∧ QuasiCompact G.hom :=
  isSeparated_and_quasiCompact G hG

variable (G) in
/-- VI_B 5.7.1: let `σ`, `τ` be two points of `G` with values in an `S`-scheme `T` (SGA: in `S`) which are in the identity component of `G`.
The points of `T` where they agree form a closed subset. (SGA's hypothesis, "the dimension of the fibres is locally constant", is replaced by
what it is used for: an open neighbourhood `V` of the unit section is universally open over `S`.) -/
theorem isClosed_agreement (V : G.left.Opens) [UniversallyOpen (V.ι ≫ G.hom)] (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V)
    {T : Over S} (σ τ : T ⟶ G) (hσ : ∀ t, σ.left t ∈ neutralLocus G) (hτ : ∀ t, τ.left t ∈ neutralLocus G) :
    IsClosed ((lift σ τ).left ⁻¹' Set.range (diagOver G).left) := by
  let _ : ModObj G G := ModObj.regular G
  refine closure_subset_iff_isClosed.mp fun t ht ↦ ?_
  have ht' : (lift σ τ).left t ∈ closure (Set.range (diagOver G).left) :=
    map_mem_closure (lift σ τ).left.continuous ht fun y hy ↦ hy
  obtain ⟨T', W, hTa, hsT, hWa, -, hWT, hT⟩ := exists_chart G ⊤ (T.hom t) trivial
  have hW := isSeparated_chart hTa hWa hWT
  have hmv (p : G ⊗ G ⟶ G) (ρ : T ⟶ G) (hρ : ∀ t, ρ.left t ∈ neutralLocus G) (hp : lift σ τ ≫ p = ρ) :
      CanMove G W (p.left ((lift σ τ).left t)) := by
    have h1 : p.left ((lift σ τ).left t) = ρ.left t := by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hp]
    rw [h1]
    refine ⟨(lift ι (𝟙 G)).left (ρ.left t), ?_, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
      rfl
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, ← Scheme.Hom.comp_apply, ← Over.comp_left]
      have h2 := inv_mem_neutralLocus ρ t (hρ t)
      rwa [Hom.inv_def] at h2
    · exact lift_inv_mem W hT hsT (by rw [← Scheme.Hom.comp_apply, Over.w])
  exact mem_range_diag_of_canMove ht' V hε W (hmv (fst G G) σ hσ (lift_fst _ _)) (hmv (snd G G) τ hτ (lift_snd _ _))

end ConnectedFibres

section Homogeneous

variable (G) in
/-- Let `G` act on `X` such that `(g, x) ↦ (g x, x)` is surjective, and suppose that the fibres at `s` are locally of finite type. If the open
subset `U` is dense in the fibre `X_s`, then every point of `X_s` can be moved into `U`. -/
lemma canMove_of_dense [Surjective (ModObj.leftSMul G X).left] (s : S) [LocallyOfFiniteType (fibre G s).hom]
    [LocallyOfFiniteType (fibre X s).hom] (U : X.left.Opens) (hU : Dense (fibreFst X s ⁻¹' (U : Set X.left))) {x : X.left}
    (hx : X.hom x = s) : CanMove G U x := by
  subst hx
  obtain ⟨y, hy⟩ := exists_fibreFst_eq X x
  let f := S.fromSpecResidueField (X.hom x)
  let _ := ExposeVIA.modObjPullback f G X
  have hs : Surjective (ModObj.leftSMul (fibre G (X.hom x)) (fibre X (X.hom x))).left := ExposeVIA.surjective_leftSMul_pullback f G X
  obtain ⟨O, hO, hne, hmv⟩ := ExposeVIA.exists_isOpen_subset_orbit (fibre G (X.hom x)) y
  obtain ⟨z, hzO, hzU⟩ := hU.inter_open_nonempty O hO hne
  obtain ⟨w, hw1, hw2, rfl⟩ := hmv z hzO
  refine ⟨ExposeVIA.pairFst f G X w, ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_snd, Scheme.Hom.comp_apply]
    exact (congrArg _ hw1).trans hy
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_fst, Scheme.Hom.comp_apply]
    exact (fibreFst_mem_neutralLocus_iff G (X.hom x) _).mpr hw2
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_smul, Scheme.Hom.comp_apply]
    exact hzU

variable (G) in
/-- VI_B 5.3: let `G` be a group scheme over `S`, locally of finite type (SGA: locally of finite presentation), and universally open over `S`
near the unit section. Let `G` act on `X` such that `(g, x) ↦ (g x, x)` is a surjective morphism `G ×_S X ⟶ X ×_S X`. Suppose that for every
`s`, the fibre `X_s` is locally of finite type, and that there is an open subset `U` of `X` which is separated over `S`, such that `U_s` is dense
in `X_s`. Then `X` is separated over `S`. -/
theorem isSeparated_of_dense [LocallyOfFiniteType G.hom] [Surjective (ModObj.leftSMul G X).left] (V : G.left.Opens)
    [UniversallyOpen (V.ι ≫ G.hom)] (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V)
    (hX : ∀ s, LocallyOfFiniteType (fibre X s).hom)
    (h : ∀ s : S, ∃ U : X.left.Opens, IsSeparated (U.ι ≫ X.hom) ∧ Dense (fibreFst X s ⁻¹' (U : Set X.left))) : IsSeparated X.hom := by
  refine isSeparated_of_canMove G V hε fun s ↦ ?_
  obtain ⟨U, hU, hd⟩ := h s
  have := hX s
  have := locallyOfFiniteType_fibre G s
  exact ⟨U, hU, fun x hx ↦ canMove_of_dense G s U hd hx⟩

variable (G) in
/-- VI_B 5.4 (i): let `G` and `X` be as in 5.3. If the fibres of `X` are locally of finite type and connected (here: or empty), then `X` is
separated over `S`. -/
theorem isSeparated_of_preconnected_fibres [LocallyOfFiniteType G.hom] [Surjective (ModObj.leftSMul G X).left] (V : G.left.Opens)
    [UniversallyOpen (V.ι ≫ G.hom)] (hε : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V)
    (hX : ∀ s, LocallyOfFiniteType (fibre X s).hom) (hc : ∀ s, PreconnectedSpace (fibre X s).left) : IsSeparated X.hom := by
  refine isSeparated_of_dense G V hε hX fun s ↦ ?_
  by_cases hne : Nonempty (fibre X s).left
  · obtain ⟨y⟩ := hne
    -- an affine neighbourhood of a point
    obtain ⟨_, ⟨T, hT : IsAffineOpen T, rfl⟩, hsT, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (X.hom (fibreFst X s y))) isOpen_univ
    obtain ⟨_, ⟨W, hW : IsAffineOpen W, rfl⟩, hyW, hWT⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
      (show fibreFst X s y ∈ X.hom ⁻¹ᵁ T from hsT) (X.hom ⁻¹ᵁ T).isOpen
    have hWs : IsSeparated (Scheme.Opens.ι W ≫ X.hom) := by
      have : IsAffine (Scheme.Opens.toScheme W) := hW
      have : IsAffine (Scheme.Opens.toScheme T) := hT
      let q : Scheme.Opens.toScheme W ⟶ Scheme.Opens.toScheme T := IsOpenImmersion.lift (Scheme.Opens.ι T) (Scheme.Opens.ι W ≫ X.hom) (by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        exact hWT z.2)
      rw [← show q ≫ Scheme.Opens.ι T = Scheme.Opens.ι W ≫ X.hom from IsOpenImmersion.lift_fac _ _ _]
      infer_instance
    refine ⟨W, hWs, ?_⟩
    -- the fibre is irreducible
    let f := S.fromSpecResidueField s
    let _ := ExposeVIA.modObjPullback f G X
    have hs : Surjective (ModObj.leftSMul (fibre G s) (fibre X s)).left := ExposeVIA.surjective_leftSMul_pullback f G X
    have hG := locallyOfFiniteType_fibre G s
    have hXs := hX s
    have hirr := ExposeVIA.isIrreducible_connectedComponent_of_action (fibre G s) y
    have hcs := hc s
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hirr
    have hspace : PreirreducibleSpace (fibre X s).left := ⟨hirr.isPreirreducible⟩
    exact (W.isOpen.preimage (fibreFst X s).continuous).dense ⟨y, hyW⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨⊥, ?_, fun z ↦ (hne.false z).elim⟩
    have : IsEmpty (Scheme.Opens.toScheme (⊥ : X.left.Opens)) := ⟨fun z ↦ z.2⟩
    infer_instance

end Homogeneous

end SGA.SGA3.ExposeVIB
