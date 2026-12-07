/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.ParametrizedLaw
import SGA.Foundations.Limits.SpreadingOutGluing
import SGA.Foundations.Limits.FiniteEtale

/-!
# Group schemes over a limit of schemes come from a member of the system

Let `c.pt` be the limit of a cofiltered system `E` of quasi-compact and quasi-separated schemes, with affine transition maps.

* `stageHom_exists`, `stageHom_unique`: EGA IV 8.8.2 (i), for morphisms `X × E_l ⟶ Y` of schemes over `E_j`.
* `exists_grp_model`: every group scheme of finite presentation over `c.pt` is the base change of a group scheme of finite presentation over
  some member of the system (SGA 3 VI_B 10.3).
* `isoOfSquare`: a cartesian square which is compatible with the group laws is a base change of group schemes.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

section Square

variable {P P' : Scheme.{u}} {f : P' ⟶ P} {G : Grp (Over P')} {H : Grp (Over P)} {t : G.X.left ⟶ H.X.left}
  (ht : IsPullback t G.X.hom H.X.hom f)

include ht in
/-- A point of `G`, as a point of `H`. -/
noncomputable def dnPt {T : Over P'} (a : T ⟶ G.X) : (Over.map f).obj T ⟶ H.X :=
  Over.homMk (a.left ≫ t) (by rw [Category.assoc, ht.w, reassoc_of% (Over.w a)]; rfl)

lemma comp_dnPt {T T' : Over P'} (h : T' ⟶ T) (a : T ⟶ G.X) : (Over.map f).map h ≫ dnPt ht a = dnPt ht (h ≫ a) :=
  Over.OverMorphism.ext (Category.assoc _ _ _).symm

/-- The points of `G` are the points of `H`. -/
noncomputable def dnEquiv (T : Over P') : (T ⟶ G.X) ≃ ((Over.map f).obj T ⟶ H.X) where
  toFun := dnPt ht
  invFun x := Over.homMk (ht.lift x.left T.hom (Over.w x)) (ht.lift_snd _ _ _)
  left_inv a := Over.OverMorphism.ext (ht.hom_ext (ht.lift_fst _ _ _) ((ht.lift_snd _ _ _).trans (Over.w a).symm))
  right_inv _ := Over.OverMorphism.ext (ht.lift_fst _ _ _)

/-- A cartesian square which is compatible with the group laws is a base change of group schemes. -/
noncomputable def isoOfSquare (hmul : ∀ ⦃T : Over P'⦄ (a b : T ⟶ G.X), dnPt ht (a * b) = dnPt ht a * dnPt ht b) :
    G ≅ (baseChange f).obj H :=
  yonedaGrpFullyFaithful.preimageIso (NatIso.ofComponents (fun T ↦
    ((MulEquiv.mk' (dnEquiv ht T.unop) (hmul (T := T.unop))).trans (pointsMulEquiv f H.X T.unop).symm).toGrpIso) fun {T T'} h ↦ by
      ext a
      refine (pointsMulEquiv f H.X T'.unop).injective ?_
      change pointsMulEquiv f H.X T'.unop ((pointsMulEquiv f H.X T'.unop).symm (dnPt ht (h.unop ≫ a))) =
        pointsMulEquiv f H.X T'.unop (h.unop ≫ (pointsMulEquiv f H.X T.unop).symm (dnPt ht a))
      rw [MulEquiv.apply_symm_apply, pointsMulEquiv_comp, MulEquiv.apply_symm_apply]
      exact (comp_dnPt ht h.unop a).symm)

end Square

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E} (hc : IsLimit c) {j : I}

/-- A member of the system, as a scheme over `E j`. -/
noncomputable abbrev stage (E : I ⥤ Scheme.{u}) {j : I} (l : Over j) : Over (E.obj j) := Over.mk (E.map l.hom)

/-- The limit, as a scheme over `E j`. -/
noncomputable abbrev stageInf (c : Cone E) (j : I) : Over (E.obj j) := Over.mk (c.π.app j)

/-- The transition maps. -/
noncomputable abbrev stageMap (E : I ⥤ Scheme.{u}) {j : I} {l k : Over j} (g : l ⟶ k) : stage E l ⟶ stage E k :=
  Over.homMk (E.map g.left) (by
    change E.map g.left ≫ E.map k.hom = E.map l.hom
    rw [← E.map_comp, Over.w g])

/-- The projections of the limit. -/
noncomputable abbrev stagePi (c : Cone E) {j : I} (l : Over j) : stageInf c j ⟶ stage E l := Over.homMk (c.π.app l.left) (c.w l.hom)

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] in
lemma stagePi_stageMap {l k : Over j} (g : l ⟶ k) : stagePi c l ≫ stageMap E g = stagePi c k := Over.OverMorphism.ext (c.w g.left)

include hc in
/-- EGA IV 8.8.2 (i), existence: let `X` be quasi-compact and quasi-separated over `E j`, and `Y` locally of finite presentation. Every morphism
`X × c.pt ⟶ Y` comes from a morphism `X × E l ⟶ Y`. -/
theorem stageHom_exists {X Y : Over (E.obj j)} [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom]
    (f : X ⊗ stageInf c j ⟶ Y) : ∃ (l : Over j) (b : X ⊗ stage E l ⟶ Y), (X ◁ stagePi c l) ≫ b = f := by
  obtain ⟨l, b, hb, hb'⟩ := Scheme.exists_hom_of_isPullback hc (p₁ := X.hom) Y.hom (IsPullback.of_hasPullback X.hom (c.π.app j)) f.left
    ((Over.w f).trans (Over.w (snd X (stageInf c j))).symm)
  refine ⟨l, Over.homMk b (hb.trans (Over.w (snd X (stage E l)))), Over.OverMorphism.ext ?_⟩
  refine Eq.trans ?_ hb'
  change (X ◁ stagePi c l).left ≫ b = _
  congr 1

include hc in
/-- EGA IV 8.8.2 (i), uniqueness. -/
theorem stageHom_unique {X Y : Over (E.obj j)} [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFiniteType Y.hom] {k : Over j}
    (b b' : X ⊗ stage E k ⟶ Y) (h : (X ◁ stagePi c k) ≫ b = (X ◁ stagePi c k) ≫ b') :
    ∃ (l : Over j) (g : l ⟶ k), (X ◁ stageMap E g) ≫ b = (X ◁ stageMap E g) ≫ b' := by
  have hπ : (Scheme.baseChangeConeOver (IsPullback.of_hasPullback X.hom (c.π.app j))).π.app k = (X ◁ stagePi c k).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact congrArg (·.left) (whiskerLeft_fst X (stagePi c k)).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      exact congrArg (·.left) (whiskerLeft_snd X (stagePi c k)).symm
  obtain ⟨l, g, hg⟩ := Scheme.exists_map_comp_eq_of_isPullback hc (p₁ := X.hom) Y.hom (IsPullback.of_hasPullback X.hom (c.π.app j))
    (k := k) b.left b'.left ((Over.w b).trans (Over.w (snd X (stage E k))).symm) ((Over.w b').trans (Over.w (snd X (stage E k))).symm)
    (by rw [hπ]; exact congrArg (·.left) h)
  refine ⟨l, g, Over.OverMorphism.ext ?_⟩
  have hm : (Scheme.baseChangeDiagramOver E X.hom).map g = (X ◁ stageMap E g).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans ?_)
      exact congrArg (·.left) (whiskerLeft_fst X (stageMap E g)).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      exact congrArg (·.left) (whiskerLeft_snd X (stageMap E g)).symm
  rw [hm] at hg
  exact hg

section Law

variable {X : Over (E.obj j)} [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation X.hom]

instance quasiCompact_tensor {S : Scheme.{u}} {X Y : Over S} [QuasiCompact X.hom] [QuasiCompact Y.hom] : QuasiCompact (X ⊗ Y).hom :=
  inferInstanceAs (QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom))

instance quasiSeparated_tensor {S : Scheme.{u}} {X Y : Over S} [QuasiSeparated X.hom] [QuasiSeparated Y.hom] :
    QuasiSeparated (X ⊗ Y).hom :=
  inferInstanceAs (QuasiSeparated (pullback.fst X.hom Y.hom ≫ X.hom))

include hc in
/-- A law over the limit which satisfies the axioms of a group comes from such a law over a member of the system. -/
theorem exists_law {L : ParamLaw X (stageInf c j)} (hL : L.IsGroup) :
    ∃ (l : Over j) (L' : ParamLaw X (stage E l)), L'.IsGroup ∧ L'.res (stagePi c l) = L := by
  have h1 : QuasiCompact (𝟙_ (Over (E.obj j))).hom := inferInstanceAs (QuasiCompact (𝟙 _))
  have h2 : QuasiSeparated (𝟙_ (Over (E.obj j))).hom := inferInstanceAs (QuasiSeparated (𝟙 _))
  obtain ⟨l₁, m, hm⟩ := stageHom_exists hc L.mul
  obtain ⟨l₂, e, he⟩ := stageHom_exists hc (X := 𝟙_ _) (snd _ _ ≫ L.one)
  obtain ⟨l₃, i, hi⟩ := stageHom_exists hc L.inv
  -- a common index
  let l₁₂ := IsCofiltered.min l₁ l₂
  let l₀ := IsCofiltered.min l₁₂ l₃
  let g₁ : l₀ ⟶ l₁ := IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToLeft _ _
  let g₂ : l₀ ⟶ l₂ := IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToRight _ _
  let g₃ : l₀ ⟶ l₃ := IsCofiltered.minToRight _ _
  let L₀ : ParamLaw X (stage E l₀) :=
    { mul := ((X ⊗ X) ◁ stageMap E g₁) ≫ m
      one := lift (toUnit _) (stageMap E g₂) ≫ e
      inv := (X ◁ stageMap E g₃) ≫ i }
  have hL₀ : L₀.res (stagePi c l₀) = L := by
    have e1 : ((X ⊗ X) ◁ stagePi c l₀) ≫ ((X ⊗ X) ◁ stageMap E g₁) ≫ m = L.mul := by
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stagePi_stageMap, hm]
    have e2 : stagePi c l₀ ≫ lift (toUnit _) (stageMap E g₂) ≫ e = L.one := by
      have h3 : stagePi c l₀ ≫ lift (toUnit _) (stageMap E g₂) = lift (toUnit _) (𝟙 _) ≫ (𝟙_ _ ◁ stagePi c l₂) := by
        refine CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) ?_
        rw [Category.assoc, lift_snd, stagePi_stageMap, Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
      rw [← Category.assoc, h3, Category.assoc, he, lift_snd_assoc, Category.id_comp]
    have e3 : (X ◁ stagePi c l₀) ≫ (X ◁ stageMap E g₃) ≫ i = L.inv := by
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stagePi_stageMap, hi]
    cases L
    exact ParamLaw.mk.injEq .. ▸ ⟨e1, e2, e3⟩
  -- the restrictions to lower members
  have hres {k : Over j} (g : k ⟶ l₀) : (L₀.res (stageMap E g)).res (stagePi c k) = L := by
    rw [← hL₀]
    simp only [ParamLaw.res, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stagePi_stageMap]
  -- the axioms hold at lower members
  have hassoc : ((((X ⊗ X) ⊗ X) ◁ stagePi c l₀) ≫ L₀.assocL) = (((X ⊗ X) ⊗ X) ◁ stagePi c l₀) ≫ L₀.assocR := by
    have := hL.assoc (snd ((X ⊗ X) ⊗ X) (stageInf c j)) (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _)
    rw [← hL₀] at this
    simpa [ParamLaw.assocL, ParamLaw.assocR, ParamLaw.comp_mulPt, ParamLaw.res_mulPt] using this
  have hone : (X ◁ stagePi c l₀) ≫ L₀.mulPt (snd X _) (L₀.onePt (snd X _)) (fst X _) = (X ◁ stagePi c l₀) ≫ fst X _ := by
    have := hL.one_mul (snd X (stageInf c j)) (fst _ _)
    rw [← hL₀] at this
    simpa [ParamLaw.comp_mulPt, ParamLaw.res_mulPt, ParamLaw.comp_onePt, ParamLaw.res_onePt] using this
  have hinv : (X ◁ stagePi c l₀) ≫ L₀.mulPt (snd X _) (L₀.invPt (snd X _) (fst X _)) (fst X _) =
      (X ◁ stagePi c l₀) ≫ L₀.onePt (snd X _) := by
    have := hL.inv_mul (snd X (stageInf c j)) (fst _ _)
    rw [← hL₀] at this
    simpa [ParamLaw.comp_mulPt, ParamLaw.res_mulPt, ParamLaw.comp_onePt, ParamLaw.res_onePt, ParamLaw.comp_invPt, ParamLaw.res_invPt]
      using this
  obtain ⟨k₁, a₁, ha₁⟩ := stageHom_unique hc _ _ hassoc
  obtain ⟨k₂, a₂, ha₂⟩ := stageHom_unique hc _ _ hone
  obtain ⟨k₃, a₃, ha₃⟩ := stageHom_unique hc _ _ hinv
  -- a common index
  obtain ⟨k₄, b₁, b₂, hb⟩ := IsCofiltered.cospan a₁ a₂
  obtain ⟨k, d, b₃, hd⟩ := IsCofiltered.cospan (b₁ ≫ a₁) a₃
  let g : k ⟶ l₀ := d ≫ b₁ ≫ a₁
  have hg2 : g = (d ≫ b₂) ≫ a₂ := by rw [Category.assoc, ← hb]
  have hg3 : g = b₃ ≫ a₃ := hd
  have hmap {a b d' : Over j} (x : a ⟶ b) (y : b ⟶ d') : stageMap E (x ≫ y) = stageMap E x ≫ stageMap E y :=
    Over.OverMorphism.ext (E.map_comp _ _)
  have key {Y : Over (E.obj j)} {k' : Over j} {f f' : Y ⊗ stage E l₀ ⟶ X} (a : k' ⟶ l₀) (b : k ⟶ k') (e : g = b ≫ a)
      (h : (Y ◁ stageMap E a) ≫ f = (Y ◁ stageMap E a) ≫ f') : (Y ◁ stageMap E g) ≫ f = (Y ◁ stageMap E g) ≫ f' := by
    rw [e, hmap, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]
  refine ⟨k, L₀.res (stageMap E g), ParamLaw.isGroup_of_universal _ ?_ ?_ ?_, hres g⟩
  · have := key a₁ (d ≫ b₁) (Category.assoc _ _ _).symm ha₁
    simpa [ParamLaw.assocL, ParamLaw.assocR, ParamLaw.comp_mulPt, ParamLaw.res_mulPt] using this
  · have := key a₂ (d ≫ b₂) hg2 ha₂
    simpa [ParamLaw.comp_mulPt, ParamLaw.res_mulPt, ParamLaw.comp_onePt, ParamLaw.res_onePt] using this
  · have := key a₃ b₃ hg3 ha₃
    simpa [ParamLaw.comp_mulPt, ParamLaw.res_mulPt, ParamLaw.comp_onePt, ParamLaw.res_onePt, ParamLaw.comp_invPt, ParamLaw.res_invPt]
      using this

end Law

section Model

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] in
/-- The square of the base changes of `X` to the limit and to a member of the system. -/
lemma isPullback_stage {X : Over (E.obj j)} {G : Over c.pt} {e : G.left ⟶ X.left} (he : IsPullback e G.hom X.hom (c.π.app j)) (l : Over j) :
    IsPullback (pullback.lift e (G.hom ≫ c.π.app l.left) (by rw [he.w, Category.assoc, c.w l.hom])) G.hom
      (pullback.snd X.hom (E.map l.hom)) (c.π.app l.left) := by
  have s : IsPullback e G.hom X.hom (c.π.app l.left ≫ E.map l.hom) := by rwa [c.w l.hom]
  exact IsPullback.of_right (h₁₁ := pullback.lift e (G.hom ≫ c.π.app l.left) (by rw [he.w, Category.assoc, c.w l.hom]))
    (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom (E.map l.hom))

include hc in
/-- SGA 3 VI_B 10.3: every group scheme of finite presentation over the limit is the base change of a group scheme of finite presentation over a
member of the system. -/
theorem exists_grp_model (G : Grp (Over c.pt)) [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] :
    ∃ (i : I) (G' : Grp (Over (E.obj i))), LocallyOfFinitePresentation G'.X.hom ∧ QuasiCompact G'.X.hom ∧ QuasiSeparated G'.X.hom ∧
      Nonempty (G ≅ (baseChange (c.π.app i)).obj G') := by
  obtain ⟨j, Xj, qj, e, h1, h2, h3, he⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc G.X.hom
  let X : Over (E.obj j) := Over.mk qj
  have i1 : LocallyOfFinitePresentation X.hom := h1
  have i2 : QuasiCompact X.hom := h2
  have i3 : QuasiSeparated X.hom := h3
  have he' : IsPullback e G.X.hom X.hom (c.π.app j) := he
  obtain ⟨l, L', hL', hres⟩ := exists_law hc (L := ParamLaw.ofGrp (P := c.pt) (q := c.π.app j) (X := X) (G := G.X) (r := e) he')
    (ParamLaw.isGroup_ofGrp (P := c.pt) (q := c.π.app j) (X := X) (G := G.X) (r := e) he')
  let G₁ : Over (E.obj l.left) := Over.mk (pullback.snd X.hom (E.map l.hom))
  have hr : IsPullback (pullback.fst X.hom (E.map l.hom)) G₁.hom X.hom (E.map l.hom) := IsPullback.of_hasPullback _ _
  let _ : GrpObj G₁ := ParamLaw.grpObj hr hL'
  let G' : Grp (Over (E.obj l.left)) := Grp.mk G₁
  refine ⟨l.left, G', inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.hom (E.map l.hom))),
    inferInstanceAs (QuasiCompact (pullback.snd X.hom (E.map l.hom))),
    inferInstanceAs (QuasiSeparated (pullback.snd X.hom (E.map l.hom))), ⟨isoOfSquare (H := G') (isPullback_stage (c := c) (X := X) (G := G.X) (e := e) he' l) ?_⟩⟩
  intro T a b
  let t := isPullback_stage (c := c) (X := X) (G := G.X) (e := e) he' l
  refine Over.OverMorphism.ext (hr.hom_ext ?_ ?_)
  · -- the product in `G`
    let x (a : T ⟶ G.X) : (Over.map (c.π.app j)).obj T ⟶ X :=
      Over.homMk (a.left ≫ e) (by rw [Category.assoc, he'.w, reassoc_of% (Over.w a)]; rfl)
    have hx (a : T ⟶ G.X) : squareUp (P := c.pt) (q := c.π.app j) he' (mapPt (c.π.app j) T) (x a) = a :=
      Over.OverMorphism.ext (he'.hom_ext (he'.lift_fst _ _ _) ((he'.lift_snd _ _ _).trans (Over.w a).symm))
    have e1 : (a * b).left ≫ e = ((ParamLaw.ofGrp (P := c.pt) (q := c.π.app j) (X := X) (G := G.X) (r := e) he').mulPt (mapPt (c.π.app j) T) (x a) (x b)).left := by
      rw [ParamLaw.ofGrp_mulPt, hx, hx]
      rfl
    -- the product in `G'`
    have e2 := ParamLaw.grpObj_mul hr hL' (dnPt (H := G') t a) (dnPt (H := G') t b)
    let k : (Over.map (c.π.app j)).obj T ⟶ (Over.map (E.map l.hom)).obj ((Over.map (c.π.app l.left)).obj T) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ (T.hom ≫ c.π.app l.left) ≫ E.map l.hom = T.hom ≫ c.π.app j
      rw [Category.id_comp, Category.assoc, c.w l.hom])
    have hk : k ≫ mapPt (E.map l.hom) ((Over.map (c.π.app l.left)).obj T) = mapPt (c.π.app j) T ≫ stagePi c l :=
      Over.OverMorphism.ext (Category.id_comp _)
    have hxk (a : T ⟶ G.X) : x a = k ≫ (Over.homMk ((dnPt (H := G') t a).left ≫ pullback.fst X.hom (E.map l.hom)) (by
        rw [Category.assoc, hr.w, reassoc_of% (Over.w (dnPt (H := G') t a))]; rfl) :
        (Over.map (E.map l.hom)).obj ((Over.map (c.π.app l.left)).obj T) ⟶ X) := by
      refine Over.OverMorphism.ext ?_
      change a.left ≫ e = 𝟙 _ ≫ (a.left ≫ pullback.lift e _ _) ≫ pullback.fst _ _
      rw [Category.id_comp, Category.assoc, pullback.lift_fst]
    have e3 : ((dnPt (H := G') t (a * b)).left ≫ pullback.fst X.hom (E.map l.hom)) = (a * b).left ≫ e := by
      change ((a * b).left ≫ pullback.lift e _ _) ≫ pullback.fst _ _ = _
      rw [Category.assoc, pullback.lift_fst]
    refine e3.trans (e1.trans (Eq.trans ?_ e2.symm))
    rw [← hres, ParamLaw.res_mulPt, hxk a, hxk b, ← hk, ← ParamLaw.comp_mulPt]
    exact Category.id_comp _
  · exact (Over.w (dnPt (H := G') t (a * b))).trans (Over.w (dnPt (H := G') t a * dnPt (H := G') t b)).symm

end Model

end AlgebraicGeometry.GroupScheme
