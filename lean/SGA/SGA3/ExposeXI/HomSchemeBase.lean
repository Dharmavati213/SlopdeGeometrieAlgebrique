/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.SmoothLifting
import SGA.SGA3.ExposeXI.HomScheme
import SGA.SGA3.ExposeXI.Preliminaries
import StacksFrontier.AlgebraicGeometry.Curves.NodeQuadraticAlgebra.SeparableTower

/-!
# SGA 3, Exposé XI, 4.2 over a locally noetherian base, and 5.8 b)

* `pullSections`: homomorphisms over an `S'`-scheme between the base changes to `S'`, as homomorphisms over an `S`-scheme.
* `exists_homScheme`: 4.2 for a diagonalizable group `H` of finite type, over a locally noetherian base `S`. The functor `Hom(H, G)` is represented by
  a smooth and separated scheme over `S`, if `G` is smooth and affine over `S`.
* `exists_etale_lift_hom`: 5.8 b) for such an `H`. A homomorphism `H_s ⟶ G_s` of the fibres at a point `s` extends to an étale neighbourhood of `s`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXI

variable {S S' : Scheme.{u}} {H G : Grp (Over S)}

section Transfer

variable (q : S' ⟶ S) {T T' : Over S'}

/-- An `S`-scheme over an `S'`-scheme `T`, as an `S'`-scheme. -/
noncomputable abbrev upOver {Z : Over S} (f : Z ⟶ (Over.map q).obj T) : Over S' := Over.mk (f.left ≫ T.hom)

/-- The comparison with the given scheme. -/
noncomputable def upIso {Z : Over S} (f : Z ⟶ (Over.map q).obj T) : (Over.map q).obj (upOver q f) ≅ Z :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Z.hom = (f.left ≫ T.hom) ≫ q
    rw [Category.id_comp, Category.assoc, ← Over.w f]
    rfl)

/-- The map to `T` over `S'`. -/
noncomputable abbrev upHom {Z : Over S} (f : Z ⟶ (Over.map q).obj T) : upOver q f ⟶ T := Over.homMk f.left rfl

lemma map_upHom {Z : Over S} (f : Z ⟶ (Over.map q).obj T) : (Over.map q).map (upHom q f) = (upIso q f).hom ≫ f :=
  Over.OverMorphism.ext (Category.id_comp _).symm

/-- A map of `S`-schemes over `T`, over `S'`. -/
noncomputable abbrev upMap {Z Z' : Over S} (f : Z ⟶ (Over.map q).obj T) (h : Z' ⟶ Z) : upOver q (h ≫ f) ⟶ upOver q f :=
  Over.homMk h.left (Category.assoc _ _ _).symm

lemma inv_map_upMap {Z Z' : Over S} (f : Z ⟶ (Over.map q).obj T) (h : Z' ⟶ Z) :
    (upIso q (h ≫ f)).inv ≫ (Over.map q).map (upMap q f h) = h ≫ (upIso q f).inv :=
  Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma map_upMap {Z Z' : Over S} (f : Z ⟶ (Over.map q).obj T) (h : Z' ⟶ Z) :
    (Over.map q).map (upMap q f h) ≫ (upIso q f).hom = (upIso q (h ≫ f)).hom ≫ h :=
  Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The value of a homomorphism over `T` at a point of `H` with values in a `T`-scheme over `S`. -/
noncomputable def pullVal (ψ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T) {Z : Over S}
    (f : Z ⟶ (Over.map q).obj T) (x : Z ⟶ H.X) : (Over.map q).obj (upOver q f) ⟶ G.X :=
  GroupScheme.pointsMulEquiv q G.X (upOver q f)
    (ψ.app (upHom q f) ((GroupScheme.pointsMulEquiv q H.X (upOver q f)).symm ((upIso q f).hom ≫ x)))

variable (ψ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T)

/-- The value, on a comparison of `S'`-schemes. -/
lemma pullVal_eq {Z : Over S} (f : Z ⟶ (Over.map q).obj T) (x : Z ⟶ H.X) {W : Over S'} (a : W ⟶ upOver q f) (w : W ⟶ T)
    (hw : a ≫ upHom q f = w) (y : (Over.map q).obj W ⟶ H.X) (hy : (Over.map q).map a ≫ (upIso q f).hom ≫ x = y) :
    (Over.map q).map a ≫ pullVal q ψ f x = GroupScheme.pointsMulEquiv q G.X W (ψ.app w ((GroupScheme.pointsMulEquiv q H.X W).symm y)) := by
  subst hw hy
  refine (GroupScheme.pointsMulEquiv_comp q G.X a _).symm.trans ?_
  refine congrArg (GroupScheme.pointsMulEquiv q G.X W) ((HomSections.app_comp ψ (upHom q f) a _).symm.trans ?_)
  refine congrArg (ψ.app _) ((GroupScheme.pointsMulEquiv q H.X W).injective ?_)
  refine (GroupScheme.pointsMulEquiv_comp q H.X a _).trans (Eq.trans ?_ (MulEquiv.apply_symm_apply _ _).symm)
  rw [MulEquiv.apply_symm_apply]

/-- A homomorphism over `T` between the base changes to `S'`, as a homomorphism over `T` regarded as an `S`-scheme. -/
noncomputable def pullSections : HomSections H G ((Over.map q).obj T) :=
  HomSections.mk' (fun Z f x ↦ (upIso q f).inv ≫ pullVal q ψ f x)
    (fun Z f x y ↦ by
      rw [← MonObj.comp_mul]
      refine congrArg ((upIso q f).inv ≫ ·) ?_
      refine Eq.trans ?_ (map_mul (GroupScheme.pointsMulEquiv q G.X (upOver q f)) _ _)
      refine congrArg (GroupScheme.pointsMulEquiv q G.X (upOver q f)) ?_
      refine Eq.trans ?_ (HomSections.app_mul ψ _ _ _)
      refine congrArg (ψ.app (upHom q f)) ?_
      rw [MonObj.comp_mul]
      exact map_mul (GroupScheme.pointsMulEquiv q H.X (upOver q f)).symm _ _)
    (fun Z Z' f h x ↦ by
      rw [← Category.assoc, ← inv_map_upMap, Category.assoc]
      refine congrArg ((upIso q (h ≫ f)).inv ≫ ·) ?_
      refine (pullVal_eq q ψ f x (upMap q f h) (upHom q (h ≫ f)) rfl _ ?_).symm
      rw [← Category.assoc, map_upMap, Category.assoc])

lemma pullSections_app {Z : Over S} (f : Z ⟶ (Over.map q).obj T) (x : Z ⟶ H.X) :
    (pullSections q ψ).app f x = (upIso q f).inv ≫ pullVal q ψ f x := rfl

lemma res_pullSections (h : T' ⟶ T) : (pullSections q ψ).res ((Over.map q).map h) = pullSections q (ψ.res h) := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  -- the two `S'`-schemes have the same underlying scheme
  let a : upOver q f ⟶ upOver q (f ≫ (Over.map q).map h) := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (f.left ≫ h.left) ≫ T.hom = f.left ≫ T'.hom
    rw [Category.id_comp, Category.assoc, Over.w h])
  have ha : (Over.map q).map a ≫ (upIso q (f ≫ (Over.map q).map h)).hom = (upIso q f).hom :=
    Over.OverMorphism.ext (Category.id_comp _)
  have ha2 : (upIso q f).inv ≫ (Over.map q).map a = (upIso q (f ≫ (Over.map q).map h)).inv :=
    Over.OverMorphism.ext (Category.id_comp _)
  have ha' : a ≫ upHom q (f ≫ (Over.map q).map h) = upHom q f ≫ h := Over.OverMorphism.ext (Category.id_comp _)
  rw [HomSections.res_app, pullSections_app, pullSections_app, ← ha2, Category.assoc]
  refine congrArg ((upIso q f).inv ≫ ·) ?_
  exact pullVal_eq q ψ (f ≫ (Over.map q).map h) x a _ ha' _ (by rw [← Category.assoc, ha])

lemma pullSections_pushSections {T₀ : Over S} (d : (Over.map q).obj T ⟶ T₀) (φ : HomSections H G T₀) :
    pullSections q (pushSections q d φ) = φ.res d := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  have h1 : pullVal q (pushSections q d φ) f x = φ.app ((Over.map q).map (upHom q f) ≫ d) ((upIso q f).hom ≫ x) :=
    (MulEquiv.apply_symm_apply _ _).trans (congrArg (φ.app _) (MulEquiv.apply_symm_apply _ _))
  rw [pullSections_app, h1, map_upHom, Category.assoc, HomSections.app_comp, Iso.inv_hom_id_assoc]
  rfl

variable {ψ} in
lemma pullSections_injective {ψ' : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T}
    (h : pullSections q ψ = pullSections q ψ') : ψ = ψ' := by
  refine HomSections.ext_app fun Z f x ↦ (GroupScheme.pointsMulEquiv q G.X Z).injective ?_
  -- the value of `pullSections q χ` at a point of `Z`
  have key (χ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T) :
      (pullSections q χ).app ((Over.map q).map f) (GroupScheme.pointsMulEquiv q H.X Z x) = GroupScheme.pointsMulEquiv q G.X Z (χ.app f x) := by
    let a : Z ⟶ upOver q ((Over.map q).map f) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ f.left ≫ T.hom = Z.hom
      rw [Category.id_comp, Over.w f])
    have ha : (Over.map q).map a = (upIso q ((Over.map q).map f)).inv := Over.OverMorphism.ext rfl
    have ha' : a ≫ upHom q ((Over.map q).map f) = f := Over.OverMorphism.ext (Category.id_comp _)
    rw [pullSections_app, ← ha]
    refine (pullVal_eq q χ ((Over.map q).map f) _ a f ha' (GroupScheme.pointsMulEquiv q H.X Z x) ?_).trans ?_
    · rw [ha, Iso.inv_hom_id_assoc]
    · refine congrArg (GroupScheme.pointsMulEquiv q G.X Z) (congrArg (χ.app f) ?_)
      exact MulEquiv.symm_apply_apply _ _
  rw [← key, ← key, h]

end Transfer

section Gluing

variable (q : S' ⟶ S) [IsOpenImmersion q]

/-- Let `q : S' ⟶ S` be an open immersion. If `Y` represents `Hom(H, G)` over `S'`, then `Y` is an open chart of `Hom(H, G)`. -/
lemma isOpenChart_pullSections {Y : Over S'} (y : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) Y)
    (hy : ∀ (T : Over S') (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T), ∃! f : T ⟶ Y, y.res f = φ) :
    IsOpenChart (F := homFunctor H G) (pullSections q y) := by
  intro T φ
  change HomSections H G T at φ
  let O : T.left.Opens := T.hom ⁻¹ᵁ q.opensRange
  have hO : Set.range (O.ι ≫ T.hom) ⊆ Set.range q := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let T₁ : Over S' := Over.mk (IsOpenImmersion.lift q (O.ι ≫ T.hom) hO)
  have hT₁ : T₁.hom ≫ q = O.ι ≫ T.hom := IsOpenImmersion.lift_fac _ _ _
  let d : (Over.map q).obj T₁ ⟶ T := Over.homMk O.ι hT₁.symm
  obtain ⟨g, hg, -⟩ := hy T₁ (pushSections q d φ)
  let c : Over.mk (O.ι ≫ T.hom) ⟶ (Over.map q).obj T₁ := Over.homMk (𝟙 _) ((Category.id_comp _).trans hT₁)
  have hcd : c ≫ d = openIncl O := Over.OverMorphism.ext (Category.id_comp _)
  have hcg : (pullSections q y).res (c ≫ (Over.map q).map g) = φ.res (openIncl O) := by
    rw [res_comp, res_pullSections, hg, pullSections_pushSections, ← res_comp, hcd]
  refine ⟨O, c ≫ (Over.map q).map g, hcg, fun T' f g' hfg ↦ ?_⟩
  · have hfg' : (pullSections q y).res g' = φ.res f := hfg
    have hw : (g'.left ≫ Y.hom) ≫ q = f.left ≫ T.hom := by
      rw [Category.assoc]
      exact (Over.w g').trans (Over.w f).symm
    have hr : Set.range f.left ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine ⟨(g'.left ≫ Y.hom) t, ?_⟩
      rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
    let l : T'.left ⟶ (O : Scheme.{u}) := IsOpenImmersion.lift O.ι f.left hr
    have hl : l ≫ O.ι = f.left := IsOpenImmersion.lift_fac _ _ _
    let f' : T' ⟶ Over.mk (O.ι ≫ T.hom) := Over.homMk l (by
      change l ≫ O.ι ≫ T.hom = _
      rw [← Category.assoc, hl, Over.w f])
    have hf' : f' ≫ openIncl O = f := Over.OverMorphism.ext hl
    refine ⟨f', hf', ?_⟩
    -- `T'` as an `S'`-scheme
    let T'' : Over S' := Over.mk (g'.left ≫ Y.hom)
    let a : T'' ⟶ Y := Over.homMk g'.left rfl
    let b : T'' ⟶ Y := Over.homMk (l ≫ g.left) (by
      rw [← cancel_mono q]
      change ((l ≫ g.left) ≫ Y.hom) ≫ q = (g'.left ≫ Y.hom) ≫ q
      have h1 : (l ≫ g.left) ≫ Y.hom = l ≫ T₁.hom := (Category.assoc _ _ _).trans (congrArg (l ≫ ·) (Over.w g))
      have h2 : (l ≫ T₁.hom) ≫ q = f.left ≫ T.hom := (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hT₁).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) hl)))
      exact (congrArg (· ≫ q) h1).trans (h2.trans hw.symm))
    let e : (Over.map q).obj T'' ⟶ T' := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ T'.hom = (g'.left ≫ Y.hom) ≫ q
      rw [Category.id_comp, hw, Over.w f])
    have hea : (Over.map q).map a = e ≫ g' := Over.OverMorphism.ext (Category.id_comp _).symm
    have heb : (Over.map q).map b = e ≫ f' ≫ c ≫ (Over.map q).map g := Over.OverMorphism.ext (by
      change l ≫ g.left = 𝟙 _ ≫ l ≫ 𝟙 _ ≫ g.left
      rw [Category.id_comp, Category.id_comp])
    have h1 : (pullSections q y).res ((Over.map q).map a) = (φ.res f).res e := by
      rw [hea, res_comp, hfg']
    have h2 : (pullSections q y).res ((Over.map q).map b) = (φ.res f).res e := by
      rw [heb]
      refine (res_comp _ e _).trans (congrArg (HomSections.res e) ((res_comp _ f' _).trans ((congrArg (HomSections.res f') hcg).trans ?_)))
      rw [← res_comp, hf']
    have hab : a = b := (hy T'' (y.res a)).unique rfl (pullSections_injective q (by
      rw [← res_pullSections, ← res_pullSections, h1, h2])).symm.symm
    refine Over.OverMorphism.ext ?_
    have h1 : g'.left = l ≫ g.left := congrArg CommaMorphism.left hab
    change l ≫ 𝟙 _ ≫ g.left = g'.left
    rw [Category.id_comp, h1]

end Gluing

section Transport

variable {H₁ G₁ : Grp (Over S)} {T : Over S}

/-- A homomorphism over `T`, transported along isomorphisms. -/
noncomputable def transSections (eH : H ≅ H₁) (eG : G ≅ G₁) (φ : HomSections H G T) : HomSections H₁ G₁ T :=
  postcompSections eG.hom (precompSections eH.inv φ)

lemma res_transSections (eH : H ≅ H₁) (eG : G ≅ G₁) {T' : Over S} (f : T' ⟶ T) (φ : HomSections H G T) :
    (transSections eH eG φ).res f = transSections eH eG (φ.res f) := rfl

lemma transSections_symm (eH : H ≅ H₁) (eG : G ≅ G₁) (φ : HomSections H G T) : transSections eH.symm eG.symm (transSections eH eG φ) = φ := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  have h1 : eH.hom.hom.hom ≫ eH.inv.hom.hom = 𝟙 _ := congr(($(eH.hom_inv_id)).hom.hom)
  have h2 : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  change (φ.app f ((x ≫ eH.hom.hom.hom) ≫ eH.inv.hom.hom) ≫ eG.hom.hom.hom) ≫ eG.inv.hom.hom = φ.app f x
  rw [Category.assoc, Category.assoc, h1, h2, Category.comp_id, Category.comp_id]

/-- A scheme that represents `Hom(H₁, G₁)` represents `Hom(H, G)`, if the groups are isomorphic. -/
lemma existsUnique_transSections (eH : H ≅ H₁) (eG : G ≅ G₁) {Y : Over S} (y : HomSections H₁ G₁ Y)
    (hy : ∀ (T : Over S) (φ : HomSections H₁ G₁ T), ∃! f : T ⟶ Y, y.res f = φ) (T : Over S) (φ : HomSections H G T) :
    ∃! f : T ⟶ Y, (transSections eH.symm eG.symm y).res f = φ := by
  obtain ⟨f, hf, hf'⟩ := hy T (transSections eH eG φ)
  refine ⟨f, ?_, fun g hg ↦ hf' g ?_⟩
  · dsimp only
    rw [res_transSections, hf, transSections_symm]
  · dsimp only at hg ⊢
    rw [← hg, res_transSections]
    exact (transSections_symm eH.symm eG.symm (y.res g)).symm

end Transport

section Main

variable {M : Type u} [CommGroup M]

/-- 4.2 for a group isomorphic to `D(M)`, over a noetherian affine base. -/
lemma exists_homScheme_affine {R : CommRingCat.{u}} [IsNoetherianRing R] [Group.FG M] {H G : Grp (Over (Spec R))} (hH : IsSplitBy H M)
    [Smooth G.X.hom] [IsAffineHom G.X.hom] : ∃ (Y : Over (Spec R)) (y : HomSections H G Y), Smooth Y.hom ∧
      ∀ (T : Over (Spec R)) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  obtain ⟨eH⟩ := IsSplitBy.exists_specGrp_iso (R := R) hH
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := R) G
  have hiso : IsIso eG.inv.hom.hom.left := by
    have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
    exact inferInstanceAs (IsIso ((Over.forget (Spec R)).map eG.inv.hom.hom))
  have hsm : Smooth (specGrp R C).X.hom := by
    have h1 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp R C).X.hom := Over.w _
    rw [← h1]
    infer_instance
  have hft : Algebra.FiniteType R C := by
    have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
      have : LocallyOfFiniteType (specGrp R C).X.hom := inferInstance
      exact this
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
    exact (RingHom.finiteType_algebraMap (A := R) (B := C)).mp h1
  obtain ⟨Y, y, hY, -, hy⟩ := exists_homScheme_spec R C M
  exact ⟨Y, _, hY, existsUnique_transSections eH eG y hy⟩

/-- XI 4.2 for a diagonalizable group `H` of finite type (`H` isomorphic to `D(M)`, with `M` finitely generated), over a locally noetherian base `S`:
if `G` is a smooth affine group over `S`, the functor `Hom(H, G)` is represented by a scheme which is smooth and separated over `S`. (SGA: `H` is any
group of multiplicative type and of finite type, over any base.) -/
theorem exists_homScheme [IsLocallyNoetherian S] [Group.FG M] (hH : IsSplitBy H M) [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    ∃ (Y : Over S) (y : HomSections H G Y), Smooth Y.hom ∧ IsSeparated Y.hom ∧
      ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  have hmult : IsMultiplicativeType H := isMultiplicativeType_of_isDiagonalizable hH.isDiagonalizable
  let R (V : S.affineOpens) : CommRingCat.{u} := Γ(S, V.1)
  let q (V : S.affineOpens) : Spec (R V) ⟶ S := V.2.fromSpec
  have hR (V : S.affineOpens) : IsNoetherianRing (R V) := IsLocallyNoetherian.component_noetherian V
  have hSm (V : S.affineOpens) : Smooth ((GroupScheme.baseChange (q V)).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (q V)))
  have hAf (V : S.affineOpens) : IsAffineHom ((GroupScheme.baseChange (q V)).obj G).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (q V)))
  choose Y y hY hy using fun V : S.affineOpens ↦ exists_homScheme_affine (R := R V) (hH.baseChange (q V))
    (G := (GroupScheme.baseChange (q V)).obj G)
  have hsmall (T : (Over S)ᵒᵖ) : Small.{u} ((homFunctor H G).obj T) := small_homFunctor T
  have hchart (V : S.affineOpens) : IsOpenChart (F := homFunctor H G) (pullSections (q V) (y V)) := isOpenChart_pullSections (q V) (y V) (hy V)
  obtain ⟨Z, z, hz, hopen, hcov⟩ := exists_representing_of_charts (F := homFunctor H G) isSheaf_homFunctor
    (fun V : S.affineOpens ↦ (Over.map (q V)).obj (Y V)) (fun V ↦ pullSections (q V) (y V)) hchart fun T φ t ↦ by
      obtain ⟨_, ⟨V, hV, rfl⟩, htV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (T.hom t)) isOpen_univ
      let V' : S.affineOpens := ⟨V, hV⟩
      have hr : Set.range (T.left.fromSpecResidueField t ≫ T.hom) ⊆ Set.range (q V') := by
        rw [show Set.range (q V') = V from V'.2.range_fromSpec]
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Hom.comp_apply, T.left.fromSpecResidueField_apply]
        exact htV
      let W : Over (Spec (R V')) := Over.mk (IsOpenImmersion.lift (q V') (T.left.fromSpecResidueField t ≫ T.hom) hr)
      have hW : W.hom ≫ q V' = T.left.fromSpecResidueField t ≫ T.hom := IsOpenImmersion.lift_fac _ _ _
      let d : (Over.map (q V')).obj W ⟶ T := Over.homMk (T.left.fromSpecResidueField t) hW.symm
      let c : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ (Over.map (q V')).obj W := Over.homMk (𝟙 _) ((Category.id_comp _).trans hW)
      have hcd : c ≫ d = residuePoint t := Over.OverMorphism.ext (Category.id_comp _)
      obtain ⟨g, hg, -⟩ := hy V' W (pushSections (q V') d φ)
      refine ⟨V', c ≫ (Over.map (q V')).map g, ?_⟩
      change (pullSections (q V') (y V')).res (c ≫ (Over.map (q V')).map g) = HomSections.res (residuePoint t) φ
      rw [res_comp, res_pullSections, hg, pullSections_pushSections, ← res_comp, hcd]
  have hz' (T : Over S) (φ : HomSections H G T) : ∃! f : T ⟶ Z, HomSections.res f z = φ := by
    obtain ⟨f, hf⟩ := (hz T).2 φ
    exact ⟨f, hf, fun g hg ↦ (hz T).1 (hg.trans hf.symm)⟩
  -- `Z` is locally of finite presentation, since the charts are
  have hfp : LocallyOfFinitePresentation Z.hom := by
    choose j g x hx hg using hcov
    have hgo (p : Z.left) : IsOpenImmersion (g p).left := by
      obtain ⟨g', hg', h'⟩ := hopen (j p)
      have : g p = g' := (hz _).1 ((hg p).trans h'.symm)
      rw [this]
      exact hg'
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) (fun p : Z.left ↦ (g p).left.opensRange)
      (top_unique fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, x p, hx p⟩)).mpr fun p ↦ ?_
    have h1 : (g p).left.opensRange.ι ≫ Z.hom = (g p).left.isoOpensRange.inv ≫ ((Over.map (q (j p))).obj (Y (j p))).hom := by
      rw [← Over.w (g p), ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [h1]
    have := hY (j p)
    have h2 : LocallyOfFinitePresentation ((Over.map (q (j p))).obj (Y (j p))).hom :=
      inferInstanceAs (LocallyOfFinitePresentation ((Y (j p)).hom ≫ q (j p)))
    infer_instance
  have : IsSeparated G.X.hom := inferInstance
  exact ⟨Z, z, smooth_of_universal hmult z hz', isSeparated_of_universal hmult z hz', hz'⟩

/-- XI 1.10, for a rational point of the fibre: let `f : X ⟶ S` be smooth and separated, and `b` a point of `X` with values in the residue field
of `s ∈ S`, over `s`. There are an étale morphism `U ⟶ S`, a point of `U` over `s` with the same residue field, and a map `U ⟶ X` over `S` which
sends this point to `b`. -/
theorem exists_etale_of_rational_point {X : Scheme.{u}} (f : X ⟶ S) [Smooth f] [IsSeparated f] (s : S) (b : Spec (S.residueField s) ⟶ X)
    (hb : b ≫ f = S.fromSpecResidueField s) : ∃ (U : Scheme.{u}) (i : U ⟶ X) (c : Spec (S.residueField s) ⟶ U), Etale (i ≫ f) ∧ c ≫ i = b := by
  obtain ⟨x, hx⟩ : ∃ x : X, x = b (closedPoint (S.residueField s)) := ⟨_, rfl⟩
  have hfx : f x = s := by
    rw [hx, ← Scheme.Hom.comp_apply, hb, S.fromSpecResidueField_apply]
  subst hfx
  -- `b` factors through the residue field of `x`
  obtain ⟨r, hr⟩ := exists_comp_fromSpecResidueField (K := S.residueField (f x)) b hx.symm
  let := (f.residueFieldMap x).hom.toAlgebra
  have hret : r ≫ Spec.map (f.residueFieldMap x) = 𝟙 _ := by
    rw [← cancel_mono (S.fromSpecResidueField (f x)), Category.assoc, f.SpecMap_residueFieldMap_fromSpecResidueField x, ← Category.assoc, hr, hb,
      Category.id_comp]
  obtain ⟨ρ, rfl⟩ := Spec.map_surjective r
  have hret' : f.residueFieldMap x ≫ ρ = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj] at hret
    exact hret
  have hρ (y : S.residueField (f x)) : ρ.hom (algebraMap (S.residueField (f x)) (X.residueField x) y) = y := congr(($hret').hom y)
  have hsurj : Function.Surjective (algebraMap (S.residueField (f x)) (X.residueField x)) := fun y ↦
    ⟨ρ.hom y, ρ.hom.injective (hρ _)⟩
  have hsep : Algebra.IsSeparable (S.residueField (f x)) (X.residueField x) := ⟨fun y ↦ by
    obtain ⟨z, rfl⟩ := hsurj y
    exact isSeparable_algebraMap z⟩
  have hsep' : Algebra.IsSeparableExtension (S.residueField (f x)) (X.residueField x) :=
    Algebra.IsSeparableExtension.of_isSeparable _ _
  -- `x` is closed in its fibre, since it is the image of a section
  have hclosed : IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
    let b' : Spec (S.residueField (f x)) ⟶ f.fiber (f x) := pullback.lift b (𝟙 _) (by rw [hb, Category.id_comp])
    have h1 : b' ≫ f.fiberToSpecResidueField (f x) = 𝟙 _ := pullback.lift_snd _ _ _
    have h2 : IsSeparated (f.fiberToSpecResidueField (f x)) := inferInstanceAs (IsSeparated (pullback.snd f _))
    have h3 : IsClosedImmersion (b' ≫ f.fiberToSpecResidueField (f x)) := by
      rw [h1]
      infer_instance
    have h4 : IsClosedImmersion b' := IsClosedImmersion.of_comp b' (f.fiberToSpecResidueField (f x))
    have h6 : f.fiberι (f x) (b' (closedPoint (S.residueField (f x)))) = x := by
      have e : b' ≫ f.fiberι (f x) = b := pullback.lift_fst _ _ _
      exact ((Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun q : Spec (S.residueField (f x)) ⟶ X ↦ q (closedPoint (S.residueField (f x)))) e)).trans hx.symm
    have h7 : b' (closedPoint (S.residueField (f x))) = f.asFiber x :=
      (f.fiberι (f x)).isEmbedding.injective (h6.trans (f.fiberι_asFiber x).symm)
    have h5 : Set.range b' = {f.asFiber x} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, h7⟩, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hy : y = closedPoint (S.residueField (f x)) := Subsingleton.elim (α := PrimeSpectrum (S.residueField (f x))) _ _
      rw [hy]
      exact h7
    rw [← h5]
    exact b'.isClosedEmbedding.isClosed_range
  obtain ⟨U, i, z, hi, hz, het, -⟩ := exists_etale_subscheme f x (InfinitesimalLifting.smoothAt_of_smooth f x) hclosed hsep'
  subst hz
  -- the residue field of `z` is the one of `x`
  have hbij : Function.Bijective (i.residueFieldMap z).hom := by
    refine ⟨(i.residueFieldMap z).hom.injective, fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨y, rfl⟩ := i.stalkMap_surjective z y
    exact ⟨X.residue (i z) y, congr(($(Scheme.residue_residueFieldMap i z)).hom y)⟩
  let e := RingEquiv.ofBijective _ hbij
  let ε : U.residueField z ⟶ X.residueField (i z) := CommRingCat.ofHom (e.symm : U.residueField z →+* X.residueField (i z))
  have h1 : i.residueFieldMap z ≫ ε = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun y ↦ e.symm_apply_apply y)
  have hfac : Spec.map ε ≫ U.fromSpecResidueField z ≫ i = X.fromSpecResidueField (i z) := by
    rw [← i.SpecMap_residueFieldMap_fromSpecResidueField z, ← Spec.map_comp_assoc, h1, Spec.map_id, Category.id_comp]
  refine ⟨U, i, Spec.map ρ ≫ Spec.map ε ≫ U.fromSpecResidueField z, het, ?_⟩
  rw [Category.assoc, Category.assoc, hfac, hr]

/-- XI 5.8 b) for a diagonalizable group `H` of finite type over a locally noetherian base `S`: a homomorphism from `H` to a smooth affine group `G`
over the residue field of a point `s` extends to an étale neighbourhood `U` of `s`. Here `c` is a point of `U` over `s` with the same residue field, and
the homomorphism `φ` over `U` has the given value at `c`. (SGA: `H` is any group of multiplicative type and of finite type, and the base is any
scheme.) -/
theorem exists_etale_lift_hom [IsLocallyNoetherian S] [Group.FG M] (hH : IsSplitBy H M) [Smooth G.X.hom] [IsAffineHom G.X.hom] (s : S)
    (φ₀ : HomSections H G (Over.mk (S.fromSpecResidueField s))) : ∃ (U : Scheme.{u}) (f : U ⟶ S) (c : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk f)
      (φ : HomSections H G (Over.mk f)), Etale f ∧ φ.res c = φ₀ := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_homScheme (G := G) hH
  obtain ⟨x, hx, -⟩ := hy _ φ₀
  obtain ⟨U, i, c, het, hc⟩ := exists_etale_of_rational_point Y.hom s x.left (Over.w x)
  let i' : Over.mk (i ≫ Y.hom) ⟶ Y := Over.homMk i rfl
  let c' : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk (i ≫ Y.hom) := Over.homMk c (by
    change c ≫ i ≫ Y.hom = S.fromSpecResidueField s
    rw [← Category.assoc, hc]
    exact Over.w x)
  have hci : c' ≫ i' = x := Over.OverMorphism.ext hc
  exact ⟨U, i ≫ Y.hom, c', y.res i', het, by rw [← res_comp, hci, hx]⟩

end Main

end SGA.SGA3.ExposeXI
