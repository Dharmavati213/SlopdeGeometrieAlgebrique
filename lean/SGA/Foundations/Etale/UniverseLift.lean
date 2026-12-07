/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.BaseChange
import StacksFrontier.CategoryTheory.Adjunction.MatesChangeOfCategories
import StacksFrontier.CategoryTheory.Sites.SheafPullbackULift

/-!
# Étale sheaves of sets in the next universe

For a scheme `X` in universe `u`, the small étale site `X.Etale` is a large category, and sheaves
of sets on it can take values in `Type u` (as in `SGA.Foundations.Etale.Functoriality`) or in
`Type (u + 1)` (as in results stated for all sheaves on a large site). Raising the universe,
`Scheme.etaleSheafULift X : Sheaf X.smallEtaleTopology (Type u) ⥤ Sheaf X.smallEtaleTopology
(Type (u + 1))`, is fully faithful and commutes with direct images on the nose. We prove that it
commutes with inverse images: for every left adjoint `L'` of the direct image of `Type (u + 1)`
valued sheaves along `f`, the canonical morphism `L' (ULift F) ⟶ ULift (f^* F)` (the mate of the
identification of direct images) is an isomorphism (`Scheme.isIso_etalePullbackULiftMate_app`).

It follows that the base change morphism `g^* f_* F ⟶ f'_* h^* F` of a commutative square is an
isomorphism if and only if the base change morphism of `ULift F`, formed with any left adjoints of
the direct images of `Type (u + 1)` valued sheaves, is one
(`Scheme.isIso_etaleBaseChangeMap_app_iff_ulift`). This is how base change theorems proved for
`Type (u + 1)` valued sheaves are used for `Type u` valued sheaves.

## Implementation notes

The inverse image of `Type u` valued sheaves exists because the affine étale schemes form an
essentially small dense subsite. The object `L' (ULift F)` is isomorphic to a sheaf of the form
`ULift G` by `CategoryTheory.Functor.sheafPullbackULiftIso` (lifting the universe commutes with
pointwise left Kan extensions and with sheafification), applied to that subsite. That the
canonical morphism is then an isomorphism is formal
(`CategoryTheory.isIso_mateEquiv_symm_app_of_essImage`).
-/

universe u

open CategoryTheory Limits

namespace CategoryTheory

section Mates

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'} {ΦC : C ⥤ C'} {ΦD : D ⥤ D'}
  (adj : L ⊣ R) (adj' : L' ⊣ R')

/-- For the mate `τ : ΦC ⋙ L' ⟶ L ⋙ ΦD` of a 2-cell `σ : R ⋙ ΦC ⟶ ΦD ⋙ R'`, composition with
`τ` is the composite of the two adjunction bijections with `σ`. -/
lemma mateEquiv_symm_app_comp_map (σ : TwoSquare R ΦD ΦC R') (c : C) {d : D}
    (φ : L.obj c ⟶ d) :
    ((mateEquiv adj adj').symm σ).natTrans.app c ≫ ΦD.map φ =
      (adj'.homEquiv _ _).symm (ΦC.map (adj.homEquiv _ _ φ) ≫ σ.natTrans.app d) := by
  rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, Functor.map_comp, ← Category.assoc]
  have h := unit_mateEquiv adj adj' ((mateEquiv adj adj').symm σ) c
  rw [Equiv.apply_symm_apply] at h
  erw [← h]
  rw [Category.assoc, Category.assoc]
  congr 1
  exact (σ.natTrans.naturality φ).symm

/-- Let `L ⊣ R` and `L' ⊣ R'` be adjunctions, `ΦC` and `ΦD` fully faithful functors and
`σ : R ⋙ ΦC ≅ ΦD ⋙ R'`. If `L' (ΦC c)` is in the essential image of `ΦD`, then the canonical
morphism `L' (ΦC c) ⟶ ΦD (L c)` (the mate of `σ`) is an isomorphism. -/
theorem isIso_mateEquiv_symm_app_of_essImage [ΦC.Full] [ΦC.Faithful] [ΦD.Full] [ΦD.Faithful]
    (σ : TwoSquare R ΦD ΦC R') [IsIso σ.natTrans] (c : C)
    (hc : ΦD.essImage (L'.obj (ΦC.obj c))) :
    IsIso (((mateEquiv adj adj').symm σ).natTrans.app c) := by
  set τ : L'.obj (ΦC.obj c) ⟶ ΦD.obj (L.obj c) := ((mateEquiv adj adj').symm σ).natTrans.app c
  -- composition with `τ` is a bijection `(L c ⟶ d) ≃ (L' (ΦC c) ⟶ ΦD d)`
  have hinj : ∀ {d : D} (φ₁ φ₂ : L.obj c ⟶ d), τ ≫ ΦD.map φ₁ = τ ≫ ΦD.map φ₂ → φ₁ = φ₂ := by
    intro d φ₁ φ₂ h
    rw [mateEquiv_symm_app_comp_map, mateEquiv_symm_app_comp_map] at h
    exact (adj.homEquiv _ _).injective (ΦC.map_injective
      ((cancel_mono (σ.natTrans.app d)).mp ((adj'.homEquiv _ _).symm.injective h)))
  have hsurj : ∀ {d : D} (ψ : L'.obj (ΦC.obj c) ⟶ ΦD.obj d),
      ∃ φ : L.obj c ⟶ d, τ ≫ ΦD.map φ = ψ := by
    intro d ψ
    refine ⟨(adj.homEquiv _ _).symm (ΦC.preimage (adj'.homEquiv _ _ ψ ≫ inv (σ.natTrans.app d))),
      ?_⟩
    rw [mateEquiv_symm_app_comp_map]
    simp
  obtain ⟨d₀, ⟨e⟩⟩ := hc
  obtain ⟨φ, hφ⟩ := hsurj e.inv
  have h₁ : τ ≫ ΦD.map φ ≫ e.hom = 𝟙 _ := by rw [← Category.assoc, hφ, e.inv_hom_id]
  refine ⟨ΦD.map φ ≫ e.hom, h₁, ?_⟩
  obtain ⟨ρ, hρ⟩ := ΦD.map_surjective ((ΦD.map φ ≫ e.hom) ≫ τ)
  have : ρ = 𝟙 _ := hinj _ _ (by
    rw [hρ, ← Category.assoc, h₁, Category.id_comp, Functor.map_id, Category.comp_id])
  rw [← hρ, this]
  exact ΦD.map_id _

end Mates

end CategoryTheory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- Raising the universe of étale sheaves of sets: `F ↦ (W ↦ ULift (F W))`. -/
noncomputable abbrev etaleSheafULift (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (Type u) ⥤ Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  sheafCompose X.smallEtaleTopology uliftFunctor.{u + 1, u}

/-- The direct image `f_*` of étale sheaves of sets valued in `Type (u + 1)`:
`(f_* F)(W) = F(X ×_Y W)`. -/
noncomputable abbrev etalePushforwardSucc (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf Y.smallEtaleTopology (Type (u + 1)) :=
  (Etale.pullback f).sheafPushforwardContinuous (Type (u + 1)) _ _

/-- Raising the universe commutes with direct images, on the nose. -/
noncomputable def etalePushforwardULiftIso (f : X ⟶ Y) :
    etalePushforward f ⋙ etaleSheafULift Y ≅ etaleSheafULift X ⋙ etalePushforwardSucc f :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The left adjoint of `etalePushforwardSucc f` constructed as a left Kan extension followed by
sheafification. -/
noncomputable def etaleAdjunctionSucc (f : X ⟶ Y) :
    Functor.sheafPullbackConstruction.sheafPullback (Etale.pullback f) (Type (u + 1))
      Y.smallEtaleTopology X.smallEtaleTopology ⊣ etalePushforwardSucc f :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Etale.pullback f) (Type (u + 1))
    Y.smallEtaleTopology X.smallEtaleTopology

section Mate

variable (f : X ⟶ Y)
  {L' : Sheaf Y.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf X.smallEtaleTopology (Type (u + 1))}
  (adj' : L' ⊣ etalePushforwardSucc f)

/-- The canonical morphism `L' (ULift F) ⟶ ULift (f^* F)`, for a left adjoint `L'` of the direct
image of `Type (u + 1)` valued sheaves: the mate of `etalePushforwardULiftIso`. -/
noncomputable def etalePullbackULiftMate :
    TwoSquare (etaleSheafULift Y) (etalePullback f) L' (etaleSheafULift X) :=
  (mateEquiv (etaleAdjunction f) adj').symm (etalePushforwardULiftIso f).hom

instance : X.smallEtaleTopology.PreservesSheafification uliftFunctor.{u + 1, u} :=
  GrothendieckTopology.preservesSheafification_uliftFunctor_of_wEqualsLocallyBijective.{u, u + 1} _

include adj' in
/-- The inverse image of the lift of a `Type u` valued sheaf is the lift of a `Type u` valued
sheaf. -/
lemma essImage_etaleSheafULift_obj (F : Sheaf Y.smallEtaleTopology (Type u)) :
    (etaleSheafULift X).essImage (L'.obj ((etaleSheafULift Y).obj F)) := by
  -- restriction to the affine étale site, in both universes
  let E := (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous (Type u)
    (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology
  let E' := (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous (Type (u + 1))
    (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology
  -- `L'` is the inverse image along the affine étale site, up to the equivalence `E'`
  let adjAff := (Etale.affinePullback f).sheafAdjunctionContinuous (Type (u + 1))
    (Scheme.AffineEtale.topology Y) X.smallEtaleTopology
  let e₁ : E'.inv ⋙ L' ≅ (Etale.affinePullback f).sheafPullback (Type (u + 1))
      (Scheme.AffineEtale.topology Y) X.smallEtaleTopology :=
    ((E'.asEquivalence.symm.toAdjunction.comp adj').ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp (Scheme.AffineEtale.Spec Y) (Etale.pullback f)
        (Type (u + 1)) (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology
        X.smallEtaleTopology)).leftAdjointUniq adjAff
  let e₂ := Functor.sheafPullbackULiftIso.{u, u + 1} (Etale.affinePullback f)
    (Scheme.AffineEtale.topology Y) X.smallEtaleTopology
  let e₃ : E'.obj ((etaleSheafULift Y).obj F) ≅
      (sheafCompose (Scheme.AffineEtale.topology Y) uliftFunctor.{u + 1, u}).obj (E.obj F) :=
    Iso.refl _
  exact ⟨_, ⟨e₂.app (E.obj F) ≪≫
    ((Etale.affinePullback f).sheafPullback (Type (u + 1)) (Scheme.AffineEtale.topology Y)
      X.smallEtaleTopology).mapIso e₃.symm ≪≫
    (e₁.app (E'.obj ((etaleSheafULift Y).obj F))).symm ≪≫
    L'.mapIso (E'.asEquivalence.unitIso.app ((etaleSheafULift Y).obj F)).symm⟩⟩

/-- Raising the universe commutes with inverse images: the canonical morphism
`L' (ULift F) ⟶ ULift (f^* F)` is an isomorphism, for every left adjoint `L'` of the direct image
of `Type (u + 1)` valued sheaves. -/
instance isIso_etalePullbackULiftMate_app (F : Sheaf Y.smallEtaleTopology (Type u)) :
    IsIso ((etalePullbackULiftMate f adj').natTrans.app F) :=
  have : IsIso (TwoSquare.natTrans (etalePushforwardULiftIso f).hom) :=
    inferInstanceAs (IsIso (etalePushforwardULiftIso f).hom)
  isIso_mateEquiv_symm_app_of_essImage (etaleAdjunction f) adj' _ F
    (essImage_etaleSheafULift_obj f adj' F)

end Mate

section BaseChange

variable {X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- The 2-cell `h_* ⋙ f_* ⟶ f'_* ⋙ g_*` of direct images of `Type (u + 1)` valued sheaves
attached to a commutative square `h ≫ f = f' ≫ g` (see `etalePushforwardComparison`). -/
noncomputable def etalePushforwardSuccComparison (w : h ≫ f = f' ≫ g) :
    TwoSquare (etalePushforwardSucc h) (etalePushforwardSucc f') (etalePushforwardSucc f)
      (etalePushforwardSucc g) :=
  Functor.sheafPushforwardContinuousNatTrans (Etale.baseChangeComparison w) (Type (u + 1))
    Y.smallEtaleTopology X'.smallEtaleTopology

lemma etalePushforwardSuccComparison_app_hom_app (w : h ≫ f = f' ≫ g)
    (F : Sheaf X'.smallEtaleTopology (Type (u + 1))) (W : Y.Etaleᵒᵖ) :
    ((etalePushforwardSuccComparison w).natTrans.app F).hom.app W =
      F.obj.map ((Etale.baseChangeComparison w).app W.unop).op :=
  rfl

/-- `(h ≫ f)_* ≅ h_* ⋙ f_*` for `Type (u + 1)` valued sheaves (see `etalePushforwardComp`). -/
noncomputable def etalePushforwardSuccComp (h : X' ⟶ X) (f : X ⟶ Y) :
    etalePushforwardSucc (h ≫ f) ≅ etalePushforwardSucc h ⋙ etalePushforwardSucc f :=
  Functor.sheafPushforwardContinuousIso (Etale.pullbackComp h f) (Type (u + 1)) _ _

lemma etalePushforwardSuccComp_hom_app_hom_app (h : X' ⟶ X) (f : X ⟶ Y)
    (F : Sheaf X'.smallEtaleTopology (Type (u + 1))) (W : Y.Etaleᵒᵖ) :
    ((etalePushforwardSuccComp h f).hom.app F).hom.app W =
      F.obj.map ((Etale.pullbackComp h f).inv.app W.unop).op :=
  rfl

lemma etalePushforwardSuccComp_inv_app_hom_app (h : X' ⟶ X) (f : X ⟶ Y)
    (F : Sheaf X'.smallEtaleTopology (Type (u + 1))) (W : Y.Etaleᵒᵖ) :
    ((etalePushforwardSuccComp h f).inv.app F).hom.app W =
      F.obj.map ((Etale.pullbackComp h f).hom.app W.unop).op :=
  rfl

@[reassoc]
lemma Etale.eqToHom_pullback_obj_left_fst {k k' : X ⟶ Y} (hk : k = k') (W : Y.Etale) :
    (eqToHom (congrArg (fun k : X ⟶ Y ↦ (Etale.pullback k).obj W) hk)).left ≫
      Limits.pullback.fst W.hom k' = Limits.pullback.fst W.hom k := by
  subst hk
  exact Category.id_comp _

@[reassoc]
lemma Etale.eqToHom_pullback_obj_left_snd {k k' : X ⟶ Y} (hk : k = k') (W : Y.Etale) :
    (eqToHom (congrArg (fun k : X ⟶ Y ↦ (Etale.pullback k).obj W) hk)).left ≫
      Limits.pullback.snd W.hom k' = Limits.pullback.snd W.hom k := by
  subst hk
  exact Category.id_comp _

/-- The comparison `X' ×_{Y'} (Y' ×_Y W) ⟶ X' ×_X (X ×_Y W)` of a commutative square is the
composite of the two transitivity isomorphisms with `X' ×_Y W`. -/
lemma Etale.baseChangeComparison_app_eq (w : h ≫ f = f' ≫ g) (W : Y.Etale) :
    (Etale.baseChangeComparison w).app W =
      (Etale.pullbackComp f' g).inv.app W ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ (Etale.pullback k).obj W) w.symm) ≫
        (Etale.pullbackComp h f).hom.app W := by
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  apply Limits.pullback.hom_ext
  · apply Limits.pullback.hom_ext
    · simp only [Category.assoc, Etale.baseChangeComparison_app_left,
        Etale.baseChangeComparisonHom_fst_fst', Etale.pullbackComp_hom_app_left_fst_fst]
      rw [Etale.eqToHom_pullback_obj_left_fst w.symm W, Etale.pullbackComp_inv_app_left_fst]
    · simp only [Category.assoc, Etale.baseChangeComparison_app_left,
        Etale.baseChangeComparisonHom_fst_snd', Etale.pullbackComp_hom_app_left_fst_snd]
      rw [Etale.eqToHom_pullback_obj_left_snd_assoc w.symm W,
        Etale.pullbackComp_inv_app_left_snd_assoc]
  · simp only [Category.assoc, Etale.baseChangeComparison_app_left,
      Etale.baseChangeComparisonHom_snd', Etale.pullbackComp_hom_app_left_snd]
    rw [Etale.eqToHom_pullback_obj_left_snd w.symm W, Etale.pullbackComp_inv_app_left_snd]

lemma etalePushforwardSucc_eqToHom_app_hom_app {k k' : X ⟶ Y} (hk : k = k')
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) (W : Y.Etaleᵒᵖ) :
    ((eqToHom (congrArg (fun k : X ⟶ Y ↦ etalePushforwardSucc k) hk)).app F).hom.app W =
      F.obj.map (eqToHom (congrArg (fun k : X ⟶ Y ↦ (Etale.pullback k).obj W.unop)
        hk.symm)).op := by
  subst hk
  exact (F.obj.map_id _).symm

/-- The 2-cell `etalePushforwardSuccComparison` is the composite of the identifications of the two
composite direct images with the direct image along the diagonal of the square. -/
lemma etalePushforwardSuccComparison_eq (w : h ≫ f = f' ≫ g) :
    (etalePushforwardSuccComparison w).natTrans =
      (etalePushforwardSuccComp h f).inv ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ etalePushforwardSucc k) w) ≫
        (etalePushforwardSuccComp f' g).hom := by
  refine NatTrans.ext (funext fun F ↦ Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ?_)))
  rw [NatTrans.comp_app, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    etalePushforwardSuccComparison_app_hom_app, etalePushforwardSuccComp_hom_app_hom_app,
    etalePushforwardSuccComp_inv_app_hom_app, etalePushforwardSucc_eqToHom_app_hom_app w,
    ← F.obj.map_comp, ← F.obj.map_comp, Etale.baseChangeComparison_app_eq w]
  rfl

variable (w : h ≫ f = f' ≫ g)
  {Lh : Sheaf X.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf X'.smallEtaleTopology (Type (u + 1))}
  {Lg : Sheaf Y.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf Y'.smallEtaleTopology (Type (u + 1))}
  (adjh : Lh ⊣ etalePushforwardSucc h) (adjg : Lg ⊣ etalePushforwardSucc g)

/-- Raising the universe carries the base change morphism `g^* f_* F ⟶ f'_* h^* F` to the base
change morphism of `ULift F`, formed with any left adjoints `Lh`, `Lg` of the direct images of
`Type (u + 1)` valued sheaves, up to the canonical isomorphisms `Lg (ULift -) ≅ ULift (g^* -)` and
`Lh (ULift -) ≅ ULift (h^* -)`. -/
lemma etaleBaseChangeMap_hComp_etalePullbackULiftMate :
    (etaleBaseChangeMap w).hComp (etalePullbackULiftMate g adjg) =
      (((etalePullbackULiftMate h adjh).hComp
        ((mateEquiv adjh adjg).symm (etalePushforwardSuccComparison w))).whiskerTop
          (etalePushforwardULiftIso f).hom).whiskerBottom (etalePushforwardULiftIso f').inv := by
  refine Stacks.CategoryTheory.mateEquiv_symm_hComp_eq (etaleAdjunction h) (etaleAdjunction g)
    adjh adjg _ _ _ _ _ _ ?_
  rw [etalePullbackULiftMate, etalePullbackULiftMate, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  apply TwoSquare.ext
  intro F
  apply Sheaf.hom_ext
  ext W s
  simp [TwoSquare.vComp, TwoSquare.whiskerRight, TwoSquare.whiskerLeft, etalePushforwardULiftIso,
    etalePushforwardSuccComparison, etalePushforwardComparison]
  rfl

/-- The base change morphism `g^* f_* F ⟶ f'_* h^* F` of a `Type u` valued étale sheaf is an
isomorphism if and only if the base change morphism of `ULift F` is, where the latter is formed
with any left adjoints of the direct images of `Type (u + 1)` valued sheaves. -/
theorem isIso_etaleBaseChangeMap_app_iff_ulift (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap w).app F) ↔
      IsIso (((mateEquiv adjh adjg).symm (etalePushforwardSuccComparison w)).natTrans.app
        ((etaleSheafULift X).obj F)) := by
  have key := congrArg (fun t : TwoSquare _ _ _ _ ↦ t.natTrans.app F)
    (etaleBaseChangeMap_hComp_etalePullbackULiftMate w adjh adjg)
  simp [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    -mateEquiv_symm_apply] at key
  set t := (etalePullbackULiftMate g adjg).natTrans.app ((etalePushforward f).obj F)
  set a := Lg.map ((etalePushforwardULiftIso f).hom.app F)
  set m := ((mateEquiv adjh adjg).symm (etalePushforwardSuccComparison w)).natTrans.app
    ((etaleSheafULift X).obj F)
  set b := (etalePushforwardSucc f').map ((etalePullbackULiftMate h adjh).natTrans.app F)
  set c := (etalePushforwardULiftIso f').inv.app ((etalePullback h).obj F)
  have : IsIso t := isIso_etalePullbackULiftMate_app g adjg _
  have : IsIso b := Functor.map_isIso _ _
  constructor
  · intro hF
    have : IsIso ((etaleSheafULift Y').map ((etaleBaseChangeMap w).natTrans.app F)) :=
      Functor.map_isIso _ _
    have h₁ : IsIso (a ≫ m ≫ b ≫ c) := by rw [← key]; infer_instance
    have h₂ : IsIso (m ≫ b ≫ c) := IsIso.of_isIso_comp_left a _
    have h₃ : IsIso ((m ≫ b) ≫ c) := by rwa [Category.assoc]
    have h₄ : IsIso (m ≫ b) := IsIso.of_isIso_comp_right _ c
    exact IsIso.of_isIso_comp_right m b
  · intro hm
    have h₁ : IsIso (t ≫ (etaleSheafULift Y').map ((etaleBaseChangeMap w).natTrans.app F)) := by
      rw [key]; infer_instance
    have h₂ : IsIso ((etaleSheafULift Y').map ((etaleBaseChangeMap w).natTrans.app F)) :=
      IsIso.of_isIso_comp_left t _
    exact isIso_of_fully_faithful (etaleSheafULift Y') _

end BaseChange

end AlgebraicGeometry.Scheme
