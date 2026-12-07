/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHom
import SGA.Foundations.Analytic.ModulesStalk
import SGA.Foundations.Cohomology.OpenEmbeddingCohomology

/-!
# Free generators of modules on locally ringed spaces and their pullbacks

Let `X` be a locally ringed space, `M` an `𝒪_X`-module, `U ⊆ X` open and `e ∈ M(U)`. We say that
`e` freely generates `M|_U` if `a ↦ a • e|_V` is bijective `𝒪_X(V) → M(V)` for every open
`V ⊆ U`. This is a stalkwise condition: it holds if and only if `c ↦ c • eₓ` is bijective
`𝒪_{X,x} → Mₓ` for every `x ∈ U` (`bijective_smul_germ_of_bijective`,
`bijective_smul_of_bijective_smul_germ`; the sheaf property of `𝒪_X` and `M`).

For a morphism `f : X ⟶ Y` of locally ringed spaces, the unit `M → f_* f^* M` of `f^* ⊣ f_*` on
sections (`unitSections`) is `f^♯`-semilinear (`unitSections_smul`), and on stalks it is
`m ↦ 1 ⊗ m` under `(f^* M)ₓ ≅ 𝒪_{X,x} ⊗ M_{f x}` (`pullbackStalkModuleIso_hom_germ_unitSections`).
Hence the image `ê` of a free generator `e` of `M|_U` freely generates `(f^* M)|_{f⁻¹ U}`
(`bijective_smul_unitSections`; EGA 0_I 5.4.2, `f^*` of a free module is free).

Finally, a free generator of `M|_U` identifies the cohomology of `M` and of `𝒪_X` over the opens
`V ⊆ U` (`H'AddEquivOfBijectiveSmul`, `subsingleton_H'_iff_of_bijective_smul`), by the
comparison of cohomology along an open embedding
(`SGA.Foundations.Cohomology.OpenEmbeddingCohomology`).
These are used for the twisting sheaves `𝒪(d)^an` on `(ℙⁿ)^an` (SGA 1 XII.4.3).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ChangeOfRings

namespace ModuleCat.ExtendScalars

/-- If `g` freely generates the `R`-module `N` (`a ↦ a • g` is bijective), then `s ↦ s ⊗ g` is
bijective `S → S ⊗_R N` for every ring homomorphism `φ : R →+* S`. -/
lemma bijective_tmul_of_bijective_smul {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (N : ModuleCat.{u} R) (g : N) (hg : Function.Bijective fun a : R ↦ a • g) :
    Function.Bijective fun s : S ↦
      (s ⊗ₜ[R,φ] g : (ModuleCat.extendScalars φ).obj N) := by
  let e₁ : R ≃ₗ[R] N := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N g) hg
  let S' := (ModuleCat.restrictScalars φ).obj (ModuleCat.of S S)
  have key : (fun s : S ↦ (s ⊗ₜ[R,φ] g : (ModuleCat.extendScalars φ).obj N)) =
      (LinearEquiv.lTensor S' e₁) ∘ (TensorProduct.rid R S').symm := by
    funext s
    simp [e₁]
  rw [key]
  exact (LinearEquiv.lTensor S' e₁).bijective.comp (TensorProduct.rid R S').symm.bijective

end ModuleCat.ExtendScalars

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

/-- The germ of a restriction is the germ. -/
lemma germ_map (M : X.Modules) {U V : Opens X.toPresheafedSpace} (h : V ≤ U) (x : X) (hx : x ∈ V)
    (m : M.presheaf.obj (op U)) :
    M.presheaf.germ V x hx (M.presheaf.map (homOfLE h).op m) = M.presheaf.germ U x (h hx) m :=
  M.presheaf.germ_res_apply (homOfLE h) x hx m

/-- Restriction is functorial. -/
lemma map_map_homOfLE (M : X.Modules) {A B C : Opens X.toPresheafedSpace} (h₁ : B ≤ A)
    (h₂ : C ≤ B) (m : M.presheaf.obj (op A)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op m) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op m := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Restriction from `V` to `V` is the identity. -/
lemma map_homOfLE_self (M : X.Modules) {V : Opens X.toPresheafedSpace} (h : V ≤ V)
    (m : M.presheaf.obj (op V)) : M.presheaf.map (homOfLE h).op m = m := by
  rw [Subsingleton.elim (homOfLE h) (𝟙 V), op_id, M.presheaf.map_id, ConcreteCategory.id_apply]

/-- Restriction along an equality of opens is bijective. -/
lemma presheaf_map_bijective_of_eq (M : X.Modules) {W W' : Opens X.toPresheafedSpace}
    (i : W ⟶ W') (h : W = W') : Function.Bijective (M.presheaf.map i.op) := by
  subst h
  rw [Subsingleton.elim i (𝟙 W), op_id, M.presheaf.map_id]
  exact Function.bijective_id

/-- Restricting `a • e|_V` to `W ⊆ V`. -/
lemma map_smul_map (M : X.Modules) {U V W : Opens X.toPresheafedSpace} (hVU : V ≤ U)
    (hWV : W ≤ V) (a : X.presheaf.obj (op V)) (e : M.presheaf.obj (op U)) :
    M.presheaf.map (homOfLE hWV).op (a • M.presheaf.map (homOfLE hVU).op e) =
      X.presheaf.map (homOfLE hWV).op a • M.presheaf.map (homOfLE (hWV.trans hVU)).op e := by
  rw [map_smul, presheaf_map_map M (homOfLE hWV) (homOfLE hVU) (homOfLE (hWV.trans hVU)) (𝟙 _),
    op_id, M.presheaf.map_id, ConcreteCategory.id_apply]

/-- The germ of `a • e|_V`. -/
lemma germ_smul_map (M : X.Modules) {U V : Opens X.toPresheafedSpace} (hVU : V ≤ U) (x : X)
    (hx : x ∈ V) (a : X.presheaf.obj (op V)) (e : M.presheaf.obj (op U)) :
    M.presheaf.germ V x hx (a • M.presheaf.map (homOfLE hVU).op e) =
      X.presheaf.germ V x hx a • M.presheaf.germ U x (hVU hx) e := by
  rw [germ_smul, germ_map]

/-- If `a ↦ a • e|_V` is bijective on the sections over every open `V ⊆ U`, then
`c ↦ c • eₓ` is bijective on the stalk at every point `x ∈ U`. -/
lemma bijective_smul_germ_of_bijective (M : X.Modules) {U : Opens X.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (V : Opens X.toPresheafedSpace) (hV : V ≤ U), Function.Bijective
      fun a : X.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e)
    (x : X) (hx : x ∈ U) :
    Function.Bijective fun c : X.presheaf.stalk x ↦ c • M.presheaf.germ U x hx e := by
  refine ⟨fun c c' hcc' ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨V, hVU, hxV, a, rfl⟩ := X.presheaf.exists_le_germ_eq c hx
    obtain ⟨V', hV'V, hxV', a', rfl⟩ := X.presheaf.exists_le_germ_eq c' hxV
    simp only at hcc'
    rw [← germ_smul_map M hVU x hxV, ← germ_smul_map M (hV'V.trans hVU) x hxV'] at hcc'
    obtain ⟨W, hxW, iW, iW', hW⟩ := M.presheaf.germ_eq x hxV hxV' _ _ hcc'
    have hWU : W ≤ U := iW.le.trans hVU
    rw [show iW = homOfLE iW.le from rfl, show iW' = homOfLE iW'.le from rfl,
      map_smul_map, map_smul_map] at hW
    have := (he W hWU).1 hW
    rw [← X.presheaf.germ_res_apply iW x hxW, ← X.presheaf.germ_res_apply iW' x hxW]
    exact congrArg _ this
  · obtain ⟨V, hVU, hxV, m, rfl⟩ := M.presheaf.exists_le_germ_eq m hx
    obtain ⟨a, rfl⟩ := (he V hVU).2 m
    exact ⟨X.presheaf.germ V x hxV a, (germ_smul_map M hVU x hxV a e).symm⟩

/-- Conversely, if `c ↦ c • eₓ` is bijective on the stalks at the points of `U`, then
`a ↦ a • e|_V` is injective on the sections over every open `V ⊆ U`. -/
lemma injective_smul_of_bijective_smul_germ (M : X.Modules) {U : Opens X.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (x : X) (hx : x ∈ U), Function.Bijective
      fun c : X.presheaf.stalk x ↦ c • M.presheaf.germ U x hx e)
    (V : Opens X.toPresheafedSpace) (hV : V ≤ U) :
    Function.Injective fun a : X.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e := by
  intro a a' haa'
  refine TopCat.Presheaf.section_ext X.sheaf V a a' fun x hx ↦ (he x (hV hx)).1 ?_
  have h := congrArg (M.presheaf.germ V x hx) haa'
  simp only at h ⊢
  rwa [germ_smul_map, germ_smul_map] at h

/-- Conversely, if `c ↦ c • eₓ` is bijective on the stalks at the points of `U`, then
`a ↦ a • e|_V` is bijective on the sections over every open `V ⊆ U`. -/
lemma bijective_smul_of_bijective_smul_germ (M : X.Modules) {U : Opens X.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (x : X) (hx : x ∈ U), Function.Bijective
      fun c : X.presheaf.stalk x ↦ c • M.presheaf.germ U x hx e)
    (V : Opens X.toPresheafedSpace) (hV : V ≤ U) :
    Function.Bijective fun a : X.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e := by
  refine ⟨injective_smul_of_bijective_smul_germ M e he V hV, fun t ↦ ?_⟩
  -- local preimages
  have hloc : ∀ x : V, ∃ (W : Opens X.toPresheafedSpace) (_ : x.1 ∈ W) (hWV : W ≤ V)
      (a : X.presheaf.obj (op W)),
      a • M.presheaf.map (homOfLE (hWV.trans hV)).op e = M.presheaf.map (homOfLE hWV).op t := by
    intro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := (he x (hV hx)).2 (M.presheaf.germ V x hx t)
    obtain ⟨V₁, hV₁V, hxV₁, a, rfl⟩ := X.presheaf.exists_le_germ_eq c hx
    simp only at hc
    rw [← germ_smul_map M (hV₁V.trans hV) x hxV₁] at hc
    obtain ⟨W, hxW, iW, iW', hW⟩ := M.presheaf.germ_eq x hxV₁ hx _ _ hc
    refine ⟨W, hxW, iW'.le, X.presheaf.map iW.op a, ?_⟩
    rw [show iW = homOfLE iW.le from rfl, map_smul_map] at hW
    exact hW
  choose W hxW hWV a ha using hloc
  have hcover : V ≤ iSup W := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.obj W a := by
    intro i j
    refine injective_smul_of_bijective_smul_germ M e he (W i ⊓ W j)
      (inf_le_left.trans ((hWV i).trans hV)) ?_
    simp only
    rw [show (Opens.infLELeft (W i) (W j)) = homOfLE inf_le_left from rfl,
      show (Opens.infLERight (W i) (W j)) = homOfLE inf_le_right from rfl]
    have h1 : ∀ k (h : W i ⊓ W j ≤ W k), X.presheaf.map (homOfLE h).op (a k) •
        M.presheaf.map (homOfLE (h.trans ((hWV k).trans hV))).op e =
          M.presheaf.map (homOfLE (h.trans (hWV k))).op t := by
      intro k h
      rw [← map_smul_map M ((hWV k).trans hV), ha k,
        presheaf_map_map M (homOfLE h) (homOfLE (hWV k))
        (homOfLE (h.trans (hWV k))) (𝟙 _), op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
    exact (h1 i inf_le_left).trans (h1 j inf_le_right).symm
  obtain ⟨b, hb, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf W V (fun i ↦ homOfLE (hWV i))
    hcover a hcompat
  let b' : X.presheaf.obj (op V) := b
  refine ⟨b', TopCat.Sheaf.eq_of_locally_eq' M.toAbSheaf W V (fun i ↦ homOfLE (hWV i)) hcover
    _ _ fun i ↦ ?_⟩
  change M.presheaf.map (homOfLE (hWV i)).op (b' • M.presheaf.map (homOfLE hV).op e) =
    M.presheaf.map (homOfLE (hWV i)).op t
  rw [map_smul_map, ← ha i]
  exact congrArg (· • _) (hb i)

/-- `a ↦ a • e|_V`, as an additive map `𝒪_X(V) → M(V)`. -/
def smulRes (M : X.Modules) {U V : Opens X.toPresheafedSpace} (hV : V ≤ U)
    (e : M.presheaf.obj (op U)) : X.presheaf.obj (op V) →+ M.presheaf.obj (op V) :=
  AddMonoidHom.mk' (fun a ↦ a • M.presheaf.map (homOfLE hV).op e) fun a b ↦ add_smul a b _

/-- `smulRes M hV e a = a • e|_V`. -/
lemma smulRes_apply (M : X.Modules) {U V : Opens X.toPresheafedSpace} (hV : V ≤ U)
    (e : M.presheaf.obj (op U)) (a : X.presheaf.obj (op V)) :
    smulRes M hV e a = a • M.presheaf.map (homOfLE hV).op e :=
  rfl

/-- The isomorphism `𝒪_X(V) ≅ M(V)`, `a ↦ a • e|_V`, natural in the open `V ⊆ U`, given by a free
generator `e` of `M|_U`, as an isomorphism of abelian presheaves on `U`. -/
def unitRestrictIsoOfBijective (M : X.Modules) {U : Opens X.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (V : Opens X.toPresheafedSpace) (hV : V ≤ U), Function.Bijective
      fun a : X.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e) :
    U.isOpenEmbedding.functor.op ⋙ (toAbSheaf (X := X) (SheafOfModules.unit _)).obj ≅
      U.isOpenEmbedding.functor.op ⋙ M.toAbSheaf.obj :=
  NatIso.ofComponents (fun W ↦ AddEquiv.toAddCommGrpIso (AddEquiv.ofBijective
      (smulRes M (show U.isOpenEmbedding.functor.obj W.unop ≤ U
          from Set.image_subset_iff.mpr fun x _ ↦ x.2) e) (he _ _)))
    fun {W W'} i ↦ by
      ext a
      exact (map_smul_map M _ _ a e).symm

/-- If `e ∈ M(U)` freely generates `M|_U`, then `M` and `𝒪_X` have the same cohomology over the
opens `V ⊆ U`: `Hⁿ(V, M) ≃+ Hⁿ(V, 𝒪_X)`. -/
def H'AddEquivOfBijectiveSmul (M : X.Modules) {U : Opens X.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (V : Opens X.toPresheafedSpace) (hV : V ≤ U), Function.Bijective
      fun a : X.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e)
    (n : ℕ) {V : Opens X.toPresheafedSpace} (hV : V ≤ U) :
    M.toAbSheaf.H' n V ≃+ (toAbSheaf (X := X) (SheafOfModules.unit _)).H' n V :=
  let G := (TopCat.Sheaf.openEmbeddingRestrict (j := TopCat.Sheaf.openInclusion U)
    U.isOpenEmbedding).obj (toAbSheaf (X := X) (SheafOfModules.unit _))
  let W := TopCat.Sheaf.openPreimage U V
  have hW : U.isOpenEmbedding.functor.obj W = V := TopCat.Sheaf.openImage_openPreimage hV
  (hW ▸ (TopCat.Sheaf.H'AddEquivOfIsOpenEmbedding (G := G) U.isOpenEmbedding
    (unitRestrictIsoOfBijective M e he) n W).symm).trans
      (hW ▸ TopCat.Sheaf.H'AddEquivOfIsOpenEmbedding (G := G) U.isOpenEmbedding (Iso.refl _) n W)

/-- If `e ∈ M(U)` freely generates `M|_U`, then `Hⁿ(V, M) = 0` iff `Hⁿ(V, 𝒪_X) = 0` for every
open `V ⊆ U`. -/
lemma subsingleton_H'_iff_of_bijective_smul (M : X.Modules) {U : Opens X.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (V : Opens X.toPresheafedSpace) (hV : V ≤ U), Function.Bijective
      fun a : X.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e)
    (n : ℕ) {V : Opens X.toPresheafedSpace} (hV : V ≤ U) :
    Subsingleton (M.toAbSheaf.H' n V) ↔
      Subsingleton ((toAbSheaf (X := X) (SheafOfModules.unit _)).H' n V) :=
  (H'AddEquivOfBijectiveSmul M e he n hV).toEquiv.subsingleton_congr

variable {Y : LocallyRingedSpace.{u}}

/-- The unit `M → f_* f^* M` of `f^* ⊣ f_*`, on sections over `V`. -/
def unitSections (f : X ⟶ Y) (M : Y.Modules) (V : Opens Y.toPresheafedSpace) :
    M.presheaf.obj (op V) →+ ((pullback f).obj M).presheaf.obj (op ((Opens.map f.base).obj V)) :=
  (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V)).hom.toAddMonoidHom

/-- `unitSections` is the unit of `f^* ⊣ f_*` on sections. -/
lemma unitSections_apply (f : X ⟶ Y) (M : Y.Modules) (V : Opens Y.toPresheafedSpace)
    (m : M.presheaf.obj (op V)) :
    unitSections f M V m = ((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) m :=
  rfl

/-- The ring homomorphism `f^♯ : 𝒪_Y(V) → 𝒪_X(f⁻¹ V)`. -/
abbrev sectionsRingHom (f : X ⟶ Y) (V : Opens Y.toPresheafedSpace) :
    Y.presheaf.obj (op V) →+* X.presheaf.obj (op ((Opens.map f.base).obj V)) :=
  (f.c.app (op V)).hom

/-- `f^♯` commutes with restriction. -/
lemma sectionsRingHom_map (f : X ⟶ Y) {V V' : Opens Y.toPresheafedSpace} (h : V' ≤ V)
    (a : Y.presheaf.obj (op V)) :
    sectionsRingHom f V' (Y.presheaf.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE ((Opens.map f.base).monotone h)).op (sectionsRingHom f V a) :=
  congrArg (fun g ↦ g a) (f.c.naturality (homOfLE h).op)

/-- The unit `M → f_* f^* M` is `f^♯`-semilinear on sections. -/
lemma unitSections_smul (f : X ⟶ Y) (M : Y.Modules) (V : Opens Y.toPresheafedSpace)
    (a : Y.presheaf.obj (op V)) (m : M.presheaf.obj (op V)) :
    unitSections f M V (a • m) = sectionsRingHom f V a • unitSections f M V m :=
  (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V)).hom.map_smul a m

/-- The unit `M → f_* f^* M` commutes with restriction. -/
lemma unitSections_map (f : X ⟶ Y) (M : Y.Modules) {V V' : Opens Y.toPresheafedSpace}
    (h : V' ≤ V) (m : M.presheaf.obj (op V)) :
    unitSections f M V' (M.presheaf.map (homOfLE h).op m) =
      ((pullback f).obj M).presheaf.map (homOfLE ((Opens.map f.base).monotone h)).op
        (unitSections f M V m) :=
  PresheafOfModules.naturality_apply ((pullbackPushforwardAdjunction f).unit.app M).val
    (homOfLE h).op m

open TensorProduct in
/-- The germ of the unit: under `(f^* M)ₓ ≅ 𝒪_{X,x} ⊗ M_{f x}`, the germ of the image of `m` is
`1 ⊗ m_{f x}`. -/
lemma pullbackStalkModuleIso_hom_germ_unitSections (f : X ⟶ Y) (M : Y.Modules) (x : X)
    (V : Opens Y.toPresheafedSpace) (hx : f.base x ∈ V) (m : M.presheaf.obj (op V)) :
    (pullbackStalkModuleIso x f M).hom
      (((pullback f).obj M).presheaf.germ ((Opens.map f.base).obj V) x hx
        (unitSections f M V m)) =
    ((ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
      ((stalkFunctor (f.base x)).obj M)) (M.presheaf.germ V (f.base x) hx m) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (((pullbackPushforwardAdjunction f).comp (stalkSkyscraperAdjunction x)).ofNatIsoRight
      (pushforwardSkyscraperNatIso x f))
    ((stalkSkyscraperAdjunction (f.base x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)) M
  exact congrArg (fun φ ↦ (φ.val.app (op V)) m ⟨hx⟩) h

/-- If `a ↦ a • m` is bijective on the stalk `M_{f x}`, then `c ↦ c • (unit m)ₓ` is bijective on the
stalk `(f^* M)ₓ`. -/
lemma bijective_smul_germ_unitSections (f : X ⟶ Y) (M : Y.Modules) (x : X)
    (V : Opens Y.toPresheafedSpace) (hx : f.base x ∈ V) (m : M.presheaf.obj (op V))
    (hm : Function.Bijective fun a : Y.presheaf.stalk (f.base x) ↦
      a • M.presheaf.germ V (f.base x) hx m) :
    Function.Bijective fun c : X.presheaf.stalk x ↦
      c • ((pullback f).obj M).presheaf.germ ((Opens.map f.base).obj V) x hx
        (unitSections f M V m) := by
  let E := pullbackStalkModuleIso x f M
  have key : (fun c : X.presheaf.stalk x ↦
      c • ((pullback f).obj M).presheaf.germ ((Opens.map f.base).obj V) x hx
        (unitSections f M V m)) =
      E.inv ∘ fun c : X.presheaf.stalk x ↦
        (c ⊗ₜ[Y.presheaf.stalk (f.base x), (f.stalkMap x).hom]
          (M.presheaf.germ V (f.base x) hx m) :
            (ModuleCat.extendScalars (f.stalkMap x).hom).obj
              ((stalkFunctor (f.base x)).obj M)) := by
    funext c
    apply E.toLinearEquiv.injective
    change E.hom (c • _) = E.hom (E.inv _)
    rw [Iso.inv_hom_id_apply]
    refine (E.hom.hom.map_smul c _).trans ?_
    erw [pullbackStalkModuleIso_hom_germ_unitSections,
      ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
    erw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [key]
  exact E.toLinearEquiv.symm.bijective.comp
    (ModuleCat.ExtendScalars.bijective_tmul_of_bijective_smul _
      ((stalkFunctor (f.base x)).obj M) _ hm)

/-- **Pullback of a free generator.** Let `f : X ⟶ Y` be a morphism of locally ringed spaces,
`M` an `𝒪_Y`-module and `e ∈ M(U)` a free generator of `M|_U`: `a ↦ a • e|_V` is bijective
`𝒪_Y(V) → M(V)` for every open `V ⊆ U`. Then the image `ê` of `e` under the unit
`M → f_* f^* M` is a free generator of `(f^* M)|_{f⁻¹ U}`: `b ↦ b • ê|_W` is bijective
`𝒪_X(W) → (f^* M)(W)` for every open `W ⊆ f⁻¹ U` (EGA 0_I 5.4.2: `f^*` preserves free modules). -/
theorem bijective_smul_unitSections (f : X ⟶ Y) (M : Y.Modules) {U : Opens Y.toPresheafedSpace}
    (e : M.presheaf.obj (op U))
    (he : ∀ (V : Opens Y.toPresheafedSpace) (hV : V ≤ U), Function.Bijective
      fun a : Y.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op e)
    (W : Opens X.toPresheafedSpace) (hW : W ≤ (Opens.map f.base).obj U) :
    Function.Bijective fun b : X.presheaf.obj (op W) ↦
      b • ((pullback f).obj M).presheaf.map (homOfLE hW).op (unitSections f M U e) :=
  bijective_smul_of_bijective_smul_germ _ _ (fun x hx ↦
    bijective_smul_germ_unitSections f M x U hx e
      (bijective_smul_germ_of_bijective M e he (f.base x) hx)) W hW

end AlgebraicGeometry.LocallyRingedSpace.Modules
