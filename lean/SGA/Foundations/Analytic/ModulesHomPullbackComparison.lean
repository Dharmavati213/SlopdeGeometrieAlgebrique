/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomAnalytificationIso
import SGA.Foundations.Analytic.CoherentRestrict

/-!
# The comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)`

For a morphism of locally ringed spaces `f : X ⟶ Y` and `𝒪_Y`-modules `M`, `N`, this file
constructs the canonical comparison morphism
`sheafHomPullbackComparison f M N : f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` (EGA 0_I 4.4.6) and proves
its section formula `f^* φ (f^* t) = f^* (φ t)`
(`isSheafHomPullbackComparison_sheafHomPullbackComparison`). Hence:

* `sheafHomPullbackComparisonStatement`: `SheafHomPullbackComparisonStatement` holds;
* `sheafHomPullbackStatement`: `SheafHomPullbackStatement` holds (with Stacks 0C6I,
  `isIso_of_isSheafHomPullbackComparison`): along `f` with flat maps on stalks, `f^*` commutes with
  `ℋom` out of a module of finite presentation, compatibly with global sections.

The construction avoids comparing `f^*` with restriction to opens. For an open `W` of `X` and an
`𝒪_X`-module `P`, morphisms `A ⟶ j_* (P|_W)` (`restrictOpenPushforward W P`, sections over `U`
those of `P` over `U ∩ W`) are the local homomorphisms `A|_W → P|_W`
(`HomOn.toRestrictOpenPushforward`, `HomOn.ofRestrictOpenPushforward`). So a local homomorphism
`φ : M|_V → N|_V` gives `M ⟶ f_* j_* ((f^* N)|_{f⁻¹ V})`, `t ↦ f^*(φ(t|_{U ∩ V}))`
(`HomOn.pullbackTranspose`), whose adjoint `f^* M ⟶ j_* ((f^* N)|_{f⁻¹ V})` is the local
homomorphism `f^* φ` over `f⁻¹ V` (`HomOn.inverseImage`). By the same adjunction a local
homomorphism out of `(f^* M)|_{f⁻¹ V}` is determined by its values on the sections `f^* t`
(`HomOn.ext_of_app_unit`), which gives additivity, `𝒪_Y`-linearity and compatibility with
restriction of `φ ↦ f^* φ`, i.e. a morphism `ℋom(M, N) ⟶ f_* ℋom(f^* M, f^* N)`
(`sheafHomPullbackTranspose`), whose adjoint is the comparison.
-/

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}}

/-- Restriction of sections of `𝒪_X`, as a ring homomorphism with the expected types (so that
scalar actions on sections of modules elaborate). -/
private abbrev resRing {U V : Opens X} (h : V ≤ U) :
    X.presheaf.obj (op U) →+* X.presheaf.obj (op V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- `f^♯ : 𝒪_Y(U) → 𝒪_X(f⁻¹ U)`, as a ring homomorphism with the expected types. -/
private abbrev mapRing (f : X ⟶ Y) (U : Opens Y) :
    Y.presheaf.obj (op U) →+* X.presheaf.obj (op ((Opens.map f.base).obj U)) :=
  (f.c.app (op U)).hom

section RestrictOpenPushforward

variable (W : Opens X)

/-- The open `U ∩ W` of `X`, written as the image in `X` of the preimage of `U` in the open
subspace `W`: the sections of `restrictOpenPushforward W P` over `U` are those of `P` over it. -/
abbrev imagePreimageOpen (U : Opens X) : Opens X :=
  W.isOpenEmbedding.functor.obj ((Opens.map (X.ofRestrict W.isOpenEmbedding).base).obj U)

lemma imagePreimageOpen_le_left (U : Opens X) : imagePreimageOpen W U ≤ U := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx

lemma imagePreimageOpen_le_right (U : Opens X) : imagePreimageOpen W U ≤ W := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

lemma le_imagePreimageOpen {U : Opens X} (hU : U ≤ W) : U ≤ imagePreimageOpen W U :=
  fun x hx ↦ ⟨⟨x, hU hx⟩, hx, rfl⟩

/-- The `𝒪_X`-module `j_* (P|_W)` for the inclusion `j` of an open `W`: its sections over `U` are
the sections of `P` over `U ∩ W` (`imagePreimageOpen W U`). Morphisms into it are the local
homomorphisms over `W` (`HomOn.toRestrictOpenPushforward`, `HomOn.ofRestrictOpenPushforward`). -/
abbrev restrictOpenPushforward (P : X.Modules) : X.Modules :=
  (pushforward (X.ofRestrict W.isOpenEmbedding)).obj ((restrictOpenFunctor W).obj P)

variable {W} {A P : X.Modules}

/-- A local homomorphism `A|_W → P|_W`, as a morphism `A ⟶ j_* (P|_W)`. -/
def HomOn.toRestrictOpenPushforward (ψ : HomOn A P W) : A ⟶ restrictOpenPushforward W P where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        ((ψ.app (imagePreimageOpen W U.unop)
            (imagePreimageOpen_le_right W U.unop)).toAddMonoidHom.comp
          (A.presheaf.map (homOfLE (imagePreimageOpen_le_left W U.unop)).op).hom)
      naturality U U' i := by
        ext a
        change ψ.app (imagePreimageOpen W U'.unop) _
            (A.presheaf.map (homOfLE (imagePreimageOpen_le_left W U'.unop)).op
              (A.presheaf.map i a)) =
          P.presheaf.map (homOfLE (show imagePreimageOpen W U'.unop ≤ imagePreimageOpen W U.unop
            from fun x hx ↦ by
              obtain ⟨y, hy, rfl⟩ := hx
              exact ⟨y, i.unop.le hy, rfl⟩)).op
            (ψ.app (imagePreimageOpen W U.unop) _
              (A.presheaf.map (homOfLE (imagePreimageOpen_le_left W U.unop)).op a))
        rw [← ψ.naturality]
        congr 1
        exact presheaf_map_map A _ _ _ _ a }
    (fun U r a ↦ by
      change ψ.app (imagePreimageOpen W U.unop) _
          (A.presheaf.map (homOfLE (imagePreimageOpen_le_left W U.unop)).op (r • a)) =
        resRing (imagePreimageOpen_le_left W U.unop) r •
          ψ.app (imagePreimageOpen W U.unop) _
            (A.presheaf.map (homOfLE (imagePreimageOpen_le_left W U.unop)).op a)
      rw [Modules.map_smul, LinearMap.map_smul])

lemma HomOn.toRestrictOpenPushforward_app (ψ : HomOn A P W) (U : Opens X)
    (a : A.presheaf.obj (op U)) :
    ψ.toRestrictOpenPushforward.val.app (op U) a =
      ψ.app (imagePreimageOpen W U) (imagePreimageOpen_le_right W U)
        (A.presheaf.map (homOfLE (imagePreimageOpen_le_left W U)).op a) :=
  rfl

/-- The component of a morphism into `j_* (P|_W)` over `V`, with values in the sections of `P`. -/
private abbrev pushApp (g : A ⟶ restrictOpenPushforward W P) (V : Opens X)
    (a : A.presheaf.obj (op V)) : P.presheaf.obj (op (imagePreimageOpen W V)) :=
  g.val.app (op V) a

private lemma pushApp_smul (g : A ⟶ restrictOpenPushforward W P) (V : Opens X)
    (r : X.presheaf.obj (op V)) (a : A.presheaf.obj (op V)) :
    pushApp g V (r • a) = resRing (imagePreimageOpen_le_left W V) r • pushApp g V a :=
  (g.val.app (op V)).hom.map_smul r a

variable (W) in
/-- A morphism `A ⟶ j_* (P|_W)`, as a local homomorphism `A|_W → P|_W`. -/
def HomOn.ofRestrictOpenPushforward (g : A ⟶ restrictOpenPushforward W P) : HomOn A P W where
  app V hV :=
    { toFun a := P.presheaf.map (homOfLE (le_imagePreimageOpen W hV)).op (g.val.app (op V) a)
      map_add' a b := by
        rw [map_add]
        exact map_add _ _ _
      map_smul' r a := by
        change P.presheaf.map (homOfLE (le_imagePreimageOpen W hV)).op (pushApp g V (r • a)) = _
        rw [pushApp_smul, Modules.map_smul, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
          Subsingleton.elim (homOfLE (le_imagePreimageOpen W hV) ≫
            homOfLE (imagePreimageOpen_le_left W V)) (𝟙 V), op_id, CategoryTheory.Functor.map_id]
        rfl }
  naturality {V V'} hV'V hV a := by
    change P.presheaf.map (homOfLE (le_imagePreimageOpen W (hV'V.trans hV))).op
        (g.val.app (op V') (A.presheaf.map (homOfLE hV'V).op a)) =
      P.presheaf.map (homOfLE hV'V).op
        (P.presheaf.map (homOfLE (le_imagePreimageOpen W hV)).op (g.val.app (op V) a))
    erw [PresheafOfModules.naturality_apply]
    exact presheaf_map_map P _ _ _ _ _

lemma HomOn.ofRestrictOpenPushforward_app (g : A ⟶ restrictOpenPushforward W P) (V : Opens X)
    (hV : V ≤ W) (a : A.presheaf.obj (op V)) :
    (HomOn.ofRestrictOpenPushforward W g).app V hV a =
      P.presheaf.map (homOfLE (le_imagePreimageOpen W hV)).op (g.val.app (op V) a) :=
  rfl

@[simp]
lemma HomOn.ofRestrictOpenPushforward_toRestrictOpenPushforward (ψ : HomOn A P W) :
    HomOn.ofRestrictOpenPushforward W ψ.toRestrictOpenPushforward = ψ := by
  ext V hV a
  rw [HomOn.ofRestrictOpenPushforward_app, HomOn.toRestrictOpenPushforward_app,
    ← ψ.naturality (le_imagePreimageOpen W hV)]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    Subsingleton.elim (homOfLE (le_imagePreimageOpen W hV) ≫
      homOfLE (imagePreimageOpen_le_left W V)) (𝟙 V), op_id, CategoryTheory.Functor.map_id]
  rfl

end RestrictOpenPushforward

private lemma map_map_of_le (M : X.Modules) {A B C : Opens X} (h₁ : A ≤ B) (h₂ : B ≤ C)
    (m : M.presheaf.obj (op C)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op m) =
      M.presheaf.map (homOfLE (h₁.trans h₂)).op m := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma map_of_le_self (M : X.Modules) {A : Opens X} (h : A ≤ A)
    (m : M.presheaf.obj (op A)) : M.presheaf.map (homOfLE h).op m = m := by
  rw [Subsingleton.elim (homOfLE h) (𝟙 A), op_id, CategoryTheory.Functor.map_id]
  rfl

section Comparison

variable (f : X ⟶ Y) {M N : Y.Modules}

lemma imagePreimageOpen_map_le (U V : Opens Y) :
    imagePreimageOpen ((Opens.map f.base).obj V) ((Opens.map f.base).obj U) ≤
      (Opens.map f.base).obj (U ⊓ V) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx, x.2⟩

/-- The unit `M → f_* f^* M` on sections over `U`. -/
private abbrev unitApp (M : Y.Modules) (U : Opens Y) (t : M.presheaf.obj (op U)) :
    ((pullback f).obj M).presheaf.obj (op ((Opens.map f.base).obj U)) :=
  ((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t

private lemma unitApp_smul (M : Y.Modules) (U : Opens Y) (a : Y.presheaf.obj (op U))
    (t : M.presheaf.obj (op U)) :
    unitApp f M U (a • t) = mapRing f U a • unitApp f M U t :=
  (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U)).hom.map_smul a t

private lemma unitApp_map (M : Y.Modules) {U U' : Opens Y} (h : U' ≤ U)
    (t : M.presheaf.obj (op U)) :
    unitApp f M U' (M.presheaf.map (homOfLE h).op t) =
      ((pullback f).obj M).presheaf.map (homOfLE ((Opens.map f.base).monotone h)).op
        (unitApp f M U t) :=
  PresheafOfModules.naturality_apply ((pullbackPushforwardAdjunction f).unit.app M).val
    (homOfLE h).op t

private lemma mapRing_map {U U' : Opens Y} (h : U' ≤ U) (r : Y.presheaf.obj (op U)) :
    mapRing f U' (Y.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE ((Opens.map f.base).monotone h)).op (mapRing f U r) := by
  exact congr($(f.c.naturality (homOfLE h).op) r)

/-- The adjoint transpose of a morphism `g : f^* M ⟶ Q`, on unit sections. -/
private lemma homEquiv_app (Q : X.Modules) (g : (pullback f).obj M ⟶ Q) (U : Opens Y)
    (t : M.presheaf.obj (op U)) :
    (((pullbackPushforwardAdjunction f).homEquiv _ _) g).val.app (op U) t =
      g.val.app (op ((Opens.map f.base).obj U)) (unitApp f M U t) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- The sections of the adjoint transpose of the pullback of `φ`. -/
private def transposeApp (V : Opens Y) (φ : HomOn M N V) (U : Opens Y) :
    M.presheaf.obj (op U) →+ ((pullback f).obj N).presheaf.obj
      (op (imagePreimageOpen ((Opens.map f.base).obj V) ((Opens.map f.base).obj U))) :=
  (((pullback f).obj N).presheaf.map (homOfLE (imagePreimageOpen_map_le f U V)).op).hom.comp
    ((((pullbackPushforwardAdjunction f).unit.app N).val.app (op (U ⊓ V))).hom.toAddMonoidHom.comp
      ((φ.app (U ⊓ V) inf_le_right).toAddMonoidHom.comp
        (M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom))

private lemma transposeApp_apply (V : Opens Y) (φ : HomOn M N V) (U : Opens Y)
    (t : M.presheaf.obj (op U)) :
    transposeApp f V φ U t =
      ((pullback f).obj N).presheaf.map (homOfLE (imagePreimageOpen_map_le f U V)).op
        (unitApp f N (U ⊓ V) (φ.app (U ⊓ V) inf_le_right
          (M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op t))) :=
  rfl

/-- The adjoint transpose `M ⟶ f_* j_* ((f^* N)|_{f⁻¹ V})` of the pullback of a local
homomorphism `φ : M|_V → N|_V`: on sections over `U` it is `t ↦ f^*(φ(t|_{U ∩ V}))`. -/
def HomOn.pullbackTranspose (V : Opens Y) (φ : HomOn M N V) :
    M ⟶ (pushforward f).obj
      (restrictOpenPushforward ((Opens.map f.base).obj V) ((pullback f).obj N)) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (transposeApp f V φ U.unop)
      naturality U U' i := by
        ext t
        change transposeApp f V φ U'.unop (M.presheaf.map (homOfLE i.unop.le).op t) =
          ((pullback f).obj N).presheaf.map (homOfLE (show
            imagePreimageOpen ((Opens.map f.base).obj V) ((Opens.map f.base).obj U'.unop) ≤
              imagePreimageOpen ((Opens.map f.base).obj V) ((Opens.map f.base).obj U.unop)
            from fun x hx ↦ by
              obtain ⟨y, hy, rfl⟩ := hx
              exact ⟨y, i.unop.le hy, rfl⟩)).op (transposeApp f V φ U.unop t)
        rw [transposeApp_apply, transposeApp_apply,
          presheaf_map_map M (homOfLE inf_le_left) (homOfLE i.unop.le)
            (homOfLE (inf_le_inf_right V i.unop.le)) (homOfLE inf_le_left),
          φ.naturality (inf_le_inf_right V i.unop.le) inf_le_right, unitApp_map,
          map_map_of_le, map_map_of_le] }
    (fun U r t ↦ by
      change transposeApp f V φ U.unop (r • t) =
        resRing (imagePreimageOpen_le_left ((Opens.map f.base).obj V) _) (mapRing f U.unop r) •
          transposeApp f V φ U.unop t
      rw [transposeApp_apply, transposeApp_apply, Modules.map_smul, LinearMap.map_smul]
      erw [unitApp_smul]
      rw [Modules.map_smul]
      congr 1
      rw [mapRing_map, ← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The pullback `f^* φ : (f^* M)|_{f⁻¹ V} → (f^* N)|_{f⁻¹ V}` of a local homomorphism
`φ : M|_V → N|_V`, characterized by `f^* φ (f^* t) = f^* (φ t)` (`HomOn.inverseImage_app_unit`,
`HomOn.ext_of_app_unit`). -/
def HomOn.inverseImage (V : Opens Y) (φ : HomOn M N V) :
    HomOn ((pullback f).obj M) ((pullback f).obj N) ((Opens.map f.base).obj V) :=
  HomOn.ofRestrictOpenPushforward _
    (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (φ.pullbackTranspose f V))

/-- The section formula `f^* φ (f^* t) = f^* (φ t)` for the pullback of a local homomorphism. -/
theorem HomOn.inverseImage_app_unit (V U : Opens Y) (hUV : U ≤ V) (φ : HomOn M N V)
    (t : M.presheaf.obj (op U)) :
    (φ.inverseImage f V).app ((Opens.map f.base).obj U) ((Opens.map f.base).monotone hUV)
        (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t) =
      ((pullbackPushforwardAdjunction f).unit.app N).val.app (op U) (φ.app U hUV t) := by
  have key := homEquiv_app f _
    (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (φ.pullbackTranspose f V)) U t
  rw [Equiv.apply_symm_apply] at key
  rw [HomOn.inverseImage, HomOn.ofRestrictOpenPushforward_app]
  erw [← key]
  change ((pullback f).obj N).presheaf.map _ (transposeApp f V φ U t) = _
  rw [transposeApp_apply, map_map_of_le]
  have hU : U ≤ U ⊓ V := le_inf le_rfl hUV
  refine Eq.trans (unitApp_map f N hU _).symm ?_
  congr 1
  rw [← φ.naturality hU inf_le_right, map_map_of_le, map_of_le_self]

/-- Uniqueness: two local homomorphisms `(f^* M)|_{f⁻¹ V} → P|_{f⁻¹ V}` agreeing on the images
`f^* t` of the sections `t` of `M` over the opens `U ⊆ V` are equal. -/
theorem HomOn.ext_of_app_unit {V : Opens Y} {P : X.Modules}
    {ψ₁ ψ₂ : HomOn ((pullback f).obj M) P ((Opens.map f.base).obj V)}
    (h : ∀ (U : Opens Y) (hUV : U ≤ V) (t : M.presheaf.obj (op U)),
      ψ₁.app ((Opens.map f.base).obj U) ((Opens.map f.base).monotone hUV)
          (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t) =
        ψ₂.app ((Opens.map f.base).obj U) ((Opens.map f.base).monotone hUV)
          (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t)) :
    ψ₁ = ψ₂ := by
  rw [← HomOn.ofRestrictOpenPushforward_toRestrictOpenPushforward ψ₁,
    ← HomOn.ofRestrictOpenPushforward_toRestrictOpenPushforward ψ₂]
  congr 1
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  ext U t
  rw [homEquiv_app, homEquiv_app, HomOn.toRestrictOpenPushforward_app,
    HomOn.toRestrictOpenPushforward_app]
  have e : ((pullback f).obj M).presheaf.map
      (homOfLE (imagePreimageOpen_le_left _ ((Opens.map f.base).obj U.unop))).op
        (unitApp f M U.unop t) =
      ((pullback f).obj M).presheaf.map (homOfLE (imagePreimageOpen_map_le f U.unop V)).op
        (unitApp f M (U.unop ⊓ V) (M.presheaf.map (homOfLE inf_le_left).op t)) := by
    rw [unitApp_map, map_map_of_le]
  erw [e]
  rw [ψ₁.naturality (imagePreimageOpen_map_le f U.unop V)
      ((Opens.map f.base).monotone inf_le_right),
    ψ₂.naturality (imagePreimageOpen_map_le f U.unop V)
      ((Opens.map f.base).monotone inf_le_right), h _ inf_le_right]

lemma HomOn.inverseImage_add (V : Opens Y) (φ φ' : HomOn M N V) :
    (φ + φ').inverseImage f V = φ.inverseImage f V + φ'.inverseImage f V := by
  refine HomOn.ext_of_app_unit f fun U hUV t ↦ ?_
  rw [HomOn.add_app, LinearMap.add_apply, inverseImage_app_unit f V U hUV,
    inverseImage_app_unit f V U hUV, inverseImage_app_unit f V U hUV, HomOn.add_app,
    LinearMap.add_apply, map_add]

lemma HomOn.inverseImage_restrict {V V' : Opens Y} (h : V' ≤ V) (φ : HomOn M N V) :
    (φ.inverseImage f V).restrict ((Opens.map f.base).monotone h) =
      (φ.restrict h).inverseImage f V' := by
  refine HomOn.ext_of_app_unit f fun U hUV t ↦ ?_
  rw [HomOn.restrict_app, inverseImage_app_unit f V U (hUV.trans h),
    inverseImage_app_unit f V' U hUV, HomOn.restrict_app]

private lemma HomOn.inverseImage_smul (V : Opens Y) (r : Y.presheaf.obj (op V)) (φ : HomOn M N V) :
    (r • φ).inverseImage f V = mapRing f V r • φ.inverseImage f V := by
  refine HomOn.ext_of_app_unit f fun U hUV t ↦ ?_
  rw [HomOn.smul_app, LinearMap.smul_apply, inverseImage_app_unit f V U hUV,
    inverseImage_app_unit f V U hUV, HomOn.smul_app, LinearMap.smul_apply]
  refine (unitApp_smul f N U ((Y.presheaf.map (homOfLE hUV).op) r) (φ.app U hUV t)).trans ?_
  congr 1
  exact mapRing_map f hUV r

variable (M N)

/-- The adjoint transpose `ℋom(M, N) ⟶ f_* ℋom(f^* M, f^* N)` of the canonical comparison: on
sections over `V` it sends a local homomorphism `φ : M|_V → N|_V` to its pullback
`f^* φ : (f^* M)|_{f⁻¹ V} → (f^* N)|_{f⁻¹ V}` (`HomOn.inverseImage`). -/
def sheafHomPullbackTranspose :
    sheafHom M N ⟶ (pushforward f).obj (sheafHom ((pullback f).obj M) ((pullback f).obj N)) where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun φ : HomOn M N V.unop ↦ φ.inverseImage f V.unop) (HomOn.inverseImage_add f V.unop))
      naturality V V' i := by
        ext φ
        exact (HomOn.inverseImage_restrict f i.unop.le φ).symm }
    (fun V r φ ↦ HomOn.inverseImage_smul f V.unop r φ)

/-- The canonical comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` for a morphism of locally ringed
spaces `f : X ⟶ Y` (EGA 0_I 4.4.6): the adjoint of `sheafHomPullbackTranspose`. -/
def sheafHomPullbackComparison :
    (pullback f).obj (sheafHom M N) ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj N) :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (sheafHomPullbackTranspose f M N)

/-- The canonical comparison satisfies the section formula `f^* φ (f^* t) = f^* (φ t)`. -/
theorem isSheafHomPullbackComparison_sheafHomPullbackComparison :
    IsSheafHomPullbackComparison f (sheafHomPullbackComparison f M N) := by
  intro V U hUV φ t
  rw [sheafHomPullbackComparison, Equiv.apply_symm_apply]
  exact HomOn.inverseImage_app_unit f V U hUV φ t

end Comparison

/-- EGA 0_I 4.4.6: for a morphism of locally ringed spaces `f : X ⟶ Y` and `𝒪_Y`-modules `M`,
`N`, the canonical comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` exists, i.e. there is a
morphism satisfying the section formula `f^* φ (f^* t) = f^* (φ t)`
(`sheafHomPullbackComparison`). -/
theorem sheafHomPullbackComparisonStatement : SheafHomPullbackComparisonStatement.{u} :=
  fun _ _ f M N ↦ ⟨sheafHomPullbackComparison f M N,
    isSheafHomPullbackComparison_sheafHomPullbackComparison f M N⟩

/-- Stacks Project, Tag 0C6I; EGA 0_I 6.7.6: along a morphism of locally ringed spaces with flat
maps on stalks, inverse images commute with `ℋom` out of a module of finite presentation,
compatibly with global sections (`SheafHomPullbackStatement`, now unconditional). -/
theorem sheafHomPullbackStatement : SheafHomPullbackStatement.{u} :=
  sheafHomPullbackStatement_of_comparison sheafHomPullbackComparisonStatement

end AlgebraicGeometry.LocallyRingedSpace.Modules
