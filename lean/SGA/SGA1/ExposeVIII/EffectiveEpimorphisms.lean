/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.MorphismDescent

/-!
# SGA 1, VIII.5.1: epimorphisms and effective epimorphisms

Let `g : S' ⟶ S` be a surjective morphism of schemes.

* a) If `𝒪_S ⟶ g_* 𝒪_{S'}` is injective, `g` is an epimorphism of schemes and of ringed spaces. The statement
  for schemes is `epi_of_surjective_of_injective_app` (`MorphismDescent`). The one for ringed spaces is
  `epi_toShHom`.
* b) Let `S'' = S' ×_S S'`. If `S` is a topological quotient of `S'` and `𝒪_S ⟶ g_* 𝒪_{S'} ⇉ h_* 𝒪_{S''}` is
  exact, then `S'' ⇉ S' ⟶ S` is exact in the category of schemes (`isColimit_cofork_scheme`), of locally
  ringed spaces (`isColimit_cofork_locallyRingedSpace`) and of ringed spaces
  (`isColimit_cofork_sheafedSpace`). So `g` is an effective epimorphism of schemes
  (`effectiveEpi_of_isQuotientMap`).

As SGA remarks, the argument works for all ringed spaces: see `PresheafedSpace.descHom`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology AlgebraicGeometry

namespace AlgebraicGeometry.PresheafedSpace

variable {X S W Z : PresheafedSpace.{u} CommRingCat.{u}}

/-- Restriction of sections along an inclusion of open sets, for the sheaf of a ringed space. -/
abbrev resSec (X : PresheafedSpace.{u} CommRingCat.{u}) {U V : Opens X} (h : V ≤ U) :
    X.presheaf.obj (op U) ⟶ X.presheaf.obj (op V) := X.presheaf.map (homOfLE h).op

lemma resSec_resSec (X : PresheafedSpace.{u} CommRingCat.{u}) {U V T : Opens X} (h : V ≤ U) (h' : T ≤ V)
    (s : X.presheaf.obj (op U)) : X.resSec h' (X.resSec h s) = X.resSec (h'.trans h) s := by
  rw [← CommRingCat.comp_apply, resSec, resSec, resSec, ← X.presheaf.map_comp]
  rfl

lemma resSec_self (X : PresheafedSpace.{u} CommRingCat.{u}) {U : Opens X} (h : U ≤ U)
    (s : X.presheaf.obj (op U)) : X.resSec h s = s := by
  have : (homOfLE h).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [resSec, this, X.presheaf.map_id]
  rfl

lemma app_resSec (f : X ⟶ S) {U V : Opens S} (h : V ≤ U) (s : S.presheaf.obj (op U)) :
    f.c.app (op V) (S.resSec h s) = X.resSec (fun _ hx ↦ h hx) (f.c.app (op U) s) :=
  ConcreteCategory.congr_hom (f.c.naturality (homOfLE h).op) s

lemma comp_app_apply (f : X ⟶ S) (g : S ⟶ Z) (U : Opens Z) (s : Z.presheaf.obj (op U)) :
    (f ≫ g).c.app (op U) s = f.c.app (op ((Opens.map g.base).obj U)) (g.c.app (op U) s) := by
  rw [comp_c_app]
  rfl

lemma app_eq_of_eq {f f' : X ⟶ S} (h : f = f') (U : Opens S) (s : S.presheaf.obj (op U)) :
    f.c.app (op U) s = X.resSec (by subst h; exact le_rfl) (f'.c.app (op U) s) := by
  subst h
  exact (resSec_self X _ _).symm

/-- Two morphisms of ringed spaces are equal if they agree on points and on sections. -/
lemma hom_ext_apply {f f' : X ⟶ S} (h : ∀ x, f.base x = f'.base x)
    (h' : ∀ (U : Opens S) (s : S.presheaf.obj (op U)) (hU : (Opens.map f.base).obj U ≤ (Opens.map f'.base).obj U),
      f.c.app (op U) s = X.resSec hU (f'.c.app (op U) s)) : f = f' := by
  have hb : f.base = f'.base := TopCat.hom_ext (ContinuousMap.ext h)
  refine PresheafedSpace.ext f f' hb ?_
  ext U s
  have h1 := h' U s (by rw [hb])
  rw [NatTrans.comp_app, CommRingCat.comp_apply]
  change X.presheaf.map _ (f.c.app (op U) s) = _
  rw [h1]
  change (X.resSec _ ≫ X.presheaf.map _) _ = _
  rw [resSec, ← X.presheaf.map_comp]
  have : ∀ φ : op ((Opens.map f'.base).obj U) ⟶ op ((Opens.map f'.base).obj U),
      X.presheaf.map φ (f'.c.app (op U) s) = f'.c.app (op U) s := fun φ ↦ by
    rw [Subsingleton.elim φ (𝟙 _), X.presheaf.map_id]
    rfl
  exact this _

/-- VIII.5.1 a) for ringed spaces: a surjective morphism `g : X ⟶ S` such that `𝒪_S ⟶ g_* 𝒪_X` is injective is
an epimorphism. -/
theorem epi_of_surjective_of_injective (g : X ⟶ S) (hs : Function.Surjective g.base)
    (hg : ∀ U, Function.Injective (g.c.app (op U))) : Epi g where
  left_cancellation {Z} f f' e := by
    refine hom_ext_apply (fun s ↦ ?_) fun U s hU ↦ hg _ ?_
    · obtain ⟨x, rfl⟩ := hs s
      exact congrArg (fun φ : X ⟶ Z ↦ φ.base x) e
    · rw [app_resSec, ← comp_app_apply, ← comp_app_apply, app_eq_of_eq e]
      rfl

section Descent

variable (g : X ⟶ S) (p₁ p₂ : W ⟶ X) (w : p₁ ≫ g = p₂ ≫ g)

include w in
lemma preimage_preimage_le (U : Opens S) : (Opens.map p₁.base).obj ((Opens.map g.base).obj U) ≤
    (Opens.map p₂.base).obj ((Opens.map g.base).obj U) := by
  intro y hy
  have : g.base (p₁.base y) = g.base (p₂.base y) := congrArg (fun φ : W ⟶ S ↦ φ.base y) w
  change g.base (p₂.base y) ∈ U
  rw [← this]
  exact hy

/-- The sequence `𝒪_S ⟶ g_* 𝒪_X ⇉ h_* 𝒪_W` is exact, where `h = g p₁ = g p₂`. -/
def IsExactOnSections : Prop :=
  ∀ (U : Opens S) (s : X.presheaf.obj (op ((Opens.map g.base).obj U))),
    p₁.c.app (op _) s = W.resSec (preimage_preimage_le g p₁ p₂ w U) (p₂.c.app (op _) s) →
      ∃! t : S.presheaf.obj (op U), g.c.app (op U) t = s

variable {g p₁ p₂ w} (hex : IsExactOnSections g p₁ p₂ w)

include hex in
lemma IsExactOnSections.injective (U : Opens S) : Function.Injective (g.c.app (op U)) := by
  intro a b hab
  have h : p₁.c.app (op _) (g.c.app (op U) a) =
      W.resSec (preimage_preimage_le g p₁ p₂ w U) (p₂.c.app (op _) (g.c.app (op U) a)) := by
    rw [← comp_app_apply, ← comp_app_apply, app_eq_of_eq w]
    rfl
  exact (hex U _ h).unique rfl hab.symm

variable (hq : IsQuotientMap g.base) (hp : ∀ x y, g.base x = g.base y → ∃ z, p₁.base z = x ∧ p₂.base z = y)
  (φ : X ⟶ Z) (hφ : p₁ ≫ φ = p₂ ≫ φ)

/-- The map `S → Z` on points, for a morphism `φ : X ⟶ Z` that is compatible with `p₁` and `p₂`. -/
noncomputable def descBase : S.carrier ⟶ Z.carrier :=
  TopCat.ofHom (hq.lift φ.base.hom fun x y hxy ↦ by
    obtain ⟨z, rfl, rfl⟩ := hp x y hxy
    exact congrArg (fun ψ : W ⟶ Z ↦ ψ.base z) hφ)

lemma descBase_apply (x : X) : descBase hq hp φ hφ (g.base x) = φ.base x := by
  have := hq.lift_comp φ.base.hom fun x y hxy ↦ by
    obtain ⟨z, rfl, rfl⟩ := hp x y hxy
    exact congrArg (fun ψ : W ⟶ Z ↦ ψ.base z) hφ
  exact congrArg (fun f : C(X, Z) ↦ f x) this

lemma preimage_descBase_le (V : Opens Z) :
    (Opens.map g.base).obj ((Opens.map (descBase hq hp φ hφ)).obj V) ≤ (Opens.map φ.base).obj V := by
  intro x hx
  change φ.base x ∈ V
  rw [← descBase_apply hq hp φ hφ]
  exact hx

/-- The section `φ^♯(z)` is compatible with `p₁` and `p₂`. -/
lemma descBase_compatible (V : Opens Z) (z : Z.presheaf.obj (op V)) :
    p₁.c.app (op _) (X.resSec (preimage_descBase_le hq hp φ hφ V) (φ.c.app (op V) z)) =
      W.resSec (preimage_preimage_le g p₁ p₂ w _)
        (p₂.c.app (op _) (X.resSec (preimage_descBase_le hq hp φ hφ V) (φ.c.app (op V) z))) := by
  rw [app_resSec, app_resSec, ← comp_app_apply, ← comp_app_apply, app_eq_of_eq hφ]
  erw [resSec_resSec, resSec_resSec]
  rfl

/-- The section of `S` that corresponds to `z ∈ 𝒪_Z(V)`. -/
noncomputable def descSec (V : Opens Z) (z : Z.presheaf.obj (op V)) :
    S.presheaf.obj (op ((Opens.map (descBase hq hp φ hφ)).obj V)) :=
  (hex _ _ (descBase_compatible (w := w) hq hp φ hφ V z)).choose

lemma app_descSec (V : Opens Z) (z : Z.presheaf.obj (op V)) :
    g.c.app (op _) (descSec hex hq hp φ hφ V z) =
      X.resSec (preimage_descBase_le hq hp φ hφ V) (φ.c.app (op V) z) :=
  (hex _ _ (descBase_compatible (w := w) hq hp φ hφ V z)).choose_spec.1

/-- The ring homomorphism `𝒪_Z(V) → 𝒪_S(ψ⁻¹V)`. -/
noncomputable def descRingHom (V : Opens Z) :
    Z.presheaf.obj (op V) →+* S.presheaf.obj (op ((Opens.map (descBase hq hp φ hφ)).obj V)) where
  toFun := descSec hex hq hp φ hφ V
  map_one' := hex.injective _ (by rw [app_descSec, map_one, map_one, map_one])
  map_mul' a b := hex.injective _ (by rw [app_descSec, map_mul, map_mul, map_mul, app_descSec, app_descSec])
  map_zero' := hex.injective _ (by rw [app_descSec, map_zero, map_zero, map_zero])
  map_add' a b := hex.injective _ (by rw [app_descSec, map_add, map_add, map_add, app_descSec, app_descSec])

/-- VIII.5.1 b): the morphism `ψ : S ⟶ Z` with `g ≫ ψ = φ`, for a morphism `φ : X ⟶ Z` of ringed spaces with
`p₁ ≫ φ = p₂ ≫ φ`. -/
noncomputable def descHom : S ⟶ Z where
  base := descBase hq hp φ hφ
  c :=
    { app := fun V ↦ CommRingCat.ofHom (descRingHom hex hq hp φ hφ (unop V))
      naturality := fun V V' i ↦ by
        refine CommRingCat.hom_ext (RingHom.ext fun z ↦ hex.injective _ ?_)
        have hle : unop V' ≤ unop V := leOfHom i.unop
        change g.c.app (op _) (descSec hex hq hp φ hφ (unop V') (Z.resSec hle z)) =
          g.c.app (op _) (S.resSec (fun _ hx ↦ hle hx) (descSec hex hq hp φ hφ (unop V) z))
        rw [app_descSec, app_resSec]
        refine Eq.trans ?_ (app_resSec g _ _).symm
        rw [app_descSec]
        erw [resSec_resSec, resSec_resSec] }

lemma comp_descHom : g ≫ descHom hex hq hp φ hφ = φ := by
  refine hom_ext_apply (fun x ↦ descBase_apply hq hp φ hφ x) fun V z hV ↦ ?_
  rw [comp_app_apply]
  exact app_descSec hex hq hp φ hφ V z

end Descent

end AlgebraicGeometry.PresheafedSpace

namespace SGA.SGA1.ExposeVIII

open AlgebraicGeometry.PresheafedSpace (IsExactOnSections descHom comp_descHom epi_of_surjective_of_injective)

/-- **VIII.5.1 a)** for ringed spaces: a surjective morphism of schemes `g : S' ⟶ S` such that
`𝒪_S ⟶ g_* 𝒪_{S'}` is injective is an epimorphism of ringed spaces. (For schemes, see
`epi_of_surjective_of_injective_app`.) -/
theorem epi_toShHom {S S' : Scheme.{u}} (g : S' ⟶ S) [Surjective g]
    (hg : ∀ U : S.Opens, Function.Injective (g.app U)) : Epi g.toLRSHom.toShHom := by
  let γ : S'.toPresheafedSpace ⟶ S.toPresheafedSpace := g.toLRSHom.toHom
  have h : Epi γ := epi_of_surjective_of_injective γ g.surjective fun U ↦ hg U
  refine ⟨fun {Z} a b hab ↦ InducedCategory.hom_ext ?_⟩
  exact (cancel_epi γ).1 (congrArg InducedCategory.Hom.hom hab)

section Schemes

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- The hypothesis of VIII.5.1 b): the sequence `𝒪_S ⟶ g_* 𝒪_{S'} ⇉ h_* 𝒪_{S''}` is exact, with
`S'' = S' ×_S S'`. That is, for every open `U ⊆ S`, a section of `𝒪_{S'}` over `g⁻¹(U)` whose two inverse images in
`S''` agree comes from a unique section of `𝒪_S` over `U`. -/
def IsExactSequence : Prop :=
  ∀ (U : S.Opens) (s : Γ(S', g ⁻¹ᵁ U)),
    (pullback.fst g g).app (g ⁻¹ᵁ U) s =
      (pullback g g).presheaf.map (eqToHom (by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition])).op
        ((pullback.snd g g).app (g ⁻¹ᵁ U) s) →
      ∃! t : Γ(S, U), g.app U t = s

variable {g}

private lemma isExactOnSections (hex : IsExactSequence g) :
    IsExactOnSections g.toLRSHom.toHom (pullback.fst g g).toLRSHom.toHom
      (pullback.snd g g).toLRSHom.toHom
      (congrArg (fun φ : pullback g g ⟶ S ↦ φ.toLRSHom.toHom) pullback.condition) := by
  intro U s hs
  refine hex U s (hs.trans ?_)
  rfl

private lemma exists_point (x y : S') (h : g x = g y) :
    ∃ z, pullback.fst g g z = x ∧ pullback.snd g g z = y :=
  Scheme.Pullback.exists_preimage_pullback x y h

variable (g) in
/-- The fork `S'' ⇉ S' ⟶ S` in the category of locally ringed spaces. -/
noncomputable abbrev lrsCofork : Cofork (pullback.fst g g).toLRSHom (pullback.snd g g).toLRSHom :=
  Cofork.ofπ g.toLRSHom (congrArg Scheme.Hom.toLRSHom (pullback.condition (f := g) (g := g)))

variable (g) in
/-- The fork `S'' ⇉ S' ⟶ S` in the category of ringed spaces. -/
noncomputable abbrev ringedCofork :
    Cofork (pullback.fst g g).toLRSHom.toShHom (pullback.snd g g).toLRSHom.toShHom :=
  Cofork.ofπ g.toLRSHom.toShHom
    (congrArg (fun φ : pullback g g ⟶ S ↦ φ.toLRSHom.toShHom) pullback.condition)

variable (hq : IsQuotientMap g) (hex : IsExactSequence g)

include hex in
private lemma injective_app (U : S.Opens) : Function.Injective (g.app U) :=
  (isExactOnSections hex).injective U

include hq hex in
private lemma exists_comp_eq {Z : PresheafedSpace.{u} CommRingCat.{u}}
    (φ : S'.toPresheafedSpace ⟶ Z)
    (hφ : (pullback.fst g g).toLRSHom.toHom ≫ φ = (pullback.snd g g).toLRSHom.toHom ≫ φ) :
    ∃ ψ : S.toPresheafedSpace ⟶ Z, g.toLRSHom.toHom ≫ ψ = φ :=
  ⟨descHom (isExactOnSections hex) hq exists_point φ hφ,
    comp_descHom (isExactOnSections hex) hq exists_point φ hφ⟩

include hq hex in
private lemma exists_comp_eq_lrs {Z : LocallyRingedSpace.{u}} (φ : S'.toLocallyRingedSpace ⟶ Z)
    (hφ : (pullback.fst g g).toLRSHom ≫ φ = (pullback.snd g g).toLRSHom ≫ φ) :
    ∃ ψ : S.toLocallyRingedSpace ⟶ Z, g.toLRSHom ≫ ψ = φ := by
  obtain ⟨ψ, hψ⟩ := exists_comp_eq hq hex φ.toHom (congrArg LocallyRingedSpace.Hom.toHom hφ)
  -- `ψ` is local, because `φ = g ≫ ψ` is and `g` is surjective
  have hloc' (x : S') : IsLocalHom
      (PresheafedSpace.Hom.stalkMap (X := S'.toPresheafedSpace) (Y := Z.toPresheafedSpace)
        ((g.toLRSHom.toHom : S'.toPresheafedSpace ⟶ S.toPresheafedSpace) ≫ ψ) x).hom := by
    rw [hψ]
    exact φ.prop x
  have hloc (y : S) : IsLocalHom (PresheafedSpace.Hom.stalkMap ψ y).hom := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    refine ⟨fun a ha ↦ ?_⟩
    have h := hloc' x
    rw [PresheafedSpace.stalkMap.comp] at h
    refine h.1 a ?_
    exact ha.map (PresheafedSpace.Hom.stalkMap
      (g.toLRSHom.toHom : S'.toPresheafedSpace ⟶ S.toPresheafedSpace) x).hom
  exact ⟨⟨ψ, hloc⟩, LocallyRingedSpace.Hom.ext' hψ⟩

include hq hex in
private lemma epi_toLRSHom : Epi g.toLRSHom := by
  have : Surjective g := ⟨hq.surjective⟩
  let γ : S'.toPresheafedSpace ⟶ S.toPresheafedSpace := g.toLRSHom.toHom
  have h : Epi γ := epi_of_surjective_of_injective γ g.surjective fun U ↦ injective_app hex U
  refine ⟨fun {Z} a b hab ↦ LocallyRingedSpace.Hom.ext' ?_⟩
  exact (cancel_epi γ).1 (congrArg LocallyRingedSpace.Hom.toHom hab)

/-- **VIII.5.1 b)** for ringed spaces: if `S` is a topological quotient of `S'`, and
`𝒪_S ⟶ g_* 𝒪_{S'} ⇉ h_* 𝒪_{S''}` is exact, then `S'' ⇉ S' ⟶ S` is exact in the category of ringed spaces. -/
noncomputable def isColimit_cofork_sheafedSpace : IsColimit (ringedCofork g) :=
  have : Surjective g := ⟨hq.surjective⟩
  have := epi_toShHom g (injective_app hex)
  Cofork.IsColimit.ofExistsUnique fun s ↦ by
    obtain ⟨ψ, hψ⟩ := exists_comp_eq hq hex s.π.hom (congrArg InducedCategory.Hom.hom s.condition)
    exact ⟨InducedCategory.homMk ψ, InducedCategory.hom_ext hψ, fun m hm ↦
      (cancel_epi g.toLRSHom.toShHom).1 (hm.trans (InducedCategory.hom_ext hψ).symm)⟩

/-- **VIII.5.1 b)** for locally ringed spaces: under the same hypotheses, `S'' ⇉ S' ⟶ S` is exact in the category
of locally ringed spaces. -/
noncomputable def isColimit_cofork_locallyRingedSpace : IsColimit (lrsCofork g) :=
  have := epi_toLRSHom hq hex
  Cofork.IsColimit.ofExistsUnique fun s ↦ by
    obtain ⟨ψ, hψ⟩ := exists_comp_eq_lrs hq hex s.π s.condition
    exact ⟨ψ, hψ, fun m hm ↦ (cancel_epi g.toLRSHom).1 (hm.trans hψ.symm)⟩

/-- **VIII.5.1 b)**: under the same hypotheses, `S'' ⇉ S' ⟶ S` is exact in the category of schemes. -/
noncomputable def isColimit_cofork_scheme :
    IsColimit (Cofork.ofπ g (pullback.condition (f := g) (g := g))) :=
  have : Surjective g := ⟨hq.surjective⟩
  have := epi_of_surjective_of_injective_app g (injective_app hex)
  Cofork.IsColimit.ofExistsUnique fun s ↦ by
    obtain ⟨ψ, hψ⟩ := exists_comp_eq_lrs hq hex s.π.toLRSHom
      (congrArg Scheme.Hom.toLRSHom s.condition)
    let ψ' : S ⟶ s.pt := ⟨ψ⟩
    have hψ' : g ≫ ψ' = s.π := Scheme.Hom.ext' hψ
    exact ⟨ψ', hψ', fun m hm ↦ (cancel_epi g).1 (hm.trans hψ'.symm)⟩

include hq hex in
/-- **VIII.5.1 b)**: let `g : S' ⟶ S` be a morphism of schemes that makes `S` a topological quotient of `S'` (in
particular it is surjective). If `𝒪_S ⟶ g_* 𝒪_{S'} ⇉ h_* 𝒪_{S''}` is exact, `g` is an effective epimorphism. -/
theorem effectiveEpi_of_isQuotientMap : EffectiveEpi g := by
  have hc := isColimit_cofork_scheme hq hex
  refine ⟨⟨⟨fun e h ↦ Cofork.IsColimit.desc hc e (h _ _ pullback.condition), fun e h ↦ ?_,
    fun e h m hm ↦ ?_⟩⟩⟩
  · exact Cofork.IsColimit.π_desc' hc e _
  · refine Cofork.IsColimit.hom_ext hc ?_
    rw [Cofork.IsColimit.π_desc' hc e _]
    exact hm

end Schemes

end SGA.SGA1.ExposeVIII
