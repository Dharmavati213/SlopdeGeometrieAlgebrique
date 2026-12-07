/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import SGA.Foundations.GroupScheme.DiagonalizableExamples
import SGA.Foundations.GroupScheme.DiagonalizableKernel
import SGA.Foundations.GroupScheme.LocallyConstantUnits
import SGA.SGA1.ExposeII.QuasiFinite

/-!
# SGA 1, Exposé XI, 6.1–6.3: the Kummer group over any scheme

Let `S` be a scheme and `n > 0`. The Kummer group `μ_n` over `S` is the diagonalizable group
`D_S(ℤ/n)` (`kummerGroup`). It is the kernel of the `n`-th power map of `𝔾_m = D_S(ℤ)`
(`isPullback_unit_kummerGroup`), and its points are the `n`-th roots of unity.

* XI.6.1: `μ_n` is finite and locally free of rank `n`; it is étale if and only if `n` is nonzero in
  every residue field; the `n`-th power map of `𝔾_m` is flat and surjective.
* XI.6.2: `μ_n` is the base change of the group over `Spec ℤ` (`baseChangeKummerGroupIso`).
* XI.6.3: homomorphisms from a constant group `M_S` to `G` are the homomorphisms `M → G(S)`
  (`bijective_constantHomSections`). For `M = ℤ/n` and `G = μ_n` they are the `n`-th roots of unity
  over `S` (`bijective_rootOfHom`). The homomorphism given by `ζ` is an isomorphism if and only if
  `ζ` is a primitive `n`-th root of unity in every residue field
  (`isIso_constantKummerHom_iff`). If `n` is nonzero in every residue field, this means that `ζ` has
  order exactly `n` on every connected component (`isPrimitiveAtPoints_iff`). So `μ_n` and
  `(ℤ/n)_S` are isomorphic if and only if `n` is nonzero in all residue fields and there is such a
  `ζ` (`nonempty_constantKummerIso_iff`).
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

noncomputable section

variable (S : Scheme.{u}) (n : ℕ)

/-- The group `ℤ/n`, written multiplicatively, in the universe `u`. -/
abbrev MulZMod (n : ℕ) : Type u := Multiplicative (ULift.{u} (ZMod n))

/-- The group `ℤ`, written multiplicatively, in the universe `u`. -/
abbrev MulInt : Type u := Multiplicative (ULift.{u} ℤ)

/-- XI.6.1, XI.6.2: the Kummer group `μ_n` over `S`, as the diagonalizable group `D_S(ℤ/n)`. -/
abbrev kummerGroup : Over S := diagonalizableGroup S (MulZMod.{u} n)

section Generalities

instance [NeZero n] : Finite (MulZMod.{u} n) :=
  inferInstanceAs (Finite (ULift.{u} (ZMod n)))

lemma natCard_mulZMod : Nat.card (MulZMod.{u} n) = n := by
  rw [MulZMod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Equiv.ulift, Nat.card_zmod]

/-- XI.6.1: `μ_n` is finite over `S`. -/
instance isFinite_kummerGroup [NeZero n] : IsFinite (kummerGroup S n).hom :=
  isFinite_diagonalizableGroup S _

/-- XI.6.1: `μ_n` is flat over `S`. -/
instance flat_kummerGroup : Flat (kummerGroup S n).hom := by
  have h : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) (MulZMod.{u} n))))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _) h

/-- XI.6.1: `μ_n` has rank `n` over `S`. -/
theorem finrank_kummerGroup [NeZero n] (s : S) : (kummerGroup S n).hom.finrank s = n := by
  rw [finrank_diagonalizableGroup, natCard_mulZMod]

/-- XI.6.1: `μ_n` is étale over `S` if and only if `n` is nonzero in every residue field of `S`, i.e.
the characteristic of every point is prime to `n`. -/
theorem etale_kummerGroup_iff [NeZero n] :
    Etale (kummerGroup S n).hom ↔ ∀ s : S, (n : S.residueField s) ≠ 0 := by
  have htop : CommGroup.torsion (MulZMod.{u} n) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ isOfFinOrder_of_finite x
  have hcard : Nat.card (CommGroup.torsion (MulZMod.{u} n)) = n := by
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, natCard_mulZMod]
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨fun _ s ↦ isEmptyElim s, fun _ ↦ ?_⟩
    have : IsEmpty (kummerGroup S n).left := Function.isEmpty (kummerGroup S n).hom
    have : IsIso (kummerGroup S n).hom := inferInstance
    infer_instance
  rw [SGA.SGA1.ExposeII.etale_iff_smooth_and_locallyQuasiFinite, smooth_diagonalizableGroup_iff,
    hcard]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨inferInstance, h⟩, inferInstance⟩⟩

/-- The projection `ℤ → ℤ/n`. -/
def mulIntToZMod : MulInt.{u} →* MulZMod.{u} n :=
  AddMonoidHom.toMultiplicative
    ((AddEquiv.ulift.symm.toAddMonoidHom.comp (Int.castAddHom (ZMod n))).comp
      AddEquiv.ulift.toAddMonoidHom)

lemma mulIntToZMod_apply (m : ℤ) :
    mulIntToZMod.{u} n (.ofAdd ⟨m⟩) = .ofAdd ⟨(m : ZMod n)⟩ := rfl

lemma mulIntToZMod_surjective : Function.Surjective (mulIntToZMod.{u} n) := by
  intro x
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x).down
  refine ⟨.ofAdd ⟨m⟩, ?_⟩
  rw [mulIntToZMod_apply, hm]
  rfl

lemma ker_mulIntToZMod :
    (mulIntToZMod.{u} n).ker = (powMonoidHom n : MulInt.{u} →* MulInt.{u}).range := by
  ext x
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, x = .ofAdd (ULift.up m) := ⟨(Multiplicative.toAdd x).down, rfl⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, mulIntToZMod_apply]
  have h1 : (Multiplicative.ofAdd (ULift.up.{u} (m : ZMod n)) = 1) ↔ (m : ZMod n) = 0 :=
    ⟨fun h ↦ congrArg (fun x : MulZMod.{u} n ↦ (Multiplicative.toAdd x).down) h, fun h ↦ by
      rw [h]; rfl⟩
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨.ofAdd ⟨k⟩, ?_⟩
    refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
    simp
  · rintro ⟨k, hk⟩
    refine ⟨(Multiplicative.toAdd k).down, ?_⟩
    have := congrArg (fun x : MulInt.{u} ↦ (Multiplicative.toAdd x).down) hk
    simpa using this.symm

/-- XI.6.1: `μ_n` is the kernel of the `n`-th power map `u_n` of `𝔾_m = D_S(ℤ)`
(`diagonalizableGroupIntIso` identifies `D_S(ℤ)` with the multiplicative group). -/
theorem isPullback_unit_kummerGroup :
    IsPullback (diagonalizableMap S (mulIntToZMod.{u} n)) (toUnit _)
      ((𝟙 (diagonalizableGroup S MulInt.{u})) ^ n) η[diagonalizableGroup S MulInt.{u}] := by
  rw [← diagonalizableMap_powMonoidHom]
  exact isPullback_unit_diagonalizableMap (mulIntToZMod_surjective n) (ker_mulIntToZMod n)

/-- The `n`-th power map of `ℤ` is injective. -/
lemma powMonoidHom_mulInt_injective [NeZero n] :
    Function.Injective (powMonoidHom n : MulInt.{u} →* MulInt.{u}) := by
  intro x y h
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, x = .ofAdd (ULift.up a) := ⟨(Multiplicative.toAdd x).down, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℤ, y = .ofAdd (ULift.up b) := ⟨(Multiplicative.toAdd y).down, rfl⟩
  have h' := congrArg (fun x : MulInt.{u} ↦ (Multiplicative.toAdd x).down) h
  have h'' : a = b ∨ n = 0 := by simpa using h'
  rw [h''.resolve_right (NeZero.ne n)]

/-- XI.6.1: the `n`-th power map `u_n` of `𝔾_m` is flat and surjective. With
`isPullback_unit_kummerGroup` this is the exactness of the Kummer sequence
`0 → μ_n → 𝔾_m → 𝔾_m → 0` (criterion XI.4.2). -/
theorem flat_and_surjective_powMap [NeZero n] :
    Flat ((𝟙 (diagonalizableGroup S MulInt.{u})) ^ n).left ∧
      Surjective ((𝟙 (diagonalizableGroup S MulInt.{u})) ^ n).left := by
  rw [← diagonalizableMap_powMonoidHom]
  exact ⟨flat_diagonalizableMap S (powMonoidHom_mulInt_injective n),
    surjective_diagonalizableMap S (powMonoidHom_mulInt_injective n)⟩

/-- XI.6.2: the Kummer group is compatible with base change. In particular it is the base change of
the absolute Kummer group over `Spec ℤ`. -/
def baseChangeKummerGroupIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (GroupScheme.baseChange f).obj (Grp.mk (kummerGroup S n)) ≅ Grp.mk (kummerGroup S' n) :=
  baseChangeDiagonalizableGroupIso f

end Generalities

section ConstantGroup

variable {S} {M : Type u} [CommGroup M] {G : Over S} [GrpObj G]

/-- The open subscheme of `T` where a locally constant map is equal to `m`, as an `S`-scheme. -/
abbrev levelOver (T : Over S) (f : LocallyConstant T.left M) (m : M) : Over S :=
  Over.mk ((Scheme.level f m).ι ≫ T.hom)

/-- The inclusion of the open subscheme where `f` is equal to `m`. -/
abbrev levelι (T : Over S) (f : LocallyConstant T.left M) (m : M) : levelOver T f m ⟶ T :=
  Over.homMk (Scheme.level f m).ι

omit [CommGroup M] in
lemma iSup_level {T : Scheme.{u}} (f : LocallyConstant T M) : ⨆ m, Scheme.level f m = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨f x, rfl⟩

omit [CommGroup M] [GrpObj G] in
/-- Two `S`-morphisms from `T` are equal if they are equal on the open subschemes where `f` is
constant. -/
lemma hom_ext_level {T : Over S} (f : LocallyConstant T.left M) {a b : T ⟶ G}
    (h : ∀ m, levelι T f m ≫ a = levelι T f m ≫ b) : a = b := by
  ext1
  refine (T.left.openCoverOfIsOpenCover (Scheme.level f) (iSup_level f)).hom_ext _ _ fun m ↦ ?_
  exact congrArg CommaMorphism.left (h m)

omit [CommGroup M] in
lemma pullback_levelι {T : Over S} (f : LocallyConstant T.left M) (m : M) :
    Scheme.pullbackLocallyConstant (levelι T f m).left f =
      Scheme.pullbackLocallyConstant (levelOver T f m).hom (LocallyConstant.const S m) := by
  ext x
  exact x.2

variable (M G) in
/-- XI.6.3 (before the statement): a homomorphism from the constant group `M_S` to `G` defines a
homomorphism `M → G(S)`: the image of the constant maps. -/
def constantHomSections (φ : constantGroupFunctor S M ⟶ yonedaGrpObj G) :
    M →* (overSelf S ⟶ G) where
  toFun m := (φ.app (op (overSelf S))).hom (LocallyConstant.const S m)
  map_one' := map_one (φ.app (op (overSelf S))).hom
  map_mul' m m' := map_mul (φ.app (op (overSelf S))).hom (LocallyConstant.const S m)
    (LocallyConstant.const S m')

lemma app_const (φ : constantGroupFunctor S M ⟶ yonedaGrpObj G) (T : Over S)
    (f : LocallyConstant T.left M) (m : M) :
    levelι T f m ≫ (show T ⟶ G from (φ.app (op T)).hom f) =
      toOverSelf (levelOver T f m) ≫ constantHomSections M G φ m := by
  have h₁ := congr(($(φ.naturality (levelι T f m).op)).hom f)
  have h₂ := congr(($(φ.naturality (toOverSelf (levelOver T f m)).op)).hom
    (LocallyConstant.const S m))
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  exact congrArg _ (pullback_levelι f m)

/-- Given a homomorphism `χ : M → G(S)` and a locally constant map `f : T → M`, there is a point of
`G` over `T` which is equal to `χ m` where `f = m`. -/
lemma exists_glue_level (χ : M →* (overSelf S ⟶ G)) (T : Over S) (f : LocallyConstant T.left M) :
    ∃ a : T ⟶ G, ∀ m, levelι T f m ≫ a = toOverSelf (levelOver T f m) ≫ χ m := by
  let 𝒰 := T.left.openCoverOfIsOpenCover (Scheme.level f) (iSup_level f)
  let a : T.left ⟶ G.left := 𝒰.glueMorphisms
    (fun m ↦ ((Scheme.level f m).ι ≫ T.hom) ≫ (χ m).left) (fun m m' ↦ by
      by_cases h : m = m'
      · subst h
        have : pullback.fst (𝒰.f m) (𝒰.f m) = pullback.snd (𝒰.f m) (𝒰.f m) := by
          rw [← cancel_mono (𝒰.f m), pullback.condition]
        rw [this]
      · have : IsEmpty ↑(pullback (𝒰.f m) (𝒰.f m')) := by
          refine ⟨fun z ↦ h ?_⟩
          have e := congr(($(pullback.condition (f := 𝒰.f m) (g := 𝒰.f m'))) z)
          have e₁ : f (𝒰.f m (pullback.fst (𝒰.f m) (𝒰.f m') z)) = m :=
            (pullback.fst (𝒰.f m) (𝒰.f m') z).2
          have e₂ : f (𝒰.f m' (pullback.snd (𝒰.f m) (𝒰.f m') z)) = m' :=
            (pullback.snd (𝒰.f m) (𝒰.f m') z).2
          exact e₁.symm.trans ((congrArg f e).trans e₂)
        exact isInitialOfIsEmpty.hom_ext _ _)
  have ha (m : M) : (Scheme.level f m).ι ≫ a = ((Scheme.level f m).ι ≫ T.hom) ≫ (χ m).left :=
    𝒰.ι_glueMorphisms _ _ m
  have haT : a ≫ G.hom = T.hom := by
    refine 𝒰.hom_ext _ _ fun m ↦ ?_
    change (Scheme.level f m).ι ≫ a ≫ G.hom = (Scheme.level f m).ι ≫ T.hom
    rw [reassoc_of% (ha m), Over.w (χ m)]
    exact congrArg _ (Category.comp_id _)
  refine ⟨Over.homMk a haT, fun m ↦ ?_⟩
  ext1
  exact (ha m).trans (Category.assoc _ _ _)

/-- XI.6.3 (before the statement), for any group `M`: the homomorphisms from the constant group
`M_S` to an `S`-group `G` are the homomorphisms from `M` to `G(S)`. -/
theorem bijective_constantHomSections :
    Function.Bijective (constantHomSections (S := S) M G) := by
  constructor
  · intro φ ψ h
    refine NatTrans.ext (funext fun T ↦ GrpCat.hom_ext (MonoidHom.ext fun f ↦ ?_))
    refine hom_ext_level (T := T.unop) (G := G) f fun m ↦ ?_
    rw [app_const φ T.unop f m, app_const ψ T.unop f m, h]
  · intro χ
    choose a ha using fun T : Over S ↦ exists_glue_level χ T
    -- uniqueness of the glued points
    have huniq {T : Over S} (f : LocallyConstant T.left M) (b : T ⟶ G)
        (hb : ∀ m, levelι T f m ≫ b = toOverSelf (levelOver T f m) ≫ χ m) : a T f = b :=
      hom_ext_level f fun m ↦ (ha T f m).trans (hb m).symm
    -- the value of a glued point on a scheme over which `f` is constant
    have hval {T T' : Over S} (f : LocallyConstant T.left M) (g : T' ⟶ T) (m : M)
        (hg : ∀ x, f (g.left x) = m) : g ≫ a T f = toOverSelf T' ≫ χ m := by
      have hr : Set.range g.left ⊆ Set.range (Scheme.level f m).ι := by
        rintro _ ⟨x, rfl⟩
        exact ⟨⟨g.left x, hg x⟩, rfl⟩
      let l : T' ⟶ levelOver T f m := Over.homMk (IsOpenImmersion.lift (Scheme.level f m).ι g.left hr)
        (by
          change _ ≫ (Scheme.level f m).ι ≫ T.hom = _
          rw [IsOpenImmersion.lift_fac_assoc, Over.w g])
      have hl : l ≫ levelι T f m = g := by
        ext1
        exact IsOpenImmersion.lift_fac _ _ _
      rw [← hl, Category.assoc, ha T f m, ← Category.assoc]
      congr 1
      exact toOverSelf_unique _
    have hmul (T : Over S) (f f' : LocallyConstant T.left M) : a T (f * f') = a T f * a T f' := by
      refine hom_ext_level f fun m ↦ ?_
      refine hom_ext_level (T := levelOver T f m)
        (Scheme.pullbackLocallyConstant (levelι T f m).left f') fun m' ↦ ?_
      let g := levelι (levelOver T f m) (Scheme.pullbackLocallyConstant (levelι T f m).left f') m' ≫
        levelι T f m
      have h₁ : g ≫ a T (f * f') = toOverSelf _ ≫ χ (m * m') :=
        hval (f * f') g (m * m') fun x ↦ congr_arg₂ (· * ·) x.1.2 x.2
      have h₂ : g ≫ a T f = toOverSelf _ ≫ χ m := hval f g m fun x ↦ x.1.2
      have h₃ : g ≫ a T f' = toOverSelf _ ≫ χ m' := hval f' g m' fun x ↦ x.2
      rw [← Category.assoc, ← Category.assoc]
      change g ≫ _ = g ≫ _
      rw [MonObj.comp_mul, h₁, h₂, h₃, map_mul, MonObj.comp_mul]
    let φ : constantGroupFunctor S M ⟶ yonedaGrpObj G :=
      { app T := GrpCat.ofHom (MonoidHom.mk' (a T.unop) (hmul T.unop))
        naturality T T' g := by
          refine GrpCat.hom_ext (MonoidHom.ext fun f ↦ ?_)
          refine huniq (T := T'.unop) (Scheme.pullbackLocallyConstant g.unop.left f)
            (g.unop ≫ a T.unop f) fun m ↦ ?_
          rw [← Category.assoc]
          exact hval f _ m fun x ↦ x.2 }
    refine ⟨φ, MonoidHom.ext fun m ↦ ?_⟩
    refine huniq (T := overSelf S) (LocallyConstant.const S m) (χ m) fun m' ↦ ?_
    by_cases hm : m = m'
    · subst hm
      exact congrArg (· ≫ χ m) (toOverSelf_unique _)
    · have : IsEmpty (levelOver (overSelf S) (LocallyConstant.const S m) m').left :=
        ⟨fun x ↦ hm x.2⟩
      ext1
      exact isInitialOfIsEmpty.hom_ext _ _

end ConstantGroup

section PrimitiveRoots

variable {n}

/-- In a local ring in which `n` is invertible, an `n`-th root of unity with residue `1` is `1`. -/
lemma eq_one_of_pow_eq_one_of_residue_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {w : R}
    (hn : (n : IsLocalRing.ResidueField R) ≠ 0) (hw : w ^ n = 1)
    (h : IsLocalRing.residue R w = 1) : w = 1 := by
  have h₁ : (w - 1) * ∑ i ∈ Finset.range n, w ^ i = 0 := by
    rw [mul_comm, geom_sum_mul, hw, sub_self]
  have h₂ : IsUnit (∑ i ∈ Finset.range n, w ^ i) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sum]
    simpa [h] using hn
  exact sub_eq_zero.mp ((h₂.mul_left_eq_zero).mp h₁)

variable {S}

/-- If `n` is nonzero in the residue field of `x`, an `n`-th root of unity with value `1` at `x` is
equal to `1` near `x`. -/
lemma exists_res_eq_one {T : Scheme.{u}} {w : Γ(T, ⊤)} (hw : w ^ n = 1) {x : T}
    (hn : (n : T.residueField x) ≠ 0) (h : T.Γevaluation x w = 1) :
    ∃ V : T.Opens, x ∈ V ∧ Scheme.res V w = 1 := by
  have h₁ : T.presheaf.germ ⊤ x trivial w = T.presheaf.germ ⊤ x trivial 1 := by
    rw [map_one]
    exact eq_one_of_pow_eq_one_of_residue_eq_one (n := n) hn (by rw [← map_pow, hw, map_one]) h
  obtain ⟨V, hV, i, j, hij⟩ := T.presheaf.germ_eq x (Opens.mem_top x) (Opens.mem_top x) w 1 h₁
  refine ⟨V, hV, ?_⟩
  have h₂ : Scheme.res V w = Scheme.res V 1 := hij
  rw [h₂, map_one]

lemma evaluation_eq_of_res_eq {T : Scheme.{u}} {a b : Γ(T, ⊤)} {V : T.Opens}
    (h : Scheme.res V a = Scheme.res V b) {x : T} (hx : x ∈ V) :
    T.Γevaluation x a = T.Γevaluation x b := by
  have key (c : Γ(T, ⊤)) : T.Γevaluation x c = T.evaluation V x hx (Scheme.res V c) := by
    change (T.presheaf.germ ⊤ x trivial ≫ T.residue x).hom c =
      (T.presheaf.map _ ≫ T.presheaf.germ V x hx ≫ T.residue x).hom c
    rw [TopCat.Presheaf.germ_res_assoc]
  rw [key, key, h]

/-- `ζ` is a primitive `n`-th root of unity in every residue field. -/
def IsPrimitiveAtPoints {T : Scheme.{u}} (ζ : Γ(T, ⊤)) (n : ℕ) : Prop :=
  ∀ x : T, IsPrimitiveRoot (T.Γevaluation x ζ) n

lemma down_zmodGenerator_pow (k : ℕ) :
    (Multiplicative.toAdd (zmodGenerator.{u} n ^ k)).down = (k : ZMod n) := by
  simp [zmodGenerator]

lemma mulZMod_pow_eq_one (m : MulZMod.{u} n) : m ^ n = 1 := by
  refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
  simp

/-- A character of `ℤ/n` with a primitive value on the generator is injective at every point. -/
lemma evaluation_character_injective [NeZero n] {T : Scheme.{u}} (χ : MulZMod.{u} n →* Γ(T, ⊤)ˣ)
    {x : T} (h : IsPrimitiveRoot (T.Γevaluation x (χ (zmodGenerator n) : Γ(T, ⊤))) n) :
    Function.Injective fun m ↦ T.Γevaluation x (χ m : Γ(T, ⊤)) := by
  have key (m : MulZMod.{u} n) : m = zmodGenerator n ^ (Multiplicative.toAdd m).down.val := by
    refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
    rw [down_zmodGenerator_pow, ZMod.natCast_zmod_val]
  intro m m' hm
  dsimp only at hm
  rw [key m, key m', map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    map_pow, map_pow] at hm
  have := h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hm
  rw [key m, key m', this]

/-- If `χ(1)` is a primitive `n`-th root of unity in every residue field of `T`, every `n`-th root of
unity over `T` has the form `χ(f)` for exactly one locally constant map `f : T → ℤ/n`. -/
theorem bijective_evalUnit_of_isPrimitiveAtPoints [NeZero n] {T : Scheme.{u}}
    (χ : MulZMod.{u} n →* Γ(T, ⊤)ˣ)
    (h : IsPrimitiveAtPoints (χ (zmodGenerator n) : Γ(T, ⊤)) n) :
    Function.Injective (fun f : LocallyConstant T (MulZMod.{u} n) ↦ Scheme.evalUnit f χ) ∧
      ∀ w : Γ(T, ⊤)ˣ, w ^ n = 1 →
        ∃ f : LocallyConstant T (MulZMod.{u} n), Scheme.evalUnit f χ = w := by
  have hinj (x : T) := evaluation_character_injective χ (h x)
  constructor
  · intro f f' hf
    refine LocallyConstant.ext fun x ↦ hinj x ?_
    have h₁ := Scheme.res_evalUnit f χ (le_refl (Scheme.level f (f x)))
    have h₂ := Scheme.res_evalUnit f' χ (le_refl (Scheme.level f' (f' x)))
    dsimp only at hf ⊢
    rw [← evaluation_eq_of_res_eq h₁ rfl, ← evaluation_eq_of_res_eq h₂ rfl, hf]
  · intro w hw
    have hχ (m : MulZMod.{u} n) : (χ m) ^ n = 1 := by
      rw [← map_pow, mulZMod_pow_eq_one, map_one]
    -- near every point, `w` is equal to `χ m` for some `m`
    have hex (x : T) : ∃ m : MulZMod.{u} n, ∃ V : T.Opens, x ∈ V ∧
        Scheme.res V (w : Γ(T, ⊤)) = Scheme.res V (χ m : Γ(T, ⊤)) := by
      have hwx : (T.Γevaluation x (w : Γ(T, ⊤))) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hw, Units.val_one, map_one]
      obtain ⟨i, -, hi⟩ := (h x).eq_pow_of_pow_eq_one hwx
      have hn : (n : T.residueField x) ≠ 0 := ((h x).neZero' (n := n)).out
      let m : MulZMod.{u} n := zmodGenerator n ^ i
      obtain ⟨V, hV, hV'⟩ := exists_res_eq_one (n := n) (w := ((w * (χ m)⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)))
        (by rw [← Units.val_pow_eq_pow_val, mul_pow, inv_pow, hw, hχ, inv_one, _root_.one_mul,
          Units.val_one]) hn (by
          have h₁ : T.Γevaluation x (χ m : Γ(T, ⊤)) = T.Γevaluation x (w : Γ(T, ⊤)) := by
            rw [← hi, map_pow, Units.val_pow_eq_pow_val, map_pow]
          rw [Units.val_mul, map_mul, ← h₁, ← map_mul, Units.mul_inv, map_one])
      refine ⟨m, V, hV, ?_⟩
      have h₂ : (w : Γ(T, ⊤)) = ((w * (χ m)⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)) * χ m := by
        rw [← Units.val_mul, inv_mul_cancel_right]
      rw [h₂, map_mul, hV', _root_.one_mul]
    choose f V hxV hV using hex
    have hconst (x y : T) (hy : y ∈ V x) : f y = f x := by
      refine hinj y ?_
      dsimp only
      rw [← evaluation_eq_of_res_eq (hV x) hy, ← evaluation_eq_of_res_eq (hV y) (hxV y)]
    let F : LocallyConstant T (MulZMod.{u} n) := ⟨f, (IsLocallyConstant.iff_exists_open f).mpr
      fun x ↦ ⟨V x, (V x).isOpen, hxV x, fun y hy ↦ hconst x y hy⟩⟩
    exact ⟨F, (Scheme.eq_evalUnit F χ w fun x ↦ ⟨V x, hxV x, hV x⟩).symm⟩

/-- The characters of `ℤ/n` with values in a commutative group are determined by the image of the
generator. -/
lemma character_ext {H : Type u} [CommGroup H] {χ χ' : MulZMod.{u} n →* H}
    (h : χ (zmodGenerator n) = χ' (zmodGenerator n)) : χ = χ' :=
  (zmodHomMulEquiv n H).injective (Subtype.ext h)

/-- XI.6.3: the section of `μ_n` over `S` given by a homomorphism `(ℤ/n)_S ⟶ μ_n`: the image of the
generator. (`μ_n` is the functor of characters of `ℤ/n`, `yonedaGrpObjDiagonalizableGroupIso`.) -/
def rootOfHom (φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n)) :
    Γ(S, ⊤)ˣ :=
  (show MulZMod.{u} n →* Γ(S, ⊤)ˣ from
    (φ.app (op (overSelf S))).hom (LocallyConstant.const S (zmodGenerator n))) (zmodGenerator n)

/-- The character `m ↦ φ(m)(1)` over `S`. -/
def characterOfConstantHom
    (φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n)) :
    MulZMod.{u} n →* Γ(S, ⊤)ˣ where
  toFun m := (show MulZMod.{u} n →* Γ(S, ⊤)ˣ from
    (φ.app (op (overSelf S))).hom (LocallyConstant.const S m)) (zmodGenerator n)
  map_one' := by
    have h := map_one (φ.app (op (overSelf S))).hom
    exact DFunLike.congr_fun (F := MulZMod.{u} n →* Γ(S, ⊤)ˣ) h (zmodGenerator n)
  map_mul' m m' := by
    have h := map_mul (φ.app (op (overSelf S))).hom (LocallyConstant.const S m)
      (LocallyConstant.const S m')
    exact DFunLike.congr_fun (F := MulZMod.{u} n →* Γ(S, ⊤)ˣ) h (zmodGenerator n)

lemma characterOfConstantHom_generator
    (φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n)) :
    characterOfConstantHom φ (zmodGenerator n) = rootOfHom φ := rfl

/-- The homomorphism `φ` in terms of `rootOfHom φ`. -/
lemma app_generator
    (φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n))
    (T : Over S) (f : LocallyConstant T.left (MulZMod.{u} n)) :
    (show MulZMod.{u} n →* Γ(T.left, ⊤)ˣ from (φ.app (op T)).hom f) (zmodGenerator n) =
      Scheme.evalUnit f (Scheme.pullbackCharacter T.hom (characterOfConstantHom φ)) := by
  refine Scheme.eq_evalUnit _ _ _ fun x ↦ ⟨Scheme.level f (f x), rfl, ?_⟩
  set m := f x
  set W := Scheme.level f m
  -- naturality for the inclusion of `W`
  have key (c : Γ(T.left, ⊤)) (c' : Γ(T.left, ⊤))
      (h : W.ι.appTop c = W.ι.appTop c') : Scheme.res W c = Scheme.res W c' := by
    have e (c : Γ(T.left, ⊤)) : W.topIso.hom (W.ι.appTop c) = Scheme.res W c := by
      rw [← CommRingCat.comp_apply, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      exact congr(($((T.left.presheaf.map_comp _ _).symm)).hom c)
    rw [← e, ← e, h]
  refine key _ _ ?_
  have h₁ := congr(($(φ.naturality (levelι T f m).op)).hom f)
  have h₂ := congr(($(φ.naturality (toOverSelf (levelOver T f m)).op)).hom
    (LocallyConstant.const S m))
  have h₃ := (h₁.symm.trans (congrArg (φ.app (op (levelOver T f m))).hom
    (pullback_levelι f m))).trans h₂
  have h₄ := DFunLike.congr_fun (F := MulZMod.{u} n →* Γ((levelOver T f m).left, ⊤)ˣ) h₃
    (zmodGenerator n)
  refine (congrArg Units.val h₄).trans ?_
  change (W.ι ≫ T.hom).appTop.hom _ = W.ι.appTop.hom (T.hom.appTop.hom _)
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- A point of `T` at which the pulled back section is computed from the base. -/
lemma isPrimitiveRoot_evaluation_iff {T : Scheme.{u}} (g : T ⟶ S) (ζ : Γ(S, ⊤)) (x : T) :
    IsPrimitiveRoot (T.Γevaluation x (g.appTop ζ)) n ↔
      IsPrimitiveRoot (S.Γevaluation (g x) ζ) n := by
  rw [← Scheme.Γevaluation_naturality_apply]
  exact IsPrimitiveRoot.map_iff_of_injective (f := (g.residueFieldMap x).hom)
    (g.residueFieldMap x).hom.injective

/-- XI.6.3: a homomorphism `(ℤ/n)_S ⟶ μ_n` is an isomorphism if and only if it is given by a
primitive `n`-th root of unity: one which is primitive in every residue field. -/
theorem isIso_constantKummerHom_iff [NeZero n]
    (φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n)) :
    IsIso φ ↔ IsPrimitiveAtPoints (rootOfHom φ : Γ(S, ⊤)) n := by
  constructor
  · intro hφ s
    let K := S.residueField s
    let T : Over S := Over.mk (S.fromSpecResidueField s)
    have hT : Function.Injective (φ.app (op T)).hom :=
      ((ConcreteCategory.isIso_iff_bijective (φ.app (op T))).mp inferInstance).1
    let x : Spec K := IsLocalRing.closedPoint K
    have hx : S.fromSpecResidueField s x = s := S.fromSpecResidueField_apply s x
    have hinj : Function.Injective ((Spec K).Γevaluation x).hom := by
      intro a b hab
      refine (Scheme.ΓSpecIso K).commRingCatIsoToRingEquiv.injective ?_
      refine ((Scheme.ΓSpecIso K).inv ≫ (Spec K).Γevaluation x).hom.injective ?_
      change (Spec K).Γevaluation x ((Scheme.ΓSpecIso K).inv ((Scheme.ΓSpecIso K).hom a)) =
        (Spec K).Γevaluation x ((Scheme.ΓSpecIso K).inv ((Scheme.ΓSpecIso K).hom b))
      rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]
      exact hab
    suffices H : IsPrimitiveRoot ((Spec K).Γevaluation x
        ((S.fromSpecResidueField s).appTop (rootOfHom φ : Γ(S, ⊤)))) n by
      rw [isPrimitiveRoot_evaluation_iff] at H
      exact hx ▸ H
    refine IsPrimitiveRoot.map_of_injective (f := ((Spec K).Γevaluation x).hom) ?_ hinj
    let χ := Scheme.pullbackCharacter T.hom (characterOfConstantHom φ)
    have hχ (m : MulZMod.{u} n) : (show MulZMod.{u} n →* Γ(T.left, ⊤)ˣ from
        (φ.app (op T)).hom (LocallyConstant.const T.left m)) (zmodGenerator n) = χ m := by
      rw [app_generator, Scheme.evalUnit_const]
    have hgen : ((χ (zmodGenerator n) : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) =
      (S.fromSpecResidueField s).appTop (rootOfHom φ : Γ(S, ⊤)) := rfl
    rw [← hgen]
    have horder : (zmodGenerator.{u} n) ^ n = 1 := by
      refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
      simp [zmodGenerator]
    refine ⟨by rw [← Units.val_pow_eq_pow_val, ← map_pow, horder, map_one, Units.val_one],
      fun l hl ↦ ?_⟩
    have hl' : χ (zmodGenerator n ^ l) = 1 := by
      refine Units.ext ?_
      rw [map_pow, Units.val_pow_eq_pow_val, hl, Units.val_one]
    have h₁ : (φ.app (op T)).hom (LocallyConstant.const T.left (zmodGenerator n ^ l)) =
        (φ.app (op T)).hom 1 := by
      rw [map_one]
      refine character_ext (n := n) (H := Γ(T.left, ⊤)ˣ) ?_
      exact (hχ _).trans hl'
    have h₂ := congrArg (fun f : LocallyConstant T.left (MulZMod.{u} n) ↦ f x) (hT h₁)
    have h₃ : zmodGenerator.{u} n ^ l = 1 := h₂
    have h₄ := congrArg (fun m : MulZMod.{u} n ↦ (Multiplicative.toAdd m).down) h₃
    have h₅ : ((l : ℕ) : ZMod n) = 0 := by simpa [zmodGenerator] using h₄
    exact (ZMod.natCast_eq_zero_iff l n).mp h₅
  · intro h
    have (T : (Over S)ᵒᵖ) : IsIso (φ.app T) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      let χ := Scheme.pullbackCharacter T.unop.hom (characterOfConstantHom φ)
      have hp : IsPrimitiveAtPoints (χ (zmodGenerator n) : Γ(T.unop.left, ⊤)) n := fun x ↦
        (isPrimitiveRoot_evaluation_iff T.unop.hom _ x).mpr (h _)
      obtain ⟨h₁, h₂⟩ := bijective_evalUnit_of_isPrimitiveAtPoints χ hp
      refine ⟨fun f f' hf ↦ h₁ ?_, fun ψ ↦ ?_⟩
      · have := DFunLike.congr_fun (F := MulZMod.{u} n →* Γ(T.unop.left, ⊤)ˣ) hf (zmodGenerator n)
        exact (app_generator φ T.unop f).symm.trans (this.trans (app_generator φ T.unop f'))
      · let ψ' : MulZMod.{u} n →* Γ(T.unop.left, ⊤)ˣ := ψ
        obtain ⟨f, hf⟩ := h₂ (ψ' (zmodGenerator n)) (by
          rw [← map_pow, mulZMod_pow_eq_one, map_one])
        refine ⟨f, character_ext (n := n) (H := Γ(T.unop.left, ⊤)ˣ) ?_⟩
        exact (app_generator φ T.unop f).trans hf
    exact NatIso.isIso_of_isIso_app φ

/-- XI.6.3: `ζ` is an `n`-th root of unity which has order exactly `n` on every connected component
of `S`: for `0 < i < n`, no component is contained in the set of points near which `ζⁱ = 1`. (The
components need not be open, so SGA's sentence is read with germs.) -/
structure HasExactOrderOnComponents (ζ : Γ(S, ⊤)) (n : ℕ) : Prop where
  pow_eq_one : ζ ^ n = 1
  exists_germ_ne_one : ∀ (x : S) (i : ℕ), 0 < i → i < n →
    ∃ y ∈ connectedComponent x, S.presheaf.germ ⊤ y trivial (ζ ^ i) ≠ 1

/-- XI.6.3: if `n` is nonzero in the residue fields of `S`, the two notions of a primitive `n`-th
root of unity are the same: primitive in every residue field, or of order exactly `n` on every
connected component. -/
theorem isPrimitiveAtPoints_iff [NeZero n] (hn : ∀ s : S, (n : S.residueField s) ≠ 0) {ζ : Γ(S, ⊤)}
    (hζ : ζ ^ n = 1) : IsPrimitiveAtPoints ζ n ↔ HasExactOrderOnComponents ζ n := by
  constructor
  · refine fun h ↦ ⟨hζ, fun x i hi hin ↦ ⟨x, mem_connectedComponent, fun hx ↦ ?_⟩⟩
    refine (h x).pow_ne_one_of_pos_of_lt hi.ne' hin ?_
    rw [← map_pow]
    change S.residue x (S.presheaf.germ ⊤ x trivial (ζ ^ i)) = 1
    rw [hx, map_one]
  · intro h x
    refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))
      (by rw [← map_pow, hζ, map_one]) fun i hi hin hx ↦ ?_
    let Z : Set S := {y | S.Γevaluation y (ζ ^ i) = 1}
    have hnear (y : S) (hy : y ∈ Z) : ∃ V : S.Opens, y ∈ V ∧ Scheme.res V (ζ ^ i) = 1 :=
      exists_res_eq_one (n := n) (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) (hn y) hy
    have hopen : IsOpen Z := by
      rw [isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨V, hV, hV'⟩ := hnear y hy
      refine ⟨V, fun z hz ↦ ?_, V.isOpen, hV⟩
      have := evaluation_eq_of_res_eq (b := 1) (by rw [hV', map_one]) hz
      exact this.trans (map_one _)
    have hclosed : IsClosed Z := by
      have : Z = ((S.basicOpen (ζ ^ i - 1) : Set S))ᶜ := by
        ext y
        rw [Set.mem_compl_iff, SetLike.mem_coe, ← Scheme.evaluation_ne_zero_iff_mem_basicOpen S y
          (Opens.mem_top y), not_not, map_sub, map_one, sub_eq_zero]
        rfl
      rw [this]
      exact (S.basicOpen (ζ ^ i - 1)).isOpen.isClosed_compl
    have hxZ : x ∈ Z := by
      change S.Γevaluation x (ζ ^ i) = 1
      rw [map_pow, hx]
    obtain ⟨y, hy, hy'⟩ := h.exists_germ_ne_one x i hi hin
    have hyZ : y ∈ Z := (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hxZ) hy
    obtain ⟨V, hV, hV'⟩ := hnear y hyZ
    refine hy' ?_
    rw [← TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE (le_top : V ≤ ⊤)) y hV]
    change S.presheaf.germ V y hV (Scheme.res V (ζ ^ i)) = 1
    rw [hV', map_one]

variable (S n) in
/-- XI.6.3: the homomorphisms `(ℤ/n)_S ⟶ μ_n` are the `n`-th roots of unity over `S`. -/
theorem bijective_rootOfHom :
    Function.Injective (rootOfHom (S := S) (n := n)) ∧
      ∀ ζ : Γ(S, ⊤)ˣ, ζ ^ n = 1 →
        ∃ φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n),
          rootOfHom φ = ζ := by
  constructor
  · intro φ ψ h
    have hχ : characterOfConstantHom φ = characterOfConstantHom ψ := character_ext h
    refine NatTrans.ext (funext fun T ↦ GrpCat.hom_ext (MonoidHom.ext fun f ↦ ?_))
    refine character_ext (n := n) (H := Γ(T.unop.left, ⊤)ˣ) ?_
    refine (app_generator φ T.unop f).trans (Eq.trans ?_ (app_generator ψ T.unop f).symm)
    rw [hχ]
  · intro ζ hζ
    -- `χ m` is the character with value `ζᵐ` on the generator
    let e := zmodHomMulEquiv.{u} n Γ(S, ⊤)ˣ
    have hζ' : ζ ∈ (powMonoidHom n : Γ(S, ⊤)ˣ →* Γ(S, ⊤)ˣ).ker := hζ
    let χ₀ : MulZMod.{u} n →* Γ(S, ⊤)ˣ := e.symm ⟨ζ, hζ'⟩
    have hχ₀ : χ₀ (zmodGenerator n) = ζ := congrArg Subtype.val (e.apply_symm_apply ⟨ζ, hζ'⟩)
    have hker (T : Over S) (f : LocallyConstant T.left (MulZMod.{u} n)) :
        Scheme.evalUnit f (Scheme.pullbackCharacter T.hom χ₀) ∈
          (powMonoidHom n : Γ(T.left, ⊤)ˣ →* Γ(T.left, ⊤)ˣ).ker := by
      let E : LocallyConstant T.left (MulZMod.{u} n) →* Γ(T.left, ⊤)ˣ :=
        { toFun f := Scheme.evalUnit f (Scheme.pullbackCharacter T.hom χ₀)
          map_one' := Scheme.evalUnit_one_left _
          map_mul' f f' := Scheme.evalUnit_mul_left f f' _ }
      have hf : f ^ n = 1 := LocallyConstant.ext fun x ↦ mulZMod_pow_eq_one (f x)
      change (E f) ^ n = 1
      rw [← map_pow, hf, map_one]
    let φ : constantGroupFunctor S (MulZMod.{u} n) ⟶ characterFunctor S (MulZMod.{u} n) :=
      { app T := GrpCat.ofHom (X := LocallyConstant T.unop.left (MulZMod.{u} n))
          (Y := MulZMod.{u} n →* Γ(T.unop.left, ⊤)ˣ) <|
          (zmodHomMulEquiv.{u} n Γ(T.unop.left, ⊤)ˣ).symm.toMonoidHom.comp
            { toFun f := ⟨Scheme.evalUnit f (Scheme.pullbackCharacter T.unop.hom χ₀),
                hker T.unop f⟩
              map_one' := Subtype.ext (Scheme.evalUnit_one_left _)
              map_mul' f f' := Subtype.ext (Scheme.evalUnit_mul_left f f' _) }
        naturality T T' g := by
          refine GrpCat.hom_ext (MonoidHom.ext fun f ↦ ?_)
          refine character_ext (n := n) (H := Γ(T'.unop.left, ⊤)ˣ) ?_
          have h₁ := congrArg Subtype.val ((zmodHomMulEquiv.{u} n Γ(T'.unop.left, ⊤)ˣ).apply_symm_apply
            ⟨_, hker T'.unop (Scheme.pullbackLocallyConstant g.unop.left f)⟩)
          have h₂ := congrArg Subtype.val ((zmodHomMulEquiv.{u} n Γ(T.unop.left, ⊤)ˣ).apply_symm_apply
            ⟨_, hker T.unop f⟩)
          refine h₁.trans ?_
          refine Eq.trans ?_ (congrArg (Units.map (g.unop.left.appTop.hom :
            Γ(T.unop.left, ⊤) →* Γ(T'.unop.left, ⊤))) h₂).symm
          refine Eq.trans ?_ (Scheme.appTop_evalUnit g.unop.left f _).symm
          refine congrArg (Scheme.evalUnit (Scheme.pullbackLocallyConstant g.unop.left f)) ?_
          refine MonoidHom.ext fun m ↦ Units.ext ?_
          change T'.unop.hom.appTop.hom _ = g.unop.left.appTop.hom (T.unop.hom.appTop.hom _)
          rw [← Over.w g.unop, Scheme.Hom.comp_appTop]
          rfl }
    refine ⟨φ, ?_⟩
    have h₁ := congrArg Subtype.val ((zmodHomMulEquiv.{u} n Γ(S, ⊤)ˣ).apply_symm_apply
      ⟨_, hker (overSelf S) (LocallyConstant.const S (zmodGenerator n))⟩)
    refine h₁.trans ?_
    refine (Scheme.evalUnit_const (zmodGenerator n) _).trans (Units.ext ?_)
    change (𝟙 S : S ⟶ S).appTop.hom _ = _
    rw [Scheme.Hom.id_appTop]
    exact congrArg Units.val hχ₀

variable (S n) in
/-- XI.6.3, last sentence: `μ_n` is isomorphic to `(ℤ/n)_S` as an `S`-group if and only if it is
étale, i.e. `n` is nonzero in all residue fields of `S` (`etale_kummerGroup_iff`), and there is a
primitive `n`-th root of unity over `S`. -/
theorem nonempty_constantKummerIso_iff [NeZero n] :
    Nonempty (constantGroupFunctor S (MulZMod.{u} n) ≅ yonedaGrpObj (kummerGroup S n)) ↔
      Etale (kummerGroup S n).hom ∧ ∃ ζ : Γ(S, ⊤), HasExactOrderOnComponents ζ n := by
  rw [etale_kummerGroup_iff]
  let e : yonedaGrpObj (kummerGroup S n) ≅ characterFunctor S (MulZMod.{u} n) :=
    yonedaGrpObjDiagonalizableGroupIso
  constructor
  · rintro ⟨ψ⟩
    let φ := ψ.hom ≫ e.hom
    have hp := (isIso_constantKummerHom_iff φ).mp inferInstance
    have hn (s : S) : (n : S.residueField s) ≠ 0 := ((hp s).neZero' (n := n)).out
    have hpow : (rootOfHom φ : Γ(S, ⊤)) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, rootOfHom, ← map_pow]
      have : (zmodGenerator.{u} n) ^ n = 1 := by
        refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
        simp [zmodGenerator]
      rw [this, map_one, Units.val_one]
    exact ⟨hn, _, (isPrimitiveAtPoints_iff hn hpow).mp hp⟩
  · rintro ⟨hn, ζ, hζ⟩
    have hunit : IsUnit ζ := IsUnit.of_pow_eq_one hζ.pow_eq_one (NeZero.ne n)
    obtain ⟨φ, hφ⟩ := (bijective_rootOfHom S n).2 hunit.unit
      (Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hζ.pow_eq_one, Units.val_one]))
    have : IsIso φ := by
      rw [isIso_constantKummerHom_iff, hφ, IsUnit.unit_spec]
      exact (isPrimitiveAtPoints_iff hn hζ.pow_eq_one).mpr hζ
    exact ⟨asIso φ ≪≫ e.symm⟩

end PrimitiveRoots

end

end SGA.SGA1.ExposeXI
