/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.KrullDimension.Polynomial
import SGA.SGA3.ExposeVIB.FibreDimension
import SGA.SGA3.ExposeXI.Centralizers
import SGA.SGA3.ExposeXII.SubgroupTypes

/-!
# SGA 3, Exposé XII, preliminaries: centralizers of subgroups of multiplicative type, and their dimensions

Let `G` be a smooth affine group over `S`, and `K` a subgroup of multiplicative type of `G_T`.

* `centralizerSections K`: the subgroup functor of the points of `G` which commute with `K`.
* `exists_centralizerScheme`: the centralizer of `K` is a closed subgroup scheme of `G_T`, smooth over `T` (XI 5.3).
* `HasCentralizerDim K t d`: the fibre at `t` of the centralizer of `K` has dimension `d`. This number exists, is unique, is finite, is stable under base
  change and conjugation, is locally constant in `t`, and gets smaller when `K` gets larger.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme
open SGA.SGA3.ExposeVIB (fibre)

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section Points

/-- The point `g` of `G` over `f : Z ⟶ T` commutes with the points of the subgroup functor `K` of `G_T`. -/
def Centralizes (K : SubgroupSections G T) {Z : Over S} (f : Z ⟶ T) (g : Z ⟶ G.X) : Prop :=
  ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (x : Z' ⟶ G.X), x ∈ K.carrier (k ≫ f) → Commute (k ≫ g) x

variable {K K' : SubgroupSections G T}

lemma Centralizes.comp {Z Z' : Over S} {f : Z ⟶ T} {g : Z ⟶ G.X} (h : Centralizes K f g) (j : Z' ⟶ Z) : Centralizes K (j ≫ f) (j ≫ g) :=
  fun Z'' k x hx ↦ by
    rw [← Category.assoc] at hx ⊢
    exact h (k ≫ j) x hx

lemma centralizes_res_iff (a : T' ⟶ T) {Z : Over S} (f : Z ⟶ T') (g : Z ⟶ G.X) : Centralizes (K.res a) f g ↔ Centralizes K (f ≫ a) g := by
  refine forall₃_congr fun Z' k x ↦ ?_
  rw [SubgroupSections.mem_res, Category.assoc]

lemma Centralizes.anti (hle : K ≤ K') {Z : Over S} {f : Z ⟶ T} {g : Z ⟶ G.X} (h : Centralizes K' f g) : Centralizes K f g :=
  fun _ k x hx ↦ h k x (hle _ hx)

lemma centralizes_conj_iff (a : T ⟶ G.X) {Z : Over S} (f : Z ⟶ T) (g : Z ⟶ G.X) :
    Centralizes (conjSubgroup a K) f ((f ≫ a) * g * (f ≫ a)⁻¹) ↔ Centralizes K f g := by
  constructor
  · intro h Z' k x hx
    have h1 := h k ((k ≫ f ≫ a) * x * (k ≫ f ≫ a)⁻¹) (by
      rw [mem_conjSubgroup, Category.assoc]
      convert hx using 1
      group)
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv] at h1
    exact (Commute.conj_iff _).mp h1
  · intro h Z' k x hx
    rw [mem_conjSubgroup, Category.assoc] at hx
    have h1 := h k _ hx
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
    have h2 := (Commute.conj_iff (k ≫ f ≫ a)).mpr h1
    convert h2 using 1
    group

end Points

section Functor

variable {K K' : SubgroupSections G T}

/-- The centralizer of a subgroup functor `K` of `G_T`: the points which commute with the points of `K`. -/
noncomputable def centralizerSections (K : SubgroupSections G T) : SubgroupSections G T where
  carrier Z f :=
    { carrier := {g | Centralizes K f g}
      mul_mem' := fun {a b} ha hb Z' k x hx ↦ by
        rw [MonObj.comp_mul]
        exact (ha k x hx).mul_left (hb k x hx)
      one_mem' := fun Z' k x _ ↦ by
        rw [MonObj.comp_one]
        exact Commute.one_left x
      inv_mem' := fun {a} ha Z' k x hx ↦ by
        rw [GrpObj.comp_inv]
        exact (ha k x hx).inv_left }
  comp_mem _ _ _ h _ hx := hx.comp h

lemma mem_centralizerSections {Z : Over S} (f : Z ⟶ T) (g : Z ⟶ G.X) : g ∈ (centralizerSections K).carrier f ↔ Centralizes K f g := Iff.rfl

lemma res_centralizerSections (a : T' ⟶ T) : (centralizerSections K).res a = centralizerSections (K.res a) :=
  SubgroupSections.ext_mem fun _ f g ↦ (centralizes_res_iff a f g).symm

lemma centralizerSections_anti (hle : K ≤ K') : centralizerSections K' ≤ centralizerSections K := fun _ _ _ hx ↦ hx.anti hle

lemma centralizerSections_conj (a : T ⟶ G.X) : centralizerSections (conjSubgroup a K) = conjSubgroup a (centralizerSections K) :=
  SubgroupSections.ext_mem fun Z f g ↦ by
    rw [mem_conjSubgroup, mem_centralizerSections, mem_centralizerSections]
    have h : (f ≫ a) * ((f ≫ a)⁻¹ * g * (f ≫ a)) * (f ≫ a)⁻¹ = g := by group
    have h1 := centralizes_conj_iff (K := K) a f ((f ≫ a)⁻¹ * g * (f ≫ a))
    rwa [h] at h1

/-- The points that centralize the image of `h : H ⟶ G_T`. -/
lemma centralizes_image_iff {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) {Z : Over S} (f : Z ⟶ T) (g : Z ⟶ G.X) :
    Centralizes (SubgroupSections.image h) f g ↔ ∀ ⦃Z' : Over T.left⦄ (k : Z' ⟶ overLeft f) (y : Z' ⟶ H.X),
      Commute (k ≫ leftPoints G f g) (y ≫ h.hom.hom) := by
  constructor
  · intro hg Z' k y
    let W : Over S := (Over.map T.hom).obj Z'
    let k' : W ⟶ Z := (Over.map T.hom).map k ≫ (overLeftIso f).hom
    have hk' : k' ≫ f = mapHom Z' := by
      refine Over.OverMorphism.ext ?_
      have e1 : k.left ≫ (overLeft f).hom = Z'.hom := Over.w k
      change (k.left ≫ 𝟙 _) ≫ f.left = Z'.hom
      rw [Category.comp_id]
      exact e1
    let x : W ⟶ G.X := GroupScheme.pointsMulEquiv T.hom G.X Z' (y ≫ h.hom.hom)
    have hlp : leftPoints G (mapHom Z') x = y ≫ h.hom.hom := by
      refine (GroupScheme.pointsMulEquiv T.hom G.X _).injective ((MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X _) _).trans ?_)
      refine Over.OverMorphism.ext ?_
      change 𝟙 _ ≫ x.left = _
      rw [Category.id_comp]
      rfl
    have hx : x ∈ (SubgroupSections.image h).carrier (k' ≫ f) := by
      rw [hk']
      exact ⟨y, hlp.symm⟩
    have h1 := hg k' x hx
    have h2 : GroupScheme.pointsMulEquiv T.hom G.X Z' (k ≫ leftPoints G f g) = k' ≫ g := by
      refine (GroupScheme.pointsMulEquiv_comp T.hom G.X k _).trans ?_
      rw [pointsMulEquiv_leftPoints, Category.assoc]
    refine (GroupScheme.pointsMulEquiv T.hom G.X Z').injective ?_
    rw [map_mul, map_mul, h2]
    exact h1
  · intro hg Z' k x hx
    obtain ⟨y, hy⟩ := hx
    have h1 := hg (overLeftMap f k) y
    refine (leftPoints G (k ≫ f)).injective ?_
    rw [map_mul, map_mul, leftPoints_comp, ← hy]
    exact h1.eq

/-- XI 5.3 for subgroups: let `K` be a subgroup of multiplicative type of `G_T`, with `G` smooth and affine. The centralizer of `K` is a closed subgroup
scheme of `G_T`, smooth over `T`. -/
theorem exists_centralizerScheme [Smooth G.X.hom] [IsAffineHom G.X.hom] (hK : IsMultSubgroup K) :
    ∃ (C : Grp (Over T.left)) (c : C ⟶ (GroupScheme.baseChange T.hom).obj G), IsClosedImmersion c.hom.hom.left ∧ Smooth C.X.hom ∧
      SubgroupSections.image c = centralizerSections K := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  have i1 : Smooth ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom T.hom))
  have i2 : IsSeparated ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom T.hom))
  obtain ⟨C, c, grp, hmon, hc, hs, e⟩ := exists_centralizer hH h
  refine ⟨Grp.mk C, Grp.homMk (A := Grp.mk C) (B := (GroupScheme.baseChange T.hom).obj G) c, hc, hs, SubgroupSections.ext_mem fun Z f g ↦ ?_⟩
  rw [mem_centralizerSections, centralizes_image_iff, SubgroupSections.mem_image]
  have h1 : (∃ l : overLeft f ⟶ C, l ≫ c = leftPoints G f g) ↔ leftPoints G f g ∈ (rangeFunctor c).obj (op (overLeft f)) := Iff.rfl
  refine h1.trans ?_
  rw [e]
  refine (SubgroupFunctor.mem_centralizer_obj (rangeFunctor h.hom.hom) (U := op (overLeft f)) (leftPoints G f g)).trans ?_
  constructor
  · intro hg Z' k y
    exact hg k.op _ ⟨y, rfl⟩
  · rintro hg Z' k _ ⟨y, rfl⟩
    exact hg k.unop y

end Functor

section Dimension

/-- The fibre at `t` of the centralizer of `K` has dimension `d`. -/
def HasCentralizerDim (K : SubgroupSections G T) (t : T.left) (d : WithBot ℕ∞) : Prop :=
  ∃ (C : Grp (Over T.left)) (c : C ⟶ (GroupScheme.baseChange T.hom).obj G), IsClosedImmersion c.hom.hom.left ∧ Smooth C.X.hom ∧
    SubgroupSections.image c = centralizerSections K ∧ topologicalKrullDim (fibre C.X t).left = d

variable {K K' : SubgroupSections G T}

lemma exists_hasCentralizerDim [Smooth G.X.hom] [IsAffineHom G.X.hom] (hK : IsMultSubgroup K) (t : T.left) : ∃ d, HasCentralizerDim K t d := by
  obtain ⟨C, c, hc, hs, h⟩ := exists_centralizerScheme hK
  exact ⟨_, C, c, hc, hs, h, rfl⟩

lemma mono_of_isClosedImmersion {B : Scheme.{u}} {X Y : Over B} (c : X ⟶ Y) [IsClosedImmersion c.left] : Mono c :=
  (Over.forget B).mono_of_mono_map (inferInstanceAs (Mono c.left))

/-- The dimension of the centralizer gets smaller when the subgroup gets larger. -/
lemma HasCentralizerDim.le_of_le (hle : K ≤ K') {t : T.left} {d d' : WithBot ℕ∞} (h : HasCentralizerDim K t d) (h' : HasCentralizerDim K' t d') :
    d' ≤ d := by
  obtain ⟨C, c, hc, _, hC, rfl⟩ := h
  obtain ⟨C', c', hc', _, hC', rfl⟩ := h'
  have := mono_of_isClosedImmersion c.hom.hom
  obtain ⟨l, hl⟩ := exists_hom_of_image_le c' c fun Z f x hx ↦ by
    rw [hC'] at hx
    rw [hC]
    exact centralizerSections_anti hle f hx
  have hl' : IsClosedImmersion l.hom.hom.left := by
    have h1 : IsClosedImmersion (l.hom.hom.left ≫ c.hom.hom.left) := by
      have h2 : l.hom.hom.left ≫ c.hom.hom.left = c'.hom.hom.left := congrArg (fun m ↦ m.hom.hom.left) hl
      rw [h2]
      exact hc'
    exact IsClosedImmersion.of_comp l.hom.hom.left c.hom.hom.left
  have hm : IsClosedImmersion (ExposeVIB.fibreMap l.hom.hom t).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (ExposeVIB.isPullback_fibreMap l.hom.hom t) hl'
  exact (ExposeVIB.fibreMap l.hom.hom t).left.isClosedEmbedding.isInducing.topologicalKrullDim_le

/-- The dimension of the centralizer is unique. -/
lemma HasCentralizerDim.eq {t : T.left} {d d' : WithBot ℕ∞} (h : HasCentralizerDim K t d) (h' : HasCentralizerDim K t d') : d = d' :=
  le_antisymm (h'.le_of_le le_rfl h) (h.le_of_le le_rfl h')

/-- The dimension of the centralizer after a base change. -/
lemma HasCentralizerDim.res {g : T' ⟶ T} {t' : T'.left} {d : WithBot ℕ∞} (h : HasCentralizerDim K (g.left t') d) : HasCentralizerDim (K.res g) t' d := by
  obtain ⟨C, c, hc, hs, hC, rfl⟩ := h
  -- reduce to a scheme of the form `Over.mk (a ≫ T.hom)`
  have key (X : Scheme.{u}) (a : X ⟶ T.left) (x : X) (q : X ⟶ S) (hq : a ≫ T.hom = q) :
      HasCentralizerDim (K.res (Over.homMk a hq : Over.mk q ⟶ T)) x (topologicalKrullDim (fibre C.X (a x)).left) := by
    subst hq
    have hcm := mono_of_isClosedImmersion c.hom.hom
    have i1 : IsClosedImmersion ((GroupScheme.baseChange a).map c).hom.hom.left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pullback_map_left a c.hom.hom) hc
    have i2 : IsIso (GroupScheme.baseChangeComp T.hom a G).inv.hom.hom.left := by
      have : IsIso (GroupScheme.baseChangeComp T.hom a G).inv.hom.hom :=
        inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeComp T.hom a G)).inv)
      exact inferInstanceAs (IsIso ((Over.forget X).map (GroupScheme.baseChangeComp T.hom a G).inv.hom.hom))
    refine ⟨(GroupScheme.baseChange a).obj C, pullHom a c, ?_, inferInstanceAs (Smooth (pullback.snd C.X.hom a)), ?_, ?_⟩
    · exact inferInstanceAs (IsClosedImmersion (((GroupScheme.baseChange a).map c).hom.hom.left ≫ (GroupScheme.baseChangeComp T.hom a G).inv.hom.hom.left))
    · rw [image_pullHom, hC, res_centralizerSections]
    · exact congrFun (Scheme.Hom.fiberDimension_pullback_snd C.X.hom a) x
  exact key T'.left g.left t' T'.hom (Over.w g)

lemma hasCentralizerDim_res_iff [Smooth G.X.hom] [IsAffineHom G.X.hom] (hK : IsMultSubgroup K) (g : T' ⟶ T) (t' : T'.left) (d : WithBot ℕ∞) :
    HasCentralizerDim (K.res g) t' d ↔ HasCentralizerDim K (g.left t') d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.res⟩
  obtain ⟨d', hd'⟩ := exists_hasCentralizerDim hK (g.left t')
  obtain rfl := h.eq (hd'.res (g := g))
  exact hd'

/-- The dimension of the centralizer of a conjugate. -/
lemma HasCentralizerDim.conj {t : T.left} {d : WithBot ℕ∞} (h : HasCentralizerDim K t d) (a : T ⟶ G.X) : HasCentralizerDim (conjSubgroup a K) t d := by
  obtain ⟨C, c, hc, hs, hC, rfl⟩ := h
  let GT := (GroupScheme.baseChange T.hom).obj G
  -- the conjugate of the inclusion
  let f₁ : (Over.map T.hom).obj (𝟙_ (Over T.left)) ⟶ T := mapHom (𝟙_ (Over T.left))
  let a₁ : 𝟙_ (Over T.left) ⟶ GT.X := (GroupScheme.pointsMulEquiv T.hom G.X (𝟙_ (Over T.left))).symm (f₁ ≫ a)
  have ha₁ {Z : Over S} (f : Z ⟶ T) : toUnit (overLeft f) ≫ a₁ = leftPoints G f (f ≫ a) := by
    refine (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective ?_
    refine (GroupScheme.pointsMulEquiv_comp T.hom G.X _ a₁).trans (Eq.trans ?_ (pointsMulEquiv_leftPoints _ _).symm)
    refine (congrArg ((Over.map T.hom).map (toUnit (overLeft f)) ≫ ·) (MulEquiv.apply_symm_apply _ _)).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ a) (Over.OverMorphism.ext ?_)
    have e1 : (toUnit (overLeft f)).left = f.left := (Category.comp_id _).symm.trans (Over.w (toUnit (overLeft f)))
    change (toUnit (overLeft f)).left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    rw [e1, Category.id_comp, Category.comp_id]
  let m : C.X ⟶ GT.X := conjHom a₁ c
  have hm {Z : Over T.left} (y : Z ⟶ C.X) : y ≫ m = (toUnit Z ≫ a₁) * (y ≫ c.hom.hom) * (toUnit Z ≫ a₁)⁻¹ := comp_conjHom a₁ c y
  have hmon : IsMonHom m :=
    { one_hom := by
        rw [hm, IsMonHom.one_hom]
        have e : toUnit (𝟙_ (Over T.left)) ≫ a₁ * η[GT.X] * (toUnit (𝟙_ (Over T.left)) ≫ a₁)⁻¹ = η[GT.X] := by
          have e1 : η[GT.X] = (1 : 𝟙_ (Over T.left) ⟶ GT.X) := by
            rw [MonObj.one_eq_one]
          rw [e1]
          group
        exact e
      mul_hom := by
        have e1 : μ[C.X] = fst C.X C.X * snd C.X C.X := MonObj.mul_eq_mul C.X
        have e2 : (m ⊗ₘ m) ≫ μ[GT.X] = (fst C.X C.X ≫ m) * (snd C.X C.X ≫ m) := by
          rw [← tensorHom_fst m m, ← tensorHom_snd m m, ← MonObj.comp_mul]
          congr 1
          exact MonObj.mul_eq_mul GT.X
        rw [e2, hm, hm, hm, e1, MonObj.mul_comp]
        have e3 (x : C.X ⊗ C.X ⟶ GT.X) (y z : C.X ⊗ C.X ⟶ GT.X) : x * (y * z) * x⁻¹ = x * y * x⁻¹ * (x * z * x⁻¹) := by group
        exact e3 _ _ _ }
  let c' : C ⟶ GT := Grp.homMk (A := C) (B := GT) m
  refine ⟨C, c', ?_, hs, SubgroupSections.ext_mem fun Z f x ↦ ?_, rfl⟩
  · -- conjugation is an automorphism of `G_T`
    let n : GT.X ⟶ GT.X := (toUnit GT.X ≫ a₁) * 𝟙 GT.X * (toUnit GT.X ≫ a₁)⁻¹
    let n' : GT.X ⟶ GT.X := (toUnit GT.X ≫ a₁)⁻¹ * 𝟙 GT.X * (toUnit GT.X ≫ a₁)
    have hn {Z : Over T.left} (y : Z ⟶ GT.X) : y ≫ n = (toUnit Z ≫ a₁) * y * (toUnit Z ≫ a₁)⁻¹ := by
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit, Category.comp_id]
    have hn' {Z : Over T.left} (y : Z ⟶ GT.X) : y ≫ n' = (toUnit Z ≫ a₁)⁻¹ * y * (toUnit Z ≫ a₁) := by
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit, Category.comp_id]
    have e1 : n ≫ n' = 𝟙 _ := by
      rw [hn', show n = (toUnit GT.X ≫ a₁) * 𝟙 GT.X * (toUnit GT.X ≫ a₁)⁻¹ from rfl]
      group
    have e2 : n' ≫ n = 𝟙 _ := by
      rw [hn, show n' = (toUnit GT.X ≫ a₁)⁻¹ * 𝟙 GT.X * (toUnit GT.X ≫ a₁) from rfl]
      group
    have hiso : IsIso n := ⟨n', e1, e2⟩
    have hiso' : IsIso n.left := inferInstanceAs (IsIso ((Over.forget T.left).map n))
    have e3 : m = c.hom.hom ≫ n := by
      have h1 := hm (𝟙 C.X)
      rw [Category.id_comp, Category.id_comp] at h1
      rw [h1, hn]
    have e4 : c'.hom.hom.left = c.hom.hom.left ≫ n.left := congrArg CommaMorphism.left e3
    rw [e4]
    infer_instance
  · rw [centralizerSections_conj, mem_conjSubgroup, ← hC, SubgroupSections.mem_image, SubgroupSections.mem_image]
    refine exists_congr fun y ↦ ?_
    let w : overLeft f ⟶ GT.X := toUnit (overLeft f) ≫ a₁
    let z : overLeft f ⟶ GT.X := y ≫ c.hom.hom
    let x' : overLeft f ⟶ GT.X := leftPoints G f x
    have h1 : y ≫ c'.hom.hom = w * z * w⁻¹ := hm y
    have h2 : leftPoints G f ((f ≫ a)⁻¹ * x * (f ≫ a)) = w⁻¹ * x' * w := by
      have h3 : w = leftPoints G f (f ≫ a) := ha₁ f
      rw [h3, map_mul, map_mul, map_inv]
      rfl
    refine Iff.symm ?_
    change z = leftPoints G f ((f ≫ a)⁻¹ * x * (f ≫ a)) ↔ y ≫ c'.hom.hom = x'
    rw [h2, h1]
    constructor
    · intro e
      rw [e]
      group
    · intro e
      rw [← e]
      group

/-- The points where the centralizer has dimension at most `n` form an open and closed set. -/
lemma isClopen_hasCentralizerDim_le [Smooth G.X.hom] [IsAffineHom G.X.hom] (hK : IsMultSubgroup K) (n : ℕ) :
    IsClopen {t : T.left | ∃ d, HasCentralizerDim K t d ∧ d ≤ n} := by
  obtain ⟨C, c, hc, hs, hC⟩ := exists_centralizerScheme hK
  have h1 := ExposeVIB.isClopen_setOf_dimension_le C.X n
  convert h1 using 1
  ext t
  have h2 : HasCentralizerDim K t (topologicalKrullDim (fibre C.X t).left) := ⟨C, c, hc, hs, hC, rfl⟩
  exact ⟨fun ⟨d, hd, hdn⟩ ↦ (h2.eq hd).le.trans hdn, fun h ↦ ⟨_, h2, h⟩⟩

/-- The dimension of the centralizer is finite. -/
lemma HasCentralizerDim.exists_le [Smooth G.X.hom] [IsAffineHom G.X.hom] {t : T.left} {d : WithBot ℕ∞} (h : HasCentralizerDim K t d) :
    ∃ n : ℕ, d ≤ n := by
  obtain ⟨C, c, hc, hs, hC, rfl⟩ := h
  -- the fibre is an affine scheme of finite type over a field
  let X := (fibre C.X t).left
  let p : X ⟶ Spec (.of (T.left.residueField t)) := pullback.snd C.X.hom (T.left.fromSpecResidueField t)
  have i1 : IsAffineHom C.X.hom := by
    have h1 : IsAffineHom ((GroupScheme.baseChange T.hom).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom inferInstance
    rw [← Over.w c.hom.hom]
    infer_instance
  have i2 : IsAffineHom p := MorphismProperty.pullback_snd (P := @IsAffineHom) C.X.hom _ i1
  have i3 : IsAffine X := isAffine_of_isAffineHom p
  have i4 : LocallyOfFiniteType p := inferInstance
  have h1 : (p.appTop.hom).FiniteType := by
    have h2 := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType) (f := p)).mp i4
    exact h2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim Γ(X, ⊤) ≤ n := by
    have i5 : IsField Γ(Spec (.of (T.left.residueField t)), ⊤) :=
      MulEquiv.isField (Field.toIsField (T.left.residueField t)) (Scheme.ΓSpecIso (.of (T.left.residueField t))).commRingCatIsoToRingEquiv.toMulEquiv
    let _ := i5.toField
    let _ : Algebra Γ(Spec (.of (T.left.residueField t)), ⊤) Γ(X, ⊤) := p.appTop.hom.toAlgebra
    have i6 : Algebra.FiniteType Γ(Spec (.of (T.left.residueField t)), ⊤) Γ(X, ⊤) := h1
    obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp i6
    refine ⟨m, (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_⟩
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  refine ⟨n, ?_⟩
  have e := X.isoSpec.hom.homeomorph.isHomeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e]
  change topologicalKrullDim (PrimeSpectrum Γ(X, ⊤)) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact hn

end Dimension

end SGA.SGA3.ExposeXII
