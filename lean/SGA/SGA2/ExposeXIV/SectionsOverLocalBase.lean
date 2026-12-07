/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthPointwise
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import SGA.Foundations.Etale.LocalAcyclicityComparison

/-!
# SGA 2, XIV.1.18 1°: sections over a strictly local base

Let `S = Spec A` be a strictly henselian local scheme with closed point `s`, `g : T ⟶ S` a flat morphism,
`F` an étale sheaf of sets on `S` and `G` its inverse image on `T`. Let `T_s` be the closed fibre. We
compare the sections of `F` on `S` with those of `G` on `T`. In XIV.1.18 the scheme `T` is the strict
localization of `X`, without its closed point.

* `exists_eq_near`: near each point of `T_s` a section of `G` comes from a section of `F` on `S`.
* `eq_of_eq_near`: two sections of `F` on `S` that become equal near a point of `T_s` are equal.
* `eq_of_openPart_eq`: if `F(S) → F(S - s)` is injective, then `G(T) → G(T - T_s)` is injective.
* `exists_app_eq_of_depth_two`, `exists_app_eq_of_isConnected`, `exists_app_eq_of_nonempty`: three cases in
  which each section of `G` on `T` comes from a section of `F` on `S`. They suppose that `F` on `S - s` and
  `G` on `T - T_s` have the same sections.
* `hasSectionDepth_one_of_flat`, `hasSectionDepth_two_of_flat`: the case of a flat local morphism of strictly
  henselian local schemes `Spec B ⟶ Spec A`, and `T = Spec B` without its closed point.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {T : Scheme.{u}} {g : T ⟶ Spec A}
  {F : Sheaf (Spec A).smallEtaleTopology (Type u)} {G : Sheaf T.smallEtaleTopology (Type u)}
  {Θ : SectionMap g F.obj G.obj}

/-- The sections of `F` on `S`. -/
abbrev baseSections (F : Sheaf (Spec A).smallEtaleTopology (Type u)) : Type u :=
  F.obj.obj (op (Etale.top (Spec A)))

omit [IsStrictlyHenselian A] in
theorem top_comp_eq (g : T ⟶ Spec A) : g ≫ (Etale.top (Spec A)).hom = (Etale.top T).hom ≫ g :=
  (Category.comp_id g).trans (Category.id_comp g).symm

/-- The section of `G` on `T` defined by a section of `F` on `S`. -/
def pullSection (Θ : SectionMap g F.obj G.obj) (a : baseSections F) : G.obj.obj (op (Etale.top T)) :=
  Θ.app (W := Etale.top (Spec A)) (V := Etale.top T) g (top_comp_eq g) a

omit [IsStrictlyHenselian A] in
/-- The map `N ⟶ T ⟶ S`, for `N` étale over `T`. -/
theorem comp_top_eq (N : T.Etale) : (N.hom ≫ g) ≫ (Etale.top (Spec A)).hom = N.hom ≫ g :=
  Category.comp_id _

theorem left_eq_hom {X : Scheme.{u}} {N : X.Etale} (i : N ⟶ Etale.top X) : i.left = N.hom :=
  (Category.comp_id _).symm.trans (MorphismProperty.Over.w i)

theorem hom_apply_eq {X X' : Scheme.{u}} {p : X' ⟶ X} {W : X.Etale} {N : X'.Etale} (k : N.left ⟶ W.left)
    (hk : k ≫ W.hom = N.hom ≫ p) (i : N ⟶ Etale.top X') (n : N.left) : W.hom (k n) = p (i.left n) := by
  refine (Scheme.Hom.comp_apply k W.hom n).symm.trans (congr($hk n).trans ?_)
  refine (Scheme.Hom.comp_apply N.hom p n).trans (congrArg p ?_)
  exact congr($((left_eq_hom i).symm) n)

omit [IsStrictlyHenselian A] in
theorem map_pullSection {N : T.Etale} (a : N ⟶ Etale.top T) (x : baseSections F) :
    G.obj.map a.op (pullSection Θ x) =
      Θ.app (W := Etale.top (Spec A)) (V := N) (N.hom ≫ g) (comp_top_eq N) x := by
  refine Θ.map_app (W := Etale.top (Spec A)) (V := Etale.top T) g (top_comp_eq g) a _ _ ?_ x
  have h₁ : a.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  rw [h₁]

/-- An étale `S`-scheme has a section through each point over the closed point. -/
theorem exists_section_of_closedPoint (W : (Spec A).Etale) (w : W.left) (hw : W.hom w = closedPoint A) :
    ∃ σ : Etale.top (Spec A) ⟶ W, w ∈ Set.range σ.left := by
  have hW : Etale W.hom := W.prop
  obtain ⟨k, hk, hkw⟩ := exists_lift_of_closedPoint (𝟙 (Spec A)) W.hom w hw
  exact ⟨MorphismProperty.Over.homMk k hk, closedPoint A, hkw⟩

/-- Two sections of `F` on `S` that agree near the closed point are equal. -/
theorem baseSections_ext {a b : baseSections F} {W : (Spec A).Etale} (i : W ⟶ Etale.top (Spec A))
    (w : W.left) (hw : W.hom w = closedPoint A) (h : F.obj.map i.op a = F.obj.map i.op b) : a = b := by
  obtain ⟨σ, -⟩ := exists_section_of_closedPoint W w hw
  have hσ : σ ≫ i = 𝟙 _ := (Etale.isTerminalTop (Spec A)).hom_ext _ _
  have h₁ := congrArg (F.obj.map σ.op) h
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hσ, op_id, Functor.map_id_apply,
    Functor.map_id_apply] at h₁

/-- Near each point of the closed fibre, a section of `G` comes from a section of `F` on `S`. -/
theorem exists_eq_near (H : Θ.IsInverseImage) (c : G.obj.obj (op (Etale.top T))) (z : T)
    (hz : g z = closedPoint A) : ∃ (a : baseSections F) (N : T.Etale) (i : N ⟶ Etale.top T),
      z ∈ Set.range i.left ∧ G.obj.map i.op c = G.obj.map i.op (pullSection Θ a) := by
  obtain ⟨N, i, W, k, hk, x, ⟨n, hn⟩, hx⟩ := H.exists_local (Etale.top T) c z
  have hw : W.hom (k n) = closedPoint A := (hom_apply_eq k hk i n).trans ((congrArg g hn).trans hz)
  obtain ⟨σ, v, hv⟩ := exists_section_of_closedPoint W (k n) hw
  let τ : W ⟶ Etale.top (Spec A) := (Etale.isTerminalTop (Spec A)).from W
  have hτ : σ ≫ τ = 𝟙 _ := (Etale.isTerminalTop (Spec A)).hom_ext _ _
  have hτl : τ.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w τ)
  let a : baseSections F := F.obj.map σ.op x
  have ha : F.obj.map σ.op x = F.obj.map σ.op (F.obj.map τ.op a) := by
    rw [← Functor.map_comp_apply, ← op_comp, hτ, op_id, Functor.map_id_apply]
  obtain ⟨N₁, j, ⟨n₁, hn₁⟩, hj⟩ := exists_map_app_eq Θ k hk σ n v hv ha
  refine ⟨a, N₁, j ≫ i, ⟨n₁, ?_⟩, ?_⟩
  · exact (Scheme.Hom.comp_apply j.left i.left n₁).trans ((congrArg i.left hn₁).trans hn)
  · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx, hj, map_pullSection]
    refine congrArg (G.obj.map j.op) ?_
    refine Θ.app_map k hk τ (N.hom ≫ g) (comp_top_eq N) ?_ a
    rw [hτl, hk]

/-- Two sections of `F` on `S` that become equal near a point of the closed fibre are equal. -/
theorem eq_of_eq_near (H : Θ.IsInverseImage) {a b : baseSections F} {N : T.Etale} (i : N ⟶ Etale.top T)
    {z : T} (hz : g z = closedPoint A) (hN : z ∈ Set.range i.left)
    (h : G.obj.map i.op (pullSection Θ a) = G.obj.map i.op (pullSection Θ b)) : a = b := by
  obtain ⟨n, hn⟩ := hN
  rw [map_pullSection, map_pullSection] at h
  obtain ⟨W, e, w, hw, he⟩ := H.eq_local _ a b N _ _ h n
  refine baseSections_ext e w ?_ he
  refine (congr($((left_eq_hom e).symm) w)).trans (hw.trans ?_)
  refine (Scheme.Hom.comp_apply N.hom g n).trans ((congrArg g ?_).trans hz)
  exact (congr($((left_eq_hom i).symm) n)).trans hn

/-! ### The part over the punctured base -/

variable (g) in
/-- The inverse image `T - T_s` of `S - s`. -/
abbrev openFibre : T.Opens := g ⁻¹ᵁ puncturedSpec A

/-- Restriction to the part over `S - s`, of the section defined by a section of `F` on `S`. -/
theorem openSectionMap_pullSection (a : baseSections F) :
    (openSectionMap (puncturedSpec A) Θ).app (W := Etale.top (Spec A)) (V := Etale.top T) g (top_comp_eq g)
        (F.obj.map (openPartι (puncturedSpec A) _).op a) =
      G.obj.map (openPartι (openFibre g) _).op (pullSection Θ a) :=
  openSectionMap_map (puncturedSpec A) Θ (W := Etale.top (Spec A)) (V := Etale.top T) g (top_comp_eq g) a

/-- Near a point of the closed fibre: if a section `d` of `F` on `S - s` and a section `a` of `F` on `S` become
equal over `S - s`, near the point, then `d` is the restriction of `a`. Here `g` is flat, so that the
neighbourhoods of the point meet all the fibres. -/
theorem eq_of_openSectionMap_eq_near [Flat g] (H : Θ.IsInverseImage) {a : baseSections F}
    {d : F.obj.obj (op (openPart (puncturedSpec A) (Etale.top (Spec A))))} {N : T.Etale}
    (i : N ⟶ Etale.top T) {z : T} (hz : g z = closedPoint A) (hN : z ∈ Set.range i.left)
    (h : (openSections (openFibre g) G.obj).map i.op ((openSectionMap (puncturedSpec A) Θ).app
        (W := Etale.top (Spec A)) (V := Etale.top T) g (top_comp_eq g) d) =
      (openSections (openFibre g) G.obj).map i.op
        (G.obj.map (openPartι (openFibre g) _).op (pullSection Θ a))) :
    d = F.obj.map (openPartι (puncturedSpec A) _).op a := by
  let P := openPart (puncturedSpec A) (Etale.top (Spec A))
  let ιP : P ⟶ Etale.top (Spec A) := openPartι (puncturedSpec A) _
  let Q := openPart (openFibre g) N
  let ιQ : Q ⟶ N := openPartι (openFibre g) N
  obtain ⟨n, hn⟩ := hN
  rw [← openSectionMap_pullSection] at h
  -- the two sections of `F` on `S - s` have the same image over `N`
  have hk : (N.hom ≫ g) ≫ (Etale.top (Spec A)).hom = N.hom ≫ g := comp_top_eq N
  have hil : i.left ≫ g = N.hom ≫ g := congrArg (· ≫ g) (left_eq_hom i)
  have e (x : F.obj.obj (op P)) : (openSections (openFibre g) G.obj).map i.op
      ((openSectionMap (puncturedSpec A) Θ).app (W := Etale.top (Spec A)) (V := Etale.top T) g
        (top_comp_eq g) x) = Θ.app (W := P) (V := Q) (openPartLift (puncturedSpec A) (N.hom ≫ g) hk)
          (openPartLift_hom (puncturedSpec A) _ hk) x :=
    (openSectionMap (puncturedSpec A) Θ).map_app (W := Etale.top (Spec A)) (V := Etale.top T) g
      (top_comp_eq g) i (N.hom ≫ g) hk hil x
  rw [e, e] at h
  refine eq_of_forall_exists_map_eq (isSheaf_type F) fun v ↦ ?_
  -- lift the point of `S - s` to `N`
  let t : Spec A := ιP.left v
  have ht : t ∈ puncturedSpec A := by
    have h₁ : t ∈ Set.range ιP.left := ⟨v, rfl⟩
    rw [(isOpenPart_openPartι (puncturedSpec A) _).range_eq] at h₁
    exact h₁
  have hNe : Etale N.hom := N.prop
  have hfl : Flat (N.hom ≫ g) := inferInstance
  have hnc : (N.hom ≫ g) n = closedPoint A := by
    refine (Scheme.Hom.comp_apply N.hom g n).trans ((congrArg g ?_).trans hz)
    exact (congr($((left_eq_hom i).symm) n)).trans hn
  obtain ⟨n', -, hn'⟩ := Flat.generalizingMap (N.hom ≫ g) (hnc.symm ▸ IsLocalRing.specializes_closedPoint t :
    t ⤳ (N.hom ≫ g) n)
  obtain ⟨q, hq⟩ := mem_range_openPartι (U := openFibre g) (W := N) (w := n') (by
    have h₁ : g (N.hom n') = t := (Scheme.Hom.comp_apply N.hom g n').symm.trans hn'
    exact (congrArg (· ∈ puncturedSpec A) h₁).mpr ht)
  obtain ⟨W, b, w, hw, hb⟩ := H.eq_local P _ _ Q _ _ h q
  refine ⟨W, b, ⟨w, ?_⟩, hb⟩
  have := (isOpenPart_openPartι (puncturedSpec A) (Etale.top (Spec A))).isOpenImmersion
  refine ιP.left.isOpenEmbedding.injective ((congrArg ιP.left hw).trans ?_)
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans
    (congr($(openPartLift_openPartι (W := Etale.top (Spec A)) (V := N) (puncturedSpec A) (N.hom ≫ g) hk) q).trans ?_)
  exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (N.hom ≫ g) hq).trans hn')

/-- If `F(S) → F(S - s)` is injective, then `G(T) → G(T - T_s)` is injective, for `g` flat. -/
theorem eq_of_openPart_eq [Flat g] (H : Θ.IsInverseImage)
    (hF : Function.Injective (F.obj.map (openPartι (puncturedSpec A) (Etale.top (Spec A))).op))
    {c d : G.obj.obj (op (Etale.top T))} (h : G.obj.map (openPartι (openFibre g) _).op c =
      G.obj.map (openPartι (openFibre g) _).op d) : c = d := by
  refine eq_of_forall_exists_map_eq (isSheaf_type G) fun z ↦ ?_
  by_cases hz : g z = closedPoint A
  · obtain ⟨a, N₁, i₁, ⟨n₁, hn₁⟩, hc⟩ := exists_eq_near H c z hz
    obtain ⟨b, N₂, i₂, ⟨n₂, hn₂⟩, hd⟩ := exists_eq_near H d z hz
    obtain ⟨N, p₁, p₂, n, hp, hp₁, -⟩ := Etale.exists_fibreProd_of_left_eq i₁ i₂ n₁ n₂ (hn₁.trans hn₂.symm)
    have hc' : G.obj.map (p₁ ≫ i₁).op c = G.obj.map (p₁ ≫ i₁).op (pullSection Θ a) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hc]
    have hd' : G.obj.map (p₁ ≫ i₁).op d = G.obj.map (p₁ ≫ i₁).op (pullSection Θ b) := by
      rw [hp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hd]
    have hz' : z ∈ Set.range (p₁ ≫ i₁).left :=
      ⟨n, (Scheme.Hom.comp_apply p₁.left i₁.left n).trans ((congrArg i₁.left hp₁).trans hn₁)⟩
    -- the sections `a` and `b` agree on `S - s`
    have nat (x : G.obj.obj (op (Etale.top T))) : (openSections (openFibre g) G.obj).map (p₁ ≫ i₁).op
        (G.obj.map (openPartι (openFibre g) _).op x) =
          G.obj.map (openPartι (openFibre g) N).op (G.obj.map (p₁ ≫ i₁).op x) :=
      (NatTrans.naturality_apply (toOpenSections (openFibre g) G.obj) (p₁ ≫ i₁).op x).symm
    have hab : F.obj.map (openPartι (puncturedSpec A) _).op b =
        F.obj.map (openPartι (puncturedSpec A) _).op a := by
      refine eq_of_openSectionMap_eq_near H (p₁ ≫ i₁) hz hz' ?_
      rw [openSectionMap_pullSection, nat, nat, ← hd', ← hc', ← nat, ← nat, h]
    exact ⟨N, p₁ ≫ i₁, hz', by rw [hc', hd', hF hab]⟩
  · exact ⟨_, openPartι (openFibre g) _, mem_range_openPartι (U := openFibre g) (W := Etale.top T) hz, h⟩

section Surjective

variable [Flat g] (H : Θ.IsInverseImage)
  (hS : Function.Surjective ((openSectionMap (puncturedSpec A) Θ).app (W := Etale.top (Spec A))
    (V := Etale.top T) g (top_comp_eq g)))

include H hS

/-- XIV.1.18 1° b), first case: if `F(S) → F(S - s)` is bijective, and sections of `G` over `T - T_s` come from
`F` on `S - s`, then each section of `G` on `T` comes from `F` on `S`. -/
theorem exists_app_eq_of_depth_two
    (hF : Function.Bijective (F.obj.map (openPartι (puncturedSpec A) (Etale.top (Spec A))).op))
    (c : G.obj.obj (op (Etale.top T))) : ∃ a : baseSections F, pullSection Θ a = c := by
  obtain ⟨d, hd⟩ := hS (G.obj.map (openPartι (openFibre g) _).op c)
  obtain ⟨a, rfl⟩ := hF.2 d
  exact ⟨a, eq_of_openPart_eq H hF.1 ((openSectionMap_pullSection a).symm.trans hd)⟩

/-- A section of `G` on `T` that comes from a section `a` of `F` on `S` near one point of the closed fibre comes
from `a` over `T - T_s`. -/
theorem openPart_eq_of_eq_near {a : baseSections F} {c : G.obj.obj (op (Etale.top T))} {N : T.Etale}
    (i : N ⟶ Etale.top T) {z : T} (hz : g z = closedPoint A) (hN : z ∈ Set.range i.left)
    (h : G.obj.map i.op c = G.obj.map i.op (pullSection Θ a)) :
    G.obj.map (openPartι (openFibre g) _).op c =
      G.obj.map (openPartι (openFibre g) _).op (pullSection Θ a) := by
  obtain ⟨d, hd⟩ := hS (G.obj.map (openPartι (openFibre g) _).op c)
  have nat (x : G.obj.obj (op (Etale.top T))) : (openSections (openFibre g) G.obj).map i.op
      (G.obj.map (openPartι (openFibre g) _).op x) =
        G.obj.map (openPartι (openFibre g) N).op (G.obj.map i.op x) :=
    (NatTrans.naturality_apply (toOpenSections (openFibre g) G.obj) i.op x).symm
  have hda : d = F.obj.map (openPartι (puncturedSpec A) _).op a := by
    refine eq_of_openSectionMap_eq_near H i hz hN ?_
    rw [hd, nat, nat, h]
  rw [← hd, hda, openSectionMap_pullSection]

/-- XIV.1.18 1° b), third case: if `F(S) → F(S - s)` is injective, the closed fibre is not empty, and sections of
`G` over `T - T_s` come from `F` on `S - s`, then each section of `G` on `T` comes from `F` on `S`. -/
theorem exists_app_eq_of_nonempty
    (hF : Function.Injective (F.obj.map (openPartι (puncturedSpec A) (Etale.top (Spec A))).op))
    {z : T} (hz : g z = closedPoint A) (c : G.obj.obj (op (Etale.top T))) :
    ∃ a : baseSections F, pullSection Θ a = c := by
  obtain ⟨a, N, i, hN, h⟩ := exists_eq_near H c z hz
  exact ⟨a, (eq_of_openPart_eq H hF (openPart_eq_of_eq_near H hS i hz hN h)).symm⟩

/-- XIV.1.18 1° b), second case: if the closed fibre is connected (and not empty), and sections of `G` over
`T - T_s` come from `F` on `S - s`, then each section of `G` on `T` comes from `F` on `S`. -/
theorem exists_app_eq_of_isConnected (hZ : _root_.IsConnected (g ⁻¹' {closedPoint A}))
    (c : G.obj.obj (op (Etale.top T))) : ∃ a : baseSections F, pullSection Θ a = c := by
  obtain ⟨z, hz⟩ := hZ.nonempty
  obtain ⟨a, N, i, hN, h⟩ := exists_eq_near H c z hz
  refine ⟨a, (eq_of_forall_exists_map_eq (isSheaf_type G) fun t ↦ ?_).symm⟩
  let E (b : baseSections F) : Set T := {t | ∃ (V : T.Etale) (j : V ⟶ Etale.top T),
    G.obj.map j.op c = G.obj.map j.op (pullSection Θ b) ∧ t ∈ Set.range j.left}
  have hE (b : baseSections F) : IsOpen (E b) :=
    isOpen_exists_map (W := Etale.top T) fun V j ↦ G.obj.map j.op c = G.obj.map j.op (pullSection Θ b)
  by_cases ht : g t = closedPoint A
  swap
  · exact ⟨_, openPartι (openFibre g) _, mem_range_openPartι (U := openFibre g) (W := Etale.top T) ht,
      openPart_eq_of_eq_near H hS i hz hN h⟩
  -- on the closed fibre, the section `a` does not depend on the point
  suffices ht' : t ∈ E a by
    obtain ⟨V, j, hj, hV⟩ := ht'
    exact ⟨V, j, hV, hj⟩
  have hcov : g ⁻¹' {closedPoint A} ⊆ E a ∪ ⋃ b ∈ {b | b ≠ a}, E b := by
    intro x hx
    obtain ⟨b, V, j, hV, hj⟩ := exists_eq_near H c x hx
    by_cases hb : b = a
    · exact Or.inl ⟨V, j, hb ▸ hj, hV⟩
    · exact Or.inr (Set.mem_biUnion (show b ∈ {b | b ≠ a} from hb) ⟨V, j, hj, hV⟩)
  by_contra hta
  obtain ⟨x, hx, ⟨V₁, j₁, hj₁, v₁, hv₁⟩, hx₂⟩ := hZ.isPreconnected (E a) (⋃ b ∈ {b | b ≠ a}, E b) (hE a)
    (isOpen_biUnion fun b _ ↦ hE b) hcov ⟨z, hz, N, i, h, hN⟩ ⟨t, ht, (hcov ht).resolve_left hta⟩
  obtain ⟨b, hb, V₂, j₂, hj₂, v₂, hv₂⟩ := Set.mem_iUnion₂.1 hx₂
  obtain ⟨V, p₁, p₂, v, hp, hp₁, -⟩ := Etale.exists_fibreProd_of_left_eq j₁ j₂ v₁ v₂ (hv₁.trans hv₂.symm)
  refine hb (eq_of_eq_near H (p₁ ≫ j₁) (z := x) hx ⟨v, ?_⟩ ?_)
  · exact (Scheme.Hom.comp_apply p₁.left j₁.left v).trans ((congrArg j₁.left hp₁).trans hv₁)
  · have h₁ : G.obj.map (p₁ ≫ j₁).op c = G.obj.map (p₁ ≫ j₁).op (pullSection Θ a) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hj₁]
    have h₂ : G.obj.map (p₁ ≫ j₁).op c = G.obj.map (p₁ ≫ j₁).op (pullSection Θ b) := by
      rw [hp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hj₂]
    exact h₂.symm.trans h₁

end Surjective

/-! ### Flat local morphisms of strictly henselian local schemes -/

section LocalMorphism

set_option linter.unusedSectionVars false

variable {B : CommRingCat.{u}} [IsStrictlyHenselian B] {φ : A ⟶ B} [IsLocalHom φ.hom] [Flat (Spec.map φ)]
  {K : Sheaf (Spec B).smallEtaleTopology (Type u)} {Ψ : SectionMap (Spec.map φ) F.obj K.obj}

variable (B) in
/-- The map from `Spec B` without its closed point to `Spec B`. -/
def topMap : (Etale.map (puncturedSpec B).ι).obj (Etale.top (puncturedSpec B).toScheme) ⟶
    Etale.top (Spec B) := (Etale.isTerminalTop (Spec B)).from _

variable (B) in
theorem topMap_left : (topMap B).left = (puncturedSpec B).ι :=
  (left_eq_hom _).trans (Category.id_comp _)

omit [Flat (Spec.map φ)] in
theorem specMap_closedPoint : Spec.map φ (closedPoint B) = closedPoint A := by
  refine PrimeSpectrum.ext ?_
  exact ((IsLocalRing.local_hom_TFAE φ.hom).out 1 5).1 ‹_›

variable (φ) in
/-- The punctured closed fibre: the points of `Spec B` over the closed point of `Spec A`, other than the closed
point. -/
def puncturedClosedFibre : Set (Spec B) :=
  {z | Spec.map φ z = closedPoint A ∧ z ≠ closedPoint B}

variable (φ) in
/-- `Spec B` without its closed point, over `Spec A`. -/
abbrev puncturedToBase : (puncturedSpec B).toScheme ⟶ Spec A := (puncturedSpec B).ι ≫ Spec.map φ

/-- The inverse image of `F` on `Spec B` without its closed point. -/
abbrev puncturedMap (Ψ : SectionMap (Spec.map φ) F.obj K.obj) :
    SectionMap (puncturedToBase φ) F.obj ((etaleRestrict (puncturedSpec B).ι).obj K).obj :=
  Ψ.restrictTarget (puncturedSpec B).ι _ rfl

theorem isInverseImage_puncturedMap (H : Ψ.IsInverseImage) : (puncturedMap Ψ).IsInverseImage :=
  H.restrictTarget (puncturedSpec B).ι _ rfl

/-- The sections of `K` on `Spec B` come from `F`. -/
theorem bijective_pullSection (H : Ψ.IsInverseImage) : Function.Bijective (pullSection Ψ) :=
  H.bijective_app_top_of_isLocalHom (top_comp_eq (Spec.map φ))

variable (B) in
theorem isOpenPart_topMap : IsOpenPart (puncturedSpec B) (topMap B) := by
  refine ⟨?_, ?_⟩
  · rw [topMap_left]
    infer_instance
  · rw [topMap_left]
    exact (puncturedSpec B).range_ι

theorem map_topMap_pullSection (a : baseSections F) :
    K.obj.map (topMap B).op (pullSection Ψ a) = pullSection (puncturedMap Ψ) a := by
  refine Ψ.map_app (W := Etale.top (Spec A)) (V := Etale.top (Spec B)) (Spec.map φ)
    (top_comp_eq (Spec.map φ)) (topMap B) (puncturedToBase φ) _ ?_ a
  exact (congrArg (· ≫ Spec.map φ) (topMap_left B)).trans (congrArg (· ≫ puncturedToBase φ) rfl |>.trans (Category.id_comp _)).symm

/-- The condition on depth, in terms of the sections over the punctured scheme. -/
theorem hasSectionDepth_iff_puncturedMap (H : Ψ.IsInverseImage) (n : ℕ) :
    HasSectionDepth (puncturedSpec B) K n ↔ (1 ≤ n → Function.Injective (pullSection (puncturedMap Ψ))) ∧
      (2 ≤ n → Function.Bijective (pullSection (puncturedMap Ψ))) := by
  obtain ⟨e, he⟩ := (isOpenPart_topMap B).exists_iso (isOpenPart_openPartι _ (Etale.top (Spec B)))
  have h₁ : pullSection (puncturedMap Ψ) = K.obj.map e.hom.op ∘
      K.obj.map (openPartι (puncturedSpec B) (Etale.top (Spec B))).op ∘ pullSection Ψ := by
    funext a
    rw [← map_topMap_pullSection, ← he, op_comp, Functor.map_comp_apply]
    rfl
  have hb : Function.Bijective (K.obj.map e.hom.op) :=
    (isIso_iff_bijective _).mp (inferInstanceAs (IsIso (K.obj.map e.hom.op)))
  have hΨ := bijective_pullSection H
  rw [h₁, Function.Bijective.of_comp_iff' hb, Function.Bijective.of_comp_iff _ hΨ,
    hb.1.of_comp_iff, Function.Injective.of_comp_iff' _ hΨ]
  rfl

/-- XIV.1.18 1° a): depth `≥ 1` of the inverse image under a flat local morphism, if `F` has depth `≥ 1` at the
closed point or if the punctured closed fibre is not empty. -/
theorem hasSectionDepth_one_of_flat (H : Ψ.IsInverseImage)
    (h : HasSectionDepth (puncturedSpec A) F 1 ∨ (puncturedClosedFibre φ).Nonempty) :
    HasSectionDepth (puncturedSpec B) K 1 := by
  rw [hasSectionDepth_iff_puncturedMap H]
  refine ⟨fun _ a b hab ↦ ?_, fun h2 ↦ by lia⟩
  have H' := isInverseImage_puncturedMap H
  have hab' : (puncturedMap Ψ).app (W := Etale.top (Spec A)) (V := Etale.top _) _
      (top_comp_eq (puncturedToBase φ)) a = (puncturedMap Ψ).app (W := Etale.top (Spec A))
        (V := Etale.top _) _ (top_comp_eq (puncturedToBase φ)) b := hab
  rcases h with hF | ⟨z, hz, hzc⟩
  · refine hF.1 le_rfl (eq_of_forall_exists_map_eq (isSheaf_type F) fun v ↦ ?_)
    let ι := openPartι (puncturedSpec A) (Etale.top (Spec A))
    let t : Spec A := ι.left v
    have ht : t ∈ puncturedSpec A := by
      have h₁ : t ∈ Set.range ι.left := ⟨v, rfl⟩
      rw [(isOpenPart_openPartι (puncturedSpec A) _).range_eq] at h₁
      exact h₁
    obtain ⟨x, -, hx⟩ := Flat.generalizingMap (Spec.map φ)
      (specMap_closedPoint (φ := φ).symm ▸ IsLocalRing.specializes_closedPoint t :
        t ⤳ Spec.map φ (closedPoint B))
    have hxc : x ∈ puncturedSpec B := fun hc ↦ ht (by
      rw [Set.mem_singleton_iff] at hc
      rw [Set.mem_singleton_iff, ← hx, hc, specMap_closedPoint])
    obtain ⟨W, e, w, hw, he⟩ := H'.eq_local _ a b _ _ _ hab' ⟨x, hxc⟩
    have hw' : e.left w = t := hw.trans ((Scheme.Hom.comp_apply _ _ _).trans hx)
    obtain ⟨Z, p₁, p₂, y, hp, hp₁, -⟩ := Etale.exists_fibreProd_of_left_eq ι e v w hw'.symm
    refine ⟨Z, p₁, ⟨y, hp₁⟩, ?_⟩
    rw [map_map_eq_of_comp_eq hp, map_map_eq_of_comp_eq hp, he]
  · refine eq_of_eq_near H' (𝟙 _) (z := ⟨z, hzc⟩) ?_ ⟨⟨z, hzc⟩, rfl⟩ (congrArg _ hab)
    exact (Scheme.Hom.comp_apply _ _ _).trans hz

/-- Over the punctured base, the sections of `F` and of its inverse image are the same, if the fibres are
geometrically connected. -/
theorem bijective_openSectionMap_puncturedMap (H : Ψ.IsInverseImage) [GeometricallyConnected (Spec.map φ)] :
    Function.Bijective ((openSectionMap (puncturedSpec A) (puncturedMap Ψ)).app (W := Etale.top (Spec A))
      (V := Etale.top (puncturedSpec B).toScheme) (puncturedToBase φ)
        (top_comp_eq (puncturedToBase φ))) := by
  have H' := isInverseImage_puncturedMap H
  let P := openPart (puncturedSpec A) (Etale.top (Spec A))
  let Q := openPart (openFibre (puncturedToBase φ)) (Etale.top (puncturedSpec B).toScheme)
  have hPe : Etale P.hom := P.prop
  have hQe : Etale Q.hom := Q.prop
  let ιP := openPartι (puncturedSpec A) (Etale.top (Spec A))
  let ιQ := openPartι (openFibre (puncturedToBase φ)) (Etale.top (puncturedSpec B).toScheme)
  have hιP : IsOpenImmersion ιP.left := (isOpenPart_openPartι _ _).isOpenImmersion
  have hιQ : IsOpenImmersion ιQ.left := (isOpenPart_openPartι _ _).isOpenImmersion
  let k : Q.left ⟶ P.left := openPartLift (W := Etale.top (Spec A))
    (V := Etale.top (puncturedSpec B).toScheme) (puncturedSpec A) (puncturedToBase φ)
    (top_comp_eq (puncturedToBase φ))
  have hk : k ≫ ιP.left = ιQ.left ≫ puncturedToBase φ := openPartLift_openPartι _ _ _
  let iQ : Q.left ⟶ Spec B := ιQ.left ≫ (puncturedSpec B).ι
  have hsq : IsPullback k iQ ιP.left (Spec.map φ) := by
    refine IsOpenImmersion.isPullback k iQ ιP.left (Spec.map φ) ?_ ?_
    · rw [hk, Category.assoc]
    · refine TopologicalSpace.Opens.ext ?_
      change Spec.map φ ⁻¹' Set.range ιP.left = Set.range iQ
      rw [(isOpenPart_openPartι (puncturedSpec A) _).range_eq]
      ext x
      constructor
      · intro hx
        have hx' : Spec.map φ x ∈ puncturedSpec A := hx
        have hxc : x ∈ puncturedSpec B := fun hc ↦ hx' (by
          rw [Set.mem_singleton_iff] at hc
          rw [Set.mem_singleton_iff, hc, specMap_closedPoint])
        obtain ⟨q, hq⟩ := mem_range_openPartι (U := openFibre (puncturedToBase φ))
          (W := Etale.top (puncturedSpec B).toScheme) (w := ⟨x, hxc⟩) (by
            change puncturedToBase φ ⟨x, hxc⟩ ∈ puncturedSpec A
            rw [Scheme.Hom.comp_apply]
            exact hx')
        exact ⟨q, (Scheme.Hom.comp_apply _ _ _).trans (congrArg (puncturedSpec B).ι hq)⟩
      · rintro ⟨q, rfl⟩
        have hq : ιQ.left q ∈ openFibre (puncturedToBase φ) := by
          have h₁ : ιQ.left q ∈ Set.range ιQ.left := ⟨q, rfl⟩
          rw [(isOpenPart_openPartι (openFibre (puncturedToBase φ)) _).range_eq] at h₁
          exact h₁
        have hq' : puncturedToBase φ (ιQ.left q) ∈ puncturedSpec A := hq
        have h₂ : Spec.map φ (iQ q) = puncturedToBase φ (ιQ.left q) := by
          refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
          rw [Category.assoc]
          exact Scheme.Hom.comp_apply _ _ _
        change Spec.map φ (iQ q) ∈ puncturedSpec A
        rw [h₂]
        exact hq'
  have hfl : Flat k := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hqc : QuasiCompact k := MorphismProperty.of_isPullback hsq.flip
    (inferInstance : QuasiCompact (Spec.map φ))
  have hgc : GeometricallyConnected k :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hsq.flip inferInstance
  exact (SectionMap.bijective_app_iff H' (W := P) (V := Q) k (openPartLift_hom _ _ _)).2
    (RestrictsBijectively.of_geometricallyConnected k _)

/-- XIV.1.18 1° b): depth `≥ 2` of the inverse image under a flat local morphism with geometrically connected
fibres, in three cases: `F` has depth `≥ 2` at the closed point; `F` has depth `≥ 1` and the punctured closed fibre
is not empty; the punctured closed fibre is connected (and not empty). -/
theorem hasSectionDepth_two_of_flat (H : Ψ.IsInverseImage) [GeometricallyConnected (Spec.map φ)]
    (h : HasSectionDepth (puncturedSpec A) F 2 ∨
      (HasSectionDepth (puncturedSpec A) F 1 ∧ (puncturedClosedFibre φ).Nonempty) ∨
      _root_.IsConnected (puncturedClosedFibre φ)) : HasSectionDepth (puncturedSpec B) K 2 := by
  have H' := isInverseImage_puncturedMap H
  have hS := bijective_openSectionMap_puncturedMap H
  have hfl : Flat (puncturedToBase φ) := inferInstance
  have h₁ : HasSectionDepth (puncturedSpec B) K 1 := by
    refine hasSectionDepth_one_of_flat H ?_
    rcases h with h | h | h
    · exact Or.inl (h.mono one_le_two)
    · exact Or.inl h.1
    · exact Or.inr h.nonempty
  have hinj := ((hasSectionDepth_iff_puncturedMap H 1).1 h₁).1 le_rfl
  refine (hasSectionDepth_iff_puncturedMap H 2).2 ⟨fun _ ↦ hinj, fun _ ↦ ⟨hinj, fun c ↦ ?_⟩⟩
  rcases h with h | ⟨h, z, hz, hzc⟩ | h
  · exact exists_app_eq_of_depth_two H' hS.2 (h.2 le_rfl) c
  · exact exists_app_eq_of_nonempty H' hS.2 (h.1 le_rfl) (z := ⟨z, hzc⟩)
      ((Scheme.Hom.comp_apply _ _ _).trans hz) c
  · refine exists_app_eq_of_isConnected H' hS.2 ?_ c
    have himg : (puncturedSpec B).ι '' (puncturedToBase φ ⁻¹' {closedPoint A}) = puncturedClosedFibre φ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, y.2⟩
        rw [← Scheme.Hom.comp_apply]
        exact hy
      · rintro ⟨hx, hxc⟩
        refine ⟨⟨x, hxc⟩, ?_, rfl⟩
        exact (Scheme.Hom.comp_apply _ _ _).trans hx
    rw [← himg] at h
    exact ⟨Set.image_nonempty.1 h.nonempty,
      (puncturedSpec B).ι.isOpenEmbedding.isInducing.isPreconnected_image.1 h.isPreconnected⟩

end LocalMorphism

end SGA.SGA2.ExposeXIV
