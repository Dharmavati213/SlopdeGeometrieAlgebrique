/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.CechObstructionClass

/-!
# The obstruction class in `H²` without a condition on the overlaps (III.6.3, III.6.4)

`CechObstructionClass.lean` needs isomorphisms between the `a`-th and the `b`-th object over all of
`U_a ∩ U_b`. Here the objects only have to be isomorphic *locally* (`CechBand.IsLocallyIso`). This
is the case that the footnote of III.6.3 asks for.

Let `0 → F → I → Q → 0` be exact with `I` injective, `F` the band.

* `CechBand.Splitting`: a map `σ` from isomorphisms to sections of `I` with `σ(g α) = σ(α) - g` and
  `σ(α β) = σ(α) + σ(β)`. It exists (`exists_splitting`), because the Čech complex of `I` is exact.
* `Splitting.IsQuotient σ e`: the image of `σ` in `Q` does not depend on the isomorphism, so it is a
  Čech cocycle `e` of `Q`.
* `CechBand.gerbeClass`: the image of the class of `e` under `H¹(W, Q) → H²(W, F)`. It does not
  depend on the choices (`gerbeClass_eq`), nor on the cover and the objects
  (`gerbeClass_reindex_eq`). It is the class of `CechObstructionClass.lean` if isomorphisms over the
  overlaps exist (`obstructionClass_eq_gerbeClass`).
* `gerbeClass_eq_zero_iff`: if `H¹(Uᵢ, F) = 0` and local isomorphisms glue, the class vanishes iff
  there are isomorphisms over the overlaps with the cocycle condition.
-/

universe t w₃ w₂ w₁ w u

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf TopCat.Sheaf

namespace SGA.SGA1.ExposeIII

namespace CechBand

section Sections

variable {X : TopCat.{u}}
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Two sections of an abelian sheaf are equal if they are equal near every point. -/
lemma section_ext {W : Opens X} {s t : F.obj.obj (op W)}
    (h : ∀ x ∈ W, ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧
      F.obj.map (homOfLE hV).op s = F.obj.map (homOfLE hV).op t) : s = t := by
  choose V hV hxV hst using fun x : W ↦ h x.1 x.2
  exact TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{u}) F V W (fun x ↦ homOfLE (hV x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) s t hst

/-- A relation that describes a section locally and uniquely describes a section. -/
lemma exists_section {W : Opens X} (P : ∀ V : Opens X, V ≤ W → F.obj.obj (op V) → Prop)
    (huniq : ∀ V hV s s', P V hV s → P V hV s' → s = s')
    (hres : ∀ V hV V' (h : V' ≤ V) s, P V hV s → P V' (h.trans hV) (F.obj.map (homOfLE h).op s))
    (hloc : ∀ x ∈ W, ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧ ∃ s, P V hV s) :
    ∃ s : F.obj.obj (op W), ∀ V hV t, P V hV t → F.obj.map (homOfLE hV).op s = t := by
  choose V hV hxV s hs using fun x : W ↦ hloc x.1 x.2
  obtain ⟨σ, hσ, -⟩ := TopCat.Sheaf.existsUnique_gluing' (C := AddCommGrpCat.{u}) F V W
    (fun x ↦ homOfLE (hV x)) (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) s
    (fun x y ↦ huniq _ (inf_le_left.trans (hV x)) _ _ (hres _ _ _ inf_le_left _ (hs x))
      (hres _ _ _ inf_le_right _ (hs y)))
  refine ⟨σ, fun V' hV' t ht ↦ section_ext F fun x hx ↦ ?_⟩
  have hle : V' ⊓ V ⟨x, hV' hx⟩ ≤ V ⟨x, hV' hx⟩ := inf_le_right
  refine ⟨V' ⊓ V ⟨x, hV' hx⟩, inf_le_left, ⟨hx, hxV ⟨x, hV' hx⟩⟩, ?_⟩
  refine huniq _ (inf_le_left.trans hV') _ _ ?_ (hres _ _ _ inf_le_left _ ht)
  have e : F.obj.map (homOfLE (inf_le_left : V' ⊓ V ⟨x, hV' hx⟩ ≤ V')).op
      (F.obj.map (homOfLE hV').op σ) = F.obj.map (homOfLE hle).op (s ⟨x, hV' hx⟩) := by
    rw [← hσ ⟨x, hV' hx⟩]
    exact (map_map_apply F.obj _ _ _).trans (map_map_apply F.obj _ _ _).symm
  rw [e]
  exact hres _ _ _ hle _ (hs _)

end Sections

section Diff

variable {X : TopCat.{u}} {J : Type w} {U : J → Opens X} {G : TopCat.Presheaf AddCommGrpCat.{u} X}
  (B : CechBand.{t} U G)

/-- Any two objects are isomorphic near every point where both are given. -/
def IsLocallyIso : Prop :=
  ∀ (a b : J) (x : X), x ∈ U a → x ∈ U b → ∃ (V : Opens X) (ha : V ≤ U a) (hb : V ≤ U b),
    x ∈ V ∧ Nonempty (B.Hom a b V ha hb)

variable {B} in
lemma IsLocallyIso.exists_hom (h : B.IsLocallyIso) (a b : J) {W : Opens X} (ha : W ≤ U a)
    (hb : W ≤ U b) (x : X) (hx : x ∈ W) : ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧
      Nonempty (B.Hom a b V (hV.trans ha) (hV.trans hb)) := by
  obtain ⟨V, ha', hb', hxV, ⟨α⟩⟩ := h a b x (ha hx) (hb hx)
  exact ⟨V ⊓ W, inf_le_right, ⟨hxV, hx⟩, ⟨B.res inf_le_left α⟩⟩

variable {B} in
lemma IsLocallyIso.reindex (h : B.IsLocallyIso) {κ : Type w₁} (τ : κ → J) (V : κ → Opens X)
    (hV : ∀ k, V k ≤ U (τ k)) : (B.reindex τ V hV).IsLocallyIso := fun a b x hxa hxb ↦ by
  obtain ⟨W, ha, hb, hxW, ⟨α⟩⟩ := h (τ a) (τ b) x (hV a hxa) (hV b hxb)
  exact ⟨W ⊓ (V a ⊓ V b), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right,
    ⟨hxW, hxa, hxb⟩, ⟨B.res inf_le_left α⟩⟩

variable {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b}

lemma map_diff {W : Opens X} (h : W ≤ V) (α β : B.Hom a b V ha hb) :
    G.map (homOfLE h).op (B.diff α β) = B.diff (B.res h α) (B.res h β) := by
  refine B.eq_diff ?_
  rw [← B.res_act, B.act_diff]

lemma diff_add (α β γ : B.Hom a b V ha hb) : B.diff α β + B.diff β γ = B.diff α γ := by
  refine B.eq_diff ?_
  rw [add_comm, B.act_add, B.act_diff, B.act_diff]

lemma diff_act (α β : B.Hom a b V ha hb) (g : G.obj (op V)) :
    B.diff α (B.act g β) = B.diff α β + g := by
  refine (B.eq_diff ?_).symm
  rw [add_comm, B.act_add, B.act_diff]

end Diff

section ZeroCochains

variable {X : TopCat.{u}} {G : TopCat.Presheaf AddCommGrpCat.{u} X} {ι : Type w} {V : ι → Opens X}

/-- A Čech `0`-cochain read on the index `a` and restricted to `W`. -/
noncomputable def zr (s : CechCochain V G 0) (a : ι) {W : Opens X} (h : W ≤ V a) : G.obj (op W) :=
  G.map (homOfLE (le_iInf fun _ ↦ h)).op (s fun _ ↦ a)

lemma map_zr (s : CechCochain V G 0) (a : ι) {W W' : Opens X} (h : W ≤ V a) (h' : W' ≤ W) :
    G.map (homOfLE h').op (zr s a h) = zr s a (h'.trans h) :=
  map_map_apply G _ _ _

/-- The Čech differential of a `0`-cochain, read on the indices `a`, `b` over `W`. -/
lemma gr_cechD_zero (s : CechCochain V G 0) (a b : ι) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
    gr (cechD V G 0 s) a b ha hb = zr s b hb - zr s a ha := by
  have e0 : (![a, b] : Fin 2 → ι) ∘ Fin.succAbove 0 = fun _ ↦ b :=
    funext fun k ↦ by fin_cases k; rfl
  have e1 : (![a, b] : Fin 2 → ι) ∘ Fin.succAbove 1 = fun _ ↦ a :=
    funext fun k ↦ by fin_cases k; rfl
  rw [gr, cechD_apply, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, map_map_apply,
    map_map_apply, map_apply_congr V G e0 _ (le_iInf fun _ ↦ hb) s,
    map_apply_congr V G e1 _ (le_iInf fun _ ↦ ha) s]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_smul, ← sub_eq_add_neg]
  rfl

lemma gr_cechCochainMap {G' : TopCat.Presheaf AddCommGrpCat.{u} X} (φ : G ⟶ G')
    (c : CechCochain V G 1) (a b : ι) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
    gr (cechCochainMap V φ 1 c) a b ha hb = φ.app (op W) (gr c a b ha hb) :=
  (NatTrans.naturality_apply φ _ _).symm

lemma gr_add (c c' : CechCochain V G 1) (a b : ι) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
    gr (c + c') a b ha hb = gr c a b ha hb + gr c' a b ha hb :=
  map_add _ _ _

lemma gr_sub (c c' : CechCochain V G 1) (a b : ι) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
    gr (c - c') a b ha hb = gr c a b ha hb - gr c' a b ha hb :=
  map_sub _ _ _

lemma apply_eq_gr (c : CechCochain V G 1) (x : Fin 2 → ι) :
    c x = gr c (x 0) (x 1) (cechOpen_le V x 0) (cechOpen_le V x 1) := by
  have e : x = ![x 0, x 1] := funext fun k ↦ by fin_cases k <;> rfl
  rw [gr]
  exact (map_apply_eq_of_eq V G e.symm (le_cechOpen_pair (cechOpen_le V x 0) (cechOpen_le V x 1))
    c).symm

/-- A `1`-cochain with `c_{ac} = c_{ab} + c_{bc}` over every open is a cocycle. -/
lemma cechD_eq_zero_of_gr (c : CechCochain V G 1)
    (h : ∀ (a b d : ι) (W : Opens X) (ha : W ≤ V a) (hb : W ≤ V b) (hd : W ≤ V d),
      gr c a b ha hb + gr c b d hb hd = gr c a d ha hd) : cechD V G 1 c = 0 := by
  funext x
  rw [cechD_one_apply, ← h (x 0) (x 1) (x 2) _ _ (cechOpen_le V x 1), Pi.zero_apply]
  abel

end ZeroCochains

section Splitting

variable {X : TopCat.{u}}
  {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  {J : Type w} {U : J → Opens X} (B : CechBand.{t} U S.X₁.obj)

/-- The sections of `I` defined by the isomorphisms from the `a`-th to the `b`-th object, for one
pair `a`, `b`. -/
lemma exists_splitting_pair [Injective S.X₂] (hB : B.IsLocallyIso) (a b : J) :
    ∃ ψ : ∀ (V : Opens X) (ha : V ≤ U a) (hb : V ≤ U b), B.Hom a b V ha hb → S.X₂.obj.obj (op V),
      (∀ V ha hb W (h : W ≤ V) α, ψ W (h.trans ha) (h.trans hb) (B.res h α) =
        S.X₂.obj.map (homOfLE h).op (ψ V ha hb α)) ∧
      ∀ V ha hb g α, ψ V ha hb (B.act g α) = ψ V ha hb α - S.f.hom.app (op V) g := by
  let O : Opens X := U a ⊓ U b
  choose W hWa hWb hxW φ' using fun x : O ↦ hB a b x.1 x.2.1 x.2.2
  have hWO (x : O) : W x ≤ O := le_inf (hWa x) (hWb x)
  let φ : LocalIsos B (W := O) (s := a) (s' := b) W hWO inf_le_left inf_le_right :=
    fun x ↦ (φ' x).some
  have hI := cechComplex_exactAt_of_injective S.X₂ W 0
  rw [cechComplex_exactAt_succ_iff] at hI
  obtain ⟨s, hs⟩ := hI (cechCochainMap W S.f.hom 1 (differenceCochain φ)) (by
    rw [cechD_cechCochainMap, cechD_differenceCochain, map_zero])
  have hs' (x y : O) (V : Opens X) (hx : V ≤ W x) (hy : V ≤ W y) :
      zr s y hy - zr s x hx = S.f.hom.app (op V) (gr (differenceCochain φ) x y hx hy) := by
    rw [← gr_cechD_zero, hs, gr_cechCochainMap]
  -- the value on `α`, read over an open contained in `W x`
  let ev {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) (x : O)
      (hx : V ≤ W x) : S.X₂.obj.obj (op V) :=
    - zr s x hx - S.f.hom.app (op V) (B.diff (B.res hx (φ x)) α)
  have hev {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) (x y : O)
      (hx : V ≤ W x) (hy : V ≤ W y) : ev α x hx = ev α y hy := by
    have e : B.diff (B.res hx (φ x)) (B.res hy (φ y)) = gr (differenceCochain φ) x y hx hy :=
      (B.eq_diff (act_differenceCochain φ x y hx hy)).symm
    have e' := B.diff_add (B.res hx (φ x)) (B.res hy (φ y)) α
    change - _ - S.f.hom.app _ _ = - _ - S.f.hom.app _ _
    rw [← e', map_add, e, ← hs' x y V hx hy]
    abel
  have hevres {V V' : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) (x : O)
      (hx : V ≤ W x) (h : V' ≤ V) :
      S.X₂.obj.map (homOfLE h).op (ev α x hx) = ev (B.res h α) x (h.trans hx) := by
    change S.X₂.obj.map _ (- _ - S.f.hom.app _ _) = - _ - S.f.hom.app _ _
    rw [map_sub, map_neg, map_zr, ← NatTrans.naturality_apply, map_diff, B.res_res]
  have hex : ∀ (V : Opens X) (ha : V ≤ U a) (hb : V ≤ U b) (α : B.Hom a b V ha hb),
      ∃ σ : S.X₂.obj.obj (op V), ∀ (V' : Opens X) (h : V' ≤ V) (x : O) (hx : V' ≤ W x),
        S.X₂.obj.map (homOfLE h).op σ = ev (B.res h α) x hx := by
    intro V ha hb α
    obtain ⟨σ, hσ⟩ := exists_section S.X₂ (W := V)
      (fun V' h t ↦ ∃ (x : O) (hx : V' ≤ W x), t = ev (B.res h α) x hx)
      (by
        rintro V' h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact hev _ x y hx hy)
      (by
        rintro V' h V'' h' _ ⟨x, hx, rfl⟩
        exact ⟨x, h'.trans hx, by rw [hevres, B.res_res]⟩)
      (fun x hx ↦ ⟨V ⊓ W ⟨x, ha hx, hb hx⟩, inf_le_left, ⟨hx, hxW _⟩, _, _, inf_le_right, rfl⟩)
    exact ⟨σ, fun V' h x hx ↦ hσ V' h _ ⟨x, hx, rfl⟩⟩
  choose ψ hψ using hex
  have hloc {V : Opens X} (ha : V ≤ U a) (hb : V ≤ U b) (x : X) (hx : x ∈ V) :
      ∃ (V' : Opens X) (_ : V' ≤ V) (y : O), x ∈ V' ∧ V' ≤ W y :=
    ⟨V ⊓ W ⟨x, ha hx, hb hx⟩, inf_le_left, ⟨x, ha hx, hb hx⟩, ⟨hx, hxW _⟩, inf_le_right⟩
  refine ⟨ψ, fun V ha hb V' h α ↦ ?_, fun V ha hb g α ↦ ?_⟩
  · refine section_ext S.X₂ fun x hx ↦ ?_
    obtain ⟨V'', h', y, hxV, hy⟩ := hloc (h.trans ha) (h.trans hb) x hx
    refine ⟨V'', h', hxV, ?_⟩
    rw [hψ _ _ _ _ _ _ y hy, map_map_apply, hψ _ _ _ _ _ _ y hy, B.res_res]
  · refine section_ext S.X₂ fun x hx ↦ ?_
    obtain ⟨V'', h', y, hxV, hy⟩ := hloc ha hb x hx
    refine ⟨V'', h', hxV, ?_⟩
    rw [hψ _ _ _ _ _ _ y hy, map_sub, hψ _ _ _ _ _ _ y hy, B.res_act,
      ← NatTrans.naturality_apply]
    change - _ - S.f.hom.app _ _ = - _ - S.f.hom.app _ _ - _
    rw [diff_act, map_add]
    abel

/-- A splitting of the band over `I`, for `F ⟶ I`: sections `σ(α)` of `I` attached to the
isomorphisms `α`, with `σ(g α) = σ(α) - g`, additive for composition and compatible with
restriction. -/
structure Splitting where
  /-- The section attached to an isomorphism. -/
  val {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} :
    B.Hom a b V ha hb → S.X₂.obj.obj (op V)
  val_res {a b : J} {V W : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (h : W ≤ V)
    (α : B.Hom a b V ha hb) : val (B.res h α) = S.X₂.obj.map (homOfLE h).op (val α)
  val_act {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (g : S.X₁.obj.obj (op V))
    (α : B.Hom a b V ha hb) : val (B.act g α) = val α - S.f.hom.app (op V) g
  val_comp {a b c : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} {hc : V ≤ U c}
    (α : B.Hom a b V ha hb) (β : B.Hom b c V hb hc) : val (B.comp α β) = val α + val β

/-- A splitting exists if `I` is injective and the objects are locally isomorphic. -/
theorem exists_splitting [Injective S.X₂] (hB : B.IsLocallyIso) : Nonempty (Splitting B) := by
  choose ψ hψres hψact using exists_splitting_pair B hB
  -- the defect of additivity
  have hc : ∀ (a b c : J) (W : Opens X) (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c),
      ∃ s : S.X₂.obj.obj (op W), ∀ (V : Opens X) (h : V ≤ W)
        (α : B.Hom a b V (h.trans ha) (h.trans hb)) (β : B.Hom b c V (h.trans hb) (h.trans hc)),
        S.X₂.obj.map (homOfLE h).op s =
          ψ a b V _ _ α + ψ b c V _ _ β - ψ a c V _ _ (B.comp α β) := by
    intro a b c W ha hb hc
    obtain ⟨s, hs⟩ := exists_section S.X₂ (W := W)
      (fun V h t ↦ ∃ (α : B.Hom a b V (h.trans ha) (h.trans hb))
        (β : B.Hom b c V (h.trans hb) (h.trans hc)),
        t = ψ a b V _ _ α + ψ b c V _ _ β - ψ a c V _ _ (B.comp α β))
      (by
        rintro V h _ _ ⟨α, β, rfl⟩ ⟨α', β', rfl⟩
        rw [← B.act_diff α α', ← B.act_diff β β', B.comp_act_act, hψact, hψact, hψact, map_add]
        abel)
      (by
        rintro V h V' h' _ ⟨α, β, rfl⟩
        exact ⟨B.res h' α, B.res h' β, by
          rw [map_sub, map_add, ← hψres, ← hψres, ← hψres, B.res_comp]⟩)
      (fun x hx ↦ by
        obtain ⟨V, h, hxV, ⟨α⟩⟩ := hB.exists_hom a b ha hb x hx
        obtain ⟨V', h', hxV', ⟨β⟩⟩ := hB.exists_hom b c (h.trans hb) (h.trans hc) x hxV
        exact ⟨V', h'.trans h, hxV', _, B.res h' α, β, rfl⟩)
    exact ⟨s, fun V h α β ↦ hs V h _ ⟨α, β, rfl⟩⟩
  choose c hc using hc
  let γ : CechCochain U S.X₂.obj 2 := fun x ↦ c (x 0) (x 1) (x 2) (cechOpen U x)
    (cechOpen_le U x 0) (cechOpen_le U x 1) (cechOpen_le U x 2)
  have hγ (x : Fin 3 → J) (V : Opens X) (h : V ≤ cechOpen U x)
      (α : B.Hom (x 0) (x 1) V (h.trans (cechOpen_le U x 0)) (h.trans (cechOpen_le U x 1)))
      (β : B.Hom (x 1) (x 2) V (h.trans (cechOpen_le U x 1)) (h.trans (cechOpen_le U x 2))) :
      S.X₂.obj.map (homOfLE h).op (γ x) =
        ψ _ _ V _ _ α + ψ _ _ V _ _ β - ψ _ _ V _ _ (B.comp α β) := hc _ _ _ _ _ _ _ V h α β
  have hdγ : cechD U S.X₂.obj 2 γ = 0 := by
    funext x
    refine section_ext S.X₂ fun p hp ↦ ?_
    have h (i : Fin 4) := cechOpen_le U x i
    obtain ⟨V₁, h₁, hp₁, ⟨α⟩⟩ := hB.exists_hom _ _ (h 0) (h 1) p hp
    obtain ⟨V₂, h₂, hp₂, ⟨β⟩⟩ := hB.exists_hom _ _ (h₁.trans (h 1)) (h₁.trans (h 2)) p hp₁
    obtain ⟨V, h₃, hp₃, ⟨δ⟩⟩ := hB.exists_hom _ _ ((h₂.trans h₁).trans (h 2))
      ((h₂.trans h₁).trans (h 3)) p hp₂
    have hV : V ≤ cechOpen U x := h₃.trans (h₂.trans h₁)
    refine ⟨V, hV, hp₃, ?_⟩
    let α' : B.Hom (x 0) (x 1) V (hV.trans (h 0)) (hV.trans (h 1)) := B.res (h₃.trans h₂) α
    let β' : B.Hom (x 1) (x 2) V (hV.trans (h 1)) (hV.trans (h 2)) := B.res h₃ β
    let δ' : B.Hom (x 2) (x 3) V (hV.trans (h 2)) (hV.trans (h 3)) := δ
    have hassoc : B.comp (B.comp α' β') δ' = B.comp α' (B.comp β' δ') := B.comp_assoc _ _ _
    have e0 : S.X₂.obj.map (homOfLE (hV.trans (cechOpen_le_comp U x (Fin.succAbove 0)))).op
        (γ (x ∘ Fin.succAbove 0)) = ψ (x 1) (x 2) V _ _ β' + ψ (x 2) (x 3) V _ _ δ' -
          ψ (x 1) (x 3) V _ _ (B.comp β' δ') :=
      hγ (x ∘ Fin.succAbove 0) V _ β' δ'
    have e1 : S.X₂.obj.map (homOfLE (hV.trans (cechOpen_le_comp U x (Fin.succAbove 1)))).op
        (γ (x ∘ Fin.succAbove 1)) = ψ (x 0) (x 2) V _ _ (B.comp α' β') + ψ (x 2) (x 3) V _ _ δ' -
          ψ (x 0) (x 3) V _ _ (B.comp α' (B.comp β' δ')) :=
      (hγ (x ∘ Fin.succAbove 1) V _ (B.comp α' β') δ').trans (by
        exact congrArg (fun z ↦ ψ (x 0) (x 2) V _ _ (B.comp α' β') + ψ (x 2) (x 3) V _ _ δ' -
          ψ (x 0) (x 3) V _ _ z) hassoc)
    have e2 : S.X₂.obj.map (homOfLE (hV.trans (cechOpen_le_comp U x (Fin.succAbove 2)))).op
        (γ (x ∘ Fin.succAbove 2)) = ψ (x 0) (x 1) V _ _ α' + ψ (x 1) (x 3) V _ _ (B.comp β' δ') -
          ψ (x 0) (x 3) V _ _ (B.comp α' (B.comp β' δ')) :=
      hγ (x ∘ Fin.succAbove 2) V _ α' (B.comp β' δ')
    have e3 : S.X₂.obj.map (homOfLE (hV.trans (cechOpen_le_comp U x (Fin.succAbove 3)))).op
        (γ (x ∘ Fin.succAbove 3)) = ψ (x 0) (x 1) V _ _ α' + ψ (x 1) (x 2) V _ _ β' -
          ψ (x 0) (x 2) V _ _ (B.comp α' β') :=
      hγ (x ∘ Fin.succAbove 3) V _ α' β'
    have e33 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [cechD_apply, Fin.sum_univ_four, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, map_map_apply, map_map_apply, map_map_apply, map_map_apply, e0, e1, e2, e3, e33,
      Pi.zero_apply, map_zero]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul]
    norm_num
    abel
  have hI := cechComplex_exactAt_of_injective S.X₂ U 1
  rw [cechComplex_exactAt_succ_iff] at hI
  obtain ⟨e, he⟩ := hI γ hdγ
  have hce (a b d : J) (V : Opens X) (ha : V ≤ U a) (hb : V ≤ U b) (hd : V ≤ U d)
      (α : B.Hom a b V ha hb) (β : B.Hom b d V hb hd) :
      ψ a b V ha hb α + ψ b d V hb hd β - ψ a d V ha hd (B.comp α β) =
        gr e b d hb hd - gr e a d ha hd + gr e a b ha hb := by
    rw [← map_cechD_one e a b d ha hb hd, he]
    exact (hγ ![a, b, d] V (le_cechOpen_triple ha hb hd) α β).symm
  refine ⟨⟨fun {a b V ha hb} α ↦ ψ a b V ha hb α - gr e a b ha hb, ?_, ?_, ?_⟩⟩
  · intro a b V W ha hb h α
    rw [hψres, map_sub, map_gr]
  · intro a b V ha hb g α
    rw [hψact]
    abel
  · intro a b d V ha hb hd α β
    have := hce a b d V ha hb hd α β
    rw [sub_eq_iff_eq_add] at this
    rw [sub_add_sub_comm, this]
    abel

variable {B}

namespace Splitting

/-- The splitting of a family of restricted objects. -/
def reindex (σ : Splitting B) {κ : Type w₁} (τ : κ → J) (V : κ → Opens X)
    (hV : ∀ k, V k ≤ U (τ k)) : Splitting (B.reindex τ V hV) where
  val α := σ.val α
  val_res h α := σ.val_res h α
  val_act g α := σ.val_act g α
  val_comp α β := σ.val_comp α β

/-- Correction of a splitting by a `0`-cochain of `I`. -/
noncomputable def sub (σ : Splitting B) (s : CechCochain U S.X₂.obj 0) : Splitting B where
  val {a b _ ha hb} α := σ.val α - (zr s b hb - zr s a ha)
  val_res h α := by rw [σ.val_res, map_sub, map_sub, map_zr, map_zr]
  val_act g α := by rw [σ.val_act]; abel
  val_comp α β := by rw [σ.val_comp]; abel

/-- The Čech `1`-cocycle `e` of `Q` is the image of the splitting `σ` under `I ⟶ Q`. -/
def IsQuotient (σ : Splitting B) (e : cechCocycles U S.X₃.obj 1) : Prop :=
  ∀ ⦃a b : J⦄ ⦃V : Opens X⦄ ⦃ha : V ≤ U a⦄ ⦃hb : V ≤ U b⦄ (α : B.Hom a b V ha hb),
    gr (e : CechCochain U S.X₃.obj 1) a b ha hb = S.g.hom.app (op V) (σ.val α)

/-- The image of a splitting in `Q` is a Čech cocycle: `σ(g α) = σ(α) - g` has the same image as
`σ(α)`, so the image depends on the two objects only. -/
theorem exists_isQuotient (hB : B.IsLocallyIso) (σ : Splitting B) :
    ∃ e : cechCocycles U S.X₃.obj 1, σ.IsQuotient e := by
  have hex (a b : J) (W : Opens X) (ha : W ≤ U a) (hb : W ≤ U b) :
      ∃ s : S.X₃.obj.obj (op W), ∀ (V : Opens X) (h : V ≤ W)
        (α : B.Hom a b V (h.trans ha) (h.trans hb)),
        S.X₃.obj.map (homOfLE h).op s = S.g.hom.app (op V) (σ.val α) := by
    obtain ⟨s, hs⟩ := exists_section S.X₃ (W := W)
      (fun V h t ↦ ∃ α : B.Hom a b V (h.trans ha) (h.trans hb), t = S.g.hom.app (op V) (σ.val α))
      (by
        rintro V h _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
        rw [← B.act_diff α β, σ.val_act, map_sub, Sheaf.app_comp_app_eq_zero, sub_zero])
      (by
        rintro V h V' h' _ ⟨α, rfl⟩
        exact ⟨B.res h' α, by rw [σ.val_res, NatTrans.naturality_apply]⟩)
      (fun x hx ↦ by
        obtain ⟨V, h, hxV, ⟨α⟩⟩ := hB.exists_hom a b ha hb x hx
        exact ⟨V, h, hxV, _, α, rfl⟩)
    exact ⟨s, fun V h α ↦ hs V h _ ⟨α, rfl⟩⟩
  choose q hq using hex
  let e : CechCochain U S.X₃.obj 1 := fun x ↦ q (x 0) (x 1) (cechOpen U x)
    (cechOpen_le U x 0) (cechOpen_le U x 1)
  have he {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) :
      gr e a b ha hb = S.g.hom.app (op V) (σ.val α) :=
    hq (![a, b] 0) (![a, b] 1) (cechOpen U ![a, b]) _ _ V (le_cechOpen_pair ha hb) α
  refine ⟨⟨e, mem_cechCocycles_iff.mpr (cechD_eq_zero_of_gr e fun a b d W ha hb hd ↦
    section_ext S.X₃ fun x hx ↦ ?_)⟩, fun a b V ha hb α ↦ he α⟩
  obtain ⟨V, h, hxV, ⟨α⟩⟩ := hB.exists_hom a b ha hb x hx
  obtain ⟨V', h', hxV', ⟨β⟩⟩ := hB.exists_hom b d (h.trans hb) (h.trans hd) x hxV
  refine ⟨V', h'.trans h, hxV', ?_⟩
  rw [map_add, map_gr, map_gr, map_gr, he (B.res h' α), he β, he (B.comp (B.res h' α) β),
    σ.val_comp, map_add]

/-- Two cocycles that are the image of the same splitting are equal. -/
lemma IsQuotient.eq (hB : B.IsLocallyIso) {σ : Splitting B} {e e' : cechCocycles U S.X₃.obj 1}
    (h : σ.IsQuotient e) (h' : σ.IsQuotient e') : e = e' := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [apply_eq_gr e.1, apply_eq_gr e'.1]
  refine section_ext S.X₃ fun p hp ↦ ?_
  obtain ⟨V, hV, hpV, ⟨α⟩⟩ := hB.exists_hom (x 0) (x 1) (cechOpen_le U x 0) (cechOpen_le U x 1) p hp
  exact ⟨V, hV, hpV, by rw [map_gr, map_gr, h α, h' α]⟩

lemma IsQuotient.reindex {σ : Splitting B} {e : cechCocycles U S.X₃.obj 1} (h : σ.IsQuotient e)
    {κ : Type w₁} (τ : κ → J) (V : κ → Opens X) (hV : ∀ k, V k ≤ U (τ k)) :
    (σ.reindex τ V hV).IsQuotient (cechCocyclesRefine S.X₃.obj τ hV 1 e) := by
  intro a b W ha hb α
  refine Eq.trans ?_ (h (a := τ a) (b := τ b) α)
  have e' : τ ∘ ![a, b] = ![τ a, τ b] := funext fun k ↦ by fin_cases k <;> rfl
  refine (map_map_apply S.X₃.obj _ _ _).trans ?_
  exact map_apply_congr U S.X₃.obj e' _ (le_cechOpen_pair (ha.trans (hV a)) (hb.trans (hV b))) e.1

/-- The images of two splittings differ by a coboundary: the difference of the splittings is a
cocycle of `I`, hence a coboundary. -/
theorem IsQuotient.sub_mem_cechCoboundaries [Injective S.X₂] (hB : B.IsLocallyIso)
    {σ σ' : Splitting B} {e e' : cechCocycles U S.X₃.obj 1} (h : σ.IsQuotient e)
    (h' : σ'.IsQuotient e') :
    ((e - e' : cechCocycles U S.X₃.obj 1) : CechCochain U S.X₃.obj 1) ∈
      cechCoboundaries U S.X₃.obj 0 := by
  have hex (a b : J) (W : Opens X) (ha : W ≤ U a) (hb : W ≤ U b) :
      ∃ s : S.X₂.obj.obj (op W), ∀ (V : Opens X) (h : V ≤ W)
        (α : B.Hom a b V (h.trans ha) (h.trans hb)),
        S.X₂.obj.map (homOfLE h).op s = σ.val α - σ'.val α := by
    obtain ⟨s, hs⟩ := exists_section S.X₂ (W := W)
      (fun V h t ↦ ∃ α : B.Hom a b V (h.trans ha) (h.trans hb), t = σ.val α - σ'.val α)
      (by
        rintro V h _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
        rw [← B.act_diff α β, σ.val_act, σ'.val_act, sub_sub_sub_cancel_right])
      (by
        rintro V h V' h' _ ⟨α, rfl⟩
        exact ⟨B.res h' α, by rw [σ.val_res, σ'.val_res, map_sub]⟩)
      (fun x hx ↦ by
        obtain ⟨V, h, hxV, ⟨α⟩⟩ := hB.exists_hom a b ha hb x hx
        exact ⟨V, h, hxV, _, α, rfl⟩)
    exact ⟨s, fun V h α ↦ hs V h _ ⟨α, rfl⟩⟩
  choose q hq using hex
  let d : CechCochain U S.X₂.obj 1 := fun x ↦ q (x 0) (x 1) (cechOpen U x)
    (cechOpen_le U x 0) (cechOpen_le U x 1)
  have hd {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) :
      gr d a b ha hb = σ.val α - σ'.val α :=
    hq (![a, b] 0) (![a, b] 1) (cechOpen U ![a, b]) _ _ V (le_cechOpen_pair ha hb) α
  have hdd : cechD U S.X₂.obj 1 d = 0 := by
    refine cechD_eq_zero_of_gr d fun a b c W ha hb hc ↦ section_ext S.X₂ fun x hx ↦ ?_
    obtain ⟨V, h, hxV, ⟨α⟩⟩ := hB.exists_hom a b ha hb x hx
    obtain ⟨V', h', hxV', ⟨β⟩⟩ := hB.exists_hom b c (h.trans hb) (h.trans hc) x hxV
    refine ⟨V', h'.trans h, hxV', ?_⟩
    rw [map_add, map_gr, map_gr, map_gr, hd (B.res h' α), hd β, hd (B.comp (B.res h' α) β),
      σ.val_comp, σ'.val_comp]
    abel
  have hI := cechComplex_exactAt_of_injective S.X₂ U 0
  rw [cechComplex_exactAt_succ_iff] at hI
  obtain ⟨s, hs⟩ := hI d hdd
  refine mem_cechCoboundaries_iff.mpr ⟨cechCochainMap U S.g.hom 0 s, ?_⟩
  rw [cechD_cechCochainMap, hs]
  funext x
  refine section_ext S.X₃ fun p hp ↦ ?_
  obtain ⟨V, hV, hpV, ⟨α⟩⟩ := hB.exists_hom (x 0) (x 1) (cechOpen_le U x 0) (cechOpen_le U x 1) p hp
  refine ⟨V, hV, hpV, ?_⟩
  rw [apply_eq_gr (cechCochainMap U S.g.hom 1 d),
    apply_eq_gr (e - e' : cechCocycles U S.X₃.obj 1).1, map_gr, map_gr, gr_cechCochainMap, hd α,
    map_sub, ← h α, ← h' α]
  exact (gr_sub e.1 e'.1 _ _ _ _).symm

end Splitting

end Splitting

section GerbeClass

variable {X : TopCat.{u}}
  {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {J : Type w} {U : J → Opens X}

/-- A splitting of a band `B` of `F` over the injective hull of `F`. -/
abbrev InjSplitting (B : CechBand.{t} U F.obj) := Splitting (S := injSeq F) B

variable {B : CechBand.{t} U F.obj} {W : Opens X}

/-- III.6.3, III.6.4: the class in `H²(W, F)` of a family of locally isomorphic objects over a cover
of `W`. No isomorphisms over the whole overlaps are needed. -/
noncomputable def gerbeClass (hB : B.IsLocallyIso) (hW : ⨆ i, U i = W) : F.H' 2 W :=
  cechTwoConnecting (injSeq_shortExact F) U hW
    (Splitting.exists_isQuotient (S := injSeq F) hB
      (exists_splitting (S := injSeq F) B hB).some).choose

/-- The class can be computed with any splitting. -/
theorem gerbeClass_eq (hB : B.IsLocallyIso) (hW : ⨆ i, U i = W) (σ : InjSplitting B)
    (e : cechCocycles U (injSeq F).X₃.obj 1) (h : σ.IsQuotient e) :
    gerbeClass hB hW = cechTwoConnecting (injSeq_shortExact F) U hW e := by
  rw [gerbeClass, ← sub_eq_zero, ← map_sub, cechTwoConnecting_eq_zero_iff]
  exact Splitting.IsQuotient.sub_mem_cechCoboundaries (S := injSeq F) hB
    (Splitting.exists_isQuotient (S := injSeq F) hB
      (exists_splitting (S := injSeq F) B hB).some).choose_spec h

/-- The class is compatible with restriction to a finer cover of `W`. -/
theorem gerbeClass_refine (hB : B.IsLocallyIso) (hW : ⨆ i, U i = W) {κ : Type w₁} (τ : κ → J)
    (V : κ → Opens X) (hV : ∀ k, V k ≤ U (τ k)) (hVW : ⨆ k, V k = W) :
    gerbeClass (hB.reindex τ V hV) hVW = gerbeClass hB hW := by
  obtain ⟨σ⟩ := exists_splitting (S := injSeq F) B hB
  obtain ⟨e, he⟩ := σ.exists_isQuotient hB
  rw [gerbeClass_eq hB hW σ e he,
    gerbeClass_eq (hB.reindex τ V hV) hVW (σ.reindex τ V hV) _ (he.reindex τ V hV)]
  change H'δ _ W 1 (cechOneToH' _ V hVW _) = H'δ _ W 1 (cechOneToH' _ U hW e)
  rw [cechOneToH'_cechCocyclesRefine _ U hW τ hV hVW]

/-- III.6.3, "the cohomology class thus obtained does not depend on the covering considered": two
families of objects over two covers of `W`, all locally isomorphic, have the same class. -/
theorem gerbeClass_reindex_eq (B : CechBand.{t} U F.obj) {κ₁ : Type w₁} {κ₂ : Type w₂}
    {V₁ : κ₁ → Opens X} {V₂ : κ₂ → Opens X} {τ₁ : κ₁ → J} {τ₂ : κ₂ → J}
    {h₁ : ∀ k, V₁ k ≤ U (τ₁ k)} {h₂ : ∀ k, V₂ k ≤ U (τ₂ k)}
    (hB₁ : (B.reindex τ₁ V₁ h₁).IsLocallyIso) (hB₂ : (B.reindex τ₂ V₂ h₂).IsLocallyIso)
    (hV₁ : ⨆ k, V₁ k = W) (hV₂ : ⨆ k, V₂ k = W)
    (h₁₂ : ∀ k l x, x ∈ V₁ k → x ∈ V₂ l → ∃ (V : Opens X) (hk : V ≤ U (τ₁ k)) (hl : V ≤ U (τ₂ l)),
      x ∈ V ∧ Nonempty (B.Hom (τ₁ k) (τ₂ l) V hk hl))
    (h₂₁ : ∀ k l x, x ∈ V₁ k → x ∈ V₂ l → ∃ (V : Opens X) (hk : V ≤ U (τ₁ k)) (hl : V ≤ U (τ₂ l)),
      x ∈ V ∧ Nonempty (B.Hom (τ₂ l) (τ₁ k) V hl hk)) :
    gerbeClass hB₁ hV₁ = gerbeClass hB₂ hV₂ := by
  let τ : κ₁ ⊕ κ₂ → J := Sum.elim τ₁ τ₂
  let V : κ₁ ⊕ κ₂ → Opens X := Sum.elim V₁ V₂
  have hV : ∀ k, V k ≤ U (τ k) := by
    rintro (k | k)
    exacts [h₁ k, h₂ k]
  have hVW : ⨆ k, V k = W := by
    rw [iSup_sum]
    exact (congrArg₂ _ hV₁ hV₂).trans (sup_idem _)
  have hB : (B.reindex τ V hV).IsLocallyIso := by
    rintro (a | a) (b | b) x hxa hxb
    · exact hB₁ a b x hxa hxb
    · obtain ⟨O, ha, hb, hxO, ⟨α⟩⟩ := h₁₂ a b x hxa hxb
      exact ⟨O ⊓ (V₁ a ⊓ V₂ b), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right,
        ⟨hxO, hxa, hxb⟩, ⟨B.res inf_le_left α⟩⟩
    · obtain ⟨O, hb, ha, hxO, ⟨α⟩⟩ := h₂₁ b a x hxb hxa
      exact ⟨O ⊓ (V₂ a ⊓ V₁ b), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right,
        ⟨hxO, hxa, hxb⟩, ⟨B.res inf_le_left α⟩⟩
    · exact hB₂ a b x hxa hxb
  exact (gerbeClass_refine hB hVW Sum.inl V₁ (fun _ ↦ le_rfl) hV₁).trans
    (gerbeClass_refine hB hVW Sum.inr V₂ (fun _ ↦ le_rfl) hV₂).symm

/-- If there are isomorphisms over the overlaps, the class is the class of the cocycle `f_{ijk}`. -/
theorem obstructionClass_eq_gerbeClass (hB : B.IsLocallyIso) (α : B.Transitions)
    (hW : ⨆ i, U i = W) : obstructionClass α hW = gerbeClass hB hW := by
  obtain ⟨σ⟩ := exists_splitting (S := injSeq F) B hB
  obtain ⟨e, he⟩ := σ.exists_isQuotient hB
  rw [gerbeClass_eq hB hW σ e he]
  let b : CechCochain U (injSeq F).X₂.obj 1 := fun x ↦ σ.val (α x)
  have hgr (a d : J) {V : Opens X} (ha : V ≤ U a) (hd : V ≤ U d) :
      gr b a d ha hd = σ.val (tr α a d ha hd) := (σ.val_res _ _).symm
  refine cechTwoToH'Of_eq (injSeq_shortExact F) hW (b := b) ⟨?_, ?_⟩
  · funext x
    have h0 := cechOpen_le U x 0
    have h1 := cechOpen_le U x 1
    have h2 := cechOpen_le U x 2
    have hc := congrArg σ.val (act_cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2)
    rw [σ.val_act, σ.val_comp] at hc
    rw [cechD_one_apply, hgr, hgr, hgr, ← hc]
    change _ = (injSeq F).f.hom.app _ (cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2)
    abel
  · funext x
    rw [apply_eq_gr e.1, he (α x)]
    rfl

/-- The class vanishes if an object over an open containing `W` is locally isomorphic to the members
of the family. -/
theorem gerbeClass_eq_zero (B : CechBand.{t} U F.obj) {κ : Type w₁} {V : κ → Opens X}
    {τ : κ → J} {hτ : ∀ k, V k ≤ U (τ k)} (hB : (B.reindex τ V hτ).IsLocallyIso)
    (hVW : ⨆ k, V k = W) (s : J) (hs : W ≤ U s)
    (hss : (B.reindex (fun _ : PUnit.{1} ↦ s) (fun _ ↦ W) fun _ ↦ hs).IsLocallyIso)
    (h₁₂ : ∀ k x, x ∈ V k → ∃ (O : Opens X) (hk : O ≤ U (τ k)) (hl : O ≤ U s),
      x ∈ O ∧ Nonempty (B.Hom (τ k) s O hk hl))
    (h₂₁ : ∀ k x, x ∈ V k → ∃ (O : Opens X) (hk : O ≤ U (τ k)) (hl : O ≤ U s),
      x ∈ O ∧ Nonempty (B.Hom s (τ k) O hl hk)) :
    gerbeClass hB hVW = 0 := by
  rw [gerbeClass_reindex_eq B hB hss hVW iSup_const (fun k _ x hx _ ↦ h₁₂ k x hx)
    fun k _ x hx _ ↦ h₂₁ k x hx]
  obtain ⟨σ⟩ := exists_splitting (S := injSeq F) _ hss
  obtain ⟨e, he⟩ := σ.exists_isQuotient hss
  rw [gerbeClass_eq hss iSup_const σ e he, cechTwoConnecting_eq_zero_iff]
  have h0 : e.1 = 0 := by
    funext x
    have key := map_cechD_one e.1 (x 0) (x 1) (x 1) (cechOpen_le (fun _ ↦ W) x 0)
      (cechOpen_le (fun _ ↦ W) x 1) (cechOpen_le (fun _ ↦ W) x 1)
    rw [mem_cechCocycles_iff.mp e.2, sub_add_cancel] at key
    rw [apply_eq_gr e.1]
    exact key.symm.trans (map_zero _)
  rw [h0]
  exact zero_mem _

/-- III.6.3, formal part, without a condition on the overlaps: if `H¹(Uᵢ, F) = 0`, and local
isomorphisms between two objects that agree on the overlaps imply that the objects are isomorphic,
then the class vanishes iff there are isomorphisms over the overlaps that satisfy the cocycle
condition. -/
theorem gerbeClass_eq_zero_iff (hB : B.IsLocallyIso) (hW : ⨆ i, U i = W)
    (hU : ∀ i, Subsingleton (F.H' 1 (U i)))
    (hglue : ∀ (a b : J) (O : Opens X) (ha : O ≤ U a) (hb : O ≤ U b) {κ : Type u} (V : κ → Opens X)
      (hV : ∀ k, V k ≤ O) (_ : O ≤ ⨆ k, V k)
      (φ : ∀ k, B.Hom a b (V k) ((hV k).trans ha) ((hV k).trans hb)),
      (∀ (k l : κ) (V' : Opens X) (hk : V' ≤ V k) (hl : V' ≤ V l),
        B.res hk (φ k) = B.res hl (φ l)) → Nonempty (B.Hom a b O ha hb)) :
    gerbeClass hB hW = 0 ↔ ∃ β : B.Transitions, CocycleCondition β := by
  constructor
  · intro h
    obtain ⟨σ⟩ := exists_splitting (S := injSeq F) B hB
    obtain ⟨e, he⟩ := σ.exists_isQuotient hB
    rw [gerbeClass_eq hB hW σ e he, cechTwoConnecting_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := mem_cechCoboundaries_iff.mp h
    have hsurj : ∀ x : Fin 1 → J,
        Function.Surjective ((injSeq F).g.hom.app (op (cechOpen U x))) := by
      intro x
      have hx : x = fun _ ↦ x 0 := funext fun k ↦ by rw [Subsingleton.elim k 0]
      rw [hx, cechOpen_const]
      exact surjective_app_of_subsingleton_H'_one (injSeq_shortExact F) _ (hU _)
    choose s hs using fun x ↦ hsurj x (q x)
    have hgs : cechCochainMap U (injSeq F).g.hom 0
        (show CechCochain U (injSeq F).X₂.obj 0 from s) = q :=
      funext hs
    -- the corrected splitting has values in `F`
    let σ' := σ.sub s
    have hσ' {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) :
        (injSeq F).g.hom.app (op V) (σ'.val α) = 0 := by
      have h1 : (injSeq F).g.hom.app (op V)
          (zr (show CechCochain U (injSeq F).X₂.obj 0 from s) b hb -
          zr (show CechCochain U (injSeq F).X₂.obj 0 from s) a ha) = gr e.1 a b ha hb := by
        rw [← gr_cechD_zero, ← gr_cechCochainMap, ← cechD_cechCochainMap, hgs, hq]
      refine (map_sub _ _ _).trans ?_
      rw [h1, he α, sub_self]
    have hmono := (injSeq_shortExact F).mono_f
    have hinj (V : Opens X) : Function.Injective ((injSeq F).f.hom.app (op V)) :=
      Sheaf.app_injective_of_mono (injSeq F).f _
    have hfix {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} (α : B.Hom a b V ha hb) :
        ∃ β : B.Hom a b V ha hb, σ'.val β = 0 := by
      obtain ⟨g, hg⟩ := Sheaf.exists_app_eq_of_exact (injSeq_shortExact F).exact (σ'.val α) (hσ' α)
      refine ⟨B.act g α, ?_⟩
      rw [σ'.val_act]
      exact sub_eq_zero.mpr hg.symm
    have huniq {a b : J} {V : Opens X} {ha : V ≤ U a} {hb : V ≤ U b} {α β : B.Hom a b V ha hb}
        (hα : σ'.val α = 0) (hβ : σ'.val β = 0) : α = β := by
      have h2 := σ'.val_act (B.diff α β) α
      rw [B.act_diff, hα, hβ, zero_sub, eq_comm, neg_eq_zero] at h2
      have h3 : B.diff α β = 0 := hinj V (h2.trans (map_zero _).symm)
      rw [← B.act_diff α β, h3, B.act_zero]
    have hex (x : Fin 2 → J) : ∃ β : B.Hom (x 0) (x 1) (cechOpen U x) (cechOpen_le U x 0)
        (cechOpen_le U x 1), σ'.val β = 0 := by
      choose V hV hxV φ' using fun p : cechOpen U x ↦
        hB.exists_hom (x 0) (x 1) (cechOpen_le U x 0) (cechOpen_le U x 1) p.1 p.2
      choose φ hφ using fun p ↦ hfix (φ' p).some
      obtain ⟨β⟩ := hglue (x 0) (x 1) (cechOpen U x) (cechOpen_le U x 0) (cechOpen_le U x 1) V hV
        (fun p hp ↦ Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hxV ⟨p, hp⟩⟩) φ fun k l V' hk hl ↦ huniq
          (by rw [σ'.val_res, hφ, map_zero]) (by rw [σ'.val_res, hφ, map_zero])
      exact hfix β
    choose β hβ using hex
    have htr (a b : J) {V : Opens X} (ha : V ≤ U a) (hb : V ≤ U b) :
        σ'.val (tr (B := B) β a b ha hb) = 0 := by
      exact (σ'.val_res _ _).trans ((congrArg _ (hβ ![a, b])).trans (map_zero _))
    refine ⟨β, fun a b c V ha hb hc ↦ huniq ?_ (htr _ _ _ _)⟩
    rw [σ'.val_comp, htr, htr, add_zero]
  · rintro ⟨β, hβ⟩
    rw [← obstructionClass_eq_gerbeClass hB β hW]
    exact obstructionClass_eq_zero_of_cocycleCondition β hW hβ

end GerbeClass

end CechBand

end SGA.SGA1.ExposeIII
