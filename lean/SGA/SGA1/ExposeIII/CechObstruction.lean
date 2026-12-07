/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.Cech

/-!
# The Čech obstruction to gluing local objects (III.6.3, Remark III.6.4)

SGA 1 III.6.3 constructs the obstruction to the existence of a smooth lift `Xₙ₊₁` of a separated
`Xₙ` by a "small formal calculation": choose local lifts `Xⁱ` over an affine cover `(Uᵢ)` and
isomorphisms `f_{ji} : Xⁱ|U_{ij} ≅ Xʲ|U_{ij}`; the defect `f_{ijk}` of the cocycle condition is a
Čech `2`-cocycle with values in the sheaf `𝒢` of automorphisms; the `f_{ji}` can be corrected
into isomorphisms satisfying the cocycle condition if and only if this cocycle is a coboundary.
Remark III.6.4 observes that the argument is purely formal: it applies to any "category in
which objects exist locally, any two are locally isomorphic, and the automorphism sheaf is
commutative".

This file is that formal argument. A `CechBand U G` consists of local objects indexed by the
members `U i` of a family of opens of a space `X`, sets `Hom i j V` of isomorphisms between the
`i`-th and the `j`-th object over opens `V ≤ U i ⊓ U j`, with restriction and composition, and an
action of the sections `G(V)` of an abelian presheaf `G` on each `Hom i j V`, simply transitive
and compatible with restriction and with composition on both sides (that the
action commutes with composition on both sides is SGA's observation, after III.6.1, that the
identification of the automorphism sheaf with `𝒢` does not depend on the chosen isomorphism).

Given transition isomorphisms `α x : Hom (x 0) (x 1) (U_{x 0} ∩ U_{x 1})` for all pairs
`x : Fin 2 → ι`:

* `CechBand.cocycle`: the Čech `2`-cochain `c` with `α_{ac} = c_{abc} • (α_{ab} ≫ α_{bc})`, SGA's
  `f_{ijk}` (formula (3) of III.6.3);
* `CechBand.cechD_cocycle`: it is a Čech cocycle ("a small formal calculation left to the
  reader");
* `CechBand.cocycle_act`: changing the `α` by a `1`-cochain `h` changes `c` by `-dh`, so the
  class of `c` does not depend on the choices;
* `CechBand.exists_cocycleCondition_iff`: there are transition isomorphisms satisfying the
  cocycle condition (formula (1)) if and only if `c` is a coboundary (formula (4)); in that case
  they are obtained by correcting the `α` by the `1`-cochain (formula (2),
  `CechBand.cocycleCondition_act_of_cechD_eq`);
* `CechBand.exists_cocycleCondition_of_exactAt`: in particular such isomorphisms exist when the
  Čech complex of `G` is exact in degree `2`.

The geometric input (local lifts, their isomorphisms and the band `𝒢 = 𝔤 ⊗ gr^{n+1}`) and the
gluing are separate; see `LiftGluing.lean`.
-/

universe t w v u

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf

namespace SGA.SGA1.ExposeIII

/-- Remark III.6.4: local objects indexed by the members of a family of opens `U i` of a space,
with isomorphisms `Hom i j V` over opens `V ≤ U i ⊓ U j`, banded by an abelian presheaf `G`: the
sections of `G` over `V` act simply transitively on `Hom i j V`, compatibly with restriction and
with composition on both sides. Composition is written in diagrammatic order: `comp α β` is `α`
followed by `β`. The proofs of `V ≤ U i`, `V ≤ U j` are arguments of `Hom` (the `i`-th object
only exists over opens of `U i`). -/
structure CechBand {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
    (G : TopCat.Presheaf AddCommGrpCat.{v} X) where
  /-- The isomorphisms from the `i`-th to the `j`-th local object over an open `V ≤ U i ⊓ U j`. -/
  Hom (i j : ι) (V : Opens X) : V ≤ U i → V ≤ U j → Type t
  /-- Restriction to a smaller open. -/
  res {i j : ι} {V W : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} (h : W ≤ V) :
    Hom i j V hi hj → Hom i j W (h.trans hi) (h.trans hj)
  /-- Composition (diagrammatic order). -/
  comp {i j k : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} {hk : V ≤ U k} :
    Hom i j V hi hj → Hom j k V hj hk → Hom i k V hi hk
  /-- The action of the sections of the band. -/
  act {i j : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} :
    G.obj (op V) → Hom i j V hi hj → Hom i j V hi hj
  res_res {i j : ι} {V W W' : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} (h : W ≤ V) (h' : W' ≤ W)
    (α : Hom i j V hi hj) : res h' (res h α) = res (h'.trans h) α
  res_comp {i j k : ι} {V W : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} {hk : V ≤ U k} (h : W ≤ V)
    (α : Hom i j V hi hj) (β : Hom j k V hj hk) :
    res h (comp α β) = comp (res h α) (res h β)
  res_act {i j : ι} {V W : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} (h : W ≤ V)
    (g : G.obj (op V)) (α : Hom i j V hi hj) :
    res h (act g α) = act (G.map (homOfLE h).op g) (res h α)
  act_zero {i j : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} (α : Hom i j V hi hj) :
    act 0 α = α
  act_add {i j : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} (g g' : G.obj (op V))
    (α : Hom i j V hi hj) : act (g + g') α = act g (act g' α)
  comp_act {i j k : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} {hk : V ≤ U k}
    (g : G.obj (op V)) (α : Hom i j V hi hj) (β : Hom j k V hj hk) :
    comp (act g α) β = act g (comp α β)
  act_comp {i j k : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} {hk : V ≤ U k}
    (g : G.obj (op V)) (α : Hom i j V hi hj) (β : Hom j k V hj hk) :
    comp α (act g β) = act g (comp α β)
  comp_assoc {i j k l : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} {hk : V ≤ U k}
    {hl : V ≤ U l} (α : Hom i j V hi hj) (β : Hom j k V hj hk) (γ : Hom k l V hk hl) :
    comp (comp α β) γ = comp α (comp β γ)
  existsUnique_act {i j : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j}
    (α β : Hom i j V hi hj) : ∃! g : G.obj (op V), act g α = β

namespace CechBand

variable {X : TopCat.{u}} {ι : Type w} {U : ι → Opens X} {G : TopCat.Presheaf AddCommGrpCat.{v} X}
  (B : CechBand.{t} U G)

section Diff

variable {i j : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j}

/-- The difference of two isomorphisms over `V ≤ U i ⊓ U j`: the section `g` of the band with
`g • α = β`. -/
noncomputable def diff (α β : B.Hom i j V hi hj) : G.obj (op V) :=
  (B.existsUnique_act α β).exists.choose

lemma act_diff (α β : B.Hom i j V hi hj) : B.act (B.diff α β) α = β :=
  (B.existsUnique_act α β).exists.choose_spec

lemma eq_diff {α β : B.Hom i j V hi hj} {g : G.obj (op V)} (h : B.act g α = β) :
    g = B.diff α β :=
  (B.existsUnique_act α β).unique h (B.act_diff α β)

lemma act_injective (α : B.Hom i j V hi hj) :
    Function.Injective fun g : G.obj (op V) ↦ B.act g α :=
  fun _g g' h ↦ (B.eq_diff (α := α) (β := B.act g' α) h).trans
    (B.eq_diff (rfl : B.act g' α = B.act g' α)).symm

lemma act_neg_act (g : G.obj (op V)) (α : B.Hom i j V hi hj) : B.act (-g) (B.act g α) = α := by
  rw [← B.act_add, neg_add_cancel, B.act_zero]

end Diff

lemma comp_act_act {i j k : ι} {V : Opens X} {hi : V ≤ U i} {hj : V ≤ U j} {hk : V ≤ U k}
    (g g' : G.obj (op V)) (α : B.Hom i j V hi hj) (β : B.Hom j k V hj hk) :
    B.comp (B.act g α) (B.act g' β) = B.act (g + g') (B.comp α β) := by
  rw [B.comp_act, B.act_comp, B.act_add]

section Transitions

/-- Transition isomorphisms: for every pair `x = (x 0, x 1)` of indices, an isomorphism from the
`x 0`-th to the `x 1`-th object over `U_{x 0} ∩ U_{x 1}`. -/
abbrev Transitions :=
  ∀ x : Fin 2 → ι, B.Hom (x 0) (x 1) (cechOpen U x) (cechOpen_le U x 0) (cechOpen_le U x 1)

variable {B} (α : B.Transitions)

lemma le_cechOpen_pair {a b : ι} {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) :
    W ≤ cechOpen U ![a, b] :=
  le_iInf fun k ↦ by fin_cases k <;> assumption

/-- The transition isomorphism from the `a`-th to the `b`-th object, restricted to `W`. -/
noncomputable def tr (a b : ι) {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) : B.Hom a b W ha hb :=
  B.res (le_cechOpen_pair ha hb) (α ![a, b])

lemma res_tr (a b : ι) {W W' : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) (h : W' ≤ W) :
    B.res h (tr α a b ha hb) = tr α a b (h.trans ha) (h.trans hb) :=
  B.res_res _ _ _

/-- The value of the defect of the cocycle condition on the indices `a, b, c` over an open `W`
of `U_a ∩ U_b ∩ U_c`: the section `g` with `α_{ac} = g • (α_{ab} ≫ α_{bc})`. -/
noncomputable def cocycleAt (a b c : ι) {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b)
    (hc : W ≤ U c) : G.obj (op W) :=
  B.diff (B.comp (tr α a b ha hb) (tr α b c hb hc)) (tr α a c ha hc)

lemma act_cocycleAt (a b c : ι) {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) :
    B.act (cocycleAt α a b c ha hb hc) (B.comp (tr α a b ha hb) (tr α b c hb hc)) =
      tr α a c ha hc :=
  B.act_diff _ _

lemma map_cocycleAt (a b c : ι) {W W' : Opens X} (ha : W ≤ U a) (hb : W ≤ U b)
    (hc : W ≤ U c) (h : W' ≤ W) :
    G.map (homOfLE h).op (cocycleAt α a b c ha hb hc) =
      cocycleAt α a b c (h.trans ha) (h.trans hb) (h.trans hc) := by
  refine B.eq_diff ?_
  have := congrArg (B.res h) (act_cocycleAt α a b c ha hb hc)
  rwa [B.res_act, B.res_comp, res_tr, res_tr, res_tr] at this

lemma cocycleAt_congr {a b c a' b' c' : ι} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c')
    {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) (ha' : W ≤ U a')
    (hb' : W ≤ U b') (hc' : W ≤ U c') :
    cocycleAt α a b c ha hb hc = cocycleAt α a' b' c' ha' hb' hc' := by
  subst h₁ h₂ h₃
  rfl

/-- SGA's cocycle `f_{ijk}` (formula (3) of III.6.3), as a Čech `2`-cochain of `G`. -/
noncomputable def cocycle : CechCochain U G 2 := fun x ↦
  cocycleAt α (x 0) (x 1) (x 2) (cechOpen_le U x 0) (cechOpen_le U x 1) (cechOpen_le U x 2)

/-- The defect of the cocycle condition is a Čech `2`-cocycle (III.6.3: "a small formal
calculation left to the reader"). -/
theorem cechD_cocycle : cechD U G 2 (cocycle α) = 0 := by
  funext x
  set W := cechOpen U x
  have h0 : W ≤ U (x 0) := cechOpen_le U x 0
  have h1 : W ≤ U (x 1) := cechOpen_le U x 1
  have h2 : W ≤ U (x 2) := cechOpen_le U x 2
  have h3 : W ≤ U (x 3) := cechOpen_le U x 3
  -- the four faces, restricted to `W`
  have e0 : G.map (homOfLE (cechOpen_le_comp U x (Fin.succAbove 0))).op
      (cocycle α (x ∘ Fin.succAbove 0)) = cocycleAt α (x 1) (x 2) (x 3) h1 h2 h3 :=
    map_cocycleAt α _ _ _ _ _ _ _
  have e1 : G.map (homOfLE (cechOpen_le_comp U x (Fin.succAbove 1))).op
      (cocycle α (x ∘ Fin.succAbove 1)) = cocycleAt α (x 0) (x 2) (x 3) h0 h2 h3 :=
    map_cocycleAt α _ _ _ _ _ _ _
  have e2 : G.map (homOfLE (cechOpen_le_comp U x (Fin.succAbove 2))).op
      (cocycle α (x ∘ Fin.succAbove 2)) = cocycleAt α (x 0) (x 1) (x 3) h0 h1 h3 :=
    map_cocycleAt α _ _ _ _ _ _ _
  have e3 : G.map (homOfLE (cechOpen_le_comp U x (Fin.succAbove 3))).op
      (cocycle α (x ∘ Fin.succAbove 3)) = cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2 :=
    map_cocycleAt α _ _ _ _ _ _ _
  rw [cechD_apply, Fin.sum_univ_four, e0, e1, e2, e3]
  -- compute `α₀₃` in two ways
  set c123 := cocycleAt α (x 1) (x 2) (x 3) h1 h2 h3
  set c023 := cocycleAt α (x 0) (x 2) (x 3) h0 h2 h3
  set c013 := cocycleAt α (x 0) (x 1) (x 3) h0 h1 h3
  set c012 := cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2
  have key : c013 + c123 = c023 + c012 := by
    refine B.act_injective
      (B.comp (B.comp (tr α _ _ h0 h1) (tr α _ _ h1 h2)) (tr α _ _ h2 h3)) ?_
    dsimp only
    have A : B.act (c013 + c123)
        (B.comp (B.comp (tr α _ _ h0 h1) (tr α _ _ h1 h2)) (tr α _ _ h2 h3)) =
        tr α (x 0) (x 3) h0 h3 := by
      rw [B.comp_assoc, B.act_add, ← B.act_comp, act_cocycleAt, act_cocycleAt]
    have C : B.act (c023 + c012)
        (B.comp (B.comp (tr α _ _ h0 h1) (tr α _ _ h1 h2)) (tr α _ _ h2 h3)) =
        tr α (x 0) (x 3) h0 h3 := by
      rw [B.act_add, ← B.comp_act, act_cocycleAt, act_cocycleAt]
    rw [A, C]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul]
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [this]
  norm_num
  rw [show c123 + -c023 + c013 + -c012 = (c013 + c123) - (c023 + c012) by abel, key, sub_self]

/-- Transition isomorphisms satisfying the cocycle condition (formula (1) of III.6.3), on every
open of a triple intersection. -/
def CocycleCondition (β : B.Transitions) : Prop :=
  ∀ (a b c : ι) {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c),
    B.comp (tr β a b ha hb) (tr β b c hb hc) = tr β a c ha hc

lemma le_cechOpen_triple {a b c : ι} {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b)
    (hc : W ≤ U c) : W ≤ cechOpen U ![a, b, c] :=
  le_iInf fun k ↦ by fin_cases k <;> assumption

/-- A Čech `1`-cochain read on the pair `(a, b)` and restricted to `W`. -/
noncomputable def gr (g : CechCochain U G 1) (a b : ι) {W : Opens X} (ha : W ≤ U a)
    (hb : W ≤ U b) : G.obj (op W) :=
  G.map (homOfLE (le_cechOpen_pair ha hb)).op (g ![a, b])

omit B in
lemma map_gr (g : CechCochain U G 1) (a b : ι) {W W' : Opens X} (ha : W ≤ U a)
    (hb : W ≤ U b) (h : W' ≤ W) :
    G.map (homOfLE h).op (gr g a b ha hb) = gr g a b (h.trans ha) (h.trans hb) :=
  map_map_apply G _ _ _

omit B in
lemma gr_congr (g : CechCochain U G 1) {a b a' b' : ι} (h₁ : a = a') (h₂ : b = b')
    {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) (ha' : W ≤ U a') (hb' : W ≤ U b') :
    gr g a b ha hb = gr g a' b' ha' hb' := by
  subst h₁ h₂
  rfl

omit B in
/-- The Čech differential of a `1`-cochain: `(dg)_{x₀x₁x₂} = g_{x₁x₂} - g_{x₀x₂} + g_{x₀x₁}`. -/
lemma cechD_one_apply (g : CechCochain U G 1) (x : Fin 3 → ι) :
    cechD U G 1 g x = gr g (x 1) (x 2) (cechOpen_le U x 1) (cechOpen_le U x 2) -
      gr g (x 0) (x 2) (cechOpen_le U x 0) (cechOpen_le U x 2) +
      gr g (x 0) (x 1) (cechOpen_le U x 0) (cechOpen_le U x 1) := by
  have e0 : x ∘ Fin.succAbove 0 = ![x 1, x 2] := funext fun k ↦ by fin_cases k <;> rfl
  have e1 : x ∘ Fin.succAbove 1 = ![x 0, x 2] := funext fun k ↦ by fin_cases k <;> rfl
  have e2 : x ∘ Fin.succAbove 2 = ![x 0, x 1] := funext fun k ↦ by fin_cases k <;> rfl
  rw [cechD_apply, Fin.sum_univ_three, gr, gr, gr,
    map_apply_congr U G e0 _ (le_cechOpen_pair (cechOpen_le U x 1) (cechOpen_le U x 2)) g,
    map_apply_congr U G e1 _ (le_cechOpen_pair (cechOpen_le U x 0) (cechOpen_le U x 2)) g,
    map_apply_congr U G e2 _ (le_cechOpen_pair (cechOpen_le U x 0) (cechOpen_le U x 1)) g]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul, pow_one, neg_smul,
    one_smul]
  norm_num
  abel

omit B in
/-- `dg` read on `(a, b, c)` and restricted to `W`. -/
lemma map_cechD_one (g : CechCochain U G 1) (a b c : ι) {W : Opens X} (ha : W ≤ U a)
    (hb : W ≤ U b) (hc : W ≤ U c) :
    G.map (homOfLE (le_cechOpen_triple ha hb hc)).op (cechD U G 1 g ![a, b, c]) =
      gr g b c hb hc - gr g a c ha hc + gr g a b ha hb := by
  rw [cechD_one_apply, map_add, map_sub, map_gr, map_gr, map_gr]
  rfl

lemma map_cocycle_triple (a b c : ι) {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b)
    (hc : W ≤ U c) :
    G.map (homOfLE (le_cechOpen_triple ha hb hc)).op (cocycle α ![a, b, c]) =
      cocycleAt α a b c ha hb hc :=
  map_cocycleAt α _ _ _ _ _ _ _

lemma tr_act (g : CechCochain U G 1) (a b : ι) {W : Opens X} (ha : W ≤ U a) (hb : W ≤ U b) :
    tr (fun x ↦ B.act (g x) (α x)) a b ha hb = B.act (gr g a b ha hb) (tr α a b ha hb) :=
  B.res_act _ _ _

/-- Formula (2) of III.6.3: if the cocycle `c` of `α` is the coboundary of `g`, correcting each
`α_{ab}` by `g_{ab}` gives transition isomorphisms satisfying the cocycle condition. -/
theorem cocycleCondition_act_of_cechD_eq (g : CechCochain U G 1)
    (hg : cechD U G 1 g = cocycle α) : CocycleCondition (fun x ↦ B.act (g x) (α x)) := by
  intro a b c W ha hb hc
  have hc' : cocycleAt α a b c ha hb hc = gr g b c hb hc - gr g a c ha hc + gr g a b ha hb := by
    rw [← map_cocycle_triple, ← map_cechD_one, hg]
  rw [tr_act, tr_act, tr_act, comp_act_act, ← act_cocycleAt α a b c ha hb hc, ← B.act_add, hc']
  congr 1
  abel

/-- The cocycle of corrected transitions: changing `α` by a `1`-cochain `h` changes its cocycle
by `-dh`. In particular the class of `cocycle α` modulo coboundaries does not depend on the
choice of the transition isomorphisms. -/
theorem cocycle_act (h : CechCochain U G 1) :
    cocycle (fun x ↦ B.act (h x) (α x)) = cocycle α - cechD U G 1 h := by
  funext x
  have h0 := cechOpen_le U x 0
  have h1 := cechOpen_le U x 1
  have h2 := cechOpen_le U x 2
  refine (B.eq_diff ?_).symm
  rw [Pi.sub_apply, cechD_one_apply, tr_act, tr_act, tr_act, comp_act_act, ← B.act_add,
    ← act_cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2, ← B.act_add]
  congr 1
  change cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2 - _ + _ = _
  abel

/-- If some transition isomorphisms `β` satisfy the cocycle condition, the cocycle of any `α` is
a coboundary: SGA's argument for the necessity in III.6.3, with `α = h • β`. -/
theorem exists_cechD_eq_of_cocycleCondition {β : B.Transitions} (hβ : CocycleCondition β) :
    ∃ g : CechCochain U G 1, cechD U G 1 g = cocycle α := by
  let h : CechCochain U G 1 := fun x ↦
    B.diff (β x) (α x)
  have hα : α = fun x ↦ B.act (h x) (β x) :=
    funext fun x ↦ (B.act_diff (β x) (α x)).symm
  have hcβ : cocycle β = 0 := by
    funext x
    refine (B.eq_diff ?_).symm
    rw [Pi.zero_apply, B.act_zero, hβ]
  refine ⟨-h, ?_⟩
  rw [hα, cocycle_act, hcβ, map_neg, zero_sub]

/-- III.6.3, formal part (Remark III.6.4): transition isomorphisms satisfying the cocycle
condition exist if and only if the cocycle of one (any) choice `α` of transition isomorphisms is
a Čech coboundary; they are then obtained from `α` by formula (2)
(`cocycleCondition_act_of_cechD_eq`). -/
theorem exists_cocycleCondition_iff :
    (∃ β : B.Transitions, CocycleCondition β) ↔
      ∃ g : CechCochain U G 1, cechD U G 1 g = cocycle α :=
  ⟨fun ⟨_, hβ⟩ ↦ exists_cechD_eq_of_cocycleCondition α hβ,
    fun ⟨g, hg⟩ ↦ ⟨_, cocycleCondition_act_of_cechD_eq α g hg⟩⟩

/-- If the Čech complex of `G` for the family `U` is exact in degree `2` (e.g. `H²(X, G) = 0` for
a cover satisfying Leray's condition), any transition isomorphisms can be corrected into
transition isomorphisms satisfying the cocycle condition. -/
theorem exists_cocycleCondition_of_exactAt (h : (cechComplex U G).ExactAt 2) :
    ∃ g : CechCochain U G 1, CocycleCondition (fun x ↦ B.act (g x) (α x)) := by
  obtain ⟨g, hg⟩ := (cechComplex_exactAt_succ_iff U G 1).mp h (cocycle α) (cechD_cocycle α)
  exact ⟨g, cocycleCondition_act_of_cechD_eq α g hg⟩

end Transitions

end CechBand

end SGA.SGA1.ExposeIII
