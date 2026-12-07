/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.TorsorOfAction
import SGA.SGA1.ExposeIII.GerbeClass

/-!
# The torsor of a presheaf of sets with differences

Let `A` be a presheaf of commutative groups on a space `T`. A `DifferencePresheaf A` is a presheaf of
sets `P` in which any two sections `a`, `b` over `V` have a difference "`b - a`" in `A(V)`, such that
`P(V)` is empty or a principal homogeneous space under `A(V)`.

Let `lam : A ⟶ R` be a morphism to a sheaf of groups. The sheaf `DifferencePresheaf.sheaf` has as
sections the functions "`p ↦ x - p`" with values in `R`.

* `DifferencePresheaf.torsor`: if `P` has sections locally, this sheaf is a torsor under `R`.
* `toSheaf`: the map from `P` to this sheaf. It commutes with differences (`toSheaf_vadd`).
* `toSheaf_locally_injective`, `toSheaf_locally_surjective`: if `R` is the sheaf associated with `A`,
  then the torsor is the sheaf associated with `P`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace
open Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

variable {T : TopCat.{u}}

/-- A presheaf of sets in which any two sections over an open set have a difference in the presheaf of
groups `A`, and every set of sections is empty or a principal homogeneous space. -/
structure DifferencePresheaf (A : TopCat.Presheaf AddCommGrpCat.{u} T) where
  /-- The sections. -/
  obj : Opens T → Type u
  /-- Restriction. -/
  res : ∀ {V W : Opens T}, W ≤ V → obj V → obj W
  res_self : ∀ {V : Opens T} (p : obj V), res le_rfl p = p
  res_res : ∀ {V W W' : Opens T} (h : W ≤ V) (h' : W' ≤ W) (p : obj V),
    res h' (res h p) = res (h'.trans h) p
  /-- The difference `b - a`. -/
  diff : ∀ {V : Opens T}, obj V → obj V → A.obj (op V)
  diff_add : ∀ {V : Opens T} (a b c : obj V), diff a b + diff b c = diff a c
  eq_of_diff : ∀ {V : Opens T} (a b : obj V), diff a b = 0 → a = b
  exists_diff : ∀ {V : Opens T} (a : obj V) (g : A.obj (op V)), ∃ b, diff a b = g
  diff_res : ∀ {V W : Opens T} (h : W ≤ V) (a b : obj V),
    diff (res h a) (res h b) = A.map (homOfLE h).op (diff a b)

namespace DifferencePresheaf

variable {A : TopCat.Presheaf AddCommGrpCat.{u} T} (P : DifferencePresheaf A)

lemma diff_self {V : Opens T} (a : P.obj V) : P.diff a a = 0 := by
  simpa using P.diff_add a a a

lemma diff_neg {V : Opens T} (a b : P.obj V) : P.diff b a = -P.diff a b := by
  rw [eq_neg_iff_add_eq_zero, P.diff_add, P.diff_self]

variable (R : TopCat.Sheaf AddCommGrpCat.{u} T) (lam : A ⟶ R.obj)

lemma map_map (V W W' : Opens T) (h : W ≤ V) (h' : W' ≤ W) (g : R.obj.obj (op V)) :
    R.obj.map (homOfLE h').op (R.obj.map (homOfLE h).op g) = R.obj.map (homOfLE (h'.trans h)).op g := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma map_self (V : Opens T) (g : R.obj.obj (op V)) :
    R.obj.map (homOfLE (le_refl V)).op g = g :=
  TopCat.Presheaf.map_homOfLE_self_apply R.obj _ g

lemma lam_map {V W : Opens T} (h : W ≤ V) (g : A.obj (op V)) :
    lam.app (op W) (A.map (homOfLE h).op g) = R.obj.map (homOfLE h).op (lam.app (op V) g) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, lam.naturality]

/-- The sections of the torsor over `V`: functions "`p ↦ x - p`" on the sections of `P` over the open
subsets of `V`. -/
@[ext]
structure Sec (V : Opens T) where
  /-- The function "`p ↦ x - p`". -/
  val : ∀ W : Opens T, W ≤ V → P.obj W → R.obj.obj (op W)
  add : ∀ (W : Opens T) (hW : W ≤ V) (p p' : P.obj W),
    val W hW p' + lam.app (op W) (P.diff p p') = val W hW p
  res : ∀ (W W' : Opens T) (hW : W ≤ V) (h : W' ≤ W) (p : P.obj W),
    val W' (h.trans hW) (P.res h p) = R.obj.map (homOfLE h).op (val W hW p)

/-- The presheaf of sets of the torsor. -/
def presheaf : TopCat.Presheaf (Type u) T where
  obj V := Sec P R lam V.unop
  map i := ↾fun τ ↦
    { val := fun W hW p ↦ τ.val W (hW.trans i.unop.le) p
      add := fun W _ p p' ↦ τ.add W _ p p'
      res := fun W W' _ h p ↦ τ.res W W' _ h p }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma presheaf_map_val {V V' : Opens T} (h : V' ≤ V) (τ : Sec P R lam V) (W : Opens T) (hW : W ≤ V')
    (p : P.obj W) : (show Sec P R lam V' from (presheaf P R lam).map (homOfLE h).op τ).val W hW p =
      τ.val W (hW.trans h) p :=
  rfl

lemma isSheaf_presheaf : (presheaf P R lam).IsSheaf := by
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ ?_
  intro ι U sf hsf
  let sf' : ∀ i, Sec P R lam (U i) := sf
  have hcomp (i j : ι) (W : Opens T) (hi : W ≤ U i) (hj : W ≤ U j) (p : P.obj W) :
      (sf' i).val W hi p = (sf' j).val W hj p := by
    have h := hsf i j
    have h' := congrArg (fun τ : Sec P R lam (U i ⊓ U j) ↦ τ.val W (le_inf hi hj) p) h
    exact h'
  have hglue (W : Opens T) (hW : W ≤ iSup U) (p : P.obj W) : ∃! r : R.obj.obj (op W), ∀ i,
      R.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r =
        (sf' i).val (W ⊓ U i) inf_le_right (P.res inf_le_left p) := by
    refine TopCat.Sheaf.existsUnique_gluing' (C := AddCommGrpCat.{u}) R (fun i ↦ W ⊓ U i) W
      (fun i ↦ homOfLE inf_le_left) ?_ (fun i ↦ (sf' i).val (W ⊓ U i) inf_le_right
        (P.res inf_le_left p)) ?_
    · intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hW hx)
      exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
    · intro i j
      refine ((sf' i).res _ (W ⊓ U i ⊓ (W ⊓ U j)) inf_le_right inf_le_left _).symm.trans ?_
      refine Eq.trans ?_ ((sf' j).res _ (W ⊓ U i ⊓ (W ⊓ U j)) inf_le_right inf_le_right _)
      rw [P.res_res, P.res_res]
      exact hcomp i j _ _ _ _
  choose r hr hu using hglue
  have hr' (W : Opens T) (hW : W ≤ iSup U) (p : P.obj W) (i : ι) (W' : Opens T) (h : W' ≤ W)
      (h' : W' ≤ U i) : R.obj.map (homOfLE h).op (r W hW p) = (sf' i).val W' h' (P.res h p) := by
    have e := congrArg (R.obj.map (homOfLE (le_inf h h')).op) (hr W hW p i)
    rw [map_map] at e
    refine e.trans (((sf' i).res _ _ _ _ _).symm.trans ?_)
    rw [P.res_res]
  have hext (W : Opens T) (hW : W ≤ iSup U) (a b : R.obj.obj (op W))
      (h : ∀ i, R.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op a =
        R.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op b) : a = b := by
    refine TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{u}) R (fun i ↦ W ⊓ U i) W
      (fun i ↦ homOfLE inf_le_left) ?_ a b h
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hW hx)
    exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  let τ : Sec P R lam (iSup U) :=
    { val := fun W hW p ↦ r W hW p
      add := fun W hW p p' ↦ by
        refine hext W hW _ _ fun i ↦ ?_
        rw [map_add, hr, hr, ← lam_map, ← P.diff_res]
        exact (sf' i).add _ _ _ _
      res := fun W W' hW h p ↦ by
        refine hext W' (h.trans hW) _ _ fun i ↦ ?_
        rw [hr, map_map, P.res_res]
        exact (hr' W hW p i _ _ inf_le_right).symm }
  refine ⟨τ, fun i ↦ ?_, fun τ' hτ' ↦ ?_⟩
  · refine Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ ?_)
    change r W _ p = (sf' i).val W hW p
    have e := hr' W (hW.trans (le_iSup U i)) p i W le_rfl hW
    rwa [map_self, P.res_self] at e
  · refine Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ ?_)
    refine hu W hW p _ fun i ↦ ?_
    let τ'' : Sec P R lam (iSup U) := τ'
    have e := congrArg (fun σ : Sec P R lam (U i) ↦ σ.val (W ⊓ U i) inf_le_right
      (P.res inf_le_left p)) (hτ' i)
    exact (τ''.res W (W ⊓ U i) hW inf_le_left p).symm.trans e

/-- The sheaf of sets of the torsor. -/
def sheaf : TopCat.Sheaf (Type u) T := ⟨presheaf P R lam, isSheaf_presheaf P R lam⟩

/-- The action of `R`: `(x + g) - p = g + (x - p)`. -/
def act (V : Opens T) (g : R.obj.obj (op V)) (τ : Sec P R lam V) : Sec P R lam V where
  val W hW p := R.obj.map (homOfLE hW).op g + τ.val W hW p
  add W hW p p' := by rw [add_assoc, τ.add]
  res W W' hW h p := by rw [map_add, map_map, τ.res]

/-- The section of the torsor defined by a section of `P`. -/
def toSheaf (V : Opens T) (p₀ : P.obj V) : Sec P R lam V where
  val W hW p := lam.app (op W) (P.diff p (P.res hW p₀))
  add W hW p p' := by rw [← map_add, add_comm, P.diff_add]
  res W W' hW h p := by rw [← lam_map, ← P.diff_res, P.res_res]

lemma toSheaf_res {V V' : Opens T} (h : V' ≤ V) (p₀ : P.obj V) :
    toSheaf P R lam V' (P.res h p₀) = (presheaf P R lam).map (homOfLE h).op (toSheaf P R lam V p₀) := by
  refine Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ ?_)
  change lam.app (op W) (P.diff p (P.res hW (P.res h p₀))) = lam.app (op W) _
  rw [P.res_res]

/-- The map to the torsor commutes with differences. -/
lemma toSheaf_vadd {V : Opens T} (a b : P.obj V) :
    act P R lam V (lam.app (op V) (P.diff a b)) (toSheaf P R lam V a) = toSheaf P R lam V b := by
  refine Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ ?_)
  change R.obj.map (homOfLE hW).op (lam.app (op V) (P.diff a b)) +
    lam.app (op W) (P.diff p (P.res hW a)) = lam.app (op W) (P.diff p (P.res hW b))
  rw [← lam_map, ← map_add, ← P.diff_res, add_comm, P.diff_add]

lemma existsUnique_act (hne : ∀ x : T, ∃ V : Opens T, x ∈ V ∧ Nonempty (P.obj V)) (V : Opens T)
    (τ τ' : Sec P R lam V) : ∃! g, act P R lam V g τ = τ' := by
  have hd (W : Opens T) (hW : W ≤ V) (p p' : P.obj W) :
      τ'.val W hW p - τ.val W hW p = τ'.val W hW p' - τ.val W hW p' := by
    rw [← τ.add W hW p p', ← τ'.add W hW p p']
    abel
  let F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} := R
  have hext {g g' : R.obj.obj (op V)} (h : ∀ (W : Opens T) (hW : W ≤ V), P.obj W →
      R.obj.map (homOfLE hW).op g = R.obj.map (homOfLE hW).op g') : g = g' := by
    refine CechBand.section_ext F (W := V) fun x hx ↦ ?_
    obtain ⟨W, hxW, ⟨p⟩⟩ := hne x
    exact ⟨W ⊓ V, inf_le_right, ⟨hxW, hx⟩, h _ _ (P.res inf_le_left p)⟩
  obtain ⟨g, hg⟩ := CechBand.exists_section F (W := V)
    (fun W hW s ↦ ∀ (W' : Opens T) (h : W' ≤ W) (p : P.obj W'),
      R.obj.map (homOfLE h).op s = τ'.val W' (h.trans hW) p - τ.val W' (h.trans hW) p)
    (fun W hW s s' hs hs' ↦ CechBand.section_ext F fun x hx ↦ by
      obtain ⟨W', hxW, ⟨p⟩⟩ := hne x
      exact ⟨W' ⊓ W, inf_le_right, ⟨hxW, hx⟩, (hs _ _ (P.res inf_le_left p)).trans
        (hs' _ _ (P.res inf_le_left p)).symm⟩)
    (fun W hW W' h s hs W'' h' p ↦ (map_map R _ _ _ _ _ _).trans (hs W'' (h'.trans h) p))
    (fun x hx ↦ by
      obtain ⟨W, hxW, ⟨p⟩⟩ := hne x
      refine ⟨W ⊓ V, inf_le_right, ⟨hxW, hx⟩, τ'.val (W ⊓ V) inf_le_right (P.res inf_le_left p) -
        τ.val (W ⊓ V) inf_le_right (P.res inf_le_left p), fun W' h p' ↦ ?_⟩
      refine (map_sub _ _ _).trans ?_
      rw [← τ'.res, ← τ.res]
      exact hd _ _ _ _)
  refine ⟨g, Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ ?_), fun g' hg' ↦ ?_⟩
  · change R.obj.map (homOfLE hW).op g + τ.val W hW p = τ'.val W hW p
    rw [hg W hW (τ'.val W hW p - τ.val W hW p) fun W' h p' ↦ ?_, sub_add_cancel]
    refine (map_sub _ _ _).trans ?_
    rw [← τ'.res W W' hW h p, ← τ.res W W' hW h p]
    exact hd _ _ _ _
  · refine hext fun W hW p ↦ ?_
    have e := congrArg (fun σ : Sec P R lam V ↦ σ.val W hW p) hg'
    have e' : R.obj.map (homOfLE hW).op g' + τ.val W hW p = τ'.val W hW p := e
    rw [hg W hW (τ'.val W hW p - τ.val W hW p) fun W' h p' ↦ ?_, ← e', add_sub_cancel_right]
    refine (map_sub _ _ _).trans ?_
    rw [← τ'.res W W' hW h p, ← τ.res W W' hW h p]
    exact hd _ _ _ _

/-- The torsor under `R` of a presheaf of sets with differences that has sections locally. -/
def torsor (hne : ∀ x : T, ∃ V : Opens T, x ∈ V ∧ Nonempty (P.obj V)) : Torsor T R :=
  torsorOfAction R (sheaf P R lam) (fun V g τ ↦ act P R lam V g τ)
    (fun V τ ↦ Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ by
      change R.obj.map (homOfLE hW).op 0 + (show Sec P R lam V from τ).val W hW p = _
      rw [map_zero, zero_add]))
    (fun V g g' τ ↦ Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ by
      change R.obj.map (homOfLE hW).op (g + g') + _ = R.obj.map (homOfLE hW).op g +
        (R.obj.map (homOfLE hW).op g' + _)
      rw [map_add, add_assoc]))
    (fun V V' hle g τ ↦ Sec.ext (funext fun W ↦ funext fun hW ↦ funext fun p ↦ by
      change R.obj.map (homOfLE (hW.trans hle)).op g + _ =
        R.obj.map (homOfLE hW).op (R.obj.map (homOfLE hle).op g) + _
      rw [map_map]
      rfl))
    (fun V τ τ' ↦ existsUnique_act P R lam hne V τ τ')
    (fun y ↦ by
      obtain ⟨V, hy, ⟨p⟩⟩ := hne y
      exact ⟨V, hy, ⟨toSheaf P R lam V p⟩⟩)

/-- If `lam` is locally injective, two sections of `P` with the same image in the torsor are equal
locally. -/
lemma toSheaf_locally_injective
    (hinj : ∀ (V : Opens T) (g : A.obj (op V)), lam.app (op V) g = 0 → ∀ x ∈ V,
      ∃ (W : Opens T) (h : W ≤ V), x ∈ W ∧ A.map (homOfLE h).op g = 0)
    {V : Opens T} (a b : P.obj V) (h : toSheaf P R lam V a = toSheaf P R lam V b) (x : T)
    (hx : x ∈ V) : ∃ (W : Opens T) (h : W ≤ V), x ∈ W ∧ P.res h a = P.res h b := by
  have e := congrArg (fun σ : Sec P R lam V ↦ σ.val V le_rfl a) h
  have e' : lam.app (op V) (P.diff a (P.res le_rfl a)) = lam.app (op V) (P.diff a (P.res le_rfl b)) := e
  rw [P.res_self, P.res_self, P.diff_self, map_zero] at e'
  obtain ⟨W, hW, hxW, hW'⟩ := hinj V _ e'.symm x hx
  exact ⟨W, hW, hxW, P.eq_of_diff _ _ ((P.diff_res hW a b).trans hW')⟩

/-- If `lam` is locally surjective, a section of the torsor comes from `P` locally. -/
lemma toSheaf_locally_surjective
    (hsurj : ∀ (V : Opens T) (r : R.obj.obj (op V)), ∀ x ∈ V,
      ∃ (W : Opens T) (h : W ≤ V) (g : A.obj (op W)), x ∈ W ∧
        lam.app (op W) g = R.obj.map (homOfLE h).op r)
    (hne : ∀ x : T, ∃ V : Opens T, x ∈ V ∧ Nonempty (P.obj V))
    {V : Opens T} (τ : Sec P R lam V) (x : T) (hx : x ∈ V) :
    ∃ (W : Opens T) (h : W ≤ V) (p : P.obj W), x ∈ W ∧
      toSheaf P R lam W p = (presheaf P R lam).map (homOfLE h).op τ := by
  obtain ⟨V₁, hx₁, ⟨p⟩⟩ := hne x
  obtain ⟨W, hW, g, hxW, hg⟩ := hsurj (V₁ ⊓ V) (τ.val _ inf_le_right (P.res inf_le_left p)) x ⟨hx₁, hx⟩
  obtain ⟨b, hb⟩ := P.exists_diff (P.res (hW.trans inf_le_left) p) g
  refine ⟨W, hW.trans inf_le_right, b, hxW, Sec.ext (funext fun W' ↦ funext fun hW' ↦ funext fun q ↦ ?_)⟩
  change lam.app (op W') (P.diff q (P.res hW' b)) = τ.val W' _ q
  have e : R.obj.map (homOfLE hW').op (lam.app (op W) g) =
      τ.val W' (hW'.trans (hW.trans inf_le_right)) (P.res (hW'.trans (hW.trans inf_le_left)) p) := by
    rw [hg, map_map, ← τ.res, P.res_res]
  rw [← τ.add W' _ q (P.res (hW'.trans (hW.trans inf_le_left)) p), ← e, ← hb, ← lam_map, ← map_add,
    ← P.diff_res, P.res_res, add_comm, P.diff_add]

end DifferencePresheaf

end SGA.SGA1.ExposeIII
