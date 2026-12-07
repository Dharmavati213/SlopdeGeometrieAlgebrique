/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoveringModule
import Mathlib.Topology.Covering.Basic

/-!
# Sections of `p_* p⁻¹ 𝒪_X` over an evenly covered open

Let `p : E → X` be a continuous map into a locally ringed space and `W ⊆ X` an open over which
`p` is trivial with discrete fibre `I`: a homeomorphism `p⁻¹(W) ≃ W × I` over `W`
(`LocallyRingedSpace.CoveringSheets`, obtained from `IsEvenlyCovered` by
`exists_coveringSheets_of_isEvenlyCovered`). For an open `V ⊆ W`, a family `(fᵢ)_{i ∈ I}` of
sections of `𝒪_X` over `V` gives the section `e ↦ (f_{i(e)})_{p(e)}` of `p_* p⁻¹ 𝒪_X` over
`V`, where `i(e)` is the sheet of `e`; this is an `𝒪_X(V)`-linear bijection
`CoveringSheets.trivEquiv : (I → 𝒪_X(V)) ≃ₗ coveringSections p V`, compatible with restriction
(`CoveringSheets.coveringRes_triv`). Surjectivity glues the restrictions of a section to the
sheets, by the sheaf property of `𝒪_X` (`exists_section_of_locally_germ`).

References: SGA 1 XII.4.6, XII.5.1; Stacks Project, Tag 01C6.
-/

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace Topology

noncomputable section

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{u}}

/-- A family of germs over an open `V` which is locally the family of germs of a section of
`𝒪_X` is the family of germs of a section of `𝒪_X` over `V`. -/
lemma exists_section_of_locally_germ (V : Opens X.carrier)
    (g : ∀ y : V, X.presheaf.stalk y.1)
    (hg : ∀ y : V, ∃ (U : Opens X.carrier) (_ : y.1 ∈ U) (s : X.presheaf.obj (op U)),
      ∀ (z : V) (hz : z.1 ∈ U), X.presheaf.germ U z.1 hz s = g z) :
    ∃ f : X.presheaf.obj (op V), ∀ y : V, X.presheaf.germ V y.1 y.2 f = g y := by
  choose U hyU s hs using hg
  let U' : V → Opens X.carrier := fun y ↦ U y ⊓ V
  let s' : ∀ y, X.presheaf.obj (op (U' y)) := fun y ↦
    X.presheaf.map (homOfLE (inf_le_left : U' y ≤ U y)).op (s y)
  have hs' (y : V) (z : X.carrier) (hz : z ∈ U' y) :
      X.presheaf.germ (U' y) z hz (s' y) = g ⟨z, hz.2⟩ := by
    rw [TopCat.Presheaf.germ_res_apply]
    exact hs y ⟨z, hz.2⟩ hz.1
  have hcover : V ≤ iSup U' := fun z hz ↦ Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hyU ⟨z, hz⟩, hz⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.obj U' s' := by
    intro i j
    refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun z hz ↦ ?_
    change X.presheaf.germ _ z hz (X.presheaf.map _ (s' i)) =
      X.presheaf.germ _ z hz (X.presheaf.map _ (s' j))
    simp only [s', TopCat.Presheaf.germ_res_apply]
    exact (hs' i z _).trans (hs' j z _).symm
  obtain ⟨f, hf, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U' V
    (fun y ↦ homOfLE inf_le_right) hcover s' hcompat
  refine ⟨f, fun y ↦ ?_⟩
  have h := congrArg (X.presheaf.germ (U' y) y.1 ⟨hyU y, y.2⟩) (hf y)
  change X.presheaf.germ _ y.1 _ (X.presheaf.map _ f) = _ at h
  rw [TopCat.Presheaf.germ_res_apply] at h
  rw [h, hs']

/-- Two germs at a point `z` of `V` agree at `y` when `z = y`. -/
lemma germ_eq_germ_of_eq {V : Opens X.carrier} {y z : X.carrier} (h : z = y) (hz : z ∈ V)
    (hy : y ∈ V) {s t : X.presheaf.obj (op V)}
    (hst : X.presheaf.germ V z hz s = X.presheaf.germ V z hz t) :
    X.presheaf.germ V y hy s = X.presheaf.germ V y hy t := by
  subst h
  exact hst

variable {E : Type u} [TopologicalSpace E] (p : C(E, X.carrier))

/-- Transport of the value of a germ-valued function along an equality of points of `E`. -/
lemma GermFun.stalkCast_apply {V : Opens X.carrier} (a : GermFun p V)
    {e₁ e₂ : p ⁻¹' (V : Set X.carrier)} (h : e₁ = e₂) (h' : p e₁.1 = p e₂.1) :
    (stalkCast h').hom (a e₁) = a e₂ := by
  subst h
  rfl

/-- A trivialization of `p` over an open `W ⊆ X` with discrete fibre `I`: a homeomorphism
`p⁻¹(W) ≃ W × I` over `W`. Its sheets are the sets `{e | i(e) = i}`. -/
structure CoveringSheets (I : Type u) [TopologicalSpace I] where
  /-- The evenly covered open. -/
  W : Opens X.carrier
  /-- The trivialization `p⁻¹(W) ≃ W × I`. -/
  H : p ⁻¹' (W : Set X.carrier) ≃ₜ ↥(W : Set X.carrier) × I
  fst_H : ∀ e, ((H e).1 : X.carrier) = p e

namespace CoveringSheets

variable {p} {I : Type u} [TopologicalSpace I] (D : CoveringSheets p I)

/-- The sheet `i(e)` of a point `e` of `p⁻¹(W)`. -/
def idx (e : E) (he : p e ∈ D.W) : I := (D.H ⟨e, he⟩).2

/-- The point of the sheet `i` over `y ∈ W`. -/
def sec (i : I) (y : X.carrier) (hy : y ∈ D.W) : E := (D.H.symm (⟨y, hy⟩, i)).1

lemma p_sec (i : I) (y : X.carrier) (hy : y ∈ D.W) : p (D.sec i y hy) = y := by
  have h := D.fst_H (D.H.symm (⟨y, hy⟩, i))
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

lemma p_sec_mem (i : I) (y : X.carrier) (hy : y ∈ D.W) : p (D.sec i y hy) ∈ D.W := by
  rw [p_sec]
  exact hy

lemma idx_sec (i : I) (y : X.carrier) (hy : y ∈ D.W) (h : p (D.sec i y hy) ∈ D.W) :
    D.idx (D.sec i y hy) h = i := by
  change (D.H (D.H.symm (⟨y, hy⟩, i))).2 = i
  rw [Homeomorph.apply_symm_apply]

lemma sec_idx (e : E) (he : p e ∈ D.W) : D.sec (D.idx e he) (p e) he = e := by
  have h1 : D.H ⟨e, he⟩ = (⟨p e, he⟩, D.idx e he) :=
    Prod.ext (Subtype.ext (D.fst_H _)) rfl
  change (D.H.symm (⟨p e, he⟩, D.idx e he)).1 = e
  rw [← h1, Homeomorph.symm_apply_apply]

lemma sec_congr (i : I) {y y' : X.carrier} (h : y = y') (hy : y ∈ D.W) (hy' : y' ∈ D.W) :
    D.sec i y hy = D.sec i y' hy' := by
  subst h
  rfl

/-- Two points of the fibre over `x ∈ W` on the same sheet are equal. -/
lemma eq_of_idx_eq {e e' : E} (h : p e = p e') (he : p e ∈ D.W) (he' : p e' ∈ D.W)
    (hidx : D.idx e he = D.idx e' he') : e = e' := by
  rw [← D.sec_idx e he, ← D.sec_idx e' he', hidx]
  exact D.sec_congr _ h _ _

variable [DiscreteTopology I]

/-- The sheets are open. -/
lemma isOpen_sheet (i : I) : IsOpen {e : E | ∃ he : p e ∈ D.W, D.idx e he = i} := by
  have hopen : IsOpen (p ⁻¹' (D.W : Set X.carrier)) := D.W.isOpen.preimage p.continuous
  have h : {e : E | ∃ he : p e ∈ D.W, D.idx e he = i} =
      Subtype.val '' ((fun e ↦ (D.H e).2) ⁻¹' {i}) := by
    ext e
    constructor
    · rintro ⟨he, hi⟩
      exact ⟨⟨e, he⟩, hi, rfl⟩
    · rintro ⟨e', hi, rfl⟩
      exact ⟨e'.2, hi⟩
  rw [h]
  exact hopen.isOpenMap_subtype_val _
    ((isOpen_discrete {i}).preimage (continuous_snd.comp D.H.continuous))

omit [DiscreteTopology I] in
/-- Points of `W` near `y` have their point on the sheet `i` in a given neighbourhood of the point
over `y`. -/
lemma exists_open_sec_mem (i : I) {y : X.carrier} (hy : y ∈ D.W) {O : Set E}
    (hO : O ∈ 𝓝 (D.sec i y hy)) :
    ∃ U : Opens X.carrier, y ∈ U ∧ U ≤ D.W ∧ ∀ z (hz : z ∈ D.W), z ∈ U → D.sec i z hz ∈ O := by
  have hc : Continuous fun z : (D.W : Set X.carrier) ↦ D.sec i z.1 z.2 :=
    continuous_subtype_val.comp (D.H.symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  have h1 := hc.continuousAt (x := ⟨y, hy⟩) |>.preimage_mem_nhds hO
  obtain ⟨u, hu, hsub⟩ := mem_nhds_subtype _ _ _ |>.mp h1
  obtain ⟨u', hu'u, hu'o, hyu'⟩ := mem_nhds_iff.mp hu
  refine ⟨⟨u', hu'o⟩ ⊓ D.W, ⟨hyu', hy⟩, inf_le_right, fun z hz hzU ↦ ?_⟩
  exact hsub (show (⟨z, hz⟩ : (D.W : Set X.carrier)) ∈ Subtype.val ⁻¹' u from
    hu'u (show z ∈ u' from hzU.1))

/-! ### Sections over an open of `W` -/

variable {V : Opens X.carrier} (hV : V ≤ D.W)

/-- The germ-valued function `e ↦ (f_{i(e)})_{p(e)}` attached to a family of sections over
`V ⊆ W`. -/
def trivFun (f : I → X.presheaf.obj (op V)) : GermFun p V :=
  fun e ↦ X.presheaf.germ V (p e.1) e.2 (f (D.idx e.1 (hV e.2)))

lemma isLocallyGerm_trivFun (f : I → X.presheaf.obj (op V)) :
    IsLocallyGerm p (D.trivFun hV f) := by
  intro e
  refine ⟨V, f (D.idx e.1 (hV e.2)), {e' : E | ∃ he : p e' ∈ D.W, D.idx e' he = D.idx e.1 (hV e.2)},
    (D.isOpen_sheet _).mem_nhds ⟨hV e.2, rfl⟩, fun e' he' ↦ ⟨e'.2, ?_⟩⟩
  obtain ⟨_, h⟩ := he'
  change X.presheaf.germ V (p e'.1) e'.2 (f (D.idx e'.1 (hV e'.2))) = _
  rw [h]

/-- The section `e ↦ (f_{i(e)})_{p(e)}` of `p_* p⁻¹ 𝒪_X` over `V ⊆ W`, as an `𝒪_X(V)`-linear
map. -/
def triv : (I → X.presheaf.obj (op V)) →ₗ[X.presheaf.obj (op V)] coveringSections p V where
  toFun f := ⟨D.trivFun hV f, D.isLocallyGerm_trivFun hV f⟩
  map_add' f g := Subtype.ext <| funext fun e ↦ by
    change X.presheaf.germ V (p e.1) e.2 (f _ + g _) = X.presheaf.germ V (p e.1) e.2 (f _) +
      X.presheaf.germ V (p e.1) e.2 (g _)
    exact map_add _ _ _
  map_smul' r f := Subtype.ext <| funext fun e ↦ by
    change X.presheaf.germ V (p e.1) e.2 (r * f _) = X.presheaf.germ V (p e.1) e.2 r *
      X.presheaf.germ V (p e.1) e.2 (f _)
    exact map_mul _ _ _

lemma triv_apply (f : I → X.presheaf.obj (op V)) (e : p ⁻¹' (V : Set X.carrier)) :
    (D.triv hV f).1 e = X.presheaf.germ V (p e.1) e.2 (f (D.idx e.1 (hV e.2))) :=
  rfl

lemma injective_triv : Function.Injective (D.triv hV) := by
  intro f g h
  funext i
  refine TopCat.Presheaf.section_ext X.sheaf V _ _ fun y hy ↦ ?_
  have he : p (D.sec i y (hV hy)) ∈ V := by
    rw [p_sec]
    exact hy
  have key := congrArg (fun a : coveringSections p V ↦ a.1 ⟨_, he⟩) h
  simp only [triv_apply, idx_sec] at key
  exact germ_eq_germ_of_eq (D.p_sec i y (hV hy)) he hy key

lemma surjective_triv : Function.Surjective (D.triv hV) := by
  intro a
  have hmem (i : I) (y : V) : p (D.sec i y.1 (hV y.2)) ∈ V := by
    rw [p_sec]
    exact y.2
  let g (i : I) (y : V) : X.presheaf.stalk y.1 :=
    (stalkCast (D.p_sec i y.1 (hV y.2))).hom (a.1 ⟨_, hmem i y⟩)
  have hg (i : I) : ∀ y : V, ∃ (U : Opens X.carrier) (_ : y.1 ∈ U) (s : X.presheaf.obj (op U)),
      ∀ (z : V) (hz : z.1 ∈ U), X.presheaf.germ U z.1 hz s = g i z := by
    intro y
    obtain ⟨W', s, O, hO, hs⟩ := a.2 ⟨_, hmem i y⟩
    obtain ⟨U, hyU, -, hU⟩ := D.exists_open_sec_mem i (hV y.2) hO
    obtain ⟨hyW', -⟩ := hs ⟨_, hmem i y⟩ (mem_of_mem_nhds hO)
    rw [p_sec] at hyW'
    refine ⟨U ⊓ W', ⟨hyU, hyW'⟩, X.presheaf.map (homOfLE inf_le_right).op s, fun z hz ↦ ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]
    obtain ⟨hzW', hz'⟩ := hs ⟨_, hmem i z⟩ (hU z.1 (hV z.2) hz.1)
    change _ = (stalkCast (D.p_sec i z.1 (hV z.2))).hom (a.1 ⟨_, hmem i z⟩)
    rw [hz', stalkCast_germ]
  choose f hf using fun i ↦ exists_section_of_locally_germ V (g i) (hg i)
  refine ⟨f, Subtype.ext <| funext fun e ↦ ?_⟩
  rw [triv_apply]
  refine (hf (D.idx e.1 (hV e.2)) ⟨p e.1, e.2⟩).trans ?_
  exact GermFun.stalkCast_apply p a.1
    (e₁ := ⟨_, hmem (D.idx e.1 (hV e.2)) ⟨p e.1, e.2⟩⟩) (e₂ := e)
    (Subtype.ext (D.sec_idx e.1 (hV e.2))) (D.p_sec _ _ _)

/-- **Sections of `p_* p⁻¹ 𝒪_X` over an open `V` of an evenly covered open**: families
`(fᵢ)_{i ∈ I}` of sections of `𝒪_X` over `V`, through `f ↦ (e ↦ (f_{i(e)})_{p(e)})`. -/
def trivEquiv : (I → X.presheaf.obj (op V)) ≃ₗ[X.presheaf.obj (op V)] coveringSections p V :=
  LinearEquiv.ofBijective (D.triv hV) ⟨D.injective_triv hV, D.surjective_triv hV⟩

lemma trivEquiv_apply (f : I → X.presheaf.obj (op V)) : D.trivEquiv hV f = D.triv hV f := rfl

/-- `trivEquiv` commutes with restriction. -/
lemma coveringRes_triv {V' : Opens X.carrier} (h : V' ≤ V) (f : I → X.presheaf.obj (op V)) :
    coveringRes p h (D.triv hV f) =
      D.triv (h.trans hV) (fun i ↦ X.presheaf.map (homOfLE h).op (f i)) := by
  refine Subtype.ext <| funext fun e ↦ ?_
  rw [coveringRes_apply_coe, triv_apply, triv_apply, TopCat.Presheaf.germ_res_apply]

/-- The value of `e ↦ (f_{i(e)})_{p(e)}` at a point `t` of the fibre over `x` is `(f_{i(t)})_x`. -/
lemma coveringEvalFibre_triv {x : X.carrier} (hx : x ∈ V) (t : p ⁻¹' {x})
    (f : I → X.presheaf.obj (op V)) (ht : p t.1 ∈ D.W) :
    coveringEvalFibre p hx t (D.triv hV f) = X.presheaf.germ V x hx (f (D.idx t.1 ht)) := by
  rw [coveringEvalFibre_apply, GermFun.evalFibre_apply, triv_apply, stalkCast_germ]

end CoveringSheets

/-- The trivialization of a covering map over an evenly covered neighbourhood of `x`. -/
lemma exists_coveringSheets_of_isEvenlyCovered {x : X.carrier} {I : Type u}
    [TopologicalSpace I] (h : IsEvenlyCovered p x I) :
    DiscreteTopology I ∧ ∃ D : CoveringSheets p I, x ∈ D.W := by
  obtain ⟨hI, U, hxU, hU, -, H, hH⟩ := h
  exact ⟨hI, ⟨⟨U, hU⟩, H, hH⟩, hxU⟩

end AlgebraicGeometry.LocallyRingedSpace
