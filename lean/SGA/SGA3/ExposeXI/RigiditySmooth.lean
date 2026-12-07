/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.NearCentralizers

/-!
# SGA 3, Exposé IX, 5.1–5.3 and 5.6 b) over any base, for a smooth group

Let `G` be a smooth and separated group scheme over any scheme `S`, and `H` a group of multiplicative type. `SGA.SGA3.ExposeIX.RigiditySeparated` has
these results for `S` locally noetherian. Here the base is any scheme, and `H` need not be of finite type; but `G` is smooth.

* `exists_agreeOver_of_smooth`: 5.1. Two homomorphisms `u, v : H ⟶ G` that agree over the fibre at `s`, where they are central, agree near `s`.
* `isClopen_agree_of_smooth`: 5.3, first part. The points `s` with `u_s = v_s` form an open and closed subset.
* `agreeOver_of_forall_smooth`: 5.3, second part. If `u_s = v_s` for all `s` in the image of `P`, then `u` and `v` agree over `P`.
* `exists_trivialOver_of_smooth`: 5.2. A homomorphism that is trivial over the fibre at `s` is trivial near `s`.
* `isClopen_trivial_of_smooth`, `trivialOver_of_forall_smooth`: 5.3 for the trivial homomorphism, as in SGA.
* `isCentralHom_of_forall_smooth`: 5.6 b). A homomorphism which is central over all fibres is central.

The proof is the one of XI §4 for the trivial subgroup `H'` of `H`: every point of `G` commutes with the trivial homomorphism.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)} {u v : H ⟶ G}

variable (H) in
/-- The trivial homomorphism from a trivial group. -/
noncomputable abbrev fromTrivialGroup : Grp.mk (diagonalizableGroup S PUnit.{u + 1}) ⟶ H := trivialHom _ H

lemma comp_fromTrivialGroup (u : H ⟶ G) {T : Over S} (x : T ⟶ (Grp.mk (diagonalizableGroup S PUnit.{u + 1})).X) :
    x ≫ (fromTrivialGroup H ≫ u).hom.hom = 1 := by
  refine (Category.assoc x _ u.hom.hom).symm.trans ?_
  rw [comp_trivialHom]
  exact MonObj.one_comp _

variable (hH : IsMultiplicativeType H) [Smooth G.X.hom] [IsSeparated G.X.hom]

include hH in
/-- IX 5.1 for a smooth and separated group `G` over any base: if `u` and `v` agree over the fibre at `s`, and `u` is central there, they agree over a
neighbourhood of `s`. (SGA: `H` is of finite type, and `G` is of finite presentation.) -/
theorem exists_agreeOver_of_smooth (s : S) (hs : AgreeOver u v (fibreOver s)) (hu : CentralOver u (fibreOver s)) :
    ∃ W : S.Opens, s ∈ W ∧ AgreeOver u v (Over.mk W.ι) := by
  have hT : IsMultiplicativeType (Grp.mk (diagonalizableGroup S PUnit.{u + 1})) := isMultiplicativeType_diagonalizableGroup S _
  refine exists_agreeOver_of_centralizersAgreeNear hH hT (fromTrivialGroup H) u v s ?_ hs
    (centralizersAgreeNear_of_fibre hH hT (fromTrivialGroup H) u s fun Z z g _ ↦ ?_)
  · refine Grp.hom_ext _ _ ?_
    have h1 := comp_fromTrivialGroup u (𝟙 _)
    have h2 := comp_fromTrivialGroup v (𝟙 _)
    rw [Category.id_comp] at h1 h2
    exact h1.trans h2.symm
  · rw [mem_transporter_iff]
    intro W f x
    have h := hu (f ≫ z) x (f ≫ g)
    rw [h.eq, mul_inv_cancel_right]

include hH in
/-- IX 5.3, first part, for a smooth and separated group `G` over any base: the points `s` with `u_s = v_s` form an open and closed subset, if `u_s` is
central at these points. -/
theorem isClopen_agree_of_smooth (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) :
    IsClopen {s : S | AgreeOver u v (fibreOver s)} := by
  refine ⟨isClosed_agree u v hH, isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_⟩
  obtain ⟨U, hsU, hU⟩ := exists_agreeOver_of_smooth hH s hs (hu s hs)
  refine ⟨U, fun t ht ↦ ?_, U.isOpen, hsU⟩
  exact (agreeOver_fibre_iff (Over.mk U.ι) ⟨t, ht⟩).mp (hU.of_hom (Over.homMk (U.toScheme.fromSpecResidueField ⟨t, ht⟩) rfl))

include hH in
/-- IX 5.3, second part, for two homomorphisms to a smooth and separated group `G` over any base: `u` and `v` agree over every scheme `P` whose image lies in the
subset where `u_s = v_s`. -/
theorem agreeOver_of_forall_smooth (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) (P : Over S)
    (hP : ∀ p : P.left, AgreeOver u v (fibreOver (P.hom p))) : AgreeOver u v P := by
  refine AgreeOver.of_openCover fun p ↦ ?_
  obtain ⟨U, hsU, hU⟩ := exists_agreeOver_of_smooth hH (P.hom p) (hP p) (hu _ (hP p))
  refine ⟨P.hom ⁻¹ᵁ U, hsU, hU.of_hom (Over.homMk (P.hom ∣_ U) ?_)⟩
  exact morphismRestrict_ι P.hom U

include hH in
/-- IX 5.3, first part, for a smooth and separated group `G` over any base: the points `s` such that `u_s` is trivial form an open and
closed subset. -/
theorem isClopen_trivial_of_smooth (u : H ⟶ G) : IsClopen {s : S | TrivialOver u (fibreOver s)} := by
  have h := isClopen_agree_of_smooth (u := trivialHom H G) (v := u) hH fun _ _ ↦ centralOver_trivialHom _
  convert h using 2
  ext s
  exact ⟨AgreeOver.symm, AgreeOver.symm⟩

include hH in
/-- IX 5.3, second part, for a smooth and separated group `G` over any base: `u` is trivial over the schemes whose image lies in the
subset where `u_s` is trivial. -/
theorem trivialOver_of_forall_smooth (u : H ⟶ G) (P : Over S) (hP : ∀ p : P.left, TrivialOver u (fibreOver (P.hom p))) : TrivialOver u P :=
  (agreeOver_of_forall_smooth (u := trivialHom H G) (v := u) hH (fun _ _ ↦ centralOver_trivialHom _) P fun p ↦ (hP p).symm).symm

include hH in
/-- IX 5.2 for a smooth and separated group `G` over any base: a homomorphism which is trivial over the fibre at `s` is trivial over a neighbourhood of
`s`. (SGA: `H` is of finite type, and `G` is of finite presentation.) -/
theorem exists_trivialOver_of_smooth (u : H ⟶ G) (s : S) (hs : TrivialOver u (fibreOver s)) : ∃ W : S.Opens, s ∈ W ∧ TrivialOver u (Over.mk W.ι) := by
  obtain ⟨W, hW, h⟩ := exists_agreeOver_of_smooth (u := trivialHom H G) (v := u) hH s hs.symm (centralOver_trivialHom _)
  exact ⟨W, hW, h.symm⟩

include hH in
/-- IX 5.6 b) for a smooth and separated group `G` over any base: a homomorphism `u : H ⟶ G` which is central over all fibres is central. (SGA: `H` is
of finite type, and `G` is of finite presentation.) -/
theorem isCentralHom_of_forall_smooth (u : H ⟶ G) (hu : ∀ s, CentralOver u (fibreOver s)) : IsCentralHom u := by
  obtain ⟨C, c, hc, hC, hCiff⟩ := exists_transporter hH u u
  -- every point of `G` has a neighbourhood which is contained in the centralizer
  have hfp : LocallyOfFinitePresentation c.left := by
    have : LocallyOfFinitePresentation (c.left ≫ G.X.hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp _ G.X.hom
  have hflat : Flat (c.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have hlocal (g : G.X.left) : ∃ O : G.X.left.Opens, g ∈ O ∧ ∃ k : (O : Scheme.{u}) ⟶ C.left, k ≫ c.left = O.ι := by
    refine exists_opens_factor G.X.hom c.left g (G.X.hom g) rfl fun T a b hab ↦ ?_
    let a' : Over.mk (a ≫ G.X.hom) ⟶ G.X := Over.homMk a rfl
    obtain ⟨z⟩ := nonempty_hom_fibreOver (Z := Over.mk (a ≫ G.X.hom)) b hab.symm
    obtain ⟨x, hx⟩ := (hCiff a').mp ((mem_transporter_iff u u a').mpr fun W f x ↦ by
      rw [(hu _ (f ≫ z) x (f ≫ a')).eq, mul_inv_cancel_right])
    exact ⟨x.left, congrArg CommaMorphism.left hx⟩
  -- so the centralizer is all of `G`
  have hiso : IsIso c.left := by
    choose O hgO k hk using hlocal
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u}) O
      (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hgO z⟩)).mpr fun z ↦ ?_
    have hsq := isPullback_morphismRestrict c.left (O z)
    let t : (O z : Scheme.{u}) ⟶ (c.left ⁻¹ᵁ O z : Scheme.{u}) := hsq.lift (𝟙 _) (k z) (by rw [Category.id_comp, hk])
    have h1 : t ≫ (c.left ∣_ O z) = 𝟙 _ := hsq.lift_fst _ _ _
    have hm : Mono (c.left ∣_ O z) := inferInstance
    exact ⟨t, by rw [← cancel_mono (c.left ∣_ O z), Category.assoc, h1, Category.comp_id, Category.id_comp], h1⟩
  have hiso' : IsIso c := by
    have : IsIso ((Over.forget S).map c) := hiso
    exact isIso_of_reflects_iso c (Over.forget S)
  intro T x g
  have h1 := (mem_transporter_iff u u g).mp ((hCiff g).mpr ⟨g ≫ inv c, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩) (𝟙 T) x
  rw [Category.id_comp] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

end SGA.SGA3.ExposeXI
