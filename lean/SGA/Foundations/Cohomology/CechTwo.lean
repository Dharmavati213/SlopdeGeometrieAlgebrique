/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechOne

/-!
# The class in `H²` of a Čech `2`-cocycle

Let `U : ι → Opens X` be a family of opens with union `W` and `F` an abelian sheaf on `X`. This
file defines a natural additive map `Ž²(U, F) → H²(W, F)` from Čech `2`-cocycles to sheaf
cohomology (`TopCat.Sheaf.cechTwoToH'`), for a family indexed by any type and with no condition on
the intersections. It kills Čech coboundaries (`cechTwoToH'_cechD`) and is compatible with
refinements (`cechTwoToH'_cechRefine`). If `H¹(Uᵢ, F) = 0` for every member `Uᵢ`, its kernel is
exactly the group of Čech coboundaries (`cechTwoToH'_eq_zero_iff`).

The map is defined by embedding `F` into an injective sheaf, `0 → F → I → Q → 0`: a `2`-cocycle `c`
of `F` is `d b` for a `1`-cochain `b` of `I` (the Čech complex of `I` is exact), the image of `b` in
`Q` is a `1`-cocycle, and `c` is sent to the image of its class in `H¹(W, Q)`
(`SGA.Foundations.Cohomology.CechOne`) under the connecting map `H¹(W, Q) → H²(W, F)`.

This is the degree `2` part of the map from Čech to sheaf cohomology (Stacks Project, Tag 01EQ);
the kernel statement is a case of the Čech-to-cohomology spectral sequence. For a finite cover with
acyclic intersections the groups themselves are identified in
`SGA.Foundations.Cohomology.CechComparison`; the comparison of the two maps is not made.
-/

universe w' w v u

open CategoryTheory Limits TopologicalSpace Opposite Abelian TopCat.Presheaf

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

section Lift

variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  {ι : Type w} {U : ι → Opens X}

/-- Given a short complex `0 → F → I → Q → 0` of abelian sheaves, the pair of a `1`-cochain `b` of
`I` and a `1`-cocycle `e` of `Q` *lifts* the Čech `2`-cochain `c` of `F` if `d b = c` in `I` and the
image of `b` in `Q` is `e`. -/
structure IsCechTwoLift (c : CechCochain U S.X₁.obj 2) (b : CechCochain U S.X₂.obj 1)
    (e : cechCocycles U S.X₃.obj 1) : Prop where
  cechD_eq : cechD U S.X₂.obj 1 b = cechCochainMap U S.f.hom 2 c
  cechCochainMap_eq : cechCochainMap U S.g.hom 1 b = e

lemma IsCechTwoLift.add {c c' : CechCochain U S.X₁.obj 2} {b b' : CechCochain U S.X₂.obj 1}
    {e e' : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift c b e) (h' : IsCechTwoLift c' b' e') :
    IsCechTwoLift (c + c') (b + b') (e + e') :=
  ⟨by rw [map_add, map_add, h.cechD_eq, h'.cechD_eq],
    by rw [map_add, h.cechCochainMap_eq, h'.cechCochainMap_eq]; rfl⟩

lemma IsCechTwoLift.sub {c c' : CechCochain U S.X₁.obj 2} {b b' : CechCochain U S.X₂.obj 1}
    {e e' : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift c b e) (h' : IsCechTwoLift c' b' e') :
    IsCechTwoLift (c - c') (b - b') (e - e') :=
  ⟨by rw [map_sub, map_sub, h.cechD_eq, h'.cechD_eq],
    by rw [map_sub, h.cechCochainMap_eq, h'.cechCochainMap_eq]; rfl⟩

variable (U) in
lemma isCechTwoLift_zero : IsCechTwoLift (S := S) (U := U) 0 0 0 :=
  ⟨by rw [map_zero, map_zero], by rw [map_zero]; rfl⟩

/-- The coboundary of a `1`-cochain `a` of `F` is lifted by the image of `a` in `I` and `0`. -/
lemma isCechTwoLift_cechD (a : CechCochain U S.X₁.obj 1) :
    IsCechTwoLift (cechD U S.X₁.obj 1 a) (cechCochainMap U S.f.hom 1 a) 0 :=
  ⟨cechD_cechCochainMap U S.f.hom a, by rw [cechCochainMap_g_f]; rfl⟩

/-- Every Čech `2`-cocycle of `F` has a lift when `I` is injective. -/
lemma exists_isCechTwoLift [Injective S.X₂] (c : CechCochain U S.X₁.obj 2)
    (hc : cechD U S.X₁.obj 2 c = 0) : ∃ b e, IsCechTwoLift c b e := by
  have hI := cechComplex_exactAt_of_injective S.X₂ U 1
  rw [cechComplex_exactAt_succ_iff] at hI
  obtain ⟨b, hb⟩ := hI (cechCochainMap U S.f.hom 2 c) (by rw [cechD_cechCochainMap, hc, map_zero])
  exact ⟨b, ⟨cechCochainMap U S.g.hom 1 b, mem_cechCocycles_iff.mpr
    (by rw [cechD_cechCochainMap, hb, cechCochainMap_g_f])⟩, hb, rfl⟩

/-- If `(b, e)` lifts the zero cochain and `I` is injective, then `e` is a coboundary. -/
lemma IsCechTwoLift.mem_cechCoboundaries_of_zero [Injective S.X₂] {b : CechCochain U S.X₂.obj 1}
    {e : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift 0 b e) :
    (e : CechCochain U S.X₃.obj 1) ∈ cechCoboundaries U S.X₃.obj 0 := by
  have hI := cechComplex_exactAt_of_injective S.X₂ U 0
  rw [cechComplex_exactAt_succ_iff] at hI
  obtain ⟨a, ha⟩ := hI b (by rw [h.cechD_eq, map_zero])
  refine mem_cechCoboundaries_iff.mpr ⟨cechCochainMap U S.g.hom 0 a, ?_⟩
  rw [cechD_cechCochainMap, ha, h.cechCochainMap_eq]

/-- If `0 → F → I → Q → 0` is short exact, `I → Q` is onto over every `Uᵢ`, and `(b, e)` lifts `c`
with `e` a coboundary, then `c` is a coboundary. -/
lemma IsCechTwoLift.mem_cechCoboundaries (hS : S.ShortExact)
    (hsurj : ∀ i, Function.Surjective (S.g.hom.app (op (U i)))) {c : CechCochain U S.X₁.obj 2}
    {b : CechCochain U S.X₂.obj 1} {e : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift c b e)
    (he : (e : CechCochain U S.X₃.obj 1) ∈ cechCoboundaries U S.X₃.obj 0) :
    c ∈ cechCoboundaries U S.X₁.obj 1 := by
  obtain ⟨q, hq⟩ := mem_cechCoboundaries_iff.mp he
  have hsurj' : ∀ x : Fin 1 → ι, Function.Surjective (S.g.hom.app (op (cechOpen U x))) := by
    intro x
    have hx : x = fun _ ↦ x 0 := funext fun k ↦ by rw [Subsingleton.elim k 0]
    rw [hx, cechOpen_const]
    exact hsurj _
  choose a ha using fun x ↦ hsurj' x (q x)
  have hga : cechCochainMap U S.g.hom 0 (show CechCochain U S.X₂.obj 0 from a) = q := funext ha
  have hg : cechCochainMap U S.g.hom 1 (b - cechD U S.X₂.obj 0 a) = 0 := by
    rw [map_sub, h.cechCochainMap_eq, ← cechD_cechCochainMap, hga, hq, sub_self]
  obtain ⟨a', ha'⟩ := exists_cechCochainMap_eq hS U 1 _ hg
  refine mem_cechCoboundaries_iff.mpr ⟨a', cechCochainMap_injective hS U 2 ?_⟩
  rw [← cechD_cechCochainMap, ha', map_sub, cechD_cechD, sub_zero, h.cechD_eq]

/-- Lifts are natural in the short complex. -/
lemma IsCechTwoLift.map
    {S₂ : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (ψ : S ⟶ S₂) {c : CechCochain U S.X₁.obj 2} {b : CechCochain U S.X₂.obj 1}
    {e : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift c b e) :
    IsCechTwoLift (cechCochainMap U ψ.τ₁.hom 2 c) (cechCochainMap U ψ.τ₂.hom 1 b)
      (cechCocyclesMap U ψ.τ₃.hom 1 e) := by
  refine ⟨?_, ?_⟩
  · rw [cechD_cechCochainMap, h.cechD_eq]
    funext x
    exact (congrArg (fun f ↦ f.hom.app _ (c x)) ψ.comm₁₂).symm
  · have e : cechCochainMap U S₂.g.hom 1 (cechCochainMap U ψ.τ₂.hom 1 b) =
        cechCochainMap U ψ.τ₃.hom 1 (cechCochainMap U S.g.hom 1 b) :=
      funext fun x ↦ congrArg (fun f ↦ f.hom.app _ (b x)) ψ.comm₂₃
    rw [e, h.cechCochainMap_eq, coe_cechCocyclesMap]

/-- Lifts are compatible with refinements. -/
lemma IsCechTwoLift.cechRefine {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) {c : CechCochain U S.X₁.obj 2}
    {b : CechCochain U S.X₂.obj 1} {e : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift c b e) :
    IsCechTwoLift (cechRefine S.X₁.obj τ hτ 2 c) (cechRefine S.X₂.obj τ hτ 1 b)
      (cechCocyclesRefine S.X₃.obj τ hτ 1 e) :=
  ⟨by rw [cechD_cechRefine, h.cechD_eq, cechRefine_cechCochainMap],
    by rw [cechRefine_cechCochainMap, h.cechCochainMap_eq, coe_cechCocyclesRefine]⟩

end Lift

variable [HasExt.{w'} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

section CechTwo

variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) {ι : Type w} (U : ι → Opens X) {W : Opens X} (hW : ⨆ i, U i = W)
  [Injective S.X₂]

/-- The class in `H²(W, F)` of a `1`-cocycle of `Q`, for `0 → F → I → Q → 0`. -/
noncomputable def cechTwoConnecting : cechCocycles U S.X₃.obj 1 →+ S.X₁.H' 2 W :=
  (H'δ hS W 1).hom.comp (cechOneToH' S.X₃ U hW)

lemma cechTwoConnecting_eq_zero_iff (e : cechCocycles U S.X₃.obj 1) :
    cechTwoConnecting hS U hW e = 0 ↔
      (e : CechCochain U S.X₃.obj 1) ∈ cechCoboundaries U S.X₃.obj 0 := by
  rw [← cechOneToH'_eq_zero_iff S.X₃ U hW]
  change H'δ hS W 1 (cechOneToH' S.X₃ U hW e) = 0 ↔ _
  exact map_eq_zero_iff (H'δ hS W 1).hom (H'δ_bijective hS W 0).1

/-- Two lifts of the same `2`-cochain give the same class in `H²(W, F)`. -/
lemma cechTwoConnecting_eq_of_isCechTwoLift {c : CechCochain U S.X₁.obj 2}
    {b b' : CechCochain U S.X₂.obj 1} {e e' : cechCocycles U S.X₃.obj 1}
    (h : IsCechTwoLift c b e) (h' : IsCechTwoLift c b' e') :
    cechTwoConnecting hS U hW e = cechTwoConnecting hS U hW e' := by
  have h₀ := h.sub h'
  rw [sub_self] at h₀
  rw [← sub_eq_zero, ← map_sub, cechTwoConnecting_eq_zero_iff]
  exact h₀.mem_cechCoboundaries_of_zero

/-- The map `Ž²(U, F) → H²(W, F)` from Čech `2`-cocycles of a family of opens `U` with union `W` to
sheaf cohomology, defined from a short exact sequence `0 → F → I → Q → 0` with `I` injective. -/
noncomputable def cechTwoToH'Of : cechCocycles U S.X₁.obj 2 →+ S.X₁.H' 2 W where
  toFun c := cechTwoConnecting hS U hW (exists_isCechTwoLift c.1 c.2).choose_spec.choose
  map_zero' := by
    rw [← map_zero (cechTwoConnecting hS U hW)]
    exact cechTwoConnecting_eq_of_isCechTwoLift hS U hW
      (exists_isCechTwoLift _ (0 : cechCocycles U S.X₁.obj 2).2).choose_spec.choose_spec
      (isCechTwoLift_zero U)
  map_add' c c' := by
    rw [← map_add]
    exact cechTwoConnecting_eq_of_isCechTwoLift hS U hW
      (exists_isCechTwoLift _ (c + c').2).choose_spec.choose_spec
      ((exists_isCechTwoLift _ c.2).choose_spec.choose_spec.add
        (exists_isCechTwoLift _ c'.2).choose_spec.choose_spec)

variable {U} in
/-- `cechTwoToH'Of` can be computed with any lift. -/
lemma cechTwoToH'Of_eq {c : cechCocycles U S.X₁.obj 2} {b : CechCochain U S.X₂.obj 1}
    {e : cechCocycles U S.X₃.obj 1} (h : IsCechTwoLift (S := S) c.1 b e) :
    cechTwoToH'Of hS U hW c = cechTwoConnecting hS U hW e :=
  cechTwoConnecting_eq_of_isCechTwoLift hS U hW
    (exists_isCechTwoLift c.1 c.2).choose_spec.choose_spec h

/-- `Ž²(U, F) → H²(W, F)` kills the Čech coboundaries. -/
theorem cechTwoToH'Of_eq_zero_of_mem (c : cechCocycles U S.X₁.obj 2)
    (hc : (c : CechCochain U S.X₁.obj 2) ∈ cechCoboundaries U S.X₁.obj 1) :
    cechTwoToH'Of hS U hW c = 0 := by
  obtain ⟨a, ha⟩ := mem_cechCoboundaries_iff.mp hc
  have h : IsCechTwoLift (S := S) c.1 (cechCochainMap U S.f.hom 1 a) 0 :=
    ha ▸ isCechTwoLift_cechD a
  rw [cechTwoToH'Of_eq hS hW h, map_zero]

/-- If `H¹(Uᵢ, F) = 0` for every `i`, the kernel of `Ž²(U, F) → H²(W, F)` is the group of Čech
coboundaries. No condition on the intersections `Uᵢ ∩ Uⱼ` is needed. -/
theorem cechTwoToH'Of_eq_zero_iff (hU : ∀ i, Subsingleton (S.X₁.H' 1 (U i)))
    (c : cechCocycles U S.X₁.obj 2) :
    cechTwoToH'Of hS U hW c = 0 ↔
      (c : CechCochain U S.X₁.obj 2) ∈ cechCoboundaries U S.X₁.obj 1 := by
  refine ⟨fun h0 ↦ ?_, cechTwoToH'Of_eq_zero_of_mem hS U hW c⟩
  obtain ⟨b, e, h⟩ := exists_isCechTwoLift c.1 c.2
  rw [cechTwoToH'Of_eq hS hW h, cechTwoConnecting_eq_zero_iff] at h0
  exact h.mem_cechCoboundaries hS
    (fun i ↦ surjective_app_of_subsingleton_H'_one hS (U i) (hU i)) h0

/-- Naturality of `Ž²(U, F) → H²(W, F)` in the short exact sequence. -/
theorem cechTwoToH'Of_naturality
    {S₂ : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS₂ : S₂.ShortExact) [Injective S₂.X₂] (ψ : S ⟶ S₂) (c : cechCocycles U S.X₁.obj 2) :
    cechTwoToH'Of hS₂ U hW (cechCocyclesMap U ψ.τ₁.hom 2 c) =
      CategoryTheory.Sheaf.H'.map ψ.τ₁ 2 W (cechTwoToH'Of hS U hW c) := by
  obtain ⟨b, e, h⟩ := exists_isCechTwoLift c.1 c.2
  rw [cechTwoToH'Of_eq hS hW h]
  refine (cechTwoToH'Of_eq hS₂ hW (h.map ψ)).trans ?_
  change H'δ hS₂ W 1 (cechOneToH' S₂.X₃ U hW (cechCocyclesMap U ψ.τ₃.hom 1 e)) =
    CategoryTheory.Sheaf.H'.map ψ.τ₁ 2 W (H'δ hS W 1 (cechOneToH' S.X₃ U hW e))
  rw [cechOneToH'_naturality, H'δ_map hS W hS₂ ψ]

/-- Compatibility of `Ž²(U, F) → H²(W, F)` with a refinement `V k ≤ U (τ k)` covering `W`. -/
theorem cechTwoToH'Of_cechCocyclesRefine {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) (hV : ⨆ k, V k = W) (c : cechCocycles U S.X₁.obj 2) :
    cechTwoToH'Of hS V hV (cechCocyclesRefine S.X₁.obj τ hτ 2 c) = cechTwoToH'Of hS U hW c := by
  obtain ⟨b, e, h⟩ := exists_isCechTwoLift c.1 c.2
  rw [cechTwoToH'Of_eq hS hW h]
  refine (cechTwoToH'Of_eq hS hV (h.cechRefine τ hτ)).trans ?_
  change H'δ hS W 1 (cechOneToH' S.X₃ V hV _) = H'δ hS W 1 (cechOneToH' S.X₃ U hW e)
  rw [cechOneToH'_cechCocyclesRefine S.X₃ U hW τ hτ hV]

end CechTwo

section Sheaf

variable (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {ι : Type w} (U : ι → Opens X) {W : Opens X} (hW : ⨆ i, U i = W)

/-- The map `Ž²(U, F) → H²(W, F)` from Čech `2`-cocycles of a family of opens `U` with union `W` to
sheaf cohomology (`cechTwoToH'Of` for the chosen injective hull of `F`). It kills coboundaries, and
its kernel is the group of coboundaries when `H¹(Uᵢ, F) = 0` for all `i`
(`cechTwoToH'_eq_zero_iff`). -/
noncomputable def cechTwoToH' : cechCocycles U F.obj 2 →+ F.H' 2 W :=
  cechTwoToH'Of (injSeq_shortExact F) U hW

/-- `Ž²(U, F) → H²(W, F)` kills the Čech coboundaries. -/
theorem cechTwoToH'_eq_zero_of_mem (c : cechCocycles U F.obj 2)
    (hc : (c : CechCochain U F.obj 2) ∈ cechCoboundaries U F.obj 1) : cechTwoToH' F U hW c = 0 :=
  cechTwoToH'Of_eq_zero_of_mem (injSeq_shortExact F) U hW c hc

/-- Cohomologous Čech `2`-cocycles have the same class in `H²(W, F)`. -/
theorem cechTwoToH'_eq_of_sub_mem {c c' : cechCocycles U F.obj 2}
    (h : (c : CechCochain U F.obj 2) - c' ∈ cechCoboundaries U F.obj 1) :
    cechTwoToH' F U hW c = cechTwoToH' F U hW c' := by
  rw [← sub_eq_zero, ← map_sub]
  exact cechTwoToH'_eq_zero_of_mem F U hW _ h

/-- If `H¹(Uᵢ, F) = 0` for every `i`, the kernel of `Ž²(U, F) → H²(W, F)` is the group of Čech
coboundaries. No condition on the intersections is needed. -/
theorem cechTwoToH'_eq_zero_iff (hU : ∀ i, Subsingleton (F.H' 1 (U i)))
    (c : cechCocycles U F.obj 2) :
    cechTwoToH' F U hW c = 0 ↔ (c : CechCochain U F.obj 2) ∈ cechCoboundaries U F.obj 1 :=
  cechTwoToH'Of_eq_zero_iff (injSeq_shortExact F) U hW hU c

/-- Naturality of `Ž²(U, F) → H²(W, F)` in the sheaf `F`. -/
theorem cechTwoToH'_naturality {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} (φ : F ⟶ G) (c : cechCocycles U F.obj 2) :
    cechTwoToH' G U hW (cechCocyclesMap U φ.hom 2 c) =
      CategoryTheory.Sheaf.H'.map φ 2 W (cechTwoToH' F U hW c) :=
  cechTwoToH'Of_naturality (injSeq_shortExact F) U hW (injSeq_shortExact G) (injSeqMap φ) c

/-- `Ž²(U, F) → H²(W, F)` is compatible with a refinement `V k ≤ U (τ k)` covering `W`: a cocycle
of `U` and its restriction to `V` have the same class. -/
theorem cechTwoToH'_cechCocyclesRefine {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) (hV : ⨆ k, V k = W) (c : cechCocycles U F.obj 2) :
    cechTwoToH' F V hV (cechCocyclesRefine F.obj τ hτ 2 c) = cechTwoToH' F U hW c :=
  cechTwoToH'Of_cechCocyclesRefine (injSeq_shortExact F) U hW τ hτ hV c

end Sheaf

end TopCat.Sheaf
