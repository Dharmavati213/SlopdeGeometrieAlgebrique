/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechComparison

/-!
# Čech `H¹` of a cover by `H¹`-acyclic opens

Let `U : ι → Opens X` be a family of opens with union `W` and `F` an abelian sheaf on `X`. There
is a natural additive map `Ž¹(U, F) → H¹(W, F)` from Čech `1`-cocycles to sheaf cohomology
(`TopCat.Sheaf.cechOneToH'`) whose kernel is the group of Čech coboundaries. If
`H¹(Uᵢ, F) = 0` for every member `Uᵢ` of the family, it is onto, so that
`Ȟ¹(U, F) = Ž¹(U, F) / B¹(U, F) ≅ H¹(W, F)` (`TopCat.Sheaf.cechOneAddEquiv`). Unlike Leray's
theorem (`SGA.Foundations.Cohomology.CechComparison`), no condition is imposed on the
intersections `Uᵢ ∩ Uⱼ` (Leray's theorem for `H¹`: Forster, *Lectures on Riemann surfaces*,
12.8).

The map is defined by embedding `F` into an injective sheaf, `0 → F → I → Q → 0`: a cocycle `c`
is `d b` for a `0`-cochain `b` of `I` (the Čech complex of `I` is exact), the images of the `bᵢ`
in `Q` glue to `q ∈ Q(W)`, and `c` is sent to the image of `q` under the connecting map
`Q(W) → H¹(W, F)`. It is natural in `F` (`TopCat.Sheaf.cechOneToH'_naturality`), hence
compatible with any ring of endomorphisms acting on `F`, and compatible with refinements
(`TopCat.Sheaf.cechOneToH'_cechCocyclesRefine`). Consequently, if `V` refines `U`, both covering
`W`, and the members of `U` are `H¹`-acyclic, every Čech `1`-cocycle of `V` is the restriction of a
cocycle of `U` up to a coboundary (`TopCat.Sheaf.exists_eq_cechRefine_add_cechD`).

## Main definitions and results

* `TopCat.Presheaf.cechCocycles`, `cechCoboundaries`: Čech cocycles and coboundaries;
  `cechCocyclesMap`, `cechRefine`, `cechCocyclesRefine`: functoriality in the presheaf and
  restriction along a refinement; `cechHomologyOneAddEquiv`: the homology of `cechComplex U P` in
  degree `1` is cocycles modulo coboundaries.
* `TopCat.Sheaf.cechOneToH'Of`: the map `Ž¹(U, F) → H¹(W, F)` defined from any short exact
  sequence `0 → F → I → Q → 0` with `I` injective, with its kernel
  (`TopCat.Sheaf.cechOneToH'Of_eq_zero_iff`), surjectivity (`cechOneToH'Of_surjective`),
  naturality and compatibility with refinements.
* `TopCat.Sheaf.cechOneToH'`, `cechOneAddEquiv`, `cechHomologyOneAddEquivH'`: the same for the
  chosen injective hull of `F` (`cechOneToH'Of_eq_cechOneToH'`: the choice does not matter).
-/

universe w' w v u

open CategoryTheory Limits TopologicalSpace Opposite Abelian TopCat.Presheaf

namespace TopCat.Presheaf

variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{v} X)

@[simp]
lemma map_homOfLE_self_apply {V : Opens X} (h : V ≤ V) (s : P.obj (op V)) :
    P.map (homOfLE h).op s = s := by
  simp

lemma cechCochainMap_cechAugmentation {Q : TopCat.Presheaf AddCommGrpCat.{v} X} (φ : P ⟶ Q)
    (s : P.obj (op (⨆ i, U i))) :
    cechCochainMap U φ 0 (cechAugmentation U P s) = cechAugmentation U Q (φ.app _ s) :=
  funext fun _ ↦ NatTrans.naturality_apply φ _ s

section Cocycles

/-- The Čech `n`-cocycles: the kernel of the Čech differential `Čⁿ(U, P) → Čⁿ⁺¹(U, P)`. -/
noncomputable def cechCocycles (n : ℕ) : AddSubgroup (CechCochain U P n) :=
  (cechD U P n).ker

/-- The Čech coboundaries of degree `n + 1`: the image of the Čech differential
`Čⁿ(U, P) → Čⁿ⁺¹(U, P)`. -/
noncomputable def cechCoboundaries (n : ℕ) : AddSubgroup (CechCochain U P (n + 1)) :=
  (cechD U P n).range

variable {U P}

@[simp]
lemma mem_cechCocycles_iff {n : ℕ} {c : CechCochain U P n} :
    c ∈ cechCocycles U P n ↔ cechD U P n c = 0 :=
  AddMonoidHom.mem_ker

@[simp]
lemma mem_cechCoboundaries_iff {n : ℕ} {c : CechCochain U P (n + 1)} :
    c ∈ cechCoboundaries U P n ↔ ∃ b, cechD U P n b = c :=
  AddMonoidHom.mem_range

variable (U P) in
lemma cechCoboundaries_le_cechCocycles (n : ℕ) :
    cechCoboundaries U P n ≤ cechCocycles U P (n + 1) := by
  rintro _ ⟨b, rfl⟩
  exact cechD_cechD U P n b

variable {Q : TopCat.Presheaf AddCommGrpCat.{v} X}

variable (U) in
/-- The map on Čech cocycles induced by a morphism of presheaves. -/
noncomputable def cechCocyclesMap (φ : P ⟶ Q) (n : ℕ) :
    cechCocycles U P n →+ cechCocycles U Q n :=
  ((cechCochainMap U φ n).comp (cechCocycles U P n).subtype).codRestrict _ fun c ↦
    mem_cechCocycles_iff.mpr ((cechD_cechCochainMap U φ c.1).trans
      (by rw [mem_cechCocycles_iff.mp c.2, map_zero]))

@[simp]
lemma coe_cechCocyclesMap (φ : P ⟶ Q) {n : ℕ} (c : cechCocycles U P n) :
    (cechCocyclesMap U φ n c : CechCochain U Q n) = cechCochainMap U φ n c :=
  rfl

variable (U P) in
lemma ker_cechComplex_d_one :
    ((cechComplex U P).sc' 0 1 2).g.hom.ker = cechCocycles U P 1 := by
  ext c
  refine AddMonoidHom.mem_ker.trans (Iff.trans ?_ mem_cechCocycles_iff.symm)
  exact iff_of_eq (congrArg (· = 0) (cechComplex_d_apply U P 1 c))

variable (U P) in
lemma map_range_abToCycles_cechComplex :
    (((cechComplex U P).sc' 0 1 2).abToCycles.range).map
        (AddEquiv.addSubgroupCongr (ker_cechComplex_d_one U P)).toAddMonoidHom =
      (cechCoboundaries U P 0).addSubgroupOf (cechCocycles U P 1) := by
  ext ⟨c, hc⟩
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddSubgroup.mem_addSubgroupOf,
    mem_cechCoboundaries_iff]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, h⟩
    exact ⟨b, (cechComplex_d_apply U P 0 b).symm.trans (congrArg Subtype.val h)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, Subtype.ext (cechComplex_d_apply U P 0 b)⟩

variable (U P) in
/-- The first Čech cohomology group `Ȟ¹(U, P)`, the homology of `cechComplex U P` in degree `1`,
is the group of cocycles modulo coboundaries. -/
noncomputable def cechHomologyOneAddEquiv :
    (cechComplex U P).homology 1 ≃+
      cechCocycles U P 1 ⧸ (cechCoboundaries U P 0).addSubgroupOf (cechCocycles U P 1) :=
  ((cechComplex U P).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.abHomologyIso _).addCommGroupIsoToAddEquiv.trans
    (QuotientAddGroup.congr _ _ (AddEquiv.addSubgroupCongr (ker_cechComplex_d_one U P))
      (map_range_abToCycles_cechComplex U P))

end Cocycles

section Refinement

variable {U} {κ : Type*} {V : κ → Opens X}

lemma cechOpen_le_cechOpen_comp (τ : κ → ι) (hτ : ∀ k, V k ≤ U (τ k)) {α : Type*} (x : α → κ) :
    cechOpen V x ≤ cechOpen U (τ ∘ x) :=
  le_iInf fun a ↦ (iInf_le _ a).trans (hτ (x a))

/-- The restriction of Čech cochains along a refinement `V k ≤ U (τ k)`:
`(τ^* c)_{k₀ … kₙ} = c_{τ k₀ … τ kₙ}|`. For two families indexed by the same type with
`V i ≤ U i`, take `τ = id`. -/
noncomputable def cechRefine (τ : κ → ι) (hτ : ∀ k, V k ≤ U (τ k)) (n : ℕ) :
    CechCochain U P n →+ CechCochain V P n :=
  AddMonoidHom.pi fun x ↦ (P.map (homOfLE (cechOpen_le_cechOpen_comp τ hτ x)).op).hom.comp
    (Pi.evalAddMonoidHom (fun x : Fin (n + 1) → ι ↦ P.obj (op (cechOpen U x))) (τ ∘ x))

variable (τ : κ → ι) (hτ : ∀ k, V k ≤ U (τ k))

lemma cechRefine_apply {n : ℕ} (c : CechCochain U P n) (x : Fin (n + 1) → κ) :
    cechRefine P τ hτ n c x =
      P.map (homOfLE (cechOpen_le_cechOpen_comp τ hτ x)).op (c (τ ∘ x)) :=
  rfl

lemma cechRefine_cechMap {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (c : CechCochain U P m) :
    cechRefine P τ hτ n (cechMap U P θ c) = cechMap V P θ (cechRefine P τ hτ m c) := by
  funext y
  simp only [cechRefine_apply, cechMap_apply, map_map_apply]
  rfl

/-- Restriction along a refinement commutes with the Čech differential. -/
lemma cechD_cechRefine {n : ℕ} (c : CechCochain U P n) :
    cechD V P n (cechRefine P τ hτ n c) = cechRefine P τ hτ (n + 1) (cechD U P n c) := by
  simp only [cechD, AddMonoidHom.finsetSum_apply, map_sum, AddMonoidHom.smul_apply, map_zsmul,
    cechRefine_cechMap]

lemma cechRefine_cechCochainMap {Q : TopCat.Presheaf AddCommGrpCat.{v} X} (φ : P ⟶ Q) {n : ℕ}
    (c : CechCochain U P n) :
    cechCochainMap V φ n (cechRefine P τ hτ n c) =
      cechRefine Q τ hτ n (cechCochainMap U φ n c) := by
  funext x
  simp only [cechCochainMap_apply, cechRefine_apply]
  exact NatTrans.naturality_apply φ _ _

lemma cechRefine_cechAugmentation {W : Opens X} (hUW : ⨆ i, U i ≤ W) (hVW : ⨆ k, V k ≤ W)
    (s : P.obj (op W)) :
    cechRefine P τ hτ 0 (cechAugmentation U P (P.map (homOfLE hUW).op s)) =
      cechAugmentation V P (P.map (homOfLE hVW).op s) := by
  funext x
  simp only [cechRefine_apply, cechAugmentation_apply, map_map_apply]

/-- The map on Čech cocycles induced by a refinement `V k ≤ U (τ k)`. -/
noncomputable def cechCocyclesRefine (n : ℕ) : cechCocycles U P n →+ cechCocycles V P n :=
  ((cechRefine P τ hτ n).comp (cechCocycles U P n).subtype).codRestrict _ fun c ↦
    mem_cechCocycles_iff.mpr ((cechD_cechRefine P τ hτ c.1).trans
      (by rw [mem_cechCocycles_iff.mp c.2, map_zero]))

@[simp]
lemma coe_cechCocyclesRefine {n : ℕ} (c : cechCocycles U P n) :
    (cechCocyclesRefine P τ hτ n c : CechCochain V P n) = cechRefine P τ hτ n c :=
  rfl

end Refinement

end TopCat.Presheaf

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

section Lift

variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  {ι : Type w} (U : ι → Opens X) {W : Opens X} (hW : ⨆ i, U i = W)

/-- Given a short complex `0 → F → I → Q → 0` of abelian sheaves, `(b, q)` *lifts* the Čech
`1`-cochain `c` of `F` if `b` is a `0`-cochain of `I` with `d b = c` (in `I`) whose image in `Q`
is the family of restrictions of `q ∈ Q(W)`. -/
structure IsCechOneLift (c : CechCochain U S.X₁.obj 1) (b : CechCochain U S.X₂.obj 0)
    (q : S.X₃.obj.obj (op W)) : Prop where
  cechD_eq : cechD U S.X₂.obj 0 b = cechCochainMap U S.f.hom 1 c
  cechCochainMap_eq :
    cechCochainMap U S.g.hom 0 b = cechAugmentation U S.X₃.obj (S.X₃.obj.map (homOfLE hW.le).op q)

variable {U hW}

lemma IsCechOneLift.add {c c' : CechCochain U S.X₁.obj 1} {b b' : CechCochain U S.X₂.obj 0}
    {q q' : S.X₃.obj.obj (op W)} (h : IsCechOneLift U hW c b q)
    (h' : IsCechOneLift U hW c' b' q') : IsCechOneLift U hW (c + c') (b + b') (q + q') :=
  ⟨by rw [map_add, map_add, h.cechD_eq, h'.cechD_eq],
    by rw [map_add, map_add, map_add, h.cechCochainMap_eq, h'.cechCochainMap_eq]⟩

lemma IsCechOneLift.sub {c c' : CechCochain U S.X₁.obj 1} {b b' : CechCochain U S.X₂.obj 0}
    {q q' : S.X₃.obj.obj (op W)} (h : IsCechOneLift U hW c b q)
    (h' : IsCechOneLift U hW c' b' q') : IsCechOneLift U hW (c - c') (b - b') (q - q') :=
  ⟨by rw [map_sub, map_sub, h.cechD_eq, h'.cechD_eq],
    by rw [map_sub, map_sub, map_sub, h.cechCochainMap_eq, h'.cechCochainMap_eq]⟩

variable (U hW) in
lemma isCechOneLift_zero : IsCechOneLift U hW (0 : CechCochain U S.X₁.obj 1) 0 0 :=
  ⟨by rw [map_zero, map_zero], by rw [map_zero, map_zero, map_zero]⟩

variable (U hW) in
/-- The coboundary of a `0`-cochain `a` of `F` is lifted by the image of `a` in `I` and `0`. -/
lemma isCechOneLift_cechD (a : CechCochain U S.X₁.obj 0) :
    IsCechOneLift U hW (cechD U S.X₁.obj 0 a) (cechCochainMap U S.f.hom 0 a) 0 :=
  ⟨cechD_cechCochainMap U S.f.hom a, by rw [cechCochainMap_g_f, map_zero, map_zero]⟩

/-- If `(b, q)` lifts the zero cochain, then `q` comes from a section of `I` over `W`. -/
lemma IsCechOneLift.exists_app_g_eq {b : CechCochain U S.X₂.obj 0} {q : S.X₃.obj.obj (op W)}
    (h : IsCechOneLift U hW 0 b q) : ∃ s, S.g.hom.app (op W) s = q := by
  subst hW
  obtain ⟨s, hs⟩ := exists_cechAugmentation_eq U S.X₂ b (by rw [h.cechD_eq, map_zero])
  refine ⟨s, cechAugmentation_injective U S.X₃ ?_⟩
  rw [← cechCochainMap_cechAugmentation, hs, h.cechCochainMap_eq, map_homOfLE_self_apply]

/-- If `0 → F → I → Q → 0` is short exact and `(b, g s)` lifts `c` for a section `s` of `I` over
`W`, then `c` is a Čech coboundary. -/
lemma IsCechOneLift.mem_cechCoboundaries (hS : S.ShortExact) {c : CechCochain U S.X₁.obj 1}
    {b : CechCochain U S.X₂.obj 0} {s : S.X₂.obj.obj (op W)}
    (h : IsCechOneLift U hW c b (S.g.hom.app (op W) s)) : c ∈ cechCoboundaries U S.X₁.obj 0 := by
  subst hW
  have hg : cechCochainMap U S.g.hom 0 (b - cechAugmentation U S.X₂.obj s) = 0 := by
    rw [map_sub, h.cechCochainMap_eq, map_homOfLE_self_apply, cechCochainMap_cechAugmentation,
      sub_self]
  obtain ⟨a, ha⟩ := exists_cechCochainMap_eq hS U 0 _ hg
  refine ⟨a, cechCochainMap_injective hS U 1 ?_⟩
  rw [← cechD_cechCochainMap, ha, map_sub, cechD_cechAugmentation, sub_zero, h.cechD_eq]

variable (U hW) in
/-- Every Čech `1`-cocycle of `F` has a lift when `I` is injective. -/
lemma exists_isCechOneLift [Injective S.X₂] (c : CechCochain U S.X₁.obj 1)
    (hc : cechD U S.X₁.obj 1 c = 0) : ∃ b q, IsCechOneLift U hW c b q := by
  have hI := cechComplex_exactAt_of_injective S.X₂ U 0
  rw [cechComplex_exactAt_succ_iff] at hI
  obtain ⟨b, hb⟩ := hI (cechCochainMap U S.f.hom 1 c) (by rw [cechD_cechCochainMap, hc, map_zero])
  obtain ⟨q, hq⟩ := exists_cechAugmentation_eq U S.X₃ (cechCochainMap U S.g.hom 0 b)
    (by rw [cechD_cechCochainMap, hb, cechCochainMap_g_f])
  subst hW
  exact ⟨b, q, hb, by rw [map_homOfLE_self_apply, hq]⟩

variable (U hW) in
/-- If `I → Q` is onto over every `Uᵢ`, every `q ∈ Q(W)` lifts some Čech `1`-cocycle of `F`. -/
lemma exists_isCechOneLift_of_surjective (hS : S.ShortExact)
    (hsurj : ∀ i, Function.Surjective (S.g.hom.app (op (U i)))) (q : S.X₃.obj.obj (op W)) :
    ∃ c b, cechD U S.X₁.obj 1 c = 0 ∧ IsCechOneLift U hW c b q := by
  subst hW
  choose t ht using fun i ↦ hsurj i (S.X₃.obj.map (homOfLE (le_iSup U i)).op q)
  let b : CechCochain U S.X₂.obj 0 := fun x ↦
    S.X₂.obj.map (homOfLE (cechOpen_le U x 0)).op (t (x 0))
  have hgb : cechCochainMap U S.g.hom 0 b = cechAugmentation U S.X₃.obj q := by
    funext x
    simp only [cechCochainMap_apply, b, cechAugmentation_apply]
    rw [NatTrans.naturality_apply, ht]
    exact map_map_apply _ _ _ q
  have hdb : cechCochainMap U S.g.hom 1 (cechD U S.X₂.obj 0 b) = 0 := by
    rw [← cechD_cechCochainMap, hgb, cechD_cechAugmentation]
  obtain ⟨c, hc⟩ := exists_cechCochainMap_eq hS U 1 _ hdb
  refine ⟨c, b, cechCochainMap_injective hS U 2 ?_, ⟨hc.symm, by rw [map_homOfLE_self_apply, hgb]⟩⟩
  rw [← cechD_cechCochainMap, hc, cechD_cechD, map_zero]

/-- Lifts are natural in the short complex. -/
lemma IsCechOneLift.map
    {S₂ : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (ψ : S ⟶ S₂) {c : CechCochain U S.X₁.obj 1} {b : CechCochain U S.X₂.obj 0}
    {q : S.X₃.obj.obj (op W)} (h : IsCechOneLift U hW c b q) :
    IsCechOneLift U hW (cechCochainMap U ψ.τ₁.hom 1 c) (cechCochainMap U ψ.τ₂.hom 0 b)
      (ψ.τ₃.hom.app (op W) q) := by
  refine ⟨?_, ?_⟩
  · rw [cechD_cechCochainMap, h.cechD_eq]
    funext x
    exact (congrArg (fun f ↦ f.hom.app _ (c x)) ψ.comm₁₂).symm
  · have e : cechCochainMap U S₂.g.hom 0 (cechCochainMap U ψ.τ₂.hom 0 b) =
        cechCochainMap U ψ.τ₃.hom 0 (cechCochainMap U S.g.hom 0 b) :=
      funext fun x ↦ congrArg (fun f ↦ f.hom.app _ (b x)) ψ.comm₂₃
    rw [e, h.cechCochainMap_eq, cechCochainMap_cechAugmentation, NatTrans.naturality_apply]

/-- Lifts are compatible with refinements. -/
lemma IsCechOneLift.cechRefine {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) (hV : ⨆ k, V k = W) {c : CechCochain U S.X₁.obj 1}
    {b : CechCochain U S.X₂.obj 0} {q : S.X₃.obj.obj (op W)} (h : IsCechOneLift U hW c b q) :
    IsCechOneLift V hV (cechRefine S.X₁.obj τ hτ 1 c) (cechRefine S.X₂.obj τ hτ 0 b) q :=
  ⟨by rw [cechD_cechRefine, h.cechD_eq, cechRefine_cechCochainMap],
    by rw [cechRefine_cechCochainMap, h.cechCochainMap_eq, cechRefine_cechAugmentation]⟩

end Lift

variable [HasExt.{w'} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

section Connecting

variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (W : Opens X)

/-- The connecting map `Q(W) → H¹(W, F)` of a short exact sequence `0 → F → I → Q → 0` of
abelian sheaves. -/
noncomputable def H'δSections : S.X₃.obj.obj (op W) →+ S.X₁.H' 1 W :=
  (H'δ hS W 0).hom.comp (CategoryTheory.Sheaf.H'.equiv₀ S.X₃ W).symm.toAddMonoidHom

lemma H'δSections_apply (q : S.X₃.obj.obj (op W)) :
    H'δSections hS W q = H'δ hS W 0 ((CategoryTheory.Sheaf.H'.equiv₀ S.X₃ W).symm q) :=
  rfl

/-- The connecting map vanishes on the image of `I(W)`. -/
lemma H'δSections_app_g (s : S.X₂.obj.obj (op W)) :
    H'δSections hS W (S.g.hom.app (op W) s) = 0 := by
  rw [H'δSections_apply, ← CategoryTheory.Sheaf.H'.equiv₀_symm_naturality,
    ← ConcreteCategory.comp_apply, H'.map_comp_H'δ]
  rfl

/-- The kernel of the connecting map is the image of `I(W)`. -/
lemma exists_app_g_eq_of_H'δSections_eq_zero {q : S.X₃.obj.obj (op W)}
    (hq : H'δSections hS W q = 0) : ∃ s, S.g.hom.app (op W) s = q := by
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (H'δ_exact hS W) _ hq
  refine ⟨CategoryTheory.Sheaf.H'.equiv₀ S.X₂ W y, ?_⟩
  rw [← CategoryTheory.Sheaf.H'.equiv₀_naturality]
  have hy' : CategoryTheory.Sheaf.H'.map S.g 0 W y =
      (CategoryTheory.Sheaf.H'.equiv₀ S.X₃ W).symm q := hy
  rw [hy', AddEquiv.apply_symm_apply]

/-- With `I` injective, the connecting map is onto. -/
lemma H'δSections_surjective [Injective S.X₂] : Function.Surjective (H'δSections hS W) := by
  intro x
  obtain ⟨y, rfl⟩ := H'δ_zero_surjective hS W x
  exact ⟨CategoryTheory.Sheaf.H'.equiv₀ S.X₃ W y, by
    rw [H'δSections_apply, AddEquiv.symm_apply_apply]⟩

variable {S₂ : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS₂ : S₂.ShortExact)

/-- The connecting maps `Hᵖ(W, Q) → H^{p+1}(W, F)` are natural in the short exact sequence. -/
lemma H'δ_map (ψ : S ⟶ S₂) (p : ℕ) (x : S.X₃.H' p W) :
    H'δ hS₂ W p (CategoryTheory.Sheaf.H'.map ψ.τ₃ p W x) =
      CategoryTheory.Sheaf.H'.map ψ.τ₁ (p + 1) W (H'δ hS W p x) := by
  change ((show Ext _ _ p from x).comp (Ext.mk₀ ψ.τ₃) (add_zero p)).comp hS₂.extClass rfl =
    ((show Ext _ _ p from x).comp hS.extClass rfl).comp (Ext.mk₀ ψ.τ₁) (add_zero (p + 1))
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    ← hS.extClass_naturality hS₂ ψ]

lemma H'δSections_naturality (ψ : S ⟶ S₂) (q : S.X₃.obj.obj (op W)) :
    H'δSections hS₂ W (ψ.τ₃.hom.app (op W) q) =
      CategoryTheory.Sheaf.H'.map ψ.τ₁ 1 W (H'δSections hS W q) := by
  rw [H'δSections_apply, H'δSections_apply, ← CategoryTheory.Sheaf.H'.equiv₀_symm_naturality,
    H'δ_map hS W hS₂ ψ]

end Connecting

section CechOne

variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) {ι : Type w} (U : ι → Opens X) {W : Opens X} (hW : ⨆ i, U i = W)

include hS in
/-- Two lifts of the same cochain give the same class in `H¹(W, F)`. -/
lemma H'δSections_eq_of_isCechOneLift {c : CechCochain U S.X₁.obj 1}
    {b b' : CechCochain U S.X₂.obj 0} {q q' : S.X₃.obj.obj (op W)}
    (h : IsCechOneLift U hW c b q) (h' : IsCechOneLift U hW c b' q') :
    H'δSections hS W q = H'δSections hS W q' := by
  have h₀ := h.sub h'
  rw [sub_self] at h₀
  obtain ⟨s, hs⟩ := h₀.exists_app_g_eq
  rw [← sub_eq_zero, ← map_sub, ← hs, H'δSections_app_g]

variable [Injective S.X₂]

/-- The map `Ž¹(U, F) → H¹(W, F)` from Čech `1`-cocycles of a family of opens `U` with union `W`
to sheaf cohomology, defined from a short exact sequence `0 → F → I → Q → 0` with `I`
injective: a cocycle `c` is `d b` for a `0`-cochain `b` of `I`, the images of the `bᵢ` in `Q`
glue to `q ∈ Q(W)`, and `c` is sent to the image of `q` under the connecting map
`Q(W) → H¹(W, F)`. -/
noncomputable def cechOneToH'Of : cechCocycles U S.X₁.obj 1 →+ S.X₁.H' 1 W where
  toFun c := H'δSections hS W (exists_isCechOneLift U hW c.1 c.2).choose_spec.choose
  map_zero' := by
    rw [← map_zero (H'δSections hS W)]
    exact H'δSections_eq_of_isCechOneLift hS U hW
      (exists_isCechOneLift U hW _ (0 : cechCocycles U S.X₁.obj 1).2).choose_spec.choose_spec
      (isCechOneLift_zero U hW)
  map_add' c c' := by
    rw [← map_add]
    exact H'δSections_eq_of_isCechOneLift hS U hW
      (exists_isCechOneLift U hW _ (c + c').2).choose_spec.choose_spec
      ((exists_isCechOneLift U hW _ c.2).choose_spec.choose_spec.add
        (exists_isCechOneLift U hW _ c'.2).choose_spec.choose_spec)

variable {U hW} in
/-- `cechOneToH'Of` can be computed with any lift. -/
lemma cechOneToH'Of_eq {c : cechCocycles U S.X₁.obj 1} {b : CechCochain U S.X₂.obj 0}
    {q : S.X₃.obj.obj (op W)} (h : IsCechOneLift U hW c b q) :
    cechOneToH'Of hS U hW c = H'δSections hS W q :=
  H'δSections_eq_of_isCechOneLift hS U hW
    (exists_isCechOneLift U hW c.1 c.2).choose_spec.choose_spec h

/-- The kernel of `Ž¹(U, F) → H¹(W, F)` is the group of Čech coboundaries. -/
theorem cechOneToH'Of_eq_zero_iff (c : cechCocycles U S.X₁.obj 1) :
    cechOneToH'Of hS U hW c = 0 ↔
      (c : CechCochain U S.X₁.obj 1) ∈ cechCoboundaries U S.X₁.obj 0 := by
  obtain ⟨b, q, h⟩ := exists_isCechOneLift U hW c.1 c.2
  rw [cechOneToH'Of_eq hS h]
  constructor
  · intro hq
    obtain ⟨s, rfl⟩ := exists_app_g_eq_of_H'δSections_eq_zero hS W hq
    exact h.mem_cechCoboundaries hS
  · rintro ⟨a, ha⟩
    have h' := isCechOneLift_cechD U hW a
    rw [ha] at h'
    rw [H'δSections_eq_of_isCechOneLift hS U hW h h', map_zero]

theorem ker_cechOneToH'Of :
    (cechOneToH'Of hS U hW).ker =
      (cechCoboundaries U S.X₁.obj 0).addSubgroupOf (cechCocycles U S.X₁.obj 1) := by
  ext c
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, cechOneToH'Of_eq_zero_iff]

/-- If `H¹(Uᵢ, F) = 0` for every `i`, the map `Ž¹(U, F) → H¹(W, F)` is onto. -/
theorem cechOneToH'Of_surjective (hU : ∀ i, Subsingleton (S.X₁.H' 1 (U i))) :
    Function.Surjective (cechOneToH'Of hS U hW) := by
  intro x
  obtain ⟨q, rfl⟩ := H'δSections_surjective hS W x
  obtain ⟨c, b, hc, h⟩ := exists_isCechOneLift_of_surjective U hW hS
    (fun i ↦ surjective_app_of_subsingleton_H'_one hS (U i) (hU i)) q
  exact ⟨⟨c, hc⟩, cechOneToH'Of_eq hS h⟩

/-- Naturality of `Ž¹(U, F) → H¹(W, F)` in the short exact sequence. -/
theorem cechOneToH'Of_naturality
    {S₂ : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS₂ : S₂.ShortExact) [Injective S₂.X₂] (ψ : S ⟶ S₂) (c : cechCocycles U S.X₁.obj 1) :
    cechOneToH'Of hS₂ U hW (cechCocyclesMap U ψ.τ₁.hom 1 c) =
      CategoryTheory.Sheaf.H'.map ψ.τ₁ 1 W (cechOneToH'Of hS U hW c) := by
  obtain ⟨b, q, h⟩ := exists_isCechOneLift U hW c.1 c.2
  rw [cechOneToH'Of_eq hS h, ← H'δSections_naturality hS W hS₂ ψ]
  exact cechOneToH'Of_eq hS₂ (h.map ψ)

/-- Compatibility of `Ž¹(U, F) → H¹(W, F)` with a refinement `V k ≤ U (τ k)` covering `W`. -/
theorem cechOneToH'Of_cechCocyclesRefine {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) (hV : ⨆ k, V k = W) (c : cechCocycles U S.X₁.obj 1) :
    cechOneToH'Of hS V hV (cechCocyclesRefine S.X₁.obj τ hτ 1 c) = cechOneToH'Of hS U hW c := by
  obtain ⟨b, q, h⟩ := exists_isCechOneLift U hW c.1 c.2
  rw [cechOneToH'Of_eq hS h]
  exact cechOneToH'Of_eq hS (h.cechRefine τ hτ hV)

end CechOne

section Sheaf

variable (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {ι : Type w} (U : ι → Opens X) {W : Opens X} (hW : ⨆ i, U i = W)

/-- The map `Ž¹(U, F) → H¹(W, F)` from Čech `1`-cocycles of a family of opens `U` with union `W`
to sheaf cohomology (`cechOneToH'Of` for the chosen injective hull `0 → F → I(F) → Q(F) → 0`).
Its kernel is the group of coboundaries (`cechOneToH'_eq_zero_iff`); it is onto when
`H¹(Uᵢ, F) = 0` for all `i` (`cechOneToH'_surjective`). -/
noncomputable def cechOneToH' : cechCocycles U F.obj 1 →+ F.H' 1 W :=
  cechOneToH'Of (injSeq_shortExact F) U hW

/-- `cechOneToH'Of` does not depend on the short exact sequence `0 → F → I → Q → 0` with `I`
injective: it agrees with `cechOneToH'`. -/
theorem cechOneToH'Of_eq_cechOneToH'
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [Injective S.X₂] (c : cechCocycles U S.X₁.obj 1) :
    cechOneToH'Of hS U hW c = cechOneToH' S.X₁ U hW c := by
  have := hS.mono_f
  let τ₂ : (injSeq S.X₁).X₂ ⟶ S.X₂ := Injective.factorThru S.f (Injective.ι S.X₁)
  have h₁₂ : (injSeq S.X₁).f ≫ τ₂ = S.f := Injective.comp_factorThru _ _
  let ψ : injSeq S.X₁ ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := τ₂
      τ₃ := cokernel.desc (Injective.ι S.X₁) (τ₂ ≫ S.g) (by
        rw [← Category.assoc, show Injective.ι S.X₁ ≫ τ₂ = S.f from h₁₂, S.zero])
      comm₁₂ := by rw [Category.id_comp, h₁₂]
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  have h := cechOneToH'Of_naturality (injSeq_shortExact S.X₁) U hW hS ψ c
  rw [CategoryTheory.Sheaf.H'.map_id_apply] at h
  exact h

/-- The kernel of `Ž¹(U, F) → H¹(W, F)` is the group of Čech coboundaries. -/
theorem cechOneToH'_eq_zero_iff (c : cechCocycles U F.obj 1) :
    cechOneToH' F U hW c = 0 ↔ (c : CechCochain U F.obj 1) ∈ cechCoboundaries U F.obj 0 :=
  cechOneToH'Of_eq_zero_iff (injSeq_shortExact F) U hW c

theorem ker_cechOneToH' :
    (cechOneToH' F U hW).ker =
      (cechCoboundaries U F.obj 0).addSubgroupOf (cechCocycles U F.obj 1) :=
  ker_cechOneToH'Of (injSeq_shortExact F) U hW

/-- If `H¹(Uᵢ, F) = 0` for every `i`, every class of `H¹(W, F)` is represented by a Čech
`1`-cocycle of `U`. No condition on the intersections `Uᵢ ∩ Uⱼ` is needed. -/
theorem cechOneToH'_surjective (hU : ∀ i, Subsingleton (F.H' 1 (U i))) :
    Function.Surjective (cechOneToH' F U hW) :=
  cechOneToH'Of_surjective (injSeq_shortExact F) U hW hU

/-- **Leray's theorem for `H¹`** (Forster, *Lectures on Riemann surfaces*, 12.8): if
`H¹(Uᵢ, F) = 0` for every member of a family of opens `U` with union `W`, then
`Ȟ¹(U, F) = Ž¹(U, F) / B¹(U, F) ≅ H¹(W, F)`. No condition on the intersections is needed. -/
noncomputable def cechOneAddEquiv (hU : ∀ i, Subsingleton (F.H' 1 (U i))) :
    cechCocycles U F.obj 1 ⧸ (cechCoboundaries U F.obj 0).addSubgroupOf (cechCocycles U F.obj 1) ≃+
      F.H' 1 W :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_cechOneToH' F U hW).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (cechOneToH'_surjective F U hW hU))

@[simp]
lemma cechOneAddEquiv_mk (hU : ∀ i, Subsingleton (F.H' 1 (U i))) (c : cechCocycles U F.obj 1) :
    cechOneAddEquiv F U hW hU (QuotientAddGroup.mk c) = cechOneToH' F U hW c :=
  rfl

/-- `Ȟ¹(U, F) ≅ H¹(W, F)` for the homology of the Čech complex, when `H¹(Uᵢ, F) = 0` for every
`i` (see `cechOneAddEquiv`). -/
noncomputable def cechHomologyOneAddEquivH' (hU : ∀ i, Subsingleton (F.H' 1 (U i))) :
    (cechComplex U F.obj).homology 1 ≃+ F.H' 1 W :=
  (cechHomologyOneAddEquiv U F.obj).trans (cechOneAddEquiv F U hW hU)

/-- Naturality of `Ž¹(U, F) → H¹(W, F)` in the sheaf `F`. -/
theorem cechOneToH'_naturality {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} (φ : F ⟶ G) (c : cechCocycles U F.obj 1) :
    cechOneToH' G U hW (cechCocyclesMap U φ.hom 1 c) =
      CategoryTheory.Sheaf.H'.map φ 1 W (cechOneToH' F U hW c) :=
  cechOneToH'Of_naturality (injSeq_shortExact F) U hW (injSeq_shortExact G) (injSeqMap φ) c

/-- `Ž¹(U, F) → H¹(W, F)` is compatible with a refinement `V k ≤ U (τ k)` covering `W`: a cocycle
of `U` and its restriction to `V` have the same class. -/
theorem cechOneToH'_cechCocyclesRefine {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) (hV : ⨆ k, V k = W) (c : cechCocycles U F.obj 1) :
    cechOneToH' F V hV (cechCocyclesRefine F.obj τ hτ 1 c) = cechOneToH' F U hW c :=
  cechOneToH'Of_cechCocyclesRefine (injSeq_shortExact F) U hW τ hτ hV c

include hW in
/-- Let `V` refine `U` (`V k ≤ U (τ k)`), both with union `W`, and assume `H¹(Uᵢ, F) = 0` for
every `i`. Then every Čech `1`-cocycle `d` of `V` is the restriction of a Čech `1`-cocycle `c` of
`U` up to a coboundary: `d = c|_V + d b`. (For families indexed by the same type with
`V i ≤ U i`, take `τ = id`.) -/
theorem exists_eq_cechRefine_add_cechD {κ : Type*} {V : κ → Opens X} (τ : κ → ι)
    (hτ : ∀ k, V k ≤ U (τ k)) (hV : ⨆ k, V k = W) (hU : ∀ i, Subsingleton (F.H' 1 (U i)))
    (d : CechCochain V F.obj 1) (hd : cechD V F.obj 1 d = 0) :
    ∃ c : CechCochain U F.obj 1, cechD U F.obj 1 c = 0 ∧
      ∃ b : CechCochain V F.obj 0, d = cechRefine F.obj τ hτ 1 c + cechD V F.obj 0 b := by
  obtain ⟨c, hc⟩ := cechOneToH'_surjective F U hW hU (cechOneToH' F V hV ⟨d, hd⟩)
  have h : cechOneToH' F V hV (⟨d, hd⟩ - cechCocyclesRefine F.obj τ hτ 1 c) = 0 := by
    rw [map_sub, cechOneToH'_cechCocyclesRefine F U hW τ hτ hV, hc, sub_self]
  obtain ⟨b, hb⟩ := (cechOneToH'_eq_zero_iff F V hV _).mp h
  refine ⟨c, c.2, b, ?_⟩
  rw [hb, AddSubgroup.coe_sub, coe_cechCocyclesRefine, add_sub_cancel]

end Sheaf

end TopCat.Sheaf
