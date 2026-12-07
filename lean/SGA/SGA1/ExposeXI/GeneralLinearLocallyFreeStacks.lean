/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections

/-!
# SGA 1, Exposé XI.5.3: locally free Modules of rank `n`, in the sense of the Stacks Project

`GeneralLinearLocallyFree` identifies `H¹(S, GL(n)_S)` with the set of isomorphism classes of
Modules which are locally free of rank `n` in the sense of `IsLocallyFreeOfRank` (existence of
local frames of `n` sections). Here we check that this is the notion of the Stacks Project
(Tag 01C6, `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`, from Axiom's Stacks
Project in Lean: a covering of `S` over each member of which the Module is isomorphic to `𝒪ⁿ`),
and restate XI.5.3 with it:

* `isLocallyFreeOfRank_iff_isFiniteLocallyFreeOfRank`;
* `h1GLnEquivFiniteLocallyFreeOfRank`: `H¹(S, GL(n)_S)` is in bijection with the set of
  isomorphism classes of the full subcategory of `S.Modules` of finite locally free Modules of
  rank `n`; `zariskiH1GLnEquivFiniteLocallyFreeOfRank` is the same for
  `H¹(S_Zar, GL_n(𝒪_S))`.
-/

universe u v u₁

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXI

section FreeIsoFamily

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules trivialised over a cover of the terminal object by free sheaves on index
types equivalent to `Fin r` is finite locally free of rank `r`: the rank `r` form of
`Stacks.Modules.isFiniteLocallyFree_of_free_iso_family`. -/
theorem isFiniteLocallyFreeOfRank_of_free_iso_family {M : SheafOfModules.{u} R} {I : Type u₁}
    {A : I → Type u} (r : ℕ) (hA : ∀ i, Nonempty (A i ≃ Fin r)) (Y : I → C)
    (hY : J.CoversTop Y) (h : ∀ i, SheafOfModules.free.{u} (A i) ≅ M.over (Y i)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M r :=
  ⟨Stacks.Modules.localGeneratorsDataOfFreeIsoFamily Y hY h,
    ⟨fun i ↦ Stacks.SheafOfModules.isIso_generatingSections_ofEpi (h i)⟩, hA⟩

end FreeIsoFamily

section Site

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology (X : Type u)) RingCat.{u}}

open Stacks.SheafOfModules in
/-- Linear combinations of a family of sections indexed by a type equivalent to `Fin n` are
bijective if and only if those of the family reindexed by `Fin n` are. -/
lemma bijective_combSections_iff_fin (M : SheafOfModules.{u} R) {n : ℕ} {U V : Opens X}
    {ι : Type u} [Fintype ι] (e : ι ≃ Fin n) (s : ι → ToType (M.val.obj (op U))) (f : V ⟶ U) :
    Function.Bijective (combSections M s f) ↔ Function.Bijective
      fun c : Fin n → ToType (R.obj.obj (op V)) ↦ ∑ j, c j • res M f (s (e.symm j)) := by
  have hfun : (fun c : Fin n → ToType (R.obj.obj (op V)) ↦
      ∑ j, c j • res M f (s (e.symm j))) = combSections M s f ∘ fun c a ↦ c (e a) := by
    funext c
    exact (Equiv.sum_comp e fun j ↦ c j • res M f (s (e.symm j))).symm.trans
      (Finset.sum_congr rfl fun a _ ↦ by rw [e.symm_apply_apply])
  have hre : Function.Bijective fun (c : Fin n → ToType (R.obj.obj (op V))) (a : ι) ↦ c (e a) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun d j ↦ d (e.symm j), fun c ↦ funext fun j ↦ congrArg c (e.apply_symm_apply j),
        fun d ↦ funext fun a ↦ congrArg d (e.symm_apply_apply a)⟩
  rw [hfun]
  exact ⟨fun h ↦ h.comp hre, fun h ↦ (Function.Bijective.of_comp_iff _ hre).1 h⟩

open Stacks.SheafOfModules in
/-- A finite locally free sheaf of modules of rank `n` has frames of `n` sections locally. -/
lemma exists_frame_of_isFiniteLocallyFreeOfRank (M : SheafOfModules.{u} R) (n : ℕ)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M n) (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (s : Fin n → ToType (M.val.obj (op U))),
      ∀ ⦃V : Opens X⦄ (f : V ⟶ U), Function.Bijective
        fun c : Fin n → ToType (R.obj.obj (op V)) ↦ ∑ i, c i • res M f (s i) := by
  obtain ⟨q, hq, hr⟩ := h.exists_isFiniteLocallyFreeOfRankData
  have hcov : IsOpenCover q.X := (Opens.coversTop_iff (X : Type u) q.X).1 q.coversTop
  obtain ⟨i, hi⟩ : ∃ i, x ∈ q.X i := by
    have hx : x ∈ (⨆ i, q.X i) := by
      rw [hcov.iSup_eq_top]
      exact Opens.mem_top x
    simpa using hx
  obtain ⟨e⟩ := hr i
  obtain ⟨ι, _, e, s, hs⟩ : ∃ (ι : Type u) (_ : Fintype ι) (_ : ι ≃ Fin n)
      (s : ι → ToType (M.val.obj (op (q.X i)))),
      ∀ ⦃V : Opens X⦄ (f : V ⟶ q.X i), Function.Bijective (combSections M s f) :=
    ⟨(q.generators i).I, Fintype.ofEquiv _ e.symm, e, _, fun V f ↦
      @bijective_combSections_generators _ _ M _ (q.generators i) (Fintype.ofEquiv _ e.symm)
        (hq.isIso i) V f⟩
  exact ⟨q.X i, hi, fun j ↦ s (e.symm j), fun V f ↦
    (bijective_combSections_iff_fin M e s f).1 (hs f)⟩

open Stacks.SheafOfModules in
/-- A sheaf of modules with frames of `n` sections locally is finite locally free of rank
`n`. -/
lemma isFiniteLocallyFreeOfRank_of_exists_frame (M : SheafOfModules.{u} R) (n : ℕ)
    (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (s : Fin n → ToType (M.val.obj (op U))),
      ∀ ⦃V : Opens X⦄ (f : V ⟶ U), Function.Bijective
        fun c : Fin n → ToType (R.obj.obj (op V)) ↦ ∑ i, c i • res M f (s i)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M n := by
  choose U hU s hs using h
  have hbij (x : X) ⦃V : Opens X⦄ (f : V ⟶ U x) :
      Function.Bijective (combSections M (fun a : ULift.{u} (Fin n) ↦ s x a.down) f) :=
    (bijective_combSections_iff_fin M Equiv.ulift.{u} _ f).2 (hs x f)
  have key (x : X) :
      Nonempty (SheafOfModules.free.{u} (ULift.{u} (Fin n)) ≅ M.over (U x)) := by
    refine ⟨(nonempty_over_iso_free_of_inj_of_surj M
      (fun a : ULift.{u} (Fin n) ↦ s x a.down) (fun V f ↦ (hbij x f).1)
      (fun V f t y hy ↦ ?_)).some.symm⟩
    obtain ⟨c, hc⟩ := (hbij x f).2 t
    refine ⟨V, 𝟙 V, hy, c, ?_⟩
    rw [res_id, Category.id_comp]
    exact hc.symm
  have hcov : (Opens.grothendieckTopology (X : Type u)).CoversTop U :=
    (Opens.coversTop_iff (X : Type u) U).mpr
      (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩)
  exact isFiniteLocallyFreeOfRank_of_free_iso_family.{u, u, u} n (fun _ ↦ ⟨Equiv.ulift⟩) U hcov
    fun x ↦ (key x).some

open Stacks.SheafOfModules in
/-- A sheaf of modules on a ringed space is finite locally free of rank `n` (Stacks Project,
Tag 01C6) if and only if every point has an open neighbourhood `U` with `n` sections over `U`
whose restrictions to every open `V ⊆ U` form a basis of the sections over `V`. This is the rank
`n` form of `Stacks.SheafOfModules.exists_localTrivialisation` and
`Stacks.SheafOfModules.isFiniteLocallyFree_of_combSections_bijective`. -/
theorem isFiniteLocallyFreeOfRank_iff_exists_frame (M : SheafOfModules.{u} R) (n : ℕ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M n ↔
      ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (s : Fin n → ToType (M.val.obj (op U))),
        ∀ ⦃V : Opens X⦄ (f : V ⟶ U), Function.Bijective
          fun c : Fin n → ToType (R.obj.obj (op V)) ↦ ∑ i, c i • res M f (s i) :=
  ⟨exists_frame_of_isFiniteLocallyFreeOfRank M n, isFiniteLocallyFreeOfRank_of_exists_frame M n⟩

end Site

section Scheme

variable {S : Scheme.{u}}

/-- XI.5.3: a Module on a scheme has frames of `n` sections locally (`IsLocallyFreeOfRank`) if
and only if it is finite locally free of rank `n` in the sense of the Stacks Project, Tag 01C6:
some open covering of `S` trivializes it, with fibre `𝒪ⁿ`. -/
theorem isLocallyFreeOfRank_iff_isFiniteLocallyFreeOfRank (M : S.Modules) (n : ℕ) :
    IsLocallyFreeOfRank M n ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M n := by
  refine Iff.trans ?_
    (isFiniteLocallyFreeOfRank_iff_exists_frame (R := S.ringCatSheaf) M n).symm
  refine forall_congr' fun x ↦ exists_congr fun U ↦ exists_congr fun hx ↦
    exists_congr fun s ↦ ?_
  have key (V : S.Opens) (hV : V ≤ U) :
      (fun c : Fin n → ToType (S.ringCatSheaf.obj.obj (op V)) ↦
        ∑ i, c i • Stacks.SheafOfModules.res M (homOfLE hV) (s i)) =
        Fintype.linearCombination Γ(S, V) (fun i ↦ resM M hV (s i)) :=
    funext fun c ↦ (Fintype.linearCombination_apply _ _ _).symm
  exact ⟨fun h V f ↦ (congrArg Function.Bijective (key V (leOfHom f))).mpr (h V (leOfHom f)),
    fun h V hV ↦ (congrArg Function.Bijective (key V hV)).mp (h (homOfLE hV))⟩

variable (S) in
/-- The finite locally free Modules of rank `n` on `S` (Stacks Project, Tag 01C6). -/
abbrev finiteLocallyFreeOfRank (n : ℕ) : ObjectProperty S.Modules :=
  fun M ↦ AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M n

variable (S) in
/-- The classes of Modules with local frames of `n` sections are the isomorphism classes of the
category of finite locally free Modules of rank `n`. -/
noncomputable def locallyFreeClassesEquiv (n : ℕ) :
    LocallyFreeClasses S n ≃
      Quotient (isIsomorphicSetoid (finiteLocallyFreeOfRank S n).FullSubcategory) :=
  Quotient.congr
    { toFun := fun M ↦ ⟨M.1, (isLocallyFreeOfRank_iff_isFiniteLocallyFreeOfRank M.1 n).1 M.2⟩
      invFun := fun M ↦
        ⟨M.obj, (isLocallyFreeOfRank_iff_isFiniteLocallyFreeOfRank M.obj n).2 M.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    fun _ _ ↦ ⟨fun ⟨e⟩ ↦ ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩,
      fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e⟩⟩

variable (S) in
/-- XI.5.3: `H¹(S_Zar, 𝒪_S(GL_n))`, the Zariski cohomology set of the sheaf of sections of
`GL_{n,S}`, is in bijection with the set of isomorphism classes of finite locally free Modules
of rank `n` on `S` (Stacks Project, Tag 01C6). The class of the torsor of frames
`Isom(M, 𝒪_Sⁿ)` of `M` corresponds to the class of `M`. -/
noncomputable def zariskiH1GLnEquivFiniteLocallyFreeOfRank (n : ℕ) :
    H1 (Opens.grothendieckTopology S) (zariskiSheaf (GLn S n)) ≃
      Quotient (isIsomorphicSetoid (finiteLocallyFreeOfRank S n).FullSubcategory) :=
  (zariskiH1GLnEquivLocallyFree S n).trans (locallyFreeClassesEquiv S n)

variable (S) in
/-- XI.5.3, "in particular, `H¹(S, GL(n)_S)` is identified with the set of classes, up to
isomorphism, of locally free Modules of rank `n` over `S`". Here `H¹(S, GL(n)_S)` is the set of
classes of fpqc torsors under the sheaf `T ↦ GL_n(Γ(T, 𝒪_T))` on `S`-schemes (SGA's principal
homogeneous bundles under the affine `S`-group `GL(n)_S` are representable such torsors, and
conversely by descent of affine schemes, which is not used here), and the Modules are the finite
locally free Modules of rank `n` of the Stacks Project, Tag 01C6. -/
noncomputable def h1GLnEquivFiniteLocallyFreeOfRank (n : ℕ) :
    H1 (fpqc S) (GLn S n) ≃
      Quotient (isIsomorphicSetoid (finiteLocallyFreeOfRank S n).FullSubcategory) :=
  (h1GLnEquivLocallyFree S n).trans (locallyFreeClassesEquiv S n)

end Scheme

end SGA.SGA1.ExposeXI
