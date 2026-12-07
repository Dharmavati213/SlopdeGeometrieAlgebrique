/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SheafCohomologyLeray

/-!
# Direct images of constant sheaves along locally trivial maps

Let `f : Z → S` be locally trivial, over a base with arbitrarily small contractible open sets. Let `A` be a small
abelian group such that every fibre `P` satisfies `Hⁿ(P, A) = 0` for `n ≥ 2` and has finite `H⁰(P, A)` and
`H¹(P, A)`. Then

* `TopCat.SheafH.locallyZero_of_locallyTrivial`: `Rⁿ f_* A = 0` for `n ≥ 2`;
* `TopCat.SheafH.isFiniteLocConst_pushforward`, `TopCat.SheafH.isFiniteLocConst_firstImage`: `f_* A` and `R¹ f_* A`
  are locally constant with finite stalks.

The proof is homotopy invariance: for contractible `D' ⊆ D`, restriction from `D × P` to `D' × P` is bijective.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology Topology

universe u

namespace TopCat.SheafH

/-! ### Constant coefficients over an open subset -/

section ConstExt

variable {X Y Z : TopCat.{u}}

/-- The map `Extⁿ(freeOpen W, A) → Hⁿ(X, A)` for `p : X → Y` with image in `W`. -/
noncomputable def constExt (p : X ⟶ Y) (W : Opens Y) (h : ⊤ ≤ (Opens.map p).obj W)
    (A : AddCommGrpCat.{u}) (n : ℕ) :
    Ext.{u} (freeOpen W) ((cst Y).obj A) n →+ CategoryTheory.Sheaf.H.{u} ((cst X).obj A) n :=
  (CategoryTheory.Sheaf.H.map ((constantSheafIsoPullback p).inv.app A) n).comp
    (extOpenToH p W h _ n)

theorem constExt_bijective (p : X ⟶ Y) (hp : IsOpenEmbedding p) (W : Opens Y)
    (hW : (W : Set Y) = Set.range p) (h : ⊤ ≤ (Opens.map p).obj W) (A : AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (constExt p W h A n) :=
  (sheafH_map_bijective ((constantSheafIsoPullback p).inv.app A) n).comp
    (extOpenToH_bijective p hp W hW h _ n)

theorem constExt_restrict (p : X ⟶ Y) (v : Z ⟶ X) {W' W : Opens Y} (hW : W' ≤ W)
    (h : ⊤ ≤ (Opens.map p).obj W) (h' : ⊤ ≤ (Opens.map (v ≫ p)).obj W') (A : AddCommGrpCat.{u}) (n : ℕ)
    (x : Ext.{u} (freeOpen W) ((cst Y).obj A) n) :
    constExt (v ≫ p) W' h' A n ((Ext.mk₀ (freeOpenMap hW)).comp x (zero_add n)) =
      constantCohomologyPullback v A n (constExt p W h A n x) := by
  simp only [constExt, AddMonoidHom.comp_apply]
  rw [extOpenToH_restrict p v hW h h', constantCohomologyPullback_apply, cohomologyPullback_map,
    ← CategoryTheory.Sheaf.H.map_comp_apply, ← CategoryTheory.Sheaf.H.map_comp_apply,
    constantSheafIsoPullback_comp_inv]
  rfl

end ConstExt

/-- The inclusion of a fibre in a product. -/
noncomputable def fibreIncl (D P : TopCat.{u}) (y : D) : P ⟶ TopCat.of (D × P) :=
  TopCat.ofHom ⟨fun p => (y, p), by fun_prop⟩

/-- Cohomology with coefficients `A` does not change when a contractible factor is added. (This is true for all `A`;
it is proved here for the groups that are needed.) -/
def ProdInvariant (A : AddCommGrpCat.{u}) : Prop :=
  ∀ (D P : TopCat.{u}) [ContractibleSpace D] (y : D) (n : ℕ),
    Function.Bijective (constantCohomologyPullback (fibreIncl D P y) A n)

/-! ### Locally constant sheaves -/

section LocConst

variable {S : TopCat.{u}}

/-- The sheaf `G` is locally constant with finite stalks: near every point there is a finite group `A` and a
map from `A` to the sections whose germs give bijections from `A` to the stalks. -/
def IsFiniteLocConst (G : AbSh S) : Prop :=
  ∀ s : S, ∃ (D : Opens S) (_ : s ∈ D) (A : AddCommGrpCat.{u}) (_ : Finite A)
    (σ : A →+ G.obj.obj (op D)), ∀ (y : S) (hy : y ∈ D),
      Function.Bijective fun a : A => TopCat.Presheaf.germ (X := S) G.obj D y hy (σ a)

end LocConst

/-! ### Locally trivial maps -/

section Fibration

variable {Z S : TopCat.{u}}

/-- A trivialization of `f` over an open subset `D₀` of the base, with fibre `P`. -/
structure TrivialOver (f : Z ⟶ S) (D₀ : Opens S) (P : TopCat.{u}) where
  /-- The inclusion of the product. -/
  map : TopCat.of (D₀ × P) ⟶ Z
  isOpenEmbedding : IsOpenEmbedding map
  range_eq : Set.range map = f ⁻¹' D₀
  proj : ∀ (d : D₀) (p : P), f (map (d, p)) = d

variable {f : Z ⟶ S} {D₀ : Opens S} {P : TopCat.{u}}

namespace TrivialOver

variable (Φ : TrivialOver f D₀ P)

/-- The inclusion of the product over a smaller open subset. -/
def incl {D : Opens S} (hD : D ≤ D₀) : TopCat.of (D × P) ⟶ Z :=
  TopCat.ofHom ⟨fun z => (⟨z.1.1, hD z.1.2⟩, z.2), by fun_prop⟩ ≫ Φ.map

theorem incl_apply {D : Opens S} (hD : D ≤ D₀) (z : D × P) :
    Φ.incl hD z = Φ.map (⟨z.1.1, hD z.1.2⟩, z.2) := rfl

theorem isOpenEmbedding_incl {D : Opens S} (hD : D ≤ D₀) : IsOpenEmbedding (Φ.incl hD) := by
  have h1 : IsOpenEmbedding fun d : D => (⟨d.1, hD d.2⟩ : D₀) :=
    IsOpenEmbedding.of_comp _ D₀.isOpenEmbedding D.isOpenEmbedding
  exact Φ.isOpenEmbedding.comp (h1.prodMap (IsOpenEmbedding.id (X := P)))

theorem range_incl {D : Opens S} (hD : D ≤ D₀) :
    (((Opens.map f).obj D : Opens Z) : Set Z) = Set.range (Φ.incl hD) := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Set.range Φ.map := Φ.range_eq ▸ (hD hz : f z ∈ D₀)
    obtain ⟨⟨d, p⟩, rfl⟩ := hz'
    have hd : (d : S) ∈ D := by
      have : f (Φ.map (d, p)) ∈ D := hz
      rwa [Φ.proj] at this
    exact ⟨(⟨d, hd⟩, p), rfl⟩
  · rintro ⟨⟨d, p⟩, rfl⟩
    have h1 : f (Φ.map (⟨d.1, hD d.2⟩, p)) ∈ D := by
      rw [Φ.proj]
      exact d.2
    exact h1

theorem top_le {D : Opens S} (hD : D ≤ D₀) : ⊤ ≤ (Opens.map (Φ.incl hD)).obj ((Opens.map f).obj D) :=
  fun z _ => by
    have : Φ.incl hD z ∈ (((Opens.map f).obj D : Opens Z) : Set Z) := by
      rw [Φ.range_incl hD]
      exact ⟨z, rfl⟩
    exact this

/-- Classes over `D` restricted to the fibre over `y`. -/
noncomputable def toFibre {D : Opens S} (hD : D ≤ D₀) (y : D) (A : AddCommGrpCat.{u}) (n : ℕ) :
    Ext.{u} (freeOpen ((Opens.map f).obj D)) ((cst.{u} Z).obj A) n →+
      CategoryTheory.Sheaf.H.{u} ((cst.{u} P).obj A) n :=
  (constantCohomologyPullback (fibreIncl (TopCat.of D) P y) A n).comp
    (constExt (Φ.incl hD) ((Opens.map f).obj D) (Φ.top_le hD) A n)

theorem toFibre_bijective {D : Opens S} (hD : D ≤ D₀) [ContractibleSpace D] (y : D)
    (A : AddCommGrpCat.{u}) (hA : ProdInvariant A) (n : ℕ) : Function.Bijective (Φ.toFibre hD y A n) := by
  have h1 := hA (TopCat.of D) P y n
  have h2 := constExt_bijective _ (Φ.isOpenEmbedding_incl hD) _ (Φ.range_incl hD) (Φ.top_le hD) A n
  have h3 := h1.comp h2
  exact h3

theorem toFibre_restrict {D' D : Opens S} (hD : D ≤ D₀) (h : D' ≤ D) (y : D') (A : AddCommGrpCat.{u})
    (n : ℕ) (x : Ext.{u} (freeOpen ((Opens.map f).obj D)) ((cst.{u} Z).obj A) n) :
    Φ.toFibre (h.trans hD) y A n
        ((Ext.mk₀ (freeOpenMap ((Opens.map f).monotone h))).comp x (zero_add n)) =
      Φ.toFibre hD ⟨y.1, h y.2⟩ A n x := by
  let v : TopCat.of (D' × P) ⟶ TopCat.of (D × P) :=
    TopCat.ofHom ⟨fun z => (⟨z.1.1, h z.1.2⟩, z.2), by fun_prop⟩
  have h1 := constExt_restrict (Φ.incl hD) v ((Opens.map f).monotone h) (Φ.top_le hD)
    (Φ.top_le (h.trans hD)) A n x
  have h2 := congrArg (constantCohomologyPullback (fibreIncl (TopCat.of D') P y) A n) h1
  refine h2.trans ?_
  rw [← constantCohomologyPullback_comp]
  rfl

include Φ in
/-- Restriction between contractible open subsets of the base is bijective. -/
theorem restrict_bijective {D' D : Opens S} (hD : D ≤ D₀) (h : D' ≤ D) [ContractibleSpace D']
    [ContractibleSpace D] (A : AddCommGrpCat.{u}) (hA : ProdInvariant A) (n : ℕ) :
    Function.Bijective fun x : Ext.{u} (freeOpen ((Opens.map f).obj D)) ((cst.{u} Z).obj A) n =>
      (Ext.mk₀ (freeOpenMap ((Opens.map f).monotone h))).comp x (zero_add n) := by
  have : Nonempty D' := inferInstance
  let y : D' := Classical.arbitrary D'
  have h1 := Φ.toFibre_bijective (h.trans hD) y A hA n
  have h2 := Φ.toFibre_bijective hD ⟨y.1, h y.2⟩ A hA n
  refine (Function.Bijective.of_comp_iff' h1 _).1 ?_
  have h3 : (Φ.toFibre (h.trans hD) y A n) ∘ (fun x : Ext.{u} (freeOpen ((Opens.map f).obj D))
      ((cst.{u} Z).obj A) n => (Ext.mk₀ (freeOpenMap ((Opens.map f).monotone h))).comp x (zero_add n)) =
      Φ.toFibre hD ⟨y.1, h y.2⟩ A n := funext fun x => Φ.toFibre_restrict hD h y A n x
  rw [h3]
  exact h2

end TrivialOver

end Fibration

theorem restrict_sections_bijective {Z : TopCat.{u}} {F : AbSh Z} {W' W : Opens Z} (hW : W' ≤ W)
    (h : Function.Bijective fun x : Ext.{u} (freeOpen W) F 0 =>
      (Ext.mk₀ (freeOpenMap hW)).comp x (zero_add 0)) :
    Function.Bijective (F.obj.map (homOfLE hW).op) := by
  have h3 : Function.Bijective fun t : F.obj.obj (op W) =>
      (Ext.mk₀ ((freeOpenHomEquiv W F).symm t) : Ext.{u} _ _ 0) :=
    (Ext.mk₀_bijective _ _).comp (freeOpenHomEquiv W _).symm.bijective
  have h5 : Function.Bijective fun t : F.obj.obj (op W') =>
      (Ext.mk₀ ((freeOpenHomEquiv W' F).symm t) : Ext.{u} _ _ 0) :=
    (Ext.mk₀_bijective _ _).comp (freeOpenHomEquiv _ _).symm.bijective
  refine (Function.Bijective.of_comp_iff' h5 _).1 ?_
  convert h.comp h3 using 1
  funext t
  refine Eq.trans ?_ (Ext.mk₀_comp_mk₀ _ _).symm
  simp only [Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, freeOpenHomEquiv_freeOpenMap_comp, Equiv.apply_symm_apply]

/-! ### Direct images of a constant sheaf -/

section Direct

variable {Z S : TopCat.{u}} (f : Z ⟶ S)

/-- `f` is locally trivial, over a base with arbitrarily small contractible open sets, and all fibres have
the cohomology of a curve with coefficients `A`: finite in degrees `0` and `1`, zero in degrees `≥ 2`. -/
structure IsCurveFibration (A : AddCommGrpCat.{u}) : Prop where
  prodInvariant : ProdInvariant A
  exists_contractible : ∀ (s : S) (V : Opens S), s ∈ V →
    ∃ D : Opens S, s ∈ D ∧ D ≤ V ∧ ContractibleSpace D
  exists_trivialOver : ∀ s : S, ∃ (D₀ : Opens S) (_ : s ∈ D₀) (P : TopCat.{u}) (_ : TrivialOver f D₀ P),
    (∀ n, 2 ≤ n → Subsingleton (CategoryTheory.Sheaf.H.{u} ((cst.{u} P).obj A) n)) ∧
    ∀ n, n < 2 → Finite (CategoryTheory.Sheaf.H.{u} ((cst.{u} P).obj A) n)

variable {f} {A : AddCommGrpCat.{u}}

/-- `Rⁿ f_* A = 0` for `n ≥ 2`. -/
theorem IsCurveFibration.locallyZero (h : IsCurveFibration f A) (n : ℕ) (hn : 2 ≤ n) :
    LocallyZero f ((cst Z).obj A) n := by
  intro V x s hs
  obtain ⟨D₀, hsD₀, P, Φ, h2, -⟩ := h.exists_trivialOver s
  obtain ⟨D, hsD, hDV, hD⟩ := h.exists_contractible s (V ⊓ D₀) ⟨hs, hsD₀⟩
  refine ⟨D, hDV.trans inf_le_left, hsD, ?_⟩
  have h3 := Φ.toFibre_bijective (hDV.trans inf_le_right) (⟨s, hsD⟩ : D) A h.prodInvariant n
  have := h2 n hn
  exact h3.1 (Subsingleton.elim _ _)

theorem IsCurveFibration.finite_ext (h : IsCurveFibration f A) (s : S) :
    ∃ (D₀ : Opens S) (_ : s ∈ D₀), ∀ (D : Opens S), D ≤ D₀ → ContractibleSpace D →
      (∀ n, n < 2 → Finite (Ext.{u} (freeOpen ((Opens.map f).obj D)) ((cst Z).obj A) n)) ∧
      ∀ (D' : Opens S) (hD' : D' ≤ D), ContractibleSpace D' → ∀ n, Function.Bijective
        fun x : Ext.{u} (freeOpen ((Opens.map f).obj D)) ((cst Z).obj A) n =>
          (Ext.mk₀ (freeOpenMap ((Opens.map f).monotone hD'))).comp x (zero_add n) := by
  obtain ⟨D₀, hsD₀, P, Φ, -, hfin⟩ := h.exists_trivialOver s
  refine ⟨D₀, hsD₀, fun D hD hDc => ⟨fun n hn => ?_, fun D' hD' hDc' n =>
    Φ.restrict_bijective hD hD' A h.prodInvariant n⟩⟩
  have := hfin n hn
  have : Nonempty D := inferInstance
  exact Finite.of_injective _
    (Φ.toFibre_bijective hD (Classical.arbitrary D) A h.prodInvariant n).1

/-- `f_* A` is locally constant with finite stalks. -/
theorem IsCurveFibration.isFiniteLocConst_pushforward (h : IsCurveFibration f A) :
    IsFiniteLocConst ((sheafPushforward f).obj ((cst Z).obj A)) := by
  intro s
  obtain ⟨D₀, hsD₀, hD₀⟩ := h.finite_ext s
  obtain ⟨D, hsD, hDD₀, hDc⟩ := h.exists_contractible s D₀ hsD₀
  obtain ⟨hfin, hres⟩ := hD₀ D hDD₀ hDc
  let G := (sheafPushforward f).obj ((cst Z).obj A)
  let W := (Opens.map f).obj D
  have hfin0 : Finite (((cst Z).obj A).obj.obj (op W)) := by
    have := hfin 0 (by norm_num)
    exact Finite.of_surjective (fun x : Ext.{u} (freeOpen W) ((cst Z).obj A) 0 =>
      freeOpenHomEquiv W _ (Ext.homEquiv₀ x))
      ((freeOpenHomEquiv W _).surjective.comp Ext.homEquiv₀.surjective)
  -- restriction of sections to contractible open subsets is bijective
  have hb : ∀ (D' : Opens S) (hD' : D' ≤ D), ContractibleSpace D' →
      Function.Bijective (G.obj.map (homOfLE hD').op) := by
    intro D' hD' hDc'
    exact restrict_sections_bijective ((Opens.map f).monotone hD') (hres D' hD' hDc' 0)
  refine ⟨D, hsD, G.obj.obj (op D), hfin0, AddMonoidHom.id _, fun y hy => ⟨fun a b hab => ?_, fun g => ?_⟩⟩
  · obtain ⟨V, hyV, i₁, i₂, hV⟩ := TopCat.Presheaf.germ_eq (X := S) G.obj y hy hy a b hab
    obtain ⟨D', hyD', hD'V, hDc'⟩ := h.exists_contractible y V hyV
    apply (hb D' (hD'V.trans i₁.le) hDc').1
    have h1 := congrArg (G.obj.map (homOfLE hD'V).op) hV
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp] at h1
    exact h1
  · obtain ⟨V, hyV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := S) G.obj g
    obtain ⟨D', hyD', hD'V, hDc'⟩ := h.exists_contractible y (V ⊓ D) ⟨hyV, hy⟩
    obtain ⟨a, ha⟩ := (hb D' (hD'V.trans inf_le_right) hDc').2
      (G.obj.map (homOfLE (hD'V.trans inf_le_left)).op t)
    refine ⟨a, ?_⟩
    have h1 := TopCat.Presheaf.germ_res_apply (X := S) G.obj (homOfLE (hD'V.trans inf_le_right)) y hyD' a
    have h2 := TopCat.Presheaf.germ_res_apply (X := S) G.obj (homOfLE (hD'V.trans inf_le_left)) y hyD' t
    exact h1.symm.trans ((congrArg _ ha).trans h2)

end Direct

end TopCat.SheafH
