/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.KanExtensionFormulas
import SGA.SGA4.ExposeII.CoveringFamilies
import SGA.SGA4.ExposeIII.Functoriality

/-!
# SGA 4, Exposé III, 2.2 and 3.7: cocontinuous functors and sheaves

* 2.2: a functor `u` from a small site is cocontinuous if and only if `û_*` sends sheaves to
  sheaves.
* 3.7: the finest topology on `D` for which given functors `C i → D` are cocontinuous.
-/

universe w u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

variable {C : Type w} [SmallCategory C] {D : Type u} [Category.{w} D] (f : C ⥤ D)

/-- How the formula `û_* F (Y) = Hom(u^* Y, F)` behaves when `Y` changes. -/
theorem ranObjEquiv_naturality (F : Cᵒᵖ ⥤ Type w) {Y Y' : D} (g : Y' ⟶ Y)
    (x : (f.op.ran.obj F).obj (op Y)) :
    ExposeI.ranObjEquiv f F Y' ((f.op.ran.obj F).map g.op x) =
      Functor.whiskerLeft f.op (yoneda.map g) ≫ ExposeI.ranObjEquiv f F Y x := by
  rw [ExposeI.ranObjEquiv, ExposeI.ranObjEquiv, Equiv.trans_apply, Equiv.trans_apply,
    ← yonedaEquiv_symm_naturality_left, Adjunction.homEquiv_naturality_left_symm]
  rfl

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- The closed subpresheaf of `u^* Y` made from a sieve on `Y`, as a section of `û_*` of the sheaf
of closed sieves. -/
def closedFamily {Y : D} (R : Sieve Y) :
    f.op ⋙ yoneda.obj Y ⟶ (Functor.closedSieves J).toFunctor where
  app Z := ↾fun g => ⟨J.close ((R.pullback g).functorPullback f), J.close_isClosed _⟩
  naturality Z W k := by
    ext g
    refine Subtype.ext ?_
    change J.close ((R.pullback (f.map k.unop ≫ g)).functorPullback f) =
      (J.close ((R.pullback g).functorPullback f)).pullback k.unop
    rw [← J.pullback_close]
    congr 1
    ext T t
    change R (f.map t ≫ f.map k.unop ≫ g) ↔ R (f.map (t ≫ k.unop) ≫ g)
    rw [f.map_comp, Category.assoc]

/-- III.2.2, "the condition is sufficient": if `û_*` sends sheaves to sheaves, then `u` is
cocontinuous. -/
theorem isCocontinuous_of_ran_isSheaf
    (h : ∀ F : Sheaf J (Type w), Presheaf.IsSheaf K (f.op.ran.obj F.obj)) :
    f.IsCocontinuous J K where
  cover_lift {Y} R hR := by
    let Ω : Sheaf J (Type w) :=
      ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 (classifier_isSheaf J)⟩
    have hΩ := (isSheaf_iff_isSheaf_of_type _ _).1 (h Ω) R hR
    let e := ExposeI.ranObjEquiv f Ω.obj (f.obj Y)
    -- the sections made from `R` and from the maximal sieve agree on `R`
    have heq : e.symm (closedFamily f J R) = e.symm (closedFamily f J ⊤) := by
      refine hΩ.isSeparatedFor.ext fun Z g hg => ?_
      refine (ExposeI.ranObjEquiv f Ω.obj Z).injective ?_
      rw [ranObjEquiv_naturality, ranObjEquiv_naturality, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      ext W t
      refine Subtype.ext ?_
      change J.close ((R.pullback (t ≫ g)).functorPullback f) =
        J.close (((⊤ : Sieve (f.obj Y)).pullback (t ≫ g)).functorPullback f)
      congr 1
      have h₁ : R.pullback (t ≫ g) = ⊤ :=
        (Sieve.mem_iff_pullback_eq_top _).1 (R.downward_closed hg t)
      rw [h₁, Sieve.pullback_top]
    have heq' := congrArg (fun s : f.op ⋙ yoneda.obj (f.obj Y) ⟶ Ω.obj =>
      ((s.app (op Y) (𝟙 (f.obj Y))).1 : Sieve Y)) (e.symm.injective heq)
    have h₂ : J.close ((R.pullback (𝟙 _)).functorPullback f) =
      J.close (((⊤ : Sieve (f.obj Y)).pullback (𝟙 _)).functorPullback f) := heq'
    rw [Sieve.pullback_id, Sieve.pullback_top] at h₂
    rw [← J.close_eq_top_iff_mem, h₂, J.close_eq_top_iff_mem]
    exact J.top_mem Y

/-- III.2.2: a functor `u` from a small site is cocontinuous if and only if `û_*` sends sheaves of
sets to sheaves. -/
theorem isCocontinuous_iff_ran_isSheaf : f.IsCocontinuous J K ↔
    ∀ F : Sheaf J (Type w), Presheaf.IsSheaf K (f.op.ran.obj F.obj) :=
  ⟨fun _ F => ran_isSheaf_of_isCocontinuous (J := J) K f F, isCocontinuous_of_ran_isSheaf f J K⟩

/-- III.3.7: let `u i : C i → D` be functors from small sites. There is a finest topology on `D` for
which all the `u i` are cocontinuous: the finest one for which the presheaves `û_* F`, for `F` a
sheaf on some `C i`, are sheaves. (SGA also asks that `D` be small.) -/
theorem isCocontinuous_iff_le {I : Type*} {C : I → Type w} [∀ i, SmallCategory (C i)]
    (J : ∀ i, GrothendieckTopology (C i)) (f : ∀ i, C i ⥤ D) (K : GrothendieckTopology D) :
    (∀ i, (f i).IsCocontinuous (J i) K) ↔ K ≤ Sheaf.finestTopology
      {P : Dᵒᵖ ⥤ Type w | ∃ (i : I) (F : Sheaf (J i) (Type w)), P = (f i).op.ran.obj F.obj} := by
  constructor
  · intro h
    refine Sheaf.le_finestTopology _ K ?_
    rintro _ ⟨i, F, rfl⟩
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      ((isCocontinuous_iff_ran_isSheaf (f i) (J i) K).1 (h i) F)
  · intro h i
    refine (isCocontinuous_iff_ran_isSheaf (f i) (J i) K).2 fun F => ?_
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_of_le _ h (Sheaf.sheaf_for_finestTopology _ ⟨i, F, rfl⟩)

end SGA.SGA4.ExposeIII
