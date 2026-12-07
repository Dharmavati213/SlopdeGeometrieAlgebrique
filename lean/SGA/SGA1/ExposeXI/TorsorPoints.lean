/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianH1
import SGA.Foundations.Etale.TorsorPresheaf

/-!
# SGA 1, Exposé XI.6.11: points of torsors

Let `Q` be a torsor over an object `X`, under a sheaf of groups `M`. We write down the basic facts about the set `Q.pt p` of
points of `Q` over a point `p : T ⟶ X`.

* `OverTorsor.pt`, `OverTorsor.res`: the points over `p`, and their restrictions.
* `OverTorsor.exists_glue`: a function of the points of `Q`, with values in a sheaf, comes from a section over `X`, if it does
  not depend on the choice of the point over `p`.
* `OverTorsor.ofPt`: a map of torsors given on points.
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {M N : Cᵒᵖ ⥤ GrpCat.{w}} {X : C}

/-- A torsor over `X`, under the restriction to `X` of a presheaf of groups. -/
abbrev OverTorsor (J : GrothendieckTopology C) (M : Cᵒᵖ ⥤ GrpCat.{w}) (X : C) : Type _ :=
  Torsor (J.over X) (PresheafOfGroups.over M X)

namespace OverTorsor

variable (Q : OverTorsor J M X)

/-- The points of `Q` over `p`. -/
def pt {T : C} (p : T ⟶ X) : Type w := Q.obj.obj (op (Over.mk p))

instance {T : C} (p : T ⟶ X) : MulAction (M.obj (op T)) (Q.pt p) where
  smul g x := Q.smul (op (Over.mk p)) g x
  one_smul x := Q.one_smul (op (Over.mk p)) x
  mul_smul g h x := Q.mul_smul (op (Over.mk p)) g h x

/-- The restriction of points along `a : T' ⟶ T`. -/
def res {T T' : C} {p : T ⟶ X} {p' : T' ⟶ X} (a : T' ⟶ T) (h : a ≫ p = p') (x : Q.pt p) : Q.pt p' :=
  Q.obj.map (Over.homMk a h : Over.mk p' ⟶ Over.mk p).op x

variable {Q}

lemma res_res {T T' T'' : C} {p : T ⟶ X} {p' : T' ⟶ X} {p'' : T'' ⟶ X} (a : T' ⟶ T) (h : a ≫ p = p') (b : T'' ⟶ T')
    (h' : b ≫ p' = p'') (x : Q.pt p) (h'' : (b ≫ a) ≫ p = p'' := by rw [Category.assoc, h, h']) :
    Q.res b h' (Q.res a h x) = Q.res (b ≫ a) h'' x := by
  have := congrArg (fun f ↦ f x) (Q.obj.map_comp (Over.homMk a h : Over.mk p' ⟶ Over.mk p).op
    (Over.homMk b h' : Over.mk p'' ⟶ Over.mk p').op)
  exact this.symm

lemma res_congr {T T' : C} {p : T ⟶ X} {p' : T' ⟶ X} {a b : T' ⟶ T} (h : a ≫ p = p') (hab : a = b) (x : Q.pt p) :
    Q.res a h x = Q.res b (by rw [← hab, h]) x := by
  subst hab
  rfl

lemma res_id {T : C} {p : T ⟶ X} (h : 𝟙 T ≫ p = p) (x : Q.pt p) : Q.res (𝟙 T) h x = x :=
  congrArg (fun f ↦ f x) (Q.obj.map_id (op (Over.mk p)))

lemma res_smul {T T' : C} {p : T ⟶ X} {p' : T' ⟶ X} (a : T' ⟶ T) (h : a ≫ p = p') (g : M.obj (op T)) (x : Q.pt p) :
    Q.res a h (g • x) = M.map a.op g • Q.res a h x :=
  Q.map_smul (Over.homMk a h : Over.mk p' ⟶ Over.mk p).op g x

lemma exists_smul {T : C} {p : T ⟶ X} (x y : Q.pt p) : ∃ g : M.obj (op T), g • x = y :=
  (Q.existsUnique_smul (op (Over.mk p)) x y).exists

lemma smul_left_inj {T : C} {p : T ⟶ X} {g h : M.obj (op T)} {x : Q.pt p} (e : g • x = h • x) : g = h :=
  (Q.existsUnique_smul (op (Over.mk p)) x (h • x)).unique e rfl

variable (Q) in
lemma exists_local {T : C} (p : T ⟶ X) : ∃ R ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), R f → Nonempty (Q.pt (f ≫ p)) := by
  obtain ⟨R, hR, hz⟩ := Q.locallyNonempty (Over.mk p)
  refine ⟨Sieve.overEquiv (Over.mk p) R, hR, fun V f hf ↦ ?_⟩
  exact hz _ ((Sieve.overEquiv_iff _ _).1 hf)

/-- Points which agree locally are equal. -/
lemma pt_ext {T : C} {p : T ⟶ X} {x y : Q.pt p} (R : Sieve T) (hR : R ∈ J T)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ T), R f → Q.res f rfl x = Q.res f rfl y) : x = y := by
  refine (Q.isSheaf _ (J.overEquiv_symm_mem_over (Over.mk p) R hR)).isSeparatedFor.ext fun V f hf ↦ ?_
  have hV : f.left ≫ p = V.hom := Over.w f
  have := h f.left ((Sieve.overEquiv_symm_iff _ _).1 hf)
  have := congrArg (Q.res (𝟙 V.left) (by rw [Category.id_comp, hV])) this
  rw [res_res (h'' := by rw [Category.id_comp, hV]), res_res (h'' := by rw [Category.id_comp, hV]),
    res_congr _ (Category.id_comp _), res_congr _ (Category.id_comp _)] at this
  exact this

omit Q in
/-- Let `h p` be a set of sections of the sheaf `N` over `T`, for every `p : T ⟶ X`. Suppose that `h` is stable under
restriction, that `h p` has at most one element, and that `h p` is not empty locally. Then the elements of all the `h p`
come from one section over `X`. -/
theorem exists_glue (hN : Presieve.IsSheaf J (N ⋙ CategoryTheory.forget GrpCat))
    (h : ∀ ⦃T : C⦄, (T ⟶ X) → Set (N.obj (op T)))
    (hres : ∀ ⦃T T' : C⦄ (p : T ⟶ X) (a : T' ⟶ T) (v : N.obj (op T)), v ∈ h p → N.map a.op v ∈ h (a ≫ p))
    (hsub : ∀ ⦃T : C⦄ (p : T ⟶ X), (h p).Subsingleton)
    (hloc : ∃ R ∈ J X, ∀ ⦃V : C⦄ (f : V ⟶ X), R f → (h f).Nonempty) :
    ∃ H : N.obj (op X), ∀ ⦃T : C⦄ (p : T ⟶ X), ∀ v ∈ h p, v = N.map p.op H := by
  obtain ⟨R, hR, hz⟩ := hloc
  choose z hz using hz
  let fam : Presieve.FamilyOfElements (N ⋙ CategoryTheory.forget GrpCat) (R : Presieve X) := fun V f hf ↦ z f hf
  have hfam : fam.Compatible := by
    intro V₁ V₂ T g₁ g₂ a₁ a₂ h₁ h₂ e
    have e₁ := hres a₁ g₁ _ (hz a₁ h₁)
    have e₂ := hres a₂ g₂ _ (hz a₂ h₂)
    rw [← e] at e₂
    exact hsub _ e₁ e₂
  obtain ⟨H, hH, -⟩ := hN R hR fam hfam
  refine ⟨H, fun T p v hv ↦ ?_⟩
  refine (hN _ (J.pullback_stable p hR)).isSeparatedFor.ext fun V f hf ↦ ?_
  have e₁ : N.map (f ≫ p).op H = z (f ≫ p) hf := hH (f ≫ p) hf
  have e₂ := hsub _ (hres p f v hv) (hz (f ≫ p) hf)
  change N.map f.op v = N.map f.op (N.map p.op H)
  rw [e₂, ← e₁, op_comp, N.map_comp]
  rfl

/-- The value on a point of `M` of a homomorphism over `X`. -/
def overApp (β : PresheafOfGroups.over M X ⟶ PresheafOfGroups.over N X) {T : C} (p : T ⟶ X) (g : M.obj (op T)) :
    N.obj (op T) := β.app (op (Over.mk p)) g

/-- A map of torsors, given on points. -/
def ofPt {Q' : OverTorsor J N X} (β : PresheafOfGroups.over M X ⟶ PresheafOfGroups.over N X)
    (f : ∀ ⦃T : C⦄ (p : T ⟶ X), Q.pt p → Q'.pt p)
    (hf : ∀ ⦃T T' : C⦄ (p : T ⟶ X) (a : T' ⟶ T) (x : Q.pt p), f (a ≫ p) (Q.res a rfl x) = Q'.res a rfl (f p x))
    (hsmul : ∀ ⦃T : C⦄ (p : T ⟶ X) (g : M.obj (op T)) (x : Q.pt p), f p (g • x) = overApp β p g • f p x) :
    Torsor.HomOver β Q Q' where
  hom :=
    { app U := ↾(f U.unop.hom)
      naturality U V a := by
        ext x
        have hw : a.unop.left ≫ U.unop.hom = V.unop.hom := Over.w a.unop
        have hres (x : Q.pt U.unop.hom) (p : V.unop.left ⟶ X) (hp : a.unop.left ≫ U.unop.hom = p) :
            f p (Q.res a.unop.left hp x) = Q'.res a.unop.left hp (f _ x) := by
          subst hp
          exact hf _ _ _
        exact hres x _ hw }
  map_smul U g x := hsmul U.unop.hom g x

/-- The value of a map of torsors on points. -/
def mapPt {Q' : OverTorsor J N X} {β : PresheafOfGroups.over M X ⟶ PresheafOfGroups.over N X} (φ : Torsor.HomOver β Q Q')
    {T : C} (p : T ⟶ X) (x : Q.pt p) : Q'.pt p := φ.hom.app (op (Over.mk p)) x

lemma mapPt_res {Q' : OverTorsor J N X} {β : PresheafOfGroups.over M X ⟶ PresheafOfGroups.over N X}
    (φ : Torsor.HomOver β Q Q') {T T' : C} {p : T ⟶ X} {p' : T' ⟶ X} (a : T' ⟶ T) (h : a ≫ p = p') (x : Q.pt p) :
    mapPt φ p' (Q.res a h x) = Q'.res a h (mapPt φ p x) :=
  NatTrans.naturality_apply φ.hom (Over.homMk a h : Over.mk p' ⟶ Over.mk p).op x

lemma mapPt_smul {Q' : OverTorsor J N X} {β : PresheafOfGroups.over M X ⟶ PresheafOfGroups.over N X}
    (φ : Torsor.HomOver β Q Q') {T : C} (p : T ⟶ X) (g : M.obj (op T)) (x : Q.pt p) :
    mapPt φ p (g • x) = overApp β p g • mapPt φ p x :=
  φ.map_smul (op (Over.mk p)) g x

end OverTorsor

end SGA.SGA1.ExposeXI
