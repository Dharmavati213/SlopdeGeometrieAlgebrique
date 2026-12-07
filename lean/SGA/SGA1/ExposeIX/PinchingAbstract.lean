/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.DescentPresentation
import SGA.SGA1.ExposeIX.PinchingGroup

/-!
# SGA 1, IX.5.4 for abstract descent diagrams

Let `D` be a descent diagram `C' ⇉ C'' ⇶ C'''` (in the application: the étale coverings of `S'`,
`S''`, `S'''`). `AbstractPinching D F I` contains the fibre functors and the paths of IX.5.4:

* the fibre functor `F` at the base point of `S'`, the fibre functors `Fx s x` at the points `x` of
  the sets `I s`, and paths `γ s x : Fx s x ≅ F`;
* the fibre functors `G₀` at a point of the diagonal of `S''` and `G s x y` at the pairs of points
  of `I s`, with a path `i s x` from the pair `(x, x)` to the point of the diagonal;
* the fibre functors `H₀` at a point of the small diagonal of `S'''` and `H s x y z` at the triples.

From this we make the classes of paths of IX.5.1 (`pathData`) and check that all `a_i` are `1`. So
the group of IX.5.1 is the free product of `Aut F` and of a free group:
`isGaloisTypeCompletion_hom`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w t₁ t₂ t

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits PreGaloisCategory

namespace SGA.SGA1.ExposeIX

variable {C' : Type u₁} [Category.{v₁} C'] {C'' : Type u₂} [Category.{v₂} C'']
  {C''' : Type u₃} [Category.{v₃} C'''] {D : DescentDiagram C' C'' C'''}

namespace DescentDiagram.PathData

variable {E'' : Type t₁} {E''' : Type t₂} {F : C' ⥤ FintypeCat.{w}}
  {F'' : E'' → C'' ⥤ FintypeCat.{w}} {F''' : E''' → C''' ⥤ FintypeCat.{w}}
  (P : D.PathData (fun _ : PUnit.{t + 1} ↦ F) F'' F''')

/-- If the two classes of paths from a test point of `S'''` to the first factor agree, `a₁ = 1`. -/
lemma a₁_eq_one (t : E''')
    (h : ∀ Y (z : (F''' t).obj (D.p₂₁.obj (D.p₁.obj Y))),
      (P.d₁ (P.q₃₁ t)).hom.app Y ((P.d₃₁ t).hom.app _ ((F''' t).map (D.e₁.hom.app Y) z)) =
        (P.d₁ (P.q₂₁ t)).hom.app Y ((P.d₂₁ t).hom.app _ z)) :
    P.a₁ t = 1 := by
  apply Iso.ext
  ext Y x
  obtain ⟨z, rfl⟩ := P.exists_d₂₁ t x
  exact (P.α₁_app t Y z).trans (h Y z)

/-- If the two classes of paths from a test point of `S'''` to the second factor agree,
`a₂ = 1`. -/
lemma a₂_eq_one (t : E''')
    (h : ∀ Y (z : (F''' t).obj (D.p₂₁.obj (D.p₂.obj Y))),
      (P.d₁ (P.q₃₂ t)).hom.app Y ((P.d₃₂ t).hom.app _ ((F''' t).map (D.e₂.hom.app Y) z)) =
        (P.d₂ (P.q₂₁ t)).hom.app Y ((P.d₂₁ t).hom.app _ z)) :
    P.a₂ t = 1 := by
  apply Iso.ext
  ext Y x
  obtain ⟨z, rfl⟩ : ∃ z, (P.d₂ _).hom.app Y ((P.d₂₁ t).hom.app _ z) = x :=
    ⟨(P.d₂₁ t).inv.app _ ((P.d₂ _).inv.app Y x), by simp⟩
  exact (P.α₂_app t Y z).trans (h Y z)

/-- If the two classes of paths from a test point of `S'''` to the third factor agree, `a₃ = 1`. -/
lemma a₃_eq_one (t : E''')
    (h : ∀ Y (z : (F''' t).obj (D.p₃₁.obj (D.p₂.obj Y))),
      (P.d₂ (P.q₃₂ t)).hom.app Y ((P.d₃₂ t).hom.app _ ((F''' t).map (D.e₃.hom.app Y) z)) =
        (P.d₂ (P.q₃₁ t)).hom.app Y ((P.d₃₁ t).hom.app _ z)) :
    P.a₃ t = 1 := by
  apply Iso.ext
  ext Y x
  obtain ⟨z, rfl⟩ : ∃ z, (P.d₂ _).hom.app Y ((P.d₃₁ t).hom.app _ z) = x :=
    ⟨(P.d₃₁ t).inv.app _ ((P.d₂ _).inv.app Y x), by simp⟩
  exact (P.α₃_app t Y z).trans (h Y z)

end DescentDiagram.PathData

/-- Transport along a section: if `δ` is a section of `q` (through `ρ`) then the path `i` from the
image of `x` to the image of `a` made from a path `γ` from `x` to `a` is compatible with `γ`. -/
lemma hom_app_symm_trans_apply {q : C' ⥤ C''} {δ : C'' ⥤ C'} {Fx Fa : C' ⥤ FintypeCat.{w}}
    {Fu Fv : C'' ⥤ FintypeCat.{w}} (b : δ ⋙ Fx ≅ Fu) (γ : Fx ≅ Fa) (b' : δ ⋙ Fa ≅ Fv)
    (β : q ⋙ Fu ≅ Fx) (β' : q ⋙ Fv ≅ Fa) (Y : C') (ρ : δ.obj (q.obj Y) ⟶ Y)
    (h : ∀ z, β.hom.app Y (b.hom.app _ z) = Fx.map ρ z)
    (h' : ∀ z, β'.hom.app Y (b'.hom.app _ z) = Fa.map ρ z) (z : Fu.obj (q.obj Y)) :
    β'.hom.app Y ((b.symm ≪≫ isoWhiskerLeft δ γ ≪≫ b').hom.app _ z) =
      γ.hom.app Y (β.hom.app Y z) := by
  obtain ⟨z, rfl⟩ : ∃ z', b.hom.app _ z' = z := ⟨b.inv.app _ z, by simp⟩
  have hi : (b.symm ≪≫ isoWhiskerLeft δ γ ≪≫ b').hom.app _ (b.hom.app _ z) =
      b'.hom.app _ (γ.hom.app _ z) := by simp
  rw [hi, h, h']
  exact (NatTrans.naturality_apply γ.hom ρ z).symm

variable (D) in
/-- The fibre functors and paths of IX.5.4, for an abstract descent diagram. -/
structure AbstractPinching (F : C' ⥤ FintypeCat.{w}) {T : Type t₁} (I : T → Type t₂) where
  /-- the fibre functor at a point of `I s` -/
  Fx (s : T) (x : I s) : C' ⥤ FintypeCat.{w}
  /-- a path from a point of `I s` to the base point -/
  γ (s : T) (x : I s) : Fx s x ≅ F
  /-- the fibre functor at the point of the diagonal of `S''` -/
  G₀ : C'' ⥤ FintypeCat.{w}
  /-- the fibre functor at a pair of points of `I s` -/
  G (s : T) (x y : I s) : C'' ⥤ FintypeCat.{w}
  b₁ : D.p₁ ⋙ G₀ ≅ F
  b₂ : D.p₂ ⋙ G₀ ≅ F
  β₁ (s : T) (x y : I s) : D.p₁ ⋙ G s x y ≅ Fx s x
  β₂ (s : T) (x y : I s) : D.p₂ ⋙ G s x y ≅ Fx s y
  /-- a path on the diagonal of `S''` -/
  i (s : T) (x : I s) : G s x x ≅ G₀
  b₁_i (s : T) (x : I s) (Y : C') (z : (G s x x).obj (D.p₁.obj Y)) :
    b₁.hom.app Y ((i s x).hom.app _ z) = (γ s x).hom.app Y ((β₁ s x x).hom.app Y z)
  b₂_i (s : T) (x : I s) (Y : C') (z : (G s x x).obj (D.p₂.obj Y)) :
    b₂.hom.app Y ((i s x).hom.app _ z) = (γ s x).hom.app Y ((β₂ s x x).hom.app Y z)
  /-- the fibre functor at the point of the small diagonal of `S'''` -/
  H₀ : C''' ⥤ FintypeCat.{w}
  /-- the fibre functor at a triple of points of `I s` -/
  H (s : T) (x y z : I s) : C''' ⥤ FintypeCat.{w}
  c₂₁ : D.p₂₁ ⋙ H₀ ≅ G₀
  c₃₂ : D.p₃₂ ⋙ H₀ ≅ G₀
  c₃₁ : D.p₃₁ ⋙ H₀ ≅ G₀
  κ₂₁ (s : T) (x y z : I s) : D.p₂₁ ⋙ H s x y z ≅ G s x y
  κ₃₂ (s : T) (x y z : I s) : D.p₃₂ ⋙ H s x y z ≅ G s y z
  κ₃₁ (s : T) (x y z : I s) : D.p₃₁ ⋙ H s x y z ≅ G s x z
  c₁ (Y : C') (w : H₀.obj (D.p₂₁.obj (D.p₁.obj Y))) :
    b₁.hom.app Y (c₃₁.hom.app _ (H₀.map (D.e₁.hom.app Y) w)) = b₁.hom.app Y (c₂₁.hom.app _ w)
  c₂ (Y : C') (w : H₀.obj (D.p₂₁.obj (D.p₂.obj Y))) :
    b₁.hom.app Y (c₃₂.hom.app _ (H₀.map (D.e₂.hom.app Y) w)) = b₂.hom.app Y (c₂₁.hom.app _ w)
  c₃ (Y : C') (w : H₀.obj (D.p₃₁.obj (D.p₂.obj Y))) :
    b₂.hom.app Y (c₃₂.hom.app _ (H₀.map (D.e₃.hom.app Y) w)) = b₂.hom.app Y (c₃₁.hom.app _ w)
  κ₁ (s : T) (x y z : I s) (Y : C') (w : (H s x y z).obj (D.p₂₁.obj (D.p₁.obj Y))) :
    (β₁ s x z).hom.app Y ((κ₃₁ s x y z).hom.app _ ((H s x y z).map (D.e₁.hom.app Y) w)) =
      (β₁ s x y).hom.app Y ((κ₂₁ s x y z).hom.app _ w)
  κ₂ (s : T) (x y z : I s) (Y : C') (w : (H s x y z).obj (D.p₂₁.obj (D.p₂.obj Y))) :
    (β₁ s y z).hom.app Y ((κ₃₂ s x y z).hom.app _ ((H s x y z).map (D.e₂.hom.app Y) w)) =
      (β₂ s x y).hom.app Y ((κ₂₁ s x y z).hom.app _ w)
  κ₃ (s : T) (x y z : I s) (Y : C') (w : (H s x y z).obj (D.p₃₁.obj (D.p₂.obj Y))) :
    (β₂ s y z).hom.app Y ((κ₃₂ s x y z).hom.app _ ((H s x y z).map (D.e₃.hom.app Y) w)) =
      (β₂ s x z).hom.app Y ((κ₃₁ s x y z).hom.app _ w)

namespace AbstractPinching

variable {F : C' ⥤ FintypeCat.{w}} {T : Type t₁} {I : T → Type t₂} (A : AbstractPinching D F I)

/-- The fibre functors at a point of every component of `S''`. -/
def fib₂ : PinchEdge I → (C'' ⥤ FintypeCat.{w})
  | none => A.G₀
  | some j => A.G j.1 j.2.1.1 j.2.1.2

/-- The fibre functors at the test points of `S'''`. -/
def fib₃ : PinchTriple I → (C''' ⥤ FintypeCat.{w})
  | none => A.H₀
  | some t => A.H t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The class of paths `F''_{s''} ∘ p₁^* ≅ F'`. -/
def path₁ : ∀ k : PinchEdge I, D.p₁ ⋙ A.fib₂ k ≅ F
  | none => A.b₁
  | some j => A.β₁ j.1 j.2.1.1 j.2.1.2 ≪≫ A.γ j.1 j.2.1.1

/-- The class of paths `F''_{s''} ∘ p₂^* ≅ F'`. -/
def path₂ : ∀ k : PinchEdge I, D.p₂ ⋙ A.fib₂ k ≅ F
  | none => A.b₂
  | some j => A.β₂ j.1 j.2.1.1 j.2.1.2 ≪≫ A.γ j.1 j.2.1.2

/-- The fibre functor at a pair of points of `I s` is isomorphic to the fibre functor at the chosen
point of its component of `S''`, compatibly with the paths. -/
lemma exists_edgeIso (s : T) (x y : I s) :
    ∃ i : A.G s x y ≅ A.fib₂ (pinchEdge s x y),
      (∀ Y z, (A.path₁ (pinchEdge s x y)).hom.app Y (i.hom.app _ z) =
        (A.γ s x).hom.app Y ((A.β₁ s x y).hom.app Y z)) ∧
      ∀ Y z, (A.path₂ (pinchEdge s x y)).hom.app Y (i.hom.app _ z) =
        (A.γ s y).hom.app Y ((A.β₂ s x y).hom.app Y z) := by
  by_cases h : x = y
  · subst h
    rw [pinchEdge_self]
    exact ⟨A.i s x, A.b₁_i s x, A.b₂_i s x⟩
  · rw [pinchEdge_of_ne h]
    exact ⟨Iso.refl _, fun Y z ↦ rfl, fun Y z ↦ rfl⟩

/-- The isomorphism of `exists_edgeIso`. -/
noncomputable def edgeIso (s : T) (x y : I s) : A.G s x y ≅ A.fib₂ (pinchEdge s x y) :=
  (A.exists_edgeIso s x y).choose

lemma path₁_edgeIso (s : T) (x y : I s) (Y : C') (z) :
    (A.path₁ (pinchEdge s x y)).hom.app Y ((A.edgeIso s x y).hom.app _ z) =
      (A.γ s x).hom.app Y ((A.β₁ s x y).hom.app Y z) :=
  (A.exists_edgeIso s x y).choose_spec.1 Y z

lemma path₂_edgeIso (s : T) (x y : I s) (Y : C') (z) :
    (A.path₂ (pinchEdge s x y)).hom.app Y ((A.edgeIso s x y).hom.app _ z) =
      (A.γ s y).hom.app Y ((A.β₂ s x y).hom.app Y z) :=
  (A.exists_edgeIso s x y).choose_spec.2 Y z

/-- The components of `S''` that contain the projections of a test point of `S'''`. -/
noncomputable def tri₂₁ : PinchTriple I → PinchEdge I
  | none => none
  | some t => pinchEdge t.1 t.2.1 t.2.2.1

@[inherit_doc tri₂₁]
noncomputable def tri₃₂ : PinchTriple I → PinchEdge I
  | none => none
  | some t => pinchEdge t.1 t.2.2.1 t.2.2.2

@[inherit_doc tri₂₁]
noncomputable def tri₃₁ : PinchTriple I → PinchEdge I
  | none => none
  | some t => pinchEdge t.1 t.2.1 t.2.2.2

/-- The class of paths `F'''_{s'''} ∘ p₂₁^* ≅ F''`. -/
noncomputable def path₂₁ : ∀ t : PinchTriple I, D.p₂₁ ⋙ A.fib₃ t ≅ A.fib₂ (tri₂₁ t)
  | none => A.c₂₁
  | some t => A.κ₂₁ t.1 t.2.1 t.2.2.1 t.2.2.2 ≪≫ A.edgeIso t.1 t.2.1 t.2.2.1

/-- The class of paths `F'''_{s'''} ∘ p₃₂^* ≅ F''`. -/
noncomputable def path₃₂ : ∀ t : PinchTriple I, D.p₃₂ ⋙ A.fib₃ t ≅ A.fib₂ (tri₃₂ t)
  | none => A.c₃₂
  | some t => A.κ₃₂ t.1 t.2.1 t.2.2.1 t.2.2.2 ≪≫ A.edgeIso t.1 t.2.2.1 t.2.2.2

/-- The class of paths `F'''_{s'''} ∘ p₃₁^* ≅ F''`. -/
noncomputable def path₃₁ : ∀ t : PinchTriple I, D.p₃₁ ⋙ A.fib₃ t ≅ A.fib₂ (tri₃₁ t)
  | none => A.c₃₁
  | some t => A.κ₃₁ t.1 t.2.1 t.2.2.1 t.2.2.2 ≪≫ A.edgeIso t.1 t.2.1 t.2.2.2

/-- IX.5.4: the classes of paths of IX.5. -/
noncomputable def pathData : D.PathData (fun _ : PUnit.{w + 1} ↦ F) A.fib₂ A.fib₃ where
  q₁ _ := PUnit.unit
  q₂ _ := PUnit.unit
  q₂₁ := tri₂₁
  q₃₂ := tri₃₂
  q₃₁ := tri₃₁
  h₁ _ := rfl
  h₂ _ := rfl
  h₃ _ := rfl
  d₁ := A.path₁
  d₂ := A.path₂
  d₂₁ := A.path₂₁
  d₃₂ := A.path₃₂
  d₃₁ := A.path₃₁

lemma pathData_a₁ (t) : A.pathData.a₁ t = 1 := by
  refine A.pathData.a₁_eq_one t fun Y z ↦ ?_
  rcases t with - | ⟨s, x, y, w⟩
  · exact A.c₁ Y z
  · refine (A.path₁_edgeIso s x w Y _).trans (Eq.trans ?_ (A.path₁_edgeIso s x y Y _).symm)
    exact congrArg ((A.γ s x).hom.app Y) (A.κ₁ s x y w Y z)

lemma pathData_a₂ (t) : A.pathData.a₂ t = 1 := by
  refine A.pathData.a₂_eq_one t fun Y z ↦ ?_
  rcases t with - | ⟨s, x, y, w⟩
  · exact A.c₂ Y z
  · refine (A.path₁_edgeIso s y w Y _).trans (Eq.trans ?_ (A.path₂_edgeIso s x y Y _).symm)
    exact congrArg ((A.γ s y).hom.app Y) (A.κ₂ s x y w Y z)

lemma pathData_a₃ (t) : A.pathData.a₃ t = 1 := by
  refine A.pathData.a₃_eq_one t fun Y z ↦ ?_
  rcases t with - | ⟨s, x, y, w⟩
  · exact A.c₃ Y z
  · refine (A.path₂_edgeIso s y w Y _).trans (Eq.trans ?_ (A.path₂_edgeIso s x w Y _).symm)
    exact congrArg ((A.γ s w).hom.app Y) (A.κ₃ s x y w Y z)

/-- The walks of IX.5.1 are trivial. -/
noncomputable abbrev nilWalk (s : PUnit.{w + 1}) :
    DescentWalk A.pathData.q₁ A.pathData.q₂ PUnit.unit s :=
  DescentWalk.nil

section Main

variable (hsub : ∀ s (x y : I s), x ≠ y → Subsingleton (Aut (A.G s x y)))
  (hdiag : ∀ σ : Aut A.G₀, A.b₁.conjAut (autMap D.p₁ A.G₀ σ) = A.b₂.conjAut (autMap D.p₂ A.G₀ σ))

include hsub hdiag in
/-- IX.5.4: the data of IX.5.1 are those of `DescentGroupData.IsPinching`. -/
lemma isPinching :
    DescentGroupData.IsPinching (A.pathData.groupData PUnit.unit A.nilWalk) where
  q₂₁_none := rfl
  q₃₂_none := rfl
  q₃₁_none := rfl
  q₂₁_some _ _ _ _ := rfl
  q₃₂_some _ _ _ _ := rfl
  q₃₁_some _ _ _ _ := rfl
  f_none := hdiag
  f₁_some j x := by
    have := hsub _ _ _ j.2.2
    obtain rfl : x = 1 := Subsingleton.elim (α := Aut (A.G j.1 j.2.1.1 j.2.1.2)) _ _
    exact map_one _
  f₂_some j x := by
    have := hsub _ _ _ j.2.2
    obtain rfl : x = 1 := Subsingleton.elim (α := Aut (A.G j.1 j.2.1.1 j.2.1.2)) _ _
    exact map_one _
  a₁ := A.pathData_a₁
  a₂ := A.pathData_a₂
  a₃ := A.pathData_a₃

variable (c : ∀ s, I s) {C : Type u₄} [Category.{v₄} C] (H : C ⥤ C') (ε : H ⋙ D.p₁ ≅ H ⋙ D.p₂)
  (hε : ∀ X, D.IsCocycle (ε.app X))

/-- IX.5.4: the homomorphism from the free product of `Aut F` and the free group on the points of
the `I s` different from the chosen ones to the automorphism group of the fibre functor of `C`. -/
noncomputable def hom : Monoid.Coprod (Aut F) (FreeGroup (PinchGen I c)) →* Aut (H ⋙ F) :=
  (A.pathData.descentHom H ε PUnit.unit A.nilWalk hε).comp
    ((A.isPinching hsub hdiag).equiv c).symm.toMonoidHom

lemma hom_inl (τ : Aut F) :
    A.hom hsub hdiag c H ε hε (Monoid.Coprod.inl τ) = autMap H F τ := by
  have h1 := (A.isPinching hsub hdiag).equiv_symm_inl c τ
  have h2 := A.pathData.descentHom_vertex H ε PUnit.unit A.nilWalk hε PUnit.unit τ
  refine (congrArg (A.pathData.descentHom H ε PUnit.unit A.nilWalk hε) h1).trans (h2.trans ?_)
  apply Iso.ext
  ext X x
  rfl

/-- IX.5.4: the generator `g_x` is the loop that goes from the base point to the chosen point of
`I s`, and back from the point `x`. -/
lemma hom_inr_smul (s : T) (x : {x : I s // x ≠ c s}) (X : C)
    (z : (A.G s (c s) x).obj (D.p₁.obj (H.obj X))) :
    A.hom hsub hdiag c H ε hε (Monoid.Coprod.inr (FreeGroup.of ⟨s, x⟩)) •
      (show (H ⋙ F).obj X from (A.γ s (c s)).hom.app _ ((A.β₁ s (c s) x).hom.app _ z)) =
      (A.γ s x).hom.app _ ((A.β₂ s (c s) x).hom.app _ ((A.G s (c s) x).map (ε.hom.app X) z)) := by
  have h1 := (A.isPinching hsub hdiag).equiv_symm_inr c ⟨s, x⟩
  have h2 := A.pathData.descentHom_edge H ε PUnit.unit A.nilWalk hε (pinchEdge s (c s) x.1)
  have h3 : A.hom hsub hdiag c H ε hε (Monoid.Coprod.inr (FreeGroup.of ⟨s, x⟩)) =
      A.pathData.edgeElt H ε PUnit.unit A.nilWalk (pinchEdge s (c s) x.1) :=
    (congrArg (A.pathData.descentHom H ε PUnit.unit A.nilWalk hε) h1).trans h2
  rw [h3, pinchEdge_of_ne x.2.symm]
  have h4 := A.pathData.transport_edgeElt H ε PUnit.unit A.nilWalk
    (some ⟨s, (c s, x.1), x.2.symm⟩) (X := X)
    ((A.γ s (c s)).hom.app _ ((A.β₁ s (c s) x).hom.app _ z))
  have h5 := A.pathData.glue_app (ε.hom.app X) (some ⟨s, (c s, x.1), x.2.symm⟩) z
  exact h4.trans h5

/-- **IX.5.4** for abstract descent diagrams: the automorphism group of the fibre functor of `C` is
the group of Galois type generated by `Aut F` and by generators `g_x`, one for each point of the
`I s` different from the chosen one, with no other relations. -/
theorem isGaloisTypeCompletion_hom [GaloisCategory C] [FiberFunctor (H ⋙ F)]
    [(D.comparison H ε hε).EssSurj] [(D.comparison H ε hε).Full]
    (h' : IsMultiFiber (fun _ : PUnit.{w + 1} ↦ F)) (h'' : IsFullFiber A.fib₂)
    (h''' : IsFaithfulFiber A.fib₃) :
    IsGaloisTypeCompletion (fun _ : PUnit.{w + 1} ↦
      (Monoid.Coprod.inl : Aut F →* Monoid.Coprod (Aut F) (FreeGroup (PinchGen I c))))
      (A.hom hsub hdiag c H ε hε) :=
  (A.pathData.isGaloisTypeCompletion_descentHom H ε PUnit.unit A.nilWalk hε h' h''
    h''').of_mulEquiv ((A.isPinching hsub hdiag).equiv c)
      fun _ τ ↦ (A.isPinching hsub hdiag).equiv_vertex c τ

end Main

end AbstractPinching

end SGA.SGA1.ExposeIX
