/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Tactic.Group
import SGA.Foundations.GroupScheme.GroupFunctor


/-!
# SGA 3, Exposé VI_B, 6.1 and 6.1.1: transporters

`G` is a group functor `Cᵒᵖ ⥤ GrpCat` (for `C = Sch/S` this is SGA's `S`-group functor). As in
`SGA.Foundations.GroupScheme.GroupFunctor`, the constructions are objectwise: a section `g` of `G`
over `U` is in the subfunctor if a condition holds after every base change `U → U'`.

* 6.1 (i): `transporter u v` (`Transp(u, v)`, for maps `u, v : X → G`) and the centralizer
  `centralizerOf u = Transp(u, u)`, a subgroup functor.
* 6.1 (ii): `subTransporter A B` and `strictTransporter A B` (`Transp_G(A, B)` and
  `Transp^str_G(A, B)`, for subfunctors `A`, `B` of `G`), and
  `Transp^str_G(A, B) = Transp_G(A, B) ∩ c(Transp_G(B, A))` (`mem_strictTransporter_iff`).
* 6.1 (iii): these give the centralizer, normalizer and centre of `GroupFunctor`
  (`mem_centralizerOf_ι_iff`, `mem_strictTransporter_self_iff`, `mem_centralizerOf_id_iff`).
* 6.4, (i) ⇔ (ii): `Transp_G(X, X)` is a subgroup functor iff it is `Transp^str_G(X, X)`
  (`subTransporter_self_inv_mem_iff`). The cases a), b) where this holds (`X` of finite
  presentation, `T` representable) are not formalized.
* 6.1.1: the three transporters commute with base change to `C/S` (`mem_transporter_over_iff`,
  `mem_subTransporter_over_iff`, `mem_strictTransporter_over_iff`).
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeVIB

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {X : Cᵒᵖ ⥤ Type w}

/-- `g x g⁻¹` after restriction of `g` along `f`. -/
abbrev conjAlong {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : G.obj V) : G.obj V :=
  (G.map f).hom g * x * ((G.map f).hom g)⁻¹

lemma conjAlong_comp {U V W : Cᵒᵖ} (i : U ⟶ V) (f : V ⟶ W) (g : G.obj U) (x : G.obj W) :
    conjAlong f ((G.map i).hom g) x = conjAlong (i ≫ f) g x := by
  simp only [conjAlong, Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply]

lemma conjAlong_mul {U V : Cᵒᵖ} (f : U ⟶ V) (g h : G.obj U) (x : G.obj V) :
    conjAlong f (g * h) x = conjAlong f g (conjAlong f h x) := by
  simp only [conjAlong, map_mul]
  group

lemma conjAlong_inv_conjAlong {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : G.obj V) :
    conjAlong f g⁻¹ (conjAlong f g x) = x := by
  simp only [conjAlong, map_inv]
  group

lemma conjAlong_conjAlong_inv {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : G.obj V) :
    conjAlong f g (conjAlong f g⁻¹ x) = x := by
  simp only [conjAlong, map_inv]
  group

/-- **VI_B 6.1 (i)**: the transporter `Transp(u, v)` of two maps `u, v : X → G`: the sections `g`
of `G` over `U` such that `g u(x) g⁻¹ = v(x)` for every section `x` of `X` over an object `U'` over
`U`. -/
def transporter (u v : X ⟶ G ⋙ forget GrpCat) : Subfunctor (G ⋙ forget GrpCat) where
  obj U := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : X.obj V), conjAlong f g (u.app V x) = v.app V x}
  map {U V} i g hg W f x := by
    change conjAlong f ((G.map i).hom g) _ = _
    rw [conjAlong_comp]
    exact hg (i ≫ f) x

lemma mem_transporter_obj (u v : X ⟶ G ⋙ forget GrpCat) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (transporter u v).obj U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : X.obj V), conjAlong f g (u.app V x) = v.app V x := Iff.rfl

/-- **VI_B 6.1 (i)**: the centralizer `Centr(u) = Transp(u, u)` of a map `u : X → G`, a subgroup
functor of `G`. -/
def centralizerOf (u : X ⟶ G ⋙ forget GrpCat) : SubgroupFunctor G where
  obj U :=
    { carrier := (transporter u u).obj U
      mul_mem' {g h} hg hh V f x := by
        have h₁ := hh f x
        have h₂ := hg f x
        change conjAlong f (g * h) (u.app V x) = u.app V x
        rw [conjAlong_mul, h₁, h₂]
      one_mem' V f x := by simp [conjAlong]
      inv_mem' {g} hg V f x := by
        have h₁ := hg f x
        simp only [conjAlong, map_inv, inv_inv] at h₁ ⊢
        conv_lhs => rw [← h₁]
        group }
  map_mem f := fun hx ↦ (transporter u u).map f hx

lemma mem_centralizerOf_obj (u : X ⟶ G ⋙ forget GrpCat) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (centralizerOf u).obj U ↔ g ∈ (transporter u u).obj U := Iff.rfl

/-- **VI_B 6.1 (ii)**: the transporter `Transp_G(A, B)` of a subfunctor `A` of `G` into a
subfunctor `B`: the sections `g` of `G` over `U` such that `g A g⁻¹ ⊆ B` after every base change. -/
def subTransporter (A B : Subfunctor (G ⋙ forget GrpCat)) : Subfunctor (G ⋙ forget GrpCat) where
  obj U := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V), ∀ x ∈ A.obj V, conjAlong f g x ∈ B.obj V}
  map {U V} i g hg W f x hx := by
    change conjAlong f ((G.map i).hom g) _ ∈ _
    rw [conjAlong_comp]
    exact hg (i ≫ f) x hx

/-- **VI_B 6.1 (ii)**: the strict transporter `Transp^str_G(A, B)`: the sections `g` of `G` over
`U` such that `g A g⁻¹ = B` after every base change. -/
def strictTransporter (A B : Subfunctor (G ⋙ forget GrpCat)) :
    Subfunctor (G ⋙ forget GrpCat) where
  obj U := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V), conjAlong f g '' A.obj V = B.obj V}
  map {U V} i g hg W f := by
    change conjAlong f ((G.map i).hom g) '' _ = _
    simp only [conjAlong_comp]
    exact hg (i ≫ f)

/-- **VI_B 6.1 (ii)**: `Transp^str_G(A, B) = Transp_G(A, B) ∩ c(Transp_G(B, A))`, where `c` is the
inversion. -/
theorem mem_strictTransporter_iff (A B : Subfunctor (G ⋙ forget GrpCat)) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (strictTransporter A B).obj U ↔
      g ∈ (subTransporter A B).obj U ∧ g⁻¹ ∈ (subTransporter B A).obj U := by
  constructor
  · intro hg
    refine ⟨fun V f x hx ↦ hg f ▸ Set.mem_image_of_mem _ hx, fun V f y hy ↦ ?_⟩
    rw [← hg f] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [conjAlong_inv_conjAlong]
    exact hx
  · rintro ⟨h₁, h₂⟩ V f
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx ↦ h₁ f x hx) fun y hy ↦ ?_
    exact ⟨_, h₂ f y hy, conjAlong_conjAlong_inv f g y⟩

/-- **VI_B 6.1 (iii)**: the centralizer of a subfunctor `H` of `G` is `Centr(i)`, for the inclusion
`i : H → G`. -/
theorem mem_centralizerOf_ι_iff (H : Subfunctor (G ⋙ forget GrpCat)) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (centralizerOf H.ι).obj U ↔ g ∈ ((PresheafAction.conj G).centralizer H).obj U :=
  ⟨fun hg _ f x hx ↦ hg f ⟨x, hx⟩, fun hg _ f x ↦ hg f x.1 x.2⟩

/-- **VI_B 6.1 (iii)**: the normalizer of a subfunctor `H` of `G` is `Transp^str_G(H, H)`. -/
theorem mem_strictTransporter_self_iff (H : Subfunctor (G ⋙ forget GrpCat)) {U : Cᵒᵖ}
    (g : G.obj U) :
    g ∈ (strictTransporter H H).obj U ↔ g ∈ ((PresheafAction.conj G).normalizer H).obj U := by
  rw [mem_strictTransporter_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ _ f x
    refine ⟨fun hx ↦ ?_, fun hx ↦ h₁ f x hx⟩
    have := h₂ f _ hx
    change conjAlong f g⁻¹ (conjAlong f g x) ∈ _ at this
    rwa [conjAlong_inv_conjAlong] at this
  · intro hg
    refine ⟨fun _ f x hx ↦ (hg f x).mpr hx, fun _ f y hy ↦ (hg f _).mp ?_⟩
    change conjAlong f g (conjAlong f g⁻¹ y) ∈ H.obj _
    rwa [conjAlong_conjAlong_inv]

/-- **VI_B 6.1 (iii)**: the centre of `G` is `Centr(id_G)`. -/
theorem mem_centralizerOf_id_iff {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (centralizerOf (𝟙 (G ⋙ forget GrpCat))).obj U ↔ g ∈ (SubgroupFunctor.center G).obj U := by
  rw [SubgroupFunctor.mem_center_obj]
  refine forall_congr' fun V ↦ forall_congr' fun f ↦ forall_congr' fun x ↦ ?_
  change _ * x * _ = x ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  rfl

/-- The transporter `Transp_G(A, A)` contains the unit. -/
lemma one_mem_subTransporter_self (A : Subfunctor (G ⋙ forget GrpCat)) (U : Cᵒᵖ) :
    (1 : G.obj U) ∈ (subTransporter A A).obj U := by
  intro V f x hx
  simpa [conjAlong] using hx

lemma mul_mem_subTransporter_self (A : Subfunctor (G ⋙ forget GrpCat)) {U : Cᵒᵖ}
    {g h : G.obj U} (hg : g ∈ (subTransporter A A).obj U) (hh : h ∈ (subTransporter A A).obj U) :
    g * h ∈ (subTransporter A A).obj U := by
  intro V f x hx
  rw [conjAlong_mul]
  exact hg f _ (hh f x hx)

/-- **VI_B 6.4**, (i) ⇔ (ii): the transporter `T = Transp_G(X, X)` of a subfunctor `X` into itself
is a subgroup functor (it is stable under inverses; it always contains `1` and is stable under
products) if and only if it is the strict transporter `Transp^str_G(X, X)`, which is the normalizer
of `X`. -/
theorem subTransporter_self_inv_mem_iff (A : Subfunctor (G ⋙ forget GrpCat)) :
    (∀ (U : Cᵒᵖ), ∀ g ∈ (subTransporter A A).obj U, g⁻¹ ∈ (subTransporter A A).obj U) ↔
      subTransporter A A = strictTransporter A A := by
  constructor
  · intro h
    refine Subfunctor.ext (funext fun U ↦ Set.ext fun g ↦ ?_)
    exact ⟨fun hg ↦ (mem_strictTransporter_iff A A g).2 ⟨hg, h U g hg⟩,
      fun hg ↦ ((mem_strictTransporter_iff A A g).1 hg).1⟩
  · intro h U g hg
    have hg' : g ∈ (strictTransporter A A).obj U := by rw [← h]; exact hg
    exact ((mem_strictTransporter_iff A A g).1 hg').2


section BaseChange

variable (S : C)

/-- A map in `C` from an object of `C/S` is a map in `C/S`. -/
def overHomOf {U : (Over S)ᵒᵖ} {V : Cᵒᵖ} (f : op U.unop.left ⟶ V) :
    U ⟶ op (Over.mk (f.unop ≫ U.unop.hom)) :=
  (Over.homMk f.unop : Over.mk (f.unop ≫ U.unop.hom) ⟶ U.unop).op

/-- The restriction of a subfunctor of `G` to `C/S`. -/
def restrictSubfunctor (A : Subfunctor (G ⋙ forget GrpCat)) :
    Subfunctor (((Over.forget S).op ⋙ G) ⋙ forget GrpCat) where
  obj V := A.obj (op V.unop.left)
  map i := A.map i.unop.left.op

/-- **VI_B 6.1.1**: `Transp(u, v)` commutes with base change to `C/S`. -/
theorem mem_transporter_over_iff (u v : X ⟶ G ⋙ forget GrpCat) (U : (Over S)ᵒᵖ)
    (g : G.obj (op U.unop.left)) :
    g ∈ (transporter (G := (Over.forget S).op ⋙ G) (Functor.whiskerLeft (Over.forget S).op u)
      (Functor.whiskerLeft (Over.forget S).op v)).obj U ↔
      g ∈ (transporter u v).obj (op U.unop.left) :=
  ⟨fun h _ f x ↦ h (overHomOf S f) x, fun h _ f x ↦ h ((Over.forget S).op.map f) x⟩

/-- **VI_B 6.1.1**: `Transp_G(A, B)` commutes with base change to `C/S`. -/
theorem mem_subTransporter_over_iff (A B : Subfunctor (G ⋙ forget GrpCat)) (U : (Over S)ᵒᵖ)
    (g : G.obj (op U.unop.left)) :
    g ∈ (subTransporter (restrictSubfunctor S A) (restrictSubfunctor S B)).obj U ↔
      g ∈ (subTransporter A B).obj (op U.unop.left) :=
  ⟨fun h _ f x hx ↦ h (overHomOf S f) x hx, fun h _ f x hx ↦ h ((Over.forget S).op.map f) x hx⟩

/-- **VI_B 6.1.1**: `Transp^str_G(A, B)` commutes with base change to `C/S`. -/
theorem mem_strictTransporter_over_iff (A B : Subfunctor (G ⋙ forget GrpCat)) (U : (Over S)ᵒᵖ)
    (g : G.obj (op U.unop.left)) :
    g ∈ (strictTransporter (restrictSubfunctor S A) (restrictSubfunctor S B)).obj U ↔
      g ∈ (strictTransporter A B).obj (op U.unop.left) :=
  ⟨fun h _ f ↦ h (overHomOf S f), fun h _ f ↦ h ((Over.forget S).op.map f)⟩

end BaseChange

end SGA.SGA3.ExposeVIB
