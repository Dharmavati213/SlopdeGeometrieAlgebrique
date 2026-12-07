/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AssociatedBundle
import SGA.SGA1.ExposeXI.BundleRepresentability
import SGA.SGA1.ExposeXI.FiniteCoverExample
import SGA.SGA1.ExposeXI.LocallyTrivialSequence

/-!
# SGA 1, Exposé XI.4.6: the sequence need not be exact at `H¹(G)`

XI.4.6 proposes a stronger notion of principal homogeneous bundle: the bundle must become trivial over schemes `S'ᵢ`
which are finite and locally free over open sets `Sᵢ` that cover `S`. SGA says that the exact sequence XI.4.5 holds for
these bundles too. Here we show that this is false at `H¹(S, G)`.

* `IsFinitelyTrivial F`: the presheaf `F` has sections over schemes of this kind. For the functor of points of a bundle
  this is the condition of XI.4.6.
* `not_exact_finitelyTrivial`: there are a local scheme `S` (the spectrum of a discrete valuation ring), an exact sequence
  `0 → G' → G → G'' → 0` of commutative affine étale groups over `S`, where `G` even has sections over an open covering of
  `G''`, and a bundle `P` under `G` as in XI.4.6, such that the associated bundle under `G''` is trivial, but `P` does not
  come from a bundle under `G'` as in XI.4.6.

The idea: let `S'' ⟶ S` be an étale covering of degree `2`, with `S''` connected, whose closed fibre has two points. Let
`Q` be `S''` without one of these two points. It is a bundle under the group `G'` which is `ℤ/2` outside the closed point of
`S` and trivial at the closed point. No finite `S`-scheme maps to `Q`, because it would be closed in `S''`. Now `G'` lies in
the group `G` of pairs `(a, b)`, where `a` is a point of `ℤ/2` over `S` and `b` is a point of `ℤ/2` over `S''`, such that
`a = b` at the missing point. The bundle `P` given by `Q` becomes trivial over `S''`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry TopologicalSpace AlgebraicGeometry.EquationSystem

namespace SGA.SGA1.ExposeXI

/-- XI.4.6: `F` has sections over schemes `S'ᵢ` that are finite, locally free and surjective over open sets `Sᵢ` which
cover `S`. -/
def IsFinitelyTrivial {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ s : S, ∃ (U : S.Opens) (T : Scheme.{u}) (π : T ⟶ U.toScheme), s ∈ U ∧ IsFinite π ∧ Flat π ∧
    LocallyOfFinitePresentation π ∧ Surjective π ∧ Nonempty (F.obj (op (Over.mk (π ≫ U.ι))))

lemma IsFinitelyTrivial.of_hom {S : Scheme.{u}} {F F' : (Over S)ᵒᵖ ⥤ Type u} (a : F ⟶ F') (h : IsFinitelyTrivial F) :
    IsFinitelyTrivial F' := fun s ↦ by
  obtain ⟨U, T, π, h₁, h₂, h₃, h₄, h₅, ⟨x⟩⟩ := h s
  exact ⟨U, T, π, h₁, h₂, h₃, h₄, h₅, ⟨a.app _ x⟩⟩

namespace FiniteCoverExample

noncomputable section

variable {R : Type u} [CommRing R] (r : R)

section Functors

/-- The image of `r` in `Γ(T, 𝒪)`. -/
abbrev val (T : Over (Spec (.of R))) : Γ(T.left, ⊤) := structMap T r

lemma map_val {T T' : Over (Spec (.of R))} (a : T' ⟶ T) : a.left.appTop.hom (val r T) = val r T' :=
  RingHom.congr_fun (comp_structMap a) r

variable {r} in
lemma appTop_id (T : Over (Spec (.of R))) (z : Γ(T.left, ⊤)) : (Over.Hom.left (𝟙 T)).appTop.hom z = z := by simp

variable {r} in
lemma appTop_comp {T₁ T₂ T₃ : Over (Spec (.of R))} (b : T₃ ⟶ T₂) (a : T₂ ⟶ T₁) (z : Γ(T₁.left, ⊤)) :
    (Over.Hom.left (b ≫ a)).appTop.hom z = b.left.appTop.hom (a.left.appTop.hom z) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

/-- The functor of points of the first group. -/
def kFunctor : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (KPt (val r T.unop))
  map a := GrpCat.ofHom (KPt.map a.unop.left.appTop.hom (map_val r a.unop))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ ↦ KPt.ext (appTop_id _ _))
  map_comp a b := GrpCat.hom_ext (MonoidHom.ext fun _ ↦ KPt.ext (appTop_comp b.unop a.unop _))

/-- The functor of points of the second group. -/
def gFunctor : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (GPt (val r T.unop))
  map a := GrpCat.ofHom (GPt.map a.unop.left.appTop.hom (map_val r a.unop))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ ↦
    GPt.ext (appTop_id _ _) (appTop_id _ _) (appTop_id _ _) (appTop_id _ _))
  map_comp a b := GrpCat.hom_ext (MonoidHom.ext fun _ ↦
    GPt.ext (appTop_comp b.unop a.unop _) (appTop_comp b.unop a.unop _) (appTop_comp b.unop a.unop _)
      (appTop_comp b.unop a.unop _))

/-- The functor of points of the third group. -/
def cFunctor : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (CPt (val r T.unop))
  map a := GrpCat.ofHom (CPt.map a.unop.left.appTop.hom (map_val r a.unop))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ ↦ CPt.ext (appTop_id _ _) (appTop_id _ _))
  map_comp a b := GrpCat.hom_ext (MonoidHom.ext fun _ ↦
    CPt.ext (appTop_comp b.unop a.unop _) (appTop_comp b.unop a.unop _))

/-- The functor of points of the torsor. -/
def qFunctor : (Over (Spec (.of R)))ᵒᵖ ⥤ Type u where
  obj T := QPt (val r T.unop)
  map a := ↾(QPt.map a.unop.left.appTop.hom (map_val r a.unop))
  map_id _ := by
    ext x
    exact appTop_id _ _
  map_comp a b := by
    ext x
    exact appTop_comp b.unop a.unop _

/-- The first group. -/
def kScheme : Over (Spec (.of R)) := EquationSystem.scheme (kEquations r)

/-- The second group. -/
def gScheme : Over (Spec (.of R)) := EquationSystem.scheme (gEquations r)

/-- The third group. -/
def cScheme : Over (Spec (.of R)) := EquationSystem.scheme (cEquations r)

/-- The points of the first group. -/
def kPt (T : Over (Spec (.of R))) : (T ⟶ kScheme r) ≃ KPt (val r T) :=
  (pointEquiv (kEquations r) T).trans (kSolutions r (structMap T))

/-- The points of the second group. -/
def gPt (T : Over (Spec (.of R))) : (T ⟶ gScheme r) ≃ GPt (val r T) :=
  (pointEquiv (gEquations r) T).trans (gSolutions r (structMap T))

/-- The points of the third group. -/
def cPt (T : Over (Spec (.of R))) : (T ⟶ cScheme r) ≃ CPt (val r T) :=
  (pointEquiv (cEquations r) T).trans (cSolutions r (structMap T))

/-- The scheme `kScheme` represents its functor of points. -/
def kRepresentable : (kFunctor r ⋙ CategoryTheory.forget GrpCat).RepresentableBy (kScheme r) where
  homEquiv {T} := kPt r T
  homEquiv_comp a f :=
    congrArg (kSolutions r (structMap _)) (pointEquiv_comp (kEquations r) a f)

/-- The scheme `gScheme` represents its functor of points. -/
def gRepresentable : (gFunctor r ⋙ CategoryTheory.forget GrpCat).RepresentableBy (gScheme r) where
  homEquiv {T} := gPt r T
  homEquiv_comp a f :=
    congrArg (gSolutions r (structMap _)) (pointEquiv_comp (gEquations r) a f)

/-- The scheme `cScheme` represents its functor of points. -/
def cRepresentable : (cFunctor r ⋙ CategoryTheory.forget GrpCat).RepresentableBy (cScheme r) where
  homEquiv {T} := cPt r T
  homEquiv_comp a f :=
    congrArg (cSolutions r (structMap _)) (pointEquiv_comp (cEquations r) a f)

/-- The scheme of the torsor represents its functor of points. -/
def qRepresentable : (qFunctor r).RepresentableBy (EquationSystem.scheme (qEquations r)) where
  homEquiv {T} := (pointEquiv (qEquations r) T).trans (qSolutions r (structMap T))
  homEquiv_comp a f :=
    congrArg (qSolutions r (structMap _)) (pointEquiv_comp (qEquations r) a f)

instance : GrpObj (kScheme r) := GrpObj.ofRepresentableBy _ (kFunctor r) (kRepresentable r)

instance : GrpObj (gScheme r) := GrpObj.ofRepresentableBy _ (gFunctor r) (gRepresentable r)

instance : GrpObj (cScheme r) := GrpObj.ofRepresentableBy _ (cFunctor r) (cRepresentable r)

/-- The functor of points of the first group scheme. -/
def kIso : yonedaGrpObj (kScheme r) ≅ kFunctor r := yonedaGrpObjIsoOfRepresentableBy _ _ (kRepresentable r)

/-- The functor of points of the second group scheme. -/
def gIso : yonedaGrpObj (gScheme r) ≅ gFunctor r := yonedaGrpObjIsoOfRepresentableBy _ _ (gRepresentable r)

/-- The functor of points of the third group scheme. -/
def cIso : yonedaGrpObj (cScheme r) ≅ cFunctor r := yonedaGrpObjIsoOfRepresentableBy _ _ (cRepresentable r)

/-- A group object whose points commute is commutative. -/
lemma isCommMonObj_of_forall {C : Type*} [Category* C] [CartesianMonoidalCategory C] [BraidedCategory C] (G : C) [GrpObj G]
    (h : ∀ (T : C) (x y : T ⟶ G), x * y = y * x) : IsCommMonObj G where
  mul_comm := by
    have e := h (G ⊗ G) (snd G G) (fst G G)
    rw [Hom.mul_def, Hom.mul_def, lift_snd_fst, lift_fst_snd, Category.id_comp] at e
    exact e

variable {r}

lemma kPt_mul {T : Over (Spec (.of R))} (x y : T ⟶ kScheme r) : kPt r T (x * y) = kPt r T x * kPt r T y :=
  map_mul ((kIso r).hom.app (op T)).hom x y

lemma gPt_mul {T : Over (Spec (.of R))} (x y : T ⟶ gScheme r) : gPt r T (x * y) = gPt r T x * gPt r T y :=
  map_mul ((gIso r).hom.app (op T)).hom x y

lemma cPt_mul {T : Over (Spec (.of R))} (x y : T ⟶ cScheme r) : cPt r T (x * y) = cPt r T x * cPt r T y :=
  map_mul ((cIso r).hom.app (op T)).hom x y

lemma gPt_one {T : Over (Spec (.of R))} : gPt r T 1 = 1 := map_one ((gIso r).hom.app (op T)).hom

lemma cPt_one {T : Over (Spec (.of R))} : cPt r T 1 = 1 := map_one ((cIso r).hom.app (op T)).hom

lemma gPt_inv {T : Over (Spec (.of R))} (x : T ⟶ gScheme r) : gPt r T x⁻¹ = (gPt r T x)⁻¹ :=
  map_inv ((gIso r).hom.app (op T)).hom x

lemma kPt_comp {T T' : Over (Spec (.of R))} (a : T' ⟶ T) (x : T ⟶ kScheme r) :
    kPt r T' (a ≫ x) = KPt.map a.left.appTop.hom (map_val r a) (kPt r T x) :=
  (kRepresentable r).homEquiv_comp a x

lemma gPt_comp {T T' : Over (Spec (.of R))} (a : T' ⟶ T) (x : T ⟶ gScheme r) :
    gPt r T' (a ≫ x) = GPt.map a.left.appTop.hom (map_val r a) (gPt r T x) :=
  (gRepresentable r).homEquiv_comp a x

lemma cPt_comp {T T' : Over (Spec (.of R))} (a : T' ⟶ T) (x : T ⟶ cScheme r) :
    cPt r T' (a ≫ x) = CPt.map a.left.appTop.hom (map_val r a) (cPt r T x) :=
  (cRepresentable r).homEquiv_comp a x

instance : IsCommMonObj (kScheme r) := isCommMonObj_of_forall _ fun T x y ↦ (kPt r T).injective (by
  rw [kPt_mul, kPt_mul, mul_comm])

instance : IsCommMonObj (gScheme r) := isCommMonObj_of_forall _ fun T x y ↦ (gPt r T).injective (by
  rw [gPt_mul, gPt_mul, mul_comm])

instance : IsCommMonObj (cScheme r) := isCommMonObj_of_forall _ fun T x y ↦ (cPt r T).injective (by
  rw [cPt_mul, cPt_mul, mul_comm])

variable (r)

/-- The inclusion of the first group, on points. -/
def inclNat : kFunctor r ⟶ gFunctor r where
  app T := GrpCat.ofHom incl
  naturality {T T'} a := by
    ext x
    exact incl_map a.unop.left.appTop.hom (map_val r a.unop) x

/-- The projection to the third group, on points. -/
def projNat : gFunctor r ⟶ cFunctor r where
  app T := GrpCat.ofHom proj
  naturality {T T'} a := by
    ext x
    rfl

/-- The inclusion `G' ⟶ G`. -/
def uHom : kScheme r ⟶ gScheme r := (gPt r _).symm (incl (kPt r _ (𝟙 _)))

/-- The projection `G ⟶ G''`. -/
def vHom : gScheme r ⟶ cScheme r := (cPt r _).symm (proj (gPt r _ (𝟙 _)))

variable {r}

lemma gPt_comp_uHom {T : Over (Spec (.of R))} (x : T ⟶ kScheme r) : gPt r T (x ≫ uHom r) = incl (kPt r T x) := by
  rw [gPt_comp, uHom, Equiv.apply_symm_apply, ← incl_map, ← kPt_comp, Category.comp_id]

lemma cPt_comp_vHom {T : Over (Spec (.of R))} (x : T ⟶ gScheme r) : cPt r T (x ≫ vHom r) = proj (gPt r T x) := by
  rw [cPt_comp, vHom, Equiv.apply_symm_apply, ← proj_map, ← gPt_comp, Category.comp_id]

/-- A morphism which is compatible with products of points is a homomorphism. -/
lemma isMonHom_of_forall {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G H : C} [GrpObj G] [GrpObj H]
    (u : G ⟶ H) (h : ∀ (T : C) (x y : T ⟶ G), (x * y) ≫ u = (x ≫ u) * (y ≫ u)) : IsMonHom u := by
  have hmul : μ[G] ≫ u = (u ⊗ₘ u) ≫ μ[H] := by
    have e := h (G ⊗ G) (fst G G) (snd G G)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] at e
    exact e
  refine ⟨?_, hmul⟩
  have e := h (𝟙_ C) 1 1
  rw [_root_.mul_one, left_eq_mul, Hom.one_def, Hom.one_def, toUnit_unit, Category.id_comp, Category.id_comp] at e
  exact e

instance : IsMonHom (uHom r) := isMonHom_of_forall _ fun T x y ↦ (gPt r T).injective (by
  rw [gPt_comp_uHom, kPt_mul, map_mul, gPt_mul, gPt_comp_uHom, gPt_comp_uHom])

instance : IsMonHom (vHom r) := isMonHom_of_forall _ fun T x y ↦ (cPt r T).injective (by
  rw [cPt_comp_vHom, gPt_mul, map_mul, cPt_mul, cPt_comp_vHom, cPt_comp_vHom])

end Functors

section Sequence

variable {r} {κ : R} (hκ : 2 * κ = 1)

/-- A point of the third group lifts to the second group where `p` is invertible. -/
def liftP {B : Type*} [CommRing B] {f : B} (y : CPt f) {p' : B} (h : y.p * p' = 1) : GPt f where
  a := y.p
  p := y.p
  q := y.q
  d := 0
  ha := by
    have hq : y.q = 0 := by linear_combination p' * y.mul_eq - y.q * h
    have := y.sq
    rw [hq] at this
    linear_combination this
  sq := y.sq
  mul_eq := y.mul_eq
  hfd := by
    have hq : y.q = 0 := by linear_combination p' * y.mul_eq - y.q * h
    have := y.sq
    rw [hq] at this ⊢
    linear_combination this
  hd := by
    have hq : y.q = 0 := by linear_combination p' * y.mul_eq - y.q * h
    rw [hq]
    ring

/-- A point of the third group lifts to the second group where `q (1 + ε q)` is invertible, for `ε = ± 1`. -/
def liftQ {B : Type*} [CommRing B] {f : B} (y : CPt f) {ε z : B} (hε : ε ^ 2 = 1) (h : y.q * (1 + ε * y.q) * z = 1) :
    GPt f where
  a := ε
  p := y.p
  q := y.q
  d := -y.q ^ 3 * z
  ha := hε
  sq := y.sq
  mul_eq := y.mul_eq
  hfd := by
    have hp : y.p = 0 := by linear_combination (1 + ε * y.q) * z * y.mul_eq - y.p * h
    have hs := y.sq
    rw [hp] at hs ⊢
    grind
  hd := by
    have hp : y.p = 0 := by linear_combination (1 + ε * y.q) * z * y.mul_eq - y.p * h
    have hs := y.sq
    rw [hp] at hs
    grind

/-- The inclusion of an open subset of the third group. -/
def openHom (W : (cScheme r).left.Opens) : Over.mk (W.ι ≫ (cScheme r).hom) ⟶ cScheme r := Over.homMk W.ι

lemma openHom_comp_id (W : (cScheme r).left.Opens) : openHom W ≫ 𝟙 (cScheme r) = openHom W := Category.comp_id _

lemma cPt_openHom_p (W : (cScheme r).left.Opens) :
    (cPt r _ (openHom W)).p = W.ι.appTop.hom (cPt r _ (𝟙 (cScheme r))).p :=
  congrArg CPt.p ((congrArg (cPt r _) (openHom_comp_id W).symm).trans (cPt_comp (openHom W) (𝟙 _)))

lemma cPt_openHom_q (W : (cScheme r).left.Opens) :
    (cPt r _ (openHom W)).q = W.ι.appTop.hom (cPt r _ (𝟙 (cScheme r))).q :=
  congrArg CPt.q ((congrArg (cPt r _) (openHom_comp_id W).symm).trans (cPt_comp (openHom W) (𝟙 _)))

lemma exists_lift_of_p {T : Over (Spec (.of R))} (y : T ⟶ cScheme r) (h : IsUnit (cPt r T y).p) :
    ∃ x : T ⟶ gScheme r, x ≫ vHom r = y := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  refine ⟨(gPt r T).symm (liftP (cPt r T y) hz), (cPt r T).injective ?_⟩
  rw [cPt_comp_vHom, Equiv.apply_symm_apply]
  rfl

lemma exists_lift_of_q {T : Over (Spec (.of R))} (y : T ⟶ cScheme r) {ε : Γ(T.left, ⊤)} (hε : ε ^ 2 = 1)
    (h : IsUnit ((cPt r T y).q * (1 + ε * (cPt r T y).q))) : ∃ x : T ⟶ gScheme r, x ≫ vHom r = y := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  refine ⟨(gPt r T).symm (liftQ (cPt r T y) hε hz), (cPt r T).injective ?_⟩
  rw [cPt_comp_vHom, Equiv.apply_symm_apply]
  rfl

/-- A function is invertible on the open set where it is not zero. -/
lemma isUnit_ι_appTop {X : Scheme.{u}} (g : Γ(X, ⊤)) : IsUnit ((X.basicOpen g).ι.appTop.hom g) := by
  have hle : (X.basicOpen g).ι ''ᵁ ⊤ ≤ X.basicOpen g := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have h : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom g) :=
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace g
  have e : (X.basicOpen g).ι.appTop =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op ≫ X.presheaf.map (homOfLE hle).op := by
    rw [← Functor.map_comp]
    rfl
  rw [e]
  exact h.map (X.presheaf.map (homOfLE hle).op).hom

lemma mem_basicOpen_or (hκ : 2 * κ = 1) (w : CPt (val r (cScheme r))) (y : (cScheme r).left) :
    y ∈ (cScheme r).left.basicOpen w.p ∨ y ∈ (cScheme r).left.basicOpen (w.q * (1 + 1 * w.q)) ∨
      y ∈ (cScheme r).left.basicOpen (w.q * (1 + -1 * w.q)) := by
  let e := ((cScheme r).left.evaluation ⊤ y trivial).hom
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨h₁, h₂, h₃⟩ := hcon
  have h₁' : e w.p = 0 := (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ _).2 h₁
  have h₂' : e (w.q * (1 + 1 * w.q)) = 0 := (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ _).2 h₂
  have h₃' : e (w.q * (1 + -1 * w.q)) = 0 := (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ _).2 h₃
  have hs := congrArg e w.sq
  have h2 := congrArg (e.comp (structMap (cScheme r))) hκ
  rw [map_mul, map_ofNat, map_one] at h2
  simp only [map_mul, map_add, map_one, map_neg, map_pow, map_sub] at h₂' h₃' hs
  rw [h₁'] at hs
  have hq : e w.q ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have k₂ := (mul_eq_zero.1 h₂').resolve_left hq
  have k₃ := (mul_eq_zero.1 h₃').resolve_left hq
  have k : (2 : (cScheme r).left.residueField y) = 0 := by linear_combination k₂ + k₃
  rw [k, zero_mul] at h2
  exact zero_ne_one h2

lemma exists_lift_openHom_of_q (W : (cScheme r).left.Opens) (w : CPt (val r (cScheme r))) (hw : w = cPt r _ (𝟙 _))
    {ε : Γ((cScheme r).left, ⊤)} (hε : ε ^ 2 = 1) (h : IsUnit (W.ι.appTop.hom (w.q * (1 + ε * w.q)))) :
    ∃ x : Over.mk (W.ι ≫ (cScheme r).hom) ⟶ gScheme r, x ≫ vHom r = openHom W := by
  refine exists_lift_of_q (ε := W.ι.appTop.hom ε) _ ((map_pow _ ε 2).symm.trans ((congrArg _ hε).trans (map_one _))) ?_
  have e₁ : (cPt r _ (openHom W)).q = W.ι.appTop.hom w.q := by rw [cPt_openHom_q, hw]
  rw [e₁]
  rw [map_mul, map_add, map_mul, map_one] at h
  exact h

/-- `G` locally has a section over `G''`, and `G'` is the kernel. -/
theorem isLocallyTrivialSeq (hκ : 2 * κ = 1) : IsLocallyTrivialSeq (uHom r) (vHom r) where
  injective T x y h := (kPt r T).injective (incl_injective (by
    rw [← gPt_comp_uHom, ← gPt_comp_uHom]
    exact congrArg _ h))
  exact T g := by
    rw [← (cPt r T).apply_eq_iff_eq, cPt_comp_vHom, cPt_one, proj_eq_one_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(kPt r T).symm y, (gPt r T).injective (by rw [gPt_comp_uHom, Equiv.apply_symm_apply, hy])⟩
    · rintro ⟨g', rfl⟩
      exact ⟨kPt r T g', (gPt_comp_uHom g').symm⟩
  exists_section y := by
    -- it is enough to lift the point of `G''` given by an open subset
    suffices H : ∃ W : (cScheme r).left.Opens, y ∈ W ∧ ∃ x : Over.mk (W.ι ≫ (cScheme r).hom) ⟶ gScheme r,
        x ≫ vHom r = openHom W by
      obtain ⟨W, hyW, x, hx⟩ := H
      exact ⟨W, x.left, hyW, congrArg CommaMorphism.left hx⟩
    obtain ⟨w, hwd⟩ : ∃ w, w = cPt r _ (𝟙 (cScheme r)) := ⟨_, rfl⟩
    rcases mem_basicOpen_or hκ w y with h | h | h
    · refine ⟨_, h, exists_lift_of_p _ ?_⟩
      rw [cPt_openHom_p, ← hwd]
      exact isUnit_ι_appTop w.p
    · exact ⟨_, h, exists_lift_openHom_of_q _ w hwd (one_pow 2) (isUnit_ι_appTop _)⟩
    · exact ⟨_, h, exists_lift_openHom_of_q _ w hwd (by ring) (isUnit_ι_appTop _)⟩

/-- The sequence is exact in the sense of XI.4. -/
theorem isExactSeq (hκ : 2 * κ = 1) : IsExactSeq (uHom r) (vHom r) where
  injective := (isLocallyTrivialSeq hκ).injective
  exact := (isLocallyTrivialSeq hκ).exact
  flat := by
    have h₁ : Etale (gScheme r).hom := etale_g hκ
    have h₂ : Etale (cScheme r).hom := etale_c hκ
    have h₃ : Etale ((vHom r).left ≫ (cScheme r).hom) := by rw [Over.w]; exact h₁
    have : Etale (vHom r).left := Etale.of_comp _ (cScheme r).hom
    infer_instance
  surjective := ⟨fun y ↦ by
    obtain ⟨W, σ, hy, hσ⟩ := (isLocallyTrivialSeq hκ).exists_section y
    exact ⟨σ ⟨y, hy⟩, (Scheme.Hom.comp_apply σ _ _).symm.trans (congrArg (fun g : W.toScheme ⟶ _ ↦ g ⟨y, hy⟩) hσ)⟩⟩
  quasiCompact := by
    have : IsAffine (gScheme r).left := inferInstanceAs (IsAffine (Spec _))
    have : IsAffine (cScheme r).left := inferInstanceAs (IsAffine (Spec _))
    infer_instance

end Sequence

section Torsor

variable {r} {κ τ : R}

lemma val_mul {T : Over (Spec (.of R))} (hτ : τ * (1 - r) = 1) : structMap T τ * (1 - val r T) = 1 := by
  rw [← map_one (structMap T), ← map_sub, ← map_mul, hτ]

/-- The torsor is locally not empty. -/
lemma exists_cover_q (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) (U : Over (Spec (.of R))) :
    ∃ W ∈ fpqc (Spec (.of R)) U, ∀ ⦃V : Over (Spec (.of R))⦄ (f : V ⟶ U), W f → Nonempty ((qFunctor r).obj (op V)) := by
  let Q := EquationSystem.scheme (qEquations r)
  let g : Q ⟶ Over.mk (𝟙 (Spec (.of R))) := Over.homMk Q.hom (Category.comp_id _)
  have h₁ : Etale Q.hom := etale_q hκ hτ
  have : Flat g.left := inferInstanceAs (Flat Q.hom)
  have : Surjective g.left := surjective_q hκ
  have : QuasiCompact g.left := inferInstanceAs (QuasiCompact Q.hom)
  refine ⟨_, (fpqc _).pullback_stable (Over.mkIdTerminal.from U) (generate_singleton_mem_fpqc g), fun V f hf ↦ ?_⟩
  obtain ⟨Z, a, _, ⟨⟩, -⟩ := hf
  exact ⟨(qRepresentable r).homEquiv a⟩

/-- The torsor under the first group, seen as a sheaf of groups. -/
def qTorsorFunctor (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) : Torsor (fpqc (Spec (.of R))) (kFunctor r) where
  obj := qFunctor r
  isSheaf :=
    haveI : (qFunctor r).IsRepresentable := ⟨_, ⟨qRepresentable r⟩⟩
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  smul U e x := QPt.act e x
  one_smul U x := QPt.one_act x
  mul_smul U e e' x := QPt.mul_act e e' x
  map_smul f e x := QPt.ext (by
    change (f.unop.left.appTop.hom) (e.d + x.d - val r _ * e.d * x.d) = _
    rw [map_sub, map_add, map_mul, map_mul, map_val]
    rfl)
  existsUnique_smul U x y := QPt.existsUnique_act (val_mul hτ) x y
  locallyNonempty := exists_cover_q hκ hτ

/-- The torsor under the first group. -/
def qTorsor (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) : Torsor (fpqc (Spec (.of R))) (yonedaGrpObj (kScheme r)) :=
  Torsor.ofGroupIso (kIso r) (qTorsorFunctor hκ hτ)

variable (r) in
/-- The bundle under the second group that the torsor defines. -/
def pTorsor (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) : Torsor (fpqc (Spec (.of R))) (yonedaGrpObj (gScheme r)) :=
  (qTorsor hκ hτ).changeGroup (yonedaGrpObjMap (uHom r)) (isSheaf_yonedaGrpObj (gScheme r))

/-- The bundle has a section over a scheme on which `1 - r` is a square. -/
lemma nonempty_pTorsor (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) (T : Over (Spec (.of R))) (x : Γ(T.left, ⊤))
    (hx : x ^ 2 = 1 - val r T) : Nonempty ((pTorsor r hκ hτ).obj.obj (op T)) := by
  let Q := qTorsor hκ hτ
  have hxY (Y : Over T) : (Y.hom.left.appTop.hom x) ^ 2 = 1 - val r Y.left := by
    rw [← map_pow, hx, map_sub, map_one, map_val]
  let F (Y : Over T) (y : Q.obj.obj (op Y.left)) : (yonedaGrpObj (gScheme r)).obj (op Y.left) :=
    (gPt r Y.left).symm (QPt.toG (val_mul hτ) (hxY Y) y)
  have hF {Y Y' : Over T} (a : Y' ⟶ Y) (y : Q.obj.obj (op Y.left)) :
      F Y' (Q.obj.map a.left.op y) = (yonedaGrpObj (gScheme r)).map a.left.op (F Y y) := by
    refine (gPt r Y'.left).injective ?_
    have e := gPt_comp (r := r) a.left (F Y y)
    refine Eq.trans ?_ e.symm
    simp only [F, Equiv.apply_symm_apply]
    refine QPt.toG_map _ (map_val r a.left) _ _ _ _ (RingHom.congr_fun (comp_structMap a.left) τ) ?_ y
    rw [← Over.w a, appTop_comp]
  let s := Torsor.mkHom Q F hF
  have hs : s ∈ (Torsor.changeGroupSubfunctor (yonedaGrpObjMap (uHom r)) Q).obj (op T) := by
    rw [Torsor.mem_changeGroupSubfunctor_iff]
    intro Y g y
    rw [Torsor.evalHom_mkHom, Torsor.evalHom_mkHom]
    refine (gPt r Y.left).injective ?_
    have e₁ : gPt r Y.left (F Y (g • y)) = QPt.toG (val_mul hτ) (hxY Y) (QPt.act (kPt r _ g) y) :=
      (gPt r Y.left).apply_symm_apply _
    have e₂ : gPt r Y.left (F Y y) = QPt.toG (val_mul hτ) (hxY Y) y := (gPt r Y.left).apply_symm_apply _
    let g' : Y.left ⟶ kScheme r := g
    let z : Y.left ⟶ gScheme r := F Y y
    have e₃ : gPt r Y.left (z * (g' ≫ uHom r)⁻¹) = QPt.toG (val_mul hτ) (hxY Y) y * (incl (kPt r _ g'))⁻¹ := by
      rw [gPt_mul, gPt_inv, gPt_comp_uHom]
      exact congrArg (· * _) e₂
    exact (e₁.trans (QPt.toG_act _ _ _ _)).trans e₃.symm
  exact ⟨Torsor.ofLargeEquiv (Torsor.changeGroupIsTorsorOf (yonedaGrpObjMap (uHom r)) Q
    (isSheaf_yonedaGrpObj (gScheme r))) _ ⟨s, hs⟩⟩

end Torsor

section Local

variable [IsLocalRing R] {r} {κ τ : R}

/-- Over a local scheme, the condition of XI.4.6 means: there is a section over a finite, locally free and surjective
scheme. -/
lemma exists_finite_section {F : (Over (Spec (.of R)))ᵒᵖ ⥤ Type u} (h : IsFinitelyTrivial F) :
    ∃ T : Over (Spec (.of R)), IsFinite T.hom ∧ Surjective T.hom ∧ Nonempty (F.obj (op T)) := by
  obtain ⟨U, T, π, hs, h₁, -, -, h₂, h₃⟩ := h (IsLocalRing.closedPoint R)
  have hU : U = ⊤ := IsLocalRing.closed_point_mem_iff.1 hs
  subst hU
  have : IsIso (Scheme.Opens.ι (⊤ : (Spec (.of R)).Opens)) := inferInstanceAs (IsIso (Spec (.of R)).topIso.hom)
  exact ⟨_, inferInstanceAs (IsFinite (π ≫ Scheme.Opens.ι ⊤)), inferInstanceAs (Surjective (π ≫ Scheme.Opens.ι ⊤)), h₃⟩

/-- A presheaf with a section over a finite, locally free and surjective scheme satisfies the condition of XI.4.6. -/
lemma isFinitelyTrivial_of_finite {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} (T : Over S) [IsFinite T.hom] [Flat T.hom]
    [LocallyOfFinitePresentation T.hom] [Surjective T.hom] (h : Nonempty (F.obj (op T))) : IsFinitelyTrivial F := by
  intro s
  let e : T.left ⟶ (⊤ : S.Opens).toScheme := T.hom ≫ S.topIso.inv
  have he : e ≫ (⊤ : S.Opens).ι = T.hom := by
    rw [Category.assoc, ← Scheme.topIso_hom, Iso.inv_hom_id, Category.comp_id]
  refine ⟨⊤, T.left, e, trivial, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact h.map fun x ↦ F.map (Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ T.hom = e ≫ (⊤ : S.Opens).ι
    rw [he, Category.id_comp]) : Over.mk (e ≫ (⊤ : S.Opens).ι) ⟶ T).op x

omit [IsLocalRing R] in
/-- The map `R → Γ(T, 𝒪)` of a finite surjective scheme is integral, and its map of spectra is surjective. -/
lemma isIntegral_structMap (T : Over (Spec (.of R))) [IsFinite T.hom] [Surjective T.hom] :
    (structMap T).IsIntegral ∧ Function.Surjective (PrimeSpectrum.comap (structMap T)) := by
  have hT : IsAffine T.left := isAffine_of_isAffineHom T.hom
  have e : T.hom = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (structMap T)) := eq_toSpecΓ_comp_map T.hom
  have e' : Spec.map (CommRingCat.ofHom (structMap T)) = inv T.left.toSpecΓ ≫ T.hom := by
    rw [IsIso.eq_inv_comp, ← e]
  have h₁ : IsFinite (Spec.map (CommRingCat.ofHom (structMap T))) := by
    rw [e']
    infer_instance
  have h₂ : Surjective (Spec.map (CommRingCat.ofHom (structMap T))) := by
    rw [e']
    infer_instance
  exact ⟨((IsFinite.SpecMap_iff _).1 h₁).to_isIntegral, h₂.surj⟩

variable [IsDomain R] [IsIntegrallyClosed R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The torsor does not satisfy the condition of XI.4.6. -/
lemma not_isFinitelyTrivial_qTorsor (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) (hr : r ≠ 0) (hr' : ¬ IsUnit r)
    (hsq : ∀ z : K, z ^ 2 ≠ algebraMap R K (1 - r)) : ¬ IsFinitelyTrivial (qTorsor hκ hτ).obj := by
  intro h
  obtain ⟨T, h₁, h₂, ⟨y⟩⟩ := exists_finite_section h
  obtain ⟨h₃, h₄⟩ := isIntegral_structMap T
  exact (isEmpty_qPt K hr hr' hsq (structMap T) h₃ h₄).elim y

omit [IsLocalRing R] [IsIntegrallyClosed R] in
/-- The bundle satisfies the condition of XI.4.6. -/
lemma isFinitelyTrivial_pTorsor (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) : IsFinitelyTrivial (pTorsor r hκ hτ).obj := by
  let g : Polynomial R := Polynomial.X ^ 2 - Polynomial.C (1 - r)
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  let A := AdjoinRoot g
  have : Module.Finite R A := hg.finite_adjoinRoot
  have : Module.Free R A := hg.free_adjoinRoot
  let T : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  have h₁ : IsFinite T.hom := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have h₂ : Flat T.hom := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Algebra.FinitePresentation R A := inferInstance
  have h₃ : LocallyOfFinitePresentation T.hom :=
    (LocallyOfFinitePresentation.SpecMap_iff _).2 (RingHom.finitePresentation_algebraMap.2 inferInstance)
  have : Nontrivial A := AdjoinRoot.nontrivial g (by
    rw [Polynomial.degree_X_pow_sub_C two_pos]
    norm_num)
  have h₄ : Surjective T.hom := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := A)⟩
  refine isFinitelyTrivial_of_finite T (nonempty_pTorsor hκ hτ T ((Scheme.ΓSpecIso (.of A)).inv (AdjoinRoot.root g)) ?_)
  have e₁ : val r T = (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r) := by
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))
    exact congrArg (fun χ : CommRingCat.of R ⟶ Γ(Spec (.of A), ⊤) ↦ χ.hom r) this.symm
  have e₂ : (AdjoinRoot.root g) ^ 2 = 1 - algebraMap R A r := by
    have := AdjoinRoot.eval₂_root g
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, map_sub, map_one] at this
    exact this
  rw [e₁, ← map_pow, e₂, map_sub, map_one]

omit [IsLocalRing R] [IsIntegrallyClosed R] [IsFractionRing R K] in
/-- Every section of the third group lifts to the second group. -/
lemma exists_lift_section (hsq : ∀ z : K, z ^ 2 ≠ algebraMap R K (1 - r)) (c : 𝟙_ (Over (Spec (.of R))) ⟶ cScheme r) :
    ∃ g : 𝟙_ (Over (Spec (.of R))) ⟶ gScheme r, g ≫ vHom r = c := by
  have hb : Function.Bijective (structMap (𝟙_ (Over (Spec (.of R))))) := by
    have e : structMap (𝟙_ (Over (Spec (.of R)))) = (Scheme.ΓSpecIso (.of R)).inv.hom := by
      change ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of R)))).hom = _
      rw [Scheme.Hom.id_appTop, Category.comp_id]
    rw [e]
    exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv
  obtain ⟨p, hp⟩ := hb.2 (cPt r _ c).p
  obtain ⟨q, hq⟩ := hb.2 (cPt r _ c).q
  have hpq : p * q = 0 := hb.1 (by rw [map_mul, hp, hq, (cPt r _ c).mul_eq, map_zero])
  have hs : p ^ 2 + (1 - r) * q ^ 2 = 1 := hb.1 (by
    rw [map_add, map_pow, map_mul, map_sub, map_one, map_pow, hp, hq]
    exact (cPt r _ c).sq)
  rcases mul_eq_zero.1 hpq with h | h
  · exfalso
    rw [h] at hs
    have hK : algebraMap R K (1 - r) * algebraMap R K q ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, ← map_one (algebraMap R K)]
      congr 1
      linear_combination hs
    have hq₀ : algebraMap R K q ≠ 0 := by
      intro e
      rw [e] at hK
      simp at hK
    refine hsq (algebraMap R K q)⁻¹ ?_
    field_simp
    linear_combination -hK
  · refine exists_lift_of_p c ?_
    rw [← hp]
    rw [h] at hs
    exact (IsUnit.of_mul_eq_one p (by linear_combination hs)).map _

/-- The example over a local integrally closed domain. -/
theorem forall_map_class_ne (hκ : 2 * κ = 1) (hτ : τ * (1 - r) = 1) (hr : r ≠ 0) (hr' : ¬ IsUnit r)
    (hsq : ∀ z : K, z ^ 2 ≠ algebraMap R K (1 - r)) (Q : Torsor (fpqc (Spec (.of R))) (yonedaGrpObj (kScheme r)))
    (hQ : IsFinitelyTrivial Q.obj) :
    H1.map (yonedaGrpObjMap (uHom r)) (isSheaf_yonedaGrpObj (gScheme r)) Q.class ≠ (pTorsor r hκ hτ).class := by
  intro h
  let hex := isExactSeq (r := r) hκ
  let _ := H1.commGroupOfGrpObj (K := fpqc (Spec (.of R))) (G := kScheme r)
  let _ := H1.commGroupOfGrpObj (K := fpqc (Spec (.of R))) (G := gScheme r)
  have h₁ : yonedaH1MapHom (uHom r) (Q.class / (qTorsor hκ hτ).class) = 1 := by
    rw [map_div, div_eq_one]
    exact h
  obtain ⟨c, hc⟩ := (hex.cohomology_exact.2.2.2.1 (Q.class / (qTorsor hκ hτ).class)).1 h₁
  have h₂ : Q.class / (qTorsor hκ hτ).class = 1 := by
    rw [← hc]
    exact (hex.cohomology_exact.2.2.1 c).2 (exists_lift_section K hsq c)
  obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 (div_eq_one.1 h₂)
  exact not_isFinitelyTrivial_qTorsor K hκ hτ hr hr' hsq (hQ.of_hom e.hom.hom)

end Local

end

end FiniteCoverExample

open FiniteCoverExample in
/-- XI.4.6, last claim: **false** as stated. Call a bundle *finitely trivial* if it satisfies the condition of XI.4.6: it
becomes trivial over schemes which are finite and locally free over open sets that cover `S`. There are a scheme `S` (the
spectrum of a discrete valuation ring) and an exact sequence `0 → G' → G → G'' → 0` of commutative affine étale groups
over `S`, such that `G` even has sections over an open covering of `G''`, and a finitely trivial bundle `P` under `G`, such
that the associated bundle under `G''` is trivial, but `P` does not come from any finitely trivial bundle under `G'`. So
the sequence XI.4.5 for finitely trivial bundles is not exact at `H¹(S, G)`.

The groups are affine, so they are quasi-projective over `S`, every torsor is a scheme (`exists_representableBy_of_torsor`),
and no earlier condition of SGA is violated. -/
theorem not_exact_finitelyTrivial : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (G' G G'' : Over (Spec (.of R))) (_ : GrpObj G') (_ : GrpObj G) (_ : GrpObj G'') (_ : IsCommMonObj G')
    (_ : IsCommMonObj G) (_ : IsCommMonObj G'') (u : G' ⟶ G) (v : G ⟶ G'') (_ : IsMonHom u) (_ : IsMonHom v)
    (P : Torsor (fpqc (Spec (.of R))) (yonedaGrpObj G)),
    (IsAffineHom G'.hom ∧ IsAffineHom G.hom ∧ IsAffineHom G''.hom ∧ Etale G'.hom ∧ Etale G.hom ∧ Etale G''.hom) ∧
    IsExactSeq u v ∧ IsLocallyTrivialSeq u v ∧ IsFinitelyTrivial P.obj ∧
    H1.map (yonedaGrpObjMap v) (isSheaf_yonedaGrpObj G'') P.class = H1.trivialClass _ _ (isSheaf_yonedaGrpObj G'') ∧
    ∀ Q : Torsor (fpqc (Spec (.of R))) (yonedaGrpObj G'), IsFinitelyTrivial Q.obj →
      H1.map (yonedaGrpObjMap u) (isSheaf_yonedaGrpObj G) Q.class ≠ P.class := by
  let p : Ideal ℤ := Ideal.span {5}
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by decide)
  have hp' : p.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hp₀ : p ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hp.ne_zero
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hp₀ R
  let r : R := algebraMap ℤ R 5
  have hinj : Function.Injective (algebraMap ℤ R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors p)
  have hr : r ≠ 0 := fun h ↦ hp.ne_zero (hinj (h.trans (map_zero _).symm))
  have hr' : r ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R p 5).2 (Ideal.mem_span_singleton_self 5)
  have h2 : (2 : ℤ) ∈ p.primeCompl := by
    change (2 : ℤ) ∉ Ideal.span {5}
    rw [Ideal.mem_span_singleton]
    norm_num
  obtain ⟨κ, hκ⟩ := (IsLocalization.map_units R (⟨2, h2⟩ : p.primeCompl)).exists_right_inv
  have hκ' : 2 * κ = 1 := by
    rw [← hκ]
    simp
  obtain ⟨τ, hτ⟩ := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits r hr').exists_left_inv
  -- the field of fractions maps to `ℚ`
  have hunit (y : p.primeCompl) : IsUnit (algebraMap ℤ ℚ y) := by
    refine isUnit_iff_ne_zero.2 ?_
    rw [Ne, map_eq_zero_iff _ (algebraMap ℤ ℚ).injective_int]
    rintro e
    exact y.2 (e ▸ p.zero_mem)
  let l : R →+* ℚ := IsLocalization.lift hunit
  have hl : Function.Injective l := (IsLocalization.lift_injective_iff hunit).2 fun x y ↦
    ⟨fun e ↦ congrArg _ (hinj e), fun e ↦ congrArg _ ((algebraMap ℤ ℚ).injective_int e)⟩
  let L : FractionRing R →+* ℚ := IsFractionRing.lift hl
  have hsq (z : FractionRing R) : z ^ 2 ≠ algebraMap R (FractionRing R) (1 - r) := by
    intro h
    have h' := congrArg L h
    rw [map_pow, IsFractionRing.lift_algebraMap hl, map_sub, map_one, IsLocalization.lift_eq hunit] at h'
    norm_num at h'
    nlinarith [sq_nonneg (L z)]
  refine ⟨R, inferInstance, inferInstance, inferInstance, kScheme r, gScheme r, cScheme r, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, uHom r, vHom r, inferInstance, inferInstance,
    pTorsor r hκ' hτ, ⟨inferInstanceAs (IsAffineHom (EquationSystem.scheme _).hom),
      inferInstanceAs (IsAffineHom (EquationSystem.scheme _).hom),
      inferInstanceAs (IsAffineHom (EquationSystem.scheme _).hom), etale_k hκ', etale_g hκ', etale_c hκ'⟩,
    isExactSeq hκ', isLocallyTrivialSeq hκ', isFinitelyTrivial_pTorsor hκ' hτ, ?_, fun Q hQ ↦ ?_⟩
  · exact ((isExactSeq hκ').cohomology_exact.2.2.2.2 _).2 ⟨(qTorsor hκ' hτ).class, rfl⟩
  · exact forall_map_class_ne (FractionRing R) hκ' hτ hr hr' hsq Q hQ

end SGA.SGA1.ExposeXI
