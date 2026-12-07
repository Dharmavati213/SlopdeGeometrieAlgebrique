/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.CoveringOfCharts
import SGA.Foundations.Topology.SheafCohomologyFirstImage

/-!
# Locally constant sheaves and finite coverings

* `TopCat.SheafH.exists_trivializing_covering`: a locally constant abelian sheaf with finite stalks becomes constant
  on a finite covering. The points of the covering over `x` are the isomorphisms from a fixed group to the stalk
  at `x`.
* `TopCat.SheafH.exists_covering_kill`: a class of degree `1` with coefficients in a finite constant sheaf vanishes
  on a finite covering. The points of the covering over `x` are the liftings of a section to the stalk at `x`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology Topology

universe u

namespace TopCat.SheafH

variable {S : TopCat.{u}}

/-- The stalk of an abelian sheaf. -/
noncomputable abbrev stk (G : AbSh S) (x : S) : AddCommGrpCat.{u} :=
  TopCat.Presheaf.stalk (X := S) (C := AddCommGrpCat.{u}) G.obj x

/-- The germ of a section of an abelian sheaf. -/
noncomputable abbrev grm (G : AbSh S) (V : Opens S) (x : S) (hx : x ∈ V) :
    G.obj.obj (op V) →+ stk G x :=
  (TopCat.Presheaf.germ (X := S) G.obj V x hx).hom

theorem grm_res (G : AbSh S) {V' V : Opens S} (h : V' ≤ V) (x : S) (hx : x ∈ V') (t : G.obj.obj (op V)) :
    grm G V' x hx (G.obj.map (homOfLE h).op t) = grm G V x (h hx) t :=
  TopCat.Presheaf.germ_res_apply (X := S) G.obj (homOfLE h) x hx t

/-- The set of points where two sections have the same germ is open. -/
theorem isOpen_grm_eq (G : AbSh S) {V W : Opens S} (t : G.obj.obj (op V)) (t' : G.obj.obj (op W)) :
    IsOpen {x : S | ∃ (hx : x ∈ V) (hx' : x ∈ W), grm G V x hx t = grm G W x hx' t'} := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro x ⟨hx, hx', h⟩
  obtain ⟨N, hxN, i₁, i₂, hN⟩ := TopCat.Presheaf.germ_eq (X := S) G.obj x hx hx' t t' h
  refine ⟨N, fun y hy => ⟨i₁.le hy, i₂.le hy, ?_⟩, N.2, hxN⟩
  have h1 := grm_res G i₁.le y hy t
  have h2 := grm_res G i₂.le y hy t'
  exact h1.symm.trans ((congrArg (grm G N y hy) hN).trans h2)

/-- The map from a constant sheaf given by global sections. -/
noncomputable def ofGlobalSections (G : AbSh S) (A : AddCommGrpCat.{u})
    (t : A →+ G.obj.obj (op (⊤ : Opens S))) : (cst S).obj A ⟶ G :=
  ((constantSheafAdjunction S).homEquiv A G).symm (AddCommGrpCat.ofHom t)

theorem ofGlobalSections_app (G : AbSh S) (A : AddCommGrpCat.{u})
    (t : A →+ G.obj.obj (op (⊤ : Opens S))) (a : A) :
    (ofGlobalSections G A t).hom.app (op ⊤) (Weil.ConstantSheafSections.constSection (X := S) A ⊤ a) =
      t a := by
  have h := ((constantSheafAdjunction S).homEquiv_unit (X := A) (Y := G)
    (f := ofGlobalSections G A t)).symm
  rw [ofGlobalSections, Equiv.apply_symm_apply] at h
  exact ConcreteCategory.congr_hom h a

/-- A constant sheaf maps isomorphically to `G` if the germs of the sections are all of the stalks. -/
theorem isIso_ofGlobalSections (G : AbSh S) (A : AddCommGrpCat.{u})
    (t : A →+ G.obj.obj (op (⊤ : Opens S)))
    (h : ∀ x : S, Function.Bijective fun a : A => grm G ⊤ x (Opens.mem_top x) (t a)) :
    IsIso (ofGlobalSections G A t) := by
  have h1 : ∀ x : S, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (ofGlobalSections G A t).hom) := fun x => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    refine (Function.Bijective.of_comp_iff _
      (Weil.ConstantSheafSections.germ_constSection_top_bijective (X := S) A x)).1 ?_
    have h2 : (fun a : A => grm G ⊤ x (Opens.mem_top x) (t a)) =
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (ofGlobalSections G A t).hom) ∘
          fun a : A => (Weil.ConstantSheafSections.constSheaf (X := S) A).presheaf.germ ⊤ x
            (Opens.mem_top x) (Weil.ConstantSheafSections.constSection (X := S) A ⊤ a) := by
      funext a
      have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := S) (C := AddCommGrpCat.{u}) ⊤ x
        (Opens.mem_top x) (ofGlobalSections G A t).hom
        (Weil.ConstantSheafSections.constSection (X := S) A ⊤ a)
      refine Eq.trans ?_ h2.symm
      exact congrArg (grm G ⊤ x (Opens.mem_top x)) (ofGlobalSections_app G A t a).symm
    exact h2 ▸ h x
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    (F := ((cst S).obj A : TopCat.Sheaf AddCommGrpCat.{u} S)) (ofGlobalSections G A t)

/-- A chart of a locally constant sheaf at a point. -/
structure LocConstChart (G : AbSh S) (s : S) where
  /-- The open neighbourhood. -/
  D : Opens S
  mem : s ∈ D
  /-- The group of values. -/
  A : AddCommGrpCat.{u}
  finite : Finite A
  /-- The sections. -/
  σ : A →+ G.obj.obj (op D)
  bijective : ∀ (y : S) (hy : y ∈ D), Function.Bijective ((grm G D y hy).comp σ)

theorem nonempty_locConstChart {G : AbSh S} (hG : IsFiniteLocConst G) (s : S) :
    Nonempty (LocConstChart G s) := by
  obtain ⟨D, hs, A, hA, σ, hσ⟩ := hG s
  exact ⟨⟨D, hs, A, hA, σ, hσ⟩⟩

/-- A chosen chart. -/
noncomputable def locConstChart {G : AbSh S} (hG : IsFiniteLocConst G) (s : S) : LocConstChart G s :=
  (nonempty_locConstChart hG s).some

/-- The isomorphism from the group of a chart to a stalk. -/
noncomputable def LocConstChart.iso {G : AbSh S} {s : S} (c : LocConstChart G s) (x : S) (hx : x ∈ c.D) :
    c.A ≃+ stk G x :=
  AddEquiv.ofBijective ((grm G c.D x hx).comp c.σ) (c.bijective x hx)

theorem LocConstChart.iso_apply {G : AbSh S} {s : S} (c : LocConstChart G s) (x : S) (hx : x ∈ c.D)
    (a : c.A) : c.iso x hx a = grm G c.D x hx (c.σ a) := rfl

/-- Composition with an isomorphism. -/
def transEquiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (e : B ≃+ C) :
    (A ≃+ B) ≃ (A ≃+ C) where
  toFun φ := φ.trans e
  invFun φ := φ.trans e.symm
  left_inv φ := by ext a; simp
  right_inv φ := by ext a; simp

section Trivializing

variable (G : AbSh S) (A : AddCommGrpCat.{u}) [Finite A]

/-- The charted family of sets of isomorphisms from `A` to the stalks of `G`. -/
noncomputable def isoCharts (hG : IsFiniteLocConst G) :
    ChartedFibres.{u, u, u} fun x : S => A ≃+ stk G x where
  ι := S
  D s := (locConstChart hG s).D
  isOpen_D s := (locConstChart hG s).D.2
  exists_mem x := ⟨x, (locConstChart hG x).mem⟩
  A s := A ≃+ (locConstChart hG s).A
  τ s x hx := transEquiv ((locConstChart hG s).iso x hx)
  isOpen_agree i j φ ψ := by
    have h := isOpen_iInter_of_finite fun a : A => isOpen_grm_eq G
      ((locConstChart hG i).σ (φ a)) ((locConstChart hG j).σ (ψ a))
    convert (h.inter (locConstChart hG i).D.2).inter (locConstChart hG j).D.2 using 1
    ext x
    constructor
    · rintro ⟨hi, hj, h⟩
      exact ⟨⟨Set.mem_iInter.2 fun a => ⟨hi, hj, DFunLike.congr_fun h a⟩, hi⟩, hj⟩
    · rintro ⟨⟨h, hi⟩, hj⟩
      refine ⟨hi, hj, AddEquiv.ext fun a => ?_⟩
      obtain ⟨_, _, ha⟩ := Set.mem_iInter.1 h a
      exact ha

theorem finite_isoCharts (hG : IsFiniteLocConst G) (i : (isoCharts G A hG).ι) :
    Finite ((isoCharts G A hG).A i) := by
  have : Finite (locConstChart hG i).A := (locConstChart hG i).finite
  change Finite (A ≃+ (locConstChart hG i).A)
  exact Finite.of_injective
    (fun φ : A ≃+ (locConstChart hG i).A => (φ : A → (locConstChart hG i).A)) DFunLike.coe_injective

/-- The covering as a map of spaces. -/
noncomputable def isoCover (hG : IsFiniteLocConst G) : TopCat.of (isoCharts G A hG).Total ⟶ S :=
  TopCat.ofHom ⟨(isoCharts G A hG).proj, (isoCharts G A hG).continuous_proj⟩

/-- The inverse image of `G` on the covering is constant. -/
theorem nonempty_iso_isoCover (hG : IsFiniteLocConst G) :
    Nonempty ((cst (TopCat.of (isoCharts G A hG).Total)).obj A ≅
      (sheafPullback (isoCover G A hG)).obj G) := by
  let C := isoCharts G A hG
  let p := isoCover G A hG
  have hloc : ∀ a : A, ∃ t : ((sheafPullback p).obj G).obj.obj (op (⊤ : Opens (TopCat.of C.Total))),
      ∀ e : C.Total, grm ((sheafPullback p).obj G) ⊤ e (Opens.mem_top e) t =
        Stacks.Topology.ambientStalkHom p (C := AddCommGrpCat.{u}) G e (e.2 a) := by
    intro a
    obtain ⟨t, ht⟩ := TopCat.Sheaf.exists_pullback_section_of_germs p G ⊤ (fun e _ => e.2 a) (by
      intro e _
      obtain ⟨i, hi⟩ := C.exists_mem (C.proj e)
      obtain ⟨φ, hφ⟩ := C.exists_pt i e hi
      let W : Opens (TopCat.of C.Total) :=
        ⟨{e : C.Total | ∃ (x : S) (hx : x ∈ C.D i), x ∈ Set.univ ∧ e = C.pt i φ x hx},
          C.isOpen_sheet i φ Set.univ isOpen_univ⟩
      refine ⟨W, ⟨_, hi, Set.mem_univ _, hφ⟩, le_top, (locConstChart hG i).D, ?_, (locConstChart hG i).σ ((show A ≃+ (locConstChart hG i).A from φ) a), ?_⟩
      · rintro _ ⟨x, hx, -, rfl⟩
        exact hx
      · rintro _ ⟨x, hx, -, rfl⟩
        rfl)
    exact ⟨t, fun e => ht e (Opens.mem_top e)⟩
  choose t ht using hloc
  let t' : A →+ ((sheafPullback p).obj G).obj.obj (op (⊤ : Opens (TopCat.of C.Total))) :=
    AddMonoidHom.mk' t fun a b => by
      refine TopCat.Presheaf.section_ext ((sheafPullback p).obj G) _ _ _ fun e he => ?_
      refine (ht (a + b) e).trans ?_
      have h1 := map_add (grm ((sheafPullback p).obj G) ⊤ e (Opens.mem_top e)) (t a) (t b)
      refine Eq.trans ?_ h1.symm
      rw [ht a, ht b, map_add]
      exact map_add (Stacks.Topology.ambientStalkHom p (C := AddCommGrpCat.{u}) G e).hom (e.2 a) (e.2 b)
  have h := isIso_ofGlobalSections ((sheafPullback p).obj G) A t' fun e => by
    have h1 : (fun a : A => grm ((sheafPullback p).obj G) ⊤ e (Opens.mem_top e) (t' a)) =
        (Stacks.Topology.ambientStalkHom p (C := AddCommGrpCat.{u}) G e) ∘ e.2 := funext fun a => ht a e
    rw [h1]
    exact ((ConcreteCategory.isIso_iff_bijective _).1
      (Stacks.Topology.isIso_ambientStalkHom p (C := AddCommGrpCat.{u}) G e)).comp (AddEquiv.bijective e.2)
  exact ⟨@asIso _ _ _ _ _ h⟩

end Trivializing

/-- A locally constant abelian sheaf with finite stalks becomes constant on a finite covering, whose image contains a
given point. -/
theorem exists_trivializing_covering (G : AbSh S) (hG : IsFiniteLocConst G) (s : S) :
    ∃ (A : AddCommGrpCat.{u}) (_ : Finite A) (E : TopCat.{u}) (p : E ⟶ S),
      IsCoveringMap p ∧ (∀ x, (p ⁻¹' {x}).Finite) ∧ s ∈ Set.range p ∧
      Nonempty ((cst E).obj A ≅ (sheafPullback p).obj G) := by
  let A := (locConstChart hG s).A
  have hA : Finite A := (locConstChart hG s).finite
  refine ⟨A, hA, TopCat.of (isoCharts G A hG).Total, isoCover G A hG,
    (isoCharts G A hG).isCoveringMap_proj, fun x => ?_, ?_, nonempty_iso_isoCover G A hG⟩
  · have := finite_isoCharts G A hG
    exact (isoCharts G A hG).fibre_finite x
  · exact ⟨(isoCharts G A hG).pt s (AddEquiv.refl A) s (locConstChart hG s).mem, rfl⟩

/-! ### Classes of degree one -/

theorem _root_.CategoryTheory.ShortComplex.ShortExact.comp_g_comp_extClass {D : Type*} [Category D] [Abelian D]
    [HasExt.{u} D] {T : ShortComplex D} (hT : T.ShortExact) {A : D} (x : Ext.{u} A T.X₂ 0) :
    (x.comp (Ext.mk₀ T.g) (add_zero 0)).comp hT.extClass (zero_add 1) = 0 := by
  rw [Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]

theorem cohomologyPullback_comp_extClass_eq_zero {X Y : TopCat.{u}} (p : X ⟶ Y) {T : ShortComplex (AbSh Y)}
    (hT : T.ShortExact) (y : CategoryTheory.Sheaf.H.{u} T.X₃ 0)
    (t : CategoryTheory.Sheaf.H.{u} ((sheafPullback p).obj T.X₂) 0)
    (h : cohomologyPullback p _ 0 y = CategoryTheory.Sheaf.H.map ((sheafPullback p).map T.g) 0 t) :
    cohomologyPullback p T.X₁ 1 (Ext.comp y hT.extClass rfl) = 0 := by
  rw [cohomologyPullback_comp_extClass, h, CategoryTheory.Sheaf.H.map_apply]
  exact (hT.map_of_exact (sheafPullback p)).comp_g_comp_extClass t

section DegreeOne

variable {T : ShortComplex (AbSh S)} (hT : T.ShortExact)

include hT in
theorem exists_section_of_map_eq_zero {V : Opens S} (u : T.X₂.obj.obj (op V))
    (hu : T.g.hom.app (op V) u = 0) : ∃ w : T.X₁.obj.obj (op V), T.f.hom.app (op V) w = u := by
  have := hT.mono_f
  let φ : freeOpen V ⟶ T.X₂ := (freeOpenHomEquiv V _).symm u
  have hφ : φ ≫ T.g = 0 := by
    apply (freeOpenHomEquiv V _).injective
    rw [freeOpenHomEquiv_comp, Equiv.apply_symm_apply, hu, freeOpenHomEquiv_apply]
    rfl
  refine ⟨freeOpenHomEquiv V _ (hT.exact.lift φ hφ), ?_⟩
  rw [← freeOpenHomEquiv_comp, hT.exact.lift_f, Equiv.apply_symm_apply]

include hT in
theorem map_f_injective {V : Opens S} : Function.Injective (T.f.hom.app (op V)) := by
  have := hT.mono_f
  intro a b hab
  have h1 : (freeOpenHomEquiv V T.X₁).symm a ≫ T.f = (freeOpenHomEquiv V T.X₁).symm b ≫ T.f := by
    apply (freeOpenHomEquiv V _).injective
    rw [freeOpenHomEquiv_comp, freeOpenHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab]
  exact (freeOpenHomEquiv V T.X₁).symm.injective ((cancel_mono T.f).1 h1)

theorem res_hom {F G : AbSh S} (φ : F ⟶ G) {V' V : Opens S} (h : V' ≤ V) (t : F.obj.obj (op V)) :
    φ.hom.app (op V') (F.obj.map (homOfLE h).op t) = G.obj.map (homOfLE h).op (φ.hom.app (op V) t) :=
  ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE h).op) t

/-- The germs of liftings of a section `q` of `T₃`. -/
def LiftGerm (T : ShortComplex (AbSh S)) (q : T.X₃.obj.obj (op (⊤ : Opens S))) (x : S) : Type u :=
  {m : stk T.X₂ x // ∃ (V : Opens S) (hx : x ∈ V) (v : T.X₂.obj.obj (op V)),
    T.g.hom.app (op V) v = T.X₃.obj.map (homOfLE le_top).op q ∧ grm T.X₂ V x hx v = m}

/-- A chart of the torsor of liftings. -/
structure LiftChart (T : ShortComplex (AbSh S)) (q : T.X₃.obj.obj (op (⊤ : Opens S))) (s : S) where
  /-- The chart of the first sheaf. -/
  c : LocConstChart T.X₁ s
  /-- The open neighbourhood. -/
  D : Opens S
  mem : s ∈ D
  le : D ≤ c.D
  /-- The lifting. -/
  v : T.X₂.obj.obj (op D)
  map_v : T.g.hom.app (op D) v = T.X₃.obj.map (homOfLE le_top).op q

include hT in
theorem nonempty_liftChart (hG : IsFiniteLocConst T.X₁) (q : T.X₃.obj.obj (op (⊤ : Opens S))) (s : S) :
    Nonempty (LiftChart T q s) := by
  have := hT.epi_g
  let c := locConstChart hG s
  obtain ⟨V', h, v, hs, hv⟩ := exists_local_lift T.g c.D (T.X₃.obj.map (homOfLE le_top).op q) s c.mem
  refine ⟨⟨c, V', hs, h, v, hv.trans ?_⟩⟩
  rw [res_res]

/-- The section of `T₂` given by a chart and an element of its group. -/
noncomputable def LiftChart.sec {q : T.X₃.obj.obj (op (⊤ : Opens S))} {s : S} (c : LiftChart T q s)
    (a : c.c.A) : T.X₂.obj.obj (op c.D) :=
  T.f.hom.app (op c.D) (T.X₁.obj.map (homOfLE c.le).op (c.c.σ a)) + c.v

theorem LiftChart.map_sec {q : T.X₃.obj.obj (op (⊤ : Opens S))} {s : S} (c : LiftChart T q s)
    (a : c.c.A) : T.g.hom.app (op c.D) (c.sec a) = T.X₃.obj.map (homOfLE le_top).op q := by
  rw [LiftChart.sec, map_add, c.map_v, ← ConcreteCategory.comp_apply]
  have h := congrArg (fun ψ => ψ.hom.app (op c.D)) T.zero
  have h' := ConcreteCategory.congr_hom h (T.X₁.obj.map (homOfLE c.le).op (c.c.σ a))
  refine (congrArg (· + _) h').trans ?_
  exact zero_add _

/-- The charted family of liftings. -/
noncomputable def liftCharts (hG : IsFiniteLocConst T.X₁) (q : T.X₃.obj.obj (op (⊤ : Opens S))) :
    ChartedFibres.{u, u, u} (LiftGerm T q) where
  ι := S
  D s := ((nonempty_liftChart hT hG q s).some).D
  isOpen_D s := ((nonempty_liftChart hT hG q s).some).D.2
  exists_mem x := ⟨x, ((nonempty_liftChart hT hG q x).some).mem⟩
  A s := ((nonempty_liftChart hT hG q s).some).c.A
  τ s x hx := Equiv.ofBijective
    (fun a => ⟨grm T.X₂ _ x hx (((nonempty_liftChart hT hG q s).some).sec a),
      _, hx, _, ((nonempty_liftChart hT hG q s).some).map_sec a, rfl⟩) (by
    generalize (nonempty_liftChart hT hG q s).some = c at hx ⊢
    constructor
    · intro a b hab
      have h1 : grm T.X₂ c.D x hx (c.sec a) = grm T.X₂ c.D x hx (c.sec b) := congrArg Subtype.val hab
      obtain ⟨N, hxN, i₁, i₂, hN⟩ := TopCat.Presheaf.germ_eq (X := S) T.X₂.obj x hx hx _ _ h1
      have hN' : T.X₂.obj.map (homOfLE i₁.le).op (c.sec a) =
          T.X₂.obj.map (homOfLE i₁.le).op (c.sec b) := hN
      rw [LiftChart.sec, LiftChart.sec, map_add, map_add, add_left_inj, ← res_hom, ← res_hom] at hN'
      have h2 := map_f_injective hT hN'
      rw [res_res, res_res] at h2
      apply (c.c.bijective x (c.le hx)).1
      have h3 := congrArg (grm T.X₁ N x hxN) h2
      rw [grm_res, grm_res] at h3
      exact h3
    · rintro ⟨m, V, hxV, v, hv, rfl⟩
      let W := V ⊓ c.D
      have h1 : T.g.hom.app (op W) (T.X₂.obj.map (homOfLE inf_le_left).op v -
          T.X₂.obj.map (homOfLE inf_le_right).op c.v) = 0 := by
        rw [map_sub, res_hom, res_hom, hv, c.map_v, res_res, res_res, sub_self]
      obtain ⟨w, hw⟩ := exists_section_of_map_eq_zero hT _ h1
      obtain ⟨a, ha⟩ := (c.c.bijective x (c.le hx)).2 (grm T.X₁ W x ⟨hxV, hx⟩ w)
      refine ⟨a, Subtype.ext ?_⟩
      have h2 : grm T.X₁ W x ⟨hxV, hx⟩ (T.X₁.obj.map (homOfLE (inf_le_right.trans c.le)).op (c.c.σ a)) =
          grm T.X₁ W x ⟨hxV, hx⟩ w :=
        (grm_res T.X₁ (inf_le_right.trans c.le) x ⟨hxV, hx⟩ (c.c.σ a)).trans ha
      obtain ⟨N, hxN, i₁, i₂, hN⟩ := TopCat.Presheaf.germ_eq (X := S) T.X₁.obj x _ _ _ _ h2
      have hNW : N ≤ W := i₁.le
      have h3 : T.X₁.obj.map (homOfLE hNW).op
          (T.X₁.obj.map (homOfLE (inf_le_right.trans c.le)).op (c.c.σ a)) =
          T.X₁.obj.map (homOfLE hNW).op w := hN
      have h4 : T.X₂.obj.map (homOfLE (hNW.trans inf_le_right)).op (c.sec a) =
          T.X₂.obj.map (homOfLE (hNW.trans inf_le_left)).op v := by
        rw [LiftChart.sec, map_add, ← res_hom, res_res]
        rw [res_res] at h3
        rw [h3, res_hom, hw, map_sub, res_res, res_res]
        exact sub_add_cancel _ _
      have h5 := congrArg (grm T.X₂ N x hxN) h4
      rw [grm_res, grm_res] at h5
      exact h5)
  isOpen_agree i j a b := by
    convert isOpen_grm_eq T.X₂ (((nonempty_liftChart hT hG q i).some).sec a)
      (((nonempty_liftChart hT hG q j).some).sec b) using 1
    ext x
    constructor
    · rintro ⟨hi, hj, h⟩
      exact ⟨hi, hj, congrArg Subtype.val h⟩
    · rintro ⟨hi, hj, h⟩
      exact ⟨hi, hj, Subtype.ext h⟩

include hT in
/-- A class of degree `1` with coefficients in a locally constant sheaf with finite stalks vanishes on a finite
surjective covering. -/
theorem exists_covering_kill [Injective T.X₂] (hG : IsFiniteLocConst T.X₁)
    (ξ : CategoryTheory.Sheaf.H.{u} T.X₁ 1) :
    ∃ (E : TopCat.{u}) (p : E ⟶ S), IsCoveringMap p ∧ (∀ x, (p ⁻¹' {x}).Finite) ∧
      Function.Surjective p ∧ cohomologyPullback p _ 1 ξ = 0 := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hT ξ (Ext.eq_zero_of_injective _) rfl
  let q := CategoryTheory.Sheaf.H.equiv₀ T.X₃ isTerminalTop y
  let C := liftCharts hT hG q
  let p : TopCat.of C.Total ⟶ S := TopCat.ofHom ⟨C.proj, C.continuous_proj⟩
  have hfin : ∀ i, Finite (C.A i) := fun i =>
    ((nonempty_liftChart hT hG q i).some).c.finite
  refine ⟨TopCat.of C.Total, p, C.isCoveringMap_proj, fun x => C.fibre_finite x, fun x => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := C.exists_mem x
    exact ⟨C.pt i (0 : ((nonempty_liftChart hT hG q i).some).c.A) x hi, rfl⟩
  -- the sheet of a chart
  let W : ∀ (i : C.ι) (a : C.A i), Opens (TopCat.of C.Total) := fun i a =>
    ⟨{e : C.Total | ∃ (x : S) (hx : x ∈ C.D i), x ∈ Set.univ ∧ e = C.pt i a x hx},
      C.isOpen_sheet i a Set.univ isOpen_univ⟩
  have hWle : ∀ i a, W i a ≤ (Opens.map p).obj ((nonempty_liftChart hT hG q i).some).D := by
    rintro i a _ ⟨x, hx, -, rfl⟩
    exact hx
  have hcov : ∀ e : C.Total, ∃ (i : C.ι) (a : C.A i), e ∈ W i a := fun e => by
    obtain ⟨i, hi⟩ := C.exists_mem (C.proj e)
    obtain ⟨a, ha⟩ := C.exists_pt i e hi
    exact ⟨i, a, _, hi, Set.mem_univ _, ha⟩
  have hgerm : ∀ i a (e : C.Total) (he : e ∈ W i a),
      grm T.X₂ _ (p e) (hWle i a he) (((nonempty_liftChart hT hG q i).some).sec a) = e.2.1 := by
    rintro i a _ ⟨x, hx, -, rfl⟩
    rfl
  obtain ⟨t, ht⟩ := TopCat.Sheaf.exists_pullback_section_of_germs p T.X₂ ⊤ (fun e _ => e.2.1) (by
    intro e _
    obtain ⟨i, a, he⟩ := hcov e
    exact ⟨W i a, he, le_top, _, hWle i a, ((nonempty_liftChart hT hG q i).some).sec a,
      fun e' he' => hgerm i a e' he'⟩)
  have hgt : ((sheafPullback p).map T.g).hom.app (op ⊤) t = unitSec p T.X₃ ⊤ q := by
    refine TopCat.Presheaf.section_ext ((sheafPullback p).obj T.X₃) _ _ _ fun e he => ?_
    obtain ⟨i, a, hei⟩ := hcov e
    have h1 : ((sheafPullback p).obj T.X₂).obj.map (homOfLE (le_top : W i a ≤ ⊤)).op t =
        ambSec p T.X₂ (hWle i a) (((nonempty_liftChart hT hG q i).some).sec a) := by
      refine TopCat.Presheaf.section_ext ((sheafPullback p).obj T.X₂) _ _ _ fun e' he' => ?_
      refine (grm_res ((sheafPullback p).obj T.X₂) le_top e' he' t).trans ((ht e' (Opens.mem_top _)).trans ?_)
      rw [ambSec_eq_ambientSection]
      refine Eq.trans ?_ (Stacks.Topology.germ_ambientSection p (C := AddCommGrpCat.{u}) T.X₂
        (hWle i a) e' he' _).symm
      exact congrArg _ (hgerm i a e' he').symm
    have h2 : ((sheafPullback p).obj T.X₃).obj.map (homOfLE (le_top : W i a ≤ ⊤)).op
        (((sheafPullback p).map T.g).hom.app (op ⊤) t) =
        ((sheafPullback p).obj T.X₃).obj.map (homOfLE (le_top : W i a ≤ ⊤)).op (unitSec p T.X₃ ⊤ q) := by
      rw [← res_hom, h1, ambSec_naturality]
      refine (congrArg _ (((nonempty_liftChart hT hG q i).some).map_sec a)).trans ?_
      exact ambSec_map p T.X₃ le_top (hWle i a) (fun _ _ => Opens.mem_top _) q
    have h3 := congrArg (grm ((sheafPullback p).obj T.X₃) (W i a) e hei) h2
    exact (grm_res _ le_top e hei _).symm.trans (h3.trans (grm_res _ le_top e hei _))
  rw [← hy]
  have h4 : cohomologyPullback p T.X₃ 0 y =
      CategoryTheory.Sheaf.H.map ((sheafPullback p).map T.g) 0 (secClass _ t) := by
    apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
    rw [equiv₀_cohomologyPullback]
    have h5 := CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop ((sheafPullback p).map T.g)
      (secClass _ t)
    rw [AddEquiv.apply_symm_apply] at h5
    exact hgt.symm.trans h5
  exact cohomologyPullback_comp_extClass_eq_zero p hT y (secClass _ t) h4

end DegreeOne

end TopCat.SheafH
