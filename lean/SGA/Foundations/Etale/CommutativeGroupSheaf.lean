/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.NonabelianExact
import SGA.Foundations.Etale.TorsorAbelianCohomology
import SGA.Foundations.Etale.TorsorUniverseLift

/-!
# Commutative sheaves of groups as abelian sheaves

Let `G` be a commutative sheaf of groups on a site, written multiplicatively, with values in
`GrpCat.{w}`. We write it as an abelian sheaf `PresheafOfGroups.toAbSheaf`, with values in a larger
universe, so that it has cohomology groups.

* `PresheafOfGroups.h1EquivH`: the classes of torsors under `G` are the elements of `H¹`, with the
  same group law (`h1EquivH_mul`), and functorially (`h1EquivH_map`);
* `PresheafOfGroups.IsShortExact.shortExact`: a short exact sequence of commutative sheaves of groups
  is a short exact sequence of abelian sheaves.
-/

universe w' w t v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace PresheafOfGroups

section Def

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} (hc : IsCommutative G)

/-- The abelian group of sections over `U` of a commutative presheaf of groups. -/
@[instance_reducible]
def commGroupSections (U : Cᵒᵖ) : CommGroup (G.obj U) :=
  { (inferInstance : Group (G.obj U)) with mul_comm := hc U }

/-- A commutative presheaf of groups, as a presheaf of abelian groups in a larger universe. -/
def toAbPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{max w w'} where
  obj U :=
    letI := commGroupSections hc U
    AddCommGrpCat.of (ULift.{w'} (Additive (G.obj U)))
  map {U V} f :=
    letI := commGroupSections hc U
    letI := commGroupSections hc V
    AddCommGrpCat.ofHom
      { toFun x := ULift.up (Additive.ofMul (G.map f x.down.toMul))
        map_zero' := by
          apply ULift.ext
          exact congrArg Additive.ofMul (map_one (G.map f).hom)
        map_add' x y := by
          apply ULift.ext
          exact congrArg Additive.ofMul (map_mul (G.map f).hom x.down.toMul y.down.toMul) }
  map_id U := by
    ext x
    exact congrArg (fun a ↦ a.hom x.down.toMul) (G.map_id U)
  map_comp f g := by
    ext x
    exact congrArg (fun a ↦ a.hom x.down.toMul) (G.map_comp f g)

/-- A section of the group, as a section of the abelian presheaf. -/
def toAb {U : Cᵒᵖ} (g : G.obj U) : (toAbPresheaf.{w'} hc).obj U :=
  ULift.up (Additive.ofMul g)

/-- A section of the abelian presheaf, as a section of the group. -/
def ofAb {U : Cᵒᵖ} (x : (toAbPresheaf.{w'} hc).obj U) : G.obj U :=
  (ULift.down x).toMul

lemma toAb_ofAb {U : Cᵒᵖ} (x : (toAbPresheaf.{w'} hc).obj U) : toAb hc (ofAb hc x) = x := rfl

lemma ofAb_toAb {U : Cᵒᵖ} (g : G.obj U) : ofAb.{w'} hc (toAb hc g) = g := rfl

lemma toAb_mul {U : Cᵒᵖ} (g g' : G.obj U) :
    toAb.{w'} hc (g * g') = toAb hc g + toAb hc g' := rfl

lemma ofAb_add {U : Cᵒᵖ} (x y : (toAbPresheaf.{w'} hc).obj U) :
    ofAb hc (x + y) = ofAb hc x * ofAb hc y := rfl

lemma toAb_one {U : Cᵒᵖ} : toAb.{w'} hc (1 : G.obj U) = 0 := rfl

lemma toAbPresheaf_map {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) :
    (toAbPresheaf.{w'} hc).map f (toAb hc g) = toAb hc (G.map f g) := rfl

lemma ofAb_map {U V : Cᵒᵖ} (f : U ⟶ V) (x : (toAbPresheaf.{w'} hc).obj U) :
    ofAb hc ((toAbPresheaf.{w'} hc).map f x) = G.map f (ofAb hc x) := rfl

variable (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))

/-- A commutative sheaf of groups, as an abelian sheaf in a larger universe. -/
def toAbSheaf : Sheaf J AddCommGrpCat.{max w w'} where
  obj := toAbPresheaf.{w'} hc
  property := by
    refine Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{max w w'}) ?_
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_of_nat_equiv
      (P₁ := G ⋙ CategoryTheory.forget GrpCat)
      (P₂ := toAbPresheaf.{w'} hc ⋙ CategoryTheory.forget AddCommGrpCat)
      (fun _ ↦ ⟨fun g ↦ toAb hc g, fun x ↦ ofAb hc x, fun _ ↦ rfl, fun _ ↦ rfl⟩)
      (fun _ _ _ _ ↦ rfl) hG

/-- The groups of sections of `G` and of the abelian sheaf are the same. -/
def univIsoToAbSheaf : UnivIso G (toAbSheaf.{w'} hc hG).toGrpPresheaf where
  equiv _ :=
    { toFun g := Multiplicative.ofAdd (toAb.{w'} hc g)
      invFun x := ofAb.{w'} hc (Multiplicative.toAdd x)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  map_equiv _ _ := rfl

/-- `H⁰` of the abelian sheaf is the group of sections of `G` over a terminal object. -/
noncomputable def hZeroAddEquiv [HasSheafify J AddCommGrpCat.{max w w'}]
    [HasExt.{t} (Sheaf J AddCommGrpCat.{max w w'})] {X : C} (hX : IsTerminal X) :
    Sheaf.H.{t} (toAbSheaf.{w'} hc hG) 0 ≃+ Additive (G.obj (op X)) :=
  (Sheaf.H.equiv₀ (toAbSheaf.{w'} hc hG) hX).trans
    { toFun x := Additive.ofMul (ofAb hc x)
      invFun g := toAb hc g.toMul
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }

variable [HasSheafify J AddCommGrpCat.{max w w'}] [HasExt.{t} (Sheaf J AddCommGrpCat.{max w w'})]

/-- The classes of torsors under a commutative sheaf of groups are the elements of `H¹`. -/
noncomputable def h1EquivH : H1 J G ≃ Sheaf.H.{t} (toAbSheaf.{w'} hc hG) 1 :=
  (H1.congrUniv (univIsoToAbSheaf.{w'} hc hG)).trans (toAbSheaf.{w'} hc hG).h1EquivH

lemma h1EquivH_trivialClass :
    h1EquivH.{w', w, t} hc hG (H1.trivialClass J G hG) = 0 := by
  rw [h1EquivH, Equiv.trans_apply, H1.congrUniv_trivialClass _ hG
    (toAbSheaf.{w'} hc hG).isSheaf_toGrpPresheaf, Sheaf.h1EquivH_trivialClass]

/-- The class of the contracted product of two torsors is the sum of their classes. -/
lemma h1EquivH_mul (a b : H1 J G) :
    h1EquivH.{w', w, t} hc hG (H1.mul hc hG a b) = h1EquivH hc hG a + h1EquivH hc hG b := by
  rw [h1EquivH, Equiv.trans_apply, H1.congrUniv_mul _ hc
    (toAbSheaf.{w'} hc hG).isCommutative_toGrpPresheaf hG
    (toAbSheaf.{w'} hc hG).isSheaf_toGrpPresheaf, Sheaf.h1EquivH_mul]
  rfl

end Def

section Map

variable {G H : Cᵒᵖ ⥤ GrpCat.{w}} (hcG : IsCommutative G) (hcH : IsCommutative H)
  (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))
  (hH : Presieve.IsSheaf J (H ⋙ CategoryTheory.forget GrpCat)) (φ : G ⟶ H)

/-- The morphism of abelian sheaves given by a morphism of commutative sheaves of groups. -/
def toAbSheafMap : toAbSheaf.{w'} hcG hG ⟶ toAbSheaf.{w'} hcH hH where
  hom :=
    { app U := ConcreteCategory.ofHom (X := (toAbPresheaf.{w'} hcG).obj U)
        (Y := (toAbPresheaf.{w'} hcH).obj U)
        { toFun x := toAb hcH (φ.app U (ofAb hcG x))
          map_zero' := congrArg (toAb hcH) (map_one (φ.app U).hom)
          map_add' x y := congrArg (toAb hcH) (map_mul (φ.app U).hom (ofAb hcG x) (ofAb hcG y)) }
      naturality U V f := by
        ext x
        exact congrArg (toAb.{w'} hcH) (NatTrans.naturality_apply φ f (ofAb hcG x)) }

lemma toAbSheafMap_app {U : Cᵒᵖ} (g : G.obj U) :
    (toAbSheafMap.{w'} hcG hcH hG hH φ).hom.app U (toAb hcG g) = toAb hcH (φ.app U g) := rfl

variable [HasSheafify J AddCommGrpCat.{max w w'}] [HasExt.{t} (Sheaf J AddCommGrpCat.{max w w'})]

/-- `H⁰` is functorial. -/
lemma hZeroAddEquiv_map {X : C} (hX : IsTerminal X) (x : Sheaf.H.{t} (toAbSheaf.{w'} hcG hG) 0) :
    hZeroAddEquiv hcH hH hX (Sheaf.H.map (toAbSheafMap.{w'} hcG hcH hG hH φ) 0 x) =
      Additive.ofMul (φ.app (op X) (hZeroAddEquiv hcG hG hX x).toMul) := by
  have := Sheaf.H.equiv₀_naturality hX (toAbSheafMap.{w'} hcG hcH hG hH φ) x
  exact congrArg (fun y : (toAbPresheaf.{w'} hcH).obj (op X) ↦ Additive.ofMul (ofAb hcH y))
    this.symm

/-- The identification of classes of torsors with the elements of `H¹` is functorial. -/
lemma h1EquivH_map (c : H1 J G) :
    h1EquivH hcH hH (H1.map φ hH c) =
      Sheaf.H.map (toAbSheafMap.{w'} hcG hcH hG hH φ) 1 (h1EquivH.{w', w, t} hcG hG c) := by
  let ψ : (toAbSheaf.{w'} hcG hG).toGrpPresheaf ⟶ (toAbSheaf.{w'} hcH hH).toGrpPresheaf :=
    Functor.whiskerRight (toAbSheafMap.{w'} hcG hcH hG hH φ).hom
      (AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat)
  have hψ (U : Cᵒᵖ) (g : G.obj U) : (univIsoToAbSheaf.{w'} hcH hH).equiv U (φ.app U g) =
      ψ.app U ((univIsoToAbSheaf.{w'} hcG hG).equiv U g) := rfl
  rw [h1EquivH, Equiv.trans_apply, H1.congrUniv_map (univIsoToAbSheaf.{w'} hcG hG)
    (univIsoToAbSheaf.{w'} hcH hH) hψ hH (toAbSheaf.{w'} hcH hH).isSheaf_toGrpPresheaf]
  rw [h1EquivH, Equiv.trans_apply]
  obtain ⟨P, hP⟩ := H1.mk_surjective (H1.congrUniv (univIsoToAbSheaf.{w'} hcG hG) c)
  rw [← hP, H1.map_class]
  let a := Torsor.toChangeGroup ψ (toAbSheaf.{w'} hcH hH).isSheaf_toGrpPresheaf P
  exact (Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1_naturality
    (toAbSheafMap.{w'} hcG hcH hG hH φ) P.toAbelianTorsor
    (P.changeGroup ψ (toAbSheaf.{w'} hcH hH).isSheaf_toGrpPresheaf).toAbelianTorsor a.hom
    (fun U h s ↦ a.map_smul U h s)).symm

end Map

section Exact

variable {G' G G'' : Cᵒᵖ ⥤ GrpCat.{w}} {i : G' ⟶ G} {p : G ⟶ G''}
  (hc' : IsCommutative G') (hc : IsCommutative G) (hc'' : IsCommutative G'')
  (hG' : Presieve.IsSheaf J (G' ⋙ CategoryTheory.forget GrpCat))
  (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))
  (hG'' : Presieve.IsSheaf J (G'' ⋙ CategoryTheory.forget GrpCat))

/-- The sequence of abelian sheaves given by a sequence of commutative sheaves of groups. -/
abbrev toShortComplex (h : IsShortExact J i p) :
    ShortComplex (Sheaf J AddCommGrpCat.{max w w'}) where
  X₁ := toAbSheaf.{w'} hc' hG'
  X₂ := toAbSheaf.{w'} hc hG
  X₃ := toAbSheaf.{w'} hc'' hG''
  f := toAbSheafMap.{w'} hc' hc hG' hG i
  g := toAbSheafMap.{w'} hc hc'' hG hG'' p
  zero := by
    apply Sheaf.hom_ext
    ext U x
    exact congrArg (toAb hc'') ((h.exact U _).2 ⟨ofAb hc' x, rfl⟩)

variable [HasSheafify J AddCommGrpCat.{max w w'}]

/-- A short exact sequence of commutative sheaves of groups is a short exact sequence of abelian
sheaves. -/
theorem IsShortExact.shortExact (h : IsShortExact J i p) :
    (toShortComplex.{w'} hc' hc hc'' hG' hG hG'' h).ShortExact := by
  set T := toShortComplex.{w'} hc' hc hc'' hG' hG hG'' h
  have hinj (U : Cᵒᵖ) : Function.Injective (T.f.hom.app U) := fun x y hxy ↦
    congrArg (toAb hc') (h.injective U (congrArg (ofAb hc) hxy) :
      ofAb hc' x = ofAb hc' y)
  have hmono : Mono T.f := by
    refine ⟨fun {A} a b hab ↦ ?_⟩
    apply Sheaf.hom_ext
    ext U x
    apply hinj U
    exact congrArg (fun c : A ⟶ T.X₂ ↦ c.hom.app U x) hab
  have hepi : Epi T.g := by
    have : Sheaf.IsLocallySurjective T.g := by
      refine ⟨fun {U} c ↦ ?_⟩
      obtain ⟨R, hR, hR'⟩ := h.locallySurjective U (ofAb hc'' c)
      refine J.superset_covering ?_ hR
      intro V f hf
      obtain ⟨g, hg⟩ := hR' f hf
      exact ⟨toAb hc g, congrArg (toAb hc'') hg⟩
    infer_instance
  -- the first map is a kernel of the second one
  have hlift {A : Sheaf J AddCommGrpCat.{max w w'}} (k : A ⟶ T.X₂) (hk : k ≫ T.g = 0) (U : Cᵒᵖ)
      (x : A.obj.obj U) : ∃ y : T.X₁.obj.obj U, T.f.hom.app U y = k.hom.app U x := by
    have h0 : T.g.hom.app U (k.hom.app U x) = 0 := congrArg (fun c : A ⟶ T.X₃ ↦ c.hom.app U x) hk
    obtain ⟨g', hg'⟩ := (h.exact U (ofAb hc (k.hom.app U x))).1 (congrArg (ofAb hc'') h0)
    exact ⟨toAb hc' g', congrArg (toAb hc) hg'⟩
  choose l hl using @hlift
  have hker : IsLimit (KernelFork.ofι T.f T.zero) := by
    refine KernelFork.IsLimit.ofι' T.f T.zero fun {A} k hk ↦ ⟨⟨{
      app U := ConcreteCategory.ofHom (X := A.obj.obj U) (Y := T.X₁.obj.obj U)
        { toFun x := l k hk U x
          map_zero' := hinj U (by rw [hl, map_zero, map_zero])
          map_add' x y := hinj U (by rw [hl, map_add, map_add, hl, hl]) }
      naturality U V f := by
        ext x
        apply hinj V
        change T.f.hom.app V (l k hk V (A.obj.map f x)) =
          T.f.hom.app V (T.X₁.obj.map f (l k hk U x))
        rw [hl, NatTrans.naturality_apply k.hom f x, NatTrans.naturality_apply T.f.hom f, hl] }⟩, ?_⟩
    apply Sheaf.hom_ext
    ext U x
    exact hl k hk U x
  exact { exact := ShortComplex.exact_of_f_is_kernel T hker }

end Exact

end PresheafOfGroups

end CategoryTheory
