/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorProduct

/-!
# Torsors and change of universe

Let `G` and `H` be presheaves of groups on a site, in two universes which may differ, with natural
isomorphisms `e U : G(U) ≃* H(U)`. Then torsors under `G` and torsors under `H` have the same classes
(`H1.congrUniv`). This bijection is compatible with products of classes, if the groups are
commutative (`H1.congrUniv_mul`), and with morphisms of presheaves of groups (`H1.congrUniv_map`).

The main use is `H = G` in a larger universe.
-/

universe w w' v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Natural isomorphisms between two presheaves of groups, in two universes which may differ. -/
structure PresheafOfGroups.UnivIso (G : Cᵒᵖ ⥤ GrpCat.{w}) (H : Cᵒᵖ ⥤ GrpCat.{w'}) where
  /-- The isomorphism on sections. -/
  equiv (U : Cᵒᵖ) : G.obj U ≃* H.obj U
  map_equiv {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) : equiv V (G.map f g) = H.map f (equiv U g)

namespace PresheafOfGroups.UnivIso

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} {H : Cᵒᵖ ⥤ GrpCat.{w'}}

/-- The inverse isomorphisms. -/
def symm (e : UnivIso G H) : UnivIso H G where
  equiv U := (e.equiv U).symm
  map_equiv {U V} f h := by
    rw [MulEquiv.symm_apply_eq, e.map_equiv, MulEquiv.apply_symm_apply]

lemma equiv_symm_apply_map (e : UnivIso G H) {U V : Cᵒᵖ} (f : U ⟶ V) (h : H.obj U) :
    (e.equiv V).symm (H.map f h) = G.map f ((e.equiv U).symm h) :=
  e.symm.map_equiv f h

lemma isCommutative (e : UnivIso G H) (hc : PresheafOfGroups.IsCommutative G) :
    PresheafOfGroups.IsCommutative H := fun U a b ↦ by
  apply (e.equiv U).symm.injective
  rw [map_mul, map_mul, hc]

end PresheafOfGroups.UnivIso

namespace Torsor

variable {G K : Cᵒᵖ ⥤ GrpCat.{w}} {H L : Cᵒᵖ ⥤ GrpCat.{w'}}
  (e : PresheafOfGroups.UnivIso G H) (e' : PresheafOfGroups.UnivIso K L)

/-- The torsor structure under `H` on the sheaf of sets of a torsor under `G`. -/
def isTorsorOfUnivIso (P : Torsor J G) : IsTorsorOf J H P.obj where
  isSheaf := P.isSheaf
  smul U h x := (e.equiv U).symm h • x
  one_smul U x := by rw [map_one, _root_.one_smul]
  mul_smul U h h' x := by rw [map_mul, smul_smul]
  map_smul f h x := by rw [e.equiv_symm_apply_map, P.map_smul']
  existsUnique_smul U x y := by
    obtain ⟨g, hg, hg'⟩ := P.existsUnique_smul' x y
    refine ⟨e.equiv U g, by simpa using hg, fun h hh ↦ ?_⟩
    rw [← hg' _ hh, MulEquiv.apply_symm_apply]
  locallyNonempty := P.locallyNonempty

/-- The torsor under `H` given by a torsor under `G`, for natural isomorphisms `G(U) ≃* H(U)`. -/
noncomputable def transport (P : Torsor J G) : Torsor J H :=
  ofLarge (isTorsorOfUnivIso e P)

/-- The sections of `transport e P` are the sections of `P`. -/
noncomputable def transportEquiv (P : Torsor J G) (U : Cᵒᵖ) :
    P.obj.obj U ≃ (transport e P).obj.obj U :=
  ofLargeEquiv (isTorsorOfUnivIso e P) U

lemma transportEquiv_smul (P : Torsor J G) {U : Cᵒᵖ} (g : G.obj U) (x : P.obj.obj U) :
    transportEquiv e P U (g • x) = e.equiv U g • transportEquiv e P U x := by
  have := ofLargeEquiv_smul (isTorsorOfUnivIso e P) (e.equiv U g) x
  refine Eq.trans ?_ this
  change transportEquiv e P U _ = transportEquiv e P U ((e.equiv U).symm (e.equiv U g) • x)
  rw [MulEquiv.symm_apply_apply]

lemma transportEquiv_symm_smul (P : Torsor J G) {U : Cᵒᵖ} (h : H.obj U)
    (x : (transport e P).obj.obj U) :
    (transportEquiv e P U).symm (h • x) =
      (e.equiv U).symm h • (transportEquiv e P U).symm x := by
  rw [Equiv.symm_apply_eq, transportEquiv_smul, MulEquiv.apply_symm_apply,
    Equiv.apply_symm_apply]

lemma transportEquiv_map (P : Torsor J G) {U V : Cᵒᵖ} (f : U ⟶ V) (x : P.obj.obj U) :
    transportEquiv e P V (P.obj.map f x) = (transport e P).obj.map f (transportEquiv e P U x) :=
  ofLargeEquiv_naturality (isTorsorOfUnivIso e P) f x

lemma transportEquiv_symm_map (P : Torsor J G) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (transport e P).obj.obj U) :
    (transportEquiv e P V).symm ((transport e P).obj.map f x) =
      P.obj.map f ((transportEquiv e P U).symm x) := by
  rw [Equiv.symm_apply_eq, transportEquiv_map, Equiv.apply_symm_apply]

/-- An equivariant map from `P` to a torsor `Q` under `H` identifies `Q` with `transport e P`. -/
noncomputable def homOfEquivariant {P : Torsor J G} {Q : Torsor J H}
    (f : ∀ U, P.obj.obj U → Q.obj.obj U)
    (hf : ∀ {U V : Cᵒᵖ} (a : U ⟶ V) (x : P.obj.obj U),
      f V (P.obj.map a x) = Q.obj.map a (f U x))
    (hs : ∀ (U : Cᵒᵖ) (g : G.obj U) (x : P.obj.obj U), f U (g • x) = e.equiv U g • f U x) :
    transport e P ⟶ Q where
  hom :=
    { app U := ↾fun x ↦ f U ((transportEquiv e P U).symm x)
      naturality U V a := by
        ext x
        change f V ((transportEquiv e P V).symm ((transport e P).obj.map a x)) =
          Q.obj.map a (f U ((transportEquiv e P U).symm x))
        rw [transportEquiv_symm_map, hf] }
  map_smul U h x := by
    change f U ((transportEquiv e P U).symm (h • x)) = h • f U ((transportEquiv e P U).symm x)
    rw [transportEquiv_symm_smul, hs, MulEquiv.apply_symm_apply]

/-- `transport` is functorial for isomorphisms. -/
lemma nonempty_transport_iso {P Q : Torsor J G} (a : P ≅ Q) :
    Nonempty (transport e P ≅ transport e Q) := by
  let φ : transport e P ⟶ transport e Q := homOfEquivariant e
    (fun U x ↦ transportEquiv e Q U (a.hom.hom.app U x))
    (fun {U V} f x ↦ by
      rw [NatTrans.naturality_apply a.hom.hom f x, transportEquiv_map])
    (fun U g x ↦ by rw [hom_map_smul, transportEquiv_smul])
  exact ⟨asIso φ⟩

/-- `transport` along `e` and then along its inverse gives the torsor back. -/
lemma nonempty_transport_symm_transport_iso (P : Torsor J G) :
    Nonempty (transport e.symm (transport e P) ≅ P) := by
  let φ : transport e.symm (transport e P) ⟶ P := homOfEquivariant e.symm
    (fun U x ↦ (transportEquiv e P U).symm x)
    (fun f x ↦ transportEquiv_symm_map e P f x)
    (fun U h x ↦ transportEquiv_symm_smul e P h x)
  exact ⟨asIso φ⟩

/-- An equivariant morphism of torsors gives an equivariant morphism of the torsors
`transport`. -/
noncomputable def HomOver.transport {φ : G ⟶ K} {ψ : H ⟶ L}
    (hφ : ∀ (U : Cᵒᵖ) (g : G.obj U), e'.equiv U (φ.app U g) = ψ.app U (e.equiv U g))
    {P : Torsor J G} {Q : Torsor J K} (a : HomOver φ P Q) :
    HomOver ψ (transport e P) (transport e' Q) where
  hom :=
    { app U := ↾fun x ↦ transportEquiv e' Q U (a.hom.app U ((transportEquiv e P U).symm x))
      naturality U V f := by
        ext x
        change transportEquiv e' Q V (a.hom.app V ((transportEquiv e P V).symm
          ((Torsor.transport e P).obj.map f x))) = (Torsor.transport e' Q).obj.map f
            (transportEquiv e' Q U (a.hom.app U ((transportEquiv e P U).symm x)))
        rw [transportEquiv_symm_map, NatTrans.naturality_apply a.hom f, transportEquiv_map] }
  map_smul U h x := by
    change transportEquiv e' Q U (a.hom.app U ((transportEquiv e P U).symm (h • x))) =
      ψ.app U h • transportEquiv e' Q U (a.hom.app U ((transportEquiv e P U).symm x))
    rw [transportEquiv_symm_smul, a.map_smul, transportEquiv_smul, hφ, MulEquiv.apply_symm_apply]

end Torsor

namespace H1

variable {G K : Cᵒᵖ ⥤ GrpCat.{w}} {H L : Cᵒᵖ ⥤ GrpCat.{w'}}
  (e : PresheafOfGroups.UnivIso G H) (e' : PresheafOfGroups.UnivIso K L)

/-- Torsors under `G` and torsors under `H` have the same classes, for natural isomorphisms
`G(U) ≃* H(U)`. -/
noncomputable def congrUniv : H1 J G ≃ H1 J H where
  toFun := _root_.Quotient.map (Torsor.transport e) fun _ _ ⟨a⟩ ↦
    Torsor.nonempty_transport_iso e a
  invFun := _root_.Quotient.map (Torsor.transport e.symm) fun _ _ ⟨a⟩ ↦
    Torsor.nonempty_transport_iso e.symm a
  left_inv c := by
    obtain ⟨P, rfl⟩ := H1.mk_surjective c
    exact (Torsor.class_eq_class_iff _ _).2 (Torsor.nonempty_transport_symm_transport_iso e P)
  right_inv c := by
    obtain ⟨P, rfl⟩ := H1.mk_surjective c
    exact (Torsor.class_eq_class_iff _ _).2
      (Torsor.nonempty_transport_symm_transport_iso e.symm P)

lemma congrUniv_class (P : Torsor J G) : congrUniv e P.class = (Torsor.transport e P).class :=
  rfl

lemma congrUniv_trivialClass (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))
    (hH : Presieve.IsSheaf J (H ⋙ CategoryTheory.forget GrpCat)) :
    congrUniv e (trivialClass J G hG) = trivialClass J H hH := by
  refine (Torsor.class_eq_class_iff _ _).2 ?_
  let φ : Torsor.transport e (Torsor.trivial J G hG) ⟶ Torsor.trivial J H hH :=
    Torsor.homOfEquivariant e (fun U x ↦ e.equiv U x) (fun f x ↦ e.map_equiv f x)
      (fun U g x ↦ map_mul (e.equiv U) g x)
  exact ⟨asIso φ⟩

/-- The bijection `congrUniv` is compatible with morphisms of presheaves of groups. -/
theorem congrUniv_map {φ : G ⟶ K} {ψ : H ⟶ L}
    (hφ : ∀ (U : Cᵒᵖ) (g : G.obj U), e'.equiv U (φ.app U g) = ψ.app U (e.equiv U g))
    (hK : Presieve.IsSheaf J (K ⋙ CategoryTheory.forget GrpCat))
    (hL : Presieve.IsSheaf J (L ⋙ CategoryTheory.forget GrpCat)) (c : H1 J G) :
    congrUniv e' (map φ hK c) = map ψ hL (congrUniv e c) := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  rw [map_class, congrUniv_class, congrUniv_class, eq_comm, map_class_eq_class_iff]
  exact ⟨(Torsor.toChangeGroup φ hK P).transport e e' hφ⟩

/-- The bijection `congrUniv` is compatible with products of classes. -/
theorem congrUniv_mul (hcG : PresheafOfGroups.IsCommutative G)
    (hcH : PresheafOfGroups.IsCommutative H)
    (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))
    (hH : Presieve.IsSheaf J (H ⋙ CategoryTheory.forget GrpCat)) (a b : H1 J G) :
    congrUniv e (mul hcG hG a b) = mul hcH hH (congrUniv e a) (congrUniv e b) := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective a
  obtain ⟨Q, rfl⟩ := H1.mk_surjective b
  let R : Torsor J G := Torsor.mul hcG hG P Q
  let m : Torsor.HomOver (PresheafOfGroups.mulHom hcG) (P.prod Q) R :=
    Torsor.toChangeGroup (PresheafOfGroups.mulHom hcG) hG (P.prod Q)
  let μ (U : Cᵒᵖ) (x : P.obj.obj U) (y : Q.obj.obj U) : R.obj.obj U :=
    m.hom.app U (show (P.prod Q).obj.obj U from (x, y))
  have hμs (U : Cᵒᵖ) (g g' : G.obj U) (x : P.obj.obj U) (y : Q.obj.obj U) :
      μ U (g • x) (g' • y) = (g * g') • μ U x y :=
    m.map_smul U (show (PresheafOfGroups.prod G G).obj U from (g, g')) (x, y)
  have hμ {U V : Cᵒᵖ} (f : U ⟶ V) (x : P.obj.obj U) (y : Q.obj.obj U) :
      μ V (P.obj.map f x) (Q.obj.map f y) = R.obj.map f (μ U x y) :=
    let z : (P.prod Q).obj.obj U := (x, y)
    (NatTrans.naturality_apply m.hom f z : m.hom.app V ((P.prod Q).obj.map f z) = _)
  let φ : Torsor.HomOver (PresheafOfGroups.mulHom hcH)
      ((Torsor.transport e P).prod (Torsor.transport e Q)) (Torsor.transport e R) :=
    { hom :=
        { app U := ↾fun (x : (Torsor.transport e P).obj.obj U × (Torsor.transport e Q).obj.obj U) ↦
            Torsor.transportEquiv e R U (μ U ((Torsor.transportEquiv e P U).symm x.1)
              ((Torsor.transportEquiv e Q U).symm x.2))
          naturality U V f := by
            ext (x : (Torsor.transport e P).obj.obj U × (Torsor.transport e Q).obj.obj U)
            change Torsor.transportEquiv e R V (μ V
                ((Torsor.transportEquiv e P V).symm ((Torsor.transport e P).obj.map f x.1))
                ((Torsor.transportEquiv e Q V).symm ((Torsor.transport e Q).obj.map f x.2))) =
              (Torsor.transport e R).obj.map f (Torsor.transportEquiv e R U (μ U
                ((Torsor.transportEquiv e P U).symm x.1) ((Torsor.transportEquiv e Q U).symm x.2)))
            rw [Torsor.transportEquiv_symm_map, Torsor.transportEquiv_symm_map, hμ,
              Torsor.transportEquiv_map] }
      map_smul := by
        rintro U ⟨h, h'⟩ ⟨x, y⟩
        change Torsor.transportEquiv e R U (μ U ((Torsor.transportEquiv e P U).symm (h • x))
            ((Torsor.transportEquiv e Q U).symm (h' • y))) =
          (h * h') • Torsor.transportEquiv e R U (μ U ((Torsor.transportEquiv e P U).symm x)
            ((Torsor.transportEquiv e Q U).symm y))
        rw [Torsor.transportEquiv_symm_smul, Torsor.transportEquiv_symm_smul, hμs,
          Torsor.transportEquiv_smul, _root_.map_mul, MulEquiv.apply_symm_apply,
          MulEquiv.apply_symm_apply] }
  change (Torsor.transport e R).class = map (PresheafOfGroups.mulHom hcH) hH
    ((Torsor.transport e P).prod (Torsor.transport e Q)).class
  rw [eq_comm, map_class_eq_class_iff]
  exact ⟨φ⟩

end H1

end CategoryTheory
