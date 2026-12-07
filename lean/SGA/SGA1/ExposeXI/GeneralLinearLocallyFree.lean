/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFreeAssociated
import SGA.SGA1.ExposeXI.PicardComparison

/-!
# SGA 1, Exposé XI.5.3: `H¹(S, GL(n)_S)` and locally free Modules of rank `n`

After XI.5.3, SGA says: "In particular, `H¹(S, GL(n)_S)` is identified with the set of classes,
up to isomorphism, of locally free Modules of rank `n` over `S`", through
`H¹(S, GL(n)_S) ≅ H¹(S, GL(n, 𝒪_S))` (`h1GLnEquivZariski`) and the classical dictionary between
torsors under the sheaf `GL(n, 𝒪_S)` on the topological space `S` and locally free Modules.

We prove this dictionary:

* `coordIso`: a Module `M` with a morphism of torsors `P ⟶ Isom(M, 𝒪ⁿ)` is isomorphic to the
  Module `assocModule P` associated with `P`; in particular `M ≅ assocModule (frameTorsor M)`;
* `frameTorsorHom`: isomorphic locally free Modules have isomorphic torsors of frames;
* `zariskiGLnIso`: the Zariski sheaf of sections of `GL_{n,S}` is `U ↦ GL_n(Γ(S, U))`;
* `h1GLnOpensEquivLocallyFree`, `zariskiH1GLnEquivLocallyFree`, `h1GLnEquivLocallyFree`: the
  bijections of `H¹(S_Zar, GL_n(𝒪_S))` and of `H¹(S, GL_{n,S})` (fpqc torsors) with the set
  `LocallyFreeClasses S n` of isomorphism classes of locally free Modules of rank `n`; the class
  of a torsor `P` is sent to the class of `assocModule P`, and the class of `M` comes from the
  class of the torsor of frames `Isom(M, 𝒪ⁿ)`.

Local freeness of rank `n` is `IsLocallyFreeOfRank`, defined with local frames; it is shown to be
`IsFiniteLocallyFreeOfRank` (Stacks Project, Tag 01C6) in `GeneralLinearLocallyFreeStacks`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Matrix

namespace SGA.SGA1.ExposeXI

variable {S : Scheme.{u}} {n : ℕ}

section Coordinates

variable {M : S.Modules} {U : S.Opens} {s : Fin n → Γ(M, U)}

/-- The isomorphism `Γ(S, U)ⁿ ≅ Γ(M, U)` defined by a frame over `U`. -/
noncomputable def IsFrame.equiv (hs : IsFrame M s) : (Fin n → Γ(S, U)) ≃ₗ[Γ(S, U)] Γ(M, U) :=
  LinearEquiv.ofBijective (Fintype.linearCombination Γ(S, U) s) hs.bijective

/-- The coordinates of a section in a frame. -/
noncomputable def IsFrame.coord (hs : IsFrame M s) (m : Γ(M, U)) : Fin n → Γ(S, U) :=
  hs.equiv.symm m

lemma IsFrame.linearCombination_coord (hs : IsFrame M s) (m : Γ(M, U)) :
    Fintype.linearCombination Γ(S, U) s (hs.coord m) = m :=
  hs.equiv.apply_symm_apply m

lemma IsFrame.coord_eq (hs : IsFrame M s) {m : Γ(M, U)} {c : Fin n → Γ(S, U)}
    (h : Fintype.linearCombination Γ(S, U) s c = m) : hs.coord m = c := by
  rw [← h]
  exact hs.equiv.symm_apply_apply c

lemma IsFrame.coord_add (hs : IsFrame M s) (m m' : Γ(M, U)) :
    hs.coord (m + m') = hs.coord m + hs.coord m' :=
  map_add hs.equiv.symm m m'

lemma IsFrame.coord_smul (hs : IsFrame M s) (a : Γ(S, U)) (m : Γ(M, U)) :
    hs.coord (a • m) = a • hs.coord m :=
  map_smul hs.equiv.symm a m

lemma IsFrame.coord_congr {s' : Fin n → Γ(M, U)} (hs : IsFrame M s) (hs' : IsFrame M s')
    (h : s = s') (m : Γ(M, U)) : hs.coord m = hs'.coord m := by
  subst h
  rfl

lemma IsFrame.coord_res (hs : IsFrame M s) {V : S.Opens} (h : V ≤ U) (m : Γ(M, U)) :
    (hs.res h).coord (resM M h m) = fun i ↦ resO h (hs.coord m i) :=
  (hs.res h).coord_eq (by rw [← resM_linearCombination, hs.linearCombination_coord])

lemma IsFrame.coord_mulMatrix (hs : IsFrame M s) (g : GL (Fin n) Γ(S, U)) (m : Γ(M, U)) :
    (hs.mulMatrix g⁻¹).coord m = (g : Matrix (Fin n) (Fin n) Γ(S, U)) *ᵥ hs.coord m :=
  (hs.mulMatrix g⁻¹).coord_eq (by
    rw [linearCombination_tupleMul, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec, hs.linearCombination_coord])

end Coordinates

section CoordIso

variable {M : S.Modules} {P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n)}
  {hM : IsLocallyFreeOfRank M n} (φ : P ⟶ frameTorsor hM)

/-- The frame of `M` attached to a section of `P` by a morphism from `P` to the torsor of frames
of `M`. -/
noncomputable abbrev frameOf {V : S.Opens} (p : P.obj.obj (op V)) :
    {s : Fin n → Γ(M, V) // IsFrame M s} :=
  φ.hom.app (op V) p

lemma frameOf_resP {V W : S.Opens} (h : W ≤ V) (p : P.obj.obj (op V)) :
    (frameOf φ (resP P h p)).1 = fun i ↦ resM M h ((frameOf φ p).1 i) :=
  congrArg Subtype.val (NatTrans.naturality_apply φ.hom (homOfLE h).op p)

lemma frameOf_smul {V : S.Opens} (g : (GLnOpens S n).obj (op V)) (p : P.obj.obj (op V)) :
    (frameOf φ (g • p)).1 = tupleMul (frameOf φ p).1
      (((glOpensVal g)⁻¹ : GL (Fin n) Γ(S, V)) : Matrix (Fin n) (Fin n) Γ(S, V)) :=
  congrArg Subtype.val (φ.map_smul (op V) g p)

/-- The section of `assocModule P` defined by a section `m` of `M`: it sends a section `p` of `P`
to the coordinates of `m` in the frame attached to `p`. -/
noncomputable def coordSection {U : S.Opens} (m : Γ(M, U)) : Γ(assocModule P, U) :=
  assocMk (fun V hV p ↦ (frameOf φ p).2.coord (resM M hV m))
    (fun V W hV hW p i ↦ by
      refine (congrFun (IsFrame.coord_congr _ ((frameOf φ p).2.res hW) (frameOf_resP φ hW p) _)
        i).trans ?_
      rw [← resM_resM M hV hW m, IsFrame.coord_res])
    (fun V hV g p ↦ by
      refine (IsFrame.coord_congr _ ((frameOf φ p).2.mulMatrix (glOpensVal g)⁻¹)
        (frameOf_smul φ g p) _).trans ?_
      rw [IsFrame.coord_mulMatrix])

lemma assocEv_coordSection {U : S.Opens} (m : Γ(M, U)) (V : S.Opens) (hV : V ≤ U)
    (p : P.obj.obj (op V)) :
    assocEv (coordSection φ m) V hV p = (frameOf φ p).2.coord (resM M hV m) :=
  rfl

lemma coordSection_add {U : S.Opens} (m m' : Γ(M, U)) :
    coordSection φ (m + m') = coordSection φ m + coordSection φ m' :=
  assocEv_ext fun V hV p ↦ by
    rw [assocEv_add, assocEv_coordSection, assocEv_coordSection, assocEv_coordSection, map_add,
      IsFrame.coord_add]

lemma coordSection_smul {U : S.Opens} (a : Γ(S, U)) (m : Γ(M, U)) :
    coordSection φ (a • m) = a • coordSection φ m :=
  assocEv_ext fun V hV p ↦ by
    rw [assocEv_smul, assocEv_coordSection, assocEv_coordSection, resM_smul, IsFrame.coord_smul]

lemma coordSection_resM {U U' : S.Opens} (h : U' ≤ U) (m : Γ(M, U)) :
    coordSection φ (resM M h m) = resM (assocModule P) h (coordSection φ m) :=
  assocEv_ext fun V hV p ↦ by
    rw [assocEv_resM, assocEv_coordSection, assocEv_coordSection, resM_resM]

/-- The section of `M` over `T` with coordinates `κ(p)` in the frame attached to `p`. -/
noncomputable def ofCoord {U : S.Opens} (κ : Γ(assocModule P, U)) (T : S.Opens) (hT : T ≤ U)
    (p : P.obj.obj (op T)) : Γ(M, T) :=
  Fintype.linearCombination Γ(S, T) (frameOf φ p).1 (assocEv κ T hT p)

lemma ofCoord_smul {U : S.Opens} (κ : Γ(assocModule P, U)) (T : S.Opens) (hT : T ≤ U)
    (g : (GLnOpens S n).obj (op T)) (p : P.obj.obj (op T)) :
    ofCoord φ κ T hT (g • p) = ofCoord φ κ T hT p := by
  rw [ofCoord, frameOf_smul, assocEv_torsor_smul, linearCombination_tupleMul,
    Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rfl

lemma ofCoord_eq {U : S.Opens} (κ : Γ(assocModule P, U)) (T : S.Opens) (hT : T ≤ U)
    (p q : P.obj.obj (op T)) : ofCoord φ κ T hT q = ofCoord φ κ T hT p := by
  rw [← P.diff_smul p q, ofCoord_smul]

lemma resM_ofCoord {U : S.Opens} (κ : Γ(assocModule P, U)) (T T' : S.Opens) (hT : T ≤ U)
    (h : T' ≤ T) (p : P.obj.obj (op T)) :
    resM M h (ofCoord φ κ T hT p) = ofCoord φ κ T' (h.trans hT) (resP P h p) := by
  rw [ofCoord, ofCoord, resM_linearCombination, frameOf_resP]
  congr 1
  funext i
  exact (assocEv_resP κ T T' hT h p i).symm

lemma ofCoord_coordSection {U : S.Opens} (m : Γ(M, U)) (T : S.Opens) (hT : T ≤ U)
    (p : P.obj.obj (op T)) : ofCoord φ (coordSection φ m) T hT p = resM M hT m :=
  (frameOf φ p).2.linearCombination_coord _

lemma bijective_coordSection (U : S.Opens) :
    Function.Bijective (coordSection φ : Γ(M, U) → Γ(assocModule P, U)) := by
  have hcov : ∀ x ∈ U, ∃ (V : S.Opens) (_ : V ≤ U), x ∈ V ∧ Nonempty (P.obj.obj (op V)) := by
    intro x hx
    obtain ⟨R, hR, hne⟩ := P.locallyNonempty U
    obtain ⟨V, f, hf, hxV⟩ := hR x hx
    exact ⟨V, leOfHom f, hxV, hne f hf⟩
  choose V hV hxV hne using hcov
  constructor
  · intro m m' h
    refine resM_ext M fun x hx ↦ ⟨V x hx, hV x hx, hxV x hx, ?_⟩
    obtain ⟨p⟩ := hne x hx
    rw [← ofCoord_coordSection φ m _ (hV x hx) p, ← ofCoord_coordSection φ m' _ (hV x hx) p, h]
  · intro κ
    have p : ∀ x : U, P.obj.obj (op (V x.1 x.2)) := fun x ↦ (hne x.1 x.2).some
    obtain ⟨m, hm⟩ := exists_resM_eq M (fun x : U ↦ V x.1 x.2) (fun x ↦ hV x.1 x.2)
      (fun x hx ↦ ⟨⟨x, hx⟩, hxV x hx⟩) (fun x ↦ ofCoord φ κ _ (hV x.1 x.2) (p x)) (fun x y ↦ by
        rw [resM_ofCoord, resM_ofCoord]
        exact ofCoord_eq φ κ _ _ _ _)
    refine ⟨m, assocEv_ext fun T hT q ↦ ?_⟩
    rw [assocEv_coordSection]
    refine IsFrame.coord_eq _ (resM_ext M fun x hx ↦
      ⟨T ⊓ V x (hT hx), inf_le_left, ⟨hx, hxV x (hT hx)⟩, ?_⟩)
    have h1 := resM_ofCoord φ κ T (T ⊓ V x (hT hx)) hT inf_le_left q
    have h2 := resM_ofCoord φ κ (V x (hT hx)) (T ⊓ V x (hT hx)) (hV x (hT hx)) inf_le_right
      (p ⟨x, hT hx⟩)
    have h3 := congrArg (resM M (inf_le_right : T ⊓ V x (hT hx) ≤ V x (hT hx))) (hm ⟨x, hT hx⟩)
    rw [resM_resM] at h3
    rw [resM_resM]
    exact h1.trans ((ofCoord_eq φ κ _ _ _ _).trans (h2.symm.trans h3.symm))

/-- XI.5.3: the morphism from a Module `M` to the Module associated with a torsor `P` defined by
a morphism of torsors from `P` to the torsor of frames of `M`. -/
noncomputable def coordHom : M ⟶ assocModule P :=
  ⟨PresheafOfModules.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun m : Γ(M, X.unop) ↦ coordSection φ m) (coordSection_add φ))
      naturality := fun X Y f ↦ by
        ext m
        exact coordSection_resM φ (leOfHom f.unop) m }
    (fun X r m ↦ coordSection_smul φ (U := X.unop) r m)⟩

instance : IsIso (coordHom φ) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_coordSection φ U)

/-- XI.5.3: a Module `M` is isomorphic to the Module associated with any torsor `P` under
`GL_n(𝒪_S)` isomorphic to the torsor of frames of `M`. -/
noncomputable def coordIso : M ≅ assocModule P :=
  asIso (coordHom φ)

end CoordIso

section Iso

variable {M M' : S.Modules}

lemma app_resM (f : M ⟶ M') {U V : S.Opens} (h : V ≤ U) (m : Γ(M, U)) :
    f.app V (resM M h m) = resM M' h (f.app U m) :=
  NatTrans.naturality_apply f.mapPresheaf (homOfLE h).op m

variable (e : M ≅ M')

/-- An isomorphism of Modules carries frames to frames. -/
lemma IsFrame.map_iso {U : S.Opens} {s : Fin n → Γ(M, U)} (hs : IsFrame M s) :
    IsFrame M' fun i ↦ e.hom.app U (s i) := fun V h ↦ by
  have h1 : (Fintype.linearCombination Γ(S, V) (fun i ↦ resM M' h (e.hom.app U (s i))) :
      (Fin n → Γ(S, V)) → Γ(M', V)) =
      e.hom.app V ∘ Fintype.linearCombination Γ(S, V) (fun i ↦ resM M h (s i)) := by
    funext c
    simp only [Function.comp_apply, Fintype.linearCombination_apply, map_sum,
      Scheme.Modules.Hom.app_smul, app_resM]
  rw [h1]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app V)).comp (hs V h)

include e in
/-- XI.5.3: a Module isomorphic to a locally free Module of rank `n` is locally free of rank
`n`. -/
lemma IsLocallyFreeOfRank.of_iso (hM : IsLocallyFreeOfRank M n) : IsLocallyFreeOfRank M' n :=
  fun x ↦ by
    obtain ⟨U, hx, s, hs⟩ := hM x
    exact ⟨U, hx, _, hs.map_iso e⟩

/-- XI.5.3: an isomorphism of locally free Modules of rank `n` induces a morphism (hence an
isomorphism) of their torsors of frames. -/
noncomputable def frameTorsorHom (hM : IsLocallyFreeOfRank M n) (hM' : IsLocallyFreeOfRank M' n) :
    frameTorsor hM ⟶ frameTorsor hM' where
  hom :=
    { app U := ↾fun s ↦ ⟨fun i ↦ e.hom.app U.unop (s.1 i), s.2.map_iso e⟩
      naturality U V f := by
        ext s
        apply Subtype.ext
        funext i
        exact app_resM e.hom (leOfHom f.unop) (s.1 i) }
  map_smul U g s := Subtype.ext (funext fun i ↦ by
    change e.hom.app U.unop (tupleMul s.1 _ i) =
      tupleMul (fun j ↦ e.hom.app U.unop (s.1 j)) _ i
    simp only [tupleMul, map_sum, Scheme.Modules.Hom.app_smul])

end Iso

section Zariski

variable (S n)

/-- XI.5.3: the Zariski sheaf of sections of `GL_{n,S}` is the sheaf `GL_n(𝒪_S)`,
`U ↦ GL_n(Γ(S, U))`. -/
noncomputable def zariskiGLnIso : zariskiSheaf (GLn S n) ≅ GLnOpens S n :=
  NatIso.ofComponents (fun U ↦ MulEquiv.toGrpIso
      (Units.mapEquiv (RingEquiv.mapMatrix
        U.unop.topIso.commRingCatIsoToRingEquiv).toMulEquiv))
    fun {U V} f ↦ by
      ext x
      apply Units.ext
      ext i j
      change V.unop.topIso.hom ((S.homOfLE (leOfHom f.unop)).appTop (x.1 i j)) =
        S.presheaf.map f (U.unop.topIso.hom (x.1 i j))
      exact ConcreteCategory.congr_hom (homOfLE_appTop_topIso (leOfHom f.unop))
        (show Γ(U.unop.toScheme, ⊤) from x.1 i j)

lemma isSheaf_GLnOpens :
    Presieve.IsSheaf (Opens.grothendieckTopology S)
      (GLnOpens S n ⋙ CategoryTheory.forget GrpCat) :=
  Presieve.isSheaf_iso _ (Functor.isoWhiskerRight (zariskiGLnIso S n) _)
    (isSheaf_zariskiSheaf (isSheaf_GLn S n))

/-- XI.5.3: `H¹(S_Zar, 𝒪_S(GL_n)) ≅ H¹(S_Zar, GL_n(𝒪_S))`, induced by `zariskiGLnIso`. -/
noncomputable def zariskiH1GLnEquiv :
    H1 (Opens.grothendieckTopology S) (zariskiSheaf (GLn S n)) ≃
      H1 (Opens.grothendieckTopology S) (GLnOpens S n) where
  toFun := H1.map (zariskiGLnIso S n).hom (isSheaf_GLnOpens S n)
  invFun := H1.map (zariskiGLnIso S n).inv (isSheaf_zariskiSheaf (isSheaf_GLn S n))
  left_inv c := by
    rw [H1.map_map, Iso.hom_inv_id, H1.map_id]
  right_inv c := by
    rw [H1.map_map, Iso.inv_hom_id, H1.map_id]

end Zariski

section Classes

variable (S n)

/-- Isomorphism of locally free Modules of rank `n`. -/
def locallyFreeSetoid : Setoid {M : S.Modules // IsLocallyFreeOfRank M n} where
  r M M' := Nonempty (M.1 ≅ M'.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩

/-- XI.5.3: the set of classes, up to isomorphism, of locally free Modules of rank `n` over
`S`. -/
def LocallyFreeClasses : Type (u + 1) := Quotient (locallyFreeSetoid S n)

variable {S n} in
/-- The class of a locally free Module of rank `n`. -/
def LocallyFreeClasses.mk (M : S.Modules) (hM : IsLocallyFreeOfRank M n) :
    LocallyFreeClasses S n :=
  Quotient.mk (locallyFreeSetoid S n) ⟨M, hM⟩

variable {S n} in
lemma LocallyFreeClasses.mk_eq_mk_iff {M M' : S.Modules} {hM : IsLocallyFreeOfRank M n}
    {hM' : IsLocallyFreeOfRank M' n} :
    LocallyFreeClasses.mk M hM = LocallyFreeClasses.mk M' hM' ↔ Nonempty (M ≅ M') :=
  Quotient.eq (r := locallyFreeSetoid S n)

variable {S n} in
lemma LocallyFreeClasses.mk_surjective (c : LocallyFreeClasses S n) :
    ∃ (M : S.Modules) (hM : IsLocallyFreeOfRank M n), LocallyFreeClasses.mk M hM = c := by
  obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep c
  exact ⟨M, hM, rfl⟩

/-- XI.5.3: `H¹(S, GL(n, 𝒪_S))`, the set of classes of torsors on the topological space `S`
under the sheaf of groups `GL_n(𝒪_S)`, is in bijection with the set of classes, up to
isomorphism, of locally free Modules of rank `n` over `S`. The class of a torsor `P` is sent to
the class of the associated Module `assocModule P`; the inverse sends the class of `M` to the
class of its torsor of frames `frameTorsor`, i.e. of `Isom(M, 𝒪_Sⁿ)`. -/
noncomputable def h1GLnOpensEquivLocallyFree :
    H1 (Opens.grothendieckTopology S) (GLnOpens S n) ≃ LocallyFreeClasses S n where
  toFun := Quotient.lift
    (fun P ↦ LocallyFreeClasses.mk (assocModule P) (isLocallyFreeOfRank_assocModule P))
    fun P P' ⟨ψ⟩ ↦ LocallyFreeClasses.mk_eq_mk_iff.2
      ⟨(coordIso (ψ.hom ≫ toFrameTorsor P')).symm⟩
  invFun := Quotient.lift (fun M ↦ (frameTorsor M.2).class)
    fun M M' ⟨e⟩ ↦ (Torsor.class_eq_class_iff _ _).2 ⟨asIso (frameTorsorHom e M.2 M'.2)⟩
  left_inv c := by
    obtain ⟨P, rfl⟩ := H1.mk_surjective c
    exact (Torsor.class_eq_class_iff _ _).2 ⟨(asIso (toFrameTorsor P)).symm⟩
  right_inv c := by
    obtain ⟨M, hM, rfl⟩ := LocallyFreeClasses.mk_surjective c
    exact LocallyFreeClasses.mk_eq_mk_iff.2 ⟨(coordIso (𝟙 (frameTorsor hM))).symm⟩

variable {S n} in
lemma h1GLnOpensEquivLocallyFree_class
    (P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n)) :
    h1GLnOpensEquivLocallyFree S n P.class =
      LocallyFreeClasses.mk (assocModule P) (isLocallyFreeOfRank_assocModule P) :=
  rfl

variable {S n} in
lemma h1GLnOpensEquivLocallyFree_symm_mk (M : S.Modules) (hM : IsLocallyFreeOfRank M n) :
    (h1GLnOpensEquivLocallyFree S n).symm (LocallyFreeClasses.mk M hM) =
      (frameTorsor hM).class :=
  rfl

/-- XI.5.3: `H¹(S_Zar, 𝒪_S(GL_n))`, the Zariski cohomology set of the sheaf of sections of
`GL_{n,S}` (the right-hand side of `h1GLnEquivZariski`), is in bijection with the set of
classes, up to isomorphism, of locally free Modules of rank `n` over `S`. -/
noncomputable def zariskiH1GLnEquivLocallyFree :
    H1 (Opens.grothendieckTopology S) (zariskiSheaf (GLn S n)) ≃ LocallyFreeClasses S n :=
  (zariskiH1GLnEquiv S n).trans (h1GLnOpensEquivLocallyFree S n)

/-- XI.5.3, "in particular, `H¹(S, GL(n)_S)` is identified with the set of classes, up to
isomorphism, of locally free Modules of rank `n` over `S`": the composite of
`H¹(S, GL_{n,S}) ≅ H¹(S_Zar, GL_n(𝒪_S))` (`h1GLnEquivZariski`, from XI.5.1) with
`zariskiH1GLnEquivLocallyFree`. Here `H¹(S, GL_{n,S})` is the set of classes of fpqc torsors
under the sheaf `T ↦ GL_n(Γ(T, 𝒪_T))`, and "locally free of rank `n`" is `IsLocallyFreeOfRank`
(equivalent to `IsFiniteLocallyFreeOfRank`, see `GeneralLinearLocallyFreeStacks`). -/
noncomputable def h1GLnEquivLocallyFree : H1 (fpqc S) (GLn S n) ≃ LocallyFreeClasses S n :=
  (h1GLnEquivZariski S n).trans (zariskiH1GLnEquivLocallyFree S n)

end Classes

end SGA.SGA1.ExposeXI
