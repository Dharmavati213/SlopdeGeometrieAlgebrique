/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import SGA.SGA3.ExposeVIII.DiagonalizableGroups

/-!
# SGA 3, Exposé IX, §1: groups of multiplicative type

Let `G` be a group scheme over `S`.

* 1.1: `IsMultiplicativeType`, `IsQuasiIsotrivial`, `IsIsotrivial`, `IsLocallyIsotrivial`. "Trivial" is
  `ExposeVIII.IsDiagonalizable` and "locally trivial" is `ExposeVIII.IsLocallyDiagonalizable`.
* 1.2: the implications between these notions.
* 1.3: `IsTorus`.
* 1.4: `HasType G s M` ("`G` is of type `M` at `s`"). The type at `s` exists for groups of multiplicative type
  (`exists_hasType`) and is unique (`HasType.unique`).
* 1.4.1: the type is locally constant (`isClopen_hasType`), so `S` is a sum of pieces of constant
  type (`exists_sum_isOfType`), and the type is constant if `S` is connected.
* 1.5 a), c): base change.

1.5 b) (descent) is in `SGA.SGA3.ExposeIX.Descent`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}}

section Split

/-- The group scheme `G` is isomorphic to `D_S(M)`. -/
def IsSplitBy (G : Grp (Over S)) (M : Type u) [CommGroup M] : Prop :=
  Nonempty (G ≅ Grp.mk (diagonalizableGroup S M))

variable {G H : Grp (Over S)} {M N : Type u} [CommGroup M] [CommGroup N]

lemma IsSplitBy.isDiagonalizable (h : IsSplitBy G M) : IsDiagonalizable G := ⟨M, inferInstance, h⟩

lemma isSplitBy_diagonalizableGroup (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    IsSplitBy (Grp.mk (diagonalizableGroup S M)) M := ⟨Iso.refl _⟩

lemma IsSplitBy.of_iso (h : IsSplitBy G M) (e : H ≅ G) : IsSplitBy H M := h.map (e ≪≫ ·)

lemma IsSplitBy.baseChange (h : IsSplitBy G M) {T : Scheme.{u}} (f : T ⟶ S) :
    IsSplitBy ((GroupScheme.baseChange f).obj G) M :=
  h.map fun e ↦ (GroupScheme.baseChange f).mapIso e ≪≫ baseChangeDiagonalizableGroupIso f

lemma isSplitBy_baseChange_comp_iff {T T' : Scheme.{u}} (f : T ⟶ S) (g : T' ⟶ T) :
    IsSplitBy ((GroupScheme.baseChange (g ≫ f)).obj G) M ↔
      IsSplitBy ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)) M :=
  ⟨fun h ↦ h.of_iso (GroupScheme.baseChangeComp f g G).symm,
    fun h ↦ h.of_iso (GroupScheme.baseChangeComp f g G)⟩

/-- If `G_T` is split by `M`, so is the base change of `G` along every morphism that factors through
`T ⟶ S`. -/
lemma IsSplitBy.of_comp {T T' : Scheme.{u}} {f : T ⟶ S}
    (h : IsSplitBy ((GroupScheme.baseChange f).obj G) M) (g : T' ⟶ T) {k : T' ⟶ S} (hk : g ≫ f = k) :
    IsSplitBy ((GroupScheme.baseChange k).obj G) M := by
  subst hk
  exact (isSplitBy_baseChange_comp_iff f g).mpr (h.baseChange g)

/-- If `G_{T'}` is split by `M` and `T' ⟶ S` is equal to `T' ⟶ T ⟶ S`, then `(G_T)_{T'}` is split
by `M`. -/
lemma IsSplitBy.baseChange_of_eq {T T' : Scheme.{u}} {k : T' ⟶ S}
    (h : IsSplitBy ((GroupScheme.baseChange k).obj G) M) {f : T ⟶ S} {g : T' ⟶ T} (hk : g ≫ f = k) :
    IsSplitBy ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)) M := by
  subst hk
  exact (isSplitBy_baseChange_comp_iff f g).mp h

lemma isSplitBy_baseChange_id_iff :
    IsSplitBy ((GroupScheme.baseChange (𝟙 S)).obj G) M ↔ IsSplitBy G M :=
  ⟨fun h ↦ h.of_iso (GroupScheme.baseChangeId G).symm, fun h ↦ h.of_iso (GroupScheme.baseChangeId G)⟩

lemma isDiagonalizable_iff : IsDiagonalizable G ↔ ∃ (M : Type u) (_ : CommGroup M), IsSplitBy G M :=
  Iff.rfl

lemma _root_.SGA.SGA3.ExposeVIII.IsDiagonalizable.of_iso (h : IsDiagonalizable G) (e : H ≅ G) :
    IsDiagonalizable H := by
  obtain ⟨M, _, hM⟩ := h
  exact ⟨M, _, IsSplitBy.of_iso hM e⟩

lemma _root_.SGA.SGA3.ExposeVIII.IsDiagonalizable.baseChange (h : IsDiagonalizable G) {T : Scheme.{u}}
    (f : T ⟶ S) : IsDiagonalizable ((GroupScheme.baseChange f).obj G) := by
  obtain ⟨M, _, hM⟩ := h
  exact ⟨M, _, IsSplitBy.baseChange hM f⟩

lemma _root_.SGA.SGA3.ExposeVIII.IsDiagonalizable.of_comp {T T' : Scheme.{u}} {f : T ⟶ S}
    (h : IsDiagonalizable ((GroupScheme.baseChange f).obj G)) (g : T' ⟶ T) {k : T' ⟶ S}
    (hk : g ≫ f = k) : IsDiagonalizable ((GroupScheme.baseChange k).obj G) := by
  obtain ⟨M, _, hM⟩ := h
  exact ⟨M, _, IsSplitBy.of_comp hM g hk⟩

lemma _root_.SGA.SGA3.ExposeVIII.IsDiagonalizable.baseChange_of_eq {T T' : Scheme.{u}} {k : T' ⟶ S}
    (h : IsDiagonalizable ((GroupScheme.baseChange k).obj G)) {f : T ⟶ S} {g : T' ⟶ T}
    (hk : g ≫ f = k) :
    IsDiagonalizable ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)) := by
  obtain ⟨M, _, hM⟩ := h
  exact ⟨M, _, IsSplitBy.baseChange_of_eq hM hk⟩

instance [ConnectedSpace S] : (diagonalizableGroupFunctor S).Full where
  map_surjective {M N} φ := by
    obtain ⟨f, hf⟩ := (bijective_diagonalizableGroupFunctor_map (S := S) (M := N.unop)
      (N := M.unop)).2 φ
    exact ⟨(CommGrpCat.ofHom f).op, hf⟩

instance [ConnectedSpace S] : (diagonalizableGroupFunctor S).Faithful where
  map_injective {M N} f g h := by
    have := (bijective_diagonalizableGroupFunctor_map (S := S) (M := N.unop) (N := M.unop)).1
      (a₁ := f.unop.hom) (a₂ := g.unop.hom) h
    exact Quiver.Hom.unop_inj (CommGrpCat.hom_ext this)

lemma IsSplitBy.of_comp' {T T' : Scheme.{u}} {f : T ⟶ S} {g : T' ⟶ T}
    (h : IsSplitBy ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)) M)
    {k : T' ⟶ S} (hk : g ≫ f = k) : IsSplitBy ((GroupScheme.baseChange k).obj G) M := by
  subst hk
  exact (isSplitBy_baseChange_comp_iff f g).mpr h

lemma _root_.SGA.SGA3.ExposeVIII.IsDiagonalizable.of_comp' {T T' : Scheme.{u}} {f : T ⟶ S} {g : T' ⟶ T}
    (h : IsDiagonalizable ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj G)))
    {k : T' ⟶ S} (hk : g ≫ f = k) : IsDiagonalizable ((GroupScheme.baseChange k).obj G) := by
  obtain ⟨M, _, hM⟩ := h
  exact ⟨M, _, IsSplitBy.of_comp' hM hk⟩

/-- If `D_S(M)` and `D_S(N)` are isomorphic and `S` is connected, `M` and `N` are isomorphic. -/
lemma IsSplitBy.nonempty_mulEquiv [ConnectedSpace S] (hM : IsSplitBy G M) (hN : IsSplitBy G N) :
    Nonempty (M ≃* N) := by
  obtain ⟨e⟩ := hM
  obtain ⟨e'⟩ := hN
  let j : (diagonalizableGroupFunctor S).obj (op (CommGrpCat.of M)) ≅
    (diagonalizableGroupFunctor S).obj (op (CommGrpCat.of N)) := e.symm ≪≫ e'
  let i : CommGrpCat.of N ≅ CommGrpCat.of M := ((diagonalizableGroupFunctor S).preimageIso j).unop
  exact ⟨MonoidHom.toMulEquiv i.inv.hom i.hom.hom congr(($(i.inv_hom_id)).hom)
    congr(($(i.hom_inv_id)).hom)⟩

variable (S) in
/-- An isomorphism `M ≃ N` defines an isomorphism `D_S(M) ≅ D_S(N)`. -/
noncomputable def diagonalizableGroupIsoOfMulEquiv (e : M ≃* N) :
    Grp.mk (diagonalizableGroup S M) ≅ Grp.mk (diagonalizableGroup S N) :=
  yonedaGrpFullyFaithful.preimageIso (yonedaGrpDiagonalizableGroupIso S M ≪≫
    NatIso.ofComponents (F := characterFunctor S M) (G := characterFunctor S N)
      (fun T ↦ (e.monoidHomCongrLeft (N := Γ(T.unop.left, ⊤)ˣ)).toGrpIso) (fun _ ↦ rfl) ≪≫
    (yonedaGrpDiagonalizableGroupIso S N).symm)

/-- A group split by `M` is split by every group isomorphic to `M`. -/
lemma IsSplitBy.of_mulEquiv (h : IsSplitBy G M) (e : M ≃* N) : IsSplitBy G N :=
  h.map fun j ↦ j ≪≫ diagonalizableGroupIsoOfMulEquiv S e

end Split

section Definitions

variable (G : Grp (Over S))

/-- IX.1.1: `G` is a group of multiplicative type if every `s ∈ S` has an open neighbourhood `U` with a
faithfully flat and quasi-compact morphism `S' ⟶ U` such that `G_{S'}` is diagonalizable. -/
def IsMultiplicativeType : Prop :=
  ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧
    QuasiCompact f ∧ IsDiagonalizable ((GroupScheme.baseChange (f ≫ U.ι)).obj G)

/-- IX.1.1: `G` is of quasi-isotrivial multiplicative type if there is an étale surjective morphism
`S' ⟶ S` such that `G_{S'}` is locally diagonalizable. -/
def IsQuasiIsotrivial : Prop :=
  ∃ (S' : Scheme.{u}) (f : S' ⟶ S), Etale f ∧ Surjective f ∧
    IsLocallyDiagonalizable ((GroupScheme.baseChange f).obj G)

/-- IX.1.1: `G` is of isotrivial multiplicative type if there is a finite étale surjective morphism
`S' ⟶ S` such that `G_{S'}` is diagonalizable. -/
def IsIsotrivial : Prop :=
  ∃ (S' : Scheme.{u}) (f : S' ⟶ S), Etale f ∧ IsFinite f ∧ Surjective f ∧
    IsDiagonalizable ((GroupScheme.baseChange f).obj G)

/-- IX.1.1: `G` is of locally isotrivial multiplicative type if every `s ∈ S` has an open neighbourhood
over which `G` is of isotrivial multiplicative type. -/
def IsLocallyIsotrivial : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsIsotrivial ((GroupScheme.baseChange U.ι).obj G)

/-- IX.1.3: `G` is a torus if it is locally isomorphic, for the fpqc topology, to a group `𝔾ₘ ^ r`. Here
`𝔾ₘ ^ r` is written `D(ℤ ^ r)`; its points with values in `T` are the families of `r` units of
`Γ(T, 𝒪_T)` (`splitTorusPoints`). -/
def IsTorus : Prop :=
  ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U) (r : ℕ), s ∈ U ∧ Flat f ∧ Surjective f ∧
    QuasiCompact f ∧ IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj G)
      (Multiplicative (ULift.{u} (Fin r) → ℤ))

/-- IX.1.4: `G` is of type `M` at `s`: there is an extension `k` of the residue field of `s` such that `G_k`
is isomorphic to `D_k(M)`. -/
def HasType (s : S) (M : Type u) [CommGroup M] : Prop :=
  ∃ (k : Type u) (_ : Field k) (x : Spec (.of k) ⟶ S), s ∈ Set.range x ∧
    IsSplitBy ((GroupScheme.baseChange x).obj G) M

/-- IX.1.4: `G` is of type `M`: it is a group of multiplicative type, of type `M` at every point. -/
def IsOfType (M : Type u) [CommGroup M] : Prop :=
  IsMultiplicativeType G ∧ ∀ s : S, HasType G s M

end Definitions

section Implications

variable {G : Grp (Over S)}

/-- IX.1.2: trivial ⇒ locally trivial. -/
theorem isLocallyDiagonalizable_of_isDiagonalizable (h : IsDiagonalizable G) :
    IsLocallyDiagonalizable G := fun _ ↦ ⟨⊤, trivial, h.baseChange _⟩

/-- IX.1.2: trivial ⇒ isotrivial. -/
theorem isIsotrivial_of_isDiagonalizable (h : IsDiagonalizable G) : IsIsotrivial G :=
  ⟨S, 𝟙 S, inferInstance, inferInstance, inferInstance, h.baseChange _⟩

/-- IX.1.2: isotrivial ⇒ locally isotrivial. -/
theorem IsIsotrivial.isLocallyIsotrivial (h : IsIsotrivial G) : IsLocallyIsotrivial G := by
  obtain ⟨S', f, _, _, _, hG⟩ := h
  refine fun s ↦ ⟨⊤, trivial, pullback f (⊤ : S.Opens).ι, pullback.snd _ _, inferInstance, inferInstance,
    inferInstance, ?_⟩
  exact hG.of_comp (pullback.fst f (⊤ : S.Opens).ι) pullback.condition |>.baseChange_of_eq rfl

/-- IX.1.2: locally trivial ⇒ locally isotrivial. -/
theorem isLocallyIsotrivial_of_isLocallyDiagonalizable (h : IsLocallyDiagonalizable G) :
    IsLocallyIsotrivial G := fun s ↦ by
  obtain ⟨U, hs, hU⟩ := h s
  exact ⟨U, hs, isIsotrivial_of_isDiagonalizable hU⟩

/-- If `f : S' ⟶ S` is flat and locally of finite presentation, every point `y` of `S'` has a neighbourhood which
is faithfully flat and quasi-compact over an open neighbourhood of `f y`. -/
lemma exists_fpqc_of_flat {S' : Scheme.{u}} (f : S' ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (V : S'.Opens) (y : S') (hy : y ∈ V) : ∃ (U : S.Opens) (W : Scheme.{u}) (g : W ⟶ U) (h : W ⟶ V),
      f y ∈ U ∧ Flat g ∧ Surjective g ∧ QuasiCompact g ∧ h ≫ V.ι ≫ f = g ≫ U.ι := by
  obtain ⟨_, ⟨(A : S.Opens), hA, rfl⟩, hyA, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f y)) isOpen_univ
  obtain ⟨_, ⟨(B : S'.Opens), hB, rfl⟩, hyB, hBV⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ (V ⊓ f ⁻¹ᵁ A : S'.Opens) from ⟨hy, hyA⟩) (V ⊓ f ⁻¹ᵁ A : S'.Opens).isOpen
  have hBV' : B ≤ V := fun z hz ↦ (hBV hz).1
  have hBA : B ≤ f ⁻¹ᵁ A := fun z hz ↦ (hBV hz).2
  have hU : IsOpen (Set.range (B.ι ≫ f)) := (B.ι ≫ f).isOpenMap.isOpen_range
  let U : S.Opens := ⟨_, hU⟩
  have hUA : U ≤ A := by
    rintro _ ⟨z, rfl⟩
    exact hBA z.2
  have hBU : B ≤ f ⁻¹ᵁ U := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  let g : B.toScheme ⟶ U := f.resLE U B hBU
  have hg : g ≫ U.ι = B.ι ≫ f := Scheme.Hom.resLE_comp_ι _ _
  have hflat : Flat g := inferInstanceAs (Flat (f.resLE U B hBU))
  have : IsAffine A := hA
  have : IsAffine B := hB
  have hgA : g ≫ S.homOfLE hUA = f.resLE A B hBA := by
    rw [← cancel_mono A.ι, Category.assoc, Scheme.homOfLE_ι, hg, Scheme.Hom.resLE_comp_ι]
  have : QuasiCompact (g ≫ S.homOfLE hUA) := by rw [hgA]; infer_instance
  refine ⟨U, B, g, S'.homOfLE hBV', ⟨⟨y, hyB⟩, rfl⟩, hflat, ⟨?_⟩, .of_comp g (S.homOfLE hUA), ?_⟩
  · rintro ⟨_, z, rfl⟩
    refine ⟨z, Subtype.ext ?_⟩
    exact congr($hg z)
  · rw [Scheme.homOfLE_ι_assoc, hg]

instance : IsZariskiLocalAtSource @Etale :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)

/-- IX.1.2: locally isotrivial ⇒ quasi-isotrivial. -/
theorem IsLocallyIsotrivial.isQuasiIsotrivial (h : IsLocallyIsotrivial G) : IsQuasiIsotrivial G := by
  choose U hs S' f hf _ hsurj hG using h
  have := hf
  have := hsurj
  let k (s : S) : S' s ⟶ S := f s ≫ (U s).ι
  refine ⟨∐ S', Sigma.desc k, ?_, ⟨fun s ↦ ?_⟩, fun x ↦ ?_⟩
  · exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun s ↦ inferInstance
  · obtain ⟨y, hy⟩ := (f s).surjective ⟨s, hs s⟩
    refine ⟨Sigma.ι S' s y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    change (U s).ι (f s y) = s
    rw [hy]
    rfl
  · obtain ⟨s, y, rfl⟩ : ∃ (s : S) (y : S' s), Sigma.ι S' s y = x := (sigmaOpenCover S').exists_eq x
    refine ⟨(Sigma.ι S' s).opensRange, ⟨y, rfl⟩, ?_⟩
    have h1 : IsDiagonalizable ((GroupScheme.baseChange (k s)).obj G) :=
      (hG s).of_comp' rfl
    refine IsDiagonalizable.baseChange_of_eq (k := (Sigma.ι S' s).isoOpensRange.inv ≫ k s)
      (h1.of_comp _ rfl) ?_
    rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι_assoc, Sigma.ι_desc]

/-- IX.1.2: quasi-isotrivial ⇒ of multiplicative type. -/
theorem IsQuasiIsotrivial.isMultiplicativeType (h : IsQuasiIsotrivial G) : IsMultiplicativeType G := by
  obtain ⟨S', f, _, _, hG⟩ := h
  intro s
  obtain ⟨y, rfl⟩ := f.surjective s
  obtain ⟨V, hy, hV⟩ := hG y
  obtain ⟨U, W, g, h, hU, h1, h2, h3, h4⟩ := exists_fpqc_of_flat f V y hy
  exact ⟨U, W, g, hU, h1, h2, h3, (hV.of_comp' rfl).of_comp h h4⟩

/-- IX.1.2: diagonalizable groups are of multiplicative type. -/
theorem isMultiplicativeType_of_isDiagonalizable (h : IsDiagonalizable G) : IsMultiplicativeType G :=
  (isLocallyIsotrivial_of_isLocallyDiagonalizable
    (isLocallyDiagonalizable_of_isDiagonalizable h)).isQuasiIsotrivial.isMultiplicativeType

theorem isMultiplicativeType_diagonalizableGroup (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    IsMultiplicativeType (Grp.mk (diagonalizableGroup S M)) :=
  isMultiplicativeType_of_isDiagonalizable ⟨M, inferInstance, ⟨Iso.refl _⟩⟩

/-- IX.1.3: a torus is a group of multiplicative type. -/
theorem IsTorus.isMultiplicativeType (h : IsTorus G) : IsMultiplicativeType G := fun s ↦ by
  obtain ⟨U, S', f, r, hs, h1, h2, h3, hG⟩ := h s
  exact ⟨U, S', f, hs, h1, h2, h3, hG.isDiagonalizable⟩

/-- IX.1.3: the points of the torus `D_S(ℤ ^ r)` with values in `T` are the families of `r` units. -/
noncomputable def splitTorusPoints (r : ℕ) (T : Over S) :
    (T ⟶ diagonalizableGroup S (Multiplicative (ULift.{u} (Fin r) → ℤ))) ≃
      (Fin r → Γ(T.left, ⊤)ˣ) :=
  let e : (Multiplicative (ULift.{u} (Fin r) → ℤ) →* Γ(T.left, ⊤)ˣ) ≃ (Fin r → Γ(T.left, ⊤)ˣ) :=
    (AddMonoidHom.toMultiplicativeLeft (α := ULift.{u} (Fin r) → ℤ)
      (β := Γ(T.left, ⊤)ˣ)).symm.trans
      ((addMonoidHomLequivInt (A := ULift.{u} (Fin r) → ℤ) (B := Additive Γ(T.left, ⊤)ˣ)
        ℤ).toEquiv.trans (((Pi.basisFun ℤ (ULift.{u} (Fin r))).constr ℤ).symm.toEquiv.trans
          (Equiv.ulift.arrowCongr Additive.toMul)))
  (diagonalizableGroupPoints (M := Multiplicative (ULift.{u} (Fin r) → ℤ)) T).toEquiv.trans e

end Implications

section Type_

variable {G : Grp (Over S)} {M N : Type u} [CommGroup M] [CommGroup N]

lemma HasType.of_mulEquiv {s : S} (h : HasType G s M) (e : M ≃* N) : HasType G s N := by
  obtain ⟨k, _, x, hx, hG⟩ := h
  exact ⟨k, _, x, hx, hG.of_mulEquiv e⟩

/-- If `G_T` is split by `M`, then `G` is of type `M` at the points of the image of `T`. -/
lemma IsSplitBy.hasType {T : Scheme.{u}} {f : T ⟶ S} (h : IsSplitBy ((GroupScheme.baseChange f).obj G) M)
    (t : T) : HasType G (f t) M :=
  ⟨T.residueField t, inferInstance, T.fromSpecResidueField t ≫ f,
    ⟨IsLocalRing.closedPoint (T.residueField t), by
      exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg f (T.fromSpecResidueField_apply t _))⟩,
    h.of_comp _ rfl⟩

/-- IX.1.4: the type of `G` at `s` does not depend on the extension `k` of the residue field; it is unique up
to isomorphism. -/
theorem HasType.unique {s : S} (hM : HasType G s M) (hN : HasType G s N) : Nonempty (M ≃* N) := by
  obtain ⟨k, _, x, ⟨a, ha⟩, hM⟩ := hM
  obtain ⟨l, _, y, ⟨b, hb⟩, hN⟩ := hN
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := y) a b (ha.trans hb.symm)
  let K := (pullback x y).residueField z
  let j : Spec K ⟶ pullback x y := (pullback x y).fromSpecResidueField z
  have h1 := hM.of_comp (j ≫ pullback.fst x y) (k := j ≫ pullback.fst x y ≫ x) (Category.assoc _ _ _)
  have h2 := hN.of_comp (j ≫ pullback.snd x y) (k := j ≫ pullback.fst x y ≫ x) (by
    rw [Category.assoc, pullback.condition])
  have : ConnectedSpace (Spec K) := inferInstanceAs (ConnectedSpace (PrimeSpectrum K))
  exact h1.nonempty_mulEquiv h2

/-- IX.1.4: a group of multiplicative type has a type at every point. -/
theorem IsMultiplicativeType.exists_hasType (h : IsMultiplicativeType G) (s : S) :
    ∃ (M : Type u) (_ : CommGroup M), HasType G s M := by
  obtain ⟨U, S', f, hs, _, _, _, M, _, hM⟩ := h s
  obtain ⟨y, hy⟩ := f.surjective ⟨s, hs⟩
  refine ⟨M, inferInstance, ?_⟩
  have := IsSplitBy.hasType hM y
  rwa [Scheme.Hom.comp_apply, hy] at this

/-- IX.1.4: the type of the diagonalizable group `D_S(M)` at every point is `M`. -/
theorem hasType_diagonalizableGroup (s : S) : HasType (Grp.mk (diagonalizableGroup S M)) s M :=
  IsSplitBy.hasType (f := 𝟙 S) (isSplitBy_baseChange_id_iff.mpr (isSplitBy_diagonalizableGroup S M)) s

/-- IX.1.4.1 a): the type is locally constant. Near `s`, the group is of the same type as at `s`. -/
theorem IsMultiplicativeType.exists_open_hasType (h : IsMultiplicativeType G) {s : S}
    (hM : HasType G s M) : ∃ U : S.Opens, s ∈ U ∧ ∀ t ∈ U, HasType G t M := by
  obtain ⟨U, S', f, hs, _, _, _, N, _, hN⟩ := h s
  have key (t : S) (ht : t ∈ U) : HasType G t N := by
    obtain ⟨y, hy⟩ := f.surjective ⟨t, ht⟩
    have := IsSplitBy.hasType hN y
    rwa [Scheme.Hom.comp_apply, hy] at this
  obtain ⟨e⟩ := (key s hs).unique hM
  exact ⟨U, hs, fun t ht ↦ (key t ht).of_mulEquiv e⟩

/-- IX.1.4.1 a): the points at which `G` is of type `M` form an open and closed subset. -/
theorem IsMultiplicativeType.isClopen_hasType (h : IsMultiplicativeType G) (M : Type u) [CommGroup M] :
    IsClopen {s : S | HasType G s M} := by
  refine ⟨⟨isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_⟩, isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_⟩
  · obtain ⟨N, _, hN⟩ := h.exists_hasType s
    obtain ⟨U, hsU, hU⟩ := h.exists_open_hasType hN
    refine ⟨U, fun t ht htM ↦ hs ?_, U.isOpen, hsU⟩
    obtain ⟨e⟩ := (hU t ht).unique htM
    exact hN.of_mulEquiv e
  · obtain ⟨U, hsU, hU⟩ := h.exists_open_hasType hs
    exact ⟨U, hU, U.isOpen, hsU⟩

/-- IX.1.4.1 b): if `S` is connected, `G` is of type `M` for some `M`. -/
theorem IsMultiplicativeType.exists_isOfType [ConnectedSpace S] (h : IsMultiplicativeType G) :
    ∃ (M : Type u) (_ : CommGroup M), IsOfType G M := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨M, _, hM⟩ := h.exists_hasType s
  refine ⟨M, inferInstance, h, fun t ↦ ?_⟩
  have := (h.isClopen_hasType M).eq_univ ⟨s, hM⟩
  exact this.ge (Set.mem_univ t)

/-- IX.1.5 c): the type of `G_T` at `t` is the type of `G` at the image of `t`. -/
theorem hasType_baseChange_iff {T : Scheme.{u}} (f : T ⟶ S) (t : T) :
    HasType ((GroupScheme.baseChange f).obj G) t M ↔ HasType G (f t) M := by
  have key {N : Type u} [CommGroup N] (hN : HasType ((GroupScheme.baseChange f).obj G) t N) :
      HasType G (f t) N := by
    obtain ⟨k, _, x, ⟨a, rfl⟩, hG⟩ := hN
    exact ⟨k, _, x ≫ f, ⟨a, Scheme.Hom.comp_apply _ _ _⟩, hG.of_comp' rfl⟩
  refine ⟨key, fun hM ↦ ?_⟩
  obtain ⟨k, _, x, ⟨a, ha⟩, hG⟩ := hM
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := f) a t ha
  rw [← hz]
  refine IsSplitBy.hasType (IsSplitBy.baseChange_of_eq
    (hG.of_comp (pullback.fst x f) rfl) pullback.condition.symm) z

/-- IX.1.5 a): being of multiplicative type is stable under base change. -/
theorem IsMultiplicativeType.baseChange (h : IsMultiplicativeType G) {T : Scheme.{u}} (f : T ⟶ S) :
    IsMultiplicativeType ((GroupScheme.baseChange f).obj G) := by
  intro t
  obtain ⟨U, S', g, hs, _, _, _, hG⟩ := h (f t)
  refine ⟨f ⁻¹ᵁ U, pullback g (f ∣_ U), pullback.snd _ _, hs, inferInstance, inferInstance, inferInstance, ?_⟩
  refine (hG.of_comp (pullback.fst g (f ∣_ U)) rfl).baseChange_of_eq ?_
  rw [Category.assoc, pullback.condition_assoc, morphismRestrict_ι]

/-- IX.1.5 a) for tori. -/
theorem IsTorus.baseChange (h : IsTorus G) {T : Scheme.{u}} (f : T ⟶ S) :
    IsTorus ((GroupScheme.baseChange f).obj G) := by
  intro t
  obtain ⟨U, S', g, r, hs, _, _, _, hG⟩ := h (f t)
  refine ⟨f ⁻¹ᵁ U, pullback g (f ∣_ U), pullback.snd _ _, r, hs, inferInstance, inferInstance,
    inferInstance, ?_⟩
  refine (hG.of_comp (pullback.fst g (f ∣_ U)) rfl).baseChange_of_eq ?_
  rw [Category.assoc, pullback.condition_assoc, morphismRestrict_ι]

/-- **IX.1.4.1 a)**: `S` is a sum of open and closed subschemes `S_i` such that `G_{S_i}` is of
type `M_i`, the `M_i` pairwise non-isomorphic. -/
theorem IsMultiplicativeType.exists_sum_isOfType (h : IsMultiplicativeType G) :
    ∃ (I : Type u) (M : I → Type u) (_ : ∀ i, CommGroup (M i)) (U : I → S.Opens),
      (∀ i, IsClopen (U i : Set S)) ∧ Pairwise (fun i j ↦ Disjoint (U i : Set S) (U j)) ∧
      (∀ s, ∃ i, s ∈ U i) ∧ (∀ i j, i ≠ j → IsEmpty (M i ≃* M j)) ∧
      ∀ i, IsOfType ((GroupScheme.baseChange (U i).ι).obj G) (M i) := by
  choose M _ hM using h.exists_hasType
  let V : S → Set S := fun s ↦ {t | HasType G t (M s)}
  let I := {W : Set S // ∃ s, W = V s}
  have hV (s s' : S) (hs : s' ∈ V s) : V s' = V s := by
    obtain ⟨e⟩ := (hM s').unique hs
    ext t
    exact ⟨fun ht ↦ ht.of_mulEquiv e, fun ht ↦ ht.of_mulEquiv e.symm⟩
  let rep : I → S := fun i ↦ i.2.choose
  have hrep (i : I) : i.1 = V (rep i) := i.2.choose_spec
  let U : I → S.Opens := fun i ↦ ⟨i.1, by rw [hrep i]; exact (h.isClopen_hasType _).isOpen⟩
  refine ⟨I, fun i ↦ M (rep i), fun i ↦ inferInstance, U, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun s ↦ ⟨⟨V s, s, rfl⟩, hM s⟩, fun i j hij ↦ ⟨fun e ↦ hij ?_⟩,
    fun i ↦ ⟨h.baseChange _, fun t ↦ ?_⟩⟩
  · change IsClopen i.1
    rw [hrep i]
    exact h.isClopen_hasType _
  · refine Set.disjoint_left.mpr fun t hti htj ↦ hij (Subtype.ext ?_)
    change t ∈ i.1 at hti
    change t ∈ j.1 at htj
    rw [hrep i] at hti ⊢
    rw [hrep j] at htj ⊢
    rw [← hV _ t hti, ← hV _ t htj]
  · refine Subtype.ext ?_
    rw [hrep i, hrep j]
    ext t
    exact ⟨fun ht ↦ ht.of_mulEquiv e, fun ht ↦ ht.of_mulEquiv e.symm⟩
  · rw [hasType_baseChange_iff]
    have : ((U i).ι t : S) ∈ i.1 := by
      change (U i).ι t ∈ (U i : Set S)
      exact (U i).range_ι ▸ ⟨t, rfl⟩
    rw [hrep i] at this
    exact this

end Type_

end SGA.SGA3.ExposeIX
