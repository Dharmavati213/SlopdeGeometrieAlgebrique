/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Monomorphisms
import SGA.SGA3.ExposeIX.ImagesCokernels
import SGA.SGA3.ExposeIX.Quotients
import SGA.SGA3.ExposeX.QuasiIsotrivial

/-!
# SGA 3, Exposé IX, 6.8: the kernel of a homomorphism from a group of multiplicative type

Let `u : H ⟶ G` be a homomorphism of group schemes over a locally noetherian scheme `S`, with `H` of multiplicative type and of finite type,
and `G` separated.

* `isMultiplicativeType_of_isKernel`: the kernel of `u` is of multiplicative type.
* `exists_factorization`: 6.8. `u` is a faithfully flat homomorphism to a group of multiplicative type, followed by a monomorphism.

SGA also treats any base, if `G` is of finite presentation. This is not done here.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

section Split

variable {S : Scheme.{u}} {H G K : Grp (Over S)} {M : Type u} [CommGroup M] (e : H ≅ Grp.mk (diagonalizableGroup S M)) (u : H ⟶ G)

/-- The character of `M` defined by a point of a group isomorphic to `D(M)`. -/
noncomputable def charOfPt {T : Over S} (x : T ⟶ H.X) : M →* Γ(T.left, ⊤)ˣ := diagonalizableGroupPoints T (x ≫ e.hom.hom.hom)

lemma charOfPt_injective {T : Over S} {x y : T ⟶ H.X} (h : charOfPt e x = charOfPt e y) : x = y := by
  have h1 := (diagonalizableGroupPoints T).injective h
  have : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
  exact (cancel_mono e.hom.hom.hom).mp h1

lemma charOfPt_comp {T T' : Over S} (k : T' ⟶ T) (x : T ⟶ H.X) :
    charOfPt e (k ≫ x) = (Units.map (k.left.appTop.hom : Γ(T.left, ⊤) →* Γ(T'.left, ⊤))).comp (charOfPt e x) := by
  rw [charOfPt, Category.assoc, diagonalizableGroupPoints_comp]
  rfl

/-- The condition on characters does not change under an isomorphism of the source. -/
lemma charOfPt_iso_iff {T T' : Over S} (k : T' ≅ T) (x : T ⟶ H.X) (m : M) : charOfPt e (k.hom ≫ x) m = 1 ↔ charOfPt e x m = 1 := by
  have key {T T' : Over S} (k : T' ⟶ T) (x : T ⟶ H.X) (h : charOfPt e x m = 1) : charOfPt e (k ≫ x) m = 1 := by
    rw [charOfPt_comp, MonoidHom.comp_apply, h, map_one]
  refine ⟨fun h ↦ ?_, key k.hom x⟩
  have h1 := key k.inv (k.hom ≫ x) h
  rwa [← Category.assoc, k.inv_hom_id, Category.id_comp] at h1

/-- Over `P`, the points of the kernel of `u` are the points whose character is trivial on `N`. -/
def KernelIs (N : Subgroup M) (P : Over S) : Prop :=
  ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ H.X), x ≫ u.hom.hom = 1 ↔ ∀ n ∈ N, charOfPt e x n = 1

/-- Over a point `s`, the kernel of `u` is the group `D(M / N)` for some subgroup `N` of `M`. -/
lemma exists_kernelIs [Group.FG M] (s : S) : ∃ N : Subgroup M, KernelIs e u N (fibreOver s) := by
  obtain ⟨K, i, hi⟩ := exists_isKernel u
  have := hi.mono_hom
  have hi1 : IsImmersion i.hom.hom.left := isImmersion_of_isKernel hi
  let f := S.fromSpecResidueField s
  have hi2 : IsImmersion ((GroupScheme.baseChange f).map i).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (isPullback_pullback_map_left f i.hom.hom) hi1
  have hi3 : IsClosedImmersion ((GroupScheme.baseChange f).map i).hom.hom.left :=
    ExposeVIA.isClosedImmersion_of_isImmersion (k := S.residueField s) _
  have hHs : IsDiagonalizable ((GroupScheme.baseChange f).obj H) := IsDiagonalizable.baseChange ⟨M, _, ⟨e⟩⟩ f
  obtain ⟨M', _, ⟨α⟩⟩ := isDiagonalizable_of_isClosedImmersion (k := S.residueField s) hHs ((GroupScheme.baseChange f).map i)
  have hconn : ConnectedSpace (fibreOver s).left := connectedSpace_spec_of_isLocalRing (S.residueField s)
  obtain ⟨v, hv, hpt⟩ := exists_surjective_points e i (fibreOver s) α
  refine ⟨v.ker, fun T t x ↦ ⟨fun hx n hn ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨y, rfl⟩ := hi.exists_fac x hx
    have h1 := hpt t y
    rw [← Category.assoc] at h1
    rw [charOfPt, h1, MonoidHom.comp_apply, hn, map_one]
  · let χ : M' →* Γ(T.left, ⊤)ˣ := v.liftOfSurjective hv ⟨charOfPt e x, fun n hn ↦ hx n hn⟩
    have hχ : χ.comp v = charOfPt e x := v.liftOfRightInverse_comp _ _ _
    let y : T ⟶ K.X := (pointCharEquiv α t).symm χ
    have h1 := hpt t y
    rw [MulEquiv.apply_symm_apply, hχ, ← Category.assoc] at h1
    have h2 : y ≫ i.hom.hom = x := charOfPt_injective e h1
    rw [← h2]
    exact hi.comp_eq_one y

variable {e u}

/-- If `u` is trivial on `D(M / N)` over the whole base, and the kernel of `u` over `s` is `D(M / N)`, the same holds near `s`. -/
lemma exists_opens_kernelIs_of_le [Group.FG M] [IsSeparated G.X.hom] (N : Subgroup M)
    (hN : ∀ ⦃T : Over S⦄ (x : T ⟶ H.X), (∀ n ∈ N, charOfPt e x n = 1) → x ≫ u.hom.hom = 1) (s : S)
    (hs : KernelIs e u N (fibreOver s)) : ∃ U : S.Opens, s ∈ U ∧ KernelIs e u N (Over.mk U.ι) := by
  -- the quotient `q : H ⟶ D(N)`
  let d : Grp.mk (diagonalizableGroup S M) ⟶ Grp.mk (diagonalizableGroup S N) := Grp.ofHom (diagonalizableMap S N.subtype)
  let q : H ⟶ Grp.mk (diagonalizableGroup S N) := e.hom ≫ d
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).hom)
  have i1 : Flat q.hom.hom.left := by
    have := flat_diagonalizableMap S (u := N.subtype) (Subgroup.subtype_injective N)
    exact inferInstanceAs (Flat (e.hom.hom.hom.left ≫ (diagonalizableMap S N.subtype).left))
  have i2 : Surjective q.hom.hom.left := by
    have := surjective_diagonalizableMap S (u := N.subtype) (Subgroup.subtype_injective N)
    exact inferInstanceAs (Surjective (e.hom.hom.hom.left ≫ (diagonalizableMap S N.subtype).left))
  have i3 : QuasiCompact q.hom.hom.left := inferInstanceAs (QuasiCompact (e.hom.hom.hom.left ≫ (diagonalizableMap S N.subtype).left))
  have hq ⦃T : Over S⦄ (x : T ⟶ H.X) : x ≫ q.hom.hom = 1 ↔ ∀ n ∈ N, charOfPt e x n = 1 := by
    have h1 : x ≫ q.hom.hom = (x ≫ e.hom.hom.hom) ≫ diagonalizableMap S N.subtype := (Category.assoc _ _ _).symm
    rw [h1]
    constructor
    · intro h n hn
      have h2 := congrArg (diagonalizableGroupPoints T) h
      rw [diagonalizableGroupPoints_diagonalizableMap, map_one] at h2
      exact DFunLike.congr_fun h2 ⟨n, hn⟩
    · intro h
      refine (diagonalizableGroupPoints T).injective ?_
      rw [diagonalizableGroupPoints_diagonalizableMap, map_one]
      exact MonoidHom.ext fun n ↦ h n n.2
  -- `u` factors through `q`
  obtain ⟨w, hw⟩ := exists_desc_of_fpqc q u fun T x hx ↦ hN x ((hq x).mp hx)
  have hwx ⦃T : Over S⦄ (x : T ⟶ H.X) : x ≫ u.hom.hom = (x ≫ q.hom.hom) ≫ w.hom.hom := by
    rw [← hw]
    exact (Category.assoc _ _ _).symm
  have hmono : MonoOver w (fibreOver s) := fun T t y hy ↦ by
    obtain ⟨T', k, x, k1, k2, k3, hx⟩ := exists_lift_fpqc q.hom.hom y
    have := epi_of_fpqc k
    rw [← cancel_epi k, MonObj.comp_one, ← hx, hq, ← hs (k ≫ t) x, hwx, hx, Category.assoc, hy, MonObj.comp_one]
  have : LocallyOfFiniteType (Grp.mk (diagonalizableGroup S N)).X.hom := by
    have : Group.FG N := fg_subgroup N
    exact inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S N).hom)
  obtain ⟨U, hsU, hU⟩ := exists_opens_monoOver (isMultiplicativeType_diagonalizableGroup S N) s hmono
  refine ⟨U, hsU, fun T t x ↦ ?_⟩
  rw [← hq, hwx]
  exact ⟨fun h ↦ hU t _ h, fun h ↦ by rw [h, MonObj.one_comp]⟩

/-- Let `H` be isomorphic to `D(M)`, with `M` finitely generated, over a locally noetherian scheme `S`, and `G` separated. Near every point,
the kernel of a homomorphism `u : H ⟶ G` is some `D(M / N)`. -/
lemma exists_opens_kernelIs [Group.FG M] [IsSeparated G.X.hom] [IsLocallyNoetherian S] (e : H ≅ Grp.mk (diagonalizableGroup S M)) (u : H ⟶ G)
    (s : S) : ∃ (U : S.Opens) (N : Subgroup M), s ∈ U ∧ KernelIs e u N (Over.mk U.ι) := by
  obtain ⟨N, hN⟩ := exists_kernelIs e u s
  -- the restriction of `u` to `D(M / N)` is trivial near `s`
  let j := splitSub e N
  have hj : IsMultiplicativeType (Grp.mk (diagonalizableGroup S (M ⧸ N))) := isMultiplicativeType_diagonalizableGroup S _
  have : LocallyOfFiniteType (Grp.mk (diagonalizableGroup S (M ⧸ N))).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S (M ⧸ N)).hom)
  have htriv : TrivialOver (j ≫ u) (fibreOver s) := trivialOver_iff.mpr fun T t y ↦ by
    change y ≫ j.hom.hom ≫ u.hom.hom = 1
    rw [← Category.assoc]
    exact (hN t (y ≫ j.hom.hom)).mpr ((exists_comp_splitSub_iff e N _).mp ⟨y, rfl⟩)
  obtain ⟨U, hsU, hU⟩ := exists_opens_trivialOver hj s htriv
  have hle ⦃T : Over S⦄ (t : T ⟶ Over.mk U.ι) (x : T ⟶ H.X) (hx : ∀ n ∈ N, charOfPt e x n = 1) : x ≫ u.hom.hom = 1 := by
    obtain ⟨y, rfl⟩ := (exists_comp_splitSub_iff e N x).mpr hx
    rw [Category.assoc]
    exact trivialOver_iff.mp hU t y
  -- pass to the open subscheme `U`
  let e' : (GroupScheme.baseChange U.ι).obj H ≅ Grp.mk (diagonalizableGroup U.toScheme M) :=
    (GroupScheme.baseChange U.ι).mapIso e ≪≫ baseChangeDiagonalizableGroupIso U.ι
  let u' := (GroupScheme.baseChange U.ι).map u
  have hchar {T : Over U.toScheme} (x : T ⟶ ((GroupScheme.baseChange U.ι).obj H).X) :
      charOfPt e' x = charOfPt e (GroupScheme.pointsMulEquiv U.ι H.X T x) := by
    have h1 := diagonalizableGroupPoints_baseChange (M := M) U.ι (x ≫ ((GroupScheme.baseChange U.ι).map e.hom).hom.hom)
    have h2 := GroupScheme.pointsMulEquiv_comp_map U.ι e.hom x
    have h3 : x ≫ e'.hom.hom.hom = (x ≫ ((GroupScheme.baseChange U.ι).map e.hom).hom.hom) ≫
        (baseChangeDiagonalizableGroupIso (M := M) U.ι).hom.hom.hom := (Category.assoc _ _ _).symm
    rw [charOfPt, h3]
    exact h1.trans (congrArg (diagonalizableGroupPoints ((Over.map U.ι).obj T)) h2)
  have hu' {T : Over U.toScheme} (x : T ⟶ ((GroupScheme.baseChange U.ι).obj H).X) :
      x ≫ u'.hom.hom = 1 ↔ GroupScheme.pointsMulEquiv U.ι H.X T x ≫ u.hom.hom = 1 := by
    have h2 := GroupScheme.pointsMulEquiv_comp_map U.ι u x
    constructor
    · intro h
      rw [← h2]
      exact (congrArg (GroupScheme.pointsMulEquiv U.ι G.X T) h).trans (map_one (GroupScheme.pointsMulEquiv U.ι G.X T))
    · intro h
      refine (GroupScheme.pointsMulEquiv U.ι G.X T).injective ?_
      exact (h2.trans h).trans (map_one (GroupScheme.pointsMulEquiv U.ι G.X T)).symm
  have hsep : IsSeparated ((GroupScheme.baseChange U.ι).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom U.ι))
  let s' : U.toScheme := ⟨s, hsU⟩
  obtain ⟨c⟩ := nonempty_fibre_hom (Over.mk U.ι) s' rfl
  obtain ⟨W, hsW, hW⟩ := exists_opens_kernelIs_of_le (e := e') (u := u') N
    (fun T x hx ↦ (hu' x).mpr (hle (mapHom (T := Over.mk U.ι) T) _ fun n hn ↦ by rw [← hchar]; exact hx n hn)) s'
    (fun T t x ↦ by
      rw [hu', hN ((Over.map U.ι).map t ≫ c) _]
      exact forall₂_congr fun n hn ↦ by rw [hchar])
  refine ⟨U.ι ''ᵁ W, N, ⟨s', hsW, rfl⟩, fun T t x ↦ ?_⟩
  -- a scheme over the open subset is a scheme over `W`
  let a : T.left ⟶ W.toScheme := t.left ≫ (Scheme.Hom.isoImage U.ι W).inv
  have ha : a ≫ W.ι ≫ U.ι = T.hom := by
    have h1 : (Scheme.Hom.isoImage U.ι W).inv ≫ W.ι ≫ U.ι = (U.ι ''ᵁ W).ι := Scheme.Hom.isoImage_inv_ι U.ι W
    change (t.left ≫ (Scheme.Hom.isoImage U.ι W).inv) ≫ W.ι ≫ U.ι = T.hom
    rw [Category.assoc, h1]
    exact Over.w t
  let b : T ⟶ Over.mk U.ι := Over.homMk (a ≫ W.ι) ((Category.assoc _ _ _).trans ha)
  have h1 := hW (T := overLeft b) (Over.homMk a rfl) (leftPoints H b x)
  rw [hu'] at h1
  simp only [hchar] at h1
  have h2 : GroupScheme.pointsMulEquiv U.ι H.X (overLeft b) (leftPoints H b x) = (overLeftIso b).hom ≫ x := MulEquiv.apply_symm_apply _ _
  rw [h2] at h1
  simp only [charOfPt_iso_iff] at h1
  rw [← h1, Category.assoc]
  constructor
  · intro h
    rw [h, MonObj.comp_one]
  · intro h
    rw [← cancel_epi (overLeftIso b).hom, h, MonObj.comp_one]

end Split

section Theorem

variable {S : Scheme.{u}} {H G K : Grp (Over S)}

/-- If `H` is isomorphic to `D(M)`, the kernel of `u` is locally diagonalizable. -/
lemma isLocallyDiagonalizable_of_isKernel [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom]
    (hH : IsDiagonalizable H) {u : H ⟶ G} {i : K ⟶ H} (hi : IsKernel i u) : IsLocallyDiagonalizable K := fun s ↦ by
  obtain ⟨M, _, hM⟩ := hH
  have hne : Nonempty S := ⟨s⟩
  have : Group.FG M := IsSplitBy.fg (𝟙 S) (IsSplitBy.baseChange hM (𝟙 S))
  obtain ⟨e⟩ := hM
  obtain ⟨U, N, hsU, hU⟩ := exists_opens_kernelIs e u s
  have := hi.mono_hom
  have := mono_splitSub e N
  -- over `U`, the kernel is `D(M / N)`
  have hiU := hi.baseChange U.ι
  have hKU : Nonempty ((GroupScheme.baseChange U.ι).obj K ≅ (GroupScheme.baseChange U.ι).obj (Grp.mk (diagonalizableGroup S (M ⧸ N)))) := by
    have hker : IsKernel ((GroupScheme.baseChange U.ι).map (splitSub e N)) ((GroupScheme.baseChange U.ι).map u) := by
      have hm : Mono ((GroupScheme.baseChange U.ι).map (splitSub e N)).hom.hom :=
        inferInstanceAs (Mono ((Over.pullback U.ι).map (splitSub e N).hom.hom))
      refine IsKernel.of_points ?_ fun T x hx ↦ ?_
      · refine (GroupScheme.pointsMulEquiv U.ι G.X _).injective ?_
        refine (GroupScheme.pointsMulEquiv_comp_map U.ι u _).trans ?_
        refine Eq.trans ?_ (map_one (GroupScheme.pointsMulEquiv U.ι G.X _)).symm
        have h1 := GroupScheme.pointsMulEquiv_comp_map U.ι (splitSub e N) (𝟙 _)
        rw [Category.id_comp] at h1
        refine (hU (mapHom (T := Over.mk U.ι) _) _).mpr ((exists_comp_splitSub_iff e N _).mp ⟨_, h1.symm⟩)
      · have h1 : GroupScheme.pointsMulEquiv U.ι H.X T x ≫ u.hom.hom = 1 :=
          (GroupScheme.pointsMulEquiv_comp_map U.ι u x).symm.trans
            ((congrArg (GroupScheme.pointsMulEquiv U.ι G.X T) hx).trans (map_one (GroupScheme.pointsMulEquiv U.ι G.X T)))
        obtain ⟨y, hy⟩ := (exists_comp_splitSub_iff e N _).mpr ((hU (mapHom (T := Over.mk U.ι) T) _).mp h1)
        refine ⟨(GroupScheme.pointsMulEquiv U.ι _ T).symm y, (GroupScheme.pointsMulEquiv U.ι H.X T).injective ?_⟩
        refine (GroupScheme.pointsMulEquiv_comp_map U.ι (splitSub e N) _).trans ?_
        exact (congrArg (· ≫ (splitSub e N).hom.hom) (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv U.ι _ T) y)).trans hy
    obtain ⟨j, -⟩ := hiU.exists_iso hker
    exact ⟨j⟩
  obtain ⟨j⟩ := hKU
  exact ⟨U, hsU, (((isSplitBy_diagonalizableGroup S (M ⧸ N)).baseChange U.ι).of_iso j).isDiagonalizable⟩

variable [IsLocallyNoetherian S] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom] {u : H ⟶ G}

include hH in
/-- IX.6.8, first assertion, over a locally noetherian base: the kernel of a homomorphism `u : H ⟶ G`, with `H` of multiplicative type and of
finite type and `G` separated, is of multiplicative type. (SGA also treats any base, if `G` is of finite presentation.) -/
theorem isMultiplicativeType_of_isKernel {i : K ⟶ H} (hi : IsKernel i u) : IsMultiplicativeType K := fun s ↦ by
  obtain ⟨V, f, v, hf, hv, hV⟩ := exists_etale_isDiagonalizable hH s
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian f
  have h1 : LocallyOfFiniteType ((GroupScheme.baseChange f).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom f))
  have h2 : IsSeparated ((GroupScheme.baseChange f).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom f))
  obtain ⟨O, hvO, hO⟩ := isLocallyDiagonalizable_of_isKernel hV (hi.baseChange f) v
  obtain ⟨U, W, g, h, hU, g1, g2, g3, hgh⟩ := exists_fpqc_of_flat f O v hvO
  refine ⟨U, W, g, hv ▸ hU, g1, g2, g3, ?_⟩
  exact (hO.of_comp' (k := O.ι ≫ f) rfl).of_comp h hgh

include hH in
/-- IX.6.8, over a locally noetherian base: let `u : H ⟶ G` be a homomorphism, with `H` of multiplicative type and of finite type and `G`
separated. The kernel `K` of `u` is of multiplicative type and of finite type, and `u` is a faithfully flat and affine homomorphism `q` to a group
of multiplicative type and of finite type (the quotient `H / K`), followed by a monomorphism. (SGA also treats any base, if `G` is of finite
presentation.) -/
theorem exists_factorization (u : H ⟶ G) : ∃ (K C : Grp (Over S)) (i : K ⟶ H) (q : H ⟶ C) (w : C ⟶ G), q ≫ w = u ∧ IsKernel i u ∧
    IsMultiplicativeType K ∧ LocallyOfFiniteType K.X.hom ∧ IsKernel i q ∧ IsMultiplicativeType C ∧ LocallyOfFiniteType C.X.hom ∧
      Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ IsAffineHom q.hom.hom.left ∧ MonoOver w (𝟙_ (Over S)) := by
  obtain ⟨K, i, hi⟩ := exists_isKernel u
  have := hi.mono_hom
  have hK := isMultiplicativeType_of_isKernel hH hi
  obtain ⟨hKft, C, q, hq, hC, hCft, q1, q2, q3⟩ := exists_quotient_of_mono hK hH i
  obtain ⟨w, hw⟩ := exists_desc_of_fpqc q u fun T x hx ↦ by
    obtain ⟨y, rfl⟩ := hq.exists_fac x hx
    exact hi.comp_eq_one y
  refine ⟨K, C, i, q, w, hw, hi, hK, hKft, hq, hC, hCft, q1, q2, q3, fun T t y hy ↦ ?_⟩
  obtain ⟨T', k, x, k1, k2, k3, hx⟩ := exists_lift_fpqc q.hom.hom y
  have := epi_of_fpqc k
  have h1 : x ≫ u.hom.hom = 1 := by
    rw [← hw]
    change x ≫ q.hom.hom ≫ w.hom.hom = 1
    rw [← Category.assoc, hx, Category.assoc, hy, MonObj.comp_one]
  obtain ⟨z, rfl⟩ := hi.exists_fac x h1
  rw [← cancel_epi k, MonObj.comp_one, ← hx]
  exact hq.comp_eq_one z

end Theorem

end SGA.SGA3.ExposeIX
