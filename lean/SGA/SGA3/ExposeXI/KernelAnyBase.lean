/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.KernelFactorization
import SGA.SGA3.ExposeXI.LimitModels

/-!
# SGA 3, Exposé IX, 5.5 and 6.8 over any base

Let `u : H ⟶ G` be a homomorphism of group schemes over `S`, with `H` of multiplicative type and of finite type, and `G` separated and of finite
presentation. Nothing is assumed on `S`. The proofs are the ones of `ExposeIX/KernelFactorization` and `ExposeIX/RigiditySeparated` (for locally
noetherian `S`), with IX 5.1 over any base (`ExposeXI/LimitModels`).

* `isMultiplicativeType_of_isKernel_of_finitePresentation`, `exists_factorization_of_finitePresentation`: 6.8.
* `isCentralHom_of_isInvariantSubgroup_of_connected`: 5.5.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G K : Grp (Over S)}

section Split

variable {M : Type u} [CommGroup M]

/-- Let `H` be isomorphic to `D(M)`, with `M` finitely generated, over any scheme `S`, and `G` separated and of finite presentation. Near
every point, the kernel of a homomorphism `u : H ⟶ G` is some `D(M / N)`. -/
lemma exists_opens_kernelIs_of_finitePresentation [Group.FG M] [IsSeparated G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] (e : H ≅ Grp.mk (diagonalizableGroup S M)) (u : H ⟶ G)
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
  obtain ⟨U, hsU, hU⟩ := exists_opens_trivial_of_finitePresentation hj (j ≫ u) s htriv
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

section Kernel

/-- If `H` is isomorphic to `D(M)`, the kernel of `u` is locally diagonalizable. -/
lemma isLocallyDiagonalizable_of_isKernel_of_finitePresentation [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom]
    (hH : IsDiagonalizable H) {u : H ⟶ G} {i : K ⟶ H} (hi : IsKernel i u) : IsLocallyDiagonalizable K := fun s ↦ by
  obtain ⟨M, _, hM⟩ := hH
  have hne : Nonempty S := ⟨s⟩
  have : Group.FG M := IsSplitBy.fg (𝟙 S) (IsSplitBy.baseChange hM (𝟙 S))
  obtain ⟨e⟩ := hM
  obtain ⟨U, N, hsU, hU⟩ := exists_opens_kernelIs_of_finitePresentation e u s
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

variable (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom] [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom]
  {u : H ⟶ G}

include hH in
/-- IX 6.8, first assertion, over any base: the kernel of a homomorphism `u : H ⟶ G`, with `H` of multiplicative type and of finite type, and `G`
separated and of finite presentation, is of multiplicative type. -/
theorem isMultiplicativeType_of_isKernel_of_finitePresentation {i : K ⟶ H} (hi : IsKernel i u) : IsMultiplicativeType K := fun s ↦ by
  obtain ⟨V, f, v, hf, hv, hV⟩ := exists_etale_isDiagonalizable hH s
  have h3 : LocallyOfFinitePresentation ((GroupScheme.baseChange f).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom f))
  have h4 : QuasiCompact ((GroupScheme.baseChange f).obj G).X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom f))
  have h1 : LocallyOfFiniteType ((GroupScheme.baseChange f).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom f))
  have h2 : IsSeparated ((GroupScheme.baseChange f).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom f))
  obtain ⟨O, hvO, hO⟩ := isLocallyDiagonalizable_of_isKernel_of_finitePresentation hV (hi.baseChange f) v
  obtain ⟨U, W, g, h, hU, g1, g2, g3, hgh⟩ := exists_fpqc_of_flat f O v hvO
  refine ⟨U, W, g, hv ▸ hU, g1, g2, g3, ?_⟩
  exact (hO.of_comp' (k := O.ι ≫ f) rfl).of_comp h hgh

include hH in
/-- IX 6.8 over any base: let `u : H ⟶ G` be a homomorphism, with `H` of multiplicative type and of finite type, and `G` separated and of finite
presentation. The kernel `K` of `u` is of multiplicative type and of finite type, and `u` is a faithfully flat and affine homomorphism `q` to a group
of multiplicative type and of finite type (the quotient `H / K`), followed by a monomorphism. -/
theorem exists_factorization_of_finitePresentation (u : H ⟶ G) : ∃ (K C : Grp (Over S)) (i : K ⟶ H) (q : H ⟶ C) (w : C ⟶ G), q ≫ w = u ∧ IsKernel i u ∧
    IsMultiplicativeType K ∧ LocallyOfFiniteType K.X.hom ∧ IsKernel i q ∧ IsMultiplicativeType C ∧ LocallyOfFiniteType C.X.hom ∧
      Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ IsAffineHom q.hom.hom.left ∧ MonoOver w (𝟙_ (Over S)) := by
  obtain ⟨K, i, hi⟩ := exists_isKernel u
  have := hi.mono_hom
  have hK := isMultiplicativeType_of_isKernel_of_finitePresentation hH hi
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

end Kernel

section Invariant

/-- IX 5.5 over any base: let `K` be a group scheme with connected fibres, and `h : H ⟶ K` an invariant subgroup of multiplicative type and of
finite type. Then `H` is central in `K`. (No finiteness of `K` is needed.) -/
theorem isCentralHom_of_isInvariantSubgroup_of_connected
    (hK : ∀ s : S, ConnectedSpace ↑(pullback K.X.hom (S.fromSpecResidueField s)))
    (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (h : H ⟶ K) [Mono h.hom.hom] (hh : IsInvariantSubgroup h) :
    IsCentralHom h := by
  obtain ⟨φ, hφ⟩ := exists_conjSections h hh
  let P : Over S := K.X
  let p : P.left ⟶ S := K.X.hom
  let HP := (GroupScheme.baseChange P.hom).obj H
  have hHP : IsMultiplicativeType HP := hH.baseChange _
  have : LocallyOfFiniteType HP.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom P.hom))
  have haff := hHP.isAffineHom
  have hHPf : LocallyOfFinitePresentation HP.X.hom := hHP.locallyOfFinitePresentation
  have : IsCommMonObj HP.X := hHP.isCommMonObj
  let w : HP ⟶ HP := homOfSectionsOver φ
  have hc (s : P.left) : CentralOver (𝟙 HP) (fibreOver s) := fun T _ x g ↦ mul_comm _ _
  have hcl : IsClopen {s : P.left | AgreeOver (𝟙 HP) w (fibreOver s)} := isClopen_agree_of_finitePresentation hHP fun s _ ↦ hc s
  -- over the unit section, conjugation is trivial
  let e : S ⟶ P.left := (η[K.X]).left
  have he : e ≫ K.X.hom = 𝟙 S := Over.w η[K.X]
  have hone : AgreeOver (𝟙 HP) w (Over.mk e) := fun T t x ↦ by
    refine (GroupScheme.pointsMulEquiv P.hom H.X T).injective ?_
    refine Eq.trans ?_ (comp_homOfSectionsOver φ x).symm
    refine (congrArg (GroupScheme.pointsMulEquiv P.hom H.X T) (Category.comp_id x)).trans ?_
    have hk : (mapHom T : (Over.map P.hom).obj T ⟶ K.X) = 1 := by
      refine Over.OverMorphism.ext ?_
      change T.hom = (toUnit ((Over.map P.hom).obj T)).left ≫ e
      have h1 : T.hom = t.left ≫ e := (Over.w t).symm
      have h2 : (toUnit ((Over.map P.hom).obj T)).left = t.left := by
        have h3 : (toUnit ((Over.map P.hom).obj T)).left = T.hom ≫ K.X.hom :=
          (Category.comp_id _).symm.trans (Over.w (toUnit ((Over.map P.hom).obj T)))
        rw [h3, h1, Category.assoc, he]
        exact Category.comp_id _
      rw [h2, h1]
    rw [← cancel_mono h.hom.hom, hφ, hk, inv_one, _root_.mul_one, _root_.one_mul]
  have huniv (p₀ : P.left) : AgreeOver (𝟙 HP) w (fibreOver p₀) := by
    let s : S := K.X.hom p₀
    let g := pullback.fst K.X.hom (S.fromSpecResidueField s)
    have := hK s
    have hes : K.X.hom (e s) = s := by rw [← Scheme.Hom.comp_apply, he]; rfl
    have hpre (q : P.left) (hq : K.X.hom q = s) : ∃ f, g f = q := by
      obtain ⟨f, hf, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := K.X.hom) (g := S.fromSpecResidueField s) q
        (IsLocalRing.closedPoint (S.residueField s)) (hq.trans (S.fromSpecResidueField_apply s _).symm)
      exact ⟨f, hf⟩
    obtain ⟨f₁, hf₁⟩ := hpre (e s) hes
    obtain ⟨f₀, hf₀⟩ := hpre p₀ rfl
    have h1 : AgreeOver (𝟙 HP) w (fibreOver (e s)) :=
      (agreeOver_fibre_iff (Over.mk e) s).mp (hone.of_hom (Over.homMk (S.fromSpecResidueField s) rfl))
    have h2 : IsClopen (g ⁻¹' {s : P.left | AgreeOver (𝟙 HP) w (fibreOver s)}) := hcl.preimage g.continuous
    have h3 := h2.eq_univ ⟨f₁, by
      change AgreeOver (𝟙 HP) w (fibreOver (g f₁))
      rw [hf₁]
      exact h1⟩
    have h4 : AgreeOver (𝟙 HP) w (fibreOver (g f₀)) := h3.ge (Set.mem_univ f₀)
    rwa [hf₀] at h4
  have hall : AgreeOver (𝟙 HP) w (𝟙_ (Over P.left)) := agreeOver_of_forall_of_finitePresentation hHP (fun s _ ↦ hc s) _ fun p ↦ huniv p
  intro T x g
  let X : Over P.left := overLeft g
  have h1 := hall (toUnit X) (leftPoints H g x)
  have h2 := congrArg (GroupScheme.pointsMulEquiv P.hom H.X X) h1
  have h3 := h2.trans (comp_homOfSectionsOver φ (leftPoints H g x))
  have h4 : GroupScheme.pointsMulEquiv P.hom H.X X (leftPoints H g x) = (overLeftIso g).hom ≫ x := MulEquiv.apply_symm_apply _ _
  have h5 : (mapHom X : (Over.map P.hom).obj X ⟶ K.X) = (overLeftIso g).hom ≫ g := Over.OverMorphism.ext (Category.id_comp _).symm
  have h6 : (overLeftIso g).hom ≫ x = (overLeftIso g).hom ≫ φ.app g x := by
    rw [← φ.app_comp, ← h4, ← h5]
    refine Eq.trans ?_ h3
    exact congrArg (GroupScheme.pointsMulEquiv P.hom H.X X) (Category.comp_id _).symm
  have h7 : x = φ.app g x := (cancel_epi _).mp h6
  have h8 := hφ g x
  rw [← h7] at h8
  exact (eq_mul_inv_iff_mul_eq.mp h8).symm

end Invariant

end SGA.SGA3.ExposeXI
