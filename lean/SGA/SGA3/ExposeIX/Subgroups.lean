/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Quotients

/-!
# SGA 3, Exposé IX, 2.10 and 2.11: subgroups of groups of multiplicative type

Let `G` be a group of multiplicative type and of finite type over `S`. A subgroup of multiplicative type is a monomorphism `h : H ⟶ G`
with `H` of multiplicative type.

* 2.10 a): `isMultiplicativeType_of_isPullback`: the intersection of two subgroups of multiplicative type is of multiplicative type.
* 2.10 b): `isClopen_le`, `isClopen_eq`: the points `s` such that `H_s` is contained in (equal to) `H'_s` form an open and closed subset
  `U`, and `H_U` is contained in (equal to) `H'_U`.
* 2.11: if `G` is diagonalizable (locally diagonalizable, isotrivial, locally isotrivial, quasi-isotrivial), the same is true for `H` and
  `G / H`, locally on `S` in the sense of SGA. For (i), the partition of `S` as printed
  (`exists_partition_isDiagonalizable`): the sets `S_N` where `H_s = D(M / N)_s` are disjoint, since
  `D(M / N)_s ⊆ D(M / N')_s` forces `N' ≤ N` (`le_of_fibreLE_splitSub`, by the point of `D(M / N)` with
  values in `κ(s)[M / N]`). For (ii), the partition when `S` is quasi-compact or locally connected
  (`exists_partition_isIsotrivial`), from a lemma on topological spaces (`exists_isClopen_partition`:
  connected components, or a finite subcover made disjoint).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H H' I K : Grp (Over S)}

section Intersection

variable {h : H ⟶ G} {h' : H' ⟶ G} {a : I ⟶ H} {b : I ⟶ H'}

/-- The intersection of a subgroup with the kernel of `q` is the kernel of the restriction of `q` to the subgroup. -/
lemma isKernel_of_isPullback {C : Grp (Over S)} {q : G ⟶ C} (hI : IsPullback a.hom.hom b.hom.hom h.hom.hom h'.hom.hom)
    (hq : IsKernel h' q) : IsKernel a (h ≫ q) := by
  have := hq.mono_hom
  have hmono : Mono a.hom.hom := ⟨fun x y e ↦ hI.hom_ext e (by
    rw [← cancel_mono h'.hom.hom, Category.assoc, Category.assoc, ← hI.w, reassoc_of% e])⟩
  refine IsKernel.of_points ?_ fun T x hx ↦ ?_
  · change a.hom.hom ≫ h.hom.hom ≫ q.hom.hom = 1
    rw [← Category.assoc, hI.w]
    exact hq.comp_eq_one b.hom.hom
  · obtain ⟨y, hy⟩ := hq.exists_fac (x ≫ h.hom.hom) (by
      rw [Category.assoc]
      exact hx)
    exact ⟨hI.lift x y hy.symm, hI.lift_fst _ _ _⟩

variable (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') (hG : IsMultiplicativeType G) [LocallyOfFiniteType G.X.hom]
  [Mono h.hom.hom] [Mono h'.hom.hom]

include hH hH' hG in
omit [Mono h.hom.hom] in
/-- IX.2.10 a): let `H` and `H'` be subgroups of multiplicative type of a group of multiplicative type and of finite type `G`. The
intersection `H ∩ H'` is of multiplicative type. -/
theorem isMultiplicativeType_of_isPullback (hI : IsPullback a.hom.hom b.hom.hom h.hom.hom h'.hom.hom) : IsMultiplicativeType I := by
  obtain ⟨-, C, q, hq, hC, hCft, -⟩ := exists_quotient_of_mono hH' hG h'
  exact hH.of_isKernel hC (isKernel_of_isPullback hI hq)

omit [LocallyOfFiniteType G.X.hom] [Mono h.hom.hom] in
/-- The inclusion `H ⊆ H'` means that `H ∩ H' ⟶ H` is an isomorphism. -/
lemma isIso_iff_exists_fac (hI : IsPullback a.hom.hom b.hom.hom h.hom.hom h'.hom.hom) :
    IsIso a.hom.hom.left ↔ ∃ w : H.X ⟶ H'.X, w ≫ h'.hom.hom = h.hom.hom := by
  constructor
  · intro h1
    have : IsIso ((Over.forget S).map a.hom.hom) := h1
    have : IsIso a.hom.hom := isIso_of_reflects_iso _ (Over.forget S)
    exact ⟨inv a.hom.hom ≫ b.hom.hom, by rw [Category.assoc, ← hI.w, IsIso.inv_hom_id_assoc]⟩
  · rintro ⟨w, hw⟩
    have e1 : hI.lift (𝟙 _) w (by rw [Category.id_comp, hw]) ≫ a.hom.hom = 𝟙 _ := hI.lift_fst _ _ _
    have e2 : a.hom.hom ≫ hI.lift (𝟙 _) w (by rw [Category.id_comp, hw]) = 𝟙 _ := by
      refine hI.hom_ext ?_ ?_
      · rw [Category.assoc, e1, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hI.lift_snd, Category.id_comp, ← cancel_mono h'.hom.hom, Category.assoc, hw, hI.w]
    have : IsIso a.hom.hom := ⟨_, e2, e1⟩
    exact inferInstanceAs (IsIso ((Over.forget S).map a.hom.hom))

omit [LocallyOfFiniteType G.X.hom] [Mono h.hom.hom] [Mono h'.hom.hom] in
/-- Intersections commute with base change. -/
lemma isPullback_baseChange_inter (hI : IsPullback a.hom.hom b.hom.hom h.hom.hom h'.hom.hom) {T : Scheme.{u}} (f : T ⟶ S) :
    IsPullback ((GroupScheme.baseChange f).map a).hom.hom ((GroupScheme.baseChange f).map b).hom.hom
      ((GroupScheme.baseChange f).map h).hom.hom ((GroupScheme.baseChange f).map h').hom.hom :=
  hI.map (Over.pullback f)

variable (h h') in
/-- The fibre of `H` at `s` is contained in the fibre of `H'` at `s`. -/
def FibreLE (s : S) : Prop := ∃ w : ((GroupScheme.baseChange (S.fromSpecResidueField s)).obj H).X ⟶
  ((GroupScheme.baseChange (S.fromSpecResidueField s)).obj H').X, w ≫ (fibreMap h' s).hom.hom = (fibreMap h s).hom.hom

omit [LocallyOfFiniteType G.X.hom] [Mono h.hom.hom] in
lemma fibreLE_iff (hI : IsPullback a.hom.hom b.hom.hom h.hom.hom h'.hom.hom) (s : S) :
    FibreLE h h' s ↔ IsIso (fibreMap a s).hom.hom.left := by
  have : Mono (fibreMap h' s).hom.hom := inferInstanceAs (Mono ((Over.pullback (S.fromSpecResidueField s)).map h'.hom.hom))
  exact (isIso_iff_exists_fac (isPullback_baseChange_inter hI (S.fromSpecResidueField s))).symm

include hH hH' hG

/-- IX.2.10 b): the points `s` such that `H_s ⊆ H'_s` form an open and closed subset. -/
theorem isClopen_le : IsClopen {s : S | FibreLE h h' s} := by
  have hft := (exists_quotient_of_mono hH hG h).1
  let I : Grp (Over S) := pullback h h'
  have hI : IsPullback (pullback.fst h h').hom.hom (pullback.snd h h').hom.hom h.hom.hom h'.hom.hom :=
    (IsPullback.of_hasPullback h h').map (Grp.forget (Over S))
  have hIm := isMultiplicativeType_of_isPullback hH hH' hG hI
  convert isClopen_isIso hIm hH (pullback.fst h h') using 1
  ext s
  exact fibreLE_iff hI s

/-- IX.2.10 b): if `T ⟶ S` has its image in the subset where `H_s ⊆ H'_s`, then `H_T ⊆ H'_T`. -/
theorem exists_fac_of_forall_fibreLE {T : Scheme.{u}} (f : T ⟶ S) (hT : ∀ t : T, FibreLE h h' (f t)) :
    ∃ w : ((GroupScheme.baseChange f).obj H).X ⟶ ((GroupScheme.baseChange f).obj H').X,
      w ≫ ((GroupScheme.baseChange f).map h').hom.hom = ((GroupScheme.baseChange f).map h).hom.hom := by
  have hft := (exists_quotient_of_mono hH hG h).1
  have hI : IsPullback (pullback.fst h h').hom.hom (pullback.snd h h').hom.hom h.hom.hom h'.hom.hom :=
    (IsPullback.of_hasPullback h h').map (Grp.forget (Over S))
  have hIm := isMultiplicativeType_of_isPullback hH hH' hG hI
  have : Mono ((GroupScheme.baseChange f).map h').hom.hom := inferInstanceAs (Mono ((Over.pullback f).map h'.hom.hom))
  refine (isIso_iff_exists_fac (isPullback_baseChange_inter hI f)).mp ?_
  exact isIso_of_forall_isIso hIm hH (pullback.fst h h') f fun t ↦ (fibreLE_iff hI (f t)).mp (hT t)

/-- IX.2.10 b): the points `s` such that `H_s = H'_s` form an open and closed subset. -/
theorem isClopen_eq : IsClopen {s : S | FibreLE h h' s ∧ FibreLE h' h s} :=
  (isClopen_le hH hH' hG).inter (isClopen_le hH' hH hG)

/-- IX.2.10 b): if `T ⟶ S` has its image in the subset where `H_s = H'_s`, then `H_T = H'_T`. -/
theorem exists_iso_of_forall_fibreEq {T : Scheme.{u}} (f : T ⟶ S) (hT : ∀ t : T, FibreLE h h' (f t) ∧ FibreLE h' h (f t)) :
    ∃ e : (GroupScheme.baseChange f).obj H ≅ (GroupScheme.baseChange f).obj H',
      e.hom ≫ (GroupScheme.baseChange f).map h' = (GroupScheme.baseChange f).map h := by
  obtain ⟨w, hw⟩ := exists_fac_of_forall_fibreLE hH hH' hG f fun t ↦ (hT t).1
  obtain ⟨w', hw'⟩ := exists_fac_of_forall_fibreLE hH' hH hG f fun t ↦ (hT t).2
  have i1 : Mono ((GroupScheme.baseChange f).map h').hom.hom := inferInstanceAs (Mono ((Over.pullback f).map h'.hom.hom))
  have i2 : Mono ((GroupScheme.baseChange f).map h).hom.hom := inferInstanceAs (Mono ((Over.pullback f).map h.hom.hom))
  let e : ((GroupScheme.baseChange f).obj H).X ≅ ((GroupScheme.baseChange f).obj H').X :=
    ⟨w, w', by rw [← cancel_mono ((GroupScheme.baseChange f).map h).hom.hom, Category.assoc, hw', hw, Category.id_comp],
      by rw [← cancel_mono ((GroupScheme.baseChange f).map h').hom.hom, Category.assoc, hw, hw', Category.id_comp]⟩
  have hmon : IsMonHom e.hom := by
    constructor
    · rw [← cancel_mono ((GroupScheme.baseChange f).map h').hom.hom, Category.assoc]
      change _ ≫ w ≫ _ = _
      rw [hw, IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono ((GroupScheme.baseChange f).map h').hom.hom, Category.assoc, Category.assoc]
      change _ ≫ w ≫ _ = (w ⊗ₘ w) ≫ _
      rw [hw, IsMonHom.mul_hom, IsMonHom.mul_hom, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hw]
  exact ⟨Grp.mkIso' e, Grp.hom_ext _ _ hw⟩

end Intersection

section Diagonalizable

/-- The closed subgroup `D(M / N)` of `D(M)`. -/
noncomputable def quotSub (S : Scheme.{u}) {M : Type u} [CommGroup M] (N : Subgroup M) :
    Grp.mk (diagonalizableGroup S (M ⧸ N)) ⟶ Grp.mk (diagonalizableGroup S M) :=
  Grp.ofHom (diagonalizableMap S (QuotientGroup.mk' N))

variable {M : Type u} [CommGroup M]

instance (N : Subgroup M) : Mono (quotSub S N).hom.hom := by
  have : IsClosedImmersion (diagonalizableMap S (QuotientGroup.mk' N)).left :=
    isClosedImmersion_diagonalizableMap S (QuotientGroup.mk'_surjective N)
  have : Mono ((Over.forget S).map (diagonalizableMap S (QuotientGroup.mk' N))) :=
    inferInstanceAs (Mono (diagonalizableMap S (QuotientGroup.mk' N)).left)
  exact (Over.forget S).mono_of_mono_map this

variable (e : G ≅ Grp.mk (diagonalizableGroup S M))

/-- The subgroup `D(M / N)` of a group isomorphic to `D(M)`. -/
noncomputable def splitSub (N : Subgroup M) : Grp.mk (diagonalizableGroup S (M ⧸ N)) ⟶ G := quotSub S N ≫ e.inv

lemma mono_splitSub (N : Subgroup M) : Mono (splitSub e N).hom.hom := by
  have : IsIso e.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e.symm).hom)
  exact inferInstanceAs (Mono ((quotSub S N).hom.hom ≫ e.inv.hom.hom))

end Diagonalizable

section Points

/-- A monomorphism becomes an isomorphism over `T₁` if the points with values in the `T₁`-schemes lift. -/
lemma isIso_baseChange_of_points {a : I ⟶ H} [Mono a.hom.hom] {T₁ : Scheme.{u}} (k : T₁ ⟶ S)
    (hp : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ Over.mk k) (x : Z ⟶ H.X), ∃ y : Z ⟶ I.X, y ≫ a.hom.hom = x) :
    IsIso ((GroupScheme.baseChange k).map a).hom.hom.left := by
  let Y : Over T₁ := (Over.pullback k).obj H.X
  let Z : Over S := (Over.map k).obj Y
  let x : Z ⟶ H.X := GroupScheme.pointsMulEquiv k H.X Y (𝟙 Y)
  obtain ⟨y, hy⟩ := hp (Over.homMk Y.hom rfl : Z ⟶ Over.mk k) x
  let y' : Y ⟶ (Over.pullback k).obj I.X := (GroupScheme.pointsMulEquiv k I.X Y).symm y
  have h1 : y' ≫ (Over.pullback k).map a.hom.hom = 𝟙 Y := by
    refine (GroupScheme.pointsMulEquiv k H.X Y).injective ?_
    refine (GroupScheme.pointsMulEquiv_comp_map k a y').trans ?_
    exact (congrArg (· ≫ a.hom.hom) (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv k I.X Y) y)).trans hy
  have hm : Mono ((Over.pullback k).map a.hom.hom) := inferInstance
  have h2 : (Over.pullback k).map a.hom.hom ≫ y' = 𝟙 _ := by
    rw [← cancel_mono ((Over.pullback k).map a.hom.hom), Category.assoc, h1, Category.comp_id, Category.id_comp]
  have : IsIso ((Over.pullback k).map a.hom.hom) := ⟨y', h2, h1⟩
  exact inferInstanceAs (IsIso ((Over.forget T₁).map ((Over.pullback k).map a.hom.hom)))

/-- The points of `D_S(M)` as characters, computed over `T` or over `S`. -/
lemma pointCharEquiv_baseChange {M : Type u} [CommGroup M] {T Z : Over S} (t : Z ⟶ T) (z : Z ⟶ diagonalizableGroup S M) :
    pointCharEquiv (H := Grp.mk (diagonalizableGroup S M)) (baseChangeDiagonalizableGroupIso T.hom) t z =
      diagonalizableGroupPoints Z z := by
  have h1 := diagonalizableGroupPoints_baseChange T.hom (leftPoints (Grp.mk (diagonalizableGroup S M)) t z)
  refine h1.trans ?_
  have h2 : GroupScheme.pointsMulEquiv T.hom (diagonalizableGroup S M) (overLeft t)
      (leftPoints (Grp.mk (diagonalizableGroup S M)) t z) = (overLeftIso t).hom ≫ z := MulEquiv.apply_symm_apply _ _
  refine (congrArg (diagonalizableGroupPoints _) h2).trans ((diagonalizableGroupPoints_comp _ _).trans ?_)
  refine MonoidHom.ext fun m ↦ Units.ext ?_
  change ((overLeftIso t).hom.left.appTop.hom) ((diagonalizableGroupPoints Z z m : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤)) = _
  have h3 : (overLeftIso t).hom.left = 𝟙 Z.left := rfl
  rw [h3]
  simp

/-- Let `h : H ⟶ G` be a monomorphism, `e : G ≅ D(M)`, and suppose that `H` is isomorphic to `D(M')` over a connected `S`-scheme `T`.
There is a surjective homomorphism `v : M →* M'` such that, over `T`, `h` sends the character `ψ` of `M'` to `ψ ∘ v`. -/
theorem exists_surjective_points {M M' : Type u} [CommGroup M] [CommGroup M'] (e : G ≅ Grp.mk (diagonalizableGroup S M)) (h : H ⟶ G)
    [Mono h.hom.hom] (T : Over S) [ConnectedSpace T.left]
    (α : (GroupScheme.baseChange T.hom).obj H ≅ Grp.mk (diagonalizableGroup T.left M')) :
    ∃ v : M →* M', Function.Surjective v ∧ ∀ ⦃Z : Over S⦄ (t : Z ⟶ T) (x : Z ⟶ H.X),
      diagonalizableGroupPoints Z (x ≫ h.hom.hom ≫ e.hom.hom.hom) = (pointCharEquiv α t x).comp v := by
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S M)
  let e' : (GroupScheme.baseChange T.hom).obj D ≅ Grp.mk (diagonalizableGroup T.left M) := baseChangeDiagonalizableGroupIso T.hom
  let v : M →* M' := (charEquiv α (𝟙 T)).symm.toMonoidHom.comp ((charsMap (sectionOf T (h ≫ e.hom))).comp (charOf e' (𝟙 T)))
  have hv (m : M) : charOf α (𝟙 T) (v m) = charsMap (sectionOf T (h ≫ e.hom)) (charOf e' (𝟙 T) m) :=
    MulEquiv.apply_symm_apply (charEquiv α (𝟙 T)) _
  have key ⦃Z : Over S⦄ (t : Z ⟶ T) (x : Z ⟶ H.X) :
      diagonalizableGroupPoints Z (x ≫ h.hom.hom ≫ e.hom.hom.hom) = (pointCharEquiv α t x).comp v := by
    refine MonoidHom.ext fun m ↦ ?_
    have h1 := congrArg (fun χ : Chars H T ↦ χ.app t x) (hv m)
    rw [charOf_app, charsMap_app, charOf_app, Category.comp_id, sectionOf_app] at h1
    rw [MonoidHom.comp_apply, h1, ← pointCharEquiv_baseChange t]
    rfl
  refine ⟨v, ?_, key⟩
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T.left)
  refine surjective_of_injective_characterFunctorMap (S := T.left) fun Y χ χ' hχ ↦ ?_
  let Z : Over S := (Over.map T.hom).obj Y.unop
  let t : Z ⟶ T := Over.homMk Y.unop.hom rfl
  let c : M' →* Γ(Z.left, ⊤)ˣ := χ
  let c' : M' →* Γ(Z.left, ⊤)ˣ := χ'
  have hc : c.comp v = c'.comp v := hχ
  have h1 (d : M' →* Γ(Z.left, ⊤)ˣ) : diagonalizableGroupPoints Z ((pointCharEquiv α t).symm d ≫ h.hom.hom ≫ e.hom.hom.hom) = d.comp v := by
    rw [key t, MulEquiv.apply_symm_apply]
  have h2 : (pointCharEquiv α t).symm c ≫ h.hom.hom ≫ e.hom.hom.hom = (pointCharEquiv α t).symm c' ≫ h.hom.hom ≫ e.hom.hom.hom :=
    (diagonalizableGroupPoints Z).injective ((h1 c).trans (hc.trans (h1 c').symm))
  have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  have : Mono (h.hom.hom ≫ e.hom.hom.hom) := inferInstance
  exact (pointCharEquiv α t).symm.injective ((cancel_mono (h.hom.hom ≫ e.hom.hom.hom)).mp h2)

end Points

section Fibres

variable {M : Type u} [CommGroup M] (e : G ≅ Grp.mk (diagonalizableGroup S M)) (h : H ⟶ G) [Mono h.hom.hom]

omit [Mono h.hom.hom] in
/-- The points of `D(M / N)` in `G ≅ D(M)` are the characters which are trivial on `N`. -/
lemma exists_comp_splitSub_iff (N : Subgroup M) {Z : Over S} (z : Z ⟶ G.X) :
    (∃ y, y ≫ (splitSub e N).hom.hom = z) ↔ ∀ n ∈ N, diagonalizableGroupPoints Z (z ≫ e.hom.hom.hom) n = 1 := by
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
  have he' : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  constructor
  · rintro ⟨y, rfl⟩ n hn
    have h1 : (y ≫ (splitSub e N).hom.hom) ≫ e.hom.hom.hom = y ≫ diagonalizableMap S (QuotientGroup.mk' N) := by
      change (y ≫ diagonalizableMap S (QuotientGroup.mk' N) ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = _
      rw [Category.assoc, Category.assoc, he]
      exact congrArg (y ≫ ·) (Category.comp_id _)
    rw [h1, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_apply]
    have : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [this, map_one]
  · intro hz
    let χ : M ⧸ N →* Γ(Z.left, ⊤)ˣ := QuotientGroup.lift N (diagonalizableGroupPoints Z (z ≫ e.hom.hom.hom)) hz
    let y : Z ⟶ diagonalizableGroup S (M ⧸ N) := (diagonalizableGroupPoints Z).symm χ
    have hy : y ≫ diagonalizableMap S (QuotientGroup.mk' N) = z ≫ e.hom.hom.hom := by
      refine (diagonalizableGroupPoints Z).injective ?_
      rw [diagonalizableGroupPoints_diagonalizableMap, MulEquiv.apply_symm_apply]
      rfl
    refine ⟨y, ?_⟩
    change y ≫ diagonalizableMap S (QuotientGroup.mk' N) ≫ e.inv.hom.hom = z
    rw [reassoc_of% hy, he', Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- IX.2.11 (i): every fibre of a subgroup of multiplicative type of `D(M)` is the fibre of some `D(M / N)`. -/
theorem exists_fibre_eq (hH : IsMultiplicativeType H) (s : S) :
    ∃ N : Subgroup M, FibreLE h (splitSub e N) s ∧ FibreLE (splitSub e N) h s := by
  obtain ⟨U, S', f, hs, _, _, _, M', _, hM'⟩ := hH s
  obtain ⟨y, hy⟩ := f.surjective ⟨s, hs⟩
  let k : Spec (S'.residueField y) ⟶ S := S'.fromSpecResidueField y ≫ f ≫ U.ι
  have hsplit : IsSplitBy ((GroupScheme.baseChange k).obj H) M' := IsSplitBy.of_comp (f := f ≫ U.ι) hM' (S'.fromSpecResidueField y) rfl
  obtain ⟨α⟩ := hsplit
  let T : Over S := Over.mk k
  have hT : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace (PrimeSpectrum (S'.residueField y)))
  obtain ⟨v, hv, hpts⟩ := exists_surjective_points e h T α
  have hk : k (IsLocalRing.closedPoint (S'.residueField y)) = s := by
    have h1 : k (IsLocalRing.closedPoint (S'.residueField y)) = U.ι (f y) := by
      change (S'.fromSpecResidueField y ≫ f ≫ U.ι) _ = _
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [h1, hy]
    rfl
  have := mono_splitSub e v.ker
  -- inclusions of fibres can be checked on points over `T`
  have key {A B : Grp (Over S)} (a : A ⟶ G) (b : B ⟶ G) [Mono a.hom.hom] [Mono b.hom.hom]
      (hab : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T) (x : Z ⟶ A.X), ∃ y : Z ⟶ B.X, y ≫ b.hom.hom = x ≫ a.hom.hom) : FibreLE a b s := by
    have hI : IsPullback (pullback.fst a b).hom.hom (pullback.snd a b).hom.hom a.hom.hom b.hom.hom :=
      (IsPullback.of_hasPullback a b).map (Grp.forget (Over S))
    have hmono : Mono (pullback.fst a b).hom.hom := ⟨fun x y e ↦ hI.hom_ext e (by
      rw [← cancel_mono b.hom.hom, Category.assoc, Category.assoc, ← hI.w, reassoc_of% e])⟩
    rw [fibreLE_iff hI, ← hk]
    refine (fibreMap_iff (P := MorphismProperty.isomorphisms Scheme.{u}) (pullback.fst a b) k _).mpr ?_
    refine baseChange_left (P := MorphismProperty.isomorphisms Scheme.{u}) _ _ ?_
    refine isIso_baseChange_of_points k fun Z t x ↦ ?_
    obtain ⟨y, hy⟩ := hab t x
    exact ⟨hI.lift x y hy.symm, hI.lift_fst _ _ _⟩
  refine ⟨v.ker, key h (splitSub e v.ker) fun Z t x ↦ ?_, key (splitSub e v.ker) h fun Z t y ↦ ?_⟩
  · refine (exists_comp_splitSub_iff e v.ker (x ≫ h.hom.hom)).mpr fun n hn ↦ ?_
    rw [Category.assoc, hpts t x, MonoidHom.comp_apply, show v n = 1 from hn, map_one]
  · have hn := (exists_comp_splitSub_iff e v.ker (y ≫ (splitSub e v.ker).hom.hom)).mp ⟨y, rfl⟩
    let χ := diagonalizableGroupPoints Z ((y ≫ (splitSub e v.ker).hom.hom) ≫ e.hom.hom.hom)
    let ψ : M' →* Γ(Z.left, ⊤)ˣ := (QuotientGroup.lift v.ker χ hn).comp (QuotientGroup.quotientKerEquivOfSurjective v hv).symm.toMonoidHom
    have hψ : ψ.comp v = χ := by
      refine MonoidHom.ext fun m ↦ ?_
      have h1 : (QuotientGroup.quotientKerEquivOfSurjective v hv).symm (v m) = QuotientGroup.mk m :=
        (MulEquiv.symm_apply_eq _).mpr rfl
      change QuotientGroup.lift v.ker χ hn ((QuotientGroup.quotientKerEquivOfSurjective v hv).symm (v m)) = χ m
      rw [h1]
      rfl
    refine ⟨(pointCharEquiv α t).symm ψ, ?_⟩
    have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
    rw [← cancel_mono e.hom.hom.hom]
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [Category.assoc, hpts t, MulEquiv.apply_symm_apply, hψ]

end Fibres

section FibreInclusions

variable {H'' : Grp (Over S)}

/-- The inclusions of fibres compose. -/
lemma FibreLE.trans {h : H ⟶ G} {h' : H' ⟶ G} {h'' : H'' ⟶ G} {s : S} (h₁ : FibreLE h h' s)
    (h₂ : FibreLE h' h'' s) : FibreLE h h'' s := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  exact ⟨w₁ ≫ w₂, by rw [Category.assoc, hw₂, hw₁]⟩

/-- If the fibre of `H` at `s` is contained in that of `H'`, the points of `H` over `κ(s)`
factor through `H'`. -/
lemma FibreLE.exists_fac {h : H ⟶ G} {h' : H' ⟶ G} {s : S} (hle : FibreLE h h' s)
    (Y : Over (Spec (S.residueField s))) (y : (Over.map (S.fromSpecResidueField s)).obj Y ⟶ H.X) :
    ∃ z : (Over.map (S.fromSpecResidueField s)).obj Y ⟶ H'.X, z ≫ h'.hom.hom = y ≫ h.hom.hom := by
  obtain ⟨w, hw⟩ := hle
  let k := S.fromSpecResidueField s
  let y' := (pointsMulEquiv k H.X Y).symm y
  have key : (y' ≫ w) ≫ (Over.pullback k).map h'.hom.hom = y' ≫ (Over.pullback k).map h.hom.hom :=
    (Category.assoc _ _ _).trans (congrArg (y' ≫ ·) hw)
  refine ⟨pointsMulEquiv k H'.X Y (y' ≫ w), ?_⟩
  calc pointsMulEquiv k H'.X Y (y' ≫ w) ≫ h'.hom.hom
      = pointsMulEquiv k G.X Y ((y' ≫ w) ≫ (Over.pullback k).map h'.hom.hom) :=
        (pointsMulEquiv_comp_map k h' (y' ≫ w)).symm
    _ = pointsMulEquiv k G.X Y (y' ≫ (Over.pullback k).map h.hom.hom) := by rw [key]
    _ = pointsMulEquiv k H.X Y y' ≫ h.hom.hom := pointsMulEquiv_comp_map k h y'
    _ = y ≫ h.hom.hom := by rw [MulEquiv.apply_symm_apply]


/-- IX.2.11 (i): if the fibre at `s` of `D(M / N)` is contained in that of `D(M / N')`, then
`N' ≤ N`. The point of `D(M / N)` with values in `κ(s)[M / N]` given by `M / N → κ(s)[M / N]ˣ`
factors through `D(M / N')`, so it kills `N'`. -/
lemma le_of_fibreLE_splitSub {M : Type u} [CommGroup M] (e : G ≅ Grp.mk (diagonalizableGroup S M))
    {N N' : Subgroup M} {s : S} (hle : FibreLE (splitSub e N) (splitSub e N') s) : N' ≤ N := by
  classical
  let K := S.residueField s
  let R : CommRingCat := .of (MonoidAlgebra K (M ⧸ N))
  let Y : Over (Spec K) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K (M ⧸ N)))))
  let Z := (Over.map (S.fromSpecResidueField s)).obj Y
  let χ : M ⧸ N →* Γ(Z.left, ⊤)ˣ :=
    (Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom).comp
      (MonoidAlgebra.of K (M ⧸ N)).toHomUnits
  let y : Z ⟶ (Grp.mk (diagonalizableGroup S (M ⧸ N))).X := (diagonalizableGroupPoints Z).symm χ
  obtain ⟨z, hz⟩ := hle.exists_fac Y y
  have hall := (exists_comp_splitSub_iff e N' (y ≫ (splitSub e N).hom.hom)).1 ⟨z, hz⟩
  intro n hn
  have h1 := hall n hn
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
  have h2 : (y ≫ (splitSub e N).hom.hom) ≫ e.hom.hom.hom =
      y ≫ diagonalizableMap S (QuotientGroup.mk' N) := by
    change (y ≫ diagonalizableMap S (QuotientGroup.mk' N) ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = _
    rw [Category.assoc, Category.assoc, he]
    exact congrArg (y ≫ ·) (Category.comp_id _)
  rw [h2, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_apply,
    MulEquiv.apply_symm_apply] at h1
  have h3 : MonoidAlgebra.of K (M ⧸ N) (QuotientGroup.mk' N n) = MonoidAlgebra.of K (M ⧸ N) 1 := by
    have := congrArg (fun v : Γ(Z.left, ⊤)ˣ ↦ (Scheme.ΓSpecIso R).hom.hom (v : Γ(Z.left, ⊤))) h1
    simp [χ] at this
    exact this.trans (map_one _).symm
  exact (QuotientGroup.eq_one_iff n).1 (MonoidAlgebra.of_injective h3)

end FibreInclusions

section Partitions

open Set in
/-- If every point has an open and closed neighbourhood with a property `P` inherited by smaller
sets, and `X` is compact or locally connected, then `X` is partitioned into open and closed sets
with the property `P`. -/
theorem exists_isClopen_partition {X : Type*} [TopologicalSpace X] (P : Set X → Prop)
    (hP : ∀ x, ∃ U, IsClopen U ∧ x ∈ U ∧ P U)
    (hmono : ∀ ⦃U V⦄, IsClopen U → IsClopen V → V ⊆ U → P U → P V)
    (hX : CompactSpace X ∨ LocallyConnectedSpace X) :
    ∃ Q : Set (Set X), (∀ V ∈ Q, IsClopen V ∧ P V) ∧ Q.PairwiseDisjoint id ∧ ⋃₀ Q = Set.univ := by
  choose U hU hxU hPU using hP
  rcases hX with hX | hX
  · rcases isEmpty_or_nonempty X with hX0 | ⟨⟨x₀⟩⟩
    · exact ⟨∅, by simp, by simp, by simp [eq_empty_of_isEmpty]⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hU x).isOpen)
      (fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩)
    classical
    let g : ℕ → X := fun n ↦ if h : n < t.card then t.equivFin.symm ⟨n, h⟩ else x₀
    let f : ℕ → Set X := fun n ↦ if n < t.card then U (g n) else ∅
    have hfU (n : ℕ) : f n ⊆ U (g n) := by
      by_cases h : n < t.card <;> simp [f, h]
    have hfc (n : ℕ) : IsClopen (f n) := by
      by_cases h : n < t.card
      · simp only [f, h, ↓reduceIte]; exact hU _
      · simp only [f, h, ↓reduceIte]; exact isClopen_empty
    refine ⟨Set.range (disjointed f), ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      have hc := disjointedRec (fun _ i ht ↦ ht.diff (hfc i)) (hfc n)
      exact ⟨hc, hmono (hU _) hc ((disjointed_subset f n).trans (hfU n)) (hPU _)⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact disjoint_disjointed f (fun h ↦ hij (congrArg _ h))
    · rw [sUnion_range, iUnion_disjointed, eq_univ_iff_forall]
      intro x
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
      have h : (t.equivFin ⟨y, hy⟩ : ℕ) < t.card := (t.equivFin ⟨y, hy⟩).2
      simpa [f, g, h] using hxy
  · refine ⟨Set.range connectedComponent, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨isClopen_connectedComponent, hmono (hU x) isClopen_connectedComponent
        ((hU x).connectedComponent_subset (hxU x)) (hPU x)⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact (connectedComponent_disjoint hxy)
    · exact sUnion_eq_univ_iff.2 fun x ↦ ⟨_, ⟨x, rfl⟩, mem_connectedComponent⟩

/-- Being isotrivial is invariant under isomorphism. -/
lemma IsIsotrivial.of_iso' (h : IsIsotrivial G) (e : H ≅ G) : IsIsotrivial H := by
  obtain ⟨S', f, h1, h2, h3, hD⟩ := h
  exact ⟨S', f, h1, h2, h3, hD.of_iso ((GroupScheme.baseChange f).mapIso e)⟩

/-- Being isotrivial over an open subset passes to smaller open subsets. -/
lemma isIsotrivial_restrict {A : Grp (Over S)} {U V : S.Opens} (hVU : V ≤ U)
    (h : IsIsotrivial ((GroupScheme.baseChange U.ι).obj A)) :
    IsIsotrivial ((GroupScheme.baseChange V.ι).obj A) := by
  have e : S.homOfLE hVU ≫ U.ι = V.ι := Scheme.homOfLE_ι _ _
  have h1 := (h.baseChange (S.homOfLE hVU)).of_iso' (baseChangeComp U.ι (S.homOfLE hVU) A)
  rwa [e] at h1

end Partitions

section Proposition211

/-- The quotient of a group by `D(M / N)` is isomorphic to `D(N)`. -/
lemma nonempty_iso_quotient {M : Type u} [CommGroup M] (N : Subgroup M) (e : G ≅ Grp.mk (diagonalizableGroup S M)) {q : G ⟶ K}
    [Flat q.hom.hom.left] [Surjective q.hom.hom.left] [QuasiCompact q.hom.hom.left]
    (hq : ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), x ≫ q.hom.hom = 1 ↔ ∃ y, y ≫ (splitSub e N).hom.hom = x) :
    Nonempty (K ≅ Grp.mk (diagonalizableGroup S N)) := by
  let d : Grp.mk (diagonalizableGroup S M) ⟶ Grp.mk (diagonalizableGroup S N) := Grp.ofHom (diagonalizableMap S N.subtype)
  have hd (p : MorphismProperty Scheme.{u}) [p.RespectsIso] (h : p (diagonalizableMap S N.subtype).left) :
      p (e.hom ≫ d).hom.hom.left :=
    (hom_left_iff_of_iso p e (Iso.refl _) (congrArg (e.hom ≫ ·) (Category.comp_id d).symm)).mpr h
  have i1 : Flat (e.hom ≫ d).hom.hom.left := by
    have := flat_diagonalizableMap S (u := N.subtype) (Subgroup.subtype_injective N)
    have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).hom)
    exact inferInstanceAs (Flat (e.hom.hom.hom.left ≫ (diagonalizableMap S N.subtype).left))
  have i2 : Surjective (e.hom ≫ d).hom.hom.left := hd @Surjective (surjective_diagonalizableMap S (Subgroup.subtype_injective N))
  have i3 : QuasiCompact (e.hom ≫ d).hom.hom.left := by
    have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).hom)
    exact inferInstanceAs (QuasiCompact (e.hom.hom.hom.left ≫ (diagonalizableMap S N.subtype).left))
  obtain ⟨j, -⟩ := exists_iso_of_fpqc q (e.hom ≫ d) fun T x ↦ by
    rw [hq, exists_comp_splitSub_iff]
    have h1 : x ≫ (e.hom ≫ d).hom.hom = (x ≫ e.hom.hom.hom) ≫ diagonalizableMap S N.subtype := (Category.assoc _ _ _).symm
    rw [h1]
    constructor
    · intro h
      refine (diagonalizableGroupPoints T).injective ?_
      rw [diagonalizableGroupPoints_diagonalizableMap, map_one]
      exact MonoidHom.ext fun n ↦ h n n.2
    · intro h n hn
      have h2 := congrArg (diagonalizableGroupPoints T) h
      rw [diagonalizableGroupPoints_diagonalizableMap, map_one] at h2
      exact DFunLike.congr_fun h2 ⟨n, hn⟩
  exact ⟨j⟩

/-- A group scheme which is diagonalizable over the whole base, seen as an open subset. -/
lemma isDiagonalizable_of_top {A : Grp (Over S)} {U : S.Opens} (hU : (U : Set S) = Set.univ)
    (hA : IsDiagonalizable ((GroupScheme.baseChange U.ι).obj A)) : IsDiagonalizable A := by
  have e : U = ⊤ := TopologicalSpace.Opens.ext hU
  subst e
  obtain ⟨M, _, hM⟩ := hA
  have h1 : S.topIso.inv ≫ (⊤ : S.Opens).ι = 𝟙 S := S.topIso.inv_hom_id
  exact ⟨M, inferInstance, isSplitBy_baseChange_id_iff.mp (IsSplitBy.of_comp hM S.topIso.inv h1)⟩

variable (hH : IsMultiplicativeType H) (h : H ⟶ G) [Mono h.hom.hom] {q : G ⟶ K} (hq : IsKernel h q) [Flat q.hom.hom.left]
  [Surjective q.hom.hom.left] [QuasiCompact q.hom.hom.left]

include hH hq

omit [Mono h.hom.hom] in
set_option backward.isDefEq.respectTransparency.types false in
/-- IX.2.11 (i): let `G` be isomorphic to `D_S(M)`, `H` a subgroup of multiplicative type of `G` and
`q : G ⟶ K` a faithfully flat and quasi-compact homomorphism with kernel `H`. Over an open subset `U`
of `S` at whose points the fibres of `H` are those of `D(M / N)`, `H` and `K` are diagonalizable. -/
theorem isDiagonalizable_of_forall_fibreEq {M : Type u} [CommGroup M] [Group.FG M]
    (e : G ≅ Grp.mk (diagonalizableGroup S M)) (N : Subgroup M) (U : S.Opens)
    (hU : ∀ t ∈ U, FibreLE h (splitSub e N) t ∧ FibreLE (splitSub e N) h t) :
    IsDiagonalizable ((GroupScheme.baseChange U.ι).obj H) ∧
      IsDiagonalizable ((GroupScheme.baseChange U.ι).obj K) := by
  have := hq.mono_hom
  have hGm : IsMultiplicativeType G := (isMultiplicativeType_diagonalizableGroup S M).of_iso e
  have hGft : LocallyOfFiniteType G.X.hom :=
    (hom_iff_of_iso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) e).mpr
      (inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S M).hom))
  have hm := mono_splitSub e N
  have hNm : IsMultiplicativeType (Grp.mk (diagonalizableGroup S (M ⧸ N))) :=
    isMultiplicativeType_diagonalizableGroup S (M ⧸ N)
  obtain ⟨j, hj⟩ := exists_iso_of_forall_fibreEq (h := h) (h' := splitSub e N) hH hNm hGm U.ι fun t ↦ hU t.1 t.2
  refine ⟨⟨M ⧸ N, inferInstance, ⟨j ≪≫ baseChangeDiagonalizableGroupIso U.ι⟩⟩, N, inferInstance, ?_⟩
  -- the quotient
  let eU : (GroupScheme.baseChange U.ι).obj G ≅ Grp.mk (diagonalizableGroup U M) :=
    (GroupScheme.baseChange U.ι).mapIso e ≪≫ baseChangeDiagonalizableGroupIso U.ι
  let qU : (GroupScheme.baseChange U.ι).obj G ⟶ (GroupScheme.baseChange U.ι).obj K := (GroupScheme.baseChange U.ι).map q
  have i1 : Flat qU.hom.hom.left := baseChange_left (P := @Flat) q U.ι inferInstance
  have i2 : Surjective qU.hom.hom.left := baseChange_left (P := @Surjective) q U.ι inferInstance
  have i3 : QuasiCompact qU.hom.hom.left := baseChange_left (P := @QuasiCompact) q U.ι inferInstance
  have hsub : (baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).inv ≫ (GroupScheme.baseChange U.ι).map (splitSub e N) =
      splitSub eU N := by
    have h1 := baseChange_map_diagonalizableMap (M := M ⧸ N) (N := M) U.ι (QuotientGroup.mk' N)
    rw [Iso.inv_comp_eq]
    change (GroupScheme.baseChange U.ι).map (Grp.ofHom (diagonalizableMap S (QuotientGroup.mk' N)) ≫ e.inv) =
      _ ≫ Grp.ofHom (diagonalizableMap U (QuotientGroup.mk' N)) ≫ (baseChangeDiagonalizableGroupIso U.ι).inv ≫
        (GroupScheme.baseChange U.ι).map e.inv
    rw [Functor.map_comp, h1]
    simp only [Category.assoc]
  refine nonempty_iso_quotient N eU (q := qU) fun T x ↦ ?_
  have hk : IsKernel ((GroupScheme.baseChange U.ι).map h) qU := hq.baseChange U.ι
  rw [← hsub]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := hk.exists_fac x hx
    refine ⟨y ≫ j.hom.hom.hom ≫ (baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).hom.hom.hom, ?_⟩
    have h2 : (baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).hom.hom.hom ≫
        ((baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).inv ≫ (GroupScheme.baseChange U.ι).map (splitSub e N)).hom.hom =
        ((GroupScheme.baseChange U.ι).map (splitSub e N)).hom.hom :=
      congr(($((baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).hom_inv_id_assoc
        ((GroupScheme.baseChange U.ι).map (splitSub e N)))).hom.hom)
    have h3 : j.hom.hom.hom ≫ ((GroupScheme.baseChange U.ι).map (splitSub e N)).hom.hom =
      ((GroupScheme.baseChange U.ι).map h).hom.hom := congr(($hj).hom.hom)
    rw [Category.assoc, Category.assoc, h2, h3]
  · rintro ⟨y, rfl⟩
    have h3 : ((GroupScheme.baseChange U.ι).map (splitSub e N)).hom.hom =
        j.inv.hom.hom ≫ ((GroupScheme.baseChange U.ι).map h).hom.hom := by
      have : (GroupScheme.baseChange U.ι).map (splitSub e N) = j.inv ≫ (GroupScheme.baseChange U.ι).map h := by
        rw [← hj, Iso.inv_hom_id_assoc]
      exact congr(($this).hom.hom)
    have h4 : y ≫ ((baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).inv ≫ (GroupScheme.baseChange U.ι).map (splitSub e N)).hom.hom =
        (y ≫ (baseChangeDiagonalizableGroupIso (M := M ⧸ N) U.ι).inv.hom.hom ≫ j.inv.hom.hom) ≫
          ((GroupScheme.baseChange U.ι).map h).hom.hom := by
      rw [Category.assoc, Category.assoc, ← h3]
      rfl
    rw [h4]
    exact hk.comp_eq_one _

omit [Mono h.hom.hom] in
set_option backward.isDefEq.respectTransparency.types false in
/-- IX.2.11 (i): let `G` be isomorphic to `D_S(M)`, with `M` finitely generated, `H` a subgroup of multiplicative type of `G` and
`q : G ⟶ K` a faithfully flat and quasi-compact homomorphism with kernel `H`. Every point of `S` has an open and closed neighbourhood
over which `H` and `K` are diagonalizable. (SGA: there is a partition of `S` into open and closed subsets with this property. The subsets
are the sets where `H_s` is the fibre of a given `D(M / N)`.) -/
theorem exists_isClopen_isDiagonalizable {M : Type u} [CommGroup M] [Group.FG M] (hG : IsSplitBy G M) (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ IsClopen (U : Set S) ∧ IsDiagonalizable ((GroupScheme.baseChange U.ι).obj H) ∧
      IsDiagonalizable ((GroupScheme.baseChange U.ι).obj K) := by
  obtain ⟨e⟩ := hG
  have := hq.mono_hom
  have hGm : IsMultiplicativeType G := (isMultiplicativeType_diagonalizableGroup S M).of_iso e
  have hGft : LocallyOfFiniteType G.X.hom :=
    (hom_iff_of_iso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) e).mpr
      (inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S M).hom))
  obtain ⟨N, hN⟩ := exists_fibre_eq e h hH s
  have hm := mono_splitSub e N
  have hNm : IsMultiplicativeType (Grp.mk (diagonalizableGroup S (M ⧸ N))) :=
    isMultiplicativeType_diagonalizableGroup S (M ⧸ N)
  have hcl := isClopen_eq (h := h) (h' := splitSub e N) hH hNm hGm
  let U : S.Opens := ⟨{t | FibreLE h (splitSub e N) t ∧ FibreLE (splitSub e N) h t}, hcl.isOpen⟩
  exact ⟨U, hN, hcl, isDiagonalizable_of_forall_fibreEq hH h hq e N U fun _ ht ↦ ht⟩

omit [Mono h.hom.hom] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **IX.2.11 (i)** as printed: let `G` be isomorphic to `D_S(M)`, with `M` finitely generated, `H` a
subgroup of multiplicative type of `G` and `q : G ⟶ K` a faithfully flat and quasi-compact
homomorphism with kernel `H`. There is a partition of `S` into open and closed subsets `S_N`, indexed
by the subgroups `N` of `M` (`S_N` is the set where `H_s` is the fibre of `D(M / N)`), over each of
which `H` and `K` are diagonalizable. -/
theorem exists_partition_isDiagonalizable {M : Type u} [CommGroup M] [Group.FG M]
    (hG : IsSplitBy G M) :
    ∃ U : Subgroup M → S.Opens, (∀ N, IsClopen (U N : Set S)) ∧
      Pairwise (fun N N' ↦ Disjoint (U N : Set S) (U N')) ∧ (∀ s, ∃ N, s ∈ U N) ∧
      ∀ N, IsDiagonalizable ((GroupScheme.baseChange (U N).ι).obj H) ∧
        IsDiagonalizable ((GroupScheme.baseChange (U N).ι).obj K) := by
  obtain ⟨e⟩ := hG
  have := hq.mono_hom
  have hGm : IsMultiplicativeType G := (isMultiplicativeType_diagonalizableGroup S M).of_iso e
  have hGft : LocallyOfFiniteType G.X.hom :=
    (hom_iff_of_iso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) e).mpr
      (inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S M).hom))
  have hcl (N : Subgroup M) :
      IsClopen {t | FibreLE h (splitSub e N) t ∧ FibreLE (splitSub e N) h t} := by
    have := mono_splitSub e N
    exact isClopen_eq hH (isMultiplicativeType_diagonalizableGroup S (M ⧸ N)) hGm
  let U (N : Subgroup M) : S.Opens :=
    ⟨{t | FibreLE h (splitSub e N) t ∧ FibreLE (splitSub e N) h t}, (hcl N).isOpen⟩
  refine ⟨U, hcl, ?_, fun s ↦ exists_fibre_eq e h hH s,
    fun N ↦ isDiagonalizable_of_forall_fibreEq hH h hq e N (U N) fun _ ht ↦ ht⟩
  intro N N' hNN'
  rw [Set.disjoint_left]
  rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
  exact hNN' (le_antisymm (le_of_fibreLE_splitSub e (h4.trans h1))
    (le_of_fibreLE_splitSub e (h2.trans h3)))

omit [Mono h.hom.hom] in
/-- IX.2.11 (i), last assertion: if `S` is connected and `G` is diagonalizable and of finite type, the subgroups of multiplicative type and
the quotients by them are diagonalizable. -/
theorem isDiagonalizable_of_connected [ConnectedSpace S] [LocallyOfFiniteType G.X.hom] (hG : IsDiagonalizable G) :
    IsDiagonalizable H ∧ IsDiagonalizable K := by
  obtain ⟨M, _, hM⟩ := hG
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have hM₁ : IsSplitBy ((GroupScheme.baseChange (𝟙 S)).obj G) M := isSplitBy_baseChange_id_iff.mpr hM
  have := hM₁.fg
  obtain ⟨U, hs, hU, h1, h2⟩ := exists_isClopen_isDiagonalizable hH h hq hM s
  have hU' := hU.eq_univ ⟨s, hs⟩
  exact ⟨isDiagonalizable_of_top hU' h1, isDiagonalizable_of_top hU' h2⟩

omit [Mono h.hom.hom] in
/-- IX.2.11 (i) over a base change. -/
theorem exists_isClopen_isDiagonalizable_baseChange [LocallyOfFiniteType G.X.hom] {T : Scheme.{u}} (f : T ⟶ S)
    (hG : IsDiagonalizable ((GroupScheme.baseChange f).obj G)) (t : T) :
    ∃ U : T.Opens, t ∈ U ∧ IsClopen (U : Set T) ∧ IsDiagonalizable ((GroupScheme.baseChange (U.ι ≫ f)).obj H) ∧
      IsDiagonalizable ((GroupScheme.baseChange (U.ι ≫ f)).obj K) := by
  obtain ⟨M, _, hM⟩ := hG
  have hM' : IsSplitBy ((GroupScheme.baseChange f).obj G) M := hM
  have : Nonempty T := ⟨t⟩
  have := hM'.fg
  have i1 : Flat ((GroupScheme.baseChange f).map q).hom.hom.left := baseChange_left (P := @Flat) q f inferInstance
  have i2 : Surjective ((GroupScheme.baseChange f).map q).hom.hom.left := baseChange_left (P := @Surjective) q f inferInstance
  have i3 : QuasiCompact ((GroupScheme.baseChange f).map q).hom.hom.left := baseChange_left (P := @QuasiCompact) q f inferInstance
  obtain ⟨U, ht, hU, h1, h2⟩ := exists_isClopen_isDiagonalizable (hH.baseChange f) ((GroupScheme.baseChange f).map h)
    (hq.baseChange f) hM' t
  exact ⟨U, ht, hU, h1.of_comp' rfl, h2.of_comp' rfl⟩

omit [Mono h.hom.hom] in
/-- IX.2.11 (ii): if `G` is isotrivial and of finite type, every point of `S` has an open and closed neighbourhood over which `H` and
`K = G / H` are isotrivial. -/
theorem exists_isClopen_isIsotrivial [LocallyOfFiniteType G.X.hom] (hG : IsIsotrivial G) (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ IsClopen (U : Set S) ∧ IsIsotrivial ((GroupScheme.baseChange U.ι).obj H) ∧
      IsIsotrivial ((GroupScheme.baseChange U.ι).obj K) := by
  obtain ⟨S', f, _, _, _, hG'⟩ := hG
  obtain ⟨y, rfl⟩ := f.surjective s
  obtain ⟨V, hy, hV, h1, h2⟩ := exists_isClopen_isDiagonalizable_baseChange hH h hq f hG' y
  have hVc : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by simpa using hV.isClosed)
  have hr : Set.range (V.ι ≫ f) = f '' V := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  let U : S.Opens := ⟨Set.range (V.ι ≫ f), (V.ι ≫ f).isOpenMap.isOpen_range⟩
  have hU : IsClopen (U : Set S) := ⟨(V.ι ≫ f).isClosedMap.isClosed_range, (V.ι ≫ f).isOpenMap.isOpen_range⟩
  have hl : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; rfl
  let g : (V : Scheme.{u}) ⟶ U := IsOpenImmersion.lift U.ι (V.ι ≫ f) hl
  have hg : g ≫ U.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have g1 : Etale g := by
    have : Etale (g ≫ U.ι) := by rw [hg]; infer_instance
    exact Etale.of_comp g U.ι
  have g2 : IsFinite g := by
    have : IsFinite (g ≫ U.ι) := by rw [hg]; infer_instance
    exact IsFinite.of_comp g U.ι
  have g3 : Surjective g := ⟨by
    rintro ⟨_, x, rfl⟩
    refine ⟨x, Subtype.ext ?_⟩
    have h3 := congr($hg x)
    rw [Scheme.Hom.comp_apply] at h3
    exact h3⟩
  exact ⟨U, ⟨⟨y, hy⟩, rfl⟩, hU, ⟨V, g, g1, g2, g3, h1.baseChange_of_eq hg⟩, ⟨V, g, g1, g2, g3, h2.baseChange_of_eq hg⟩⟩

omit [Mono h.hom.hom] in
/-- IX.2.11 (ii), for a connected base: if `G` is isotrivial and of finite type, `H` and `K = G / H` are isotrivial. -/
theorem isIsotrivial_of_connected [ConnectedSpace S] [LocallyOfFiniteType G.X.hom] (hG : IsIsotrivial G) :
    IsIsotrivial H ∧ IsIsotrivial K := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨U, hs, hU, h1, h2⟩ := exists_isClopen_isIsotrivial hH h hq hG s
  have e : U = ⊤ := TopologicalSpace.Opens.ext (hU.eq_univ ⟨s, hs⟩)
  subst e
  have key {A : Grp (Over S)} (hA : IsIsotrivial ((GroupScheme.baseChange (⊤ : S.Opens).ι).obj A)) : IsIsotrivial A := by
    obtain ⟨S', f, _, _, _, h4⟩ := hA
    have h5 : IsIso (⊤ : S.Opens).ι := inferInstanceAs (IsIso S.topIso.hom)
    exact ⟨S', f ≫ (⊤ : S.Opens).ι, inferInstance, inferInstance, inferInstance, h4.of_comp' rfl⟩
  exact ⟨key h1, key h2⟩

omit [Mono h.hom.hom] in
/-- **IX.2.11 (ii)** for `S` quasi-compact or locally connected: let `G` be isotrivial and of finite
type, `H` a subgroup of multiplicative type of `G` and `q : G ⟶ K` a faithfully flat and
quasi-compact homomorphism with kernel `H`. There is a partition of `S` into open and closed subsets
over each of which `H` and `K` are isotrivial. -/
theorem exists_partition_isIsotrivial [LocallyOfFiniteType G.X.hom] (hG : IsIsotrivial G)
    (hS : CompactSpace S ∨ LocallyConnectedSpace S) :
    ∃ Q : Set (Set S), (∀ V ∈ Q, ∃ hV : IsClopen V,
      IsIsotrivial ((GroupScheme.baseChange (Scheme.Opens.ι (⟨V, hV.isOpen⟩ : S.Opens))).obj H) ∧
        IsIsotrivial ((GroupScheme.baseChange (Scheme.Opens.ι (⟨V, hV.isOpen⟩ : S.Opens))).obj K)) ∧
      Q.PairwiseDisjoint id ∧ ⋃₀ Q = Set.univ := by
  let P : Set S → Prop := fun V ↦ ∀ hV : IsOpen V,
    IsIsotrivial ((GroupScheme.baseChange (Scheme.Opens.ι (⟨V, hV⟩ : S.Opens))).obj H) ∧
      IsIsotrivial ((GroupScheme.baseChange (Scheme.Opens.ι (⟨V, hV⟩ : S.Opens))).obj K)
  obtain ⟨Q, hQ, hd, hu⟩ := exists_isClopen_partition P (fun s ↦ by
      obtain ⟨U, hs, hU, h1, h2⟩ := exists_isClopen_isIsotrivial hH h hq hG s
      exact ⟨U, hU, hs, fun _ ↦ ⟨h1, h2⟩⟩)
    (fun U V hU _ hVU hP _ ↦ ⟨isIsotrivial_restrict (U := ⟨U, hU.isOpen⟩) hVU (hP hU.isOpen).1,
      isIsotrivial_restrict (U := ⟨U, hU.isOpen⟩) hVU (hP hU.isOpen).2⟩) hS
  exact ⟨Q, fun V hV ↦ ⟨(hQ V hV).1, (hQ V hV).2 _⟩, hd, hu⟩

omit [Mono h.hom.hom] in
/-- IX.2.11 (iii), locally trivial groups. -/
theorem isLocallyDiagonalizable_subgroup_quotient [LocallyOfFiniteType G.X.hom] (hG : IsLocallyDiagonalizable G) :
    IsLocallyDiagonalizable H ∧ IsLocallyDiagonalizable K := by
  have key (s : S) : ∃ U : S.Opens, s ∈ U ∧ IsDiagonalizable ((GroupScheme.baseChange U.ι).obj H) ∧
      IsDiagonalizable ((GroupScheme.baseChange U.ι).obj K) := by
    obtain ⟨V, hs, hV⟩ := hG s
    obtain ⟨W, hW, -, h1, h2⟩ := exists_isClopen_isDiagonalizable_baseChange hH h hq V.ι hV ⟨s, hs⟩
    have e : (V.ι.isoImage W).inv ≫ W.ι ≫ V.ι = (V.ι ''ᵁ W).ι := by
      rw [Iso.inv_comp_eq, Scheme.Hom.isoImage_hom_ι]
    exact ⟨V.ι ''ᵁ W, ⟨⟨s, hs⟩, hW, rfl⟩, h1.of_comp _ e, h2.of_comp _ e⟩
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨U, hs, h1, -⟩ := key s
    exact ⟨U, hs, h1⟩
  · obtain ⟨U, hs, -, h2⟩ := key s
    exact ⟨U, hs, h2⟩

omit [Mono h.hom.hom] in
/-- IX.2.11 (iii), quasi-isotrivial groups. -/
theorem isQuasiIsotrivial_subgroup_quotient [LocallyOfFiniteType G.X.hom] (hG : IsQuasiIsotrivial G) :
    IsQuasiIsotrivial H ∧ IsQuasiIsotrivial K := by
  obtain ⟨S', f, h1, h2, h3⟩ := hG
  have i1 : Flat ((GroupScheme.baseChange f).map q).hom.hom.left := baseChange_left (P := @Flat) q f inferInstance
  have i2 : Surjective ((GroupScheme.baseChange f).map q).hom.hom.left := baseChange_left (P := @Surjective) q f inferInstance
  have i3 : QuasiCompact ((GroupScheme.baseChange f).map q).hom.hom.left := baseChange_left (P := @QuasiCompact) q f inferInstance
  have i4 : LocallyOfFiniteType ((GroupScheme.baseChange f).obj G).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom f))
  obtain ⟨h4, h5⟩ := isLocallyDiagonalizable_subgroup_quotient (hH.baseChange f) ((GroupScheme.baseChange f).map h) (hq.baseChange f) h3
  exact ⟨⟨S', f, h1, h2, h4⟩, ⟨S', f, h1, h2, h5⟩⟩

omit [Mono h.hom.hom] in
/-- IX.2.11 (iii), locally isotrivial groups. -/
theorem isLocallyIsotrivial_subgroup_quotient [LocallyOfFiniteType G.X.hom] (hG : IsLocallyIsotrivial G) :
    IsLocallyIsotrivial H ∧ IsLocallyIsotrivial K := by
  have key (s : S) : ∃ U : S.Opens, s ∈ U ∧ IsIsotrivial ((GroupScheme.baseChange U.ι).obj H) ∧
      IsIsotrivial ((GroupScheme.baseChange U.ι).obj K) := by
    obtain ⟨V, hs, hV⟩ := hG s
    have i1 : Flat ((GroupScheme.baseChange V.ι).map q).hom.hom.left := baseChange_left (P := @Flat) q V.ι inferInstance
    have i2 : Surjective ((GroupScheme.baseChange V.ι).map q).hom.hom.left := baseChange_left (P := @Surjective) q V.ι inferInstance
    have i3 : QuasiCompact ((GroupScheme.baseChange V.ι).map q).hom.hom.left := baseChange_left (P := @QuasiCompact) q V.ι inferInstance
    have i4 : LocallyOfFiniteType ((GroupScheme.baseChange V.ι).obj G).X.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom V.ι))
    obtain ⟨W, hW, -, h1, h2⟩ := exists_isClopen_isIsotrivial (hH.baseChange V.ι) ((GroupScheme.baseChange V.ι).map h)
      (hq.baseChange V.ι) hV ⟨s, hs⟩
    have e : (V.ι.isoImage W).inv ≫ W.ι ≫ V.ι = (V.ι ''ᵁ W).ι := by
      rw [Iso.inv_comp_eq, Scheme.Hom.isoImage_hom_ι]
    have h3 {A : Grp (Over S)} (hA : IsIsotrivial ((GroupScheme.baseChange W.ι).obj ((GroupScheme.baseChange V.ι).obj A))) :
        IsIsotrivial ((GroupScheme.baseChange (V.ι ''ᵁ W).ι).obj A) := by
      obtain ⟨S', f, f1, f2, f3, f4⟩ := hA.baseChange (V.ι.isoImage W).inv
      refine ⟨S', f, f1, f2, f3, ?_⟩
      have e' : ((f ≫ (V.ι.isoImage W).inv) ≫ W.ι) ≫ V.ι = f ≫ (V.ι ''ᵁ W).ι := by
        simp only [Category.assoc]
        rw [e]
      exact (((f4.of_comp' rfl).of_comp' rfl).of_comp' e').baseChange_of_eq rfl
    exact ⟨V.ι ''ᵁ W, ⟨⟨s, hs⟩, hW, rfl⟩, h3 h1, h3 h2⟩
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨U, hs, h1, -⟩ := key s
    exact ⟨U, hs, h1⟩
  · obtain ⟨U, hs, -, h2⟩ := key s
    exact ⟨U, hs, h2⟩

end Proposition211

end SGA.SGA3.ExposeIX
