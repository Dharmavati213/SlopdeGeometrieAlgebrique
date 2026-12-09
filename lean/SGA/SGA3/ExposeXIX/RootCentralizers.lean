/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.WeightRestriction
import SGA.SGA3.ExposeXIX.RootSpaceZero
import SGA.SGA3.ExposeXIX.ReductiveCentralizers
import SGA.SGA3.ExposeXII.LargestTori
import SGA.SGA3.ExposeXII.CartanSubgroups

/-!
# SGA 3, Exposé XIX, 1.12: the tori `T_α` and their centralizers `Z_α`

Let `k` be an algebraically closed field, `G` an affine group of finite type over `k`, and `T` a torus of `G`, given as the
image of a homomorphism `j : D(M) ⟶ G` that is one to one on points (`M ≅ ℤ ^ r` is the group of characters of `T`). Let `α ∈ M`.

* `rationalLine α`: the subgroup `ℚα ∩ M` of `M`, the `β` with `β ^ n ∈ ⟨α⟩` for some `n > 0`.
* `connectedKernel j α`: SGA's `T_α`, the maximal torus of `Ker(α)`. It is the image of `D(M / (ℚα ∩ M)) ⟶ D(M) ⟶ G`.
  (`Ker(α)` is `D(M / ⟨α⟩)`. The group `(ℚα ∩ M) / ⟨α⟩` is the torsion of `M / ⟨α⟩`, so `D(M / (ℚα ∩ M))` is the
  identity component of `Ker(α)`; this description is not proved here, it is the definition.)
* `isTorusSubgroup_connectedKernel`: `T_α` is a torus. `connectedKernel_le`: it lies in `T`. `toAlgHom_connectedKernel`: `α` is
  trivial on it.
* `IsReductiveGroup.exists_reductive_centralizer`: XIX 1.6.2 (i) with the centralizer built. If `G` is reductive, the centralizer
  of a subtorus is a closed subgroup scheme, and it is reductive.
* `IsReductiveGroup.connectedKernel_centralizer`: XIX 1.12, the facts that need no BIBLE. If `G` is reductive, then
  `Z_α = Centr_G(T_α)` is reductive, and `Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Opposite SquareZero AlgebraicGeometry HopfAdjoint LieAffineScheme IsLocalRing
open SGA.SGA3.ExposeIX (specGrp isMultiplicativeType_diagonalizableGroup)
open SGA.SGA3.ExposeX (HomSections)
open SGA.SGA3.ExposeXI (SubgroupSections diagMap mapChar mapChar_single constSections imageSections mem_imageSections
  IsMonoSections isMultSubgroup_imageSections)
open SGA.SGA3.ExposeXII (rangeSections mem_rangeSections centralizerSections IsTorusSubgroup)

namespace SGA.SGA3.ExposeXIX

section RationalLine

variable {M : Type u} [CommGroup M]

/-- The subgroup `ℚα ∩ M` of `M`: the `β` such that `β ^ n` is a power of `α` for some `n > 0`. It is the inverse image of the
torsion of `M / ⟨α⟩`. -/
def rationalLine (α : M) : Subgroup M :=
  (CommGroup.torsion (M ⧸ Subgroup.zpowers α)).comap (QuotientGroup.mk' _)

lemma mem_rationalLine_iff {α β : M} : β ∈ rationalLine α ↔ ∃ n : ℕ, 0 < n ∧ β ^ n ∈ Subgroup.zpowers α := by
  rw [rationalLine, Subgroup.mem_comap, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

lemma self_mem_rationalLine (α : M) : α ∈ rationalLine α :=
  mem_rationalLine_iff.mpr ⟨1, one_pos, by rw [pow_one]; exact Subgroup.mem_zpowers α⟩

/-- `M / (ℚα ∩ M)` has no torsion. -/
lemma eq_one_of_pow_eq_one_rationalLine (α : M) (x : M ⧸ rationalLine α) (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) : x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H β =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_rationalLine_iff] at h
    obtain ⟨m, hm, hβ⟩ := h
    rw [QuotientGroup.eq_one_iff, mem_rationalLine_iff]
    exact ⟨n * m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩

/-- `M / (ℚα ∩ M)` has no torsion, as a mathlib class. -/
lemma isMulTorsionFree_rationalLine (α : M) : IsMulTorsionFree (M ⧸ rationalLine α) := by
  refine ⟨fun n hn a b hab ↦ ?_⟩
  have hab' : a ^ n = b ^ n := hab
  have h1 : (a / b) ^ n = 1 := by rw [div_pow, hab', div_self']
  exact div_eq_one.mp (eq_one_of_pow_eq_one_rationalLine α _ n (Nat.pos_of_ne_zero hn) h1)

end RationalLine

section Points

variable {R : Type u} [CommRing R] {M M' : Type u} [CommGroup M] [CommGroup M']

/-- If `π : M → M'` is onto, `D(π) : D(M') ⟶ D(M)` is one to one on points. -/
lemma eq_of_comp_diagMap_eq {π : M →* M'} (hπ : Function.Surjective π) {Z : Over (Spec (.of R))}
    {t t' : Z ⟶ group R (MonoidAlgebra R M')} (h : t ≫ (diagMap R π).hom.hom = t' ≫ (diagMap R π).hom.hom) : t = t' := by
  refine toAlgHom_bijective.1 (ExposeXI.algHom_ext_single fun m' r ↦ ?_)
  obtain ⟨m, rfl⟩ := hπ m'
  have h1 := congr(toAlgHom $h (MonoidAlgebra.single m r))
  rwa [toAlgHom_comp_diagMap, toAlgHom_comp_diagMap, AlgHom.comp_apply, AlgHom.comp_apply, mapChar_single] at h1

end Points

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

omit [IsAlgClosed k] in
/-- The image of a homomorphism `c : D(M') ⟶ G` that is one to one on points is a subgroup of multiplicative type, of type `M'`,
if `M'` is finitely generated. -/
theorem hasTypeAt_rangeSections {M' : Type u} [CommGroup M'] [Group.FG M'] (c : specGrp k (MonoidAlgebra k M') ⟶ G)
    (hc : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k M')), t ≫ c.hom.hom = t' ≫ c.hom.hom → t = t') :
    ExposeXI.IsMultSubgroup (rangeSections c (base k)) ∧ ExposeXII.HasTypeAt (rangeSections c (base k)) (closedPoint k) M' := by
  let i := diagonalizableGroupSpecIso (M := M') k
  have hi : i.hom.hom.hom ≫ i.inv.hom.hom = 𝟙 _ := congr(($(i.hom_inv_id)).hom.hom)
  have hi' : i.inv.hom.hom ≫ i.hom.hom.hom = 𝟙 _ := congr(($(i.inv_hom_id)).hom.hom)
  let φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of k)) M')) G (base k) := constSections (i.hom ≫ c) (base k)
  have hφ : IsMonoSections φ := fun Z f x y hxy ↦ by
    have h1 : (x ≫ i.hom.hom.hom) ≫ c.hom.hom = (y ≫ i.hom.hom.hom) ≫ c.hom.hom := by
      change x ≫ (i.hom ≫ c).hom.hom = y ≫ (i.hom ≫ c).hom.hom at hxy
      simpa only [Grp.comp_hom_hom, Category.assoc] using hxy
    have h2 := congr($(hc Z _ _ h1) ≫ i.inv.hom.hom)
    simpa only [Category.assoc, hi, Category.comp_id] using h2
  have he : rangeSections c (base k) = imageSections φ := SubgroupSections.ext_mem fun Z f x ↦ by
    rw [mem_rangeSections, mem_imageSections]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ i.inv.hom.hom, ?_⟩
      change (y ≫ i.inv.hom.hom) ≫ (i.hom.hom.hom ≫ c.hom.hom) = _
      rw [← Category.assoc, Category.assoc y, hi', Category.comp_id]
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ i.hom.hom.hom, by
        change _ = y ≫ (i.hom.hom.hom ≫ c.hom.hom)
        rw [Category.assoc]⟩
  rw [he]
  exact ⟨isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup _ M') hφ,
    ExposeXII.hasTypeAt_of_imageSections (K := imageSections φ) (𝟙 (base k)) hφ (SubgroupSections.res_id _) (closedPoint k)⟩

omit [IsAlgClosed k] in
/-- The image of a homomorphism `c : D(M') ⟶ G` that is one to one on points is a torus, if `M'` is finitely generated and has no
torsion. -/
theorem isTorusSubgroup_rangeSections {M' : Type u} [CommGroup M'] [Group.FG M']
    (hM' : ∀ (m : M') (n : ℕ), 0 < n → m ^ n = 1 → m = 1) (c : specGrp k (MonoidAlgebra k M') ⟶ G)
    (hc : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k M')), t ≫ c.hom.hom = t' ≫ c.hom.hom → t = t') :
    IsTorusSubgroup (rangeSections c (base k)) := by
  obtain ⟨s, ⟨e⟩⟩ := ExposeXII.exists_mulEquiv_torusChar M' hM'
  obtain ⟨h1, h2⟩ := hasTypeAt_rangeSections c hc
  refine ⟨h1, fun t ↦ ⟨s, ?_⟩⟩
  have ht : t = closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
  rw [ht]
  exact h2.of_mulEquiv e

variable {M : Type u} [CommGroup M]

/-- XIX 1.12: the torus `T_α`, for `j : D(M) ⟶ G` and a character `α ∈ M`. It is the image of
`D(M / (ℚα ∩ M)) ⟶ D(M) ⟶ G`. SGA defines `T_α` as the maximal torus of `Ker(α)`, that is, its identity component. Here
`Ker(α) = D(M / ⟨α⟩)`, and `D(M / (ℚα ∩ M))` is its identity component because `(ℚα ∩ M) / ⟨α⟩` is the torsion of `M / ⟨α⟩`;
that description is used as the definition. -/
noncomputable def connectedKernel (j : specGrp k (MonoidAlgebra k M) ⟶ G) (α : M) : SubgroupSections G (base k) :=
  rangeSections (diagMap k (QuotientGroup.mk' (rationalLine α)) ≫ j) (base k)

variable (j : specGrp k (MonoidAlgebra k M) ⟶ G)

omit [IsAlgClosed k] in
lemma mem_connectedKernel_iff (α : M) {Z : Over (Spec (.of k))} (x : Z ⟶ G.X) :
    x ∈ (connectedKernel j α).carrier (toBase Z) ↔
      ∃ t, t ≫ (diagMap k (QuotientGroup.mk' (rationalLine α)) ≫ j).hom.hom = x :=
  mem_rangeSections _ _ x

omit [IsAlgClosed k] in
/-- `T_α` lies in `T`, the image of `j`. -/
lemma connectedKernel_le (α : M) {Z : Over (Spec (.of k))} (x : Z ⟶ G.X) (hx : x ∈ (connectedKernel j α).carrier (toBase Z)) :
    ∃ t, t ≫ j.hom.hom = x := by
  obtain ⟨t, rfl⟩ := (mem_connectedKernel_iff j α x).mp hx
  exact ⟨t ≫ (diagMap k (QuotientGroup.mk' (rationalLine α))).hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩

omit [IsAlgClosed k] in
/-- The character `α` is trivial on `T_α`: for a point `t` of `D(M / (ℚα ∩ M))`, its image in `D(M)` takes the value `1` at `α`. -/
lemma toAlgHom_connectedKernel (α : M) {Z : Over (Spec (.of k))}
    (t : Z ⟶ group k (MonoidAlgebra k (M ⧸ rationalLine α))) :
    toAlgHom (t ≫ (diagMap k (QuotientGroup.mk' (rationalLine α))).hom.hom) (MonoidAlgebra.single α 1) = 1 := by
  rw [toAlgHom_comp_diagMap, AlgHom.comp_apply, mapChar_single, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff α).mpr (self_mem_rationalLine α), ← MonoidAlgebra.one_def, map_one]

omit [IsAlgClosed k] in
/-- `T_α` is a torus, if `j` is one to one on points and `M` is finitely generated. -/
theorem isTorusSubgroup_connectedKernel [Group.FG M]
    (hj : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k M)), t ≫ j.hom.hom = t' ≫ j.hom.hom → t = t')
    (α : M) : IsTorusSubgroup (connectedKernel j α) := by
  refine isTorusSubgroup_rangeSections (eq_one_of_pow_eq_one_rationalLine α) _ fun Z t t' h ↦ ?_
  refine eq_of_comp_diagMap_eq (QuotientGroup.mk'_surjective _) (hj Z _ _ ?_)
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

omit [IsAlgClosed k] in
/-- The span `⨆_{β ∈ ℚα} 𝔤^β` is `𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β`: the other `𝔤^β` are `0`. -/
lemma iSup_rationalLine_eq (α : M) :
    ⨆ (β) (_ : β ∈ rationalLine α), weightSubgroup j β =
      weightSubgroup j 1 ⊔ ⨆ (β) (_ : β ∈ groupRoots j ∩ rationalLine α), weightSubgroup j β := by
  refine le_antisymm (iSup₂_le fun β hβ ↦ ?_) (sup_le (le_iSup₂_of_le 1 (one_mem _) le_rfl)
    (iSup₂_le fun β hβ ↦ le_iSup₂_of_le (f := fun β (_ : β ∈ rationalLine α) ↦ weightSubgroup j β) β hβ.2 le_rfl))
  by_cases h1 : β = 1
  · rw [h1]
    exact le_sup_left
  by_cases h0 : weightSubgroup j β = ⊥
  · rw [h0]
    exact bot_le
  exact le_sup_of_le_right (le_iSup₂_of_le (f := fun β (_ : β ∈ groupRoots j ∩ rationalLine α) ↦ weightSubgroup j β) β
    ⟨⟨h1, h0⟩, hβ⟩ le_rfl)

end Torus

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

/-- XIX 1.6.2 (i), with the centralizer built: let `G` be a reductive group over an algebraically closed field and `L` a subtorus.
The centralizer of `L` is a closed subgroup scheme `c : D ⟶ G` (its points are the points of `G` that centralize `L`), and `D` is
reductive. (`IsReductiveGroup.isReductiveGroup_centralizer` takes the centralizer as given and smooth; here XI 5.3 builds it.) -/
theorem IsReductiveGroup.exists_reductive_centralizer (hG : IsReductiveGroup G) {L : SubgroupSections G (base k)}
    (hL : IsTorusSubgroup L) :
    ∃ (D : Grp (Over (Spec (.of k)))) (c : D ⟶ G), IsClosedImmersion c.hom.hom.left ∧
      rangeSections c (base k) = centralizerSections L ∧ IsReductiveGroup D := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨C, c, hc, hs, e⟩ := ExposeXII.exists_centralizerScheme hL.1
  let C' : Grp (Over (Spec (.of k))) := C
  let c₁ : C' ⟶ G := c ≫ (GroupScheme.baseChangeId G).hom
  have e₁ : rangeSections c₁ (base k) = centralizerSections L := (ExposeXII.image_eq_rangeSections c).symm.trans e
  have hc₁ : IsClosedImmersion c₁.hom.hom.left := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom))
    have hc' : IsClosedImmersion c.hom.hom.left := hc
    exact inferInstanceAs (IsClosedImmersion (c.hom.hom.left ≫ (GroupScheme.baseChangeId G).hom.hom.hom.left))
  have hs' : Smooth C'.X.hom := hs
  exact ⟨C', c₁, hc₁, e₁, hG.isReductiveGroup_centralizer hL c₁ e₁⟩

variable {M : Type u} [CommGroup M] (j : specGrp k (MonoidAlgebra k M) ⟶ G)

open Classical in
/-- XIX 1.12, the part that needs no BIBLE. Let `G` be a reductive group over an algebraically closed field, `j : D(M) ⟶ G` a
homomorphism that is one to one on points (its image is a torus `T` of `G`, with characters `M`), and `α ∈ M`. Then
* `T_α` is a torus;
* `Z_α = Centr_G(T_α)` is a closed subgroup scheme `c : D ⟶ G`, and `D` is reductive;
* `Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β`: `X ∈ 𝔤` lies in the Lie algebra of the centralizer of `T_α` (its point over the dual
  numbers centralizes `T_α`) iff it lies in `𝔤^0 + Σ_{β ∈ R ∩ ℚα} 𝔤^β` (the sum is direct by 1.10.1).

How this differs from SGA: SGA proves "`Z_α` is reductive" for a maximal torus `T`, in (i) ⇒ (ii); here `T` is any torus (as in
1.6.2 (i)). SGA's formula for `Lie(Z_α)` holds for any smooth connected `G`; here `G` is reductive, and the formula with no
reductivity is `mem_weightSubgroup_comp_one_iff`. `T_α` is defined as `D(M / (ℚα ∩ M))` (see `connectedKernel`). -/
theorem IsReductiveGroup.connectedKernel_centralizer (hG : IsReductiveGroup G) [Group.FG M]
    (hj : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k M)), t ≫ j.hom.hom = t' ≫ j.hom.hom → t = t')
    (α : M) :
    IsTorusSubgroup (connectedKernel j α) ∧
      (∃ (D : Grp (Over (Spec (.of k)))) (c : D ⟶ G), IsClosedImmersion c.hom.hom.left ∧
        rangeSections c (base k) = centralizerSections (connectedKernel j α) ∧ IsReductiveGroup D) ∧
      ∀ X : GroupLie G,
        X.val ∈ (centralizerSections (connectedKernel j α)).carrier (toBase (dual (structureRing (Spec (.of k))) (base k))) ↔
          X ∈ weightSubgroup j 1 ⊔ ⨆ (β) (_ : β ∈ groupRoots j ∩ rationalLine α), weightSubgroup j β := by
  have := hG.isAffineHom
  have := hG.smooth
  have hT := isTorusSubgroup_connectedKernel j hj α
  refine ⟨hT, hG.exists_reductive_centralizer hT, fun X ↦ ?_⟩
  rw [mem_weightSubgroup_comp_one_iff j (QuotientGroup.mk' (rationalLine α)) (connectedKernel j α)
    (fun Z x ↦ mem_connectedKernel_iff j α x) X, ← iSup_rationalLine_eq]
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

end Reductive

end SGA.SGA3.ExposeXIX
