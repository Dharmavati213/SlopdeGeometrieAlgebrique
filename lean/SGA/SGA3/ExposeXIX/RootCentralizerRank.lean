/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootCentralizers
import SGA.SGA3.ExposeXIX.SemisimpleRankOne
import SGA.SGA3.ExposeXIX.ImageOfTori
import SGA.SGA3.ExposeXVII.CommutativeGroups
import SGA.SGA3.ExposeVIB.AffineQuotients

/-!
# SGA 3, Exposé XIX, 1.12: `Z_α` has semisimple rank one

Let `G` be a reductive group over an algebraically closed field `k`, `T` a maximal torus (the image of `j : D(ℤ ^ r) ⟶ G`,
one to one on points, with `r = rgred(G)`), and `α` a root. Let `Z_α` be the centralizer of `T_α` (`connectedKernel j α`).

* `le_add_one_of_mulEquiv_rationalLine`: if `α ≠ 0` in `ℤ ^ r` and `ℤ ^ r / (ℚα ∩ ℤ ^ r) ≅ ℤ ^ s`, then `r ≤ s + 1`.
* `commute_points_specGrp`: the points of `D(M) = Spec k[M]` commute.
* `IsReductiveGroup.reductiveRank_semisimple_centralizer_eq_one`: XIX 1.12, last sentence, first half: `rgss(Z_α) = 1`.

The proof. `T` lies in `Z_α`, so `rgred(Z_α) = r`. The torus `T_α` is central in `Z_α`, so it lies in the radical (1.6.2 (iv)),
and `dim T_α ≥ r - 1`. So `rgss(Z_α) = rgred(Z_α) - rgred(rad(Z_α)) ≤ 1` (1.8). If `rgss(Z_α) = 0`, then `Z_α` is its radical, a
torus, so it is commutative. Then `Lie(Z_α)` centralizes `T`, so it lies in `𝔤^0` (1.10.2). But `𝔤^α ⊆ Lie(Z_α)` (1.12) and
`𝔤^α ≠ 0`, `𝔤^α ∩ 𝔤^0 = 0`. This is SGA's argument for "`Z_α ≠ T`", followed by 1.11 (ii) ⇒ (i) done directly.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite SquareZero AlgebraicGeometry HopfAdjoint LieAffineScheme IsLocalRing MonObj
open SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXII GroupScheme
open SGA.SGA3.ExposeXI (SubgroupSections diagMap)

namespace SGA.SGA3.ExposeXIX

/-- Let `α ≠ 0` in `ℤ ^ r`. If `ℤ ^ r / (ℚα ∩ ℤ ^ r) ≅ ℤ ^ s`, then `r ≤ s + 1`: the map `β ↦ (β mod ℚα, β_i)`, with `i` a
coordinate where `α_i ≠ 0`, is one to one from `ℤ ^ r` to `ℤ ^ s × ℤ`. -/
lemma le_add_one_of_mulEquiv_rationalLine {r s : ℕ} (α : TorusChar.{u} r) (hα : α ≠ 1)
    (e : (TorusChar.{u} r ⧸ rationalLine α) ≃* TorusChar.{u} s) : r ≤ s + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, Multiplicative.toAdd α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Multiplicative.toAdd.injective (funext h))
  let p : (ULift.{u} (Fin r) → ℤ) →+ (ULift.{u} (Fin s) → ℤ) :=
    (e.toMonoidHom.comp (QuotientGroup.mk' (rationalLine α))).toAdditive
  let w : (ULift.{u} (Fin r) → ℤ) →ₗ[ℤ] (ULift.{u} (Fin s) → ℤ) × ℤ := p.toIntLinearMap.prod (LinearMap.proj i)
  have hw : Function.Injective w := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : p x = 0 := congrArg Prod.fst hx
    have h2 : x i = 0 := congrArg Prod.snd hx
    have h3 : QuotientGroup.mk' (rationalLine α) (Multiplicative.ofAdd x) = 1 := by
      have h4 : e (QuotientGroup.mk' (rationalLine α) (Multiplicative.ofAdd x)) = 1 := h1
      rwa [MulEquiv.map_eq_one_iff] at h4
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_rationalLine_iff] at h3
    obtain ⟨n, hn, m, hm⟩ := h3
    have h5 : m • Multiplicative.toAdd α = n • x := congrArg Multiplicative.toAdd hm
    have h6 : m * Multiplicative.toAdd α i = n * x i := by
      simpa using congrFun h5 i
    rw [h2, mul_zero, mul_eq_zero] at h6
    have hm0 : m = 0 := h6.resolve_right hi
    rw [hm0, zero_smul] at h5
    funext l
    have h7 := congrFun h5 l
    simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul] at h7
    exact (mul_eq_zero.mp h7.symm).resolve_left (by exact_mod_cast hn.ne')
  have h8 := LinearMap.finrank_le_finrank_of_injective hw
  rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
    Fintype.card_ulift, Fintype.card_ulift, Fintype.card_fin, Fintype.card_fin] at h8

section Points

variable {S : Scheme.{u}} {H H' : Over S} [GrpObj H] [GrpObj H']

/-- Commuting points stay commuting after a homomorphism. -/
lemma commute_comp_of_commute {Z : Over S} {a b : Z ⟶ H} (h : Commute a b) (f : H ⟶ H') [IsMonHom f] :
    Commute (a ≫ f) (b ≫ f) := by
  change (a ≫ f) * (b ≫ f) = (b ≫ f) * (a ≫ f)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, h.eq]

/-- Points whose images under a monomorphic homomorphism commute, commute. -/
lemma commute_of_comp_mono {Z : Over S} {a b : Z ⟶ H} (f : H ⟶ H') [IsMonHom f] [Mono f] (h : Commute (a ≫ f) (b ≫ f)) :
    Commute a b := by
  change a * b = b * a
  refine (cancel_mono f).mp ?_
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact h.eq

variable {k : Type u} [Field k] {M : Type u} [CommGroup M]

/-- The points of `D(M) = Spec k[M]` commute. -/
lemma commute_points_specGrp {Z : Over (Spec (.of k))} (a b : Z ⟶ (specGrp k (MonoidAlgebra k M)).X) : Commute a b := by
  let i := diagonalizableGroupSpecIso (M := M) k
  have hi : i.inv.hom.hom ≫ i.hom.hom.hom = 𝟙 _ := congr(($(i.inv_hom_id)).hom.hom)
  have e (x : Z ⟶ (specGrp k (MonoidAlgebra k M)).X) : x = (x ≫ i.inv.hom.hom) ≫ i.hom.hom.hom := by
    rw [Category.assoc, hi, Category.comp_id]
  rw [e a, e b]
  exact commute_comp_of_commute (Commute.all _ _) _

end Points

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

open Classical in
/-- XIX 1.12, last sentence, first half: `Z_α` has semisimple rank `1`. Let `G` be a reductive group over an algebraically closed
field, `j : D(ℤ ^ r) ⟶ G` a homomorphism that is one to one on points, with `r = rgred(G)` (so its image `T` is a maximal torus),
and `α` a root of `G` with respect to `j`. Let `c : D ⟶ G` be the centralizer `Z_α` of `T_α` (a closed subgroup whose points are
the points of `G` that centralize `T_α`), and let `D` be reductive (`IsReductiveGroup.connectedKernel_centralizer` builds such a
`D`). Let `jR : R ⟶ D` be the radical of `D`, and `q : D ⟶ S` a surjective homomorphism onto a semisimple group with kernel `R`
(so `S = D / rad(D)`). Then `rgred(S) = 1`, that is, `rgss(Z_α) = 1`.

How this differs from SGA: SGA states this under the equivalent conditions of 1.12, here condition (i) (`G` reductive, `T`
maximal). "`T` maximal" is `r = rgred(G)`, and `T` is given by `j`. SGA derives it from 1.11, which needs `Z_α ≠ T`; here
1.11 (ii) ⇒ (i) is redone for `Z_α` with ranks, without building the quotient `Z_α / T_α`. -/
theorem IsReductiveGroup.reductiveRank_semisimple_centralizer_eq_one (hG : IsReductiveGroup G) {r : ℕ}
    (j : specGrp k (MonoidAlgebra k (TorusChar.{u} r)) ⟶ G)
    (hj : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k (TorusChar.{u} r))),
      t ≫ j.hom.hom = t' ≫ j.hom.hom → t = t')
    (hr : reductiveRank G (closedPoint k) = r) {α : TorusChar.{u} r} (hα : α ∈ groupRoots j)
    {D : Grp (Over (Spec (.of k)))} (hD : IsReductiveGroup D) (c : D ⟶ G) [IsClosedImmersion c.hom.hom.left]
    (hc : rangeSections c (base k) = centralizerSections (connectedKernel j α))
    {R S : Grp (Over (Spec (.of k)))} {jR : R ⟶ D} (hjR : IsConnectedSolvableNormal jR)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ D), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ jR = i)
    (hS : IsSemisimpleGroup S) (q : D ⟶ S) [Surjective q.hom.hom.left] (hker : IsKernel jR q) :
    reductiveRank S (closedPoint k) = 1 := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hD.isAffineHom
  have := hD.smooth
  have := hD.connectedSpace
  have := hS.isAffineHom
  have := hS.smooth
  have := hS.connectedSpace
  have := hjR.smooth
  have := hjR.isClosedImmersion
  have : IsAffineHom R.X.hom := by
    rw [← Over.w jR.hom.hom]
    infer_instance
  have hcm : Mono c.hom.hom := Over.mono_of_mono_left _
  set N := rationalLine α
  set π := QuotientGroup.mk' N
  -- the points of `G` that centralize `T_α` come from `D`
  have hmemD {Z : Over (Spec (.of k))} (g : Z ⟶ G.X) (hg : Centralizes (connectedKernel j α) (toBase Z) g) :
      ∃ y : Z ⟶ D.X, y ≫ c.hom.hom = g := by
    have h1 : g ∈ (rangeSections c (base k)).carrier (toBase Z) := by
      rw [hc]
      exact hg
    exact (mem_rangeSections c _ g).mp h1
  -- the points of `T` centralize `T_α`
  have hcent {Z : Over (Spec (.of k))} (t : Z ⟶ group k (MonoidAlgebra k (TorusChar.{u} r))) :
      Centralizes (connectedKernel j α) (toBase Z) (t ≫ j.hom.hom) := by
    intro Z' k' x hx
    rw [comp_toBase] at hx
    obtain ⟨u, rfl⟩ := connectedKernel_le j α x hx
    rw [← Category.assoc]
    exact commute_comp_of_commute (H := (specGrp k (MonoidAlgebra k (TorusChar.{u} r))).X)
      (commute_points_specGrp (k' ≫ t) u) j.hom.hom
  -- `T` lies in `D`: `j = j' ≫ c`
  have hj1 := hcent (𝟙 _)
  rw [Category.id_comp] at hj1
  obtain ⟨y, hy⟩ := hmemD _ hj1
  have := ExposeXVII.isMonHom_of_comp_mono c j y hy
  let j' : specGrp k (MonoidAlgebra k (TorusChar.{u} r)) ⟶ D := Grp.homMk y
  have hj' : j' ≫ c = j := Grp.hom_ext _ _ hy
  have hj'inj : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k (TorusChar.{u} r))),
      t ≫ j'.hom.hom = t' ≫ j'.hom.hom → t = t' := fun Z t t' h ↦
    hj Z t t' (by rw [← hj', Grp.comp_hom_hom, ← Category.assoc, h, Category.assoc])
  -- `rgred(D) = r`
  have hrD : reductiveRank D (closedPoint k) = r := by
    refine le_antisymm (hr ▸ ExposeXII.reductiveRank_le_of_mono c (closedPoint k)) ?_
    obtain ⟨h1, h2⟩ := hasTypeAt_rangeSections j' hj'inj
    exact ExposeXII.HasRankAt.le_reductiveRank h1 h2
  -- `T_α` is a central torus of `D`
  let jα : specGrp k (MonoidAlgebra k (TorusChar.{u} r ⧸ N)) ⟶ D := diagMap k π ≫ j'
  have hjα : jα ≫ c = diagMap k π ≫ j := by rw [Category.assoc, hj']
  have hjαinj : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k (TorusChar.{u} r ⧸ N))),
      t ≫ jα.hom.hom = t' ≫ jα.hom.hom → t = t' := fun Z t t' h ↦
    eq_of_comp_diagMap_eq (QuotientGroup.mk'_surjective N)
      (hj'inj Z _ _ (by simpa only [jα, Grp.comp_hom_hom, Category.assoc] using h))
  have : Mono jα.hom.hom := ⟨fun g h e ↦ hjαinj _ g h e⟩
  have := isMulTorsionFree_rationalLine α
  obtain ⟨haf, hsm, hcon⟩ := smooth_specGrp (k := k) (MonoidAlgebra k (TorusChar.{u} r ⧸ N))
  have : IsClosedImmersion jα.hom.hom.left := ExposeVIB.isClosedImmersion_of_mono jα
  have hjαc : IsCentralHom jα := fun Z h g ↦ by
    have h1 : g ≫ c.hom.hom ∈ (centralizerSections (connectedKernel j α)).carrier (toBase Z) := by
      rw [← hc]
      exact (mem_rangeSections c _ _).mpr ⟨g, rfl⟩
    have h2 := h1 (𝟙 Z) (h ≫ (diagMap k π ≫ j).hom.hom) (by
      rw [Category.id_comp]
      exact (mem_connectedKernel_iff j α _).mpr ⟨h, rfl⟩)
    rw [Category.id_comp] at h2
    have e : h ≫ (diagMap k π ≫ j).hom.hom = (h ≫ jα.hom.hom) ≫ c.hom.hom := by
      rw [Category.assoc, ← Grp.comp_hom_hom, hjα]
    rw [e] at h2
    exact commute_of_comp_mono c.hom.hom h2
  -- so `T_α` lies in the radical, and `rgred(rad(D)) ≥ dim T_α ≥ r - 1`
  obtain ⟨v, hv⟩ := exists_fac_radical_of_central hmax jα hjαc
  obtain ⟨s, ⟨e⟩⟩ := ExposeXII.exists_mulEquiv_torusChar (TorusChar.{u} r ⧸ N) (eq_one_of_pow_eq_one_rationalLine α)
  have hvinj : ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k (TorusChar.{u} r ⧸ N))),
      t ≫ v.hom.hom = t' ≫ v.hom.hom → t = t' := fun Z t t' h ↦
    hjαinj Z t t' (by rw [← hv, Grp.comp_hom_hom, ← Category.assoc, h, Category.assoc])
  have hsR : s ≤ reductiveRank R (closedPoint k) := by
    obtain ⟨h1, h2⟩ := hasTypeAt_rangeSections v hvinj
    exact ExposeXII.HasRankAt.le_reductiveRank h1 (h2.of_mulEquiv e)
  have hrs : r ≤ s + 1 := le_add_one_of_mulEquiv_rationalLine α hα.1 e
  -- `rgss(D) ≠ 0`: otherwise `D` is commutative and `𝔤^α ⊆ Lie(D) ⊆ 𝔤^0`
  have hS0 : reductiveRank S (closedPoint k) ≠ 0 := by
    intro h0
    have h1 : 𝟙 S.X = 1 := hS.eq_one_of_reductiveRank_eq_zero h0
    have hRd : IsDiagonalizable R := (hD.isDiagonalizable_radical hjR).1
    have hcR : IsCommMonObj R.X := (isMultiplicativeType_of_isDiagonalizable hRd).isCommMonObj
    have hcomm : ∀ ⦃Z : Over (Spec (.of k))⦄ (x y : Z ⟶ D.X), x * y = y * x := by
      intro Z x y
      have hx : x ≫ q.hom.hom = 1 := by rw [← Category.comp_id q.hom.hom, h1, MonObj.comp_one, MonObj.comp_one]
      have hy : y ≫ q.hom.hom = 1 := by rw [← Category.comp_id q.hom.hom, h1, MonObj.comp_one, MonObj.comp_one]
      obtain ⟨x', rfl⟩ := hker.exists_fac x hx
      obtain ⟨y', rfl⟩ := hker.exists_fac y hy
      rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm x' y']
    obtain ⟨X, hXα, hX0⟩ := (AddSubgroup.bot_or_exists_ne_zero (weightSubgroup j α)).resolve_left hα.2
    have hXZ : X.val ∈ (centralizerSections (connectedKernel j α)).carrier
        (toBase (dual (structureRing (Spec (.of k))) (base k))) := by
      rw [mem_weightSubgroup_comp_one_iff j π (connectedKernel j α) (fun Z x ↦ mem_connectedKernel_iff j α x) X]
      refine AddSubgroup.mem_iSup_of_mem α (AddSubgroup.mem_iSup_of_mem ?_ hXα)
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact self_mem_rationalLine α
    have hX1 : X ∈ weightSubgroup j 1 := by
      rw [mem_weightSubgroup_one_iff j (rangeSections j (base k)) (fun Z x ↦ mem_rangeSections j _ x) X]
      obtain ⟨z, hz⟩ := hmemD X.val hXZ
      change Centralizes _ _ _
      intro Z' k' x hx
      obtain ⟨t, rfl⟩ := (mem_rangeSections j _ x).mp hx
      rw [← hz, ← Category.assoc, ← hj', Grp.comp_hom_hom, ← Category.assoc]
      exact commute_comp_of_commute (hcomm _ _) c.hom.hom
    have hind := DirectSum.IsInternal.addSubgroup_iSupIndep (isInternal_weightSubgroup_and_finite j).1
    exact hX0 ((AddSubgroup.disjoint_def.mp (hind.pairwiseDisjoint hα.1)) hXα hX1)
  have hadd := reductiveRank_eq_add q jR hker
  omega

end Main

end SGA.SGA3.ExposeXIX
