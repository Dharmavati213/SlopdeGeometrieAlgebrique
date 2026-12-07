/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import SGA.SGA3.ExposeXI.KernelAnyBase
import SGA.SGA3.ExposeXII.WithoutBorelHypothesis
import SGA.SGA3.ExposeXIX.ImageOfTori

/-!
# SGA 3, Exposé XIX, 1.5: the reductive rank of a quotient

Let `k` be an algebraically closed field, and `q : G ⟶ G'` a surjective homomorphism of smooth affine groups over `k`, with `G'` connected.

* `exists_image_torus`: the image of a torus of `G` is contained in a torus of `G'` onto which it maps. If the torus of `G` is maximal, this torus is maximal.
* `reductiveRank_eq_add`: 1.5. If the kernel `N` is smooth, then the reductive rank of `G` is the sum of the reductive ranks of `G'` and `N`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res)

namespace SGA.SGA3.ExposeXIX

section Lattices

variable {r r' n : ℕ}

/-- A homomorphism of the groups of characters, as a linear map. -/
def charLinear (v : TorusChar.{u} r →* TorusChar.{u} r') : (ULift.{u} (Fin r) → ℤ) →ₗ[ℤ] (ULift.{u} (Fin r') → ℤ) :=
  (MonoidHom.toAdditive v).toIntLinearMap

lemma charLinear_apply (v : TorusChar.{u} r →* TorusChar.{u} r') (x : ULift.{u} (Fin r) → ℤ) :
    Multiplicative.ofAdd (charLinear v x) = v (Multiplicative.ofAdd x) := rfl

lemma finrank_charModule (r : ℕ) : Module.finrank ℤ (ULift.{u} (Fin r) → ℤ) = r := by
  rw [Module.finrank_pi, Fintype.card_ulift, Fintype.card_fin]

/-- If `v` is injective, `s` is surjective, and `s ∘ v` is trivial, then `r' + n ≤ r`. -/
lemma add_le_of_exact {v : TorusChar.{u} r' →* TorusChar.{u} r} (hv : Function.Injective v) {s : TorusChar.{u} r →* TorusChar.{u} n} (hs : Function.Surjective s)
    (hsv : ∀ x, s (v x) = 1) : r' + n ≤ r := by
  have hvi : Function.Injective (charLinear v) := hv
  have hss : Function.Surjective (charLinear s) := hs
  have h1 : LinearMap.range (charLinear v) ≤ LinearMap.ker (charLinear s) := by
    rintro _ ⟨x, rfl⟩
    exact hsv x
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (charLinear s))
  rw [LinearMap.finrank_range_of_inj hvi, finrank_charModule] at h2
  rw [((charLinear s).quotKerEquivOfSurjective hss).finrank_eq, finrank_charModule, finrank_charModule] at h3
  omega

/-- If `v` is injective, there is a surjective `s` with `s ∘ v` trivial, onto a group of rank `r - r'`. -/
lemma exists_surjective_of_injective {v : TorusChar.{u} r' →* TorusChar.{u} r} (hv : Function.Injective v) :
    ∃ (n : ℕ) (s : TorusChar.{u} r →* TorusChar.{u} n), Function.Surjective s ∧ (∀ x, s (v x) = 1) ∧ r' + n = r := by
  have hvi : Function.Injective (charLinear v) := hv
  let Y := (ULift.{u} (Fin r) → ℤ) ⧸ LinearMap.range (charLinear v)
  let Q := Y ⧸ Submodule.torsion ℤ Y
  have hfree : Module.Free ℤ Q := inferInstance
  let n := Module.finrank ℤ Q
  have hn : r' + n = r := by
    have h1 : Module.finrank ℤ Q = Module.finrank ℤ Y := finrank_quotient_eq_of_le_torsion le_rfl
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (charLinear v))
    rw [LinearMap.finrank_range_of_inj hvi, finrank_charModule, finrank_charModule] at h2
    change r' + Module.finrank ℤ Q = r
    rw [h1]
    change Module.finrank ℤ Y + r' = r at h2
    omega
  let b : Module.Basis (ULift.{u} (Fin n)) ℤ Q := (Module.finBasis ℤ Q).reindex Equiv.ulift.symm
  let l : (ULift.{u} (Fin r) → ℤ) →ₗ[ℤ] (ULift.{u} (Fin n) → ℤ) :=
    b.equivFun.toLinearMap ∘ₗ (Submodule.torsion ℤ Y).mkQ ∘ₗ (LinearMap.range (charLinear v)).mkQ
  have hl : Function.Surjective l :=
    b.equivFun.surjective.comp ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _))
  refine ⟨n, AddMonoidHom.toMultiplicative l.toAddMonoidHom, hl, fun x ↦ ?_, hn⟩
  change Multiplicative.ofAdd (l (charLinear v x)) = 1
  have h1 : l (charLinear v x) = 0 := by
    have h2 : (LinearMap.range (charLinear v)).mkQ (charLinear v x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    change b.equivFun ((Submodule.torsion ℤ Y).mkQ ((LinearMap.range (charLinear v)).mkQ (charLinear v x))) = 0
    rw [h2, map_zero, map_zero]
  rw [h1]
  rfl

end Lattices

section GroupAlgebras

variable {R M N : Type*} [Field R] [CommGroup M] [CommGroup N]

/-- A surjective homomorphism of groups gives a surjective homomorphism of group algebras. -/
lemma mapDomainBialgHom_surjective {s : M →* N} (hs : Function.Surjective s) : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R s) := fun z ↦ by
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add z w hz hw =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hw
    exact ⟨x + y, map_add _ _ _⟩
  | single n c =>
    obtain ⟨m, rfl⟩ := hs n
    exact ⟨MonoidAlgebra.single m c, MonoidAlgebra.mapDomainBialgHom_single s m c⟩

/-- The converse. -/
lemma surjective_of_mapDomainBialgHom {s : M →* N} (h : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R s)) : Function.Surjective s := fun t ↦ by
  let π : N →* N ⧸ s.range := QuotientGroup.mk' s.range
  have hπs (m : M) : π (s m) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
  have key (x : MonoidAlgebra R M) : ∃ c : R, MonoidAlgebra.mapDomainBialgHom R π (MonoidAlgebra.mapDomainBialgHom R s x) = MonoidAlgebra.single 1 c := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero, MonoidAlgebra.single_zero]⟩
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add, map_add, hc, hd, MonoidAlgebra.single_add]⟩
    | single m c => exact ⟨c, by rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.mapDomainBialgHom_single, hπs]⟩
  obtain ⟨x, hx⟩ := h (MonoidAlgebra.single t 1)
  obtain ⟨c, hc⟩ := key x
  rw [hx, MonoidAlgebra.mapDomainBialgHom_single] at hc
  have h1 := congrArg MonoidAlgebra.coeff hc
  rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_single_iff] at h1
  rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (QuotientGroup.eq_one_iff t).mp h1
  · exact absurd h1 one_ne_zero

end GroupAlgebras

variable {k : Type u} [Field k] [IsAlgClosed k] {G G' : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom G'.X.hom] [Smooth G'.X.hom]
  (q : G ⟶ G')

omit [Smooth G.X.hom] in
/-- The image of a torus: let `K` be a torus of `G`. There is a torus of `G'` that contains the image of `K`, and such that its points are locally images of points of `K`. -/
theorem exists_image_torus {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : IsTorusSubgroup K) :
    ∃ K' : SubgroupSections G' (Over.mk (𝟙 (Spec (.of k)))), IsTorusSubgroup K' ∧ ContainsImage q K K' ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (y : T ⟶ G'.X), y ∈ K'.carrier t →
        ∃ (T' : Over (Spec (.of k))) (c : T' ⟶ T) (x : T' ⟶ G.X), Flat c.left ∧ Surjective c.left ∧ QuasiCompact c.left ∧ x ∈ K.carrier (c ≫ t) ∧ x ≫ q.hom.hom = c ≫ y := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨r, ρ, hρ, hρA, hρT, -⟩ := exists_hopfAlgebra_of_torus eG hK
  let D : Grp (Over (Spec (.of k))) := Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r))
  let dI : D ≅ specGrp k (MonoidAlgebra k (TorusChar.{u} r)) := diagonalizableGroupSpecIso (M := TorusChar.{u} r) k
  let j : D ⟶ G := dI.hom ≫ grpHom ρ ≫ eG.inv
  have hD : IsMultiplicativeType D := isMultiplicativeType_diagonalizableGroup _ _
  have i1 : Smooth D.X.hom := smooth_torusChar _ r
  have i2 : LocallyOfFiniteType D.X.hom := inferInstance
  have hjK {T : Over (Spec (.of k))} (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (x : T ⟶ G.X) : x ∈ K.carrier t ↔ ∃ y : T ⟶ D.X, y ≫ j.hom.hom = x := by
    have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
    have hcompG' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
    have hcompD : dI.inv.hom.hom ≫ dI.hom.hom.hom = 𝟙 _ := congr(($(dI.inv_hom_id)).hom.hom)
    rw [hρT]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ dI.inv.hom.hom, ?_⟩
      change (y ≫ dI.inv.hom.hom) ≫ dI.hom.hom.hom ≫ (grpHom ρ).hom.hom ≫ eG.inv.hom.hom = x
      rw [Category.assoc, reassoc_of% hcompD, reassoc_of% hy, hcompG', Category.comp_id]
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ dI.hom.hom.hom, ?_⟩
      change _ = (y ≫ dI.hom.hom.hom ≫ (grpHom ρ).hom.hom ≫ eG.inv.hom.hom) ≫ eG.hom.hom.hom
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hcompG, Category.comp_id]
  obtain ⟨N, C₀, i, p, w, hpw, -, -, -, -, hC₀, hC₀ft, p1, p2, p3, hw⟩ := exists_factorization_of_finitePresentation hD (j ≫ q)
  have hpw' : p.hom.hom ≫ w.hom.hom = j.hom.hom ≫ q.hom.hom := congr(($hpw).hom.hom)
  have hwm : Mono w.hom.hom := ⟨fun {T} x y hxy ↦ by
    have h1 := hw (toUnit T) (x * y⁻¹) (by rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel])
    exact mul_inv_eq_one.mp h1⟩
  let K' : SubgroupSections G' (Over.mk (𝟙 (Spec (.of k)))) := rangeSections w _
  have hK'm : IsMultSubgroup K' := isMultSubgroup_imageSections hC₀ (φ := sectionOf (Over.mk (𝟙 (Spec (.of k)))) w) fun Z f x y hxy ↦
    (cancel_mono w.hom.hom).mp hxy
  have hloc ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ Over.mk (𝟙 (Spec (.of k)))) (y : T ⟶ G'.X) (hy : y ∈ K'.carrier t) :
      ∃ (T' : Over (Spec (.of k))) (c : T' ⟶ T) (x : T' ⟶ D.X), Flat c.left ∧ Surjective c.left ∧ QuasiCompact c.left ∧ x ≫ j.hom.hom ≫ q.hom.hom = c ≫ y := by
    obtain ⟨z, rfl⟩ := hy
    have := p3
    obtain ⟨T', c, x, c1, c2, c3, hx⟩ := exists_lift_fpqc p.hom.hom z
    refine ⟨T', c, x, c1, c2, c3, ?_⟩
    rw [← hpw', reassoc_of% hx]
    rfl
  refine ⟨K', ?_, ?_, ?_⟩
  · refine isTorusSubgroup_of_epi (N := TorusChar.{u} r) (fun a m hm ha ↦ ?_) hK'm (sectionOf (Over.mk (𝟙 (Spec (.of k)))) (j ≫ q)) (fun Z f y ↦ ?_) fun Z f x hx ↦ ?_
    · have h1 : m • Multiplicative.toAdd a = 0 := ha
      have h2 := (smul_eq_zero.mp h1).resolve_left hm.ne'
      exact h2
    · exact ⟨y ≫ p.hom.hom, (Category.assoc _ _ _).trans (congrArg (y ≫ ·) hpw')⟩
    · obtain ⟨T', c, y, c1, c2, c3, hy⟩ := hloc f x hx
      exact ⟨T', c, y, epi_of_fpqc c, hy⟩
  · intro T t x hx
    obtain ⟨y, rfl⟩ := (hjK t x).mp hx
    exact ⟨y ≫ p.hom.hom, ((Category.assoc _ _ _).trans (congrArg (y ≫ ·) hpw')).trans (Category.assoc _ _ _).symm⟩
  · intro T t y hy
    obtain ⟨T', c, x, c1, c2, c3, hx⟩ := hloc t y hy
    exact ⟨T', c, x ≫ j.hom.hom, c1, c2, c3, (hjK _ _).mpr ⟨x, rfl⟩, by rw [Category.assoc, hx]⟩

variable [ConnectedSpace G'.X.left] [Surjective q.hom.hom.left]

/-- The rank of a maximal torus over an algebraically closed field is the reductive rank. -/
lemma hasRankAt_of_maximal {H : Grp (Over (Spec (.of k)))} [IsAffineHom H.X.hom] [Smooth H.X.hom] {K : SubgroupSections H (Over.mk (𝟙 (Spec (.of k))))}
    (hK : Maximal IsTorusSubgroup K) : HasRankAt K (IsLocalRing.closedPoint k) (reductiveRank H (IsLocalRing.closedPoint k)) :=
  (Unconditional.isMaximalTorus_iff_hasRankAt hK.1.1).mp (isMaximalTorus_of_maximal hK) (IsLocalRing.closedPoint k)

/-- XIX 1.5: let `q : G ⟶ G'` be a surjective homomorphism of smooth affine groups over an algebraically closed field, with `G'` connected, and let the kernel `i : N ⟶ G` be smooth. Then
the reductive rank of `G` is the sum of the reductive ranks of `G'` and of `N`. (SGA: `N` is an invariant subgroup and `G' = G / N`; SGA does not say that `G'` is connected or that `N` is
smooth, but the reductive rank is defined there for smooth groups.) -/
theorem reductiveRank_eq_add {N : Grp (Over (Spec (.of k)))} [IsAffineHom N.X.hom] [Smooth N.X.hom] (i : N ⟶ G) (hi : IsKernel i q) :
    reductiveRank G (IsLocalRing.closedPoint k) = reductiveRank G' (IsLocalRing.closedPoint k) + reductiveRank N (IsLocalRing.closedPoint k) := by
  have him : Mono i.hom.hom := hi.mono_hom
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eB⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G'
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ q ≫ eB.hom)
  have hf' : (grpHom f).hom.hom = eG.inv.hom.hom ≫ q.hom.hom ≫ eB.hom.hom.hom := congr(($hf).hom.hom)
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  -- a maximal torus of `N`, in a maximal torus of `G`
  obtain ⟨L₀, hL₀, -⟩ := exists_subtorus_of_isAlgClosed (G := N) _ (𝟙 (Spec (.of k))) rfl
  obtain ⟨L, -, hL⟩ := exists_maximal_subtorus_ge hL₀
  have hLi : IsTorusSubgroup (mapSections i L) := (isTorusSubgroup_mapSections_iff i hL.1.1).mpr hL.1
  obtain ⟨K, hLK, hK⟩ := exists_maximal_subtorus_ge hLi
  obtain ⟨K', hK't, hKK', -⟩ := exists_image_torus q hK.1
  have hK' := maximal_of_containsImage q hK hK't hKK'
  obtain ⟨r, ρ, hρ, hρA, hρT, hr⟩ := exists_hopfAlgebra_of_torus eG hK.1
  obtain ⟨r', ρ', hρ', hρ'A, hρ'T, hr'⟩ := exists_hopfAlgebra_of_torus eB hK't
  obtain ⟨n, φ, hφ, hn⟩ : ∃ (n : ℕ) (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} n))) N (Over.mk (𝟙 (Spec (.of k))))),
      IsMonoSections φ ∧ L = imageSections φ := exists_torusSections_mono hL.1
  have hnr : HasRankAt L (IsLocalRing.closedPoint k) n := hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans hn) _
  have e1 : reductiveRank G (IsLocalRing.closedPoint k) = r := (hasRankAt_of_maximal hK).eq hr
  have e2 : reductiveRank G' (IsLocalRing.closedPoint k) = r' := (hasRankAt_of_maximal hK').eq hr'
  have e3 : reductiveRank N (IsLocalRing.closedPoint k) = n := (hasRankAt_of_maximal hL).eq hnr
  obtain ⟨v, hvi, hv⟩ := exists_injective_of_containsImage q hK eG eB hf hρ hρA hρT hρ' hρ'A hKK'
  -- a point of the torus with the characters `TorusChar r` is in the kernel iff it is trivial on the image of `v`
  have hker (A : Type u) [CommRing A] [Algebra k A] (z : Pt k (MonoidAlgebra k (TorusChar.{u} r)) A) :
      (ptEquiv A (res ρ z) ≫ eG.inv.hom.hom) ≫ q.hom.hom = 1 ↔ ∀ m, z (MonoidAlgebra.single (v m) 1) = 1 := by
    have h1 : (ptEquiv A (res ρ z) ≫ eG.inv.hom.hom) ≫ q.hom.hom = ptEquiv A (res f (res ρ z)) ≫ eB.inv.hom.hom := by
      have hcompB : eB.hom.hom.hom ≫ eB.inv.hom.hom = 𝟙 _ := congr(($(eB.hom_inv_id)).hom.hom)
      rw [← ptEquiv_res f, hf', Category.assoc, Category.assoc, Category.assoc, Category.assoc, hcompB, Category.comp_id]
    have h2 : ptEquiv A (res f (res ρ z)) ≫ eB.inv.hom.hom = 1 ↔ res f (res ρ z) = 1 := by
      constructor
      · intro h
        have hcompB : eB.inv.hom.hom ≫ eB.hom.hom.hom = 𝟙 _ := congr(($(eB.inv_hom_id)).hom.hom)
        have h3 := congrArg (· ≫ eB.hom.hom.hom) h
        dsimp only at h3
        rw [Category.assoc, hcompB, Category.comp_id, MonObj.one_comp] at h3
        exact (ptEquiv (k := k) (C := B) A).injective (h3.trans (map_one _).symm)
      · intro h
        rw [h, map_one, MonObj.one_comp]
    rw [h1, h2]
    have h3 : res f (res ρ z) = res ρ' (res (MonoidAlgebra.mapDomainBialgHom k v) z) := pt_ext fun b ↦ by
      rw [res_apply, res_apply, res_apply, res_apply, hv]
    rw [h3]
    have h4 : res ρ' (res (MonoidAlgebra.mapDomainBialgHom k v) z) = 1 ↔ res (MonoidAlgebra.mapDomainBialgHom k v) z = 1 := by
      refine ⟨fun h ↦ pt_ext fun x ↦ ?_, fun h ↦ by rw [h, map_one]⟩
      obtain ⟨b, rfl⟩ := hρ' x
      have h5 := congr(($h).ofConv b)
      refine h5.trans ?_
      change algebraMap k A (Coalgebra.counit (R := k) b) = algebraMap k A (Coalgebra.counit (R := k) (ρ' b))
      rw [CoalgHomClass.counit_comp_apply]
    rw [h4]
    constructor
    · intro h m
      have h5 := congr(($h).ofConv (MonoidAlgebra.single m 1))
      have h6 : (1 : Pt k (MonoidAlgebra k (TorusChar.{u} r')) A).ofConv (MonoidAlgebra.single m 1) = 1 := by
        change algebraMap k A (Coalgebra.counit (R := k) (MonoidAlgebra.single m (1 : k))) = 1
        rw [MonoidAlgebra.counit_single]
        simp
      rw [← MonoidAlgebra.mapDomainBialgHom_single (R := k) v m 1]
      exact h5.trans h6
    · intro h
      refine WithConv.ofConv_injective (MonoidAlgebra.algHom_ext (fun m ↦ ?_) (Subsingleton.elim (α := k →ₐ[k] A) _ _))
      have h6 : (1 : Pt k (MonoidAlgebra k (TorusChar.{u} r')) A).ofConv (MonoidAlgebra.single m 1) = 1 := by
        change algebraMap k A (Coalgebra.counit (R := k) (MonoidAlgebra.single m (1 : k))) = 1
        rw [MonoidAlgebra.counit_single]
        simp
      rw [h6]
      change z (MonoidAlgebra.mapDomainBialgHom k v (MonoidAlgebra.single m 1)) = 1
      rw [MonoidAlgebra.mapDomainBialgHom_single]
      exact h m
  rw [e1, e2, e3]
  refine le_antisymm ?_ ?_
  · -- the part of the maximal torus of `G` in the kernel contains a torus of rank `r - r'`
    obtain ⟨m, s, hs, hsv, hm⟩ := exists_surjective_of_injective hvi
    let A : Type u := MonoidAlgebra k (TorusChar.{u} m)
    let g : MonoidAlgebra k (TorusChar.{u} r) →ₐc[k] A := MonoidAlgebra.mapDomainBialgHom k s
    let h₀ : (specGrp k A).X ⟶ G.X := (grpHom (g.comp ρ)).hom.hom ≫ eG.inv.hom.hom
    have hgen : ptEquiv A (gen k A) = 𝟙 (specGrp k A).X := Over.OverMorphism.ext (Spec.map_id _)
    have hh₀ : ptEquiv A (res ρ (res g (gen k A))) ≫ eG.inv.hom.hom = h₀ := by
      have h1 : res ρ (res g (gen k A)) = res (g.comp ρ) (gen k A) := rfl
      rw [h1, ← ptEquiv_res, hgen, Category.id_comp]
    have h1 : h₀ ≫ q.hom.hom = 1 := by
      rw [← hh₀, hker]
      intro x
      change MonoidAlgebra.mapDomainBialgHom k s (MonoidAlgebra.single (v x) 1) = 1
      rw [MonoidAlgebra.mapDomainBialgHom_single, hsv, MonoidAlgebra.one_def]
    obtain ⟨y, hy⟩ := hi.exists_fac h₀ h1
    have hgρ : Function.Surjective (g.comp ρ) := (mapDomainBialgHom_surjective hs).comp hρ
    have hcl₀ : IsClosedImmersion (grpHom (g.comp ρ)).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hgρ
    have hm₀ : Mono (grpHom (g.comp ρ)).hom.hom := mono_of_isClosedImmersion _
    have i3 : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
    have hh₀m : Mono h₀ := mono_comp _ _
    have hym : Mono y := by
      have : Mono (y ≫ i.hom.hom) := by rw [hy]; exact hh₀m
      exact mono_of_mono y i.hom.hom
    have hh₀h {T : Over (Spec (.of k))} (a b : T ⟶ (specGrp k A).X) : (a * b) ≫ h₀ = (a ≫ h₀) * (b ≫ h₀) := by
      change (a * b) ≫ ((grpHom (g.comp ρ)) ≫ eG.inv).hom.hom = (a ≫ ((grpHom (g.comp ρ)) ≫ eG.inv).hom.hom) * (b ≫ ((grpHom (g.comp ρ)) ≫ eG.inv).hom.hom)
      exact MonObj.mul_comp _ _ _
    have hyh {T : Over (Spec (.of k))} (a b : T ⟶ (specGrp k A).X) : (a * b) ≫ y = (a ≫ y) * (b ≫ y) := by
      rw [← cancel_mono i.hom.hom, Category.assoc, hy, hh₀h, MonObj.mul_comp, Category.assoc, Category.assoc, hy]
    let D : Grp (Over (Spec (.of k))) := Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} m))
    let dI : D ≅ specGrp k A := diagonalizableGroupSpecIso (M := TorusChar.{u} m) k
    have i4 : IsIso dI.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso dI).hom)
    let φ' : HomSections D N (Over.mk (𝟙 (Spec (.of k)))) := HomSections.mk' (fun Z _ x ↦ x ≫ dI.hom.hom.hom ≫ y)
      (fun Z _ a b ↦ by rw [← Category.assoc, MonObj.mul_comp, hyh, Category.assoc, Category.assoc]) fun _ _ _ _ _ ↦ Category.assoc _ _ _
    have hφ' : IsMonoSections φ' := fun Z _ a b hab ↦ by
      have h2 : a ≫ dI.hom.hom.hom ≫ y = b ≫ dI.hom.hom.hom ≫ y := hab
      exact (cancel_mono _).mp h2
    have i5 : Smooth D.X.hom := smooth_torusChar _ m
    have hD : IsMultiplicativeType D := isMultiplicativeType_diagonalizableGroup _ _
    have h2 : IsMultSubgroup (imageSections φ') := isMultSubgroup_imageSections hD hφ'
    have h3 : HasRankAt (imageSections φ') (IsLocalRing.closedPoint k) m := hasTypeAt_of_imageSections (𝟙 _) hφ' (SubgroupSections.res_id _) _
    have h4 : m ≤ reductiveRank N (IsLocalRing.closedPoint k) := h3.le_reductiveRank h2
    omega
  · -- the maximal torus of `N` is in the maximal torus of `G`
    obtain ⟨n', ρL, hρL, hρLA, hρLT, hn'⟩ := exists_hopfAlgebra_of_torus eG hLi
    have hnn : n' = n := HasRankAt.eq hn' (HasTypeAt.mapSections i hnr)
    subst hnn
    let A : Type u := MonoidAlgebra k (TorusChar.{u} n')
    let t : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk ((Spec (.of A)).asOver (Spec (.of k))).hom (Category.comp_id _)
    have h1 : ptEquiv A (res ρL (gen k A)) ≫ eG.inv.hom.hom ∈ (mapSections i L).carrier t := (hρLA A _ t).mpr fun c hc ↦ by
      rw [res_apply, hc, map_zero]
    have h2 := (hρA A _ t).mp (hLK t h1)
    obtain ⟨g, hg⟩ := HopfRadical.exists_bialgHom_factor ρ hρ ρL fun c hc ↦ h2 c hc
    obtain ⟨s, rfl⟩ := (MonoidAlgebra.mapDomainBialgHomEquiv (R := k)).surjective g
    have hgs : Function.Surjective (MonoidAlgebra.mapDomainBialgHom k s) := fun z ↦ by
      obtain ⟨c, rfl⟩ := hρL z
      exact ⟨ρ c, congr($hg c)⟩
    have hs : Function.Surjective s := surjective_of_mapDomainBialgHom hgs
    refine add_le_of_exact hvi hs fun x ↦ ?_
    have h3 : res ρ (res (MonoidAlgebra.mapDomainBialgHom k s) (gen k A)) = res ρL (gen k A) := by
      rw [← hg]
      rfl
    have h4 : (ptEquiv A (res ρ (res (MonoidAlgebra.mapDomainBialgHom k s) (gen k A))) ≫ eG.inv.hom.hom) ≫ q.hom.hom = 1 := by
      rw [h3]
      obtain ⟨y, hy⟩ := (mem_mapSections i t _).mp h1 |>.imp fun y hy ↦ hy.2
      rw [← hy]
      exact hi.comp_eq_one y
    have h5 := (hker A _).mp h4 x
    have h6 : MonoidAlgebra.mapDomainBialgHom k s (MonoidAlgebra.single (v x) 1) = 1 := h5
    rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.one_def] at h6
    exact MonoidAlgebra.of_injective (R := k) h6

end SGA.SGA3.ExposeXIX
