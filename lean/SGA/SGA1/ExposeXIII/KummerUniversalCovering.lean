/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.EtaleSectionsAlong
import SGA.SGA1.ExposeXIII.KummerLevel
import SGA.SGA1.ExposeXIII.KummerZeroAcyclic
import SGA.SGA1.ExposeXIII.TameTorsorsConstructible
import StacksFrontier.AlgebraicGeometry.EventualLimitProperties.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FundamentalGroupOfLimit
import StacksFrontier.AlgebraicGeometry.Limits.FlatProjection

/-!
# SGA 1, Exposé XIII, 5.6 and 5.7: the limit `Ũ` of the Kummer coverings

Let `Ū` be the complement of the divisor in the strict localization of `X` at a point of the divisor. Let `Ũ` be the limit of the coverings of `Ū` given by the roots of order `k`
of the `fᵢ`, for `k` invertible in the strict localization.

* `hasLimit_kummerTower`: the limit exists.
* `connectedSpace_kummerLimit`: it is connected.
* `hasSections_kummerLimit`: every tame covering of `Ū` splits over `Ũ`. So `Ũ` is a tame universal covering of `Ū` (5.6).
* `isZeroAcyclic_kummerLimit`: the map from `Ũ` to the strict localization of `S` is `0`-acyclic (5.7).
* `isTamelyRamifiedSheaf_torsor_iff_kummerLimit`: a torsor under the inverse image of a constructible sheaf of groups is tame if and only if it is trivial over `Ũ` (5.7).

SGA takes roots of order `nᵢ` of `fᵢ`, with different `nᵢ`. The families with equal `nᵢ` are cofinal, so the limit is the same.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda SectionMap IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Index

/-- The integers which are invertible in `A`, ordered so that multiples come first. -/
structure KummerTowerIndex (A : Type u) [CommRing A] : Type u where
  /-- The integer. -/
  val : ULift.{u} {n : ℕ // IsUnit (n : A)}

namespace KummerTowerIndex

variable {A : Type u} [CommRing A]

/-- The integer. -/
def num (a : KummerTowerIndex A) : ℕ := a.val.down.1

lemma isUnit_num (a : KummerTowerIndex A) : IsUnit (a.num : A) := a.val.down.2

/-- An integer that is invertible in `A`. -/
def of (n : ℕ) (hn : IsUnit (n : A)) : KummerTowerIndex A := ⟨⟨⟨n, hn⟩⟩⟩

@[simp]
lemma num_of (n : ℕ) (hn : IsUnit (n : A)) : (of n hn).num = n := rfl

instance : Preorder (KummerTowerIndex A) where
  le a b := b.num ∣ a.num
  le_refl a := dvd_rfl
  le_trans _ _ _ h h' := h'.trans h

instance : Nonempty (KummerTowerIndex A) := ⟨of 1 (by simp)⟩

instance : IsCodirectedOrder (KummerTowerIndex A) :=
  ⟨fun a b ↦ ⟨of (a.num * b.num) (by rw [Nat.cast_mul]; exact a.isUnit_num.mul b.isUnit_num), dvd_mul_right _ _, dvd_mul_left _ _⟩⟩

end KummerTowerIndex

end Index

section Tower

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))

/-- The map of Kummer algebras `Tᵢ ↦ Tᵢ ^ (n / m)`, for `m ∣ n`. -/
noncomputable def kummerPowHom {n m : ℕ} (h : m ∣ n) : relativeAbhyankarRing ξ f {i | ξ.imagePoint ∈ X.zeroLocus {f i}} (fun _ ↦ m) →ₐ[ξ.strictLocalization]
    relativeAbhyankarRing ξ f {i | ξ.imagePoint ∈ X.zeroLocus {f i}} (fun _ ↦ n) :=
  KummerAlgebra.lift (fun i ↦ KummerAlgebra.T _ _ i ^ (n / m)) fun i ↦ by
    rw [← pow_mul, Nat.div_mul_cancel h, KummerAlgebra.T_pow]

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerPowHom_T {n m : ℕ} (h : m ∣ n) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    kummerPowHom ξ f h (KummerAlgebra.T _ _ i) = KummerAlgebra.T _ _ i ^ (n / m) := KummerAlgebra.lift_T _ _ _ _ _

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerPowHom_self {n : ℕ} (hn : 0 < n) : kummerPowHom ξ f (dvd_refl n) = AlgHom.id _ _ := KummerAlgebra.algHom_ext fun i ↦ by
  rw [kummerPowHom_T, Nat.div_self hn, pow_one]
  rfl

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerPowHom_comp {n m l : ℕ} (hm : 0 < m) (h : m ∣ n) (h' : l ∣ m) :
    (kummerPowHom ξ f h).comp (kummerPowHom ξ f h') = kummerPowHom ξ f (h'.trans h) := KummerAlgebra.algHom_ext fun i ↦ by
  have h₁ : n / m * (m / l) = n / l := by
    obtain ⟨k, rfl⟩ := h
    obtain ⟨j, rfl⟩ := h'
    have hl : 0 < l := Nat.pos_of_mul_pos_right hm
    rw [Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hl, mul_assoc, Nat.mul_div_cancel_left _ hl, mul_comm]
  rw [AlgHom.comp_apply, kummerPowHom_T, map_pow, kummerPowHom_T, kummerPowHom_T, ← pow_mul, h₁]

/-- The Kummer coverings of `Ū`, for equal exponents, as a diagram of schemes. -/
noncomputable def kummerTower : KummerTowerIndex ξ.strictLocalization ⥤ Scheme.{u} where
  obj a := kummerOpen ξ (f := f) fun _ ↦ a.num
  map {_ _} g := kummerOpenHom ξ (kummerPowHom ξ f (leOfHom g))
  map_id a := by
    have hpos : 0 < a.num := Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero a.isUnit_num)
    exact (congrArg (kummerOpenHom ξ) (kummerPowHom_self ξ f hpos)).trans (kummerOpenHom_id ξ _)
  map_comp {a b c} g h := by
    have hpos : 0 < b.num := Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero b.isUnit_num)
    exact (congrArg (kummerOpenHom ξ) (kummerPowHom_comp ξ f hpos (leOfHom g) (leOfHom h)).symm).trans (kummerOpenHom_comp ξ _ _).symm

/-- The maps from the Kummer coverings to `Ū`. -/
noncomputable def kummerTowerHom : kummerTower ξ f ⟶ (Functor.const _).obj (complementOpens ξ f : Scheme.{u}) where
  app a := kummerRestrict ξ fun _ ↦ a.num
  naturality _ _ _ := (kummerOpenHom_kummerRestrict ξ _).trans (Category.comp_id _).symm

instance (a : KummerTowerIndex ξ.strictLocalization) : Etale ((kummerTowerHom ξ f).app a) := etale_kummerMap_restrict ξ _ fun _ ↦ a.isUnit_num

omit [IsSepClosed Ω] in
/-- `Ū` is affine. -/
lemma isAffineOpen_complementOpens : IsAffineOpen (complementOpens ξ f) := by
  have h₁ : complementOpens ξ f = ⨅ i, ξ.fromSpecStrictLocalization ⁻¹ᵁ X.basicOpen (f i) := by
    ext z
    rw [Opens.coe_iInf, Set.mem_iInter]
    change ξ.fromSpecStrictLocalization z ∈ ((⨅ i, X.basicOpen (f i) : X.Opens) : Set X) ↔ _
    rw [Opens.coe_iInf, Set.mem_iInter]
    rfl
  rw [h₁]
  cases isEmpty_or_nonempty ι
  · rw [iInf_of_empty]
    exact isAffineOpen_top _
  refine IsAffineOpen.iInf fun i ↦ ?_
  rw [Scheme.preimage_basicOpen_top]
  exact (isAffineOpen_top _).basicOpen _

instance (a : KummerTowerIndex ξ.strictLocalization) : IsAffine ((kummerTower ξ f).obj a) :=
  (isAffineOpen_complementOpens ξ f).preimage (kummerMap ξ (f := f) fun _ ↦ a.num)

instance (a : KummerTowerIndex ξ.strictLocalization) : CompactSpace ↥((kummerTower ξ f).obj a) := inferInstance

instance (a : KummerTowerIndex ξ.strictLocalization) : QuasiSeparatedSpace ↥((kummerTower ξ f).obj a) := inferInstance

instance {a b : KummerTowerIndex ξ.strictLocalization} (g : a ⟶ b) : IsAffineHom ((kummerTower ξ f).map g) := isAffineHom_of_isAffine _

/-- The limit of the Kummer coverings exists. -/
theorem hasLimit_kummerTower : HasLimit (kummerTower ξ f) := by
  let e : kummerTower ξ f ≅ (kummerTower ξ f ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    NatIso.ofComponents (fun a ↦ ((kummerTower ξ f).obj a).isoSpec) fun g ↦ (Scheme.isoSpec_hom_naturality _).symm
  exact hasLimit_of_iso e.symm

end Tower

section Limit

variable {X S : Scheme.{u}} {p : X ⟶ S} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

section Connected

variable [IsSepClosed Ω] {c : Cone (kummerTower ξ f)} (hc : IsLimit c) {q : c.pt ⟶ (complementOpens ξ f : Scheme.{u})}
  (hq : ∀ a, c.π.app a ≫ (kummerTowerHom ξ f).app a = q)

include hf hξ hc in
/-- **XIII 5.6**: the limit `Ũ` is connected. -/
theorem connectedSpace_kummerLimit : ConnectedSpace c.pt := by
  have h₁ (a : KummerTowerIndex ξ.strictLocalization) : ConnectedSpace ↥((kummerTower ξ f).obj a) :=
    connectedSpace_kummer_complement ξ _ hf hξ (fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero a.isUnit_num)) fun _ ↦ a.isUnit_num
  have h₂ : Nonempty c.pt := Scheme.nonempty_of_isLimit (kummerTower ξ f) c hc
  have h₃ : PreconnectedSpace c.pt := preconnectedSpace_of_isLimit (kummerTower ξ f) c hc
  exact { toPreconnectedSpace := h₃, toNonempty := h₂ }

include hf hξ hc hq in
/-- **XIII 5.7**: the geometric fibres of `Ũ` over the strict localization of `S` are connected. -/
theorem geometricallyConnected_kummerLimit : GeometricallyConnected (q ≫ complementToStrict ξ f p) := by
  refine ⟨(geometrically_iff_of_isClosedUnderIsomorphisms).2 fun K _ y ↦ ?_⟩
  let t : kummerTower ξ f ⟶ (Functor.const _).obj (Spec (ξ ≫ p).strictLocalization) :=
    kummerTowerHom ξ f ≫ (Functor.const _).map (complementToStrict ξ f p)
  have ht (a) : c.π.app a ≫ t.app a = q ≫ complementToStrict ξ f p := by
    rw [← hq a, Category.assoc]
    rfl
  have hl := Scheme.LimitSections.isLimitPullbackDiagramCone t ht (Spec (.of K)) y hc
  have hta (a : KummerTowerIndex ξ.strictLocalization) : t.app a = kummerToBase ξ p fun _ ↦ a.num := by
    change kummerRestrict ξ (fun _ ↦ a.num) ≫ (complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ = _
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hgc (a : KummerTowerIndex ξ.strictLocalization) : GeometricallyConnected (t.app a) := by
    rw [hta]
    exact geometricallyConnected_kummer ξ p hf hξ _ (fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero a.isUnit_num)) fun _ ↦ a.isUnit_num
  have haff (a : KummerTowerIndex ξ.strictLocalization) : IsAffineHom (t.app a) := by
    have h₀ : IsAffine (((Functor.const (KummerTowerIndex ξ.strictLocalization)).obj (Spec (ξ ≫ p).strictLocalization)).obj a) :=
      inferInstanceAs (IsAffine (Spec (ξ ≫ p).strictLocalization))
    exact isAffineHom_of_isAffine _
  have hqc (a : KummerTowerIndex ξ.strictLocalization) : QuasiCompact (t.app a) := inferInstance
  have hqs (a : KummerTowerIndex ξ.strictLocalization) : QuasiSeparated (t.app a) := inferInstance
  have h₁ (a : KummerTowerIndex ξ.strictLocalization) : ConnectedSpace ↥((Scheme.LimitSections.pullbackDiagram t (Spec (.of K)) y).obj a) :=
    GeometricallyConnected.geometrically_connectedSpace (f := t.app a) y _ _ (IsPullback.of_hasPullback y (t.app a)).flip
  have h₂ (a : KummerTowerIndex ξ.strictLocalization) : CompactSpace ↥((Scheme.LimitSections.pullbackDiagram t (Spec (.of K)) y).obj a) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst y (t.app a))
  have h₃ (a : KummerTowerIndex ξ.strictLocalization) : QuasiSeparatedSpace ↥((Scheme.LimitSections.pullbackDiagram t (Spec (.of K)) y).obj a) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst y (t.app a))
  have h₄ : PreconnectedSpace ↥(pullback y (q ≫ complementToStrict ξ f p)) := preconnectedSpace_of_isLimit _ _ hl
  have h₅ : Nonempty ↥(pullback y (q ≫ complementToStrict ξ f p)) := Scheme.nonempty_of_isLimit _ _ hl
  have h₆ : ConnectedSpace ↥(pullback y (q ≫ complementToStrict ξ f p)) := { toPreconnectedSpace := h₄, toNonempty := h₅ }
  exact Scheme.connectedSpace_of_iso (pullbackSymmetry (q ≫ complementToStrict ξ f p) y)

include hf hξ hc hq in
/-- **XIII 5.7**: the map `g̃` from `Ũ` to the strict localization of `S` is `0`-acyclic. -/
theorem isZeroAcyclic_kummerLimit : IsZeroAcyclic (q ≫ complementToStrict ξ f p) := by
  have hgc := geometricallyConnected_kummerLimit ξ hf hξ hc hq
  let a₀ : KummerTowerIndex ξ.strictLocalization := .of 1 (by simp)
  have hflat {a b : KummerTowerIndex ξ.strictLocalization} (g : a ⟶ b) : Flat ((kummerTower ξ f).map g) := by
    have h₁ : (kummerTower ξ f).map g ≫ (kummerTowerHom ξ f).app b = (kummerTowerHom ξ f).app a := kummerOpenHom_kummerRestrict ξ _
    have h₂ : Etale ((kummerTower ξ f).map g ≫ (kummerTowerHom ξ f).app b) := by
      rw [h₁]
      infer_instance
    have h₃ : Etale ((kummerTower ξ f).map g) := Etale.of_comp _ ((kummerTowerHom ξ f).app b)
    infer_instance
  have hπ : Flat (c.π.app a₀) := flat_π_app_of_essentiallySmall (kummerTower ξ f) c hc (fun _ ↦ inferInstance) hflat a₀
  have hπa : IsAffineHom (c.π.app a₀) := EventualLimit.isAffineHom_π_app (kummerTower ξ f) c hc a₀
  have hqf : Flat q := by
    rw [← hq a₀]
    infer_instance
  have hqcq : QuasiCompact q := by
    have h₀ : IsAffine (((Functor.const (KummerTowerIndex ξ.strictLocalization)).obj (complementOpens ξ f : Scheme.{u})).obj a₀) :=
      isAffineOpen_complementOpens ξ f
    have h₁ : IsAffineHom ((kummerTowerHom ξ f).app a₀) := isAffineHom_of_isAffine _
    have h₂ : QuasiCompact ((kummerTowerHom ξ f).app a₀) := inferInstance
    have h₃ : QuasiCompact (c.π.app a₀) := inferInstance
    rw [← hq a₀]
    exact MorphismProperty.comp_mem _ _ _ h₃ h₂
  have hfl : Flat (complementToStrict ξ f p) := by
    obtain ⟨d, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
    have hsm : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
    have hfl : Flat (p.strictLocalizationMap ξ) := flat_strictLocalizationMap_of_smooth_opens ξ p hW
    infer_instance
  have hqc : QuasiCompact (complementToStrict ξ f p) := by
    have hqc : QuasiCompact (complementOpens ξ f).ι := MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i))) (quasiCompact_ι_iInf_basicOpen f)
    infer_instance
  exact isZeroAcyclic_of_geometricallyConnected

include hf hξ hq in
/-- **XIII 5.6**: every tame covering of `Ū` splits over `Ũ`. Together with the connectedness of `Ũ` and the tameness of the Kummer coverings, this says that `Ũ` is a tame universal
covering of `Ū`. -/
theorem hasSections_kummerLimit (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedCovering (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f)
        (Scheme.Etale.mk V₁.hom)) : HasSections (pullback.snd V₁.hom q) := by
  classical
  obtain ⟨n, hn0, hn, hs⟩ := (isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ V₁).1 hV
  have hfin : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  let a : KummerTowerIndex ξ.strictLocalization := .of (∏ i, n i) (by
    rw [Nat.cast_prod]
    exact IsUnit.prod_univ_iff.2 hn)
  obtain ⟨e, he⟩ := exists_kummerOpen_hom ξ (f := f) (n := n) (m := fun _ ↦ a.num) fun i ↦ Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  refine hs.pullback_snd_of_comp (c.π.app a ≫ e) ?_
  rw [Category.assoc, he]
  exact hq a

end Connected

variable [IsAlgClosed Ω] {c : Cone (kummerTower ξ f)} (hc : IsLimit c) {q : c.pt ⟶ (complementOpens ξ f : Scheme.{u})}
  (hq : ∀ a, c.π.app a ≫ (kummerTowerHom ξ f).app a = q)
  {G : (Spec (ξ ≫ p).strictLocalization).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (Spec (ξ ≫ p).strictLocalization).smallEtaleTopology (G ⋙ forget GrpCat))
  {F : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ : SectionMap (complementToStrict ξ f p) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hf hξ hc hq hG hF HΦ hΦ in
/-- **XIII 5.7**: let `G` be a constructible sheaf of groups on the strict localization of `S`, `F` its inverse image on `Ū`, and `P` a torsor under `F`. Then `P` is tame relative
to `S` if and only if its inverse image on `Ũ` is trivial, that is, has a section. As in SGA, the geometric point has values in an algebraically closed field; the point of `X` lies
on the divisor. -/
theorem isTamelyRamifiedSheaf_torsor_iff_kummerLimit (hGc : IsConstructibleSheaf (groupSheaf hG)) (P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology F) :
    IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f) P.toSheaf ↔
      Nonempty (((etalePullback q).obj P.toSheaf).obj.obj (op (Scheme.Etale.top c.pt))) := by
  rw [isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf ξ hf hξ hG hF HΦ hΦ hGc P]
  constructor
  · rintro ⟨k, hk, ⟨x⟩⟩
    let a : KummerTowerIndex ξ.strictLocalization := .of k hk
    exact ⟨Scheme.sectionAlong P.toSheaf q (Scheme.Etale.mk ((kummerTowerHom ξ f).app a)) (c.π.app a) (hq a) x⟩
  · rintro ⟨σ⟩
    obtain ⟨a, s, -⟩ := Scheme.exists_sectionAlong_eq P.toSheaf (kummerTowerHom ξ f) hq hc σ
    exact ⟨a.num, a.isUnit_num, ⟨s⟩⟩

end Limit

end SGA.SGA1.ExposeXIII
