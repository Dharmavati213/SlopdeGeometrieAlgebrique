/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.KernelAnyBase
import SGA.SGA3.ExposeXII.MaximalToriScheme

/-!
# SGA 3, Exposé XII, 1.12–1.15: groups with only one maximal torus

Let `G` be a group scheme over `S`, affine and of finite type.

* `IsLargestTorus K`: a torus `K` of `G_T` that contains every subtorus of `G_T`, also after a base change. Such a torus is unique, and it is a maximal
  torus.
* `exists_isLargestTorus_of_sieve`: if it exists on a covering for the topology fpqc, it exists.
* `exists_isLargestTorus_of_isMultiplicativeType`: 1.12. A group of multiplicative type and of finite type has a largest torus.
* `le_of_commute`: 1.14. A subtorus that commutes with a maximal torus is contained in it.
* `exists_isLargestTorus_of_central`: 1.13. If `G` has a central maximal torus locally for the topology fpqc, it has a largest torus.
* `exists_isLargestTorus_of_comm`: 1.15. A commutative smooth affine group whose reductive rank is locally constant has a largest torus.

Borel's theorem is not used.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section Local

/-- An inclusion of subgroups of multiplicative type can be checked on a covering. -/
lemma le_of_sieve {L K : SubgroupSections G T} (hK : IsMultSubgroup K) {R : Sieve T} (hR : R ∈ fpqc S T)
    (h : ∀ ⦃T' : Over S⦄ (m : T' ⟶ T), R m → L.res m ≤ K.res m) : L ≤ K := fun Z f x hx ↦
  hK.mem_of_sieve f x (GrothendieckTopology.pullback_stable _ f hR) fun Z' k hk ↦ by
    have h1 := h (k ≫ f) hk (𝟙 Z')
    have h2 : k ≫ x ∈ (L.res (k ≫ f)).carrier (𝟙 Z') := by
      rw [SubgroupSections.mem_res, Category.id_comp]
      exact L.comp_mem f k x hx
    have h3 := h1 h2
    rwa [SubgroupSections.mem_res, Category.id_comp] at h3

/-- An inclusion of subgroups of multiplicative type can be checked on flat neighbourhoods of the points. -/
lemma le_of_flat {L K : SubgroupSections G T} (hK : IsMultSubgroup K) (h : ∀ t : T.left, ∃ (V : Over S) (f : V ⟶ T) (v : V.left), f.left v = t ∧
    Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ L.res f ≤ K.res f) : L ≤ K := by
  let R : Sieve T :=
    { arrows Z g := L.res g ≤ K.res g
      downward_closed {Z Z'} g hg k := by
        rw [SubgroupSections.res_comp, SubgroupSections.res_comp]
        exact res_mono hg k }
  exact le_of_sieve hK (R := R) (mem_fpqc_of_flat R h) fun T' m hm ↦ hm

end Local

section Largest

/-- The torus `K` of `G_T` contains every subtorus of `G_T`, also after every base change. -/
def IsLargestTorus (K : SubgroupSections G T) : Prop :=
  IsTorusSubgroup K ∧ ∀ ⦃T' : Over S⦄ (g : T' ⟶ T) (L : SubgroupSections G T'), IsTorusSubgroup L → L ≤ K.res g

lemma IsLargestTorus.le {K L : SubgroupSections G T} (hK : IsLargestTorus K) (hL : IsTorusSubgroup L) : L ≤ K := by
  have h1 := hK.2 (𝟙 T) L hL
  rwa [SubgroupSections.res_id] at h1

/-- A largest torus is unique. -/
lemma IsLargestTorus.eq {K K' : SubgroupSections G T} (hK : IsLargestTorus K) (hK' : IsLargestTorus K') : K = K' :=
  le_antisymm (hK'.le hK.1) (hK.le hK'.1)

lemma IsLargestTorus.res {K : SubgroupSections G T} (hK : IsLargestTorus K) (g : T' ⟶ T) : IsLargestTorus (K.res g) :=
  ⟨hK.1.res g, fun T'' g' L hL ↦ by
    rw [← SubgroupSections.res_comp]
    exact hK.2 (g' ≫ g) L hL⟩

/-- A largest torus is a maximal torus. -/
lemma IsLargestTorus.isMaximalTorus {K : SubgroupSections G T} (hK : IsLargestTorus K) : IsMaximalTorus K :=
  ⟨hK.1, fun _ _ _ _ c ↦ ⟨hK.1.res c, fun L hL _ ↦ hK.2 c L hL⟩⟩

/-- If `G_T` has a largest torus on a covering for the topology fpqc, it has one over `T`. -/
theorem exists_isLargestTorus_of_sieve [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {R : Sieve T} (hR : R ∈ fpqc S T)
    (h : ∀ ⦃T' : Over S⦄ (m : T' ⟶ T), R m → ∃ K : SubgroupSections G T', IsLargestTorus K) : ∃ K : SubgroupSections G T, IsLargestTorus K := by
  choose K hK using h
  obtain ⟨⟨L, hLm⟩, hL, -⟩ := isSheaf_multSubgroupFunctor (G := G) R hR (fun T' m hm ↦ ⟨K m hm, (hK m hm).1.1⟩)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun T' T'' m g hm ↦ Subtype.ext
      ((hK _ (R.downward_closed hm g)).eq ((hK m hm).res g)))
  have hL' ⦃T' : Over S⦄ (m : T' ⟶ T) (hm : R m) : L.res m = K m hm := congrArg Subtype.val (hL m hm)
  refine ⟨L, ⟨hLm, fun t ↦ ?_⟩, fun T' g L' hL'' ↦ le_of_sieve (hLm.res g) (GrothendieckTopology.pullback_stable _ g hR) fun Z k hk ↦ ?_⟩
  · obtain ⟨T', m, t', hm, rfl⟩ := exists_point_of_mem hR t
    obtain ⟨r, hr⟩ := (hK m hm).1.2 t'
    refine ⟨r, (hasTypeAt_res_iff m t').mp ?_⟩
    rw [hL' m hm]
    exact hr
  · have hk' : R (k ≫ g) := hk
    rw [← SubgroupSections.res_comp, hL' _ hk']
    exact (hK _ hk').le (hL''.res k)

/-- If `G_T` has a largest torus on flat neighbourhoods of the points, it has one over `T`. -/
theorem exists_isLargestTorus_of_flat [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (h : ∀ t : T.left, ∃ (V : Over S) (f : V ⟶ T) (v : V.left),
    f.left v = t ∧ Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ ∃ K : SubgroupSections G V, IsLargestTorus K) :
    ∃ K : SubgroupSections G T, IsLargestTorus K := by
  let R : Sieve T :=
    { arrows Z g := ∃ K : SubgroupSections G Z, IsLargestTorus K
      downward_closed {Z Z'} g hg k := by
        obtain ⟨K, hK⟩ := hg
        exact ⟨K.res k, hK.res k⟩ }
  exact exists_isLargestTorus_of_sieve (R := R) (mem_fpqc_of_flat R h) fun T' m hm ↦ hm

end Largest

section Multiplicative

/-- A finitely generated commutative group without torsion is isomorphic to some `ℤ ^ r`. -/
lemma exists_mulEquiv_torusChar (M : Type u) [CommGroup M] [Group.FG M] (h : ∀ (m : M) (n : ℕ), 0 < n → m ^ n = 1 → m = 1) :
    ∃ r : ℕ, Nonempty (M ≃* TorusChar.{u} r) := by
  have hf : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have ht : Module.IsTorsionFree ℤ (Additive M) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun n m hnm ↦ ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨hn, hm⟩ := hcon
    refine hm ?_
    have h1 : n.natAbs • m = 0 := by
      rcases Int.natAbs_eq n with e | e
      · rw [e] at hnm
        rwa [natCast_zsmul] at hnm
      · rw [e, neg_smul, neg_eq_zero, natCast_zsmul] at hnm
        exact hnm
    exact h (Additive.toMul m) n.natAbs (Int.natAbs_pos.mpr hn) h1
  let b := Module.finBasis ℤ (Additive M)
  let e : Additive M ≃+ (ULift.{u} (Fin (Module.finrank ℤ (Additive M))) → ℤ) :=
    (b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift)).toAddEquiv
  exact ⟨_, ⟨(MulEquiv.toAdditive.symm (e.trans (AddEquiv.additiveMultiplicative _).symm))⟩⟩

/-- 1.12 for the group `D(M)`: let `G` be equal to the image of a monomorphism from `D(M)` over `V`. Then `G_V` has a largest torus. -/
lemma exists_isLargestTorus_of_diagonalizable {M : Type u} [CommGroup M] [Group.FG M] {V : Over S}
    {φ : HomSections (Grp.mk (diagonalizableGroup S M)) G V} (hφ : IsMonoSections φ) (htop : ∀ ⦃Z : Over S⦄ (f : Z ⟶ V) (x : Z ⟶ G.X),
      x ∈ (imageSections φ).carrier f) : ∃ K : SubgroupSections G V, IsLargestTorus K := by
  let M₀ := M ⧸ CommGroup.torsion M
  let p : M →* M₀ := QuotientGroup.mk' (CommGroup.torsion M)
  have hM₀ : ∀ (m : M₀) (n : ℕ), 0 < n → m ^ n = 1 → m = 1 := by
    intro m n hn hm
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ m
    rw [← map_pow] at hm
    have h1 : a ^ n ∈ CommGroup.torsion M := (QuotientGroup.eq_one_iff _).mp hm
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    have h2 : IsOfFinOrder (a ^ n) := h1
    exact (isOfFinOrder_pow.mp h2).resolve_right hn.ne'
  obtain ⟨r, ⟨ε⟩⟩ := exists_mulEquiv_torusChar M₀ hM₀
  have hmono : Mono (diagonalizableMap S p) := by
    have h1 := isClosedImmersion_diagonalizableMap (S := S) (u := p) (QuotientGroup.mk'_surjective _)
    exact (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (diagonalizableMap S p).left))
  let ψ : HomSections (Grp.mk (diagonalizableGroup S M₀)) G V := precompSections (Grp.ofHom (diagonalizableMap S p)) φ
  have hψ : IsMonoSections ψ := fun Z f x y hxy ↦ (cancel_mono (diagonalizableMap S p)).mp (hφ f hxy)
  have hlft : LocallyOfFiniteType (Grp.mk (diagonalizableGroup S M₀)).X.hom := inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S M₀).hom)
  have hm : IsMultSubgroup (imageSections ψ) := isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup S M₀) hψ
  refine ⟨imageSections ψ, ⟨hm, fun t ↦ ⟨r, (hasTypeAt_of_imageSections (𝟙 V) hψ (SubgroupSections.res_id _) t).of_mulEquiv ε⟩⟩, fun T' g L hL ↦ ?_⟩
  refine le_of_flat (hm.res g) fun t ↦ ?_
  obtain ⟨W, f, w, N, _, _, χ, hf, hw, hχ, e⟩ := hL.1.exists_etale t
  obtain ⟨θ, hθ⟩ := exists_factor_sections (hφ.res (f ≫ g)) χ fun Z k y ↦ htop _ _
  obtain ⟨O, v, hwO, hv⟩ := exists_opens_eq_diagonalizable θ w
  -- the group `N` has no torsion
  have hN : ∀ a : N, IsOfFinOrder a → a = 1 := by
    obtain ⟨s, hs⟩ := hL.2 t
    have h1 : HasTypeAt L t N := by
      rw [← hw]
      exact hasTypeAt_of_imageSections f hχ e w
    obtain ⟨δ⟩ := h1.unique hs
    intro a ha
    obtain ⟨n, hn, hna⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    refine δ.injective ?_
    rw [map_one]
    have h2 : δ a ^ n = 1 := by rw [← map_pow, hna, map_one]
    refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
    have h3 : n • (Multiplicative.toAdd (δ a)) i = 0 := congrFun (congrArg Multiplicative.toAdd h2) i
    exact (smul_eq_zero.mp h3).resolve_left hn.ne'
  -- so `v` factors through the quotient by the torsion
  let v' : M₀ →* N := QuotientGroup.lift _ v fun a ha ↦ by
    have h1 : IsOfFinOrder a := ha
    exact hN _ (v.isOfFinOrder h1)
  have hv' : v'.comp p = v := rfl
  have hflat : Flat f.left := inferInstance
  have hfp : LocallyOfFinitePresentation f.left := inferInstance
  refine ⟨Over.mk (O.ι ≫ W.hom), openIncl O ≫ f, ⟨w, hwO⟩, hw, inferInstanceAs (Flat (O.ι ≫ f.left)),
    inferInstanceAs (LocallyOfFinitePresentation (O.ι ≫ f.left)), fun Z k x hx ↦ ?_⟩
  rw [SubgroupSections.mem_res, ← Category.assoc, ← SubgroupSections.mem_res, e] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨y ≫ diagonalizableMap S v', ?_⟩
  have h1 := congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup S N)) G W ↦ κ.app (k ≫ openIncl O) y) hθ
  refine Eq.trans ?_ h1
  have h2 := congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup S N)) (Grp.mk (diagonalizableGroup S M)) (Over.mk (O.ι ≫ W.hom)) ↦ κ.app k y) hv
  have h3 : θ.app (k ≫ openIncl O) y = y ≫ diagonalizableMap S v := h2
  change φ.app (((k ≫ openIncl O ≫ f) ≫ g)) ((y ≫ diagonalizableMap S v') ≫ diagonalizableMap S p) = φ.app ((k ≫ openIncl O) ≫ f ≫ g) (θ.app (k ≫ openIncl O) y)
  rw [h3]
  have h4 : (y ≫ diagonalizableMap S v') ≫ diagonalizableMap S p = y ≫ diagonalizableMap S v := by
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
      MonoidHom.comp_assoc, hv']
  rw [h4]
  congr 1

/-- XII 1.12: a group `G` of multiplicative type and of finite type over `S` has a largest torus. It is a maximal torus (and so the only one), and it
contains every subtorus of `G`. -/
theorem exists_isLargestTorus_of_isMultiplicativeType (hG : IsMultiplicativeType G) [LocallyOfFiniteType G.X.hom] (T : Over S) :
    ∃ K : SubgroupSections G T, IsLargestTorus K := by
  have := hG.isAffineHom
  have hid : IsMonoSections (constSections (𝟙 G) T) := fun Z f x y hxy ↦ by
    have h1 : x ≫ 𝟙 G.X = y ≫ 𝟙 G.X := hxy
    rwa [Category.comp_id, Category.comp_id] at h1
  have hm := isMultSubgroup_imageSections hG hid
  refine exists_isLargestTorus_of_flat fun t ↦ ?_
  obtain ⟨V, f, v, M, _, _, φ, hf, hv, hφ, e⟩ := hm.exists_etale t
  refine ⟨V, f, v, hv, inferInstance, inferInstance, exists_isLargestTorus_of_diagonalizable hφ fun Z k x ↦ ?_⟩
  rw [← e]
  exact ⟨x, Category.comp_id x⟩

end Multiplicative

section Commute

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S}

/-- Over an algebraically closed field, let `u : D(ℤ ^ n) ⟶ G` be a homomorphism with values in a subgroup `L` of multiplicative type, such that the
points of `L` come from points of `D(ℤ ^ n)` after an epimorphism. Then `L` is a torus. -/
lemma isTorusSubgroup_of_epi {N : Type u} [CommGroup N] (hN : ∀ (a : N) (n : ℕ), 0 < n → a ^ n = 1 → a = 1) {L : SubgroupSections G (Over.mk q)}
    (hL : IsMultSubgroup L) (u : HomSections (Grp.mk (diagonalizableGroup S N)) G (Over.mk q))
    (hu : ∀ ⦃Z : Over S⦄ (f : Z ⟶ Over.mk q) (y : Z ⟶ diagonalizableGroup S N), u.app f y ∈ L.carrier f)
    (hsurj : ∀ ⦃Z : Over S⦄ (f : Z ⟶ Over.mk q) (x : Z ⟶ G.X), x ∈ L.carrier f → ∃ (Z' : Over S) (k : Z' ⟶ Z) (y : Z' ⟶ diagonalizableGroup S N),
      Epi k ∧ u.app (k ≫ f) y = k ≫ x) : IsTorusSubgroup L := by
  obtain ⟨M, _, _, φ, hφ, rfl⟩ := exists_imageSections_of_isAlgClosed hL
  obtain ⟨θ, hθ⟩ := exists_factor_sections hφ u hu
  obtain ⟨v, rfl⟩ := exists_eq_diagonalizable_of_field q θ
  have hne : Nonempty (Over.mk q).left := ⟨closedPoint Ω⟩
  -- the kernel of `v` is trivial
  let i : v.ker →* M := v.ker.subtype
  have hi : v.comp i = 1 := MonoidHom.ext fun a ↦ a.2
  have h1 : constSections (Grp.ofHom (diagonalizableMap S i)) (Over.mk q) = constSections (Grp.ofHom (diagonalizableMap S (1 : v.ker →* M))) (Over.mk q) := by
    refine HomSections.ext_app fun Z f (x : Z ⟶ diagonalizableGroup S M) ↦ ?_
    change x ≫ diagonalizableMap S i = x ≫ diagonalizableMap S (1 : v.ker →* M)
    obtain ⟨Z', k, y, hk, hy⟩ := hsurj f (φ.app f x) ⟨x, rfl⟩
    rw [← cancel_epi k]
    have h2 : y ≫ diagonalizableMap S v = k ≫ x := by
      refine hφ (k ≫ f) ?_
      rw [φ.app_comp, ← hy, ← hθ]
      rfl
    rw [← Category.assoc, ← Category.assoc, ← h2]
    refine (diagonalizableGroupPoints Z').injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
      MonoidHom.comp_assoc, hi]
    refine MonoidHom.ext fun a ↦ ?_
    change diagonalizableGroupPoints Z' y 1 = diagonalizableGroupPoints Z' (y ≫ diagonalizableMap S v) 1
    rw [map_one, map_one]
  have h3 := eq_of_constSections_diagonalizable h1
  have hinj : Function.Injective v := (injective_iff_map_eq_one v).mpr fun a ha ↦ show i ⟨a, ha⟩ = 1 from DFunLike.congr_fun h3 ⟨a, ha⟩
  obtain ⟨r, ⟨ε⟩⟩ := exists_mulEquiv_torusChar M fun a n hn ha ↦ hinj (by
    rw [map_one]
    exact hN _ n hn (by rw [← map_pow, ha, map_one]))
  refine isTorusSubgroup_of_hasRankAt hL (r := r) ?_
  exact (hasTypeAt_of_imageSections (𝟙 _) hφ (SubgroupSections.res_id _) (closedPoint Ω)).of_mulEquiv ε

omit [IsAlgClosed Ω] [Field Ω] in
/-- The product of two homomorphisms `D(M) ⟶ G` and `D(M') ⟶ G` whose values commute, as a homomorphism from `D(M × M')`. -/
noncomputable def prodSections {M M' : Type u} [CommGroup M] [CommGroup M'] (φ : HomSections (Grp.mk (diagonalizableGroup S M)) G T)
    (ψ : HomSections (Grp.mk (diagonalizableGroup S M')) G T) (hc : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ diagonalizableGroup S M)
      (y : Z ⟶ diagonalizableGroup S M'), φ.app f x * ψ.app f y = ψ.app f y * φ.app f x) :
    HomSections (Grp.mk (diagonalizableGroup S (M × M'))) G T :=
  HomSections.mk' (fun Z f (x : Z ⟶ diagonalizableGroup S (M × M')) ↦
      φ.app f (x ≫ diagonalizableMap S (MonoidHom.inl M M')) * ψ.app f (x ≫ diagonalizableMap S (MonoidHom.inr M M')))
    (fun Z f (x y : Z ⟶ diagonalizableGroup S (M × M')) ↦ by
      have h1 : (x * y) ≫ diagonalizableMap S (MonoidHom.inl M M') =
          (x ≫ diagonalizableMap S (MonoidHom.inl M M')) * (y ≫ diagonalizableMap S (MonoidHom.inl M M')) := MonObj.mul_comp _ _ _
      have h2 : (x * y) ≫ diagonalizableMap S (MonoidHom.inr M M') =
          (x ≫ diagonalizableMap S (MonoidHom.inr M M')) * (y ≫ diagonalizableMap S (MonoidHom.inr M M')) := MonObj.mul_comp _ _ _
      dsimp only
      rw [h1, h2]
      have h3 := φ.app_mul f (x ≫ diagonalizableMap S (MonoidHom.inl M M')) (y ≫ diagonalizableMap S (MonoidHom.inl M M'))
      have h4 := ψ.app_mul f (x ≫ diagonalizableMap S (MonoidHom.inr M M')) (y ≫ diagonalizableMap S (MonoidHom.inr M M'))
      refine (congrArg₂ (· * ·) h3 h4).trans ?_
      have h5 := hc f (y ≫ diagonalizableMap S (MonoidHom.inl M M')) (x ≫ diagonalizableMap S (MonoidHom.inr M M'))
      simp only [_root_.mul_assoc]
      congr 1
      rw [← _root_.mul_assoc, h5, _root_.mul_assoc])
    fun Z Z' f h x ↦ by
      dsimp only
      rw [Category.assoc, Category.assoc, φ.app_comp, ψ.app_comp, MonObj.comp_mul]

variable [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- XII 1.14: let `K` be a maximal torus of `G_T`, and `R` a subtorus which commutes with `K`. Then `R` is contained in `K`. (SGA: `G` is of finite
presentation over `S`. Here it is also affine.) -/
theorem le_of_commute {K R : SubgroupSections G T} (hK : IsMaximalTorus K) (hR : IsTorusSubgroup R) (hc : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x y : Z ⟶ G.X),
    x ∈ R.carrier f → y ∈ K.carrier f → x * y = y * x) : R ≤ K := by
  refine le_of_flat hK.1.1 fun t ↦ ?_
  -- split both tori over an étale neighbourhood
  obtain ⟨V₁, f₁, v₁, M₁, _, _, φ₁, hf₁, hv₁, hφ₁, e₁⟩ := hR.1.exists_etale t
  obtain ⟨V₂, f₂, v₂, M₂, _, _, φ₂, hf₂, hv₂, hφ₂, e₂⟩ := hK.1.1.exists_etale t
  obtain ⟨p, hp₁, hp₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := f₁.left) (g := f₂.left) v₁ v₂ (hv₁.trans hv₂.symm)
  let V : Over S := Over.mk (pullback.fst f₁.left f₂.left ≫ V₁.hom)
  let a₁ : V ⟶ V₁ := Over.homMk (pullback.fst f₁.left f₂.left) rfl
  let a₂ : V ⟶ V₂ := Over.homMk (pullback.snd f₁.left f₂.left) (by
    change _ = pullback.fst f₁.left f₂.left ≫ V₁.hom
    rw [← Over.w f₁, ← Over.w f₂, pullback.condition_assoc])
  have ha : a₁ ≫ f₁ = a₂ ≫ f₂ := Over.OverMorphism.ext pullback.condition
  let f : V ⟶ T := a₁ ≫ f₁
  have hf : Etale f.left := inferInstanceAs (Etale (pullback.fst f₁.left f₂.left ≫ f₁.left))
  let φ := φ₁.res a₁
  let ψ := φ₂.res a₂
  have hφ : IsMonoSections φ := hφ₁.res a₁
  have hψ : IsMonoSections ψ := hφ₂.res a₂
  have eR : R.res f = imageSections φ := by
    change R.res (a₁ ≫ f₁) = _
    rw [SubgroupSections.res_comp, e₁, res_imageSections]
  have eK : K.res f = imageSections ψ := by
    change K.res (a₁ ≫ f₁) = _
    rw [ha, SubgroupSections.res_comp, e₂, res_imageSections]
  -- the groups of characters have no torsion
  have htors {M : Type u} [CommGroup M] [Group.FG M] {L : SubgroupSections G T} (hL : IsTorusSubgroup L) (hM : HasTypeAt L t M) (b : M) (n : ℕ)
      (hn : 0 < n) (hb : b ^ n = 1) : b = 1 := by
    obtain ⟨s, hs⟩ := hL.2 t
    obtain ⟨δ⟩ := hM.unique hs
    refine δ.injective ?_
    rw [map_one]
    have h2 : δ b ^ n = 1 := by rw [← map_pow, hb, map_one]
    refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
    have h3 : n • (Multiplicative.toAdd (δ b)) i = 0 := congrFun (congrArg Multiplicative.toAdd h2) i
    exact (smul_eq_zero.mp h3).resolve_left hn.ne'
  have hM₁ : HasTypeAt R t M₁ := by
    rw [← hv₁]
    exact hasTypeAt_of_imageSections f₁ hφ₁ e₁ v₁
  have hM₂ : HasTypeAt K t M₂ := by
    rw [← hv₂]
    exact hasTypeAt_of_imageSections f₂ hφ₂ e₂ v₂
  have hprod (b : M₁ × M₂) (n : ℕ) (hn : 0 < n) (hb : b ^ n = 1) : b = 1 :=
    Prod.ext (htors hR hM₁ b.1 n hn (congrArg Prod.fst hb)) (htors hK.1 hM₂ b.2 n hn (congrArg Prod.snd hb))
  -- the image of the product
  have hcomm ⦃Z : Over S⦄ (k : Z ⟶ V) (x : Z ⟶ diagonalizableGroup S M₁) (y : Z ⟶ diagonalizableGroup S M₂) :
      φ.app k x * ψ.app k y = ψ.app k y * φ.app k x := by
    refine hc (k ≫ f) _ _ ?_ ?_
    · rw [← SubgroupSections.mem_res, eR]
      exact ⟨x, rfl⟩
    · rw [← SubgroupSections.mem_res, eK]
      exact ⟨y, rfl⟩
  let u := prodSections φ ψ hcomm
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S (M₁ × M₂))
  have hD : IsMultiplicativeType ((GroupScheme.baseChange V.hom).obj D) := (isMultiplicativeType_diagonalizableGroup S _).baseChange _
  have i1 : LocallyOfFiniteType ((GroupScheme.baseChange V.hom).obj D).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (diagonalizableGroup S (M₁ × M₂)).hom V.hom))
  have i2 : IsAffineHom ((GroupScheme.baseChange V.hom).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom V.hom inferInstance
  have i3 : LocallyOfFinitePresentation ((GroupScheme.baseChange V.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom V.hom))
  obtain ⟨-, C, -, q₀, w, hqw, -, -, -, -, hC, hCft, q1, q2, q3, hw⟩ := exists_factorization_of_finitePresentation hD (homOfSectionsOver u)
  have hwm : Mono w.hom.hom := by
    refine ⟨fun {Z} x y hxy ↦ ?_⟩
    have h1 : (x * y⁻¹) ≫ w.hom.hom = 1 := by rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hw (toUnit Z) _ h1)
  let I : SubgroupSections G V := SubgroupSections.image w
  have hI : IsMultSubgroup I := ⟨C, w, hC, hCft, hwm, rfl⟩
  have huI ⦃Z : Over S⦄ (k : Z ⟶ V) (y : Z ⟶ diagonalizableGroup S (M₁ × M₂)) : u.app k y ∈ I.carrier k := by
    refine ⟨leftPoints D k y ≫ q₀.hom.hom, ?_⟩
    have h1 : q₀.hom.hom ≫ w.hom.hom = (homOfSectionsOver u).hom.hom := congrArg (fun m ↦ m.hom.hom) hqw
    exact (Category.assoc _ _ _).trans ((congrArg (leftPoints D k y ≫ ·) h1).trans (leftPoints_app u k y))
  have hIu ⦃Z : Over S⦄ (k : Z ⟶ V) (x : Z ⟶ G.X) (hx : x ∈ I.carrier k) : ∃ (Z' : Over S) (j : Z' ⟶ Z) (y : Z' ⟶ diagonalizableGroup S (M₁ × M₂)),
      Epi j ∧ u.app (j ≫ k) y = j ≫ x := by
    obtain ⟨c, hcx⟩ := hx
    obtain ⟨Z₁, j, y, j1, j2, j3, hy⟩ := exists_lift_fpqc q₀.hom.hom c
    let Z' : Over S := (Over.map V.hom).obj Z₁
    let j' : Z' ⟶ Z := (Over.map V.hom).map j ≫ (overLeftIso k).hom
    have hj' : Epi j' := by
      have h1 : Epi ((Over.map V.hom).map j) := by
        have g1 : Flat ((Over.map V.hom).map j).left := j1
        have g2 : Surjective ((Over.map V.hom).map j).left := j2
        have g3 : QuasiCompact ((Over.map V.hom).map j).left := j3
        exact epi_of_fpqc _
      infer_instance
    refine ⟨Z', j', GroupScheme.pointsMulEquiv V.hom _ Z₁ y, hj', ?_⟩
    have h1 : y ≫ (homOfSectionsOver u).hom.hom = j ≫ leftPoints G k x := by
      have h2 : q₀.hom.hom ≫ w.hom.hom = (homOfSectionsOver u).hom.hom := congrArg (fun m ↦ m.hom.hom) hqw
      rw [← h2, ← Category.assoc, hy, Category.assoc, hcx]
      rfl
    have h2 := congrArg (GroupScheme.pointsMulEquiv V.hom G.X Z₁) h1
    have h3 := (comp_homOfSectionsOver u y).symm.trans h2
    have h4 : (mapHom Z₁ : (Over.map V.hom).obj Z₁ ⟶ V) = j' ≫ k := by
      refine Over.OverMorphism.ext ?_
      have e1 : j.left ≫ (overLeft k).hom = Z₁.hom := Over.w j
      change Z₁.hom = (j.left ≫ 𝟙 _) ≫ k.left
      rw [Category.comp_id]
      exact e1.symm
    rw [← h4]
    refine h3.trans ?_
    refine (GroupScheme.pointsMulEquiv_comp V.hom G.X j _).trans ?_
    rw [pointsMulEquiv_leftPoints, ← Category.assoc]
  -- the image contains both tori
  have hφI : imageSections φ ≤ I := fun Z k x ⟨y, hy⟩ ↦ by
    have h1 := huI k (y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂))
    have h2 : u.app k (y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) = x := by
      change φ.app k ((y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂)) *
        ψ.app k ((y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂)) = x
      have e3 : (y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂) = y := by
        refine (diagonalizableGroupPoints Z).injective ?_
        rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc, MonoidHom.fst_comp_inl,
          MonoidHom.comp_id]
      have e4 : (y ≫ diagonalizableMap S (MonoidHom.fst M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂) = 1 := by
        refine (diagonalizableGroupPoints Z).injective ?_
        rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc, MonoidHom.fst_comp_inr,
          map_one]
        exact MonoidHom.ext fun a ↦ map_one (diagonalizableGroupPoints Z y)
      rw [e3, e4]
      have e5 : ψ.app k (1 : Z ⟶ diagonalizableGroup S M₂) = 1 := map_one (ψ.1 (op Z) k.op)
      rw [e5, _root_.mul_one]
      exact hy
    rwa [h2] at h1
  have hψI : imageSections ψ ≤ I := fun Z k x ⟨y, hy⟩ ↦ by
    have h1 := huI k (y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂))
    have h2 : u.app k (y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) = x := by
      change φ.app k ((y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂)) *
        ψ.app k ((y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂)) = x
      have e3 : (y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inr M₁ M₂) = y := by
        refine (diagonalizableGroupPoints Z).injective ?_
        rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc, MonoidHom.snd_comp_inr,
          MonoidHom.comp_id]
      have e4 : (y ≫ diagonalizableMap S (MonoidHom.snd M₁ M₂)) ≫ diagonalizableMap S (MonoidHom.inl M₁ M₂) = 1 := by
        refine (diagonalizableGroupPoints Z).injective ?_
        rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc, MonoidHom.snd_comp_inl,
          map_one]
        exact MonoidHom.ext fun a ↦ map_one (diagonalizableGroupPoints Z y)
      rw [e3, e4]
      have e5 : φ.app k (1 : Z ⟶ diagonalizableGroup S M₁) = 1 := map_one (φ.1 (op Z) k.op)
      rw [e5, _root_.one_mul]
      exact hy
    rwa [h2] at h1
  -- the image is a torus on the geometric fibres, so it is equal to `K`
  have hKI : K.res f = I := by
    rw [eK]
    refine eq_of_le_of_hasTypeAt (by rw [← eK]; exact hK.1.1.res f) hI hψI fun v ↦ ?_
    let c : Over.mk (geomPointOver v ≫ V.hom) ⟶ V := Over.homMk (geomPointOver v) rfl
    have hcv : c.left (closedPoint _) = v := geomPointOver_apply v
    have hIt : IsTorusSubgroup (I.res c) := isTorusSubgroup_of_epi hprod (hI.res c) (u.res c) (fun Z k y ↦ huI _ _) fun Z k x hx ↦ by
      obtain ⟨Z', j, y, hj, e⟩ := hIu (k ≫ c) x hx
      refine ⟨Z', j, y, hj, ?_⟩
      rw [HomSections.res_app, Category.assoc]
      exact e
    have hm := hK.2 _ _ (c ≫ f)
    rw [SubgroupSections.res_comp, eK] at hm
    have h1 : (imageSections ψ).res c = I.res c := le_antisymm (res_mono hψI c) (hm.2 hIt (res_mono hψI c))
    obtain ⟨M, _, _, hM⟩ := hI.exists_hasTypeAt v
    refine ⟨M, inferInstance, inferInstance, ?_, hM⟩
    rw [← hcv] at hM ⊢
    refine (hasTypeAt_res_iff c _).mp ?_
    rw [h1]
    exact (hasTypeAt_res_iff c _).mpr hM
  refine ⟨V, f, p, ?_, inferInstance, inferInstance, ?_⟩
  · change f₁.left (pullback.fst f₁.left f₂.left p) = t
    rw [hp₁, hv₁]
  · rw [hKI, eR]
    exact hφI

/-- A central maximal torus contains every subtorus, also after base change. -/
lemma IsMaximalTorus.isLargestTorus {K : SubgroupSections G T} (hK : IsMaximalTorus K) (hc : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x y : Z ⟶ G.X),
    y ∈ K.carrier f → x * y = y * x) : IsLargestTorus K :=
  ⟨hK.1, fun _ g _ hL ↦ le_of_commute (hK.res g) hL fun _ f x y _ hy ↦ hc (f ≫ g) x y hy⟩

/-- XII 1.13: let `G` be a group of finite presentation over `S`. If `G` has a central maximal torus locally for the topology fpqc, then `G` has a largest
torus. It is a maximal torus (and so the only one). (SGA does not assume that `G` is affine.) -/
theorem exists_isLargestTorus_of_central {R : Sieve T} (hR : R ∈ fpqc S T) (h : ∀ ⦃T' : Over S⦄ (m : T' ⟶ T), R m → ∃ K : SubgroupSections G T',
    IsMaximalTorus K ∧ ∀ ⦃Z : Over S⦄ (f : Z ⟶ T') (x y : Z ⟶ G.X), y ∈ K.carrier f → x * y = y * x) :
    ∃ K : SubgroupSections G T, IsLargestTorus K :=
  exists_isLargestTorus_of_sieve hR fun _ m hm ↦ by
    obtain ⟨K, hK, hc⟩ := h m hm
    exact ⟨K, hK.isLargestTorus hc⟩

omit [LocallyOfFinitePresentation G.X.hom] in
/-- XII 1.15: let `G` be a commutative smooth affine group over `S` whose reductive rank is locally constant. Then `G` has a largest torus. It is a maximal
torus (and so the only one), and it contains every subtorus of `G`. -/
theorem exists_isLargestTorus_of_comm [Smooth G.X.hom] [IsCommMonObj G.X] (hr : IsLocallyConstant (reductiveRank G)) (T : Over S) :
    ∃ K : SubgroupSections G T, IsLargestTorus K := by
  have hT : ∃ K : SubgroupSections G (𝟙_ (Over S)), IsLargestTorus K := by
    refine exists_isLargestTorus_of_flat fun s ↦ ?_
    obtain ⟨U, hU, hs, hU'⟩ := (IsLocallyConstant.iff_exists_open _).mp hr s
    obtain ⟨V, f, K, hf, -, ⟨v, hv⟩, -, hK⟩ := exists_etale_maximalTorus (G := G) ⟨⟨U, hU⟩, hs, hU'⟩ ⊤ trivial
    have h1 : (toUnit (Over.mk f)).left = f := (Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk f)))
    have h2 : Etale (toUnit (Over.mk f)).left := by
      rw [h1]
      exact hf
    refine ⟨Over.mk f, toUnit _, v, ?_, inferInstance, inferInstance, K, hK.isLargestTorus fun Z k x y _ ↦ mul_comm x y⟩
    rw [h1]
    exact hv
  obtain ⟨K, hK⟩ := hT
  exact ⟨K.res (toUnit T), hK.res _⟩

end Commute

end SGA.SGA3.ExposeXII
