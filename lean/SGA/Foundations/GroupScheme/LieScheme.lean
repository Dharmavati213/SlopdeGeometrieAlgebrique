/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieBracket
import SGA.Foundations.GroupScheme.SquareZeroScheme

/-!
# Every scheme satisfies (E), and every group scheme is very good

Let `S` be a scheme. Points of a scheme `X` over `S` with values in square-zero thickenings can be
glued, because the thickenings are pushouts of schemes over affine opens (Stacks 0ET0).

* `SquareZeroPushout.conditionE_of_representableBy`: a functor on schemes over `S` represented
  by a scheme satisfies (E) (SGA 3 II 2.2, 3.5.1).
* `SquareZeroPushout.exists_τ_comp`: a map `I(I(T)) ⟶ X` that is constant on both axes comes from a
  unique map `I(T) ⟶ X` through the product `t t'`. This gives SGA 3 II 4.6.1: the Lie functor of a
  group scheme is a good module.
* `SquareZeroPushout.swap_comp`: a map `I(I(T)) ⟶ X` with equal restrictions to the two axes is
  symmetric. This gives `[x, x] = 0`.
* `veryGoodGroup_of_representableBy`, and the instance for `yonedaGrpObj G`: every group functor
  represented by a scheme is very good (SGA 3 II 4.11.2).

SGA proves 2.2 and 4.11.2 with differentials and with derivations of the structure sheaf. The proofs
here use only the gluing of schemes along thickenings.

## References

* SGA 3, Exposé II, 2.2, 3.5.1, 4.6.1, 4.11.2.
-/

set_option linter.unusedSectionVars false

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

open SquareZero

variable {S : Scheme.{u}}

/-- The ring functor of the base. -/
local notation "𝒪" => structureRing _

namespace SquareZeroPushout

/-- A commutative square of affine schemes over `S` is a pushout square of schemes if its functions
form a pullback square of rings and `i₁` is surjective on functions. -/
lemma isPushout_left_of_isAffine {Y₀ Y₁ Y₂ Y : Over S} [IsAffine Y₀.left] [IsAffine Y₁.left]
    [IsAffine Y₂.left] [IsAffine Y.left] {i₁ : Y₀ ⟶ Y₁} {i₂ : Y₀ ⟶ Y₂} {j₁ : Y₁ ⟶ Y}
    {j₂ : Y₂ ⟶ Y} (w : i₁ ≫ j₁ = i₂ ≫ j₂)
    (hinj : ∀ a b : (𝒪).obj (op Y), res 𝒪 j₁ a =
      res 𝒪 j₁ b → res 𝒪 j₂ a = res 𝒪 j₂ b → a = b)
    (hex : ∀ (a : (𝒪).obj (op Y₁)) (b : (𝒪).obj (op Y₂)),
      res 𝒪 i₁ a = res 𝒪 i₂ b →
      ∃ c : (𝒪).obj (op Y), res 𝒪 j₁ c = a ∧
        res 𝒪 j₂ c = b)
    (hsurj : Function.Surjective (res 𝒪 i₁)) :
    IsPushout i₁.left i₂.left j₁.left j₂.left :=
  isPushout_of_isAffine congr(($w).left) hinj hex hsurj

section AffinePushouts

variable (T : Over S) [IsAffine T.left] (M N : Type u) [AddCommGroup M]
  [Module ((𝒪).obj (op T)) M] [AddCommGroup N] [Module ((𝒪).obj (op T)) N]

lemma exists_add (s : (𝒪).obj (op (I 𝒪 T M))) :
    ∃ (a : (𝒪).obj (op T)) (m : M), s = res 𝒪 (ρ 𝒪 T M) a + coord T M m := by
  obtain ⟨p, hp⟩ := (bijective_of_isAffine T M).2 s
  exact ⟨p.1, p.2, hp.symm⟩

variable {T M} in
lemma add_inj {a a' : (𝒪).obj (op T)} {m m' : M}
    (h : res 𝒪 (ρ 𝒪 T M) a + coord T M m = res 𝒪 (ρ 𝒪 T M) a' + coord T M m') :
    a = a' ∧ m = m' := by
  have := (bijective_of_isAffine T M).1 (a₁ := (a, m)) (a₂ := (a', m')) h
  exact ⟨congr(($this).1), congr(($this).2)⟩

lemma res_zero_add (a : (𝒪).obj (op T)) (m : M) :
    res 𝒪 (zero 𝒪 T M) (res 𝒪 (ρ 𝒪 T M) a + coord T M m) = a := by
  rw [map_add, res_zero_ρ, res_zero_coord, add_zero]

variable {M N} in
lemma res_mapLin_add (g : M →ₗ[(𝒪).obj (op T)] N) (a : (𝒪).obj (op T)) (m : M) :
    res 𝒪 (mapLin 𝒪 g) (res 𝒪 (ρ 𝒪 T M) a + coord T M m) =
      res 𝒪 (ρ 𝒪 T N) a + coord T N (g m) := by
  rw [map_add, res_mapLin_ρ, res_mapLin_coord]

/-- Over an affine scheme, `I(T, M × N)` is the pushout of `I(T, M)` and `I(T, N)` over `T`. -/
lemma isPushout_E : IsPushout (zero 𝒪 T M).left (zero 𝒪 T N).left
    (mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N)).left
    (mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N)).left := by
  refine isPushout_left_of_isAffine ?_ ?_ ?_ ?_
  · rw [zero_mapLin, zero_mapLin]
  · intro a b h₁ h₂
    obtain ⟨a, ⟨m, n⟩, rfl⟩ := exists_add T (M × N) a
    obtain ⟨a', ⟨m', n'⟩, rfl⟩ := exists_add T (M × N) b
    rw [res_mapLin_add, res_mapLin_add] at h₁ h₂
    obtain ⟨ha, hm⟩ := add_inj h₁
    obtain ⟨-, hn⟩ := add_inj h₂
    have hm' : m = m' := hm
    have hn' : n = n' := hn
    rw [ha, hm', hn']
  · intro a b h
    obtain ⟨a, m, rfl⟩ := exists_add T M a
    obtain ⟨b, n, rfl⟩ := exists_add T N b
    rw [res_zero_add, res_zero_add] at h
    subst h
    exact ⟨res 𝒪 (ρ 𝒪 T (M × N)) a + coord T (M × N) (m, n), res_mapLin_add T _ _ _,
      res_mapLin_add T _ _ _⟩
  · intro a
    exact ⟨res 𝒪 (ρ 𝒪 T M) a, res_zero_ρ 𝒪 M a⟩

end AffinePushouts

section E

variable {T : Over S} {M N : Type u} [AddCommGroup M]
  [Module ((𝒪).obj (op T)) M] [AddCommGroup N] [Module ((𝒪).obj (op T)) N]
  [Module.Free ((𝒪).obj (op T)) M] [Module.Finite ((𝒪).obj (op T)) M]
  [Module.Free ((𝒪).obj (op T)) N] [Module.Finite ((𝒪).obj (op T)) N]

section Aux

variable {ι κ : Type u} [Finite ι] [Finite κ] (b : Module.Basis ι ((𝒪).obj (op T)) M)
  (c : Module.Basis κ ((𝒪).obj (op T)) N) {T' : Over S} (f : T' ⟶ T)

omit [Module.Free ((𝒪).obj (op T)) M] [Module.Finite ((𝒪).obj (op T)) M]
  [Module.Free ((𝒪).obj (op T)) N] [Module.Finite ((𝒪).obj (op T)) N]

lemma prodMap_resBasis_smul (a : (𝒪).obj (op T)) (m : M × N) :
    ((resBasis f b).prodMap (resBasis f c)) (a • m) =
      res 𝒪 f a • ((resBasis f b).prodMap (resBasis f c)) m :=
  Prod.ext (resBasis_smul f b a m.1) (resBasis_smul f c a m.2)

/-- The map `I(T', O(T')^ι × O(T')^κ) ⟶ I(T, M × N)` defined by bases. -/
noncomputable def mapBasisProd :
    I 𝒪 T' ((ι → (𝒪).obj (op T')) × (κ → (𝒪).obj (op T'))) ⟶ I 𝒪 T (M × N) :=
  SquareZero.map 𝒪 f ((resBasis f b).prodMap (resBasis f c)) (prodMap_resBasis_smul b c f)

lemma isPullback_mapBasisProd : IsPullback (mapBasisProd b c f) (ρ 𝒪 T' _) (ρ 𝒪 T (M × N)) f :=
  isPullback_map _ f _ _ (b.prod c) ((Pi.basisFun _ _).prod (Pi.basisFun _ _)) (by
    rintro (i | i)
    · simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      exact Prod.ext (resBasis_basis f b i) (map_zero (resBasis f c))
    · simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
      exact Prod.ext (map_zero (resBasis f b)) (resBasis_basis f c i))

lemma mapLin_fst_mapBasisProd : mapLin 𝒪 (LinearMap.fst _ _ _) ≫ mapBasisProd b c f =
    mapBasis f b ≫ mapLin 𝒪 (LinearMap.fst _ M N) :=
  (map_mapLin 𝒪 f _ (prodMap_resBasis_smul b c f) _ (resBasis_smul f b) _ _ fun _ ↦ rfl).symm

lemma mapLin_snd_mapBasisProd : mapLin 𝒪 (LinearMap.snd _ _ _) ≫ mapBasisProd b c f =
    mapBasis f c ≫ mapLin 𝒪 (LinearMap.snd _ M N) :=
  (map_mapLin 𝒪 f _ (prodMap_resBasis_smul b c f) _ (resBasis_smul f c) _ _ fun _ ↦ rfl).symm

end Aux

/-- A map out of `I(T, M × N)` is determined by its restrictions to `I(T, M)` and `I(T, N)`. -/
lemma hom_ext_prod {X : Scheme.{u}} {x y : (I 𝒪 T (M × N)).left ⟶ X}
    (h₁ : (mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N)).left ≫ x =
      (mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N)).left ≫ y)
    (h₂ : (mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N)).left ≫ x =
      (mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N)).left ≫ y) : x = y := by
  let b := Module.Free.chooseBasis ((𝒪).obj (op T)) M
  let c := Module.Free.chooseBasis ((𝒪).obj (op T)) N
  exact AffineLocal.hom_ext_of_isPushout (ρ 𝒪 T (M × N)).left
    (fun U ↦ isPullback_left (isPullback_mapBasisProd b c (overOpenι T U)))
    (a₁ := fun U ↦ (mapBasis (overOpenι T U) b).left)
    (a₂ := fun U ↦ (mapBasis (overOpenι T U) c).left)
    (fun U ↦ congr(($(mapLin_fst_mapBasisProd b c (overOpenι T U))).left))
    (fun U ↦ congr(($(mapLin_snd_mapBasisProd b c (overOpenι T U))).left))
    (fun U ↦ isPushout_E (overOpen T U) _ _) h₁ h₂

/-- Maps out of `I(T, M)` and `I(T, N)` that agree on `T` come from a map out of `I(T, M × N)`. -/
lemma exists_desc_prod {X : Scheme.{u}} (x : (I 𝒪 T M).left ⟶ X) (y : (I 𝒪 T N).left ⟶ X)
    (h : (zero 𝒪 T M).left ≫ x = (zero 𝒪 T N).left ≫ y) :
    ∃ z : (I 𝒪 T (M × N)).left ⟶ X,
      (mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N)).left ≫ z = x ∧
      (mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N)).left ≫ z = y := by
  let b := Module.Free.chooseBasis ((𝒪).obj (op T)) M
  let c := Module.Free.chooseBasis ((𝒪).obj (op T)) N
  refine AffineLocal.exists_desc (ρ 𝒪 T (M × N)).left
    (a₀ := fun U ↦ (overOpenι T U).left)
    (a₁ := fun U ↦ (mapBasis (overOpenι T U) b).left)
    (a₂ := fun U ↦ (mapBasis (overOpenι T U) c).left)
    (b₁ := fun U ↦ (ρ 𝒪 (overOpen T U) _).left)
    (b₂ := fun U ↦ (ρ 𝒪 (overOpen T U) _).left)
    (fun U ↦ isPullback_left (isPullback_mapBasisProd b c (overOpenι T U))) (fun U ↦ ?_)
    (fun U ↦ ?_) (fun U ↦ ?_) (fun U ↦ ?_)
    (fun U ↦ congr(($(mapLin_fst_mapBasisProd b c (overOpenι T U))).left))
    (fun U ↦ congr(($(mapLin_snd_mapBasisProd b c (overOpenι T U))).left))
    (fun U ↦ isPushout_E (overOpen T U) _ _) x y h
  · rw [← Over.comp_left, mapLin_ρ]
    exact isPullback_left (isPullback_mapBasis (overOpenι T U) b)
  · rw [← Over.comp_left, mapLin_ρ]
    exact isPullback_left (isPullback_mapBasis (overOpenι T U) c)
  · exact congr(($(SquareZero.zero_map 𝒪 (overOpenι T U) _ (resBasis_smul _ b))).left)
  · exact congr(($(SquareZero.zero_map 𝒪 (overOpenι T U) _ (resBasis_smul _ c))).left)

variable {X : Over S}

lemma over_hom_ext_prod {x y : I 𝒪 T (M × N) ⟶ X}
    (h₁ : mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N) ≫ x =
      mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N) ≫ y)
    (h₂ : mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N) ≫ x =
      mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N) ≫ y) : x = y := by
  ext1
  exact hom_ext_prod congr(($h₁).left) congr(($h₂).left)

lemma over_exists_desc_prod (x : I 𝒪 T M ⟶ X) (y : I 𝒪 T N ⟶ X)
    (h : zero 𝒪 T M ≫ x = zero 𝒪 T N ≫ y) :
    ∃ z : I 𝒪 T (M × N) ⟶ X, mapLin 𝒪 (LinearMap.fst ((𝒪).obj (op T)) M N) ≫ z = x ∧
      mapLin 𝒪 (LinearMap.snd ((𝒪).obj (op T)) M N) ≫ z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_desc_prod x.left y.left congr(($h).left)
  refine ⟨Over.homMk z (hom_ext_prod ?_ ?_), ?_, ?_⟩
  · rw [reassoc_of% hz₁, Over.w, Over.w]
  · rw [reassoc_of% hz₂, Over.w, Over.w]
  · ext1
    exact hz₁
  · ext1
    exact hz₂

end E

/-- A functor represented by a scheme satisfies condition (E) (SGA 3 II 2.2, 3.5.1). -/
lemma conditionE_of_representableBy {F : (Over S)ᵒᵖ ⥤ Type u} {X : Over S}
    (e : F.RepresentableBy X) : ConditionE (structureRing S) F where
  ext h₁ h₂ := by
    refine e.homEquiv.symm.injective (over_hom_ext_prod ?_ ?_)
    · rw [e.comp_homEquiv_symm, e.comp_homEquiv_symm]
      exact congrArg _ h₁
    · rw [e.comp_homEquiv_symm, e.comp_homEquiv_symm]
      exact congrArg _ h₂
  exists_lift a b h := by
    obtain ⟨z, h₁, h₂⟩ := over_exists_desc_prod (e.homEquiv.symm a) (e.homEquiv.symm b) (by
      rw [e.comp_homEquiv_symm, e.comp_homEquiv_symm]
      exact congrArg _ h)
    refine ⟨e.homEquiv z, ?_, ?_⟩
    · rw [← e.homEquiv_comp]
      exact (congrArg e.homEquiv h₁).trans (e.homEquiv.apply_symm_apply a)
    · rw [← e.homEquiv_comp]
      exact (congrArg e.homEquiv h₂).trans (e.homEquiv.apply_symm_apply b)

section Double

variable (T : Over S)

section Affine

variable [IsAffine T.left]

lemma exists_dual_add (s : (𝒪).obj (op (dual 𝒪 T))) : ∃ a b : (𝒪).obj (op T),
    s = res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T := by
  obtain ⟨a, b, rfl⟩ := exists_add T ((𝒪).obj (op T)) s
  exact ⟨a, b, by rw [coord_eq]⟩

variable {T} in
lemma dual_add_inj {a a' b b' : (𝒪).obj (op T)}
    (h : res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T =
      res 𝒪 (ρ 𝒪 T _) a' + res 𝒪 (ρ 𝒪 T _) b' * t 𝒪 T) : a = a' ∧ b = b' := by
  rw [← coord_eq, ← coord_eq] at h
  exact add_inj h

/-- The functions on `I(I(T))` are `a + b t + c t' + d t t'`. -/
lemma exists_double_add (s : (𝒪).obj (op (double 𝒪 T))) : ∃ a b c d : (𝒪).obj (op T),
    s = res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T) := by
  obtain ⟨p, q, rfl⟩ := exists_dual_add (dual 𝒪 T) s
  obtain ⟨a, b, rfl⟩ := exists_dual_add T p
  obtain ⟨c, d, rfl⟩ := exists_dual_add T q
  refine ⟨a, b, c, d, ?_⟩
  simp only [map_add, map_mul, dproj, res_comp, s₁, s₂]
  ring

variable {T} in
lemma double_add_inj {a b c d a' b' c' d' : (𝒪).obj (op T)}
    (h : res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T) =
      res 𝒪 (dproj 𝒪 T) a' + res 𝒪 (dproj 𝒪 T) b' * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c' * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) d' * (s₁ 𝒪 T * s₂ 𝒪 T)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e (a b c d : (𝒪).obj (op T)) : res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T + res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T) =
      res 𝒪 (ρ 𝒪 (dual 𝒪 T) _) (res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T) +
      res 𝒪 (ρ 𝒪 (dual 𝒪 T) _) (res 𝒪 (ρ 𝒪 T _) c + res 𝒪 (ρ 𝒪 T _) d * t 𝒪 T) *
        t 𝒪 (dual 𝒪 T) := by
    simp only [map_add, map_mul, dproj, res_comp, s₁, s₂]
    ring
  rw [e, e] at h
  obtain ⟨h₁, h₂⟩ := dual_add_inj h
  exact ⟨(dual_add_inj h₁).1, (dual_add_inj h₁).2, (dual_add_inj h₂).1, (dual_add_inj h₂).2⟩

/-- The restriction of a function to the cross. -/
lemma res_crossι_add (a b c d : (𝒪).obj (op T)) : res 𝒪 (crossι 𝒪 T)
    (res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T)) =
    res 𝒪 (ρ 𝒪 T _) a + coord T ((𝒪).obj (op T) × (𝒪).obj (op T)) (b, c) := by
  have hb : ((b, c) : (𝒪).obj (op T) × (𝒪).obj (op T)) = b • (1, 0) + c • (0, 1) := by simp
  simp only [map_add, map_mul, ← res_comp, crossι_dproj, res_crossι_s₁, res_crossι_s₂,
    coord_mul_coord, mul_zero, add_zero]
  rw [hb, map_add, coord_smul, coord_smul, add_assoc]

lemma crossι_surjective : Function.Surjective (res 𝒪 (crossι 𝒪 T)) := by
  intro s
  obtain ⟨a, ⟨b, c⟩, rfl⟩ := exists_add T ((𝒪).obj (op T) × (𝒪).obj (op T)) s
  exact ⟨res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) 0 * (s₁ 𝒪 T * s₂ 𝒪 T), res_crossι_add T a b c 0⟩

/-- Over an affine scheme, `I(T)` is obtained from `I(I(T))` by contracting the two axes. -/
lemma isPushout_τ : IsPushout (crossι 𝒪 T).left (ρ 𝒪 T ((𝒪).obj (op T) × (𝒪).obj (op T))).left
    (τ 𝒪 T).left (zero 𝒪 T ((𝒪).obj (op T))).left := by
  have hτ (a b : (𝒪).obj (op T)) :
      res 𝒪 (τ 𝒪 T) (res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T) =
      res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) 0 * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) 0 * s₂ 𝒪 T +
        res 𝒪 (dproj 𝒪 T) b * (s₁ 𝒪 T * s₂ 𝒪 T) := by
    simp only [map_add, map_mul, ← res_comp, τ_ρ, res_τ_t, map_zero, zero_mul, add_zero]
  have h0 (a b : (𝒪).obj (op T)) : res 𝒪 (zero 𝒪 T ((𝒪).obj (op T)))
      (res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T) = a := by
    rw [map_add, map_mul, res_zero_t, mul_zero, add_zero, res_zero_ρ]
  refine isPushout_left_of_isAffine ?_ ?_ ?_ (crossι_surjective T)
  · rw [crossι_τ]
  · intro x y h₁ _
    obtain ⟨a, b, rfl⟩ := exists_dual_add T x
    obtain ⟨a', b', rfl⟩ := exists_dual_add T y
    rw [hτ, hτ] at h₁
    obtain ⟨rfl, -, -, rfl⟩ := double_add_inj h₁
    rfl
  · intro x y h
    obtain ⟨a, b, c, d, rfl⟩ := exists_double_add T x
    rw [res_crossι_add] at h
    have h' : res 𝒪 (ρ 𝒪 T ((𝒪).obj (op T) × (𝒪).obj (op T))) y =
        res 𝒪 (ρ 𝒪 T _) y + coord T ((𝒪).obj (op T) × (𝒪).obj (op T)) 0 := by
      rw [map_zero, add_zero]
    obtain ⟨rfl, hbc⟩ := add_inj (h.trans h')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
    exact ⟨res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) d * t 𝒪 T, hτ a d, h0 a d⟩

/-- The part of the functions on `I(I(T))` that is fixed by the exchange of `t` and `t'`. -/
noncomputable def symmetricRing : Subring ((𝒪).obj (op (double 𝒪 T))) where
  carrier := {x | res 𝒪 (swap 𝒪 T) x = x}
  mul_mem' {x y} hx hy := by
    change res 𝒪 _ _ = _
    rw [map_mul, hx, hy]
  one_mem' := map_one _
  add_mem' {x y} hx hy := by
    change res 𝒪 _ _ = _
    rw [map_add, hx, hy]
  zero_mem' := map_zero _
  neg_mem' {x} hx := by
    change res 𝒪 _ _ = _
    rw [map_neg, hx]

lemma res_swap_add (a b c d : (𝒪).obj (op T)) : res 𝒪 (swap 𝒪 T)
    (res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T)) =
    res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) c * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) b * s₂ 𝒪 T +
      res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T) := by
  simp only [map_add, map_mul, ← res_comp, swap_dproj, res_swap_s₁, res_swap_s₂]
  ring

/-- The quotient of `I(I(T))` by the exchange of `t` and `t'`. -/
noncomputable abbrev symmetricScheme : Scheme.{u} := Spec (.of (symmetricRing T))

/-- The quotient map. -/
noncomputable def toSymmetric : (double 𝒪 T).left ⟶ symmetricScheme T :=
  (double 𝒪 T).left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (symmetricRing T).subtype)

lemma toRingHom_toSymmetric : (toSymmetric T).toRingHom = (symmetricRing T).subtype :=
  Scheme.Hom.toRingHom_toSpecΓ_comp _

lemma swap_toSymmetric : (swap 𝒪 T).left ≫ toSymmetric T = toSymmetric T := by
  refine Scheme.Hom.toRingHom_injective ?_
  rw [Scheme.Hom.toRingHom_comp, toRingHom_toSymmetric]
  ext x
  exact x.2

/-- The square that contracts the two axes of `I(I(T))` to one. -/
lemma isPushout_symmetric : IsPushout (crossι 𝒪 T).left (crossFold 𝒪 T).left (toSymmetric T)
    ((axis₁ 𝒪 T).left ≫ toSymmetric T) := by
  have hT (x : Γ(symmetricScheme T, ⊤)) : (toSymmetric T).appTop x =
      ((Scheme.ΓSpecIso (.of (symmetricRing T))).hom x).1 := by
    have := congr($(toRingHom_toSymmetric T) ((Scheme.ΓSpecIso (.of (symmetricRing T))).hom x))
    refine Eq.trans ?_ this
    change _ = (toSymmetric T).appTop ((Scheme.ΓSpecIso (.of (symmetricRing T))).inv
      ((Scheme.ΓSpecIso (.of (symmetricRing T))).hom x))
    exact congrArg (toSymmetric T).appTop
      (congr($((Scheme.ΓSpecIso (.of (symmetricRing T))).hom_inv_id) x)).symm
  have ha (a b c d : (𝒪).obj (op T)) : res 𝒪 (axis₁ 𝒪 T)
      (res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
        res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T)) =
      res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T := by
    have e : axis₁ 𝒪 T ≫ dproj 𝒪 T = ρ 𝒪 T _ := by rw [dproj, axis₁_pr₁_assoc]
    simp only [map_add, map_mul, ← res_comp, e, res_axis₁_s₁, res_axis₁_s₂, mul_zero, add_zero]
  have hf (a b : (𝒪).obj (op T)) : res 𝒪 (crossFold 𝒪 T)
      (res 𝒪 (ρ 𝒪 T _) a + res 𝒪 (ρ 𝒪 T _) b * t 𝒪 T) =
      res 𝒪 (ρ 𝒪 T _) a + coord T ((𝒪).obj (op T) × (𝒪).obj (op T)) (b, b) := by
    rw [← coord_eq, res_mapLin_add]
    rfl
  have hs {x : (𝒪).obj (op (double 𝒪 T))} (hx : x ∈ symmetricRing T) : ∃ a b d : (𝒪).obj (op T),
      x = res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) b * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) b * s₂ 𝒪 T +
        res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T) := by
    obtain ⟨a, b, c, d, rfl⟩ := exists_double_add T x
    have h : res 𝒪 (swap 𝒪 T) _ = _ := hx
    rw [res_swap_add] at h
    obtain ⟨-, rfl, -, -⟩ := double_add_inj h
    exact ⟨a, c, d, rfl⟩
  refine isPushout_of_isAffine ?_ ?_ ?_ (crossι_surjective T)
  · refine Scheme.Hom.toRingHom_injective ?_
    rw [Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp,
      toRingHom_toSymmetric]
    ext ⟨x, hx⟩
    obtain ⟨a, b, d, rfl⟩ := hs hx
    exact (res_crossι_add T a b b d).trans ((hf a b).symm.trans
      (congrArg (res 𝒪 (crossFold 𝒪 T)) (ha a b b d).symm))
  · intro x y h _
    rw [hT, hT] at h
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (symmetricRing T))).hom).1
      (Subtype.ext h)
  · intro x y h
    change res 𝒪 (crossι 𝒪 T) x =
      res 𝒪 (crossFold 𝒪 T) y at h
    obtain ⟨a, b, c, d, rfl⟩ := exists_double_add T x
    obtain ⟨a', b', rfl⟩ := exists_dual_add T y
    rw [res_crossι_add, hf] at h
    obtain ⟨rfl, hbc⟩ := add_inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
    have hx : res 𝒪 (dproj 𝒪 T) a + res 𝒪 (dproj 𝒪 T) c * s₁ 𝒪 T + res 𝒪 (dproj 𝒪 T) c * s₂ 𝒪 T +
        res 𝒪 (dproj 𝒪 T) d * (s₁ 𝒪 T * s₂ 𝒪 T) ∈ symmetricRing T := res_swap_add T a c c d
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (symmetricRing T))).hom).2 ⟨_, hx⟩
    have hz' := (hT z).trans (congrArg Subtype.val hz)
    refine ⟨z, hz', ?_⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hz']
    exact ha a c c d

/-- The affine case of `swap_comp`. -/
lemma swap_comp_of_isAffine {X : Scheme.{u}} (P : (double 𝒪 T).left ⟶ X)
    (hP : (axis₁ 𝒪 T).left ≫ P = (axis₂ 𝒪 T).left ≫ P) : (swap 𝒪 T).left ≫ P = P := by
  have h : (crossι 𝒪 T).left ≫ P = (crossFold 𝒪 T).left ≫ (axis₁ 𝒪 T).left ≫ P := by
    refine hom_ext_prod ?_ ?_
    · simp only [← Over.comp_left_assoc, crossAxis₁_crossι, crossAxis₁_crossFold_assoc]
    · simp only [← Over.comp_left_assoc, crossAxis₂_crossι, crossAxis₂_crossFold_assoc]
      exact hP.symm
  have e := (isPushout_symmetric T).inl_desc P ((axis₁ 𝒪 T).left ≫ P) h
  rw [← e, ← Category.assoc, swap_toSymmetric]

end Affine

variable {T}

/-- A map out of `I(I(T))` whose restrictions to the two axes are equal is symmetric. -/
lemma swap_comp {X : Scheme.{u}} (P : (double 𝒪 T).left ⟶ X)
    (hP : (axis₁ 𝒪 T).left ≫ P = (axis₂ 𝒪 T).left ≫ P) : (swap 𝒪 T).left ≫ P = P := by
  refine AffineLocal.hom_ext (dproj 𝒪 T).left
    (fun U ↦ isPullback_left (isPullback_double 𝒪 (overOpenι T U))) fun U ↦ ?_
  rw [← Over.comp_left_assoc, ← swap_dualMap, Over.comp_left, Category.assoc]
  refine swap_comp_of_isAffine (overOpen T U) _ ?_
  rw [← Over.comp_left_assoc, ← Over.comp_left_assoc, SquareZero.zero_dualMap, axis₂,
    ← dualMap_comp, SquareZero.zero_dualMap, dualMap_comp, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc, hP]
  rfl

/-- A map out of `I(T)` is determined by its composition with `τ` and its restriction to `T`. -/
lemma hom_ext_τ {X : Scheme.{u}} {x y : (dual 𝒪 T).left ⟶ X}
    (h : (τ 𝒪 T).left ≫ x = (τ 𝒪 T).left ≫ y)
    (h' : (zero 𝒪 T ((𝒪).obj (op T))).left ≫ x = (zero 𝒪 T ((𝒪).obj (op T))).left ≫ y) : x = y :=
  AffineLocal.hom_ext_of_isPushout (ρ 𝒪 T _).left
    (fun U ↦ isPullback_left (isPullback_dualMap 𝒪 (overOpenι T U)))
    (a₁ := fun U ↦ (dualMap 𝒪 (dualMap 𝒪 (overOpenι T U))).left)
    (a₂ := fun U ↦ (overOpenι T U).left)
    (fun U ↦ congr(($(dualMap_τ 𝒪 (overOpenι T U))).left))
    (fun U ↦ congr(($(SquareZero.zero_dualMap 𝒪 (overOpenι T U))).left))
    (fun U ↦ isPushout_τ (overOpen T U)) h h'

/-- A map out of `I(I(T))` that is constant on both axes comes from a map out of `I(T)`. -/
lemma exists_τ_comp {X : Scheme.{u}} (P : (double 𝒪 T).left ⟶ X) (x : T.left ⟶ X)
    (h₁ : (axis₁ 𝒪 T).left ≫ P = (ρ 𝒪 T ((𝒪).obj (op T))).left ≫ x)
    (h₂ : (axis₂ 𝒪 T).left ≫ P = (ρ 𝒪 T ((𝒪).obj (op T))).left ≫ x) :
    ∃ z : (dual 𝒪 T).left ⟶ X, (τ 𝒪 T).left ≫ z = P ∧
      (zero 𝒪 T ((𝒪).obj (op T))).left ≫ z = x := by
  have h : (crossι 𝒪 T).left ≫ P = (ρ 𝒪 T ((𝒪).obj (op T) × (𝒪).obj (op T))).left ≫ x := by
    refine hom_ext_prod ?_ ?_
    · simp only [← Over.comp_left_assoc, crossAxis₁_crossι, mapLin_ρ]
      exact h₁
    · simp only [← Over.comp_left_assoc, crossAxis₂_crossι, mapLin_ρ]
      exact h₂
  refine AffineLocal.exists_desc (ρ 𝒪 T _).left
    (a₀ := fun U ↦ (crossMap 𝒪 (overOpenι T U)).left)
    (a₁ := fun U ↦ (dualMap 𝒪 (dualMap 𝒪 (overOpenι T U))).left)
    (a₂ := fun U ↦ (overOpenι T U).left)
    (b₁ := fun U ↦ (dproj 𝒪 (overOpen T U)).left)
    (b₂ := fun U ↦ 𝟙 _)
    (fun U ↦ isPullback_left (isPullback_dualMap 𝒪 (overOpenι T U))) (fun U ↦ ?_)
    (fun U ↦ ?_) (fun U ↦ ?_) (fun U ↦ ?_)
    (fun U ↦ congr(($(dualMap_τ 𝒪 (overOpenι T U))).left))
    (fun U ↦ congr(($(SquareZero.zero_dualMap 𝒪 (overOpenι T U))).left))
    (fun U ↦ isPushout_τ (overOpen T U)) P x h
  · rw [← Over.comp_left, τ_ρ]
    exact isPullback_left (isPullback_double 𝒪 (overOpenι T U))
  · rw [← Over.comp_left, zero_ρ]
    exact isPullback_left (IsPullback.of_vert_isIso ⟨by simp⟩ :
      IsPullback (overOpenι T U) (𝟙 _) (𝟙 T) (overOpenι T U))
  · exact congr(($(crossι_dualMap 𝒪 (overOpenι T U))).left)
  · exact congr(($(SquareZero.map_ρ 𝒪 (overOpenι T U) _ _)).left).symm

end Double

end SquareZeroPushout

open SquareZeroPushout

section Group

variable {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}} {X : Over S} (e : (G ⋙ forget GrpCat).RepresentableBy X)

include e in
/-- Every group functor represented by a scheme is good (SGA 3 II 4.6.1). -/
lemma isDualSplit_of_representableBy [ConditionE (structureRing S) (G ⋙ forget GrpCat)] :
    IsDualSplit (structureRing S) (lieModule (structureRing S) G) where
  eq_zero {T z} h := by
    obtain ⟨z, rfl⟩ := (toLieModule (structureRing S) G).surjective z
    have hz : gres G (τ 𝒪 T) z.val = 1 := by
      rw [Lie.gres_τ]
      exact congrArg Lie.val (congrArg (toLieModule (structureRing S) G).symm h)
    refine congrArg (toLieModule (structureRing S) G) (Lie.ext (y := 0) ?_)
    refine e.homEquiv.symm.injective (Over.OverMorphism.ext (hom_ext_τ ?_ ?_))
    · rw [← Over.comp_left, ← Over.comp_left, e.comp_homEquiv_symm, e.comp_homEquiv_symm]
      exact congrArg (fun g ↦ (e.homEquiv.symm g).left)
        (hz.trans (map_one (gres G (τ 𝒪 T))).symm)
    · rw [← Over.comp_left, ← Over.comp_left, e.comp_homEquiv_symm, e.comp_homEquiv_symm]
      exact congrArg (fun g ↦ (e.homEquiv.symm g).left)
        (z.res_zero_val.trans (map_one (gres G (zero 𝒪 T _))).symm)
  exists_eq {T y} hy := by
    obtain ⟨y, rfl⟩ := (toLieModule (structureRing S) G).surjective y
    have h₁ : gres G (axis₁ 𝒪 T) y.val = 1 := y.res_zero_val
    have h₂ : gres G (axis₂ 𝒪 T) y.val = 1 :=
      congrArg Lie.val (congrArg (toLieModule (structureRing S) G).symm hy)
    have hr : (1 : G.obj (op (dual 𝒪 T))) = gres G (ρ 𝒪 T ((𝒪).obj (op T))) 1 := (map_one _).symm
    obtain ⟨z, hz₁, hz₂⟩ := exists_τ_comp (T := T) (e.homEquiv.symm y.val).left
      (e.homEquiv.symm (1 : G.obj (op T))).left (by
        rw [← Over.comp_left, ← Over.comp_left, e.comp_homEquiv_symm, e.comp_homEquiv_symm]
        exact congrArg (fun g ↦ (e.homEquiv.symm g).left) (h₁.trans hr)) (by
        rw [← Over.comp_left, ← Over.comp_left, e.comp_homEquiv_symm, e.comp_homEquiv_symm]
        exact congrArg (fun g ↦ (e.homEquiv.symm g).left) (h₂.trans hr))
    let z' : dual 𝒪 T ⟶ X := Over.homMk z (hom_ext_τ
      (by rw [reassoc_of% hz₁, Over.w, Over.w]) (by rw [reassoc_of% hz₂, Over.w, Over.w]))
    have hz₁' : τ 𝒪 T ≫ z' = e.homEquiv.symm y.val := Over.OverMorphism.ext hz₁
    have hz₂' : zero 𝒪 T _ ≫ z' = e.homEquiv.symm (1 : G.obj (op T)) := Over.OverMorphism.ext hz₂
    have hw : gres G (zero 𝒪 T _) (e.homEquiv z') = 1 :=
      (e.homEquiv_comp (zero 𝒪 T _) z').symm.trans
        ((congrArg e.homEquiv hz₂').trans (e.homEquiv.apply_symm_apply _))
    refine ⟨toLieModule (structureRing S) G (Lie.mk (e.homEquiv z') hw),
      congrArg (toLieModule (structureRing S) G) (Lie.ext ?_)⟩
    refine (Lie.gres_τ (Lie.mk (e.homEquiv z') hw)).symm.trans ?_
    exact (e.homEquiv_comp (τ 𝒪 T) z').symm.trans
        ((congrArg e.homEquiv hz₁').trans (e.homEquiv.apply_symm_apply _))

include e in
/-- Every group functor represented by a scheme is very good (SGA 3 II 4.11.2). -/
theorem veryGoodGroup_of_representableBy : VeryGoodGroup (structureRing S) G :=
  have hE : ConditionE (structureRing S) (G ⋙ forget GrpCat) := conditionE_of_representableBy e
  have hD : IsDualSplit (structureRing S) (lieModule (structureRing S) G) :=
    isDualSplit_of_representableBy e
  { conditionE := hE
    isDualSplit := hD
    bracket_self := fun {T} x ↦ by
      refine Lie.eq_of_gres_τ ?_
      -- the product of `x(t)` and `x(t')` is symmetric
      set P : G.obj (op (double 𝒪 T)) := gres G (pr₁ 𝒪 T) x.val * gres G (pr₂ 𝒪 T) x.val with hP
      have h₁ : gres G (axis₁ 𝒪 T) P = x.val := by
        rw [hP, map_mul, ← gres_comp, ← gres_comp, axis₁_pr₁, axis₁_pr₂, gres_id, gres_comp,
          x.res_zero_val, map_one, mul_one]
      have h₂ : gres G (axis₂ 𝒪 T) P = x.val := by
        rw [hP, map_mul, ← gres_comp, ← gres_comp, axis₂_pr₁, axis₂_pr₂, gres_id, gres_comp,
          x.res_zero_val, map_one, one_mul]
      have hs : gres G (swap 𝒪 T) P = P := by
        have := swap_comp (T := T) (e.homEquiv.symm P).left (by
          rw [← Over.comp_left, ← Over.comp_left, e.comp_homEquiv_symm, e.comp_homEquiv_symm]
          exact congrArg (fun g ↦ (e.homEquiv.symm g).left) (h₁.trans h₂.symm))
        have := e.homEquiv.symm.injective (a₁ := gres G (swap 𝒪 T) P) (a₂ := P)
          ((e.comp_homEquiv_symm P (swap 𝒪 T)).symm.trans (Over.OverMorphism.ext this))
        exact this
      rw [← Lie.commutator_eq, commutatorElement_def, Lie.val_zero, map_one,
        mul_inv_eq_one, mul_inv_eq_iff_eq_mul, ← hP, ← hs, hP, map_mul, ← gres_comp, ← gres_comp,
        swap_pr₁, swap_pr₂] }

/-- Every group scheme is very good (SGA 3 II 4.11.2). -/
instance (G : Over S) [GrpObj G] : VeryGoodGroup (structureRing S) (yonedaGrpObj G) :=
  veryGoodGroup_of_representableBy (X := G)
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }

end Group

end AlgebraicGeometry
