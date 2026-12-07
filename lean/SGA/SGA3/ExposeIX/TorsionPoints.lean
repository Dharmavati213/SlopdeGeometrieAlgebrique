/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GroupAlgebraTorsion
import SGA.Foundations.GroupScheme.ClosedCondition
import SGA.SGA3.ExposeIX.Subgroups
import SGA.SGA3.ExposeVIA.OverField

/-!
# SGA 3, Exposé IX, 4.8 and 4.9: groups of multiplicative type and their torsion points

Let `G` be a group of multiplicative type and of finite type over `S`.

* `isIso_of_hasPowerTorsion`: 4.9, a subgroup scheme of `G` which contains the kernels of `x ↦ x ^ n` for all `n > 0` is `G`.
* `hom_ext_of_powerTorsion`: 4.8 a), two homomorphisms from `G` which agree on these kernels are equal.

SGA deduces this from 4.7, the schematic density of the kernels. We use less. A function on `D(M)` which vanishes on all `D(M / M ^ n)` is
zero, by a look at its coefficients. This gives the result for closed subgroups. Over a field, all subgroups are closed.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

section Characters

variable {M : Type u} [CommGroup M]

/-- The character of `M` with values in the functions of `Spec B'` obtained from a character with values in the functions of `Spec B`. -/
lemma units_map_specCharacter {B B' : Type u} [CommRing B] [CommRing B'] (φ : B →+* B') (χ : M →* B) :
    (Units.map ((Spec.map (CommRingCat.ofHom φ)).appTop.hom : Γ(Spec (.of B), ⊤) →* Γ(Spec (.of B'), ⊤))).comp (specCharacter χ) =
      specCharacter ((φ : B →* B').comp χ) := by
  ext m
  exact congr(($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).hom (χ m)).symm

lemma exists_specCharacter {B : Type u} [CommRing B] (ψ : M →* Γ(Spec (.of B), ⊤)ˣ) : ∃ χ : M →* B, specCharacter χ = ψ := by
  refine ⟨((Scheme.ΓSpecIso (.of B)).hom.hom : _ →* B).comp ((Units.coeHom _).comp ψ), ?_⟩
  ext m
  exact congr(($((Scheme.ΓSpecIso (.of B)).hom_inv_id)).hom (ψ m : Γ(Spec (.of B), ⊤)))

end Characters

variable {S : Scheme.{u}}

/-- The points of `G` which are killed by some `n > 0` come from points of `K`. -/
def HasPowerTorsion {G : Grp (Over S)} {K : Over S} (c : K ⟶ G.X) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), x ^ n = 1 → ∃ y : T ⟶ K, y ≫ c = x

variable {G : Grp (Over S)} {K : Over S} {c : K ⟶ G.X}

/-- The condition `HasPowerTorsion` is stable under base change. -/
lemma HasPowerTorsion.baseChange (hc : HasPowerTorsion c) {S' : Scheme.{u}} (f : S' ⟶ S) :
    HasPowerTorsion (G := (GroupScheme.baseChange f).obj G) ((Over.pullback f).map c) := by
  intro n hn T x hx
  obtain ⟨y, hy⟩ := hc n hn (GroupScheme.pointsMulEquiv f G.X T x) 
    ((map_pow (GroupScheme.pointsMulEquiv f G.X T) x n).symm.trans
      ((congrArg (GroupScheme.pointsMulEquiv f G.X T) hx).trans (map_one (GroupScheme.pointsMulEquiv f G.X T))))
  refine ⟨((Over.mapPullbackAdj f).homEquiv T K) y, ?_⟩
  refine (((Over.mapPullbackAdj f).homEquiv_naturality_right y c).symm.trans
    (congrArg ((Over.mapPullbackAdj f).homEquiv T G.X) hy)).trans ?_
  exact MulEquiv.symm_apply_apply (GroupScheme.pointsMulEquiv f G.X T) x

variable {M : Type u} [CommGroup M] {T : Over S}

/-- Let `c : K ⟶ G` be a closed immersion which contains the points killed by some `n > 0`. If `G_T` is isomorphic to `D_T(M)`, with `M`
finitely generated, all points with values in an affine scheme over `T` come from `K`. -/
lemma exists_lift_of_affine (e : (GroupScheme.baseChange T.hom).obj G ≅ Grp.mk (diagonalizableGroup T.left M)) [Group.FG M] [IsClosedImmersion c.left] (hc : HasPowerTorsion c) {B : Type u} [CommRing B]
    (q : Spec (.of B) ⟶ S) (t : Over.mk q ⟶ T) (z : Over.mk q ⟶ G.X) : ∃ y : Over.mk q ⟶ K, y ≫ c = z := by
  let Y : Over S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap B (MonoidAlgebra B M))) ≫ q)
  let p : Y ⟶ Over.mk q := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap B (MonoidAlgebra B M)))) rfl
  let x : Y ⟶ G.X := (pointCharEquiv e (p ≫ t)).symm (specCharacter (MonoidAlgebra.of B M))
  have hx : pointCharEquiv e (p ≫ t) x = specCharacter (MonoidAlgebra.of B M) := MulEquiv.apply_symm_apply _ _
  have hi : IsClosedImmersion (pullback.snd c.left x.left) := inferInstance
  obtain ⟨J, j, hj⟩ := IsClosedImmersion.Spec_iff.mp hi
  have hJ : J = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    refine MonoidAlgebra.eq_zero_of_forall_mapDomain_pow b fun n hn ↦ ?_
    let φ : MonoidAlgebra B M →+* MonoidAlgebra B (M ⧸ (powMonoidHom n : M →* M).range) :=
      MonoidAlgebra.mapDomainRingHom B (QuotientGroup.mk' (powMonoidHom n : M →* M).range)
    let W : Over S := Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ Y.hom)
    let w : W ⟶ Y := Over.homMk (Spec.map (CommRingCat.ofHom φ)) rfl
    have hw : (w ≫ x) ^ n = 1 := by
      refine (pointCharEquiv e (w ≫ p ≫ t)).injective ?_
      rw [map_pow, map_one, pointCharEquiv_comp, hx]
      refine (congrArg (· ^ n) (units_map_specCharacter φ (MonoidAlgebra.of B M))).trans ?_
      refine MonoidHom.ext fun m ↦ Units.ext ?_
      have h1 : (φ (MonoidAlgebra.of B M m)) ^ n = 1 := by
        rw [← map_pow, ← map_pow]
        exact (MonoidAlgebra.mapDomain_single).trans (congrArg (MonoidAlgebra.single · (1 : B))
          ((QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩))
      change ((Scheme.ΓSpecIso (.of (MonoidAlgebra B (M ⧸ (powMonoidHom n : M →* M).range)))).inv.hom (φ (MonoidAlgebra.of B M m))) ^ n = 1
      rw [← map_pow, h1, map_one]
    obtain ⟨y, hy⟩ := hc n hn (w ≫ x) hw
    have h1 : pullback.lift y.left w.left congr(($hy).left) ≫ pullback.snd c.left x.left = w.left := pullback.lift_snd _ _ _
    rw [hj, ← Category.assoc] at h1
    have h2 := (exists_lift_specQuotient_iff J _).mp ⟨_, h1⟩ b hb
    exact (toRingHom_specMap_eq_zero_iff (CommRingCat.ofHom φ) b).mp h2
  subst hJ
  have hbot : IsIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal (MonoidAlgebra B M))))) := by
    have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal (MonoidAlgebra B M)))) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨(injective_iff_map_eq_zero _).mpr fun b hb ↦ by simpa using Ideal.Quotient.eq_zero_iff_mem.mp hb,
        Ideal.Quotient.mk_surjective⟩
    infer_instance
  have hiso : IsIso (pullback.snd c.left x.left) := by
    rw [hj]
    infer_instance
  obtain ⟨χ, hχ⟩ := exists_specCharacter (pointCharEquiv e t z)
  let ρ : MonoidAlgebra B M →ₐ[B] B := MonoidAlgebra.lift B B M χ
  let r : Over.mk q ⟶ Y := Over.homMk (Spec.map (CommRingCat.ofHom ρ.toRingHom)) (by
    change _ ≫ Spec.map _ ≫ q = q
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, show ρ.toRingHom.comp (algebraMap B (MonoidAlgebra B M)) =
      RingHom.id B from ρ.comp_algebraMap, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
  have hr : r ≫ p = 𝟙 _ := by
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ρ.toRingHom.comp (algebraMap B (MonoidAlgebra B M)) =
      RingHom.id B from ρ.comp_algebraMap, CommRingCat.ofHom_id, Spec.map_id]
  have hrt : r ≫ p ≫ t = t := by rw [← Category.assoc, hr, Category.id_comp]
  have hrx : r ≫ x = z := by
    refine (pointCharEquiv e t).injective ?_
    have h1 := pointCharEquiv_comp e (p ≫ t) r x
    rw [hx] at h1
    refine Eq.trans ?_ ((h1.trans (units_map_specCharacter ρ.toRingHom (MonoidAlgebra.of B M))).trans ?_)
    · exact congrArg (fun t' ↦ pointCharEquiv e t' (r ≫ x)) hrt.symm
    · rw [← hχ]
      refine congrArg specCharacter (MonoidHom.ext fun m ↦ ?_)
      exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  let l : Y ⟶ K := Over.homMk (inv (pullback.snd c.left x.left) ≫ pullback.fst c.left x.left) (by
    rw [← Over.w c, Category.assoc, pullback.condition_assoc, IsIso.inv_hom_id_assoc, Over.w x])
  refine ⟨r ≫ l, ?_⟩
  rw [Category.assoc, ← hrx]
  congr 1
  refine Over.OverMorphism.ext ?_
  change (inv _ ≫ _) ≫ _ = _
  rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

/-- Let `c : K ⟶ G` be a closed immersion which contains the points killed by some `n > 0`. If `G_T` is isomorphic to `D_T(M)`, with `M`
finitely generated, all points with values in the schemes over `T` come from `K`. -/
lemma exists_lift_of_isSplitBy (hG : IsSplitBy ((GroupScheme.baseChange T.hom).obj G) M) [Group.FG M] [IsClosedImmersion c.left]
    (hc : HasPowerTorsion c) {Z : Over S} (t : Z ⟶ T) (z : Z ⟶ G.X) : ∃ y : Z ⟶ K, y ≫ c = z := by
  obtain ⟨e⟩ := hG
  obtain ⟨l, hl⟩ := exists_lift_of_openCover c.left z.left Z.left.affineCover fun j ↦ by
    let U := Z.left.affineOpenCover.X j
    let q : Spec (.of U) ⟶ S := Z.left.affineCover.f j ≫ Z.hom
    let a : Over.mk q ⟶ Z := Over.homMk (Z.left.affineCover.f j) rfl
    obtain ⟨y, hy⟩ := exists_lift_of_affine e hc q (a ≫ t) (a ≫ z)
    exact ⟨y.left, congr(($hy).left)⟩
  exact ⟨Over.homMk l (by rw [← Over.w c, ← Category.assoc, hl, Over.w]), Over.OverMorphism.ext hl⟩

/-- A monomorphism becomes an isomorphism over `P` if the points with values in the schemes over `P` lift. -/
lemma isIso_pullback_map_of_points {X Y : Over S} (c : X ⟶ Y) [Mono c] {P : Scheme.{u}} (k : P ⟶ S)
    (hp : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ Over.mk k) (x : Z ⟶ Y), ∃ y : Z ⟶ X, y ≫ c = x) : IsIso ((Over.pullback k).map c).left := by
  let W : Over P := (Over.pullback k).obj Y
  let A := Over.mapPullbackAdj k
  obtain ⟨y, hy⟩ := hp (Z := (Over.map k).obj W) (Over.homMk W.hom rfl) ((A.homEquiv W Y).symm (𝟙 W))
  let y' : W ⟶ (Over.pullback k).obj X := A.homEquiv W X y
  have h1 : y' ≫ (Over.pullback k).map c = 𝟙 W := by
    rw [← A.homEquiv_naturality_right, hy, Equiv.apply_symm_apply]
  have hm : Mono ((Over.pullback k).map c) := inferInstance
  have h2 : (Over.pullback k).map c ≫ y' = 𝟙 _ := by
    rw [← cancel_mono ((Over.pullback k).map c), Category.assoc, h1, Category.comp_id, Category.id_comp]
  have : IsIso ((Over.pullback k).map c) := ⟨y', h2, h1⟩
  exact inferInstanceAs (IsIso ((Over.forget P).map ((Over.pullback k).map c)))

/-- A property which becomes empty: every morphism becomes an isomorphism over the empty scheme. -/
lemma isIso_pullback_map_of_isEmpty {X Y : Over S} (c : X ⟶ Y) {P : Scheme.{u}} [IsEmpty P] (k : P ⟶ S) :
    IsIso ((Over.pullback k).map c).left := by
  have : IsEmpty ((Over.pullback k).obj X).left := Function.isEmpty ((Over.pullback k).obj X).hom
  have : IsEmpty ((Over.pullback k).obj Y).left := Function.isEmpty ((Over.pullback k).obj Y).hom
  infer_instance

lemma mono_of_left {X Y : Over S} (c : X ⟶ Y) [Mono c.left] : Mono c := (Over.forget S).mono_of_mono_map ‹_›

variable [LocallyOfFiniteType G.X.hom]

/-- A closed subscheme of a group of multiplicative type and of finite type which contains the points killed by some `n > 0` is everything. -/
theorem isIso_of_hasPowerTorsion_of_isClosedImmersion (hG : IsMultiplicativeType G) [IsClosedImmersion c.left]
    (hc : HasPowerTorsion c) : IsIso c.left := by
  refine of_fpqc_local (P := MorphismProperty.isomorphisms Scheme.{u}) c fun s ↦ ?_
  obtain ⟨U, S', f, hs, h1, h2, h3, M, _, hM⟩ := hG s
  refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
  by_cases hne : Nonempty S'
  · have : Group.FG M := IsSplitBy.fg (f ≫ U.ι) hM
    have := mono_of_left c
    exact isIso_pullback_map_of_points c _ fun Z t z ↦ exists_lift_of_isSplitBy (T := Over.mk (f ≫ U.ι)) hM hc t z
  · have := not_nonempty_iff.mp hne
    exact isIso_pullback_map_of_isEmpty c _

/-- IX.4.9: a subgroup scheme `K` of a group `G` of multiplicative type and of finite type which contains the kernels of `x ↦ x ^ n`, for
all `n > 0`, is `G`. -/
theorem isIso_of_hasPowerTorsion {K : Grp (Over S)} (hG : IsMultiplicativeType G) (i : K ⟶ G) [IsImmersion i.hom.hom.left]
    (hi : HasPowerTorsion i.hom.hom) : IsIso i.hom.hom.left := by
  have hsurj : Surjective i.hom.hom.left := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨M, _, k, _, x, hx, hM⟩ := hG.exists_hasType (G.X.hom y)
    have hsq := isPullback_pullback_map_left x i.hom.hom
    let i' := (GroupScheme.baseChange x).map i
    have hi' : IsImmersion i'.hom.hom.left := MorphismProperty.of_isPullback (P := @IsImmersion) hsq ‹_›
    have hcl : IsClosedImmersion i'.hom.hom.left := ExposeVIA.isClosedImmersion_of_isImmersion i'
    have : Group.FG M := IsSplitBy.fg x hM
    have : LocallyOfFiniteType ((GroupScheme.baseChange x).obj G).X.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom x))
    have hiso : IsIso i'.hom.hom.left := isIso_of_hasPowerTorsion_of_isClosedImmersion (hG.baseChange x) (hi.baseChange x)
    obtain ⟨p, hp⟩ := hx
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := G.X.hom) (g := x) y p hp.symm
    obtain ⟨v, hv⟩ := (i'.hom.hom.left.homeomorph.surjective w)
    refine ⟨pullback.fst K.X.hom x v, ?_⟩
    rw [← hw, ← hv]
    exact congr($(hsq.w) v)
  have hcl : IsClosedImmersion i.hom.hom.left :=
    .of_isPreimmersion _ (by rw [hsurj.surj.range_eq]; exact isClosed_univ)
  exact isIso_of_hasPowerTorsion_of_isClosedImmersion hG hi

/-- The equalizer of two homomorphisms, as a subgroup scheme. -/
lemma exists_equalizer {H G : Grp (Over S)} (u v : H ⟶ G) : ∃ (E : Grp (Over S)) (i : E ⟶ H), IsImmersion i.hom.hom.left ∧
    i ≫ u = i ≫ v ∧ ∀ ⦃T : Over S⦄ (x : T ⟶ H.X), x ≫ u.hom.hom = x ≫ v.hom.hom → ∃ y : T ⟶ E.X, y ≫ i.hom.hom = x := by
  let i : equalizer u v ⟶ H := equalizer.ι u v
  have huv : i ≫ u = i ≫ v := equalizer.condition u v
  have hl := isLimitForkMapOfIsLimit (Grp.forget (Over S)) huv (equalizerIsEqualizer u v)
  have hE ⦃T : Over S⦄ (x : T ⟶ H.X) (hx : x ≫ u.hom.hom = x ≫ v.hom.hom) : ∃ y : T ⟶ (equalizer u v).X, y ≫ i.hom.hom = x :=
    ⟨_, Fork.IsLimit.lift_ι' hl x hx⟩
  refine ⟨equalizer u v, i, ?_, huv, hE⟩
  have huv' : i.hom.hom.left ≫ u.hom.hom.left = i.hom.hom.left ≫ v.hom.hom.left := congr(($huv).hom.hom.left)
  have hm : Mono i.hom.hom := Fork.IsLimit.mono hl
  have hm' : Mono i.hom.hom.left := inferInstanceAs (Mono ((Over.forget S).map i.hom.hom))
  let d : H.X.left ⟶ pullback G.X.hom G.X.hom := pullback.lift u.hom.hom.left v.hom.hom.left
    ((Over.w u.hom.hom).trans (Over.w v.hom.hom).symm)
  have hsq : IsPullback i.hom.hom.left (i.hom.hom.left ≫ u.hom.hom.left) d (pullback.diagonal G.X.hom) := by
    have hw : i.hom.hom.left ≫ d = (i.hom.hom.left ≫ u.hom.hom.left) ≫ pullback.diagonal G.X.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        exact congrArg _ (pullback.lift_fst _ _ _)
      · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, huv']
        exact congrArg _ (pullback.lift_snd _ _ _)
    have key (s : PullbackCone d (pullback.diagonal G.X.hom)) : ∃ l : s.pt ⟶ (equalizer u v).X.left, l ≫ i.hom.hom.left = s.fst := by
      have h1 : s.fst ≫ u.hom.hom.left = s.snd := by
        have := congr($(s.condition) ≫ pullback.fst _ _)
        rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id] at this
        exact (congrArg (s.fst ≫ ·) (pullback.lift_fst _ _ _)).symm.trans this
      have h2 : s.fst ≫ v.hom.hom.left = s.snd := by
        have := congr($(s.condition) ≫ pullback.snd _ _)
        rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id] at this
        exact (congrArg (s.fst ≫ ·) (pullback.lift_snd _ _ _)).symm.trans this
      obtain ⟨y, hy⟩ := hE (Over.homMk s.fst rfl : Over.mk (s.fst ≫ H.X.hom) ⟶ H.X) (Over.OverMorphism.ext (h1.trans h2.symm))
      exact ⟨y.left, congr(($hy).left)⟩
    choose l hl' using key
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ l hl' (fun s ↦ ?_) fun s m hm1 _ ↦ ?_⟩⟩
    · rw [← Category.assoc, hl']
      have := congr($(s.condition) ≫ pullback.fst _ _)
      rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id] at this
      exact (congrArg (s.fst ≫ ·) (pullback.lift_fst _ _ _)).symm.trans this
    · rw [← cancel_mono i.hom.hom.left, hm1, hl']
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hsq.flip inferInstance

/-- IX.4.8 a): two homomorphisms `u, v : H ⟶ G`, with `H` of multiplicative type and of finite type, which agree on the kernels of
`x ↦ x ^ n` for all `n > 0`, are equal. -/
theorem hom_ext_of_powerTorsion {H G : Grp (Over S)} [LocallyOfFiniteType H.X.hom] (hH : IsMultiplicativeType H) (u v : H ⟶ G)
    (h : ∀ (n : ℕ), 0 < n → ∀ ⦃T : Over S⦄ (x : T ⟶ H.X), x ^ n = 1 → x ≫ u.hom.hom = x ≫ v.hom.hom) : u = v := by
  obtain ⟨E, i, hi, huv, hE⟩ := exists_equalizer u v
  have := isIso_of_hasPowerTorsion hH i fun n hn T x hx ↦ hE x (h n hn x hx)
  have hepi : IsIso i.hom.hom := by
    have : IsIso ((Over.forget S).map i.hom.hom) := this
    exact isIso_of_reflects_iso i.hom.hom (Over.forget S)
  have h1 : i.hom.hom ≫ u.hom.hom = i.hom.hom ≫ v.hom.hom := congr(($huv).hom.hom)
  exact Grp.hom_ext _ _ ((cancel_epi i.hom.hom).mp h1)

end SGA.SGA3.ExposeIX
