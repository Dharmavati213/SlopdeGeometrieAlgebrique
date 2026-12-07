/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Rigidity
import SGA.SGA3.ExposeVIII.EssentiallyFreeExamples
import SGA.SGA3.ExposeVIII.QuasiFree

/-!
# SGA 3, Exposé IX, 5.3–5.5, and VIII 6.3

Let `H` be a group of multiplicative type over `S`.

* `IsMultiplicativeType.isEssentiallyFree`: VIII 6.3. `H` is essentially free over `S`.
* `exists_closed_agreeOver`: if `G` is separated, two homomorphisms `u, v : H ⟶ G` agree exactly over a closed subscheme of `S`.
* `isClopen_agree`, `agreeOver_of_forall`: 5.3, for `S` locally noetherian and `H` of finite type.
* `commute_of_invariant`: 5.5. An invariant subgroup of multiplicative type and of finite type of a group `K` with connected fibres is
  central.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {H G : Grp (Over S)}

/-- A group over `Spec A` which is isomorphic to `D(M)` is covered by one affine scheme, whose ring is free over `A`. -/
lemma IsSplitBy.isCoveredByFree {A : CommRingCat.{u}} {G : Grp (Over (Spec A))} {M : Type u} [CommGroup M] (h : IsSplitBy G M) :
    IsCoveredByFree G.X.hom := by
  obtain ⟨e⟩ := h
  intro z
  let φ : A ⟶ CommRingCat.of (MonoidAlgebra A M) := CommRingCat.ofHom (algebraMap A (MonoidAlgebra A M))
  let j : G.X ≅ Over.mk (Spec.map φ) := (Grp.forget _).mapIso (e ≪≫ diagonalizableGroupSpecIso (M := M) A)
  have hi : IsIso j.inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso j).inv)
  have hs : Surjective j.inv.left := inferInstance
  refine ⟨CommRingCat.of (MonoidAlgebra A M), φ, j.inv.left, @IsOpenImmersion.of_isIso _ _ j.inv.left hi, hs.surj z, Over.w j.inv, ?_⟩
  have h1 : φ.hom.toAlgebra = (inferInstanceAs (Algebra A (MonoidAlgebra A M))) := Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [h1]
  exact (inferInstance : Module.Free A (MonoidAlgebra A M))

/-- VIII.6.3: a group of multiplicative type is essentially free over the base. -/
theorem IsMultiplicativeType.isEssentiallyFree (hG : IsMultiplicativeType G) : IsEssentiallyFree G.X.hom := by
  intro s
  obtain ⟨U, S', f, hs, h1, h2, h3, M, _, hM⟩ := hG s
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hsV, hVU⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hs U.isOpen
  obtain ⟨V, rfl⟩ : ∃ V : S.Opens, V = V₀ := ⟨_, rfl⟩
  have hVU' : V ≤ U := hVU
  have : IsAffine V.toScheme := hV
  let j : V.toScheme ⟶ U.toScheme := S.homOfLE hVU'
  let W := pullback f j
  have : CompactSpace W := by
    have : QuasiCompact (pullback.snd f j) := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd f j)
  obtain ⟨Y, p, hp1, hp2, hp3⟩ := W.exists_hom_isAffine_of_isZariskiLocalAtSource @IsLocalIso
  let A : CommRingCat.{u} := Γ(Y, ⊤)
  let q : Spec A ⟶ V.toScheme := Y.isoSpec.inv ≫ p ≫ pullback.snd f j
  have hp4 : Flat p := IsLocalIso.le_of_isZariskiLocalAtSource @Flat _ _ p hp2
  have hq : Flat q := inferInstance
  have hq' : Surjective q := inferInstance
  refine ⟨V, hsV, hV, A, q, hq, hq', ?_⟩
  have hspl : IsSplitBy ((GroupScheme.baseChange (q ≫ V.ι)).obj G) M := by
    refine IsSplitBy.of_comp hM (Y.isoSpec.inv ≫ p ≫ pullback.fst f j) ?_
    simp only [q, Category.assoc]
    rw [pullback.condition_assoc, Scheme.homOfLE_ι]
  exact hspl.isCoveredByFree

variable (u v : H ⟶ G)

/-- If `G` is separated and `H` is of multiplicative type, two homomorphisms `u, v : H ⟶ G` agree exactly over the schemes over a certain
closed subscheme of `S`. -/
theorem exists_closed_agreeOver (hH : IsMultiplicativeType H) [IsSeparated G.X.hom] :
    ∃ (T : Over S), IsClosedImmersion T.hom ∧ ∀ W : Over S, AgreeOver u v W ↔ Nonempty (W ⟶ T) := by
  obtain ⟨T, t, ht, h⟩ := exists_closed_equalizer (X := 𝟙_ (Over S)) hH.isEssentiallyFree.isEssentiallyProjective (Z := G.X)
    (snd _ _ ≫ u.hom.hom) (snd _ _ ≫ v.hom.hom)
  have htl : t.left = T.hom := by simpa using! Over.w t
  refine ⟨T, htl ▸ ht, fun W ↦ ?_⟩
  have h1 : AgreeOver u v W ↔ snd W H.X ≫ u.hom.hom = snd W H.X ≫ v.hom.hom := by
    refine ⟨fun h ↦ h (fst W H.X) _, fun h Z z x ↦ ?_⟩
    have := congr(lift z x ≫ $h)
    rwa [lift_snd_assoc, lift_snd_assoc] at this
  have h2 := h (toUnit W)
  rw [← Category.assoc, ← Category.assoc, whiskerRight_snd] at h2
  rw [h1, h2]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, toUnit_unique _ _⟩⟩

variable {u v}

/-- `u` and `v` agree over the fibre of `P` at `p` if and only if they agree over the fibre of `S` at the image of `p`. -/
lemma agreeOver_fibre_iff (P : Over S) (p : P.left) :
    AgreeOver u v (Over.mk (P.left.fromSpecResidueField p ≫ P.hom)) ↔ AgreeOver u v (fibreOver (P.hom p)) := by
  let f : Over.mk (P.left.fromSpecResidueField p ≫ P.hom) ⟶ fibreOver (P.hom p) :=
    Over.homMk (Spec.map (P.hom.residueFieldMap p)) (P.hom.SpecMap_residueFieldMap_fromSpecResidueField p)
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_hom f⟩
  have h1 : Flat f.left := by
    let := (P.hom.residueFieldMap p).hom.toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (S.residueField (P.hom p))
      (P.left.residueField p)))
  have h2 : Surjective f.left := ⟨fun y ↦ ⟨IsLocalRing.closedPoint (P.left.residueField p), Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have h3 : QuasiCompact f.left := inferInstanceAs (QuasiCompact (Spec.map _))
  exact h.of_fpqc f

variable (u v) in
/-- IX.5.3, "closed": if `G` is separated and `H` is of multiplicative type, the points `s` such that `u_s = v_s` form a closed subset. -/
theorem isClosed_agree (hH : IsMultiplicativeType H) [IsSeparated G.X.hom] : IsClosed {s : S | AgreeOver u v (fibreOver s)} := by
  obtain ⟨T, hT, h⟩ := exists_closed_agreeOver u v hH
  convert T.hom.isClosedEmbedding.isClosed_range
  ext s
  constructor
  · intro hs
    obtain ⟨x⟩ := (h _).mp hs
    refine ⟨x.left (IsLocalRing.closedPoint (S.residueField s)), ?_⟩
    rw [← Scheme.Hom.comp_apply, Over.w x]
    exact S.fromSpecResidueField_apply s _
  · rintro ⟨y, rfl⟩
    exact (agreeOver_fibre_iff T y).mp ((h _).mpr ⟨Over.homMk (T.left.fromSpecResidueField y) rfl⟩)

/-- IX.5.1, for a set of points: `S` is locally noetherian, `H` is of multiplicative type and of finite type, and `u_s` is central if
`u_s = v_s`. Then the points `s` with `u_s = v_s` form an open subset. -/
theorem isOpen_agree [IsLocallyNoetherian S] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) : IsOpen {s : S | AgreeOver u v (fibreOver s)} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨U, hsU, hU⟩ := exists_opens_agreeOver hH s hs (hu s hs)
  refine ⟨U, fun t ht ↦ ?_, U.isOpen, hsU⟩
  exact (agreeOver_fibre_iff (Over.mk U.ι) ⟨t, ht⟩).mp (hU.of_hom (Over.homMk (U.toScheme.fromSpecResidueField ⟨t, ht⟩) rfl))

/-- IX.5.3, first part, for two homomorphisms: if moreover `G` is separated, the points `s` with `u_s = v_s` form an open and closed
subset. (SGA: `v` is trivial. SGA also treats any base, if `G` is of finite presentation.) -/
theorem isClopen_agree [IsLocallyNoetherian S] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom]
    (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) : IsClopen {s : S | AgreeOver u v (fibreOver s)} :=
  ⟨isClosed_agree u v hH, isOpen_agree hH hu⟩

/-- IX.5.3, second part: `u` and `v` agree over every scheme `P` whose image lies in the subset where `u_s = v_s`. -/
theorem agreeOver_of_forall [IsLocallyNoetherian S] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) (P : Over S)
    (hP : ∀ p : P.left, AgreeOver u v (fibreOver (P.hom p))) : AgreeOver u v P := by
  refine AgreeOver.of_openCover fun p ↦ ?_
  obtain ⟨U, hsU, hU⟩ := exists_opens_agreeOver hH (P.hom p) (hP p) (hu _ (hP p))
  refine ⟨P.hom ⁻¹ᵁ U, hsU, hU.of_hom (Over.homMk (P.hom ∣_ U) ?_)⟩
  exact morphismRestrict_ι P.hom U

/-- IX.5.3 for the trivial homomorphism: the points `s` such that `u_s` is trivial form an open and closed subset. -/
theorem isClopen_trivial [IsLocallyNoetherian S] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom]
    (u : H ⟶ G) : IsClopen {s : S | TrivialOver u (fibreOver s)} := by
  have h := isClopen_agree (u := trivialHom H G) (v := u) hH fun _ _ ↦ centralOver_trivialHom _
  convert h using 2
  ext s
  exact ⟨AgreeOver.symm, AgreeOver.symm⟩

/-- IX.5.3 for the trivial homomorphism: `u` is trivial over the schemes whose image lies in the subset where `u_s` is trivial. -/
theorem trivialOver_of_forall [IsLocallyNoetherian S] (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : H ⟶ G)
    (P : Over S) (hP : ∀ p : P.left, TrivialOver u (fibreOver (P.hom p))) : TrivialOver u P :=
  (agreeOver_of_forall (u := trivialHom H G) (v := u) hH (fun _ _ ↦ centralOver_trivialHom _) P fun p ↦ (hP p).symm).symm

section Invariant

/-- An `X`-valued point of the base change, for `X` over `T`, as a map to `T`. -/
noncomputable abbrev mapHom {T : Over S} (X : Over T.left) : (Over.map T.hom).obj X ⟶ T := Over.homMk X.hom rfl

/-- The homomorphism of base changes defined by a homomorphism over `T`. -/
noncomputable def homOfSectionsOver {T : Over S} (φ : HomSections H G T) :
    (GroupScheme.baseChange T.hom).obj H ⟶ (GroupScheme.baseChange T.hom).obj G :=
  homOfSections (HomSections.mk' (H := (GroupScheme.baseChange T.hom).obj H) (G := (GroupScheme.baseChange T.hom).obj G)
    (fun X _ x ↦ (GroupScheme.pointsMulEquiv T.hom G.X X).symm (φ.app (mapHom X) (GroupScheme.pointsMulEquiv T.hom H.X X x)))
    (fun X _ x y ↦ by
      refine (GroupScheme.pointsMulEquiv T.hom G.X X).injective ?_
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      refine (congrArg (φ.app (mapHom X)) (map_mul (GroupScheme.pointsMulEquiv T.hom H.X X) x y)).trans ?_
      refine (φ.app_mul _ _ _).trans ?_
      refine Eq.trans ?_ (map_mul (GroupScheme.pointsMulEquiv T.hom G.X X) _ _).symm
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      rfl)
    fun X X' _ h x ↦ by
      refine (GroupScheme.pointsMulEquiv T.hom G.X X').injective ?_
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp T.hom G.X h _).symm
      rw [MulEquiv.apply_symm_apply, ← φ.app_comp]
      have e : (Over.map T.hom).map h ≫ mapHom X = mapHom X' := Over.OverMorphism.ext (Over.w h)
      rw [e]
      exact congrArg (φ.app (mapHom X')) (GroupScheme.pointsMulEquiv_comp T.hom H.X h x))

lemma comp_homOfSectionsOver {T : Over S} (φ : HomSections H G T) {X : Over T.left} (x : X ⟶ ((GroupScheme.baseChange T.hom).obj H).X) :
    GroupScheme.pointsMulEquiv T.hom G.X X (x ≫ (homOfSectionsOver φ).hom.hom) =
      φ.app (mapHom X) (GroupScheme.pointsMulEquiv T.hom H.X X x) := by
  refine (congrArg (GroupScheme.pointsMulEquiv T.hom G.X X) (comp_homOfSections _ x)).trans ?_
  exact MulEquiv.apply_symm_apply _ _

variable {K : Grp (Over S)}

/-- The subgroup `h : H ⟶ K` is invariant: conjugation by the points of `K` sends points of `H` to points of `H`. -/
def IsInvariantSubgroup (h : H ⟶ K) : Prop :=
  ∀ ⦃T : Over S⦄ (k : T ⟶ K.X) (x : T ⟶ H.X), ∃ y : T ⟶ H.X, y ≫ h.hom.hom = k * (x ≫ h.hom.hom) * k⁻¹

/-- The action of `K` on an invariant subgroup by conjugation, as a homomorphism over the scheme `K`. -/
lemma exists_conjSections (h : H ⟶ K) [Mono h.hom.hom] (hh : IsInvariantSubgroup h) :
    ∃ φ : HomSections H H K.X, ∀ ⦃T : Over S⦄ (k : T ⟶ K.X) (x : T ⟶ H.X),
      φ.app k x ≫ h.hom.hom = k * (x ≫ h.hom.hom) * k⁻¹ := by
  choose a ha using hh
  refine ⟨HomSections.mk' (fun T k x ↦ a k x) (fun T k x y ↦ ?_) (fun T T' k g x ↦ ?_), fun T k x ↦ ha k x⟩
  · rw [← cancel_mono h.hom.hom, ha, MonObj.mul_comp, MonObj.mul_comp, ha, ha]
    group
  · rw [← cancel_mono h.hom.hom, ha, Category.assoc, Category.assoc, ha, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

/-- IX.5.5, over a locally noetherian base: let `K` be a group scheme locally of finite type with connected fibres, and `h : H ⟶ K` an
invariant subgroup of multiplicative type and of finite type. Then `H` is central in `K`. (SGA: any base.) -/
theorem isCentralHom_of_isInvariantSubgroup [IsLocallyNoetherian S] [LocallyOfFiniteType K.X.hom]
    (hK : ∀ s : S, ConnectedSpace ↑(pullback K.X.hom (S.fromSpecResidueField s)))
    (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (h : H ⟶ K) [Mono h.hom.hom] (hh : IsInvariantSubgroup h) :
    IsCentralHom h := by
  obtain ⟨φ, hφ⟩ := exists_conjSections h hh
  let P : Over S := K.X
  let p : P.left ⟶ S := K.X.hom
  let HP := (GroupScheme.baseChange P.hom).obj H
  have hHP : IsMultiplicativeType HP := hH.baseChange _
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian K.X.hom
  have : LocallyOfFiniteType HP.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom P.hom))
  have haff := hHP.isAffineHom
  have : IsCommMonObj HP.X := hHP.isCommMonObj
  let w : HP ⟶ HP := homOfSectionsOver φ
  have hc (s : P.left) : CentralOver (𝟙 HP) (fibreOver s) := fun T _ x g ↦ mul_comm _ _
  have hcl : IsClopen {s : P.left | AgreeOver (𝟙 HP) w (fibreOver s)} := isClopen_agree hHP fun s _ ↦ hc s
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
  have hall : AgreeOver (𝟙 HP) w (𝟙_ (Over P.left)) := agreeOver_of_forall hHP (fun s _ ↦ hc s) _ fun p ↦ huniv p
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

end SGA.SGA3.ExposeIX
