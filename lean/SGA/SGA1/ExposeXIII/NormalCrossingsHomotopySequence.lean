/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian
import SGA.SGA1.ExposeXIII.HomotopySequenceOverBase
import SGA.SGA1.ExposeXIII.NormalCrossingsConnected
import SGA.SGA1.ExposeXIII.ProperComposition
import SGA.SGA1.ExposeXIII.ProperHomotopySequence
import SGA.SGA1.ExposeXIII.TameTorsorsFromBaseLEOne

/-!
# SGA 1, Exposé XIII, 2.9 for constant groups, and 4.4, third part

Let `p : Z ⟶ S` be proper, `Y` the support of a divisor of `Z` with normal crossings relative to `S`, and `X = Z - Y`.

* `isCohomologicallyProperLEOneGroup_locConstGroup`: the constant sheaves of finite groups whose order is invertible on `S` are cohomologically proper for
  `X ⟶ S` in dimension `≤ 1` (the case of XIII 2.9 used in 4.4).
* `normalCrossingsHomotopyExactSequence`: XIII 4.4, third part, over a locally noetherian base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup locConstConstantGroup etalePullback etalePushforward etaleYoneda
  IsLocallyConstantFiniteSheaf IsIndFiniteGroup etaleBaseChangeMap etaleAgreementLocus)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt)

section Constant

variable {T T' X : Scheme.{u}} (m : T' ⟶ T) (e : T' ⟶ X) [Etale e] (C : Type u) [Group C]

/-- The inverse image of locally constant functions. -/
def locConstMap : SectionMap m (locConstGroup T C ⋙ forget GrpCat) (restrictGroup (locConstGroup X C) e ⋙ forget GrpCat) where
  app {W V} k _ x := (show LocallyConstant V.left C from LocallyConstant.comap ⟨k, k.continuous⟩ (show LocallyConstant W.left C from x))
  map_app {W V V'} k hk a k' hk' h x := by
    refine LocallyConstant.ext fun v ↦ ?_
    subst h
    exact congrArg (show LocallyConstant W.left C from x) (Scheme.Hom.comp_apply a.left k v).symm
  app_map {W W' V} k hk b k' hk' h x := by
    refine LocallyConstant.ext fun v ↦ ?_
    subst h
    exact congrArg (show LocallyConstant W.left C from x) (Scheme.Hom.comp_apply k b.left v).symm

lemma isGroupMap_locConstMap : SectionMap.IsGroupMap (G := locConstGroup T C) (G' := restrictGroup (locConstGroup X C) e) (locConstMap m e C) :=
  fun _ _ _ _ _ _ ↦ rfl

lemma isInverseImage_locConstMap : (locConstMap m e C).IsInverseImage where
  exists_local V x' v := by
    let f : LocallyConstant V.left C := x'
    let O : V.left.Opens := ⟨{w | f w = f v}, f.isLocallyConstant.isOpen_fiber _⟩
    have hV : Etale V.hom := V.prop
    let V' : T'.Etale := Scheme.Etale.mk (O.ι ≫ V.hom)
    let a : V' ⟶ V := MorphismProperty.Over.homMk O.ι rfl
    let top := Scheme.Etale.top T
    refine ⟨V', a, top, V'.hom ≫ m, Category.comp_id _, (LocallyConstant.const _ (f v) : LocallyConstant top.left C), ⟨⟨v, rfl⟩, rfl⟩, ?_⟩
    refine LocallyConstant.ext fun w ↦ ?_
    exact w.2
  eq_local W x y V k hk h v := by
    let f : LocallyConstant W.left C := x
    let g : LocallyConstant W.left C := y
    let O : W.left.Opens := ⟨{w | f w = g w}, (f.isLocallyConstant.prodMk g.isLocallyConstant) {q | q.1 = q.2}⟩
    have hW : Etale W.hom := W.prop
    let W' : T.Etale := Scheme.Etale.mk (O.ι ≫ W.hom)
    let b : W' ⟶ W := MorphismProperty.Over.homMk O.ι rfl
    have hv : f (k v) = g (k v) := congrArg (fun c : LocallyConstant V.left C ↦ c v) h
    exact ⟨W', b, ⟨k v, hv⟩, rfl, LocallyConstant.ext fun w ↦ w.2⟩

end Constant

section Finite

/-- On a connected scheme, a locally constant sheaf with finite values has finitely many global sections. -/
theorem finite_sections_of_connectedSpace {T : Scheme.{u}} [ConnectedSpace T] {B : Sheaf T.smallEtaleTopology (Type u)}
    (hB : IsLocallyConstantFiniteSheaf B) : Finite (B.obj.obj (op (Scheme.Etale.top T))) := by
  obtain ⟨x⟩ : Nonempty T := inferInstance
  let t := T.fromSpecAlgClosure x
  have hfin := finite_sections_of_isLocallyConstantFiniteSheaf (hB.etalePullback t)
  let top := Scheme.Etale.top (Spec (.of (AlgebraicClosure (T.residueField x))))
  have ht : t ≫ (Scheme.Etale.top T).hom = top.hom ≫ t := (Category.comp_id t).trans (Category.id_comp t).symm
  refine Finite.of_injective ((sheafUnitMap t B).app (W := Scheme.Etale.top T) (V := top) t ht) fun a b hab ↦ ?_
  obtain ⟨z⟩ : Nonempty top.left := inferInstanceAs (Nonempty ↥(Spec (.of (AlgebraicClosure (T.residueField x)))))
  obtain ⟨W', c, w', hw', hc⟩ := (isInverseImage_sheafUnitMap t B).eq_local _ a b top t ht hab z
  have hne : t z ∈ etaleAgreementLocus B a b := ⟨W', c, w', hc, hw'⟩
  have hcl := isClopen_etaleAgreementLocus hB.isLocallyConstantSheaf a b
  have : ConnectedSpace (Scheme.Etale.top T).left := inferInstanceAs (ConnectedSpace T)
  exact Scheme.eq_of_etaleAgreementLocus_eq_univ fun w ↦ hcl.eq_univ ⟨_, hne⟩ ▸ Set.mem_univ w

/-- The fibres of the direct image of a locally constant sheaf with finite values are finite, if the geometric fibres are connected and the sheaf is
cohomologically proper in dimension `≤ 0`. -/
theorem finite_fibre_pushforward {X S : Scheme.{u}} {f : X ⟶ S} {F : Sheaf X.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F)
    (hcp : IsCohomologicallyProperLEZero (𝟙 S) f F) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S) [ConnectedSpace ↥(pullback f ξ)] :
    Finite (((etalePullback ξ).obj ((etalePushforward f).obj F)).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) := by
  have hsq : IsPullback (pullback.fst f ξ) (pullback.snd f ξ) f ξ := .of_hasPullback f ξ
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app F) := hcp.isIso_etaleBaseChangeMap hsq
  let B := (etalePullback (pullback.fst f ξ)).obj F
  have h₁ : Finite (B.obj.obj (op (Scheme.Etale.top (pullback f ξ)))) := finite_sections_of_connectedSpace (hF.etalePullback _)
  have h₂ : Finite (B.obj.obj (op ((Scheme.Etale.pullback (pullback.snd f ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((B.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd f ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₂ _ (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app F)) (op (Scheme.Etale.top _))).1

end Finite

section Prime

variable {Z S : Scheme.{u}} {p : Z ⟶ S} {Y : Set Z} {X : Z.Opens} (C : Type u) [Group C]

/-- A constant group whose order is invertible on `S` is prime to the residue characteristics. -/
lemma isPrimeToResidueChars_locConstGroup (hC : IsLGroup (primesInvertibleOn S) C) :
    IsPrimeToResidueChars p Y X (groupSheaf (isSheaf_locConstGroup (X : Scheme.{u}) C)) := by
  intro Ω _ _ s y _ K _ _ _ κ _ L _ _ _ ⟨i⟩ hdvd
  have hCf : Finite C := hC.1
  obtain ⟨E, _, _, _, _, hE, -, -⟩ := exists_isGalois_splitting (K := K) L L
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.FinitePresentation K E := (Algebra.FinitePresentation.of_finiteType (R := K) (A := E)).mp inferInstance
  have : Algebra.Etale K E := ⟨inferInstance, inferInstance⟩
  -- the sections over `E`
  obtain ⟨j⟩ := nonempty_groupSheaf_iso (isSheaf_locConstGroup (X : Scheme.{u}) C) (isSheaf_restrictGroup (isSheaf_locConstGroup (Spec (.of K)) C) (𝟙 _))
    (isInverseImage_locConstMap κ (𝟙 (Spec (.of K))) C)
  have h₁ : Nat.card (etaleSpec K E ⟶ etaleSpec K L) = Nat.card (LocallyConstant ↥(Spec (.of E)) C) :=
    Nat.card_congr ((i.app (op (etaleSpec K E))).toEquiv.symm.trans ((((sheafToPresheaf _ _).mapIso j).app (op (etaleSpec K E))).toEquiv))
  have hs : Subsingleton ↥(Spec (.of E)) := inferInstanceAs (Subsingleton (PrimeSpectrum E))
  obtain ⟨v⟩ : Nonempty ↥(Spec (.of E)) := inferInstanceAs (Nonempty (PrimeSpectrum E))
  have h₂ : Nat.card (LocallyConstant ↥(Spec (.of E)) C) = Nat.card C := by
    refine Nat.card_congr ⟨fun f ↦ f v, fun c ↦ LocallyConstant.const _ c, fun f ↦ LocallyConstant.ext fun w ↦ ?_, fun c ↦ rfl⟩
    rw [Subsingleton.elim w v]
    rfl
  have h₃ : Module.finrank K L = Nat.card C := by
    rw [← hE, ← h₂, ← h₁]
    exact Nat.card_congr (Equiv.ofBijective _ (bijective_etaleSpecHom L E))
  rw [h₃] at hdvd
  -- the characteristic of `Ω` is not a residue characteristic prime to `L`
  rcases (CharP.char_is_prime_or_zero Ω (ringChar Ω)) with hp | hp
  · have hmem := (hC.2 _ hp hdvd).2 (s.imagePoint)
    refine hmem ?_
    have hchar : ringChar Ω = ringChar (S.residueField s.imagePoint) := by
      have := ringChar.charP (S.residueField s.imagePoint)
      exact (ringChar.eq Ω (ringChar (S.residueField s.imagePoint)) (C := charP_of_injective_ringHom s.residueFieldEmbedding.hom.injective _))
    exact hchar.symm
  · rw [hp, zero_dvd_iff] at hdvd
    exact Nat.card_pos.ne' hdvd

/-- A constant group comes from the base. -/
lemma isLocallyInverseImageOfConstructibleGroup_locConstGroup [Finite C] :
    IsLocallyInverseImageOfConstructibleGroup p X (locConstGroup (X : Scheme.{u}) C) := by
  refine ⟨S, 𝟙 S, inferInstance, inferInstance, pullback p (𝟙 S), 𝟙 _, inferInstance, inferInstance, locConstGroup S C, isSheaf_locConstGroup S C,
    ((locConstConstantGroup S C).isLocallyConstantFiniteSheaf (isSheaf_locConstGroup S C)).isConstructibleSheaf, locConstMap _ _ C,
    isInverseImage_locConstMap _ _ C, isGroupMap_locConstMap _ _ C⟩

lemma isIndFiniteGroup_locConstGroup (T : Scheme.{u}) [Finite C] : IsIndFiniteGroup (locConstGroup T C) := by
  intro U s hs u
  obtain ⟨O, hOo, huO, hO⟩ : ∃ O : Set U.left, IsOpen O ∧ u ∈ O ∧ ∀ f ∈ s, ∀ w ∈ O,
      (show LocallyConstant U.left C from f) w = (show LocallyConstant U.left C from f) u := by
    refine ⟨⋂ f ∈ s, {w | (show LocallyConstant U.left C from f) w = (show LocallyConstant U.left C from f) u},
      hs.isOpen_biInter fun f _ ↦ (show LocallyConstant U.left C from f).isLocallyConstant.isOpen_fiber _,
      Set.mem_iInter₂.2 fun _ _ ↦ rfl, fun f hf w hw ↦ Set.mem_iInter₂.1 hw f hf⟩
  have hU : Etale U.hom := U.prop
  let O' : U.left.Opens := ⟨O, hOo⟩
  let V : T.Etale := Scheme.Etale.mk (O'.ι ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk O'.ι rfl
  refine ⟨V, a, ⟨⟨u, huO⟩, rfl⟩, ?_⟩
  -- the image is contained in the group of the constant functions
  let γ : C →* (locConstGroup T C).obj (op V) :=
    { toFun := fun c ↦ (LocallyConstant.const V.left c : LocallyConstant V.left C)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hle : Subgroup.closure ((locConstGroup T C).map a.op '' s) ≤ γ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨(show LocallyConstant U.left C from f) u, LocallyConstant.ext fun w ↦ (hO f hf w.1 w.2).symm⟩
  have hfin : Finite γ.range := Finite.of_surjective γ.rangeRestrict γ.rangeRestrict_surjective
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

end Prime

section Main

variable {Z S : Scheme.{u}} {p : Z ⟶ S} {Y : Set Z} {X : Z.Opens}

/-- **XIII 2.9** for constant groups: let `p : Z ⟶ S` be proper, `Y` the support of a divisor with normal crossings relative to `S`, and `X = Z - Y`, with
`X ⟶ Z` quasi-compact. Let `C` be a finite group whose order is invertible on `S`. Then the constant sheaf `C` is cohomologically proper for `X ⟶ S` in dimension
`≤ 1`. -/
theorem isCohomologicallyProperLEOneGroup_locConstGroup [IsProper p] [QuasiCompact X.ι] (hY : IsNormalCrossingsSupport p Y) (hX : (X : Set Z) = Yᶜ)
    (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) :
    IsCohomologicallyProperLEOneGroup (𝟙 S) (X.ι ≫ p) (isSheaf_locConstGroup (X : Scheme.{u}) C) := by
  have hCf : Finite C := hC.1
  have h₁ : IsCohomologicallyProperLEOneGroup p X.ι (isSheaf_locConstGroup (X : Scheme.{u}) C) :=
    isCohomologicallyProperLEOneGroup_fromBase hX hY (isSheaf_locConstGroup (X : Scheme.{u}) C) (isLocallyInverseImageOfConstructibleGroup_locConstGroup C)
      (isPrimeToResidueChars_locConstGroup C hC)
  have h₂ : IsCohomologicallyProperLEOneGroup (p ≫ 𝟙 S) X.ι (isSheaf_locConstGroup (X : Scheme.{u}) C) := by
    rw [Category.comp_id]
    exact h₁
  exact IsCohomologicallyProperLEOneGroup.comp_of_isProper (𝟙 S) X.ι p (isIndFiniteGroup_locConstGroup C _) h₂

/-- An open subscheme of a scheme with geometrically reduced fibres has geometrically reduced fibres. -/
lemma geometricallyReduced_ι_comp [GeometricallyReduced p] : GeometricallyReduced (X.ι ≫ p) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ t ↦ ?_⟩
  let q : pullback p t ⟶ Z := pullback.fst p t
  have hsq : IsPullback q (pullback.snd p t) p t := .of_hasPullback p t
  have : IsReduced (pullback p t) := GeometricallyReduced.geometrically_isReduced (f := p) t _ _ hsq
  have h₂ : IsPullback (q ∣_ X) ((q ⁻¹ᵁ X).ι ≫ pullback.snd p t) (X.ι ≫ p) t := (isPullback_morphismRestrict q X).paste_vert hsq
  have h₃ : IsReduced (q ⁻¹ᵁ X : Scheme.{u}) := inferInstance
  exact isReduced_of_isOpenImmersion h₂.isoPullback.inv

/-- **XIII 4.4, third part**, over a locally noetherian base: let `p : Z ⟶ S` be proper, flat, with separable connected geometric fibres, `S` connected and locally
noetherian, `X` the complement of a divisor of `Z` with normal crossings relative to `S`, and `L` the set of the primes which are invertible on `S`. Then the
sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (SGA has no noetherian hypothesis, and asks that `Z` is of finite presentation.) -/
theorem normalCrossingsHomotopyExactSequence : NormalCrossingsHomotopyExactSequenceStatement.{u} := by
  intro Z S p _ _ _ _ _ _ X hY Ω₀ _ _ s Ω _ _ a
  let Y : Set Z := (X : Set Z)ᶜ
  have hX : (X : Set Z) = Yᶜ := (compl_compl _).symm
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian p
  have hfp : LocallyOfFinitePresentation (X.ι ≫ p) := inferInstance
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hred : GeometricallyReduced (X.ι ≫ p) := geometricallyReduced_ι_comp
  have hL (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) :=
    isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY hX C hC
  have : ConnectedSpace ↥(pullback (X.ι ≫ p) s) :=
    GeometricallyConnected.geometrically_connectedSpace (f := X.ι ≫ p) s _ _ (IsPullback.of_hasPullback _ _)
  refine isProLExact_of_locConstGroup_of_isLocallyZeroAcyclic (isLocallyZeroAcyclic_of_flat _) (isZeroAcyclic_of_isNormalCrossingsSupport hY hX)
    (fun C _ hC ↦ hL C hC) (fun S' E hc hEL ↦ ?_) s a
  have hS' : Etale S'.hom := S'.prop.2
  have hS'n : IsLocallyNoetherian ((𝟭 Scheme.{u}).obj S'.left) := LocallyOfFiniteType.isLocallyNoetherian (show S'.left ⟶ S from S'.hom)
  have hEf : IsFinite (fEtObj E).hom := E.prop.1
  have hcp := isCohomologicallyProperLEZero_of_isLGaloisQuotient hL (IsPullback.of_hasPullback S'.hom (X.ι ≫ p)).flip hEL
  have hlc := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)
  have hsq := IsPullback.of_hasPullback S'.hom (X.ι ≫ p)
  have hf₁ : Flat (pullback.fst S'.hom (X.ι ≫ p)) := inferInstance
  have hf₂ : GeometricallyReduced (pullback.fst S'.hom (X.ι ≫ p)) := inferInstance
  have hf₃ : GeometricallyConnected (pullback.fst S'.hom (X.ι ≫ p)) := inferInstance
  refine isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_of_finite_fibres
    (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hlc.isLocallyConstantSheaf hcp (isLocallyZeroAcyclic_of_flat _)) fun Ω' _ _ ξ ↦ ?_)
  have : ConnectedSpace ↥(pullback (pullback.fst S'.hom (X.ι ≫ p)) ξ) :=
    GeometricallyConnected.geometrically_connectedSpace (f := pullback.fst S'.hom (X.ι ≫ p)) ξ _ _ (IsPullback.of_hasPullback _ _)
  exact finite_fibre_pushforward hlc hcp ξ

end Main

end SGA.SGA1.ExposeXIII
