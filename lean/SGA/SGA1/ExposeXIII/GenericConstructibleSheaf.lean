/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstructiblePushout
import SGA.SGA1.ExposeXIII.GenericConstantSheafConstructible

/-!
# SGA 1, Exposé XIII, 3.1 1) b): the tools

The proof of XIII 3.1 1) b) (in `GenericConstructibleProper`) uses:

* `IsProperOver W s f A`: the base change maps of `A` are isomorphisms along every change of base with image in `W`; with XIII 1.13 1)
  (`IsProperOver.of_isLimit_fork`), finite products (`IsProperOver.of_isLimit`), XIII 1.6 2) (`IsProperOver.pushforward`), and the link with XIII 3.1 1) a)
  (`GenericallyHolds.exists_isProperOver`).
* `exists_mono_pi_pushforward_constant`: on a noetherian scheme, a constructible sheaf of sets embeds in a finite product of direct images of finite constant
  sheaves, by morphisms of finite type. (SGA 4 IX 2.14 (ii) has finite morphisms.)
* `isLimit_fork_pushout`: a subsheaf `F ⊆ G` is the equalizer of the two maps from `G` to the pushout `G ⊔_F G`.
-/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleAdjunction etaleBaseChangeMap etalePushforwardComp
  IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Limits

/-- Sheaves have finite products. (Stated with free universes, so that Lean finds the instance.) -/
theorem hasFiniteProducts_sheaf_free {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : GrothendieckTopology C) [HasFiniteProducts D] :
    HasFiniteProducts (Sheaf J D) := inferInstance

/-- Finite products of étale sheaves of sets. (A high priority, so that Lean finds it before instances in which the universes get stuck.) -/
noncomputable instance (priority := 10000) hasLimit_discrete_etaleSheaf (X : Scheme.{u}) {κ : Type} [Finite κ] (G : κ → Sheaf X.smallEtaleTopology (Type u)) :
    HasLimit (Discrete.functor G : Discrete κ ⥤ Sheaf X.smallEtaleTopology (Type u)) :=
  @HasLimitsOfShape.has_limit _ _ _ _ (@hasLimitsOfShape_discrete _ _ (hasFiniteProducts_sheaf_free.{u, u + 1, u, u + 1} X.smallEtaleTopology (D := Type u)) κ _) _

/-- Every monomorphism of sheaves is the equalizer of two maps. (Stated with free universes.) -/
theorem isRegularMonoCategory_sheaf_free {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : GrothendieckTopology C) [HasSheafify J D] [Adhesive D]
    [HasPullbacks D] [HasPushouts D] : IsRegularMonoCategory (Sheaf J D) :=
  have : Adhesive (Sheaf J D) := inferInstance
  inferInstance

/-- A natural transformation between two functors which keep a limit is an isomorphism at the limit, if it is one at each object of the diagram. -/
lemma isIso_app_of_isLimit {C D J : Type*} [Category* C] [Category* D] [Category* J] {L₁ L₂ : C ⥤ D} (α : L₁ ⟶ L₂) {K : J ⥤ C} {c : Cone K}
    (h₁ : IsLimit (L₁.mapCone c)) (h₂ : IsLimit (L₂.mapCone c)) (hα : ∀ j, IsIso (α.app (K.obj j))) : IsIso (α.app c.pt) := by
  let e : K ⋙ L₁ ≅ K ⋙ L₂ := NatIso.ofComponents (fun j ↦ asIso (α.app (K.obj j))) (fun f ↦ α.naturality (K.map f))
  have h : α.app c.pt = (h₁.conePointsIsoOfNatIso h₂ e).hom := h₂.hom_ext fun j ↦ by
    rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
    exact (α.naturality (c.π.app j)).symm
  rw [h]
  infer_instance

end Limits

section Over

variable {S X Y : Scheme.{u}}

/-- The base change maps of `A` are isomorphisms along every change of base `S' ⟶ S` with image in `W`. -/
def IsProperOver (W : Set S) (s : Y ⟶ S) (f : X ⟶ Y) (A : Sheaf X.smallEtaleTopology (Type u)) : Prop :=
  ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), Set.range t ⊆ W → IsPullback g s' s t →
    ∀ hX : IsPullback h f' f g, IsIso ((etaleBaseChangeMap hX.w).app A)

/-- The base change maps of `A` are injective along every change of base `S' ⟶ S` with image in `W`. -/
def IsInjectiveOver (W : Set S) (s : Y ⟶ S) (f : X ⟶ Y) (A : Sheaf X.smallEtaleTopology (Type u)) : Prop :=
  ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), Set.range t ⊆ W → IsPullback g s' s t →
    ∀ hX : IsPullback h f' f g, Mono ((etaleBaseChangeMap hX.w).app A)

variable {W W' : Set S} {s : Y ⟶ S} {f : X ⟶ Y} {A A' : Sheaf X.smallEtaleTopology (Type u)}

lemma IsProperOver.mono (H : IsProperOver W s f A) (hW : W' ⊆ W) : IsProperOver W' s f A :=
  fun _ _ _ t s' g h f' ht hY hX ↦ H t s' g h f' (ht.trans hW) hY hX

lemma IsProperOver.isInjectiveOver (H : IsProperOver W s f A) : IsInjectiveOver W s f A :=
  fun _ _ _ t s' g h f' ht hY hX ↦ have := H t s' g h f' ht hY hX; inferInstance

lemma IsProperOver.of_iso (H : IsProperOver W s f A) (e : A ≅ A') : IsProperOver W s f A' := by
  intro S' Y' X' t s' g h f' ht hY hX
  have := H t s' g h f' ht hY hX
  rw [etaleBaseChangeMap_app_eq_of_iso hX.w e]
  infer_instance

/-- XIII 1.13 1), over `W`: if `F` is the equalizer of two maps `G ⇉ H`, with `G` proper and `H` injective over `W`, then `F` is proper over `W`. -/
theorem IsProperOver.of_isLimit_fork {G H : Sheaf X.smallEtaleTopology (Type u)} {a b : G ⟶ H} {c : Fork a b} (hc : IsLimit c)
    (hG : IsProperOver W s f G) (hH : IsInjectiveOver W s f H) : IsProperOver W s f c.pt := by
  intro S' Y' X' t s' g h f' ht hY hX
  have := hG t s' g h f' ht hY hX
  have := hH t s' g h f' ht hY hX
  let bc := etaleBaseChangeMap hX.w
  have hc' : IsLimit (Fork.ofι c.ι c.condition) := hc.ofIsoLimit (Fork.isoForkOfι c)
  have := (etaleAdjunction f).rightAdjoint_preservesLimits
  have := (etaleAdjunction f').rightAdjoint_preservesLimits
  have h₁ := isLimitForkMapOfIsLimit (etalePushforward f ⋙ etalePullback g) c.condition hc'
  have h₂ := isLimitForkMapOfIsLimit (etalePullback h ⋙ etalePushforward f') c.condition hc'
  exact isIso_of_fork_map h₁ h₂ (bc.app G) (bc.app H) (bc.naturality a) (bc.naturality b) (bc.app c.pt) (bc.naturality c.ι).symm

/-- A finite product of sheaves which are proper over `W` is proper over `W`. -/
theorem IsProperOver.of_isLimit {κ : Type} [Fintype κ] {D : Discrete κ ⥤ Sheaf X.smallEtaleTopology (Type u)} {c : Cone D} (hc : IsLimit c)
    (hD : ∀ k : κ, IsProperOver W s f (D.obj ⟨k⟩)) : IsProperOver W s f c.pt := by
  intro S' Y' X' t s' g h f' ht hY hX
  have := (etaleAdjunction f).rightAdjoint_preservesLimits
  have := (etaleAdjunction f').rightAdjoint_preservesLimits
  have h₁ := isLimitOfPreserves (etalePushforward f ⋙ etalePullback g) hc
  have h₂ := isLimitOfPreserves (etalePullback h ⋙ etalePushforward f') hc
  exact isIso_app_of_isLimit (etaleBaseChangeMap hX.w).natTrans h₁ h₂ fun k ↦ hD k.as t s' g h f' ht hY hX

/-- XIII 1.6 2), over `W`: the direct image of a sheaf `B` by `τ : T ⟶ X`. -/
theorem IsProperOver.pushforward {T : Scheme.{u}} {τ : T ⟶ X} {B : Sheaf T.smallEtaleTopology (Type u)} (hτf : IsProperOver W s (τ ≫ f) B)
    (hτ : IsInjectiveOver W (f ≫ s) τ B) : IsProperOver W s f ((etalePushforward τ).obj B) := by
  intro S' Z' Y' t s' m k g' ht hZ hY
  have h₁ := IsPullback.of_hasPullback τ k
  have H := hτf t s' m _ _ ht hZ (h₁.paste_vert hY)
  have := hτ t _ _ _ _ ht (hY.paste_vert hZ) h₁
  rw [Scheme.etaleBaseChangeMap_comp_app h₁.w hY.w (h₁.paste_vert hY).w] at H
  set a := (etalePullback m).map ((etalePushforwardComp τ f).hom.app B)
  set i := (etaleBaseChangeMap hY.w).app ((etalePushforward τ).obj B)
  set j := (etalePushforward g').map ((etaleBaseChangeMap h₁.w).app B)
  set b := (etalePushforwardComp (pullback.snd τ k) g').inv.app ((etalePullback (pullback.fst τ k)).obj B)
  have : IsIso (i ≫ j) := by
    have : IsIso ((a ≫ i ≫ j) ≫ b) := by simpa using H
    have : IsIso (a ≫ i ≫ j) := IsIso.of_isIso_comp_right _ b
    exact IsIso.of_isIso_comp_left a _
  have : IsSplitEpi j := ⟨⟨{ section_ := inv (i ≫ j) ≫ i, id := by simp }⟩⟩
  have : IsIso j := isIso_of_mono_of_isSplitEpi j
  exact IsIso.of_isIso_comp_right i j

/-- XIII 3.1 1) a) gives, over an open subset `W` of the base, that the finite constant sheaves are proper over `W`. -/
theorem GenericallyHolds.exists_isProperOver (H : GenericallyHolds ConstConstructible s f) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ (E : Type u) [Finite E] (A : Sheaf X.smallEtaleTopology (Type u)), ConstantValue A E → IsProperOver W s f A := by
  obtain ⟨W, hW, H⟩ := H
  refine ⟨W, hW, fun E _ A κ S' Y' X' t s' g h f' ht hY hX ↦ ?_⟩
  -- the family over `W`
  let gW : pullback s W.ι ⟶ Y := pullback.fst s W.ι
  have hYW : IsPullback gW (pullback.snd s W.ι) s W.ι := IsPullback.of_hasPullback _ _
  have hXW : IsPullback (pullback.fst f gW) (pullback.snd f gW) f gW := IsPullback.of_hasPullback _ _
  have HW := (H W.ι _ gW _ _ (by rw [Scheme.Opens.range_ι]) hYW hXW E).1
  have hgW : Etale gW := inferInstance
  -- the change of base factors through `W`
  let t₀ : S' ⟶ W := IsOpenImmersion.lift W.ι t (by rwa [Scheme.Opens.range_ι])
  have ht₀ : t₀ ≫ W.ι = t := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g₀, rfl, hg₀⟩ : ∃ g₀, g₀ ≫ gW = g ∧ g₀ ≫ pullback.snd s W.ι = s' ≫ t₀ :=
    ⟨hYW.lift g (s' ≫ t₀) (by rw [hY.w, Category.assoc, ht₀]), hYW.lift_fst _ _ _, hYW.lift_snd _ _ _⟩
  have hY₁ : IsPullback g₀ s' (pullback.snd s W.ι) t₀ := by
    refine IsPullback.of_right (h₁₂ := gW) (h₂₂ := W.ι) (v₁₃ := s) ?_ hg₀ hYW
    rw [ht₀]
    exact hY
  obtain ⟨h₀, rfl, hh₀⟩ : ∃ h₀, h₀ ≫ pullback.fst f gW = h ∧ h₀ ≫ pullback.snd f gW = f' ≫ g₀ :=
    ⟨hXW.lift h (f' ≫ g₀) (by rw [hX.w, Category.assoc]), hXW.lift_fst _ _ _, hXW.lift_snd _ _ _⟩
  have hX₁ : IsPullback h₀ f' (pullback.snd f gW) g₀ := IsPullback.of_right (h₁₂ := pullback.fst f gW) (h₂₂ := gW) (v₁₃ := f) hX hh₀ hXW
  refine (isIso_baseChangeMap_etale_comp_iff hXW hX₁.w hX.w A).2 ?_
  exact (constLEZero_iff (constantValuePullback κ (pullback.fst f gW))).1 HW t₀ s' g₀ h₀ f' hY₁ hX₁

/-- A sheaf which is proper over an open subset `W` of the base is cohomologically proper for the family over `W`. -/
theorem IsProperOver.isCohomologicallyProperLEZero {W : S.Opens} (H : IsProperOver W s f A) {Y₁ X₁ : Scheme.{u}} {s₁ : Y₁ ⟶ W} {gW : Y₁ ⟶ Y}
    {hW : X₁ ⟶ X} {f₁ : X₁ ⟶ Y₁} (hY : IsPullback gW s₁ s W.ι) (hX : IsPullback hW f₁ f gW) :
    IsCohomologicallyProperLEZero s₁ f₁ ((etalePullback hW).obj A) := by
  intro S' Y' X' t s' g h f' hY' hX'
  have hgW : Etale gW := MorphismProperty.of_isPullback hY.flip inferInstance
  have hr : Set.range (t ≫ W.ι) ⊆ (W : Set S) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (t y).2
  have := H (t ≫ W.ι) s' (g ≫ gW) (h ≫ hW) f' hr (hY'.paste_horiz hY) (hX'.paste_horiz hX)
  exact (isIso_baseChangeMap_etale_comp_iff hX hX'.w (hX'.paste_horiz hX).w A).1 this

end Over

section Embedding

variable {X : Scheme.{u}} {A : Sheaf X.smallEtaleTopology (Type u)}

/-- Two sections agree if their inverse images by a family of morphisms, which together reach all points, agree. -/
lemma eq_of_forall_unit_eq {κ : Type*} {T : κ → Scheme.{u}} (τ : ∀ k, T k ⟶ X) (hτ : ∀ x : X, ∃ k t, τ k t = x) {V : X.Etale}
    {x y : A.obj.obj (op V)} (h : ∀ k, ((etaleAdjunction (τ k)).unit.app A).hom.app (op V) x = ((etaleAdjunction (τ k)).unit.app A).hom.app (op V) y) :
    x = y := by
  refine Scheme.eq_of_etaleAgreementLocus_eq_univ fun w ↦ ?_
  obtain ⟨k, t, ht⟩ := hτ (V.hom w)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := τ k) w t ht.symm
  have h₂ (x : A.obj.obj (op V)) : (sheafUnitMap (τ k) A).app (W := V) (V := (Scheme.Etale.pullback (τ k)).obj V) (pullback.fst V.hom (τ k))
      pullback.condition x = ((etaleAdjunction (τ k)).unit.app A).hom.app (op V) x := by
    refine (Scheme.SectionMap.ofFamily_app (Scheme.etaleUnitApp (τ k) A) (Scheme.isInverseImageMap_unit (τ k) A).naturality _ _ (𝟙 _)
      (Category.id_comp _) x).trans ?_
    rw [op_id, Functor.map_id_apply]
    rfl
  obtain ⟨W', b, w', hw', hb⟩ := (isInverseImage_sheafUnitMap (τ k) A).eq_local V x y ((Scheme.Etale.pullback (τ k)).obj V) (pullback.fst V.hom (τ k))
    pullback.condition (by rw [h₂, h₂]; exact h k) z
  exact ⟨W', b, w', hb, hw'.trans hz⟩

/-- **SGA 4 IX 2.14 (ii)**, a variant: on a noetherian scheme, a constructible sheaf of sets embeds in a finite product of direct images of finite constant
sheaves, by morphisms of finite type from affine schemes. (SGA 4 has finite morphisms.) -/
theorem exists_mono_pi_pushforward_constant [IsNoetherian X] (hA : IsConstructibleSheaf A) :
    ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (τ : ∀ k, T k ⟶ X) (_ : ∀ k, LocallyOfFiniteType (τ k)) (_ : ∀ k, IsAffine (T k)) (E : Fin n → Type u)
      (_ : ∀ k, Finite (E k)) (φ : A ⟶ ∏ᶜ fun k ↦ (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E k))), Mono φ := by
  have hXn := isLocallyNoetherian_of_isNoetherian X
  obtain ⟨m, Z, i, hi, -, -, hcov, hlc⟩ := hA
  have hlft (j : Fin m) : LocallyOfFiniteType (i j) := by
    have := hi j
    rw [← (i j).liftCoborder_ι]
    infer_instance
  have key (j : Fin m) (z : Z j) : ∃ (W : Scheme.{u}) (e : W ⟶ Z j) (_ : Etale e) (_ : IsAffine W), z ∈ Set.range e ∧
      ∃ (E : Type u) (_ : Finite E), Nonempty ((etalePullback (e ≫ i j)).obj A ≅ (constantSheaf W.smallEtaleTopology (Type u)).obj E) := by
    obtain ⟨W, e, _, w, hw, E, hE, ⟨φ⟩⟩ := hlc j z
    obtain ⟨O, hO, hwO, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) (Set.mem_univ w)
    refine ⟨O, O.ι ≫ e, inferInstance, hO, ⟨⟨w, hwO⟩, (Scheme.Hom.comp_apply O.ι e _).trans hw⟩, E, hE, ⟨?_⟩⟩
    exact ((Scheme.etalePullbackComp (O.ι ≫ e) (i j)).app A).symm ≪≫ ((Scheme.etalePullbackComp O.ι e).app _).symm ≪≫ (etalePullback O.ι).mapIso φ ≪≫
      (Scheme.etalePullbackConstantSheafIso O.ι).app E
  choose W e he hW hz E hE hφ using key
  have hcomp (j : Fin m) : CompactSpace (Z j) := by
    have := hi j
    have h₁ : IsCompact (Set.range (i j)) := TopologicalSpace.NoetherianSpace.isCompact _
    rw [← Set.image_univ] at h₁
    exact isCompact_univ_iff.1 (((i j).isEmbedding.isInducing.isCompact_iff).2 h₁)
  have hfin (j : Fin m) := isCompact_univ.elim_finite_subcover (fun z : Z j ↦ Set.range (e j z))
    (fun z ↦ (e j z).isOpenMap.isOpen_range) fun z _ ↦ Set.mem_iUnion.2 ⟨z, hz j z⟩
  choose t ht using hfin
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (Σ j : Fin m, t j)
  let q (k : Fin n) := eqv.symm k
  let T (k : Fin n) : Scheme.{u} := W (q k).1 (q k).2.1
  let τ (k : Fin n) : T k ⟶ X := e (q k).1 (q k).2.1 ≫ i (q k).1
  let iso (k : Fin n) := (hφ (q k).1 (q k).2.1).some
  have hsurj (x : X) : ∃ k t', τ k t' = x := by
    have key₂ (p : Σ j : Fin m, t j) (hp : x ∈ Set.range (e p.1 p.2.1 ≫ i p.1)) : ∃ k t', τ k t' = x := by
      obtain ⟨k, rfl⟩ := eqv.symm.surjective p
      obtain ⟨t', ht'⟩ := hp
      exact ⟨k, t', ht'⟩
    obtain ⟨j, z, rfl⟩ : ∃ j z, i j z = x := by
      have h₁ : x ∈ ⋃ j, Set.range (i j) := hcov ▸ Set.mem_univ x
      obtain ⟨j, z, hz⟩ := Set.mem_iUnion.1 h₁
      exact ⟨j, z, hz⟩
    obtain ⟨z₀, hz₀, w, hw⟩ : ∃ z₀ ∈ t j, z ∈ Set.range (e j z₀) := by
      have h₁ := ht j (Set.mem_univ z)
      rw [Set.mem_iUnion₂] at h₁
      obtain ⟨z₀, hz₀, hw'⟩ := h₁
      exact ⟨z₀, hz₀, hw'⟩
    exact key₂ ⟨j, ⟨z₀, hz₀⟩⟩ ⟨w, (Scheme.Hom.comp_apply _ _ _).trans (congrArg (i j) hw)⟩
  refine ⟨n, T, τ, fun k ↦ inferInstance, fun k ↦ hW _ _, fun k ↦ E (q k).1 (q k).2.1, fun k ↦ hE _ _,
    Pi.lift fun k ↦ (etaleAdjunction (τ k)).unit.app A ≫ (etalePushforward (τ k)).map (iso k).hom, ⟨fun {Q} a b hab ↦ ?_⟩⟩
  have h₁ (k : Fin n) : a ≫ (etaleAdjunction (τ k)).unit.app A = b ≫ (etaleAdjunction (τ k)).unit.app A := by
    have h₂ := congrArg (· ≫ Pi.π _ k) hab
    simp only [Category.assoc, Pi.lift_π] at h₂
    rw [← cancel_mono ((etalePushforward (τ k)).map (iso k).hom)]
    simpa only [Category.assoc] using h₂
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
  obtain ⟨V, rfl⟩ : ∃ V' : X.Etale, V = op V' := ⟨V.unop, rfl⟩
  exact eq_of_forall_unit_eq τ hsurj fun k ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (h₁ k)) (op V)) z

end Embedding

section Main

/-- A mono `φ : F ⟶ G` is the equalizer of `G ⇉ H`, where the two maps are the two maps to the pushout `G ⊔_F G`, followed by a mono to `H`. -/
noncomputable def isLimit_fork_pushout {X : Scheme.{u}} {F G H : Sheaf X.smallEtaleTopology (Type u)} (φ : F ⟶ G) [Mono φ] (ψ : pushout φ φ ⟶ H)
    [Mono ψ] (w : φ ≫ pushout.inl φ φ ≫ ψ = φ ≫ pushout.inr φ φ ≫ ψ) : IsLimit (Fork.ofι φ w) := by
  have hreg : IsRegularMonoCategory (Sheaf X.smallEtaleTopology (Type u)) :=
    isRegularMonoCategory_sheaf_free.{u, u + 1, u, u + 1} X.smallEtaleTopology (D := Type u)
  let r := Classical.choice (IsRegularMonoCategory.regularMonoOfMono φ).regularMono
  refine Fork.IsLimit.mk' _ fun s ↦ ?_
  have h₁ : s.ι ≫ pushout.inl φ φ = s.ι ≫ pushout.inr φ φ := by
    rw [← cancel_mono ψ, Category.assoc, Category.assoc]
    exact s.condition
  have h₂ : s.ι ≫ r.left = s.ι ≫ r.right := by
    have h₃ := congrArg (· ≫ pushout.desc r.left r.right r.w) h₁
    simp only [Category.assoc, pushout.inl_desc, pushout.inr_desc] at h₃
    exact h₃
  obtain ⟨t, ht⟩ := Fork.IsLimit.lift' r.isLimit s.ι h₂
  exact ⟨t, ht, fun {x} hx ↦ (cancel_mono φ).1 (hx.trans ht.symm)⟩

/-- In an irreducible scheme, a nonempty open subset contains the generic point. -/
lemma genericPoint_mem_opens {S : Scheme.{u}} [IrreducibleSpace S] (V : S.Opens) (hV : (V : Set S).Nonempty) : genericPoint S ∈ V :=
  ((genericPoint_spec S).mem_open_set_iff V.isOpen).2 ⟨hV.some, trivial, hV.some_mem⟩

end Main

end SGA.SGA1.ExposeXIII
