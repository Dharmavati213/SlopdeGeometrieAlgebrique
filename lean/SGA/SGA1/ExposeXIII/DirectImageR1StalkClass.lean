/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RigidTorsorFibre
import SGA.SGA1.ExposeXIII.TorsorMonodromy

/-!
# SGA 1, Exposé XIII, 4.5.2: the fibre of `R¹f_* F` at a geometric point

Let `f : X ⟶ S`, and `s` a geometric point of `S`, with fibre `X_s`. Let `P` be a torsor on `X ×_S U`, with `U` étale over `S`, and `k` a point of `U` over `s`.

* `exists_map_class_eq_of_iso`: if two torsors have isomorphic inverse images on `X_s`, then their classes in `R¹f_* F` agree near `s`.
* `nonempty_iso_of_map_class_eq`: if their classes agree near `s`, then their inverse images on `X_s` are isomorphic.
* `exists_isMonodromyAt_of_inverse`: the homomorphism `π₁(X_s) → C` of the inverse image on `X_s` of a torsor under a finite constant group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup locConstConstantGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Class

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)} (hA : IsDirectImageR1 f F A c)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S} {Xs : Scheme.{u}} {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω)} (w : m ≫ f = fs ≫ s)
  {Fs : Xs.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFs : Presieve.IsSheaf Xs.smallEtaleTopology (Fs ⋙ forget GrpCat))
  {Φ : SectionMap m (F ⋙ forget GrpCat) (Fs ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  {U U' : S.Etale} {P : R1Torsor f F U} {P' : R1Torsor f F U'} {k : Spec (.of Ω) ⟶ U.left} {hk : k ≫ U.hom = s}
  {k' : Spec (.of Ω) ⟶ U'.left} {hk' : k' ≫ U'.hom = s} {Q Q' : Torsor Xs.smallEtaleTopology Fs}
  (hQ : IsInverseTorsor Φ (fibreToOver w k hk) (fibreToOver_proj w k hk) P Q)
  (hQ' : IsInverseTorsor Φ (fibreToOver w k' hk') (fibreToOver_proj w k' hk') P' Q')

include hF hA hFs HΦ hΦ hQ hQ'

/-- If two torsors have isomorphic inverse images on the geometric fibre, then their classes in `R¹f_* F` agree near the point. -/
theorem exists_map_class_eq_of_iso (hXs : IsPullback m fs f s) (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF) (i : Q ≅ Q') :
    ∃ (W : S.Etale) (a : W ⟶ U) (a' : W ⟶ U') (t : Spec (.of Ω) ⟶ W.left), t ≫ a.left = k ∧ t ≫ a'.left = k' ∧
      A.obj.map a.op (c U P) = A.obj.map a'.op (c U' P') := by
  let W₀ := Scheme.Etale.fibreProd U U'
  let b : W₀ ⟶ U := Scheme.Etale.fibreFst U U'
  let b' : W₀ ⟶ U' := Scheme.Etale.fibreSnd U U'
  let t₀ : Spec (.of Ω) ⟶ W₀.left := pullback.lift k k' (hk.trans hk'.symm)
  have ht₀ : t₀ ≫ b.left = k := pullback.lift_fst _ _ _
  have ht₀' : t₀ ≫ b'.left = k' := pullback.lift_snd _ _ _
  have hb : b.left ≫ U.hom = W₀.hom := MorphismProperty.Over.w b
  have ht₀s : t₀ ≫ W₀.hom = s := by rw [← hb, reassoc_of% ht₀, hk]
  obtain ⟨R, hR⟩ := exists_isRestriction hF b P
  obtain ⟨R', hR'⟩ := exists_isRestriction hF b' P'
  have h₁ := hR.desc hF hFs HΦ hΦ hQ (fibreToOver_proj w t₀ ht₀s) (fibreToOver_overMap w k hk b t₀ ht₀s ht₀)
  have h₂ := hR'.desc hF hFs HΦ hΦ hQ' (fibreToOver_proj w t₀ ht₀s) (fibreToOver_overMap w k' hk' b' t₀ ht₀s ht₀')
  obtain ⟨V, d, ⟨v, hv⟩, hd⟩ := hA.exists_map_eq (hF := hF) (isLocallyIsoOverAt_of_isInverseTorsor (hF := hF) hcp s t₀ ht₀s hXs hFs HΦ hΦ
    (fibreToOver_base w t₀ ht₀s) h₁ (h₂.of_iso (Iso.refl _) i.symm))
  obtain ⟨t, ht, -⟩ := exists_lift_geometric d t₀ v hv
  refine ⟨V, d ≫ b, d ≫ b', t, ?_, ?_, ?_⟩
  · change t ≫ d.left ≫ b.left = k
    rw [reassoc_of% ht, ht₀]
  · change t ≫ d.left ≫ b'.left = k'
    rw [reassoc_of% ht, ht₀']
  · rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hA.map_eq b P R hR, hA.map_eq b' P' R' hR', hd]

/-- If the classes of two torsors agree near the point, then their inverse images on the geometric fibre are isomorphic. -/
theorem nonempty_iso_of_map_class_eq {W : S.Etale} (a : W ⟶ U) (a' : W ⟶ U') (t : Spec (.of Ω) ⟶ W.left) (ht : t ≫ a.left = k)
    (ht' : t ≫ a'.left = k') (h : A.obj.map a.op (c U P) = A.obj.map a'.op (c U' P')) : Nonempty (Q ≅ Q') := by
  have ha : a.left ≫ U.hom = W.hom := MorphismProperty.Over.w a
  have hts : t ≫ W.hom = s := by rw [← ha, reassoc_of% ht, hk]
  obtain ⟨R, hR⟩ := exists_isRestriction hF a P
  obtain ⟨R', hR'⟩ := exists_isRestriction hF a' P'
  have h₁ := hR.desc hF hFs HΦ hΦ hQ (fibreToOver_proj w t hts) (fibreToOver_overMap w k hk a t hts ht)
  have h₂ := hR'.desc hF hFs HΦ hΦ hQ' (fibreToOver_proj w t hts) (fibreToOver_overMap w k' hk' a' t hts ht')
  rw [hA.map_eq a P R hR, hA.map_eq a' P' R' hR'] at h
  obtain ⟨V₀, v, _, ⟨y, hy⟩, ⟨φ⟩⟩ := hA.eq_local W R R' h (t (closedPoint Ω))
  obtain ⟨t₁, ht₁, -⟩ := exists_lift_geometric (etaleOverHom W v) t y hy
  have ht₁s : t₁ ≫ (etaleOver W v).hom = s := by
    change t₁ ≫ v ≫ W.hom = s
    rw [show t₁ ≫ v ≫ W.hom = (t₁ ≫ v) ≫ W.hom from (Category.assoc _ _ _).symm]
    exact (congrArg (· ≫ W.hom) ht₁).trans hts
  obtain ⟨T, hT⟩ := exists_isRestriction hF (etaleOverHom W v) R
  obtain ⟨T', hT'⟩ := exists_isRestriction hF (etaleOverHom W v) R'
  obtain ⟨i⟩ := hT.nonempty_iso_of_etaleRestrictTorsor hT' φ
  have h₃ := hT.desc hF hFs HΦ hΦ h₁ (fibreToOver_proj w t₁ ht₁s) (fibreToOver_overMap w t hts (etaleOverHom W v) t₁ ht₁s ht₁)
  have h₄ := hT'.desc hF hFs HΦ hΦ h₂ (fibreToOver_proj w t₁ ht₁s) (fibreToOver_overMap w t hts (etaleOverHom W v) t₁ ht₁s ht₁)
  exact (h₃.of_iso i (Iso.refl _)).nonempty_iso HΦ hΦ h₄

end Class

section Monodromy

variable {X S : Scheme.{u}} {f : X ⟶ S} {C : Type u} [Group C] {Ω : Type u} [Field Ω] [IsSepClosed Ω] {Xs : Scheme.{u}} {m : Xs ⟶ X}
  {S₁ : S.Etale} [IsFinite S₁.hom] {P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)}

/-- The inverse image of a finite étale scheme is finite. -/
instance isFinite_etalePullback_obj {T T' : Scheme.{u}} (n : T' ⟶ T) (E : T.Etale) [IsFinite E.hom] : IsFinite ((Scheme.Etale.pullback n).obj E).hom :=
  inferInstanceAs (IsFinite (pullback.snd E.hom n))

/-- The fibre of `E` over a fibre: the map from the inverse image of `E` on `X_s` to the inverse image of the covering `E ⟶ X`. -/
noncomputable def fibreTotalMap (E : (overEtale f S₁).Etale) [IsFinite E.hom] (n : Xs ⟶ overEtale f S₁) (hn : n ≫ overProj f S₁ = m) :
    coveringBase ((Scheme.Etale.pullback n).obj E) ⟶ (ExposeV.FEt.pullback m).obj (coveringTotal E) :=
  MorphismProperty.Over.homMk (pullback.lift (pullback.fst E.hom n) (pullback.snd E.hom n) (by
    change pullback.fst E.hom n ≫ E.hom ≫ overProj f S₁ = _
    rw [pullback.condition_assoc, hn])) (pullback.lift_snd _ _ _) trivial

omit [IsSepClosed Ω] in
/-- The point of the fibre of the inverse image, for a point of `E`. -/
lemma exists_fibreTotal_point {E : (overEtale f S₁).Etale} [IsFinite E.hom] (n : Xs ⟶ overEtale f S₁) (hn : n ≫ overProj f S₁ = m)
    (a : Spec (.of Ω) ⟶ Xs) (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)) (hz : ExposeV.FEt.fiberPoint Ω z ≫ E.hom = a ≫ n) :
    ∃ e : (ExposeV.FEt.fiber Ω a).obj (coveringBase ((Scheme.Etale.pullback n).obj E)),
      fiberEquiv (ExposeV.FEt.pullback m) (fiberPullbackIso m a) (coveringTotal E) ((ExposeV.FEt.fiber Ω a).map (fibreTotalMap E n hn) e) = z := by
  obtain ⟨e, he⟩ := exists_fiberPoint_eq (E := coveringBase ((Scheme.Etale.pullback n).obj E)) (pullback.lift (ExposeV.FEt.fiberPoint Ω z) a hz)
    (pullback.lift_snd _ _ _)
  refine ⟨e, ExposeV.FEt.fiber_ext_point Ω ?_⟩
  refine (ExposeV.FEt.fiberPoint_pullbackFiberIso Ω m a (coveringTotal E) _).trans ?_
  rw [ExposeV.FEt.fiberPoint_map, he]
  have h₁ : (fibreTotalMap E n hn).left ≫ pullback.fst (coveringTotal E).hom m = pullback.fst E.hom n := pullback.lift_fst _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  exact pullback.lift_fst _ _ _

omit [IsSepClosed Ω] in
/-- The map of fibres is injective. -/
lemma fibreTotalMap_injective {E : (overEtale f S₁).Etale} [IsFinite E.hom] (n : Xs ⟶ overEtale f S₁) (hn : n ≫ overProj f S₁ = m)
    (a : Spec (.of Ω) ⟶ Xs) : Function.Injective ((ExposeV.FEt.fiber Ω a).map (fibreTotalMap E n hn)) := by
  intro e e' h
  refine ExposeV.FEt.fiber_ext_point Ω ?_
  have h₅ := congrArg (ExposeV.FEt.fiberPoint Ω) h
  rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map] at h₅
  refine pullback.hom_ext ?_ ?_
  · have h₆ := congrArg (· ≫ pullback.fst (coveringTotal E).hom m) h₅
    have h₇ : (fibreTotalMap E n hn).left ≫ pullback.fst (coveringTotal E).hom m = pullback.fst E.hom n := pullback.lift_fst _ _ _
    refine Eq.trans ?_ (h₆.trans ?_)
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₇)).symm
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₇)
  · exact (ExposeV.FEt.fiberPoint_comp Ω e).trans (ExposeV.FEt.fiberPoint_comp Ω e').symm

/-- The action on the inverse image. -/
noncomputable def fibreAct {E : (overEtale f S₁).Etale} (n : Xs ⟶ overEtale f S₁) (ρ : C → (E ⟶ E)) (c : C) :
    (Scheme.Etale.pullback n).obj E ⟶ (Scheme.Etale.pullback n).obj E := (Scheme.Etale.pullback n).map (ρ c)

omit [IsSepClosed Ω] in
/-- The homomorphism of a point, on the inverse image. -/
lemma isMonodromyAt_fibreAct {E : (overEtale f S₁).Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} (n : Xs ⟶ overEtale f S₁) (hn : n ≫ overProj f S₁ = m)
    (a : Spec (.of Ω) ⟶ Xs) {z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)} {Θ : FundamentalGroup a →* C}
    (hΘ : IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) z Θ)
    (e :      (ExposeV.FEt.fiber Ω a).obj (coveringBase ((Scheme.Etale.pullback n).obj E)))
    (he : fiberEquiv (ExposeV.FEt.pullback m) (fiberPullbackIso m a) (coveringTotal E) ((ExposeV.FEt.fiber Ω a).map (fibreTotalMap E n hn) e) = z) :
    IsMonodromyAt (fun c ↦ coveringHom (fibreAct n ρ c)) (MonoidHom.id _) e Θ := by
  intro y
  refine fibreTotalMap_injective n hn a ((fiberEquiv (ExposeV.FEt.pullback m) (fiberPullbackIso m a) (coveringTotal E)).injective ?_)
  have hcomm (c : C) : coveringHom (fibreAct n ρ c) ≫ fibreTotalMap E n hn =
      fibreTotalMap E n hn ≫ (ExposeV.FEt.pullback m).map (coveringTotalAct (ρ c)) := by
    refine MorphismProperty.Over.Hom.ext ?_
    apply pullback.hom_ext
    · have h₁ : (fibreAct n ρ c).left ≫ pullback.fst E.hom n = pullback.fst E.hom n ≫ (ρ c).left := pullback.lift_fst _ _ _
      have h₂ : (fibreTotalMap E n hn).left ≫ pullback.fst (coveringTotal E).hom m = pullback.fst E.hom n := pullback.lift_fst _ _ _
      have h₃ : ((ExposeV.FEt.pullback m).map (coveringTotalAct (f := f) (ρ c))).left ≫ pullback.fst (coveringTotal E).hom m =
          pullback.fst (coveringTotal E).hom m ≫ (ρ c).left := pullback.lift_fst _ _ _
      change ((fibreAct n ρ c).left ≫ (fibreTotalMap E n hn).left) ≫ pullback.fst (coveringTotal E).hom m =
        ((fibreTotalMap E n hn).left ≫ ((ExposeV.FEt.pullback m).map (coveringTotalAct (f := f) (ρ c))).left) ≫ pullback.fst (coveringTotal E).hom m
      rw [Category.assoc, Category.assoc, h₂, h₃, h₁, reassoc_of% h₂]
    · exact (MorphismProperty.Over.w (coveringHom (fibreAct n ρ c) ≫ fibreTotalMap E n hn)).trans
        (MorphismProperty.Over.w (fibreTotalMap E n hn ≫ (ExposeV.FEt.pullback m).map (coveringTotalAct (f := f) (ρ c)))).symm
  have h₁ : fiberEquiv (ExposeV.FEt.pullback m) (fiberPullbackIso m a) (coveringTotal E)
      ((ExposeV.FEt.fiber Ω a).map (fibreTotalMap E n hn) (y • e)) = FundamentalGroup.map m a y • z := by
    rw [← mulAction_naturality, fiberEquiv_smul, he]
    rfl
  have h₂ : fiberEquiv (ExposeV.FEt.pullback m) (fiberPullbackIso m a) (coveringTotal E)
      ((ExposeV.FEt.fiber Ω a).map (fibreTotalMap E n hn) ((ExposeV.FEt.fiber Ω a).map (coveringHom (fibreAct n ρ (Θ y)⁻¹)) e)) =
      (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalAct (ρ (Θ y)⁻¹)) z := by
    rw [← FintypeCat.comp_apply, ← Functor.map_comp, hcomm, Functor.map_comp, FintypeCat.comp_apply, fiberEquiv_naturality, he]
  exact h₁.trans ((hΘ y).trans h₂.symm)

omit [IsFinite S₁.hom] in
/-- The map to a model of the inverse image of a torsor. -/
lemma exists_hom_of_inverse (N : TorsorModel P) {Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)} (M : TorsorModel Q)
    (n : Xs ⟶ overEtale f S₁) (hn : n ≫ overProj f S₁ = m) (hQ : IsInverseTorsor (F := locConstGroup X C) (lcMap C m) n hn P Q) :
    ∃ θ : (Scheme.Etale.pullback n).obj N.E ⟶ M.E, ∀ c, fibreAct n N.ρ c ≫ θ = θ ≫ M.ρ c := by
  obtain ⟨Ψ, hΨ⟩ := hQ
  let E' := (Scheme.Etale.pullback n).obj N.E
  let x₁ := N.ε N.E (𝟙 N.E)
  let θ : E' ⟶ M.E := (M.ε E').symm (Ψ.app (W := N.E) (V := E') (pullback.fst N.E.hom n) pullback.condition x₁)
  have hθ : M.ε E' θ = Ψ.app (W := N.E) (V := E') (pullback.fst N.E.hom n) pullback.condition x₁ := Equiv.apply_symm_apply _ _
  have hcomm (c : C) : fibreAct n N.ρ c ≫ θ = θ ≫ M.ρ c := by
    refine (M.ε E').injective ?_
    have h₁ : (fibreAct n N.ρ c).left ≫ pullback.fst N.E.hom n = pullback.fst N.E.hom n ≫ (N.ρ c).left := pullback.lift_fst _ _ _
    have h₂ : (fibreAct n N.ρ c).left ≫ pullback.snd N.E.hom n = pullback.snd N.E.hom n := MorphismProperty.Over.w (fibreAct n N.ρ c)
    have h₃ : (pullback.fst N.E.hom n ≫ (N.ρ c).left) ≫ N.E.hom = pullback.snd N.E.hom n ≫ n := by
      have h₄ : (N.ρ c).left ≫ N.E.hom = N.E.hom := MorphismProperty.Over.w (N.ρ c)
      rw [Category.assoc, h₄, pullback.condition]
    have h₄ : P.obj.map (N.ρ c).op x₁ = (locConstConstantGroup (overEtale f S₁) C).γ N.E c • x₁ := by
      rw [← N.ε_rho, N.map_ε, Category.comp_id, Category.id_comp]
    have h₅ : Q.obj.map (fibreAct n N.ρ c).op (M.ε E' θ) = Ψ.app (W := N.E) (V := E') (pullback.fst N.E.hom n ≫ (N.ρ c).left) h₃ x₁ := by
      rw [hθ]
      exact Ψ.map_app _ _ (fibreAct n N.ρ c) _ h₃ h₁ x₁
    have h₆ : Ψ.app (W := N.E) (V := E') (pullback.fst N.E.hom n) pullback.condition (P.obj.map (N.ρ c).op x₁) =
        Ψ.app (W := N.E) (V := E') (pullback.fst N.E.hom n ≫ (N.ρ c).left) h₃ x₁ := Ψ.app_map _ _ (N.ρ c) _ h₃ rfl x₁
    rw [M.ε_rho, ← M.map_ε, h₅, ← h₆, h₄, hθ]
    exact hΨ _ _ _ _
  exact ⟨θ, hcomm⟩

omit [IsSepClosed Ω] in
/-- The homomorphism of a point of the inverse image of `E`. -/
lemma exists_isMonodromyAt_fibreAct {E : (overEtale f S₁).Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} (n : Xs ⟶ overEtale f S₁)
    (hn : n ≫ overProj f S₁ = m) (a : Spec (.of Ω) ⟶ Xs) (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E))
    (hz : ExposeV.FEt.fiberPoint Ω z ≫ E.hom = a ≫ n) {Θ : FundamentalGroup a →* C}
    (hΘ : IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) z Θ) :
    ∃ e : (ExposeV.FEt.fiber Ω a).obj (coveringBase ((Scheme.Etale.pullback n).obj E)),
      IsMonodromyAt (fun c ↦ coveringHom (fibreAct n ρ c)) (MonoidHom.id _) e Θ := by
  obtain ⟨e, he⟩ := exists_fibreTotal_point n hn a z hz
  exact ⟨e, isMonodromyAt_fibreAct n hn a hΘ e he⟩

omit [IsSepClosed Ω] in
/-- The image of a point under a map of models. -/
lemma exists_isMonodromyAt_map {E E' : Xs.Etale} [IsFinite E.hom] [IsFinite E'.hom] {ρ : C → (E ⟶ E)} {ρ' : C → (E' ⟶ E')} (θ : E ⟶ E')
    (hθ : ∀ c, ρ c ≫ θ = θ ≫ ρ' c) (a : Spec (.of Ω) ⟶ Xs) {Θ : FundamentalGroup a →* C} (e : (ExposeV.FEt.fiber Ω a).obj (coveringBase E))
    (he : IsMonodromyAt (fun c ↦ coveringHom (ρ c)) (MonoidHom.id _) e Θ) :
    ∃ e' : (ExposeV.FEt.fiber Ω a).obj (coveringBase E'), IsMonodromyAt (fun c ↦ coveringHom (ρ' c)) (MonoidHom.id _) e' Θ :=
  ⟨_, he.map (coveringHom θ) fun c ↦ congrArg coveringHom (hθ c)⟩

/-- The homomorphism `π₁(X_s) → C` of the inverse image on `X_s` of a torsor: it can be computed at a point of the covering which represents the torsor. -/
theorem exists_isMonodromyAt_of_inverse (N : TorsorModel P) {Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)} (M : TorsorModel Q)
    (n : Xs ⟶ overEtale f S₁) (hn : n ≫ overProj f S₁ = m) (hQ : IsInverseTorsor (F := locConstGroup X C) (lcMap C m) n hn P Q) (a : Spec (.of Ω) ⟶ Xs)
    (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal N.E)) (hz : ExposeV.FEt.fiberPoint Ω z ≫ N.E.hom = a ≫ n) {Θ : FundamentalGroup a →* C}
    (hΘ : IsMonodromyAt (fun c ↦ coveringTotalAct (N.ρ c)) (FundamentalGroup.map m a) z Θ) :
    ∃ e₀ : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E), IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id _) e₀ Θ := by
  obtain ⟨θ, hθ⟩ := exists_hom_of_inverse N M n hn hQ
  obtain ⟨e, he⟩ := exists_isMonodromyAt_fibreAct n hn a z hz hΘ
  exact exists_isMonodromyAt_map θ hθ a e he

end Monodromy

end SGA.SGA1.ExposeXIII
