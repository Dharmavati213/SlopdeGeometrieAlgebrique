/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstantFunctions
import SGA.Foundations.Etale.TorsorClassInverseImage
import SGA.SGA1.ExposeXIII.DirectImageR1
import SGA.SGA1.ExposeXIII.HomotopySequenceExact

/-!
# SGA 1, Exposé XIII, 4.3: torsors with a trivialization along a section

Let `f : X ⟶ S` be a morphism, `o` a section of `f`, and `C` a group.

* `RigidTorsor ho C U`: for `U` étale over `S`, a torsor under the constant group `C` on `X ×_S U`, with a trivialization along the section.
* `RigidTorsor.Hom a A B`: for `a : V ⟶ U`, a map from `A` to `B` along `a`. It makes `B` the restriction of `A`.
* `RigidTorsor.toRestrict`, `RigidTorsor.Hom.comp`, `RigidTorsor.Hom.exists_lift`: restrictions exist, compose, and have a universal property.

If `f` is `0`-acyclic, there is at most one map along `a`: see `RigidTorsor.Hom.app_eq` in `RigidTorsorUnique`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Functions

variable {T T' T'' : Scheme.{u}} (C : Type u) [Group C]

/-- The composition of locally constant functions with a morphism, as a map of sections. -/
noncomputable def lcMap (m : T' ⟶ T) : SectionMap m (locConstGroup T C ⋙ forget GrpCat) (locConstGroup T' C ⋙ forget GrpCat) where
  app {W V} k _ φ := LocallyConstant.comap ⟨k, k.continuous⟩ (show LocallyConstant W.left C from φ)
  map_app {W V V'} k _ a k' _ h φ := by
    subst h
    refine LocallyConstant.ext fun v ↦ ?_
    exact congrArg (show LocallyConstant W.left C from φ) (Scheme.Hom.comp_apply _ _ v).symm
  app_map {W W' V} k _ b k' _ h φ := by
    subst h
    refine LocallyConstant.ext fun v ↦ ?_
    exact congrArg (show LocallyConstant W.left C from φ) (Scheme.Hom.comp_apply _ _ v).symm

lemma isGroupMap_lcMap (m : T' ⟶ T) : SectionMap.IsGroupMap (G := locConstGroup T C) (G' := locConstGroup T' C) (lcMap C m) :=
  fun _ _ _ _ _ _ ↦ rfl

/-- The open part of an étale scheme where a property holds. -/
noncomputable def openEtale (W : T.Etale) (O : W.left.Opens) : T.Etale :=
  haveI : Etale W.hom := W.prop
  Scheme.Etale.mk (O.ι ≫ W.hom)

/-- The inclusion of an open part. -/
noncomputable def openEtaleι (W : T.Etale) (O : W.left.Opens) : openEtale W O ⟶ W := MorphismProperty.Over.homMk O.ι rfl

lemma mem_range_openEtaleι (W : T.Etale) (O : W.left.Opens) {w : W.left} (hw : w ∈ O) : ∃ v, (openEtaleι W O).left v = w :=
  ⟨⟨w, hw⟩, rfl⟩

lemma openEtaleι_mem (W : T.Etale) (O : W.left.Opens) (v : (openEtale W O).left) : (openEtaleι W O).left v ∈ O := by
  have h : (openEtaleι W O).left v ∈ Set.range O.ι := ⟨v, rfl⟩
  rw [Scheme.Opens.range_ι O] at h
  exact h

/-- The locally constant functions on `T'` are the inverse image of those on `T`. -/
lemma isInverseImage_lcMap (m : T' ⟶ T) : (lcMap C m).IsInverseImage where
  exists_local V φ v := by
    let φ' : LocallyConstant V.left C := φ
    let O : V.left.Opens := ⟨φ' ⁻¹' {φ' v}, φ'.isLocallyConstant _⟩
    obtain ⟨v', hv'⟩ := mem_range_openEtaleι V O (w := v) rfl
    refine ⟨openEtale V O, openEtaleι V O, Scheme.Etale.top T, (openEtale V O).hom ≫ m, Category.comp_id _,
      (LocallyConstant.const T (φ' v) : LocallyConstant T C), ⟨v', hv'⟩, LocallyConstant.ext fun w ↦ ?_⟩
    exact openEtaleι_mem V O w
  eq_local W φ ψ V k hk h v := by
    let φ' : LocallyConstant W.left C := φ
    let ψ' : LocallyConstant W.left C := ψ
    have hO : IsOpen {w | φ' w = ψ' w} := by
      have : {w | φ' w = ψ' w} = ⋃ c, φ' ⁻¹' {c} ∩ ψ' ⁻¹' {c} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨ψ' w, h, rfl⟩, fun ⟨c, h₁, h₂⟩ ↦ h₁.trans h₂.symm⟩
      rw [this]
      exact isOpen_iUnion fun c ↦ (φ'.isLocallyConstant _).inter (ψ'.isLocallyConstant _)
    let O : W.left.Opens := ⟨_, hO⟩
    have hv : φ' (k v) = ψ' (k v) := congrArg (fun χ : LocallyConstant V.left C ↦ χ v) h
    obtain ⟨w, hw⟩ := mem_range_openEtaleι W O (w := k v) hv
    exact ⟨openEtale W O, openEtaleι W O, w, hw, LocallyConstant.ext fun w' ↦ openEtaleι_mem W O w'⟩

variable {C}

/-- Two inverse images of a torsor under a constant group are isomorphic, compatibly with the maps from the torsor. -/
theorem exists_iso_of_isEquivariant {m : T' ⟶ T} {P : Torsor T.smallEtaleTopology (locConstGroup T C)}
    {P₁ P₂ : Torsor T'.smallEtaleTopology (locConstGroup T' C)} {Θ₁ : SectionMap m P.obj P₁.obj} {Θ₂ : SectionMap m P.obj P₂.obj}
    (h₁ : SectionMap.IsEquivariant (G := locConstGroup T C) (G' := locConstGroup T' C) (P := P) (P' := P₁) (lcMap C m) Θ₁)
    (h₂ : SectionMap.IsEquivariant (G := locConstGroup T C) (G' := locConstGroup T' C) (P := P) (P' := P₂) (lcMap C m) Θ₂) :
    ∃ i : P₁ ≅ P₂, ∀ {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (x : P.obj.obj (op W)),
      i.hom.hom.app (op V) (Θ₁.app k hk x) = Θ₂.app k hk x := by
  have HΦ := (isInverseImage_lcMap C m).isInverseImageMap_hom (isGroupMap_lcMap C m)
  have H₁ : Scheme.IsInverseImageMap m P.toSheaf.obj P₁.toSheaf.obj Θ₁.family := HΦ.torsor Θ₁.family_naturality fun W g x ↦ h₁ _ _ g x
  have H₂ : Scheme.IsInverseImageMap m P.toSheaf.obj P₂.toSheaf.obj Θ₂.family := HΦ.torsor Θ₂.family_naturality fun W g x ↦ h₂ _ _ g x
  let ψ : P₁.toSheaf ⟶ P₂.toSheaf := inv H₁.toHom ≫ H₂.toHom
  have hψ₀ (W : T.Etale) (x : P.obj.obj (op W)) : ψ.hom.app _ (Θ₁.family W x) = Θ₂.family W x := by
    have e₁ : H₁.toHom ≫ ψ = H₂.toHom := IsIso.hom_inv_id_assoc _ _
    refine (congrArg (ψ.hom.app _) (H₁.toHom_unit W x)).symm.trans ?_
    refine Eq.trans ?_ (H₂.toHom_unit W x)
    exact congrArg (fun a : (Scheme.etalePullback m).obj P.toSheaf ⟶ P₂.toSheaf ↦ a.hom.app _ (Scheme.etaleUnitApp m P.toSheaf W x)) e₁
  have hψ {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (x : P.obj.obj (op W)) :
      ψ.hom.app (op V) (Θ₁.app k hk x) = Θ₂.app k hk x := by
    rw [← Θ₁.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) x,
      ← Θ₂.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) x, ← hψ₀]
    exact NatTrans.naturality_apply ψ.hom _ _
  let j : P₁ ⟶ P₂ :=
    { hom := ψ.hom
      map_smul := by
        rintro ⟨V⟩ g y
        refine Scheme.eq_of_etaleAgreementLocus_eq_univ (F := P₂.toSheaf) fun v ↦ ?_
        obtain ⟨V₁, a₁, W₁, k₁, x, ⟨v₁, hv₁⟩, hx⟩ := H₁.exists_local V y v
        obtain ⟨V₂, a₂, W₂, k₂, hk₂, g₀, ⟨v₂, hv₂⟩, hg⟩ := (isInverseImage_lcMap C m).exists_local V₁
          ((locConstGroup T' C).map a₁.op g) v₁
        have hk₁ : (k₁.left ≫ pullback.fst W₁.hom m) ≫ W₁.hom = V₁.hom ≫ m := by
          have h₁ : k₁.left ≫ pullback.snd W₁.hom m = V₁.hom := MorphismProperty.Over.w k₁
          rw [Category.assoc, pullback.condition, reassoc_of% h₁]
        have hx' : P₁.obj.map a₁.op y = Θ₁.app _ hk₁ x := hx.trans (Θ₁.map_family k₁ _ hk₁ rfl x)
        have hk₁' : (a₂.left ≫ k₁.left ≫ pullback.fst W₁.hom m) ≫ W₁.hom = V₂.hom ≫ m := by
          have h₁ : a₂.left ≫ V₁.hom = V₂.hom := MorphismProperty.Over.w a₂
          rw [Category.assoc, hk₁, reassoc_of% h₁]
        -- a common étale scheme
        let W₃ := Scheme.Etale.fibreProd W₁ W₂
        let k₃ : V₂.left ⟶ W₃.left := pullback.lift (a₂.left ≫ k₁.left ≫ pullback.fst W₁.hom m) k₂ (hk₁'.trans hk₂.symm)
        have hk₃₁ : k₃ ≫ (Scheme.Etale.fibreFst W₁ W₂).left = a₂.left ≫ k₁.left ≫ pullback.fst W₁.hom m := pullback.lift_fst _ _ _
        have hk₃₂ : k₃ ≫ (Scheme.Etale.fibreSnd W₁ W₂).left = k₂ := pullback.lift_snd _ _ _
        have hk₃ : k₃ ≫ W₃.hom = V₂.hom ≫ m := by
          have h₁ : (Scheme.Etale.fibreFst W₁ W₂).left ≫ W₁.hom = W₃.hom := MorphismProperty.Over.w (Scheme.Etale.fibreFst W₁ W₂)
          rw [← h₁, reassoc_of% hk₃₁]
          simpa only [Category.assoc] using hk₁'
        let x₃ := P.obj.map (Scheme.Etale.fibreFst W₁ W₂).op x
        let g₃ := (locConstGroup T C).map (Scheme.Etale.fibreSnd W₁ W₂).op g₀
        have ey : P₁.obj.map (a₂ ≫ a₁).op y = Θ₁.app k₃ hk₃ x₃ := by
          rw [op_comp, Functor.map_comp_apply, hx']
          refine (Θ₁.map_app _ hk₁ a₂ _ hk₁' rfl x).trans ?_
          exact (Θ₁.app_map k₃ hk₃ (Scheme.Etale.fibreFst W₁ W₂) _ hk₁' hk₃₁ x).symm
        have eg : (locConstGroup T' C).map (a₂ ≫ a₁).op g = (lcMap C m).gapp (G := locConstGroup T C) (G' := locConstGroup T' C) k₃ hk₃ g₃ := by
          rw [op_comp, Functor.map_comp_apply]
          refine hg.trans ?_
          exact ((lcMap C m).app_map k₃ hk₃ (Scheme.Etale.fibreSnd W₁ W₂) _ hk₂ hk₃₂ g₀).symm
        refine ⟨V₂, a₂ ≫ a₁, v₂, ?_, ?_⟩
        · have e₁ : P₂.obj.map (a₂ ≫ a₁).op (ψ.hom.app (op V) (g • y)) = ψ.hom.app (op V₂) (P₁.obj.map (a₂ ≫ a₁).op (g • y)) :=
            (NatTrans.naturality_apply ψ.hom (a₂ ≫ a₁).op (g • y)).symm
          have e₂ : P₂.obj.map (a₂ ≫ a₁).op (ψ.hom.app (op V) y) = ψ.hom.app (op V₂) (P₁.obj.map (a₂ ≫ a₁).op y) :=
            (NatTrans.naturality_apply ψ.hom (a₂ ≫ a₁).op y).symm
          have e₃ : P₂.obj.map (a₂ ≫ a₁).op (g • (show P₂.obj.obj (op V) from ψ.hom.app (op V) y)) =
              (locConstGroup T' C).map (a₂ ≫ a₁).op g • P₂.obj.map (a₂ ≫ a₁).op (show P₂.obj.obj (op V) from ψ.hom.app (op V) y) :=
            P₂.map_smul' _ _ _
          refine e₁.trans (Eq.trans ?_ e₃.symm)
          rw [e₂, P₁.map_smul', ey, eg]
          have e₄ := h₁ k₃ hk₃ g₃ x₃
          have e₅ := h₂ k₃ hk₃ g₃ x₃
          refine (congrArg (ψ.hom.app (op V₂)) e₄).symm.trans ((hψ k₃ hk₃ _).trans (e₅.trans ?_))
          exact congrArg _ (hψ k₃ hk₃ x₃).symm
        · exact (Scheme.Hom.comp_apply a₂.left a₁.left v₂).trans ((congrArg _ hv₂).trans hv₁) }
  exact ⟨@asIso _ _ _ _ j (Torsor.isIso j), hψ⟩

end Functions

section Section

variable {X S : Scheme.{u}} (f : X ⟶ S) (o : S ⟶ X) (ho : o ≫ f = 𝟙 S) (C : Type u) [Group C]

instance etale_overMap {U V : S.Etale} (a : V ⟶ U) : Etale (overMap f a) := by
  have h₁ : Etale (overMap f a ≫ overProj f U) := by rw [overMap_proj]; infer_instance
  exact Etale.of_comp _ (overProj f U)

variable {f o}

/-- The section of `X ×_S U ⟶ U` given by a section of `f`. -/
noncomputable def secAt (U : S.Etale) : U.left ⟶ overEtale f U :=
  pullback.lift (𝟙 _) (U.hom ≫ o)
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans ((congrArg (U.hom ≫ ·) ho.symm).trans (Category.assoc _ _ _).symm)))

lemma secAt_base (U : S.Etale) : secAt ho U ≫ overBase f U = 𝟙 _ := pullback.lift_fst _ _ _

lemma secAt_proj (U : S.Etale) : secAt ho U ≫ overProj f U = U.hom ≫ o := pullback.lift_snd _ _ _

lemma secAt_overMap {U V : S.Etale} (a : V ⟶ U) : secAt ho V ≫ overMap f a = a.left ≫ secAt ho U := by
  apply pullback.hom_ext
  · change (secAt ho V ≫ overMap f a) ≫ overBase f U = (a.left ≫ secAt ho U) ≫ overBase f U
    rw [Category.assoc, overMap_base, ← Category.assoc, secAt_base, Category.assoc, secAt_base, Category.id_comp, Category.comp_id]
  · change (secAt ho V ≫ overMap f a) ≫ overProj f U = (a.left ≫ secAt ho U) ≫ overProj f U
    rw [Category.assoc, overMap_proj, secAt_proj, Category.assoc, secAt_proj, ← Category.assoc, MorphismProperty.Over.w a]

/-- A torsor under the constant group `C` on `X ×_S U`, with a trivialization along the section. -/
structure RigidTorsor (U : S.Etale) where
  /-- The torsor. -/
  P : Torsor (overEtale f U).smallEtaleTopology (locConstGroup (overEtale f U) C)
  /-- The trivialization along the section. -/
  τ : SectionMap (secAt ho U) P.obj (locConstGroup U.left C ⋙ forget GrpCat)
  smul {W : (overEtale f U).Etale} {V : U.left.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ secAt ho U)
    (h : (locConstGroup (overEtale f U) C).obj (op W)) (x : P.obj.obj (op W)) :
      τ.app k hk (h • x) = (lcMap C (secAt ho U)).gapp (G := locConstGroup (overEtale f U) C) (G' := locConstGroup U.left C) k hk h * τ.app k hk x

variable {C ho}

/-- A map of rigidified torsors along a map `a : V ⟶ U` of schemes étale over `S`. -/
structure RigidTorsor.Hom {U V : S.Etale} (a : V ⟶ U) (A : RigidTorsor ho C U) (B : RigidTorsor ho C V) where
  /-- The map of torsors. -/
  Θ : SectionMap (overMap f a) A.P.obj B.P.obj
  smul : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) (P := A.P) (P' := B.P)
    (lcMap C (overMap f a)) Θ
  τ {W : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ W.left) (hk : k ≫ W.hom = M.hom ≫ overMap f a) {N : V.left.Etale}
    (l : N.left ⟶ M.left) (hl : l ≫ M.hom = N.hom ≫ secAt ho V)
    (hl' : (l ≫ k) ≫ W.hom = ((Scheme.Etale.map a.left).obj N).hom ≫ secAt ho U) (x : A.P.obj.obj (op W)) :
      B.τ.app l hl (Θ.app k hk x) = A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) hl' x

namespace RigidTorsor

variable {U V W : S.Etale}

lemma secAt_comp (a : V ⟶ U) {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} {k : M.left ⟶ K.left}
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) {N : V.left.Etale} {l : N.left ⟶ M.left} (hl : l ≫ M.hom = N.hom ≫ secAt ho V) :
    (l ≫ k) ≫ K.hom = ((Scheme.Etale.map a.left).obj N).hom ≫ secAt ho U := by
  change (l ≫ k) ≫ K.hom = (N.hom ≫ a.left) ≫ secAt ho U
  rw [Category.assoc, hk, reassoc_of% hl, secAt_overMap, Category.assoc]

/-- The restriction of a rigidified torsor. -/
noncomputable def restrict (A : RigidTorsor ho C U) (a : V ⟶ U) : RigidTorsor ho C V where
  P := etaleRestrictTorsor (overMap f a) A.P
  τ := A.τ.restrict (overMap f a) a.left (secAt ho V) (secAt_overMap ho a)
  smul _ _ _ _ := A.smul _ _ _ _

/-- The map to the restriction of a rigidified torsor. -/
noncomputable def toRestrict (A : RigidTorsor ho C U) (a : V ⟶ U) : Hom a A (A.restrict a) where
  Θ := (SectionMap.id A.P.obj).restrictTarget (overMap f a) (overMap f a) (Category.comp_id _)
  smul _ _ _ _ _ _ := A.P.map_smul' _ _ _
  τ {K M} k hk {N} l hl hl' x :=
    A.τ.app_map (W := K) (W' := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l _
      (MorphismProperty.Over.homMk k hk) (l ≫ k) hl' rfl x

lemma lcMap_comp_gapp {T T' T'' : Scheme.{u}} (m : T' ⟶ T) (m' : T'' ⟶ T') (t : T'' ⟶ T) (ht : m' ≫ m = t) {K : T.Etale} {M : T''.Etale}
    (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ t) (h : (locConstGroup T C).obj (op K)) :
    ((lcMap C m).comp (lcMap C m') t ht).app k hk h = (lcMap C t).app k hk h := by
  refine LocallyConstant.ext fun z ↦ ?_
  have e : pullback.lift k (M.hom ≫ m') (by rw [hk, Category.assoc, ht]) ≫ pullback.fst K.hom m = k := pullback.lift_fst _ _ _
  exact congrArg (show LocallyConstant K.left C from h) ((Scheme.Hom.comp_apply _ _ z).symm.trans congr($e z))

/-- The value of the trivialization does not change if the étale scheme is changed. -/
lemma τ_congr (A : RigidTorsor ho C U) {K : (overEtale f U).Etale} {N N' : U.left.Etale} (b : N' ⟶ N) (l : N.left ⟶ K.left)
    (hl : l ≫ K.hom = N.hom ≫ secAt ho U) (l' : N'.left ⟶ K.left) (hl' : l' ≫ K.hom = N'.hom ≫ secAt ho U) (h : b.left ≫ l = l')
    (x : A.P.obj.obj (op K)) (n : N'.left) :
    (show LocallyConstant N'.left C from A.τ.app l' hl' x) n = (show LocallyConstant N.left C from A.τ.app l hl x) (b.left n) :=
  (congrArg (fun φ : LocallyConstant N'.left C ↦ φ n) (A.τ.map_app l hl b l' hl' h x)).symm

/-- Maps of rigidified torsors compose. -/
noncomputable def Hom.comp {a : V ⟶ U} {b : W ⟶ V} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V} {D : RigidTorsor ho C W} (φ : Hom a A B)
    (ψ : Hom b B D) : Hom (b ≫ a) A D where
  Θ := φ.Θ.comp ψ.Θ (overMap f (b ≫ a)) (overMap_comp f a b)
  smul {K M} k hk h x := by
    refine (φ.smul.comp ψ.smul (overMap f (b ≫ a)) (overMap_comp f a b) k hk h x).trans ?_
    exact congrArg (· • _) (lcMap_comp_gapp (overMap f a) (overMap f b) _ (overMap_comp f a b) k hk h)
  τ {K M} k hk {N} l hl hl' x := by
    let K₁ := (Scheme.Etale.pullback (overMap f a)).obj K
    let k₁ : M.left ⟶ K₁.left := pullback.lift k (M.hom ≫ overMap f b) (by rw [hk, Category.assoc, overMap_comp])
    have hk₁ : k₁ ≫ pullback.fst K.hom (overMap f a) = k := pullback.lift_fst _ _ _
    have hk₂ : k₁ ≫ K₁.hom = M.hom ≫ overMap f b := pullback.lift_snd _ _ _
    have e₁ := ψ.τ k₁ hk₂ l hl (secAt_comp b hk₂ hl) (φ.Θ.family K x)
    have hl₁ := secAt_comp b hk₂ hl
    have e₂ := φ.τ (W := K) (M := K₁) (pullback.fst K.hom (overMap f a)) pullback.condition (N := (Scheme.Etale.map b.left).obj N) (l ≫ k₁) hl₁
      (secAt_comp a (K := K) (M := K₁) pullback.condition hl₁) x
    refine e₁.trans (e₂.trans ?_)
    exact A.τ.map_app (V := (Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N)) (V' := (Scheme.Etale.map (b ≫ a).left).obj N)
      ((l ≫ k₁) ≫ pullback.fst K.hom (overMap f a)) _ (MorphismProperty.Over.homMk (𝟙 _) (by
        refine (Category.id_comp _).trans ?_
        exact Category.assoc _ _ _)) (l ≫ k) hl' (by
        refine (Category.id_comp _).trans ?_
        rw [Category.assoc, hk₁]) x

/-- A map of rigidified torsors along `b ≫ a` factors through a map along `a`. -/
theorem Hom.exists_lift {a : V ⟶ U} {b : W ⟶ V} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V} {D : RigidTorsor ho C W} (φ : Hom a A B)
    (χ : Hom (b ≫ a) A D) : Nonempty (Hom b B D) := by
  let D' := B.restrict b
  let φ' : Hom (b ≫ a) A D' := φ.comp (B.toRestrict b)
  obtain ⟨i, hi⟩ := exists_iso_of_isEquivariant φ'.smul χ.smul
  refine ⟨{ Θ := SectionMap.postcomp (B.toRestrict b).Θ i.hom.hom, smul := (B.toRestrict b).smul.postcomp i.hom, τ := ?_ }⟩
  intro K M k hk N l hl hl' x
  refine LocallyConstant.ext fun (n : N.left) ↦ ?_
  let Ξ : SectionMap (overMap f b) B.P.obj D.P.obj := SectionMap.postcomp (B.toRestrict b).Θ i.hom.hom
  have hΞ : SectionMap.IsEquivariant (G := locConstGroup (overEtale f V) C) (G' := locConstGroup (overEtale f W) C) (P := B.P) (P' := D.P)
    (lcMap C (overMap f b)) Ξ := (B.toRestrict b).smul.postcomp i.hom
  -- near the point, the section comes from `A`
  obtain ⟨K₀, c₀, z₀, ⟨x₀⟩, hz₀⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (A.P.nonemptySieve_mem (Scheme.Etale.top _))
    ((show K.left ⟶ overEtale f U from K.hom ≫ overMap f a) (k (l n)))
  obtain ⟨K', aK, k₀, p', hk₀, -, haK, -⟩ := exists_pullback_etale (m := overMap f a) (Q := K)
    (V := Scheme.Etale.top (overEtale f U)) (show K.left ⟶ overEtale f U from K.hom ≫ overMap f a) (Category.comp_id _) c₀ (k (l n)) z₀ hz₀
  obtain ⟨M', aM, k', q', hk', hkM, haM, -⟩ := exists_pullback_etale k hk aK (l n) p' haK
  obtain ⟨N', aN, l', n', hl'', hlN, haN, -⟩ := exists_pullback_etale l hl aM n q' haM
  let x' := B.P.obj.map aK.op x
  let y := φ.Θ.app k₀ hk₀ x₀
  let g := B.P.diff y x'
  have hg : g • y = x' := B.P.diff_smul y x'
  have hsec := secAt_comp b hk' hl''
  have hsec₀ : ((l' ≫ k') ≫ k₀) ≫ K₀.hom = ((Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N')).hom ≫ secAt ho U :=
    secAt_comp a (K := K₀) (M := K') hk₀ (N := (Scheme.Etale.map b.left).obj N') hsec
  -- the left side
  have hkk : (k' ≫ k₀) ≫ K₀.hom = M'.hom ≫ overMap f (b ≫ a) := by
    rw [Category.assoc, hk₀, ← overMap_comp, reassoc_of% hk']
  have eL : (show LocallyConstant N.left C from D.τ.app l hl (Ξ.app k hk x)) n =
      (show LocallyConstant N'.left C from D.τ.app l' hl'' (Ξ.app k' hk' x')) n' := by
    have hMk : (aM.left ≫ k) ≫ K.hom = M'.hom ≫ overMap f b := by
      rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w aM]
    have hNl : (aN.left ≫ l) ≫ M.hom = N'.hom ≫ secAt ho W := by
      rw [Category.assoc, hl, ← Category.assoc, MorphismProperty.Over.w aN]
    have e₁ : D.P.obj.map aM.op (Ξ.app k hk x) = Ξ.app k' hk' x' :=
      (Ξ.map_app k hk aM _ hMk rfl x).trans (Ξ.app_map k' hk' aK _ hMk hkM x).symm
    have e₂ : D.τ.app l' hl'' (D.P.obj.map aM.op (Ξ.app k hk x)) = D.τ.app (aN.left ≫ l) hNl (Ξ.app k hk x) :=
      D.τ.app_map l' hl'' aM _ hNl hlN _
    rw [← e₁, e₂, D.τ_congr aN l hl _ hNl rfl, haN]
  have eΘ : Ξ.app k' hk' y = χ.Θ.app (k' ≫ k₀) hkk x₀ := by
    have e₁ := hi (k' ≫ k₀) hkk x₀
    refine Eq.trans ?_ e₁
    refine congrArg (i.hom.hom.app (op M')) ?_
    exact (φ.Θ.comp_app (B.toRestrict b).Θ (overMap f (b ≫ a)) (overMap_comp f a b) k₀ hk₀ k' hk' (k' ≫ k₀) hkk rfl x₀).symm
  have eL' : D.τ.app l' hl'' (Ξ.app k' hk' x') =
      (lcMap C (secAt ho W)).gapp (G := locConstGroup (overEtale f W) C) (G' := locConstGroup W.left C) l' hl''
        ((lcMap C (overMap f b)).gapp (G := locConstGroup (overEtale f V) C) (G' := locConstGroup (overEtale f W) C) k' hk' g) *
          D.τ.app l' hl'' (χ.Θ.app (k' ≫ k₀) hkk x₀) := by
    rw [← hg, hΞ k' hk' g y, D.smul, eΘ]
  -- the right side
  have eR : (show LocallyConstant N.left C from B.τ.app (V := (Scheme.Etale.map b.left).obj N) (l ≫ k) hl' x) n =
      (show LocallyConstant N'.left C from B.τ.app (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec x') n' := by
    have hNl : (aN.left ≫ l ≫ k) ≫ K.hom = ((Scheme.Etale.map b.left).obj N').hom ≫ secAt ho V := by
      change (aN.left ≫ l ≫ k) ≫ K.hom = (N'.hom ≫ b.left) ≫ secAt ho V
      rw [← MorphismProperty.Over.w aN, Category.assoc, hl', Category.assoc]
      rfl
    have e₂ : B.τ.app (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec x' =
        B.τ.app (V := (Scheme.Etale.map b.left).obj N') (aN.left ≫ l ≫ k) hNl x :=
      B.τ.app_map (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec aK _ hNl (by
        rw [Category.assoc, hkM, reassoc_of% hlN]) x
    have e₃ := B.τ_congr (N := (Scheme.Etale.map b.left).obj N) (N' := (Scheme.Etale.map b.left).obj N') ((Scheme.Etale.map b.left).map aN)
      (l ≫ k) hl' _ hNl rfl x n'
    refine Eq.trans ?_ (e₃.symm.trans (congrArg (fun φ : LocallyConstant N'.left C ↦ φ n') e₂.symm))
    exact congrArg (show LocallyConstant N.left C from B.τ.app (V := (Scheme.Etale.map b.left).obj N) (l ≫ k) hl' x) haN.symm
  have eR' : B.τ.app (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec x' =
      (lcMap C (secAt ho V)).gapp (G := locConstGroup (overEtale f V) C) (G' := locConstGroup V.left C)
        (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec g * B.τ.app (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec y := by
    rw [← hg, B.smul]
  refine eL.trans (Eq.trans ?_ eR.symm)
  rw [eL', eR']
  have e₁ := χ.τ (k' ≫ k₀) hkk l' hl'' (secAt_comp (b ≫ a) hkk hl'') x₀
  have e₂ := φ.τ k₀ hk₀ (N := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec hsec₀ x₀
  have e₃ : A.τ.app (V := (Scheme.Etale.map (b ≫ a).left).obj N') (l' ≫ k' ≫ k₀) (secAt_comp (b ≫ a) hkk hl'') x₀ =
      A.τ.app (V := (Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N')) ((l' ≫ k') ≫ k₀) hsec₀ x₀ :=
    (A.τ.map_app (V := (Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N')) (V' := (Scheme.Etale.map (b ≫ a).left).obj N')
      ((l' ≫ k') ≫ k₀) hsec₀ (MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.assoc _ _ _))) (l' ≫ k' ≫ k₀)
      (secAt_comp (b ≫ a) hkk hl'') ((Category.id_comp _).trans (Category.assoc _ _ _)) x₀).symm
  have e₄ : D.τ.app l' hl'' (χ.Θ.app (k' ≫ k₀) hkk x₀) = B.τ.app (V := (Scheme.Etale.map b.left).obj N') (l' ≫ k') hsec y :=
    e₁.trans (e₃.trans e₂.symm)
  refine congrArg (fun φ : LocallyConstant N'.left C ↦ φ n') (congrArg₂ (fun u v : LocallyConstant N'.left C ↦ u * v) ?_ e₄)
  exact LocallyConstant.ext fun w ↦ congrArg (show LocallyConstant K'.left C from g) (Scheme.Hom.comp_apply _ _ w).symm

end RigidTorsor

end Section

end SGA.SGA1.ExposeXIII
