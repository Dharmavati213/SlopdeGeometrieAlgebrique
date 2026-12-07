/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesTwist

/-!
# The twist functors `M ↦ M ⊗ 𝓛^{⊗n}` on a locally ringed space

For a line cocycle `𝓛` on a locally ringed space `X` (`SGA.Foundations.Analytic.ModulesTwist`),
twisting by `𝓛^{⊗n}` is a functor `twistFunctor 𝓛 n : X.Modules ⥤ X.Modules`, with
`(M ⊗ 𝓛^{⊗a}) ⊗ 𝓛^{⊗b} ≅ M ⊗ 𝓛^{⊗(a+b)}` (`twistTwistIso`) and `M ⊗ 𝓛^{⊗0} ≅ M`
(`twistZeroIso`), naturally in `M`; hence it is an autoequivalence of `X.Modules`
(`twistEquivalence`), additive and exact. On stalks it is the identity: for `x ∈ Uₖ`, the
`k`-th trivialization gives `(M ⊗ 𝓛^{⊗n})ₓ ≃ Mₓ`, `𝒪_{X,x}`-linearly and naturally in `M`
(`twistStalkLinearEquiv`).

This is the locally ringed space version of `Scheme.LineBundle.twistFunctor`
(`SGA.Foundations.Cohomology.Twist`). References: EGA 0_I 5.4; Hartshorne II.5.
-/

set_option backward.isDefEq.respectTransparency false

attribute [-simp] PresheafOfModules.presheaf_obj_coe

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

namespace TwistAux

variable {X : LocallyRingedSpace.{u}} {M N : X.Modules}

lemma mapPresheaf_app_map (φ : M ⟶ N) {U V : Opens X.carrier} (i : U ⟶ V)
    (m : M.presheaf.obj (op V)) :
    (Modules.mapPresheaf φ).app (op U) (M.presheaf.map i.op m) =
      N.presheaf.map i.op ((Modules.mapPresheaf φ).app (op V) m) :=
  PresheafOfModules.naturality_apply φ.val i.op m

lemma mapPresheaf_app_smul (φ : M ⟶ N) (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (m : M.presheaf.obj (op U)) :
    (Modules.mapPresheaf φ).app (op U) (r • m) = r • (Modules.mapPresheaf φ).app (op U) m :=
  (φ.val.app (op U)).hom.map_smul r m

lemma hom_ext {f g : M ⟶ N}
    (h : ∀ (U : Opens X.carrier) (m : M.presheaf.obj (op U)),
      (Modules.mapPresheaf f).app (op U) m = (Modules.mapPresheaf g).app (op U) m) : f = g :=
  Modules.hom_ext (PresheafOfModules.hom_ext fun U ↦ by
    ext m
    exact h U.unop m)

lemma modules_germ_smul (M : X.Modules) (x : X) (U : Opens X.carrier) (hx : x ∈ U)
    (r : X.presheaf.obj (op U)) (m : M.presheaf.obj (op U)) :
    M.presheaf.germ U x hx (r • m) = X.presheaf.germ U x hx r • M.presheaf.germ U x hx m :=
  Modules.germ_smul M x U hx r m

lemma modules_stalkMap_germ (f : M ⟶ N) (x : X) (U : Opens X.carrier) (hx : x ∈ U)
    (m : M.presheaf.obj (op U)) :
    Modules.stalkMap f x (M.presheaf.germ U x hx m) =
      N.presheaf.germ U x hx ((Modules.mapPresheaf f).app (op U) m) :=
  Modules.stalkMap_germ f x U hx m

lemma exists_germ_eq_of_mem (F : TopCat.Presheaf AddCommGrpCat.{u} X.carrier) {x : X}
    {U : Opens X.carrier} (hx : x ∈ U) (ξ : F.stalk x) :
    ∃ (V : Opens X.carrier) (_ : V ≤ U) (hxV : x ∈ V) (s : F.obj (op V)),
      F.germ V x hxV s = ξ := by
  obtain ⟨V, hVU, hxV, s, hs⟩ := F.exists_le_germ_eq ξ hx
  exact ⟨V, hVU, hxV, s, hs⟩

end TwistAux

open TwistAux

namespace LineCocycle

variable {X : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) (n : ℤ)

/-! ### Functoriality -/

section Functoriality

variable {M N : X.Modules} (φ : M ⟶ N)

/-- A morphism of modules acts componentwise on sections of the twists. -/
noncomputable def twistMapAddHom (V : Opens X.carrier) :
    𝓛.twistAddSubgroup n M V →+ 𝓛.twistAddSubgroup n N V where
  toFun s := ⟨fun i ↦ (Modules.mapPresheaf φ).app _ (s.1 i), fun i j ↦ by
    have h := congrArg ((Modules.mapPresheaf φ).app _) (s.2 i j)
    rw [mapPresheaf_app_smul, mapPresheaf_app_map, mapPresheaf_app_map] at h
    exact h⟩
  map_zero' := by ext; simp
  map_add' s t := by ext; simp

lemma twistMapAddHom_apply (V : Opens X.carrier) (s : 𝓛.twistAddSubgroup n M V) (i : 𝓛.ι) :
    (𝓛.twistMapAddHom n φ V s).1 i = (Modules.mapPresheaf φ).app _ (s.1 i) :=
  rfl

/-- The morphism of twists `M ⊗ 𝓛^{⊗n} ⟶ N ⊗ 𝓛^{⊗n}` induced by `φ : M ⟶ N`. -/
noncomputable def twistMap : 𝓛.twist M n ⟶ 𝓛.twist N n :=
  ⟨_root_.PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (𝓛.twistMapAddHom n φ V.unop)
      naturality V V' f := by
        ext s
        exact Subtype.ext (funext fun i ↦ mapPresheaf_app_map φ _ _) }
    fun V r s ↦ Subtype.ext (funext fun i ↦ mapPresheaf_app_smul φ _ _ _)⟩

lemma twistMap_app_apply (V : Opens X.carrier) (s : (𝓛.twist M n).presheaf.obj (op V))
    (i : 𝓛.ι) :
    ((Modules.mapPresheaf (𝓛.twistMap n φ)).app (op V) s : 𝓛.twistAddSubgroup n N V).1 i =
      (Modules.mapPresheaf φ).app _ ((s : 𝓛.twistAddSubgroup n M V).1 i) :=
  rfl

variable (M) in
lemma twistMap_id : 𝓛.twistMap n (𝟙 M) = 𝟙 _ :=
  TwistAux.hom_ext fun _ _ ↦ rfl

lemma twistMap_comp {K : X.Modules} (ψ : N ⟶ K) :
    𝓛.twistMap n (φ ≫ ψ) = 𝓛.twistMap n φ ≫ 𝓛.twistMap n ψ :=
  TwistAux.hom_ext fun _ _ ↦ rfl

/-- Twisting by `𝓛^{⊗n}`, as a functor on `𝒪_X`-modules (EGA 0_I 5.4; Hartshorne II.5). This is
the locally ringed space version of `Scheme.LineBundle.twistFunctor`. -/
@[simps]
noncomputable def twistFunctor : X.Modules ⥤ X.Modules where
  obj M := 𝓛.twist M n
  map φ := 𝓛.twistMap n φ
  map_id M := 𝓛.twistMap_id n M
  map_comp φ ψ := 𝓛.twistMap_comp n φ ψ

lemma twistMap_add (φ ψ : M ⟶ N) :
    𝓛.twistMap n (φ + ψ) = 𝓛.twistMap n φ + 𝓛.twistMap n ψ :=
  TwistAux.hom_ext fun _ _ ↦ rfl

instance : (𝓛.twistFunctor n).Additive where
  map_add {_ _ φ ψ} := 𝓛.twistMap_add n φ ψ

end Functoriality

/-! ### Composition of twists -/

section Composition

variable (M : X.Modules) {N : X.Modules}

/-- The comparison `(M ⊗ 𝓛^{⊗a}) ⊗ 𝓛^{⊗b} → M ⊗ 𝓛^{⊗(a+b)}` on sections: the `i`-th component
is the `i`-th trivialization of the `i`-th component. -/
noncomputable def twistTwistHom (a b : ℤ) (V : Opens X.carrier) :
    𝓛.twistAddSubgroup b (𝓛.twist M a) V →ₗ[X.presheaf.obj (op V)]
      𝓛.twistAddSubgroup (a + b) M V where
  toFun s := ⟨fun i ↦ 𝓛.twistToModule i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)
      (s.1 i : 𝓛.twistAddSubgroup a M (V ⊓ 𝓛.U i)), fun i j ↦ by
    set W := V ⊓ (𝓛.U i ⊓ 𝓛.U j)
    have hWi : W ≤ V ⊓ 𝓛.U i := le_inf inf_le_left (inf_le_right.trans inf_le_left)
    have hWj : W ≤ V ⊓ 𝓛.U j := le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have hs : 𝓛.twistResHom a M hWi (s.1 i) =
        X.presheaf.map (homOfLE (inf_le_right : W ≤ 𝓛.U i ⊓ 𝓛.U j)).op (𝓛.trans b i j) •
          𝓛.twistResHom a M hWj (s.1 j) := s.2 i j
    have e1 := 𝓛.twistToModule_twistResHom i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i) hWi (s.1 i)
    have e2 := 𝓛.twistToModule_twistResHom j (inf_le_right : V ⊓ 𝓛.U j ≤ 𝓛.U j) hWj (s.1 j)
    rw [← e1, ← e2, hs, LinearMap.map_smul,
      𝓛.twistToModule_eq_smul (𝓛.twistResHom a M hWj (s.1 j)) (hWi.trans inf_le_right)
        (hWj.trans inf_le_right), smul_smul, trans_add, map_mul, mul_comm]⟩
  map_add' s t := by
    ext i
    exact map_add (𝓛.twistToModule i _) _ _
  map_smul' r s := by
    ext i
    exact (𝓛.twistToModule i _).map_smul _ _

lemma twistTwistHom_apply (a b : ℤ) (V : Opens X.carrier)
    (s : 𝓛.twistAddSubgroup b (𝓛.twist M a) V) (i : 𝓛.ι) :
    (𝓛.twistTwistHom M a b V s).1 i =
      𝓛.twistToModule i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)
        (s.1 i : 𝓛.twistAddSubgroup a M (V ⊓ 𝓛.U i)) :=
  rfl

/-- The inverse comparison `M ⊗ 𝓛^{⊗(a+b)} → (M ⊗ 𝓛^{⊗a}) ⊗ 𝓛^{⊗b}`. -/
noncomputable def twistTwistInv (a b : ℤ) (V : Opens X.carrier) :
    𝓛.twistAddSubgroup (a + b) M V →ₗ[X.presheaf.obj (op V)]
      𝓛.twistAddSubgroup b (𝓛.twist M a) V where
  toFun t := ⟨fun i ↦ 𝓛.twistOfModule a i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i) (t.1 i),
    fun i j ↦ by
      set W := V ⊓ (𝓛.U i ⊓ 𝓛.U j)
      have hWi : W ≤ V ⊓ 𝓛.U i := le_inf inf_le_left (inf_le_right.trans inf_le_left)
      have hWj : W ≤ V ⊓ 𝓛.U j := le_inf inf_le_left (inf_le_right.trans inf_le_right)
      change 𝓛.twistResHom a M hWi (𝓛.twistOfModule a i inf_le_right (t.1 i)) =
        X.presheaf.map (homOfLE (inf_le_right : W ≤ 𝓛.U i ⊓ 𝓛.U j)).op (𝓛.trans b i j) •
          𝓛.twistResHom a M hWj (𝓛.twistOfModule a j inf_le_right (t.1 j))
      apply (𝓛.twistEquiv (M := M) (n := a) i (hWi.trans inf_le_right)).injective
      change 𝓛.twistToModule i (hWi.trans inf_le_right) _ =
        𝓛.twistToModule i (hWi.trans inf_le_right) _
      have e1 : 𝓛.twistToModule i (hWi.trans inf_le_right)
          (𝓛.twistResHom a M hWi (𝓛.twistOfModule a i inf_le_right (t.1 i))) =
          M.presheaf.map (homOfLE hWi).op (t.1 i) := by
        rw [𝓛.twistToModule_twistResHom i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i),
          𝓛.twistToModule_twistOfModule]
      have e2 : 𝓛.twistToModule i (hWi.trans inf_le_right)
          (𝓛.twistResHom a M hWj (𝓛.twistOfModule a j inf_le_right (t.1 j))) =
          X.presheaf.map (homOfLE (inf_le_right : W ≤ 𝓛.U i ⊓ 𝓛.U j)).op (𝓛.trans a i j) •
            M.presheaf.map (homOfLE hWj).op (t.1 j) := by
        rw [𝓛.twistToModule_eq_smul _ (hWi.trans inf_le_right) (hWj.trans inf_le_right),
          𝓛.twistToModule_twistResHom j (inf_le_right : V ⊓ 𝓛.U j ≤ 𝓛.U j),
          𝓛.twistToModule_twistOfModule]
      rw [LinearMap.map_smul, e1, e2, smul_smul, ← map_mul, mul_comm, ← trans_add]
      exact t.2 i j⟩
  map_add' s t := Subtype.ext (funext fun i ↦ map_add (𝓛.twistOfModule a i _) _ _)
  map_smul' r s := Subtype.ext (funext fun i ↦ (𝓛.twistOfModule a i _).map_smul _ _)

variable {M}

lemma twistTwistHom_inv (a b : ℤ) (V : Opens X.carrier) (t : 𝓛.twistAddSubgroup (a + b) M V) :
    𝓛.twistTwistHom M a b V (𝓛.twistTwistInv M a b V t) = t :=
  Subtype.ext (funext fun i ↦ 𝓛.twistToModule_twistOfModule i _ (t.1 i))

lemma twistTwistInv_hom (a b : ℤ) (V : Opens X.carrier)
    (s : 𝓛.twistAddSubgroup b (𝓛.twist M a) V) :
    𝓛.twistTwistInv M a b V (𝓛.twistTwistHom M a b V s) = s :=
  Subtype.ext (funext fun i ↦ 𝓛.twistOfModule_twistToModule i _
    (s.1 i : 𝓛.twistAddSubgroup a M (V ⊓ 𝓛.U i)))

variable (M) in
/-- `(M ⊗ 𝓛^{⊗a}) ⊗ 𝓛^{⊗b} ≅ M ⊗ 𝓛^{⊗(a+b)}` on sections over `V`. -/
noncomputable def twistTwistLinearEquiv (a b : ℤ) (V : Opens X.carrier) :
    𝓛.twistAddSubgroup b (𝓛.twist M a) V ≃ₗ[X.presheaf.obj (op V)]
      𝓛.twistAddSubgroup (a + b) M V :=
  LinearEquiv.ofLinearMap (𝓛.twistTwistHom M a b V) (𝓛.twistTwistInv M a b V)
    (LinearMap.ext fun t ↦ 𝓛.twistTwistHom_inv a b V t)
    (LinearMap.ext fun s ↦ 𝓛.twistTwistInv_hom a b V s)

lemma twistTwistHom_twistResHom (a b : ℤ) {V V' : Opens X.carrier} (h : V' ≤ V)
    (s : 𝓛.twistAddSubgroup b (𝓛.twist M a) V) :
    𝓛.twistTwistHom M a b V' (𝓛.twistResHom b (𝓛.twist M a) h s) =
      𝓛.twistResHom (a + b) M h (𝓛.twistTwistHom M a b V s) :=
  Subtype.ext (funext fun i ↦ 𝓛.twistToModule_twistResHom i (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)
    (inf_le_inf_right _ h) (s.1 i : 𝓛.twistAddSubgroup a M (V ⊓ 𝓛.U i)))

variable (M) in
/-- `(M ⊗ 𝓛^{⊗a}) ⊗ 𝓛^{⊗b} ≅ M ⊗ 𝓛^{⊗(a+b)}` (EGA 0_I 5.4.4). -/
noncomputable def twistTwistIso (a b : ℤ) : 𝓛.twist (𝓛.twist M a) b ≅ 𝓛.twist M (a + b) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    _root_.PresheafOfModules.isoMk
      (fun V ↦ (𝓛.twistTwistLinearEquiv M a b V.unop).toModuleIso)
      (fun V V' f ↦ by
        ext s
        exact 𝓛.twistTwistHom_twistResHom a b f.unop.le s)

lemma twistTwistIso_hom_app (a b : ℤ) (V : Opens X.carrier)
    (s : (𝓛.twist (𝓛.twist M a) b).presheaf.obj (op V)) :
    (Modules.mapPresheaf (𝓛.twistTwistIso M a b).hom).app (op V) s =
      𝓛.twistTwistHom M a b V s :=
  rfl

lemma twistTwistIso_naturality (φ : M ⟶ N) (a b : ℤ) :
    𝓛.twistMap b (𝓛.twistMap a φ) ≫ (𝓛.twistTwistIso N a b).hom =
      (𝓛.twistTwistIso M a b).hom ≫ 𝓛.twistMap (a + b) φ := by
  refine TwistAux.hom_ext fun V s ↦ Subtype.ext (funext fun i ↦ ?_)
  change N.presheaf.map _ ((Modules.mapPresheaf φ).app _
      (((s : 𝓛.twistAddSubgroup b (𝓛.twist M a) V).1 i :
        𝓛.twistAddSubgroup a M (V ⊓ 𝓛.U i)).1 i)) =
    (Modules.mapPresheaf φ).app _ (M.presheaf.map _
      (((s : 𝓛.twistAddSubgroup b (𝓛.twist M a) V).1 i :
        𝓛.twistAddSubgroup a M (V ⊓ 𝓛.U i)).1 i))
  rw [mapPresheaf_app_map]

/-- Twisting twice is twisting by the sum. -/
noncomputable def twistFunctorCompIso (a b : ℤ) :
    𝓛.twistFunctor a ⋙ 𝓛.twistFunctor b ≅ 𝓛.twistFunctor (a + b) :=
  NatIso.ofComponents (fun M ↦ 𝓛.twistTwistIso M a b)
    fun φ ↦ 𝓛.twistTwistIso_naturality φ a b

end Composition

/-! ### The zeroth twist -/

section Zero

variable (M : X.Modules) {N : X.Modules}

/-- The comparison `M → M ⊗ 𝓛^{⊗0}`: restriction to the members of the cover. -/
noncomputable def twistZeroHom (V : Opens X.carrier) :
    M.presheaf.obj (op V) →ₗ[X.presheaf.obj (op V)] 𝓛.twistAddSubgroup 0 M V where
  toFun m := ⟨fun i ↦ M.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op m, fun i j ↦ by
    rw [trans_zero, map_one, one_smul, TopCat.Presheaf.map_map_apply,
      TopCat.Presheaf.map_map_apply]⟩
  map_add' m m' := by ext i; simp
  map_smul' r m := by ext i; simp [twist_smul_apply]

lemma twistZeroHom_bijective (V : Opens X.carrier) :
    Function.Bijective (𝓛.twistZeroHom M V) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier := ⟨M.presheaf, M.isSheaf⟩
  have hcover : V ≤ ⨆ i, V ⊓ 𝓛.U i := by rw [← inf_iSup_eq, 𝓛.iSup_eq_top, inf_top_eq]
  refine ⟨fun m m' h ↦ ?_, fun s ↦ ?_⟩
  · refine TopCat.Sheaf.eq_of_locally_eq' F (fun i ↦ V ⊓ 𝓛.U i) V
      (fun i ↦ homOfLE inf_le_left) hcover m m' fun i ↦ ?_
    exact congrArg (fun (t : 𝓛.twistAddSubgroup 0 M V) ↦ t.1 i) h
  · have hcompat : TopCat.Presheaf.IsCompatible F.1 (fun i ↦ V ⊓ 𝓛.U i) (fun i ↦ s.1 i) := by
      intro i j
      have hW : (V ⊓ 𝓛.U i) ⊓ (V ⊓ 𝓛.U j) = V ⊓ (𝓛.U i ⊓ 𝓛.U j) :=
        le_antisymm (le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
          (le_inf (inf_le_inf_left _ inf_le_left) (inf_le_inf_left _ inf_le_right))
      apply modules_map_injective_of_eq M hW.symm
      change M.presheaf.map (homOfLE hW.symm.le).op (M.presheaf.map (homOfLE (inf_le_left :
          (V ⊓ 𝓛.U i) ⊓ (V ⊓ 𝓛.U j) ≤ V ⊓ 𝓛.U i)).op (s.1 i)) =
        M.presheaf.map (homOfLE hW.symm.le).op (M.presheaf.map (homOfLE (inf_le_right :
          (V ⊓ 𝓛.U i) ⊓ (V ⊓ 𝓛.U j) ≤ V ⊓ 𝓛.U j)).op (s.1 j))
      rw [TopCat.Presheaf.map_map_apply, TopCat.Presheaf.map_map_apply]
      have := s.2 i j
      rw [trans_zero, map_one, one_smul] at this
      exact this
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' F (fun i ↦ V ⊓ 𝓛.U i) V
      (fun i ↦ homOfLE inf_le_left) hcover (fun i ↦ s.1 i) hcompat
    exact ⟨t, Subtype.ext (funext fun i ↦ ht i)⟩

/-- `M ≅ M ⊗ 𝓛^{⊗0}`, by restriction to the members of the cover. -/
noncomputable def twistZeroIsoInv : M ≅ 𝓛.twist M 0 :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    _root_.PresheafOfModules.isoMk
      (fun V ↦ (LinearEquiv.ofBijective (𝓛.twistZeroHom M V.unop)
        (𝓛.twistZeroHom_bijective M V.unop)).toModuleIso)
      (fun V V' f ↦ by
        ext m
        exact Subtype.ext (funext fun i ↦ (TopCat.Presheaf.map_map_apply _ _ _ _).trans
          (TopCat.Presheaf.map_map_apply _ _ _ _).symm))

/-- `M ⊗ 𝓛^{⊗0} ≅ M`. -/
noncomputable def twistZeroIso : 𝓛.twist M 0 ≅ M :=
  (𝓛.twistZeroIsoInv M).symm

lemma twistZeroIso_inv_app (V : Opens X.carrier) (m : M.presheaf.obj (op V)) :
    (Modules.mapPresheaf (𝓛.twistZeroIso M).inv).app (op V) m = 𝓛.twistZeroHom M V m :=
  rfl

variable {M}

lemma twistZeroIso_inv_naturality (φ : M ⟶ N) :
    φ ≫ (𝓛.twistZeroIso N).inv = (𝓛.twistZeroIso M).inv ≫ 𝓛.twistMap 0 φ :=
  TwistAux.hom_ext fun _ m ↦
    Subtype.ext (funext fun _ ↦ (mapPresheaf_app_map φ _ m).symm)

lemma twistZeroIso_naturality (φ : M ⟶ N) :
    𝓛.twistMap 0 φ ≫ (𝓛.twistZeroIso N).hom = (𝓛.twistZeroIso M).hom ≫ φ := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← twistZeroIso_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Twisting by `𝓛^{⊗0}` is isomorphic to the identity. -/
noncomputable def twistFunctorZeroIso : 𝓛.twistFunctor 0 ≅ 𝟭 X.Modules :=
  NatIso.ofComponents (fun M ↦ 𝓛.twistZeroIso M) fun φ ↦ 𝓛.twistZeroIso_naturality φ

end Zero

/-! ### Twisting is an autoequivalence -/

section Equivalence

/-- Twisting by `𝓛^{⊗n}` is an autoequivalence of `X.Modules`, with inverse the twist by
`𝓛^{⊗(-n)}`. -/
noncomputable def twistEquivalence : X.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (𝓛.twistFunctor n) (𝓛.twistFunctor (-n))
    ((𝓛.twistFunctorZeroIso).symm ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫
      (𝓛.twistFunctorCompIso n (-n)).symm)
    (𝓛.twistFunctorCompIso (-n) n ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫
      𝓛.twistFunctorZeroIso)

@[simp]
lemma twistEquivalence_functor : (𝓛.twistEquivalence n).functor = 𝓛.twistFunctor n :=
  rfl

@[simp]
lemma twistEquivalence_inverse : (𝓛.twistEquivalence n).inverse = 𝓛.twistFunctor (-n) :=
  rfl

instance : (𝓛.twistFunctor n).IsEquivalence :=
  (𝓛.twistEquivalence n).isEquivalence_functor

instance : PreservesFiniteLimits (𝓛.twistFunctor n) := inferInstance

instance : PreservesFiniteColimits (𝓛.twistFunctor n) := inferInstance

instance : (𝓛.twistFunctor n).PreservesEpimorphisms := inferInstance

instance : (𝓛.twistFunctor n).PreservesMonomorphisms := inferInstance

end Equivalence

/-! ### Stalks -/

section Stalk

variable {M N : X.Modules} {x : X} {k : 𝓛.ι}

lemma twistResHom_twistOfModule {V V' : Opens X.carrier} (hV : V ≤ 𝓛.U k) (h : V' ≤ V)
    (t : M.presheaf.obj (op V)) :
    𝓛.twistResHom n M h (𝓛.twistOfModule n k hV t) =
      𝓛.twistOfModule n k (h.trans hV) (M.presheaf.map (homOfLE h).op t) := by
  ext i
  simp only [twistResHom_apply, twistOfModule_apply, modules_map_smul, presheaf_map_map,
    TopCat.Presheaf.map_map_apply]

lemma twist_presheaf_map_apply {V V' : Opens X.carrier} (h : V' ≤ V)
    (s : (𝓛.twist M n).presheaf.obj (op V)) :
    (𝓛.twist M n).presheaf.map (homOfLE h).op s = 𝓛.twistResHom n M h s :=
  rfl

variable (M) in
/-- The cocone inducing `(M ⊗ 𝓛^{⊗n})ₓ → Mₓ` for `x ∈ Uₖ`: the germ of the `k`-th component. -/
noncomputable def twistStalkCocone (hx : x ∈ 𝓛.U k) :
    Cocone ((OpenNhds.inclusion x).op ⋙ (𝓛.twist M n).presheaf) where
  pt := M.presheaf.stalk x
  ι :=
    { app W := AddCommGrpCat.ofHom
        { toFun s := M.presheaf.germ (W.unop.1 ⊓ 𝓛.U k) x (Opens.mem_inf.mpr ⟨W.unop.2, hx⟩)
            ((s : 𝓛.twistAddSubgroup n M W.unop.1).1 k)
          map_zero' := map_zero _
          map_add' s t := map_add _ _ _ }
      naturality W W' f := by
        ext s
        exact M.presheaf.germ_res_apply _ x _ _ }

variable (M) in
/-- The cocone inducing `Mₓ → (M ⊗ 𝓛^{⊗n})ₓ` for `x ∈ Uₖ`: the germ of the section with
`k`-th component the given one. -/
noncomputable def twistStalkInvCocone (hx : x ∈ 𝓛.U k) :
    Cocone ((OpenNhds.inclusion x).op ⋙ M.presheaf) where
  pt := (𝓛.twist M n).presheaf.stalk x
  ι :=
    { app W := AddCommGrpCat.ofHom
        { toFun m := (𝓛.twist M n).presheaf.germ (W.unop.1 ⊓ 𝓛.U k) x
            (Opens.mem_inf.mpr ⟨W.unop.2, hx⟩)
            (𝓛.twistOfModule n k inf_le_right (M.presheaf.map (homOfLE inf_le_left).op m))
          map_zero' := by
            rw [map_zero, map_zero]
            exact map_zero _
          map_add' m m' := by
            rw [map_add, map_add]
            exact map_add _ _ _ }
      naturality W W' f := by
        ext m
        change (𝓛.twist M n).presheaf.germ _ x _ _ = (𝓛.twist M n).presheaf.germ _ x _ _
        rw [← (𝓛.twist M n).presheaf.germ_res_apply (homOfLE (inf_le_inf_right (𝓛.U k)
          f.unop.le)) x (Opens.mem_inf.mpr ⟨W'.unop.2, hx⟩)]
        rw [twist_presheaf_map_apply, twistResHom_twistOfModule]
        congr 2
        exact Modules.presheaf_map_map M _ _ _ _ m }

variable (M) in
/-- `(M ⊗ 𝓛^{⊗n})ₓ → Mₓ` for `x ∈ Uₖ`, as an additive map. -/
noncomputable def twistStalkToAddHom (hx : x ∈ 𝓛.U k) :
    (𝓛.twist M n).presheaf.stalk x →+ M.presheaf.stalk x :=
  (colimit.desc _ (𝓛.twistStalkCocone n M hx)).hom

variable (M) in
/-- `Mₓ → (M ⊗ 𝓛^{⊗n})ₓ` for `x ∈ Uₖ`, as an additive map. -/
noncomputable def twistStalkInvAddHom (hx : x ∈ 𝓛.U k) :
    M.presheaf.stalk x →+ (𝓛.twist M n).presheaf.stalk x :=
  (colimit.desc _ (𝓛.twistStalkInvCocone n M hx)).hom

lemma twistStalkToAddHom_germ (hx : x ∈ 𝓛.U k) (V : Opens X.carrier) (hxV : x ∈ V)
    (s : (𝓛.twist M n).presheaf.obj (op V)) :
    𝓛.twistStalkToAddHom n M hx ((𝓛.twist M n).presheaf.germ V x hxV s) =
      M.presheaf.germ (V ⊓ 𝓛.U k) x (Opens.mem_inf.mpr ⟨hxV, hx⟩)
        ((s : 𝓛.twistAddSubgroup n M V).1 k) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (𝓛.twistStalkCocone n M hx) (op ⟨V, hxV⟩)) s

lemma twistStalkInvAddHom_germ (hx : x ∈ 𝓛.U k) (V : Opens X.carrier) (hxV : x ∈ V)
    (m : M.presheaf.obj (op V)) :
    𝓛.twistStalkInvAddHom n M hx (M.presheaf.germ V x hxV m) =
      (𝓛.twist M n).presheaf.germ (V ⊓ 𝓛.U k) x (Opens.mem_inf.mpr ⟨hxV, hx⟩)
        (𝓛.twistOfModule n k inf_le_right (M.presheaf.map (homOfLE inf_le_left).op m)) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (𝓛.twistStalkInvCocone n M hx) (op ⟨V, hxV⟩)) m

/-- On `V ⊆ Uₖ`, the stalk map `(M ⊗ 𝓛^{⊗n})ₓ → Mₓ` is the germ of the `k`-th trivialization. -/
lemma twistStalkToAddHom_germ_of_le (hx : x ∈ 𝓛.U k) {V : Opens X.carrier} (hV : V ≤ 𝓛.U k)
    (hxV : x ∈ V) (s : 𝓛.twistAddSubgroup n M V) :
    𝓛.twistStalkToAddHom n M hx ((𝓛.twist M n).presheaf.germ V x hxV s) =
      M.presheaf.germ V x hxV (𝓛.twistToModule k hV s) := by
  rw [twistStalkToAddHom_germ, twistToModule_apply, TopCat.Presheaf.germ_res_apply]

/-- On `V ⊆ Uₖ`, the stalk map `Mₓ → (M ⊗ 𝓛^{⊗n})ₓ` is the germ of `twistOfModule`. -/
lemma twistStalkInvAddHom_germ_of_le (hx : x ∈ 𝓛.U k) {V : Opens X.carrier} (hV : V ≤ 𝓛.U k)
    (hxV : x ∈ V) (m : M.presheaf.obj (op V)) :
    𝓛.twistStalkInvAddHom n M hx (M.presheaf.germ V x hxV m) =
      (𝓛.twist M n).presheaf.germ V x hxV (𝓛.twistOfModule n k hV m) := by
  rw [twistStalkInvAddHom_germ,
    ← (𝓛.twist M n).presheaf.germ_res_apply (homOfLE (inf_le_left : V ⊓ 𝓛.U k ≤ V)) x
      (Opens.mem_inf.mpr ⟨hxV, hx⟩)]
  rw [twist_presheaf_map_apply, twistResHom_twistOfModule]

lemma twistStalkInvAddHom_toAddHom (hx : x ∈ 𝓛.U k) (ξ : (𝓛.twist M n).presheaf.stalk x) :
    𝓛.twistStalkInvAddHom n M hx (𝓛.twistStalkToAddHom n M hx ξ) = ξ := by
  obtain ⟨V, hV, hxV, s, rfl⟩ := exists_germ_eq_of_mem _ hx ξ
  rw [𝓛.twistStalkToAddHom_germ_of_le n hx hV hxV s, twistStalkInvAddHom_germ_of_le _ _ hx hV,
    twistOfModule_twistToModule]

lemma twistStalkToAddHom_invAddHom (hx : x ∈ 𝓛.U k) (ξ : M.presheaf.stalk x) :
    𝓛.twistStalkToAddHom n M hx (𝓛.twistStalkInvAddHom n M hx ξ) = ξ := by
  obtain ⟨V, hV, hxV, m, rfl⟩ := exists_germ_eq_of_mem _ hx ξ
  rw [𝓛.twistStalkInvAddHom_germ_of_le n hx hV hxV m, twistStalkToAddHom_germ_of_le _ _ hx hV,
    twistToModule_twistOfModule]

lemma twistStalkToAddHom_smul (hx : x ∈ 𝓛.U k) (r : X.presheaf.stalk x)
    (ξ : (𝓛.twist M n).presheaf.stalk x) :
    𝓛.twistStalkToAddHom n M hx (r • ξ) = r • 𝓛.twistStalkToAddHom n M hx ξ := by
  obtain ⟨U, hxU, r, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hV, hxV, s, rfl⟩ := exists_germ_eq_of_mem _ (Opens.mem_inf.mpr ⟨hxU, hx⟩) ξ
  rw [← X.presheaf.germ_res_apply (homOfLE (hV.trans inf_le_left)) x hxV r,
    ← modules_germ_smul, twistStalkToAddHom_germ_of_le _ _ hx (hV.trans inf_le_right),
    twistStalkToAddHom_germ_of_le _ _ hx (hV.trans inf_le_right), LinearMap.map_smul,
    modules_germ_smul]

/-- For `x ∈ Uₖ`, the `k`-th trivialization identifies the stalk of `M ⊗ 𝓛^{⊗n}` at `x` with the
stalk of `M`, `𝒪_{X,x}`-linearly: the germ of a section goes to the germ of its `k`-th
component (EGA 0_I 5.4.1). -/
noncomputable def twistStalkLinearEquiv (k : 𝓛.ι) (hx : x ∈ 𝓛.U k) (M : X.Modules) (n : ℤ) :
    (Modules.stalkFunctor x).obj (𝓛.twist M n) ≃ₗ[X.presheaf.stalk x]
      (Modules.stalkFunctor x).obj M where
  toFun := 𝓛.twistStalkToAddHom n M hx
  invFun := 𝓛.twistStalkInvAddHom n M hx
  map_add' := map_add _
  map_smul' := 𝓛.twistStalkToAddHom_smul n hx
  left_inv := 𝓛.twistStalkInvAddHom_toAddHom n hx
  right_inv := 𝓛.twistStalkToAddHom_invAddHom n hx

lemma twistStalkLinearEquiv_germ (hx : x ∈ 𝓛.U k) (V : Opens X.carrier) (hxV : x ∈ V)
    (s : (𝓛.twist M n).presheaf.obj (op V)) :
    𝓛.twistStalkLinearEquiv k hx M n ((𝓛.twist M n).presheaf.germ V x hxV s) =
      M.presheaf.germ (V ⊓ 𝓛.U k) x (Opens.mem_inf.mpr ⟨hxV, hx⟩)
        ((s : 𝓛.twistAddSubgroup n M V).1 k) :=
  𝓛.twistStalkToAddHom_germ n hx V hxV s

lemma twistStalkLinearEquiv_germ_of_le (hx : x ∈ 𝓛.U k) {V : Opens X.carrier}
    (hV : V ≤ 𝓛.U k) (hxV : x ∈ V) (s : 𝓛.twistAddSubgroup n M V) :
    𝓛.twistStalkLinearEquiv k hx M n ((𝓛.twist M n).presheaf.germ V x hxV s) =
      M.presheaf.germ V x hxV (𝓛.twistToModule k hV s) :=
  𝓛.twistStalkToAddHom_germ_of_le n hx hV hxV s

lemma twistStalkLinearEquiv_symm_germ_of_le (hx : x ∈ 𝓛.U k) {V : Opens X.carrier}
    (hV : V ≤ 𝓛.U k) (hxV : x ∈ V) (m : M.presheaf.obj (op V)) :
    (𝓛.twistStalkLinearEquiv k hx M n).symm (M.presheaf.germ V x hxV m) =
      (𝓛.twist M n).presheaf.germ V x hxV (𝓛.twistOfModule n k hV m) :=
  𝓛.twistStalkInvAddHom_germ_of_le n hx hV hxV m

/-- The stalk identification `(M ⊗ 𝓛^{⊗n})ₓ ≃ Mₓ` is natural in `M`. -/
lemma twistStalkLinearEquiv_naturality (hx : x ∈ 𝓛.U k) (f : M ⟶ N)
    (ξ : (Modules.stalkFunctor x).obj (𝓛.twist M n)) :
    𝓛.twistStalkLinearEquiv k hx N n (Modules.stalkMap (𝓛.twistMap n f) x ξ) =
      Modules.stalkMap f x (𝓛.twistStalkLinearEquiv k hx M n ξ) := by
  obtain ⟨V, hV, hxV, s, rfl⟩ := exists_germ_eq_of_mem _ hx ξ
  rw [modules_stalkMap_germ, twistStalkLinearEquiv_germ_of_le _ _ hx hV,
    twistStalkLinearEquiv_germ_of_le _ _ hx hV, modules_stalkMap_germ]
  change N.presheaf.germ V x hxV (N.presheaf.map _ ((Modules.mapPresheaf f).app _ _)) =
    N.presheaf.germ V x hxV ((Modules.mapPresheaf f).app _ (M.presheaf.map _ _))
  rw [mapPresheaf_app_map]

/-- The stalk identification as an isomorphism in `ModuleCat 𝒪_{X,x}`. -/
noncomputable def twistStalkIso (hx : x ∈ 𝓛.U k) (M : X.Modules) :
    (Modules.stalkFunctor x).obj ((𝓛.twistFunctor n).obj M) ≅ (Modules.stalkFunctor x).obj M :=
  (𝓛.twistStalkLinearEquiv k hx M n).toModuleIso

lemma twistStalkIso_naturality (hx : x ∈ 𝓛.U k) (f : M ⟶ N) :
    (Modules.stalkFunctor x).map ((𝓛.twistFunctor n).map f) ≫ (𝓛.twistStalkIso n hx N).hom =
      (𝓛.twistStalkIso n hx M).hom ≫ (Modules.stalkFunctor x).map f := by
  ext ξ
  exact 𝓛.twistStalkLinearEquiv_naturality n hx f ξ

variable (k) in
/-- For `x ∈ Uₖ`, taking stalks at `x` after twisting is taking stalks at `x`. -/
noncomputable def twistFunctorStalkIso (hx : x ∈ 𝓛.U k) :
    𝓛.twistFunctor n ⋙ Modules.stalkFunctor x ≅ Modules.stalkFunctor x :=
  NatIso.ofComponents (fun M ↦ 𝓛.twistStalkIso n hx M) fun f ↦ 𝓛.twistStalkIso_naturality n hx f

end Stalk

end LineCocycle

end AlgebraicGeometry.LocallyRingedSpace
