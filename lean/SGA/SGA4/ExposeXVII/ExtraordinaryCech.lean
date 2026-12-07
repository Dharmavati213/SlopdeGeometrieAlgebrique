/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.ExtensionByZeroPresheaf
import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# SGA 4, Exposé XVII, 6.2.8–6.2.9: the extraordinary Čech resolution

Let `f : X → Y` be étale and surjective, `X_n` the fibre powers of `X` over `Y`, and `f_n : X_n → Y`. For a sheaf `F`
on `Y`, the sheaves `F_n = f_{n!} f_n^* F` form a left resolution of `F` (`quasiIso_extraordinaryCech`).

The proof: `F_n` is the sheaf associated to `V ↦ ∐ F(V)`, one copy for each sequence of `n + 1` maps `V → X`. If `V`
has a map to `X`, this complex is contractible at `V`. Every `V` is covered by such objects.

Missing: 6.2.9 (ii), the complex of non-degenerate alternating chains.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial AlgebraicTopology Stacks.EtaleCohomology
open AlgebraicGeometry.Scheme.Etale

namespace SGA.SGA4.ExposeXVII

section Simplicial

variable {C : Type*} [Category* C]

/-- Change the target of the augmentation by an isomorphism. -/
def augmentedOfIso (X : SimplicialObject.Augmented C) {Y : C} (e : X.right ≅ Y) :
    SimplicialObject.Augmented C where
  left := X.left
  right := Y
  hom := X.hom ≫ (SimplicialObject.const C).map e.hom

/-- Changing the target by an isomorphism does not change whether the augmentation is a quasi-isomorphism. -/
theorem quasiIso_ε_augmentedOfIso [Abelian C] (X : SimplicialObject.Augmented C) {Y : C} (e : X.right ≅ Y)
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (augmentedOfIso X e)) := by
  let α : X ⟶ augmentedOfIso X e := { left := 𝟙 _, right := e.hom, w := Category.id_comp _ }
  have h1 := AlternatingFaceMapComplex.ε.naturality α
  have h2 : IsIso α.left := inferInstanceAs (IsIso (𝟙 X.left))
  have h3 : IsIso α.right := inferInstanceAs (IsIso e.hom)
  have h4 : IsIso ((SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex C).map α) :=
    inferInstanceAs (IsIso ((alternatingFaceMapComplex C).map α.left))
  have h5 : IsIso ((SimplicialObject.Augmented.point ⋙ ChainComplex.single₀ C).map α) :=
    inferInstanceAs (IsIso ((ChainComplex.single₀ C).map α.right))
  have h6 : QuasiIso ((SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex C).map α ≫
      AlternatingFaceMapComplex.ε.app (augmentedOfIso X e)) := by
    rw [h1]
    infer_instance
  exact quasiIso_of_comp_left ((SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex C).map α) _

end Simplicial

section Covering

variable {Y : Scheme.{u}} {ι : Type u} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y) [∀ i, Etale (f i)]

/-- If the étale maps `f i : X_i → Y` cover `Y`, every étale `Y`-scheme `V` is covered by étale `Y`-schemes that
have a map to some `X_i`, namely the `V ×_Y X_i`. -/
theorem exists_covering_of_family (hf : ⋃ i, Set.range (f i).base = Set.univ) (V : Y.Etale) :
    ∃ R ∈ Y.smallEtaleTopology V, ∀ ⦃V' : Y.Etale⦄ (g : V' ⟶ V), R g →
      Nonempty (Σ i, (etalePresheaf (f i)).obj (op V')) := by
  have hVi : ∀ i, Etale (pullback.fst V.hom (f i)) := fun i => inferInstance
  have hV : Etale V.hom := V.prop
  let W : ι → Y.Etale := fun i => MorphismProperty.Over.mk ⊤ (pullback.fst V.hom (f i) ≫ V.hom)
    (show Etale (pullback.fst V.hom (f i) ≫ V.hom) from inferInstance)
  let g : ∀ i, W i ⟶ V := fun i => MorphismProperty.Over.homMk (pullback.fst V.hom (f i)) rfl
  refine ⟨Sieve.ofArrows _ g, ?_, ?_⟩
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun v => ?_
    have hv : V.hom.base v ∈ ⋃ i, Set.range (f i).base := by rw [hf]; trivial
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hv
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback v x hx.symm
    exact ⟨z, hz⟩
  · intro V' h hh
    obtain ⟨Z, a, b, hb, -⟩ := hh
    obtain ⟨i⟩ := hb
    refine ⟨⟨i, a ≫ MorphismProperty.Over.homMk (pullback.snd V.hom (f i)) ?_⟩⟩
    show pullback.snd V.hom (f i) ≫ (𝟙 _ ≫ f i) = pullback.fst V.hom (f i) ≫ V.hom
    rw [Category.id_comp, pullback.condition]

/-- If `f : X → Y` is étale and surjective, every étale `Y`-scheme `V` is covered by an étale `Y`-scheme that has a
map to `X`, namely `V ×_Y X`. -/
theorem locallyNonempty_etalePresheaf {X : Scheme.{u}} (f : X ⟶ Y) [Etale f] [Surjective f] :
    LocallyNonempty Y.smallEtaleTopology (etalePresheaf f) := by
  intro V
  obtain ⟨R, hR, h⟩ := exists_covering_of_family (ι := PUnit) (fun _ => f) (by
    rw [Set.iUnion_const]
    exact f.surjective.range_eq) V
  exact ⟨R, hR, fun V' g hg => (h g hg).map fun t => t.2⟩

end Covering

variable (Λ : Type r) [Ring Λ] {Y : Scheme.{u}}

/-- A map of presheaves of modules on the étale site becomes an isomorphism of sheaves if and only if it is
locally bijective. -/
theorem wEqualsLocallyBijective_etaleModules (Y : Scheme.{u}) :
    Y.smallEtaleTopology.WEqualsLocallyBijective (ModuleCat.{max (u + 1) r} Λ) := by
  have h : ((equivSmallModel.{max (u + 1) r} Y.Etale).inverse.inducedTopology
    Y.smallEtaleTopology).WEqualsLocallyBijective (ModuleCat.{max (u + 1) r} Λ) := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.transport Y.smallEtaleTopology
    ((equivSmallModel.{max (u + 1) r} Y.Etale).inverse.inducedTopology Y.smallEtaleTopology)
    (equivSmallModel.{max (u + 1) r} Y.Etale).inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

attribute [local instance] wEqualsLocallyBijective_etaleModules

/-- The sheaf associated to a sheaf `F` is `F`. -/
noncomputable def sheafifyIso (F : EtaleModules.{u, r} Λ Y) :
    (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).obj F.obj ≅ F :=
  have : IsIso (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).counit :=
    inferInstance
  asIso ((sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).counit.app F)

/-- For a presheaf of sets `T` on the étale site of `Y` and a sheaf `F` of modules, the simplicial sheaf
associated to `n ↦ (V ↦ ∐_{T(V)^{n + 1}} F(V))`, with its map to `F`. -/
noncomputable def extraordinaryCechOf (T : Y.Etaleᵒᵖ ⥤ Type u) (F : EtaleModules.{u, r} Λ Y) :
    SimplicialObject.Augmented (EtaleModules.{u, r} Λ Y) :=
  augmentedOfIso (((SimplicialObject.Augmented.whiskering _ _).obj
      (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ))).obj (copowerAugmented T F.obj))
    (sheafifyIso Λ F)

/-- If `T` is locally non-empty, this simplicial sheaf is a resolution of `F`. -/
theorem quasiIso_extraordinaryCechOf (T : Y.Etaleᵒᵖ ⥤ Type u)
    (hT : LocallyNonempty Y.smallEtaleTopology T) (F : EtaleModules.{u, r} Λ Y) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (extraordinaryCechOf Λ T F)) :=
  quasiIso_ε_augmentedOfIso _ _ (quasiIso_sheafify_copowerAugmented _ T hT F.obj)

/-! ### The terms of the simplicial sheaf -/

section Terms

variable {T : Y.Etaleᵒᵖ ⥤ Type u} (F : EtaleModules.{u, r} Λ Y)

/-- If the presheaf `V ↦ T(V)^{n + 1}` is represented by an étale map `w : Z → Y`, the `n`-th term of the simplicial
sheaf is `w_! w^* F`. -/
noncomputable def extraordinaryCechOfIso (n : ℕ) {Z : Scheme.{u}} (w : Z ⟶ Y) [Etale w]
    (e : etalePresheaf w ≅ (powersFunctor T).obj (op ⦋n⦌)) :
    (extraordinaryCechOf Λ T F).left.obj (op ⦋n⦌) ≅
      (etaleModuleExtensionByZero.{u, r} Λ w).obj ((etaleModuleRestriction.{u, r} Λ w).obj F) :=
  (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).mapIso
      ((copowerFunctor F.obj).mapIso e.symm) ≪≫ sheafifyEtaleCopowerIso w Λ F

/-- Under this identification, the map from the `n`-th term to `F` is the counit `w_! w^* F → F`. -/
theorem extraordinaryCechOfIso_hom_counit (n : ℕ) {Z : Scheme.{u}} (w : Z ⟶ Y) [Etale w]
    (e : etalePresheaf w ≅ (powersFunctor T).obj (op ⦋n⦌)) :
    (extraordinaryCechOfIso Λ F n w e).hom ≫ (etaleModuleExtensionByZeroAdj.{u, r} Λ w).counit.app F =
      (extraordinaryCechOf Λ T F).hom.app (op ⦋n⦌) := by
  have h1 : (copowerFunctor F.obj).map e.inv ≫ copowerSum (etalePresheaf w) F.obj = copowerSum _ F.obj := by
    refine NatTrans.ext (funext fun V => copower_hom_ext fun t => ?_)
    rw [NatTrans.comp_app, copowerι_app_assoc, copowerι_sum, copowerι_sum]
  have h2 : (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map
      ((copowerFunctor F.obj).map e.inv) ≫ (presheafToSheaf Y.smallEtaleTopology
        (ModuleCat.{max (u + 1) r} Λ)).map (copowerSum (etalePresheaf w) F.obj) =
      (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map (copowerSum _ F.obj) := by
    rw [← Functor.map_comp, h1]
  refine (Category.assoc _ _ _).trans ?_
  rw [sheafifyEtaleCopowerIso_hom_counit]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (sheafificationAdjunction Y.smallEtaleTopology
    (ModuleCat.{max (u + 1) r} Λ)).counit.app F) h2).trans ?_
  exact (congrArg (· ≫ (sheafificationAdjunction Y.smallEtaleTopology
    (ModuleCat.{max (u + 1) r} Λ)).counit.app F) (Category.comp_id _)).symm

end Terms

/-! ### Fibre powers -/

section FibrePowers

variable {X : Scheme.{u}} (f : X ⟶ Y) [Etale f]

/-- The fibre power `X_n = X ×_Y ⋯ ×_Y X` (`n + 1` factors), as an étale `Y`-scheme. -/
noncomputable def fibrePower (n : ℕ) : Y.Etale :=
  ∏ᶜ fun _ : Fin (n + 1) => (smallEtaleCompose f).obj (etaleSiteTerminal X)

instance (n : ℕ) : Etale (fibrePower f n).hom := (fibrePower f n).prop

/-- An étale `Y`-scheme `Z` is the image of the final object of the étale site of `Z`. -/
noncomputable def composeTerminalIso (Z : Y.Etale) [Etale Z.hom] :
    (smallEtaleCompose Z.hom).obj (etaleSiteTerminal Z.left) ≅ Z :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    show 𝟙 _ ≫ Z.hom = 𝟙 _ ≫ Z.hom
    rfl)

/-- The fibre power represents the presheaf `V ↦ Hom_Y(V, X)^{n + 1}`. -/
noncomputable def fibrePowerIso (n : ℕ) :
    etalePresheaf (fibrePower f n).hom ≅ (powersFunctor (etalePresheaf f)).obj (op ⦋n⦌) :=
  yoneda.mapIso (composeTerminalIso (fibrePower f n)) ≪≫
    NatIso.ofComponents (fun V => Equiv.toIso
      { toFun := fun g i => g ≫ Pi.π _ i
        invFun := fun t => Pi.lift t
        left_inv := fun g => Pi.hom_ext _ _ fun i => Pi.lift_π _ _
        right_inv := fun t => funext fun i => Pi.lift_π _ _ }) (fun {V W} h => by
          refine ConcreteCategory.hom_ext _ _ fun g => ?_
          refine funext fun (i : Fin (n + 1)) => ?_
          exact Category.assoc h.unop (g : V.unop ⟶ fibrePower f n) (Pi.π _ i))

variable (F : EtaleModules.{u, r} Λ Y)

/-- XVII.6.2.8: for `f : X → Y` étale and a sheaf `F` of `Λ`-modules on `Y`, the augmented simplicial sheaf with terms
`F_n = f_{n!} f_n^* F`, where `f_n : X_n → Y` is the fibre power (`extraordinaryCechIso`). The maps between the terms
are: `F_n` is the sheaf associated to `V ↦ ∐ F(V)`, one copy for each sequence `(t₀, …, tₙ)` of maps `V → X`, and
a map `[m] → [n]` acts on the sequences. SGA describes them as traces. -/
noncomputable abbrev extraordinaryCech : SimplicialObject.Augmented (EtaleModules.{u, r} Λ Y) :=
  extraordinaryCechOf Λ (etalePresheaf f) F

/-- The terms are `f_{n!} f_n^* F`. -/
noncomputable def extraordinaryCechIso (n : ℕ) :
    (extraordinaryCech Λ f F).left.obj (op ⦋n⦌) ≅
      (etaleModuleExtensionByZero.{u, r} Λ (fibrePower f n).hom).obj
        ((etaleModuleRestriction.{u, r} Λ (fibrePower f n).hom).obj F) :=
  extraordinaryCechOfIso Λ F n _ (fibrePowerIso f n)

/-- The map from the `n`-th term to `F` is the counit `f_{n!} f_n^* F → F`. -/
theorem extraordinaryCechIso_hom_counit (n : ℕ) :
    (extraordinaryCechIso Λ f F n).hom ≫
        (etaleModuleExtensionByZeroAdj.{u, r} Λ (fibrePower f n).hom).counit.app F =
      (extraordinaryCech Λ f F).hom.app (op ⦋n⦌) :=
  extraordinaryCechOfIso_hom_counit Λ F n _ _

/-- XVII.6.2.9 (i): for `f : X → Y` étale and surjective, the sheaves `F_n = f_{n!} f_n^* F` form a left resolution of
`F`: the augmentation of the alternating complex is a quasi-isomorphism.

SGA: `F` an abelian sheaf (take `Λ = ℤ`), and `f` also separated of finite type, which is not needed here. The proof
is not SGA's. Not proved: (ii), about the non-degenerate alternating chains. -/
theorem quasiIso_extraordinaryCech [Surjective f] :
    QuasiIso (AlternatingFaceMapComplex.ε.app (extraordinaryCech Λ f F)) :=
  quasiIso_extraordinaryCechOf Λ _ (locallyNonempty_etalePresheaf f) F

end FibrePowers

end SGA.SGA4.ExposeXVII
