/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.IdealPowerSystem
import SGA.SGA2.ExposeVI.SupportedExtSupport

/-!
# SGA 2, VI.2.3 a): `ℰxtⁱ_Y(F, G)` is the limit of the `ℰxtⁱ(F/JⁿF, G)`

Let `X` be a locally noetherian scheme, `J` a coherent ideal, `Y` its closed set, `F` a coherent module and `G` a
quasi-coherent module. The projection `F → F/JⁿF` gives maps `ℋom(F/JⁿF, G) → Γ_Y ℋom(F, G)` and so, for the derived
functors, maps `ℰxtⁱ(F/JⁿF, G) → ℰxtⁱ_Y(F, G)`. SGA's map `φ` is the map from the limit over `n`. It is an isomorphism.

* `quotientHomToClosedHom`: the maps of functors `ℋom(F/JⁿF, -) → Γ_Y ℋom(F, -)`;
* `schemeClosedExtCocone`: the maps `ℰxtⁱ(F/JⁿF, G) → ℰxtⁱ_Y(F, G)`, for all `n` together;
* `isColimitSchemeClosedExtCocone`: VI.2.3 a).

The proof: the sheaves `ℰxtⁱ_Y(JⁿF, G)` vanish in the limit (`isZero_colimit_derivedSystem`), and there is the long exact
sequence of `0 → JⁿF → F → F/JⁿF → 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVII (schemeModuleSupport)
open Stacks.Algebraization (idealPowerMultiple adicQuotientSystem)

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

section Support

/-- If the support of `F` lies in `Z`, each section of `ℋom(F, G)` has its support in `Z`. -/
theorem mem_gammaZSections_of_support (F G : X.Modules) {Z : Closeds X} (h : schemeModuleSupport F ⊆ Z)
    (U : X.Opens) (φ : moduleLocalHom F.val G.val U) :
    φ ∈ ExposeI.gammaZSections
      (moduleSheafHomAb (R := X.ringCatSheaf) (Opens.grothendieckTopology X) F G) Z U :=
  schemeHom_mem_gammaZSections F G (Z := ⊤) (Set.inter_subset_right.trans h) U
    ⟨φ, by rw [ExposeI.gammaZSections_top]; exact AddSubgroup.mem_top _⟩

/-- If the support of `F` lies in `Z`, then `ℋom(F, -) = Γ_Z ℋom(F, -)`. -/
def schemeHomIsoClosedHom (F : X.Modules) {Z : Closeds X} (h : schemeModuleSupport F ⊆ Z) :
    schemeHomFunctor F ≅ schemeClosedHomFunctor F Z where
  hom :=
    { app := fun G => ⟨PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            { toFun := fun φ => ⟨φ, mem_gammaZSections_of_support F G h U.unop φ⟩
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl }
        (fun _ _ _ => rfl)⟩
      naturality := fun _ _ _ => rfl }
  inv := { app := fun G => moduleGammaZSheafι X.ringCatSheaf Z ((schemeHomFunctor F).obj G) }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Support

/-- The map `Γ_Z ℋom(F, -) → Γ_Z ℋom(E, -)` for `a : E ⟶ F`. -/
def schemeClosedHomPrecomp {E F : X.Modules} (a : E ⟶ F) (Z : Closeds X) :
    schemeClosedHomFunctor F Z ⟶ schemeClosedHomFunctor E Z :=
  Functor.whiskerRight (schemeHomPrecomp a) (schemeGammaZFunctor Z)

theorem schemeClosedHomPrecomp_comp {E F H : X.Modules} (a : E ⟶ F) (b : F ⟶ H) (Z : Closeds X) :
    schemeClosedHomPrecomp (a ≫ b) Z = schemeClosedHomPrecomp b Z ≫ schemeClosedHomPrecomp a Z := by
  rw [schemeClosedHomPrecomp, schemeHomPrecomp_comp]
  rfl

/-- `Γ_Z ℋom(F, -) ≅ ℋom(F, Γ_Z -)` is natural in `F`. -/
theorem schemeClosedHomIso_precomp {E F : X.Modules} (a : E ⟶ F) (Z : Closeds X) :
    schemeClosedHomPrecomp a Z ≫ (schemeClosedHomIso E Z).hom =
      (schemeClosedHomIso F Z).hom ≫ schemeHomGammaPrecomp Z a := by
  ext G U φ
  apply moduleLocalHom_ext
  intro V x
  rfl

section System

variable (Z : Closeds X) (F : X.Modules) (K Q : ℕᵒᵖ ⥤ X.Modules) (ι : K ⟶ (Functor.const ℕᵒᵖ).obj F)
  (p : (Functor.const ℕᵒᵖ).obj F ⟶ Q) (w : ∀ n, ι.app n ≫ p.app n = 0)
  (hex : ∀ n, (ShortComplex.mk (ι.app n) (p.app n) (w n)).ShortExact)
  (hQ : ∀ n, schemeModuleSupport (Q.obj n) ⊆ Z)

/-- The system of functors `n ↦ ℋom(Q_n, -)`. -/
def schemeHomFunctorSystem : ℕ ⥤ X.Modules ⥤ X.Modules where
  obj n := schemeHomFunctor (Q.obj (op n))
  map a := schemeHomPrecomp (Q.map a.op)
  map_id n := by
    rw [op_id, Q.map_id, schemeHomPrecomp_id]
  map_comp a b := by
    rw [op_comp, Q.map_comp, schemeHomPrecomp_comp]

instance (n : ℕ) : ((schemeHomFunctorSystem Q).obj n).Additive :=
  inferInstanceAs (schemeHomFunctor (Q.obj (op n))).Additive

/-- The maps `ℋom(Q_n, -) → Γ_Z ℋom(F, -)` given by `F → Q_n`, for modules `Q_n` with support in `Z`. -/
def quotientHomToClosedHom :
    schemeHomFunctorSystem Q ⟶ (Functor.const ℕ).obj (schemeClosedHomFunctor F Z) where
  app n := (schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).hom ≫
    schemeClosedHomPrecomp (F := Q.obj (op n)) (E := F) (p.app (op n)) Z
  naturality n m a := by
    let pn : F ⟶ Q.obj (op n) := p.app (op n)
    let pm : F ⟶ Q.obj (op m) := p.app (op m)
    have h : pm ≫ Q.map a.op = pn := (p.naturality a.op).symm.trans (Category.id_comp _)
    refine Eq.trans ?_ (Category.comp_id _).symm
    change schemeHomPrecomp (Q.map a.op) ≫ (schemeHomIsoClosedHom (Q.obj (op m)) (hQ (op m))).hom ≫
      schemeClosedHomPrecomp pm Z =
        (schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).hom ≫ schemeClosedHomPrecomp pn Z
    rw [← h, schemeClosedHomPrecomp_comp]
    rfl

/-- The maps `Γ_Z ℋom(F, -) → ℋom(K_n, Γ_Z -)` given by `K_n → F`. -/
def closedHomToHomGamma :
    (Functor.const ℕ).obj (schemeClosedHomFunctor F Z) ⟶ schemeHomGammaSystem Z K where
  app n := (schemeClosedHomIso F Z).hom ≫
    schemeHomGammaPrecomp (E := K.obj (op n)) (F := F) Z (ι.app (op n))
  naturality n m a := by
    have h : K.map a.op ≫ ι.app (op n) = ι.app (op m) := (ι.naturality a.op).trans (Category.comp_id _)
    refine (Category.id_comp _).trans ?_
    rw [← h]
    change _ = ((schemeClosedHomIso F Z).hom ≫ schemeHomGammaPrecomp Z (ι.app (op n))) ≫
      schemeHomGammaPrecomp Z (K.map a.op)
    rw [Category.assoc, schemeHomGammaPrecomp, schemeHomPrecomp_comp]
    rfl

/-- The map from `ℋom(Q_n, -)` to `ℋom(K_n, Γ_Z -)` through `Γ_Z ℋom(F, -)`, in two ways. -/
theorem quotientHomToClosedHom_app_comp (n : ℕ) :
    (quotientHomToClosedHom Z F Q p hQ).app n ≫ (closedHomToHomGamma Z F K ι).app n =
      (schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).hom ≫
        (schemeClosedHomPrecomp (F := Q.obj (op n)) (E := F) (p.app (op n)) Z ≫
          schemeClosedHomPrecomp (F := F) (E := K.obj (op n)) (ι.app (op n)) Z) ≫
        (schemeClosedHomIso (K.obj (op n)) Z).hom := by
  have h := schemeClosedHomIso_precomp (E := K.obj (op n)) (F := F) (ι.app (op n)) Z
  change ((schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).hom ≫
      schemeClosedHomPrecomp (F := Q.obj (op n)) (E := F) (p.app (op n)) Z) ≫
    (schemeClosedHomIso F Z).hom ≫ schemeHomGammaPrecomp (E := K.obj (op n)) (F := F) Z (ι.app (op n)) = _
  rw [← h]
  simp only [Category.assoc]

include w in
theorem quotientHomToClosedHom_comp :
    quotientHomToClosedHom Z F Q p hQ ≫ closedHomToHomGamma Z F K ι = 0 := by
  refine NatTrans.ext (funext fun n => ?_)
  have hz : schemeClosedHomPrecomp (F := Q.obj (op n)) (E := F) (p.app (op n)) Z ≫
      schemeClosedHomPrecomp (F := F) (E := K.obj (op n)) (ι.app (op n)) Z = 0 :=
    (schemeClosedHomSequence Z (ShortComplex.mk (ι.app (op n)) (p.app (op n)) (w (op n)))).zero
  refine (quotientHomToClosedHom_app_comp Z F K Q ι p hQ n).trans ?_
  rw [hz, zero_comp, comp_zero]
  rfl

include hex in
/-- At an injective module `G`, the sequence `0 → ℋom(Q_n, G) → Γ_Z ℋom(F, G) → ℋom(K_n, Γ_Z G) → 0` is exact. -/
theorem quotientHomToClosedHom_shortExact (n : ℕ) (G : X.Modules) [Injective G] :
    (((ShortComplex.mk (quotientHomToClosedHom Z F Q p hQ) (closedHomToHomGamma Z F K ι)
      (quotientHomToClosedHom_comp Z F K Q ι p w hQ)).map
        ((evaluation ℕ (X.Modules ⥤ X.Modules)).obj n)).map
          ((evaluation X.Modules X.Modules).obj G)).ShortExact := by
  let T : ShortComplex X.Modules := ShortComplex.mk (ι.app (op n)) (p.app (op n)) (w (op n))
  let S₁ : ShortComplex X.Modules :=
    (schemeClosedHomSequence Z T).map ((evaluation X.Modules X.Modules).obj G)
  let S₂ : ShortComplex X.Modules :=
    ((ShortComplex.mk (quotientHomToClosedHom Z F Q p hQ) (closedHomToHomGamma Z F K ι)
      (quotientHomToClosedHom_comp Z F K Q ι p w hQ)).map
        ((evaluation ℕ (X.Modules ⥤ X.Modules)).obj n)).map
          ((evaluation X.Modules X.Modules).obj G)
  have h : S₁.ShortExact := schemeClosedHomSequence_shortExact Z T (hex (op n)) G
  let e₁ : S₁.X₁ ≅ S₂.X₁ := (schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).symm.app G
  let e₂ : S₁.X₂ ≅ S₂.X₂ := Iso.refl _
  let e₃ : S₁.X₃ ≅ S₂.X₃ := (schemeClosedHomIso (K.obj (op n)) Z).app G
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_) h
  · have h1 : (schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).inv.app G ≫
        ((schemeHomIsoClosedHom (Q.obj (op n)) (hQ (op n))).hom.app G ≫
          (schemeClosedHomPrecomp (F := Q.obj (op n)) (E := F) (p.app (op n)) Z).app G) =
      (schemeClosedHomPrecomp (F := Q.obj (op n)) (E := F) (p.app (op n)) Z).app G := by
      rw [Iso.inv_hom_id_app_assoc]
    exact h1.trans (Category.comp_id _).symm
  · have h2 := NatTrans.congr_app
      (schemeClosedHomIso_precomp (E := K.obj (op n)) (F := F) (ι.app (op n)) Z) G
    exact (Category.id_comp _).trans h2.symm

/-- The maps `ℰxtⁱ(Q_n, G) → ℰxtⁱ_Z(F, G)` given by `F → Q_n`, for all `n` together. -/
def quotientExtCocone (i : ℕ) (G : X.Modules) : Cocone (derivedSystem (schemeHomFunctorSystem Q) i G) :=
  derivedCocone (schemeHomFunctorSystem Q) (schemeClosedHomFunctor F Z)
    (quotientHomToClosedHom Z F Q p hQ) i G

include hex in
/-- If the system `K_n` satisfies the conditions of `isZero_colimit_derivedSystem`, then `ℰxtⁱ_Z(F, G)` is the limit of the
modules `ℰxtⁱ(Q_n, G)`, for `G` quasi-coherent. -/
theorem nonempty_isColimit_quotientExtCocone (hK : IsLocallyAdic Z K) (i : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] : Nonempty (IsColimit (quotientExtCocone Z F Q p hQ i G)) :=
  ⟨isColimitDerivedCocone (quotientHomToClosedHom_comp Z F K Q ι p w hQ)
    (fun n G _ => quotientHomToClosedHom_shortExact Z F K Q ι p w hex hQ n G) G
    (fun m => isZero_colimit_derivedSystem Z K hK G m) i⟩

end System

section Main

variable (J : X.IdealSheafData) (F : X.Modules) [IsLocallyNoetherian X] [F.IsFinitePresentation]

/-- VI.2.3 a), the map `φ` of SGA: the maps `ℰxtⁱ(F/JⁿF, G) → ℰxtⁱ_Y(F, G)`, for all `n` together. They are the derived
maps of `ℋom(F/JⁿF, -) → Γ_Y ℋom(F, -)`. -/
def schemeClosedExtCocone (i : ℕ) (G : X.Modules) :
    Cocone (derivedSystem (schemeHomFunctorSystem (adicQuotientSystem J F)) i G) :=
  quotientExtCocone J.support F (adicQuotientSystem J F) (adicQuotientSystemπ J F)
    (support_adicQuotientSystem_subset J F) i G

omit [IsLocallyNoetherian X] [F.IsFinitePresentation] in
/-- The system in `schemeClosedExtCocone` consists of the modules `ℰxtⁱ(F/JⁿF, G)`. -/
theorem derivedSystem_schemeHomFunctorSystem_obj (i n : ℕ) (G : X.Modules) :
    (derivedSystem (schemeHomFunctorSystem (adicQuotientSystem J F)) i G).obj n =
      (schemeExt ((adicQuotientSystem J F).obj (op n)) i).obj G :=
  rfl

omit [IsLocallyNoetherian X] in
/-- The vertex of `schemeClosedExtCocone` is `ℰxtⁱ_Y(F, G)`. -/
theorem schemeClosedExtCocone_pt (i : ℕ) (G : X.Modules) :
    (schemeClosedExtCocone J F i G).pt = (schemeClosedExt F J.support i).obj G :=
  rfl

/-- **VI.2.3 a)**: let `X` be a locally noetherian scheme, `J` a coherent ideal, `Y` its closed set, `F` coherent and `G`
quasi-coherent. The map `φ : lim ℰxtⁱ(F/JⁿF, G) → ℰxtⁱ_Y(F, G)` is an isomorphism.

SGA writes `F ⊗ 𝒪_X/J^{n+1}` for `F/J^{n+1}F`; here the system starts with `F/J⁰F = 0`. -/
theorem nonempty_isColimit_schemeClosedExtCocone (i : ℕ) (G : X.Modules) [G.IsQuasicoherent] :
    Nonempty (IsColimit (schemeClosedExtCocone J F i G)) :=
  nonempty_isColimit_quotientExtCocone J.support F (idealPowerSystem J F) (adicQuotientSystem J F)
    (idealPowerSystemι J F) (adicQuotientSystemπ J F)
    (fun n => cokernel.condition (C := X.Modules) (idealPowerMultiple J n.unop F).ι)
    (fun n => idealPowerSystem_shortExact J F n) (support_adicQuotientSystem_subset J F)
    (isLocallyAdic_idealPowerSystem J F) i G

end Main

end SGA.SGA2.ExposeVI
