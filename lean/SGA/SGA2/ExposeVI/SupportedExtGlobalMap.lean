/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.CohomologicalFunctors
import SGA.SGA2.ExposeVI.FilteredDerivedFunctors
import SGA.SGA2.ExposeVI.SchemeExtSequence
import SGA.SGA2.ExposeVI.SupportedExtFirstDegree
import SGA.SGA2.ExposeVI.SupportedExtQuasicoherent

/-!
# SGA 2, VI.2.3: the sheaves `ℰxtⁱ_Y(JⁿF, G)` vanish in the limit

Let `X` be a locally noetherian scheme, `Z` a closed subset and `K₀ ← K₁ ← K₂ ← ⋯` a system of coherent modules.
Suppose that, on each affine open set, the image of `K_{n+k}` in `K_n` lies in `I^k K_n`, where `I` is an ideal of `Z`.
(The example is `K_n = JⁿF`.) Then the limit over `n` of the sheaves `ℰxtⁱ_Z(K_n, G)` is zero, for every `i` and every
quasi-coherent `G`.

* `schemeHomGamma Z F`: the functor `G ↦ ℋom(F, Γ_Z G)`, which is `Γ_Z ℋom(F, G)`;
* `isZero_colimit_derivedSystem_spec`: the affine case. Embed `G` in the sheaf of an injective module and shift degrees.

The general case is in `SupportedExtLimitVanishing`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Functor

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

section Definitions

variable {X : Scheme.{u}} (Z : Closeds X)

/-- The functor `G ↦ ℋom(F, Γ_Z G)`. It is isomorphic to `G ↦ Γ_Z ℋom(F, G)` (`schemeClosedHomIso`). -/
def schemeHomGamma (F : X.Modules) : X.Modules ⥤ X.Modules :=
  schemeGammaZFunctor Z ⋙ schemeHomFunctor F

instance (F : X.Modules) : (schemeHomGamma Z F).Additive := by
  dsimp only [schemeHomGamma]; infer_instance

instance (F : X.Modules) : PreservesFiniteLimits (schemeHomGamma Z F) := by
  dsimp only [schemeHomGamma]; exact comp_preservesFiniteLimits _ _

/-- The map `ℋom(F, Γ_Z -) → ℋom(E, Γ_Z -)` for `a : E ⟶ F`. -/
def schemeHomGammaPrecomp {E F : X.Modules} (a : E ⟶ F) : schemeHomGamma Z F ⟶ schemeHomGamma Z E :=
  whiskerLeft (schemeGammaZFunctor Z) (schemeHomPrecomp a)

theorem schemeHomPrecomp_id (F : X.Modules) : schemeHomPrecomp (𝟙 F) = 𝟙 _ := by
  ext G U φ
  apply moduleLocalHom_ext
  intro V x
  rfl

theorem schemeHomPrecomp_comp {E F H : X.Modules} (a : E ⟶ F) (b : F ⟶ H) :
    schemeHomPrecomp (a ≫ b) = schemeHomPrecomp b ≫ schemeHomPrecomp a := by
  ext G U φ
  apply moduleLocalHom_ext
  intro V x
  rfl

/-- The system `n ↦ ℋom(K_n, Γ_Z -)` given by a system of modules `K₀ ← K₁ ← ⋯`. -/
def schemeHomGammaSystem (K : ℕᵒᵖ ⥤ X.Modules) : ℕ ⥤ X.Modules ⥤ X.Modules where
  obj n := schemeHomGamma Z (K.obj (op n))
  map a := schemeHomGammaPrecomp Z (K.map a.op)
  map_id n := by
    rw [op_id, K.map_id, schemeHomGammaPrecomp, schemeHomPrecomp_id]
    rfl
  map_comp a b := by
    rw [op_comp, K.map_comp, schemeHomGammaPrecomp, schemeHomPrecomp_comp]
    rfl

instance (K : ℕᵒᵖ ⥤ X.Modules) (n : ℕ) : ((schemeHomGammaSystem Z K).obj n).Additive :=
  inferInstanceAs (schemeHomGamma Z (K.obj (op n))).Additive

/-- The system `n ↦ ℋom(K_n, G)`. -/
def schemeHomSystem (K : ℕᵒᵖ ⥤ X.Modules) (G : X.Modules) : ℕ ⥤ X.Modules where
  obj n := (schemeHomFunctor (K.obj (op n))).obj G
  map a := (schemeHomPrecomp (K.map a.op)).app G
  map_id n := by
    rw [op_id, K.map_id, schemeHomPrecomp_id]
    rfl
  map_comp a b := by
    rw [op_comp, K.map_comp, schemeHomPrecomp_comp]
    rfl

/-- Isomorphic modules `G` give isomorphic systems `n ↦ ℋom(K_n, G)`. -/
def schemeHomSystemIso (K : ℕᵒᵖ ⥤ X.Modules) {G G' : X.Modules} (e : G ≅ G') :
    schemeHomSystem K G ≅ schemeHomSystem K G' :=
  NatIso.ofComponents (fun n => (schemeHomFunctor (K.obj (op n))).mapIso e)
    (fun a => ((schemeHomPrecomp (K.map a.op)).naturality e.hom).symm)

instance hasColimitsOfShape_nat_modules : HasColimitsOfShape ℕ X.Modules := inferInstance

instance hasExactColimitsOfShape_nat_modules : HasExactColimitsOfShape ℕ X.Modules := by
  have : IsGrothendieckAbelian.{u} X.Modules :=
    inferInstanceAs (IsGrothendieckAbelian.{u} (SheafOfModules.{u} X.ringCatSheaf))
  exact (AB5OfSize_of_univLE.{0, 0, u, u} X.Modules).ofShape ℕ

end Definitions

section Affine

variable {R : CommRingCat.{u}}

/-- The system `n ↦ Hom(P_n, N)`. -/
def linearHomSystem (P : ℕᵒᵖ ⥤ ModuleCat.{u} R) (N : ModuleCat.{u} R) : ℕ ⥤ ModuleCat.{u} R where
  obj n := ModuleCat.of R (P.obj (op n) →ₗ[R] N)
  map a := ModuleCat.ofHom (LinearMap.lcomp R N (P.map a.op).hom)
  map_id n := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun x => ?_)
    change φ ((P.map (𝟙 (op n))).hom x) = φ x
    rw [P.map_id]
    rfl
  map_comp {n m l} a b := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun x => ?_)
    change φ ((P.map (b.op ≫ a.op)).hom x) = φ ((P.map a.op).hom ((P.map b.op).hom x))
    rw [P.map_comp]
    rfl

/-- If every element of a system of modules dies at a later stage, then the colimit is zero. -/
theorem isZero_colimit_of_forall_exists (Q : ℕ ⥤ ModuleCat.{u} R)
    (h : ∀ n (x : Q.obj n), ∃ (m : ℕ) (a : n ⟶ m), Q.map a x = 0) : IsZero (colimit Q) := by
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨m, a, ha⟩ := h n x
  have hw := ConcreteCategory.congr_hom (colimit.w Q a) x
  change colimit.ι Q n x = 0
  rw [← hw, ConcreteCategory.comp_apply, ha, map_zero]

/-- The modules `Hom(P_n, N)` have limit zero, if `P_n` is of finite type, if the image of `P_{n+k}` in `P_n` lies in
`I^k P_n`, and if every element of `N` is killed by a power of `I`. -/
theorem isZero_colimit_linearHomSystem (I : Ideal R) (P : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    (hfin : ∀ n, Module.Finite R (P.obj (op n)))
    (hP : ∀ (n k : ℕ) (x : P.obj (op (n + k))),
      (P.map (homOfLE (Nat.le_add_right n k)).op).hom x ∈ (I ^ k • ⊤ : Submodule R (P.obj (op n))))
    (N : ModuleCat.{u} R) (hN : ∀ y : N, y ∈ ExposeII.powerTorsion I N) :
    IsZero (colimit (linearHomSystem P N)) := by
  refine isZero_colimit_of_forall_exists _ fun n (φ : P.obj (op n) →ₗ[R] N) => ?_
  have := hfin n
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R (P.obj (op n))).FG)
  choose k hk using fun x : P.obj (op n) => (ExposeII.mem_powerTorsion_iff I N (φ x)).1 (hN (φ x))
  let K := s.sup k
  have hker : (I ^ K • ⊤ : Submodule R (P.obj (op n))) ≤ LinearMap.ker φ := by
    refine Submodule.smul_le.2 fun a ha x hxt => ?_
    clear hxt
    have hx : x ∈ Submodule.span R (s : Set (P.obj (op n))) := hs ▸ Submodule.mem_top
    change φ (a • x) = 0
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rw [_root_.map_smul]
      exact hk y a (Ideal.pow_le_pow_right (Finset.le_sup (f := k) hy) ha)
    | zero => rw [smul_zero, map_zero]
    | add y z _ _ hy hz => rw [smul_add, _root_.map_add, hy, hz, add_zero]
    | smul r y _ hy => rw [smul_comm, _root_.map_smul, hy, smul_zero]
  exact ⟨n + K, homOfLE (Nat.le_add_right n K), LinearMap.ext fun x => hker (hP n K x)⟩

variable [IsNoetherianRing R] (I : Ideal R) (K : ℕᵒᵖ ⥤ (Spec R).Modules)
  (hK : ∀ n, (K.obj (op n)).IsQuasicoherent)
  (hfin : ∀ n, Module.Finite R ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n))))

/-- The sheaves `ℋom(K_n, N~)` are the sheaves of the modules `Hom(P_n, N)`, where `P_n` is the module of `K_n`. The
isomorphism is natural in `n`. -/
def linearHomSystemTildeIso (N : ModuleCat.{u} R) :
    linearHomSystem (K ⋙ moduleSpecΓFunctor (R := R)) N ⋙ tilde.functor R ≅
      schemeHomSystem K (tilde N) :=
  haveI : ∀ n, IsIso (K.obj (op n)).fromTildeΓ := fun n =>
    (isQuasicoherent_iff_isIso_fromTildeΓ _).mp (hK n)
  haveI : ∀ n, Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n))) := fun n =>
    haveI := hfin n
    Module.finitePresentation_of_finite _ _
  NatIso.ofComponents
    (fun n => affineInternalHomIso ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n))) N ≪≫
      (schemeHomFunctorIsoOfIso (asIso (K.obj (op n)).fromTildeΓ)).app (tilde N))
    (fun {n m} a => by
      let p := (moduleSpecΓFunctor (R := R)).map (K.map a.op)
      have h1 := affineInternalHomIso_precomp ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n))) p N
      have h2 : tilde.map p ≫ (K.obj (op n)).fromTildeΓ = (K.obj (op m)).fromTildeΓ ≫ K.map a.op :=
        Scheme.Modules.fromTildeΓNatTrans.naturality (K.map a.op)
      have h3 : schemeHomPrecomp (tilde.map p) ≫ schemeHomPrecomp (inv (K.obj (op m)).fromTildeΓ) =
          schemeHomPrecomp (inv (K.obj (op n)).fromTildeΓ) ≫ schemeHomPrecomp (K.map a.op) := by
        rw [← schemeHomPrecomp_comp, ← schemeHomPrecomp_comp]
        congr 1
        rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      change tilde.map (ModuleCat.ofHom (LinearMap.lcomp R N p.hom)) ≫
          (affineInternalHomIso ((moduleSpecΓFunctor (R := R)).obj (K.obj (op m))) N).hom ≫
            (schemeHomPrecomp (inv (K.obj (op m)).fromTildeΓ)).app (tilde N) =
        ((affineInternalHomIso ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n))) N).hom ≫
            (schemeHomPrecomp (inv (K.obj (op n)).fromTildeΓ)).app (tilde N)) ≫
          (schemeHomPrecomp (K.map a.op)).app (tilde N)
      rw [← Category.assoc, h1, Category.assoc, Category.assoc]
      exact congrArg (fun k => (affineInternalHomIso
        ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n))) N).hom ≫ k) (NatTrans.congr_app h3 (tilde N)))

variable (hKI : ∀ (n k : ℕ) (x : (moduleSpecΓFunctor (R := R)).obj (K.obj (op (n + k)))),
  ((moduleSpecΓFunctor (R := R)).map (K.map (homOfLE (Nat.le_add_right n k)).op)).hom x ∈
    (I ^ k • ⊤ : Submodule R ((moduleSpecΓFunctor (R := R)).obj (K.obj (op n)))))

include hK hfin hKI in
/-- The sheaves `ℋom(K_n, Γ_Z G)` have limit zero, on a noetherian affine scheme. -/
theorem isZero_colimit_flip (G : (Spec R).Modules) [G.IsQuasicoherent] :
    IsZero (colimit (schemeHomSystem K
      ((schemeGammaZFunctor (ExposeII.affineSupportClosed I)).obj G))) := by
  let Z := ExposeII.affineSupportClosed I
  let N := (moduleSpecΓFunctor (R := R)).obj G
  let N' : ModuleCat.{u} R := ModuleCat.of R (ExposeII.powerTorsion I N)
  have : IsIso G.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ _).mp inferInstance
  let e : (schemeGammaZFunctor Z).obj G ≅ tilde N' :=
    (schemeGammaZFunctor Z).mapIso (asIso G.fromTildeΓ).symm ≪≫
      (affineSupportedModuleSheafIsoTorsion I (IsNoetherian.noetherian I) N).symm
  let e' : schemeHomSystem K ((schemeGammaZFunctor Z).obj G) ≅
      linearHomSystem (K ⋙ moduleSpecΓFunctor (R := R)) N' ⋙ tilde.functor R :=
    schemeHomSystemIso K e ≪≫ (linearHomSystemTildeIso K hK hfin N').symm
  have hzero : IsZero (colimit (linearHomSystem (K ⋙ moduleSpecΓFunctor (R := R)) N')) :=
    isZero_colimit_linearHomSystem I (K ⋙ moduleSpecΓFunctor (R := R)) hfin hKI N' (fun y => by
      obtain ⟨n, hn⟩ := (ExposeII.mem_powerTorsion_iff I N y.1).mp y.2
      exact (ExposeII.mem_powerTorsion_iff I N' y).mpr ⟨n, fun a ha => Subtype.ext (hn a ha)⟩)
  exact (((tilde.functor R).map_isZero hzero).of_iso
    (preservesColimitIso (tilde.functor R) _).symm).of_iso (HasColimit.isoOfNatIso e')

omit K in
/-- The sheaf of an injective module has no higher derived functors of `ℋom(F, Γ_Z -)`, for `F` coherent. -/
theorem isZero_schemeHomGamma_tilde_of_injective (Z : Closeds (Spec R)) (F : (Spec R).Modules)
    (hF : F.IsQuasicoherent) (hF' : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj F))
    (E : ModuleCat.{u} R) [Injective E] (i : ℕ) :
    IsZero (((schemeHomGamma Z F).rightDerived (i + 1)).obj (tilde E)) := by
  have : IsIso F.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ _).mp hF
  have h := isZero_schemeClosedExt_tilde_of_injective Z E ((moduleSpecΓFunctor (R := R)).obj F) i
  have e₁ := (schemeClosedExtIsoOfIso (asIso F.fromTildeΓ) Z (i + 1)).app (tilde E)
  have e₂ := (ExposeI.rightDerivedFunctorIso (schemeClosedHomIso F Z) (i + 1)).app (tilde E)
  exact (h.of_iso e₁.symm).of_iso e₂.symm

instance (K : ℕᵒᵖ ⥤ (Spec R).Modules) (Z : Closeds (Spec R)) (n : ℕ) :
    PreservesFiniteLimits ((schemeHomGammaSystem Z K).obj n) :=
  inferInstanceAs (PreservesFiniteLimits (schemeHomGamma Z (K.obj (op n))))

include hK hfin hKI in
/-- The affine case: the sheaves `ℰxtⁱ_Z(K_n, G)` have limit zero. -/
theorem isZero_colimit_derivedSystem_spec (i : ℕ) : ∀ (G : (Spec R).Modules), G.IsQuasicoherent →
    IsZero (colimit (derivedSystem (schemeHomGammaSystem (ExposeII.affineSupportClosed I) K) i G)) := by
  refine isZero_colimit_derivedSystem_of_shift
    (schemeHomGammaSystem (ExposeII.affineSupportClosed I) K) (fun G => G.IsQuasicoherent) ?_ ?_ i
  · intro G hG
    have : G.IsQuasicoherent := hG
    exact isZero_colimit_flip I K hK hfin hKI G
  · intro G hG
    have : G.IsQuasicoherent := hG
    obtain ⟨E, G', a, p, w, hE, hS, hG'⟩ := exists_shortExact_tilde_injective G
    exact ⟨_, rfl, hS, hG', fun n j => isZero_schemeHomGamma_tilde_of_injective _ _ (hK n) (hfin n) E j⟩

end Affine

end SGA.SGA2.ExposeVI
