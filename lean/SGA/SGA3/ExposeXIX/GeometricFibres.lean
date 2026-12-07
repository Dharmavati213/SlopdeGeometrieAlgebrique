/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.FieldExtension

/-!
# SGA 3, Exposé XIX, 1.9 and 2.7: reductive groups and their geometric fibres

* `isReductiveGroup_baseChange_iff`: 1.9. Let `k ⊆ K` be algebraically closed fields. Then `G` is reductive iff `G_K` is.
* `isReductive_iff`: 2.7. For the definition of reductive groups over a base `S`, it is enough to look at the algebraic closures of the residue fields, as SGA does.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme HopfNormal HopfRadical
open SGA.SGA3.ExposeVIA (grpHom baseChangeSpecGrp)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso isUnipotent_iff_isCounipotent isUnipotent_baseChange_iff)
open SGA.SGA3.ExposeXII (isDomain_of_specGrp_iso geomPointOver)

namespace SGA.SGA3.ExposeXIX

section Hopf

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C D : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D]

/-- A point of `G_K` is a point of `G`. -/
noncomputable def restrictPt (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A] : Pt K (K ⊗[k] C) A →* Pt k C A :=
  MonoidHom.mk' (fun g ↦ WithConv.toConv ((g.ofConv.restrictScalars k).comp Algebra.TensorProduct.includeRight)) fun g h ↦ pt_ext fun c ↦ by
    refine Eq.trans ?_ (AlgHom.convMul_apply _ _ c).symm
    change (g * h) ((1 : K) ⊗ₜ[k] c) = _
    rw [AlgHom.convMul_apply, TensorProduct.comul_tmul, CommSemiring.comul_apply]
    generalize Coalgebra.comul (R := k) c = t
    induction t using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add]
    | tmul a b =>
      rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      rfl

lemma restrictPt_apply {A : Type u} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A] (g : Pt K (K ⊗[k] C) A) (c : C) :
    restrictPt A g c = g ((1 : K) ⊗ₜ[k] c) := rfl

lemma restrictPt_injective {A : Type u} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A] :
    Function.Injective (restrictPt A : Pt K (K ⊗[k] C) A →* Pt k C A) := fun g h hgh ↦ by
  refine WithConv.ofConv_injective (Algebra.TensorProduct.ext' fun a c ↦ ?_)
  have h1 : g ((1 : K) ⊗ₜ[k] c) = h ((1 : K) ⊗ₜ[k] c) := congr(($hgh).ofConv c)
  have h2 : a ⊗ₜ[k] c = a • ((1 : K) ⊗ₜ[k] c) := by rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
  have h3 : g.ofConv (a • ((1 : K) ⊗ₜ[k] c)) = h.ofConv (a • ((1 : K) ⊗ₜ[k] c)) := by
    rw [map_smul, map_smul]
    exact congrArg (a • ·) h1
  rw [h2]
  exact h3

lemma restrictPt_surjective {A : Type u} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A] :
    Function.Surjective (restrictPt A : Pt K (K ⊗[k] C) A →* Pt k C A) := fun p ↦ by
  refine ⟨WithConv.toConv (Algebra.TensorProduct.lift (Algebra.ofId K A) p.ofConv fun _ _ ↦ Commute.all _ _), pt_ext fun c ↦ ?_⟩
  refine (Algebra.TensorProduct.lift_tmul (Algebra.ofId K A) p.ofConv (fun _ _ ↦ Commute.all _ _) (1 : K) c).trans ?_
  rw [map_one, _root_.one_mul]

/-- The closed subgroup of `G_K` defined by a closed subgroup of `G`. -/
noncomputable def extendHom (K : Type u) [Field K] [Algebra k K] (π : C →ₐc[k] D) : K ⊗[k] C →ₐc[K] K ⊗[k] D := Bialgebra.TensorProduct.map (BialgHom.id K K) π

lemma extendHom_tmul (π : C →ₐc[k] D) (a : K) (c : C) : extendHom K π (a ⊗ₜ[k] c) = a ⊗ₜ[k] π c := rfl

lemma extendHom_surjective {π : C →ₐc[k] D} (hπ : Function.Surjective π) : Function.Surjective (extendHom K π) := fun x ↦ by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | tmul a d =>
    obtain ⟨c, rfl⟩ := hπ d
    exact ⟨a ⊗ₜ[k] c, rfl⟩

/-- A normal subgroup of `G` gives a normal subgroup of `G_K`. -/
lemma isNormal_extendHom {π : C →ₐc[k] D} (hπ : HopfNormal.IsNormal π) : HopfNormal.IsNormal (extendHom K π) := fun A _ _ g n ↦ by
  let alg : Algebra k A := Algebra.compHom A (algebraMap k K)
  have tower : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hres (n : Pt K (K ⊗[k] D) A) : restrictPt A (res (extendHom K π) n) = res π (restrictPt A n) := rfl
  obtain ⟨n', hn'⟩ := hπ A (restrictPt A g) (restrictPt A n)
  obtain ⟨m, hm⟩ := restrictPt_surjective (K := K) n'
  refine ⟨m, restrictPt_injective ?_⟩
  rw [map_mul, map_mul, map_inv, hres, hres, hm, hn']

end Hopf

section Field

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K] {G : Grp (Over (Spec (.of k)))}

/-- XIX 1.9: let `k ⊆ K` be algebraically closed fields, and `G` a smooth connected affine group over `k`. Then `G` is reductive iff `G_K` is. -/
theorem isReductiveGroup_baseChange_iff [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] :
    IsReductiveGroup ((GroupScheme.baseChange (specBase k K)).obj G) ↔ IsReductiveGroup G := by
  refine ⟨fun h ↦ ⟨inferInstance, inferInstance, inferInstance, fun U i hi ↦ ?_⟩, fun h ↦ h.baseChange⟩
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨E, _, _, eU, ρ, hρ, hρs, D, _, _, π, hπs, hπk, hD, hDu, hDn⟩ := exists_isUnipotentNormal eG hi
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπs
  let eG' : (GroupScheme.baseChange (specBase k K)).obj G ≅ specGrp K (K ⊗[k] C) := (GroupScheme.baseChange (specBase k K)).mapIso eG ≪≫ (baseChangeSpecGrp k K C).symm
  -- the subgroup over `K`
  have hDK : IsDomain (K ⊗[k] D) := by
    have h4 : IsDomain (D ⊗[k] K) := HopfRadical.isDomain_tensor
    exact (Algebra.TensorProduct.comm k K D).toMulEquiv.isDomain (D ⊗[k] K)
  have hftDK : Algebra.FiniteType K (K ⊗[k] D) := Algebra.FiniteType.baseChange K
  have hDKu : HopfUnipotent.IsCounipotent K (K ⊗[k] D) := by
    have h4 : ExposeXVII.IsUnipotent (specGrp k D) := (isUnipotent_iff_isCounipotent (Iso.refl (specGrp k D))).mpr hDu
    have h5 := (isUnipotent_baseChange_iff (Iso.refl (specGrp k D)) K).mpr h4
    exact (isUnipotent_iff_isCounipotent (baseChangeSpecGrp k K D).symm).mp h5
  have h6 (c : C) : π c = algebraMap k D (Coalgebra.counit (R := k) c) := by
    have h7 := h.sub_counit_mem eG' (J := RingHom.ker (extendHom K π : K ⊗[k] C →+* K ⊗[k] D))
      ⟨K ⊗[k] D, inferInstance, inferInstance, extendHom K π, extendHom_surjective hπs, rfl, hDK, hDKu, isNormal_extendHom hDn⟩ ((1 : K) ⊗ₜ[k] c)
    have h8 : extendHom K π ((1 : K) ⊗ₜ[k] c - algebraMap K (K ⊗[k] C) (Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[k] c))) = 0 := h7
    rw [map_sub, sub_eq_zero, AlgHomClass.commutes, extendHom_tmul, TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, _root_.mul_one] at h8
    have h9 : Function.Injective (TensorProduct.mk k K D 1) := Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) D
    refine h9 (h8.trans ?_)
    change algebraMap k K _ ⊗ₜ[k] (1 : D) = (1 : K) ⊗ₜ[k] algebraMap k D _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  refine hom_eq_one_of_counit hρ fun c ↦ ?_
  have h7 : c - algebraMap k C (Coalgebra.counit (R := k) c) ∈ RingHom.ker (ρ : C →+* E) := by
    rw [← hπk]
    change π (c - algebraMap k C (Coalgebra.counit (R := k) c)) = 0
    rw [map_sub, h6, AlgHomClass.commutes, sub_self]
  have h8 : ρ (c - algebraMap k C (Coalgebra.counit (R := k) c)) = 0 := h7
  rw [map_sub, sub_eq_zero, AlgHomClass.commutes] at h8
  exact h8

end Field

section Base

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- XIX 2.7: a group scheme is reductive iff it is affine and smooth, and its fibres over the algebraic closures of the residue fields are reductive. This is SGA's definition. (In our
definition `IsReductive` all algebraically closed fields are used.) -/
theorem isReductive_iff : IsReductive G ↔ IsAffineHom G.X.hom ∧ Smooth G.X.hom ∧ ∀ s : S, IsReductiveGroup ((GroupScheme.baseChange (geomPointOver s)).obj G) := by
  refine ⟨fun h ↦ ⟨h.isAffineHom, h.smooth, fun s ↦ h.geometricFibre _ _⟩, fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, fun Ω _ _ q ↦ ?_⟩⟩
  obtain ⟨⟨s, f⟩, hf⟩ := (Scheme.SpecToEquivOfField Ω S).symm.surjective q
  have hf' : Spec.map f ≫ S.fromSpecResidueField s = q := hf
  let alg : Algebra (S.residueField s) Ω := f.hom.toAlgebra
  let l : AlgebraicClosure (S.residueField s) →ₐ[S.residueField s] Ω := IsAlgClosed.lift
  let alg' : Algebra (AlgebraicClosure (S.residueField s)) Ω := l.toRingHom.toAlgebra
  have hq : specBase (AlgebraicClosure (S.residueField s)) Ω ≫ geomPointOver s = q := by
    rw [← hf', ← Category.assoc]
    refine congrArg (· ≫ S.fromSpecResidueField s) ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    exact l.commutes x
  rw [← hq]
  exact (h s).baseChange.of_iso (GroupScheme.baseChangeComp (geomPointOver s) (specBase (AlgebraicClosure (S.residueField s)) Ω) G)

end Base

end SGA.SGA3.ExposeXIX
