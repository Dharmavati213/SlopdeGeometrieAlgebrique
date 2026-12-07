/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Smooth.Basic
import SGA.Foundations.GroupScheme.HomDeformation
import SGA.Foundations.GroupScheme.LawLifting

/-!
# Lifting group laws of affine schemes along a thickening

Let `𝔞 ⊆ J` be ideals of a ring `R` with `J 𝔞 = 0`. Let `B` be an `R`-algebra, and suppose that `X = Spec B` has a group law over `R / 𝔞`:
for every `R`-algebra `D` with `𝔞 D = 0`, a group structure on `Hom(B, D)`, compatible with homomorphisms (`law`).

* `LawDeformation.lie`: the Lie algebra of this group, with values in `D ⊗ 𝔞`, for an algebra `D` over `R / J`.
* `LawDeformation.lawData`: on flat `R`-algebras, the functor `X` is formally principal homogeneous under the Lie algebra, over the
  functor `C ↦ X(C / 𝔞 C)`.
* `LawDeformation.lawOfComul`: every homomorphism `B → B ⊗ B` which lifts the group law modulo `𝔞` is an admissible law.

## References

* SGA 3, Exposé III, 0.8 and 3.1–3.2.
-/

universe u

open CategoryTheory Opposite TensorProduct AffOver

namespace GroupPoints

variable {R : Type u} [CommRing R]

lemma redMap_id (𝔞 : Ideal R) (C : Type u) [CommRing C] [Algebra R C] : redMap 𝔞 (AlgHom.id R C) = AlgHom.id R _ :=
  AlgHom.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The functor `C ↦ Hom(B, C)`. -/
def homFun (B : Type u) [CommRing B] [Algebra R B] : (AffOver R)ᵒᵖ ⥤ Type u where
  obj U := B →ₐ[R] alg U
  map f := ↾fun x ↦ (algHom f).comp x
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An algebra `D` with `𝔞 D = 0`. -/
def Killed (𝔞 : Ideal R) (D : Type u) [CommRing D] [Algebra R D] : Prop := ∀ a ∈ 𝔞, algebraMap R D a = 0

/-- The object defined by an algebra with `𝔞 D = 0`. -/
def kObj {𝔞 : Ideal R} {D : Type u} [CommRing D] [Algebra R D] (hD : Killed 𝔞 D) : (killedBy R 𝔞).FullSubcategoryᵒᵖ :=
  op ⟨op (CommAlgCat.of R D), hD⟩

/-- The map defined by a homomorphism of algebras. -/
def kMap {𝔞 : Ideal R} {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] {hD : Killed 𝔞 D}
    {hD' : Killed 𝔞 D'} (φ : D →ₐ[R] D') : kObj hD ⟶ kObj hD' := (ObjectProperty.homMk (CommAlgCat.ofHom φ).op).op

lemma Killed.mono {𝔞 J : Ideal R} (h : 𝔞 ≤ J) {D : Type u} [CommRing D] [Algebra R D] (hD : Killed J D) : Killed 𝔞 D :=
  fun a ha ↦ hD a (h ha)

lemma killed_quot (J : Ideal R) (C : Type u) [CommRing C] [Algebra R C] : Killed J (C ⧸ extIdeal J C) :=
  killedBy_quot J C

lemma Killed.tsz {𝔞 : Ideal R} {D : Type u} [CommRing D] [Algebra R D] (hD : Killed 𝔞 D) (V : Type u) [AddCommGroup V]
    [Module R V] : Killed 𝔞 (Tsz D (D ⊗[R] V)) := fun a ha ↦
  TrivSqZeroExt.ext (hD a ha) rfl

lemma Killed.fibre {𝔞 : Ideal R} {C₀ C₁ C₂ : Type u} [CommRing C₀] [Algebra R C₀] [CommRing C₁] [Algebra R C₁] [CommRing C₂]
    [Algebra R C₂] {f₁ : C₁ →ₐ[R] C₀} {f₂ : C₂ →ₐ[R] C₀} (h₁ : Killed 𝔞 C₁) (h₂ : Killed 𝔞 C₂) :
    Killed 𝔞 (fibre f₁ f₂) := fun a ha ↦ Subtype.ext (Prod.ext (h₁ a ha) (h₂ a ha))

namespace LawDeformation

variable {𝔞 : Ideal R} {B : Type u} [CommRing B] [Algebra R B]

variable (law : LawLiftingData.GroupLaw (incl 𝔞 ⋙ homFun B))

/-- The group of points with values in an algebra `D` with `𝔞 D = 0`. -/
def P (_ : LawLiftingData.GroupLaw (incl 𝔞 ⋙ homFun B)) {D : Type u} [CommRing D] [Algebra R D] (_ : Killed 𝔞 D) : Type u :=
  B →ₐ[R] D

instance {D : Type u} [CommRing D] [Algebra R D] (hD : Killed 𝔞 D) : Group (P law hD) := law.grp (kObj hD)

section Points

variable {D D' D'' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] [CommRing D''] [Algebra R D'']
  {hD : Killed 𝔞 D} {hD' : Killed 𝔞 D'} {hD'' : Killed 𝔞 D''}

variable {law}

/-- A point, as a homomorphism of algebras. -/
def hom (x : P law hD) : B →ₐ[R] D := x

variable (law hD) in
/-- The point defined by a homomorphism of algebras. -/
def mk (x : B →ₐ[R] D) : P law hD := x

@[simp] lemma hom_mk (x : B →ₐ[R] D) : hom (mk law hD x) = x := rfl

@[simp] lemma mk_hom (x : P law hD) : mk law hD (hom x) = x := rfl

lemma hom_injective : Function.Injective (hom : P law hD → (B →ₐ[R] D)) := fun _ _ h ↦ h

/-- The map on points. -/
def mp (φ : D →ₐ[R] D') : P law hD →* P law hD' :=
  MonoidHom.mk' (fun x ↦ mk law hD' (φ.comp (hom x))) fun x y ↦ law.map_mul (kMap (hD := hD) (hD' := hD') φ) x y

lemma hom_mp (φ : D →ₐ[R] D') (x : P law hD) : hom (mp (hD' := hD') φ x) = φ.comp (hom x) := rfl

lemma mp_mp (φ : D →ₐ[R] D') (ψ : D' →ₐ[R] D'') (x : P law hD) :
    mp (hD' := hD'') ψ (mp (hD' := hD') φ x) = mp (ψ.comp φ) x := rfl

lemma mp_id (x : P law hD) : mp (AlgHom.id R D) x = x := rfl

lemma mp_redMap_id {C : Type u} [CommRing C] [Algebra R C] (x : P law (killed_quot 𝔞 C)) :
    mp (redMap 𝔞 (AlgHom.id R C)) x = x := by
  rw [redMap_id, mp_id]

lemma mp_redMap_comp {C C' C'' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] [CommRing C''] [Algebra R C'']
    (φ : C →ₐ[R] C') (ψ : C' →ₐ[R] C'') (x : P law (killed_quot 𝔞 C)) :
    (mp (redMap 𝔞 (ψ.comp φ)) x : P law (killed_quot 𝔞 C'')) =
      mp (redMap 𝔞 ψ) (mp (hD' := killed_quot 𝔞 C') (redMap 𝔞 φ) x) := by
  rw [mp_mp, redMap_comp_redMap]

end Points

variable {J : Ideal R} (hJ : 𝔞 ≤ J) (V : Type u) [AddCommGroup V] [Module R V]

section Lie

variable {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']

/-- The Lie algebra of the group with values in `D ⊗ V`. -/
def lie (hD : Killed 𝔞 D) : Subgroup (P law (hD.tsz V)) := (mp (hD' := hD) (tszFst R D (D ⊗[R] V))).ker

variable {law V}

lemma mem_lie {hD : Killed 𝔞 D} {x : P law (hD.tsz V)} : x ∈ lie law V hD ↔ mp (hD' := hD) (tszFst R D (D ⊗[R] V)) x = 1 :=
  MonoidHom.mem_ker

/-- The action of points on the Lie algebra by conjugation. -/
def conj {hD : Killed 𝔞 D} (g : P law hD) : lie law V hD →* lie law V hD where
  toFun x := ⟨mp (tszInl R D (D ⊗[R] V)) g * x.1 * (mp (tszInl R D (D ⊗[R] V)) g)⁻¹,
    (MonoidHom.normal_ker _).conj_mem _ x.2 _⟩
  map_one' := Subtype.ext (by
    change mp (tszInl R D (D ⊗[R] V)) g * 1 * (mp (tszInl R D (D ⊗[R] V)) g)⁻¹ = 1
    rw [mul_one, mul_inv_cancel])
  map_mul' x y := Subtype.ext (by
    change _ * (x.1 * y.1) * _ = _ * x.1 * _ * (_ * y.1 * _)
    simp only [mul_assoc, inv_mul_cancel_left])

lemma conj_coe {hD : Killed 𝔞 D} (g : P law hD) (x : lie law V hD) :
    (conj g x).1 = mp (tszInl R D _) g * x.1 * (mp (tszInl R D _) g)⁻¹ := rfl

lemma conj_one {hD : Killed 𝔞 D} (x : lie law V hD) : conj 1 x = x :=
  Subtype.ext (by rw [conj_coe, map_one, one_mul, inv_one, mul_one])

lemma conj_mul {hD : Killed 𝔞 D} (g h : P law hD) (x : lie law V hD) : conj (g * h) x = conj g (conj h x) :=
  Subtype.ext (by simp only [conj_coe, map_mul, mul_inv_rev, mul_assoc])

/-- The map on Lie algebras. -/
noncomputable def lieMp {hD : Killed 𝔞 D} {hD' : Killed 𝔞 D'} (φ : D →ₐ[R] D') : lie law V hD →* lie law V hD' where
  toFun x := ⟨mp (tszBase V φ) x.1, by
    have h : mp (hD' := hD') (tszFst R D' (D' ⊗[R] V)) (mp (hD' := hD'.tsz V) (tszBase V φ) x.1) =
        mp φ (mp (hD' := hD) (tszFst R D (D ⊗[R] V)) x.1) :=
      congrArg (fun ψ ↦ mp (hD' := hD') ψ x.1) (tszFst_comp_tszMap φ _ (baseMap_smul φ))
    rw [mem_lie, h, mem_lie.mp x.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma lieMp_coe {hD : Killed 𝔞 D} {hD' : Killed 𝔞 D'} (φ : D →ₐ[R] D') (x : lie law V hD) :
    (lieMp (hD' := hD') φ x).1 = mp (tszBase V φ) x.1 := rfl

lemma lieMp_id {hD : Killed 𝔞 D} (x : lie law V hD) : lieMp (AlgHom.id R D) x = x := Subtype.ext (by
  rw [lieMp_coe, tszBase_id, mp_id])

lemma lieMp_comp {D'' : Type u} [CommRing D''] [Algebra R D''] {hD : Killed 𝔞 D} {hD' : Killed 𝔞 D'} {hD'' : Killed 𝔞 D''}
    (φ : D →ₐ[R] D') (ψ : D' →ₐ[R] D'') (x : lie law V hD) :
    lieMp (hD' := hD'') (ψ.comp φ) x = lieMp ψ (lieMp (hD' := hD') φ x) := Subtype.ext (by
  rw [lieMp_coe, lieMp_coe, lieMp_coe, mp_mp, tszBase_comp])

lemma lieMp_conj {hD : Killed 𝔞 D} {hD' : Killed 𝔞 D'} (φ : D →ₐ[R] D') (g : P law hD) (x : lie law V hD) :
    lieMp (hD' := hD') φ (conj g x) = conj (mp φ g) (lieMp φ x) := by
  refine Subtype.ext ?_
  rw [lieMp_coe, conj_coe, conj_coe, lieMp_coe, map_mul, map_mul, map_inv, mp_mp, mp_mp, tszBase_comp_tszInl]

/-- Multiplication by a point `s` on the Lie algebra: the points of the ring `D ⊕ (D ⊗ V)` over `s`. If `t`, `t'` are two points of the Lie
algebra, the derivation of `t t' s` is the sum of those of `t s` and `t' s`. -/
lemma snd_mul_mul {hD : Killed 𝔞 D} (t t' : lie law V hD) (s : P law hD) (b : B) :
    (hom (t.1 * t'.1 * mp (hD' := hD.tsz V) (tszInl R D _) s) b).snd =
      (hom (t.1 * mp (hD' := hD.tsz V) (tszInl R D _) s) b).snd + (hom (t'.1 * mp (hD' := hD.tsz V) (tszInl R D _) s) b).snd := by
  let N := D ⊗[R] V
  have hE : Killed 𝔞 (fibre (tszFst R D N) (tszFst R D N)) := (hD.tsz V).fibre (hD.tsz V)
  let z : P law hE := mp (tszLeft R D N) t.1 * mp (tszRight R D N) t'.1 *
    mp ((tszLeft R D N).comp (tszInl R D N)) s
  have e₀ (x : lie law V hD) : mp (hD' := hD.tsz V) ((tszInl R D N).comp (tszFst R D N)) x.1 = 1 := by
    rw [← mp_mp (hD' := hD), mem_lie.mp x.2, map_one]
  have e₁ : mp (hD' := hD.tsz V) (fibreFst (tszFst R D N) (tszFst R D N)) z = t.1 * mp (tszInl R D N) s := by
    have a₁ : mp (hD' := hD.tsz V) (fibreFst (tszFst R D N) (tszFst R D N)) (mp (hD' := hE) (tszLeft R D N) t.1) = t.1 := rfl
    have a₂ : mp (hD' := hD.tsz V) (fibreFst (tszFst R D N) (tszFst R D N)) (mp (hD' := hE) (tszRight R D N) t'.1) =
        mp ((tszInl R D N).comp (tszFst R D N)) t'.1 := rfl
    have a₃ : mp (hD' := hD.tsz V) (fibreFst (tszFst R D N) (tszFst R D N))
        (mp (hD' := hE) ((tszLeft R D N).comp (tszInl R D N)) s) = mp (tszInl R D N) s := rfl
    rw [map_mul, map_mul, a₁, a₂, a₃, e₀, mul_one]
  have e₂ : mp (hD' := hD.tsz V) (fibreSnd (tszFst R D N) (tszFst R D N)) z = t'.1 * mp (tszInl R D N) s := by
    have a₁ : mp (hD' := hD.tsz V) (fibreSnd (tszFst R D N) (tszFst R D N)) (mp (hD' := hE) (tszLeft R D N) t.1) =
        mp ((tszInl R D N).comp (tszFst R D N)) t.1 := rfl
    have a₂ : mp (hD' := hD.tsz V) (fibreSnd (tszFst R D N) (tszFst R D N)) (mp (hD' := hE) (tszRight R D N) t'.1) = t'.1 := rfl
    have a₃ : mp (hD' := hD.tsz V) (fibreSnd (tszFst R D N) (tszFst R D N))
        (mp (hD' := hE) ((tszLeft R D N).comp (tszInl R D N)) s) = mp (tszInl R D N) s := rfl
    rw [map_mul, map_mul, a₁, a₂, a₃, e₀, one_mul]
  have e₃ : mp (hD' := hD.tsz V) tszSum z = t.1 * t'.1 * mp (tszInl R D N) s := by
    have a₁ : mp (hD' := hD.tsz V) tszSum (mp (hD' := hE) (tszLeft R D N) t.1) = t.1 := by
      rw [mp_mp, tszSum_comp_tszLeft, mp_id]
    have a₂ : mp (hD' := hD.tsz V) tszSum (mp (hD' := hE) (tszRight R D N) t'.1) = t'.1 := by
      rw [mp_mp, tszSum_comp_tszRight, mp_id]
    have a₃ : mp (hD' := hD.tsz V) tszSum (mp (hD' := hE) ((tszLeft R D N).comp (tszInl R D N)) s) = mp (tszInl R D N) s := by
      rw [mp_mp, ← AlgHom.comp_assoc, tszSum_comp_tszLeft, AlgHom.id_comp]
    rw [map_mul, map_mul, a₁, a₂, a₃]
  rw [← e₁, ← e₂, ← e₃]
  exact TrivSqZeroExt.snd_add _ _

/-- The Lie algebra is commutative. -/
lemma lie_mul_comm {hD : Killed 𝔞 D} (t t' : lie law V hD) : t * t' = t' * t := by
  refine Subtype.ext (hom_injective (AlgHom.ext fun b ↦ TrivSqZeroExt.ext ?_ ?_))
  · have h (x : lie law V hD) : (hom x.1 b).fst = hom (1 : P law hD) b :=
      congr(hom $(mem_lie.mp x.2) b)
    exact (h (t * t')).trans (h (t' * t)).symm
  · have h (x y : lie law V hD) : (hom (x.1 * y.1) b).snd = (hom x.1 b).snd + (hom y.1 b).snd := by
      have := snd_mul_mul x y 1 b
      simpa only [map_one, mul_one] using this
    exact (h t t').trans ((add_comm _ _).trans (h t' t).symm)

/-- The Lie algebra is a commutative group. -/
@[reducible]
def lieCommGroup (hD : Killed 𝔞 D) : CommGroup (lie law V hD) :=
  { (inferInstance : Group (lie law V hD)) with mul_comm := lie_mul_comm }

end Lie

section Modules

variable {law V} in
lemma lieMp_redMap_id {C : Type u} [CommRing C] [Algebra R C] (x : lie law V (Killed.mono hJ (killed_quot J C))) :
    lieMp (redMap J (AlgHom.id R C)) x = x := by
  rw [redMap_id, lieMp_id]

variable {law V} in
lemma lieMp_redMap_comp {C C' C'' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] [CommRing C'']
    [Algebra R C''] (φ : C →ₐ[R] C') (ψ : C' →ₐ[R] C'') (x : lie law V (Killed.mono hJ (killed_quot J C))) :
    (lieMp (redMap J (ψ.comp φ)) x : lie law V (Killed.mono hJ (killed_quot J C''))) =
      lieMp (redMap J ψ) (lieMp (hD' := Killed.mono hJ (killed_quot J C')) (redMap J φ) x) := by
  rw [← redMap_comp_redMap, lieMp_comp]

/-- The group functor `X₀` on the algebras over `R / J`. -/
def gf₀ : (killedBy R J).FullSubcategoryᵒᵖ ⥤ GrpCat.{u} where
  obj D := GrpCat.of (P law (Killed.mono hJ D.unop.property))
  map f := GrpCat.ofHom (mp (algHomK f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `L₀`, `D ↦ Lie(X₀)(D, D ⊗ V)`, with the adjoint action of `X₀`. -/
noncomputable def lieData₀ : GModuleData.{u} (gf₀ law hJ) where
  obj D := Additive (lie law V (Killed.mono hJ D.unop.property))
  addCommGroup D := letI := lieCommGroup (law := law) (V := V) (Killed.mono hJ D.unop.property); Additive.addCommGroup
  res f := MonoidHom.toAdditive (lieMp (algHomK f))
  res_id _ x := congrArg Additive.ofMul (lieMp_id x.toMul)
  res_comp f g x := congrArg Additive.ofMul (lieMp_comp (algHomK f) (algHomK g) x.toMul)
  act _ x := MonoidHom.toAdditive (conj x)
  act_one _ l := congrArg Additive.ofMul (conj_one l.toMul)
  act_mul _ x y l := congrArg Additive.ofMul (conj_mul x y l.toMul)
  res_act f x l := congrArg Additive.ofMul (lieMp_conj (algHomK f) x l.toMul)

/-- The functor `L₀` as a module over `X₀`. -/
noncomputable def lieModule₀ : GModule.{u} (intFunctor _) (gf₀ law hJ) := (lieData₀ law hJ V).toGModule

variable (R) in
/-- The affine schemes over `Spec R` which are flat over `Spec R`. -/
def flatAlg : ObjectProperty (AffOver R) := fun U ↦ Module.Flat R U.unop

/-- The algebra of an object. -/
abbrev algF (U : (flatAlg R).FullSubcategoryᵒᵖ) : CommAlgCat.{u} R := U.unop.obj.unop

/-- The homomorphism of algebras of a map. -/
abbrev algHomF {U U' : (flatAlg R).FullSubcategoryᵒᵖ} (f : U ⟶ U') : algF U →ₐ[R] algF U' := f.unop.hom.unop.hom

instance (U : (flatAlg R).FullSubcategoryᵒᵖ) : Module.Flat R (algF U) := U.unop.property

/-- The group functor `C ↦ X(C / 𝔞 C)` on flat algebras. -/
def gfQuot : (flatAlg R).FullSubcategoryᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (P law (killed_quot 𝔞 (algF U)))
  map f := GrpCat.ofHom (mp (redMap 𝔞 (algHomF f)))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun x ↦ mp_redMap_id x)
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x ↦ mp_redMap_comp (algHomF f) (algHomF g) x)

/-- The map `X(C / 𝔞 C) → X(C / J C)`. -/
def toZero (C : Type u) [CommRing C] [Algebra R C] : P law (killed_quot 𝔞 C) →* P law (Killed.mono hJ (killed_quot J C)) :=
  mp (trans C hJ)

lemma toZero_natural {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
    (x : P law (killed_quot 𝔞 C)) : toZero law hJ C' (mp (redMap 𝔞 φ) x) = mp (redMap J φ) (toZero law hJ C x) := by
  rw [toZero, toZero, mp_mp, mp_mp, trans_comp_redMap]

/-- The functor `C ↦ Lie(X₀)(C / J C, (C / J C) ⊗ V)` on flat algebras, with the action of `C ↦ X(C / 𝔞 C)`. -/
noncomputable def lieDataFlat : GModuleData.{u} (gfQuot law) where
  obj U := Additive (lie law V (Killed.mono hJ (killed_quot J (algF U))))
  addCommGroup U := letI := lieCommGroup (law := law) (V := V) (Killed.mono hJ (killed_quot J (algF U))); Additive.addCommGroup
  res f := MonoidHom.toAdditive (lieMp (redMap J (algHomF f)))
  res_id _ x := congrArg Additive.ofMul (lieMp_redMap_id hJ x.toMul)
  res_comp f g x := congrArg Additive.ofMul (lieMp_redMap_comp hJ (algHomF f) (algHomF g) x.toMul)
  act U x := MonoidHom.toAdditive (conj (toZero law hJ (algF U) x))
  act_one U l := congrArg Additive.ofMul
    ((congrArg (fun g ↦ conj g l.toMul) (map_one (toZero law hJ (algF U)))).trans (conj_one l.toMul))
  act_mul U x y l := congrArg Additive.ofMul
    ((congrArg (fun g ↦ conj g l.toMul) (map_mul (toZero law hJ (algF U)) x y)).trans (conj_mul _ _ l.toMul))
  res_act f x l := congrArg Additive.ofMul ((lieMp_conj (redMap J (algHomF f)) _ l.toMul).trans
    (congrArg (fun g ↦ conj g (lieMp (redMap J (algHomF f)) l.toMul)) (toZero_natural law hJ (algHomF f) x).symm))

/-- The functor `C ↦ Lie(X₀)(C / J C, (C / J C) ⊗ V)` as a module over `C ↦ X(C / 𝔞 C)`. -/
noncomputable def lieModuleFlat : GModule.{u} (intFunctor _) (gfQuot law) := (lieDataFlat law hJ V).toGModule

/-- The functor `X` on flat algebras. -/
def homFlat (B : Type u) [CommRing B] [Algebra R B] : (flatAlg R).FullSubcategoryᵒᵖ ⥤ Type u := (flatAlg R).ι.op ⋙ homFun B

end Modules

section Action

variable {V} (T : ThickeningModule ⊥ 𝔞 J V)

/-- The isomorphism `C / ⊥ C → C`. -/
def quotBot (C : Type u) [CommRing C] [Algebra R C] : (C ⧸ extIdeal (⊥ : Ideal R) C) →ₐ[R] C :=
  Ideal.Quotient.liftₐ _ (AlgHom.id R C) fun x hx ↦ by
    rw [extIdeal, Ideal.map_bot, Ideal.mem_bot] at hx
    exact hx

lemma quotBot_red (C : Type u) [CommRing C] [Algebra R C] (c : C) : quotBot (R := R) C (red ⊥ C c) = c := rfl

lemma quotBot_injective (C : Type u) [CommRing C] [Algebra R C] : Function.Injective (quotBot (R := R) C) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact congrArg _ h

/-- The map `(C / J C) ⊗ V → C` with image `𝔞 C`. -/
def κ₀ (C : Type u) [CommRing C] [Algebra R C] : SqZeroMap (red J C) ((C ⧸ extIdeal J C) ⊗[R] V) where
  κ := (quotBot (R := R) C).toRingHom.toAddMonoidHom.comp (T.κ C).toAddMonoidHom
  smul c n := by
    have h := T.κ_smul C (red ⊥ C c) n
    exact (congrArg (quotBot C) h).trans (map_mul _ _ _)
  mul n n' := by
    have h := T.κ_mul C n n'
    exact (map_mul (quotBot C) _ _).symm.trans ((congrArg (quotBot C) h).trans (map_zero _))

lemma κ₀_apply (C : Type u) [CommRing C] [Algebra R C] (n : (C ⧸ extIdeal J C) ⊗[R] V) :
    (κ₀ T C).κ n = quotBot C (T.κ C n) := rfl

lemma κ₀_injective (C : Type u) [CommRing C] [Algebra R C] [Module.Flat R C] : Function.Injective (κ₀ T C).κ :=
  (quotBot_injective C).comp (T.κ_injective C)

lemma red_eq_zero_iff (C : Type u) [CommRing C] [Algebra R C] (c : C) : red 𝔞 C c = 0 ↔ ∃ n, (κ₀ T C).κ n = c := by
  rw [show red 𝔞 C c = trans C T.le (red ⊥ C c) from rfl, T.trans_eq_zero_iff]
  exact exists_congr fun n ↦ ⟨fun h ↦ congrArg (quotBot C) h, fun h ↦ quotBot_injective C h⟩

lemma red_κ₀ (C : Type u) [CommRing C] [Algebra R C] (n : (C ⧸ extIdeal J C) ⊗[R] V) : red 𝔞 C ((κ₀ T C).κ n) = 0 :=
  (red_eq_zero_iff T C _).mpr ⟨n, rfl⟩

lemma redJ_κ₀ (C : Type u) [CommRing C] [Algebra R C] (n : (C ⧸ extIdeal J C) ⊗[R] V) : red J C ((κ₀ T C).κ n) = 0 := by
  exact (congrArg (trans C T.le') (red_κ₀ T C n)).trans (map_zero _)

lemma map_κ₀ {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
    (n : (C ⧸ extIdeal J C) ⊗[R] V) : φ ((κ₀ T C).κ n) = (κ₀ T C').κ (baseMap V (redMap J φ) n) := by
  rw [κ₀_apply, κ₀_apply, ← T.κ_natural]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (T.κ C n)
  rw [← hc]
  rfl

variable {law} {C : Type u} [CommRing C] [Algebra R C]

/-- The Lie algebra of `X₀` over `C / J C`. -/
abbrev Lie (law : LawLiftingData.GroupLaw (incl 𝔞 ⋙ homFun B)) (T : ThickeningModule ⊥ 𝔞 J V) (C : Type u) [CommRing C]
    [Algebra R C] : Subgroup (P law ((Killed.mono T.le' (killed_quot J C)).tsz V)) :=
  lie law V (Killed.mono T.le' (killed_quot J C))

variable (law) in
/-- The point of `X₀` defined by a point of `X`. -/
def zeroPt (x : B →ₐ[R] C) : P law (Killed.mono T.le' (killed_quot J C)) := mk law _ ((red J C).comp x)

/-- The product of a point of the Lie algebra and a point of `X₀`. -/
def transl (l : Lie law T C) (x : B →ₐ[R] C) : P law ((Killed.mono T.le' (killed_quot J C)).tsz V) :=
  l.1 * mp (tszInl R _ _) (zeroPt law T x)

lemma fst_transl (l : Lie law T C) (x : B →ₐ[R] C) (b : B) : (hom (transl T l x) b).fst = red J C (x b) := by
  have h : mp (hD' := Killed.mono T.le' (killed_quot J C)) (tszFst R _ _) (transl T l x) = zeroPt law T x := by
    rw [transl, map_mul, mem_lie.mp l.2, one_mul]
    rfl
  exact congr(hom $h b)

/-- The action of the Lie algebra on the points of `X`. -/
def act (l : Lie law T C) (x : B →ₐ[R] C) : B →ₐ[R] C :=
  (κ₀ T C).eval.comp (fibreLift (hom (transl T l x)) x (AlgHom.ext (fst_transl T l x)))

lemma act_apply (l : Lie law T C) (x : B →ₐ[R] C) (b : B) : act T l x b = x b + (κ₀ T C).κ (hom (transl T l x) b).snd := rfl

lemma red_comp_act (l : Lie law T C) (x : B →ₐ[R] C) : (red 𝔞 C).comp (act T l x) = (red 𝔞 C).comp x :=
  AlgHom.ext fun b ↦ by rw [AlgHom.comp_apply, act_apply, map_add, red_κ₀, add_zero]; rfl

lemma zeroPt_act (l : Lie law T C) (x : B →ₐ[R] C) : zeroPt law T (act T l x) = zeroPt law T x :=
  hom_injective (AlgHom.ext fun b ↦ by
    change red J C (act T l x b) = red J C (x b)
    rw [act_apply, map_add, redJ_κ₀, add_zero])

lemma act_one (x : B →ₐ[R] C) : act T (1 : Lie law T C) x = x := AlgHom.ext fun b ↦ by
  have h : transl T (1 : Lie law T C) x = mp (tszInl R _ _) (zeroPt law T x) := one_mul _
  have h' : (hom (transl T (1 : Lie law T C) x) b).snd = 0 := by rw [h]; rfl
  rw [act_apply, h', map_zero, add_zero]

lemma act_mul (l l' : Lie law T C) (x : B →ₐ[R] C) : act T (l * l') x = act T l (act T l' x) := AlgHom.ext fun b ↦ by
  have h : transl T l (act T l' x) = transl T l x := by rw [transl, zeroPt_act]; rfl
  have h' : (hom (transl T (l * l') x) b).snd = (hom (transl T l x) b).snd + (hom (transl T l' x) b).snd :=
    snd_mul_mul l l' (zeroPt law T x) b
  rw [act_apply, act_apply, act_apply, h, h', map_add]
  abel

lemma comp_act {C' : Type u} [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C') (l : Lie law T C) (x : B →ₐ[R] C) :
    φ.comp (act T l x) = act T (lieMp (redMap J φ) l : Lie law T C') (φ.comp x) := AlgHom.ext fun b ↦ by
  have h : mp (hD' := (Killed.mono T.le' (killed_quot J C')).tsz V) (tszBase V (redMap J φ)) (transl T l x) =
      transl T (lieMp (redMap J φ) l : Lie law T C') (φ.comp x) := by
    rw [transl, map_mul, mp_mp, tszBase_comp_tszInl]
    rfl
  have h' : (hom (transl T (lieMp (redMap J φ) l : Lie law T C') (φ.comp x)) b).snd =
      baseMap V (redMap J φ) (hom (transl T l x) b).snd := by
    rw [← h]
    exact snd_tszMap _ _ (baseMap_smul (redMap J φ)) _
  rw [act_apply, h', ← map_κ₀, AlgHom.comp_apply, act_apply, map_add]
  rfl

lemma act_injective [Module.Flat R C] (x : B →ₐ[R] C) : Function.Injective fun l : Lie law T C ↦ act T l x := by
  intro l l' h
  have h' : transl T l x = transl T l' x := hom_injective (AlgHom.ext fun b ↦ TrivSqZeroExt.ext
    ((fst_transl T l x b).trans (fst_transl T l' x b).symm) (κ₀_injective T C (add_left_cancel (congr($h b)))))
  exact Subtype.ext (mul_right_cancel h')

lemma exists_act [Module.Flat R C] (x y : B →ₐ[R] C) (h : (red 𝔞 C).comp x = (red 𝔞 C).comp y) :
    ∃ l : Lie law T C, act T l x = y := by
  let τ := (κ₀ T C).toTsz (κ₀_injective T C) (red_eq_zero_iff T C)
  let t : P law ((Killed.mono T.le' (killed_quot J C)).tsz V) := mk law _ (τ.comp (fibreLift x y h))
  have ht : mp (hD' := Killed.mono T.le' (killed_quot J C)) (tszFst R _ _) t = zeroPt law T x :=
    hom_injective (AlgHom.ext fun b ↦ (κ₀ T C).fst_toTsz (κ₀_injective T C) (red_eq_zero_iff T C) (fibreLift x y h b))
  have hl : t * (mp (tszInl R _ _) (zeroPt law T x))⁻¹ ∈ Lie law T C := by
    rw [mem_lie, map_mul, map_inv, ht]
    exact mul_inv_cancel _
  refine ⟨⟨_, hl⟩, AlgHom.ext fun b ↦ ?_⟩
  have h₁ : transl T ⟨_, hl⟩ x = t := inv_mul_cancel_right _ _
  rw [act_apply, h₁]
  refine (congrArg (x b + ·) ((κ₀ T C).κ_snd_toTsz (κ₀_injective T C) (red_eq_zero_iff T C) (fibreLift x y h b))).trans ?_
  exact add_sub_cancel _ _

/-- A section of `lieModuleFlat`, as a point of the Lie algebra. -/
def lval {U : (flatAlg R).FullSubcategoryᵒᵖ} (l : (lieModuleFlat law T.le' V).module.obj U) : Lie law T (algF U) :=
  Additive.toMul (show Additive (Lie law T (algF U)) from l)

/-- A point of the Lie algebra, as a section of `lieModuleFlat`. -/
def lmk {U : (flatAlg R).FullSubcategoryᵒᵖ} (l : Lie law T (algF U)) : (lieModuleFlat law T.le' V).module.obj U :=
  Additive.ofMul l

lemma lval_lmk {U : (flatAlg R).FullSubcategoryᵒᵖ} (l : Lie law T (algF U)) : lval T (lmk T l) = l := rfl

lemma lval_injective {U : (flatAlg R).FullSubcategoryᵒᵖ} :
    Function.Injective (lval T : (lieModuleFlat law T.le' V).module.obj U → Lie law T (algF U)) := fun _ _ h ↦ h

lemma lval_add {U : (flatAlg R).FullSubcategoryᵒᵖ} (l l' : (lieModuleFlat law T.le' V).module.obj U) :
    lval T (l + l') = lval T l * lval T l' := rfl

lemma lval_zero {U : (flatAlg R).FullSubcategoryᵒᵖ} : lval T (0 : (lieModuleFlat law T.le' V).module.obj U) = 1 := rfl

lemma lval_res {U U' : (flatAlg R).FullSubcategoryᵒᵖ} (f : U ⟶ U') (l : (lieModuleFlat law T.le' V).module.obj U) :
    lval T ((lieModuleFlat law T.le' V).module.restrictₛₗ f l) = lieMp (redMap J (algHomF f)) (lval T l) := rfl

lemma lval_smul {U : (flatAlg R).FullSubcategoryᵒᵖ} (g : (gfQuot law).obj U) (l : (lieModuleFlat law T.le' V).module.obj U) :
    lval T (g • l) = conj (toZero law T.le' (algF U) g) (lval T l) := rfl

/-- A section of the functor `X`, as a homomorphism of algebras. -/
def xval {U : (flatAlg R).FullSubcategoryᵒᵖ} (x : (homFlat B).obj U) : B →ₐ[R] algF U := x

/-- The action on sections. -/
def actF {U : (flatAlg R).FullSubcategoryᵒᵖ} (l : (lieModuleFlat law T.le' V).module.obj U) (x : (homFlat B).obj U) :
    (homFlat B).obj U := act T (lval T l) (xval x)

lemma xval_actF {U : (flatAlg R).FullSubcategoryᵒᵖ} (l : (lieModuleFlat law T.le' V).module.obj U) (x : (homFlat B).obj U) :
    xval (actF T l x) = act T (lval T l) (xval x) := rfl

lemma xval_injective {U : (flatAlg R).FullSubcategoryᵒᵖ} : Function.Injective (xval : (homFlat B).obj U → (B →ₐ[R] algF U)) :=
  fun _ _ h ↦ h

variable (law) in
/-- The reduction modulo `𝔞` of a section. -/
def pF {U : (flatAlg R).FullSubcategoryᵒᵖ} (x : (homFlat B).obj U) : (gfQuot law).obj U :=
  mk law (killed_quot 𝔞 (algF U)) ((red 𝔞 (algF U)).comp (xval x))

lemma pF_eq_iff {U : (flatAlg R).FullSubcategoryᵒᵖ} (x y : (homFlat B).obj U) :
    pF law x = pF law y ↔ (red 𝔞 (algF U)).comp (xval x) = (red 𝔞 (algF U)).comp (xval y) := Iff.rfl

lemma exists_actF {U : (flatAlg R).FullSubcategoryᵒᵖ} (x y : (homFlat B).obj U) (h : pF law x = pF law y) :
    ∃ l : (lieModuleFlat law T.le' V).module.obj U, actF T l x = y := by
  obtain ⟨l, hl⟩ := exists_act (law := law) (C := algF U) T (xval x) (xval y) ((pF_eq_iff x y).mp h)
  refine ⟨lmk T l, xval_injective ?_⟩
  rw [xval_actF, lval_lmk, hl]

lemma actF_injective {U : (flatAlg R).FullSubcategoryᵒᵖ} (x : (homFlat B).obj U) :
    Function.Injective fun l : (lieModuleFlat law T.le' V).module.obj U ↦ actF T l x := by
  intro l l' h
  have h' := congrArg xval h
  simp only [xval_actF] at h'
  exact lval_injective T (act_injective (law := law) (C := algF U) T (xval x) h')

variable (law) in
/-- On flat algebras, the functor `X` is formally principal homogeneous under the Lie algebra over `C ↦ X(C / 𝔞 C)`. -/
noncomputable def lawData : LawLiftingData (homFlat B) (gfQuot law) (lieModuleFlat law T.le' V) where
  p _ x := pF law x
  map_p _ _ := rfl
  act _ l x := actF T l x
  act_zero _ x := act_one T (xval x)
  act_add _ l l' x := act_mul T (lval T l) (lval T l') (xval x)
  map_act f l x := comp_act T (algHomF f) (lval T l) (xval x)
  p_act _ l x := (pF_eq_iff _ _).mpr (red_comp_act T (lval T l) (xval x))
  exists_act _ x y h := exists_actF T x y h
  act_injective _ x := actF_injective T x

end Action

section Comul

variable {V} (T : ThickeningModule ⊥ 𝔞 J V)

/-- The homomorphism `C' ⊗ B → C` defined by homomorphisms from `C'` and `B`. -/
def pairLift {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (f : C' →ₐ[R] C) (y : B →ₐ[R] C) :
    C' ⊗[R] B →ₐ[R] C :=
  Algebra.TensorProduct.lift f y fun _ _ ↦ Commute.all _ _

lemma pairLift_tmul {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (f : C' →ₐ[R] C) (y : B →ₐ[R] C)
    (c : C') (b : B) : pairLift f y (c ⊗ₜ b) = f c * y b := Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The composition law defined by a homomorphism `Δ : B → B ⊗ B`. -/
def comulOp (Δ : B →ₐ[R] B ⊗[R] B) {C : Type u} [CommRing C] [Algebra R C] (x y : B →ₐ[R] C) : B →ₐ[R] C :=
  (pairLift x y).comp Δ

lemma comp_pairLift {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
    (x y : B →ₐ[R] C) : φ.comp (pairLift x y) = pairLift (φ.comp x) (φ.comp y) :=
  Algebra.TensorProduct.ext' fun a b ↦ by
    rw [AlgHom.comp_apply, pairLift_tmul, pairLift_tmul, map_mul]
    rfl

lemma comp_comulOp (Δ : B →ₐ[R] B ⊗[R] B) {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
    (x y : B →ₐ[R] C) : φ.comp (comulOp Δ x y) = comulOp Δ (φ.comp x) (φ.comp y) := by
  rw [comulOp, comulOp, ← comp_pairLift, AlgHom.comp_assoc]

/-- The homomorphism `Δ` lifts the group law modulo `𝔞`. -/
def Lifts (Δ : B →ₐ[R] B ⊗[R] B) : Prop :=
  ∀ ⦃D : Type u⦄ [CommRing D] [Algebra R D] (hD : Killed 𝔞 D) (x y : P law hD), hom (x * y) = comulOp Δ (hom x) (hom y)

variable {law}

/-- It is enough to check that `Δ` lifts the group law for the two projections. -/
lemma lifts_of_red {Δ : B →ₐ[R] B ⊗[R] B}
    (h : hom (mk law (killed_quot 𝔞 (B ⊗[R] B)) ((red 𝔞 _).comp Algebra.TensorProduct.includeLeft) *
      mk law (killed_quot 𝔞 (B ⊗[R] B)) ((red 𝔞 _).comp Algebra.TensorProduct.includeRight)) = (red 𝔞 _).comp Δ) :
    Lifts law Δ := by
  intro D _ _ hD x y
  let φ : ((B ⊗[R] B) ⧸ extIdeal 𝔞 (B ⊗[R] B)) →ₐ[R] D := Ideal.Quotient.liftₐ _ (pairLift (hom x) (hom y)) fun c hc ↦ by
    have hle : extIdeal 𝔞 (B ⊗[R] B) ≤ RingHom.ker (pairLift (hom x) (hom y)) := Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      change pairLift (hom x) (hom y) (algebraMap R _ a) = 0
      rw [AlgHom.commutes]
      exact hD a ha
    exact hle hc
  have hφ : φ.comp (red 𝔞 _) = pairLift (hom x) (hom y) := rfl
  have e₁ : mp (hD' := hD) φ (mk law (killed_quot 𝔞 (B ⊗[R] B)) ((red 𝔞 _).comp Algebra.TensorProduct.includeLeft)) = x :=
    hom_injective (by
      rw [hom_mp, hom_mk, ← AlgHom.comp_assoc, hφ]
      exact AlgHom.ext fun b ↦ by
        refine (pairLift_tmul (hom x) (hom y) b 1).trans ?_
        rw [map_one, mul_one])
  have e₂ : mp (hD' := hD) φ (mk law (killed_quot 𝔞 (B ⊗[R] B)) ((red 𝔞 _).comp Algebra.TensorProduct.includeRight)) = y :=
    hom_injective (by
      rw [hom_mp, hom_mk, ← AlgHom.comp_assoc, hφ]
      exact AlgHom.ext fun b ↦ by
        refine (pairLift_tmul (hom x) (hom y) 1 b).trans ?_
        rw [map_one, one_mul])
  have h' := congrArg (fun z ↦ φ.comp z) h
  rw [← hom_mp (hD' := hD) φ, map_mul, e₁, e₂, ← AlgHom.comp_assoc, hφ] at h'
  exact h'

/-- If `B` is formally smooth, the group law lifts to a homomorphism `Δ : B → B ⊗ B`. -/
lemma exists_lifts [Algebra.FormallySmooth R B] (h𝔞 : 𝔞 * 𝔞 = ⊥) : ∃ Δ : B →ₐ[R] B ⊗[R] B, Lifts law Δ := by
  have hker : RingHom.ker (red 𝔞 (B ⊗[R] B)) ^ 2 = ⊥ := by
    have e : RingHom.ker (red 𝔞 (B ⊗[R] B)) = extIdeal 𝔞 (B ⊗[R] B) := Ideal.Quotient.mkₐ_ker R _
    rw [e, pow_two, ← Ideal.map_mul, h𝔞, Ideal.map_bot]
  obtain ⟨Δ, hΔ⟩ := Algebra.FormallySmooth.exists_lift (R := R) (A := B) (extIdeal 𝔞 (B ⊗[R] B)) ⟨2, by
    rw [pow_two, ← Ideal.map_mul, h𝔞, Ideal.map_bot]; rfl⟩
    (hom (mk law (killed_quot 𝔞 (B ⊗[R] B)) ((red 𝔞 _).comp Algebra.TensorProduct.includeLeft) *
      mk law (killed_quot 𝔞 (B ⊗[R] B)) ((red 𝔞 _).comp Algebra.TensorProduct.includeRight)))
  exact ⟨Δ, lifts_of_red hΔ.symm⟩

variable {Δ : B →ₐ[R] B ⊗[R] B} (hΔ : Lifts law Δ)

include hΔ in
lemma red_comulOp {𝔠 : Ideal R} (h : 𝔞 ≤ 𝔠) {C : Type u} [CommRing C] [Algebra R C] (x y : B →ₐ[R] C) :
    mk law (Killed.mono h (killed_quot 𝔠 C)) ((red 𝔠 C).comp (comulOp Δ x y)) =
      mk law (Killed.mono h (killed_quot 𝔠 C)) ((red 𝔠 C).comp x) * mk law _ ((red 𝔠 C).comp y) :=
  hom_injective (by rw [hΔ, hom_mk, hom_mk, hom_mk, comp_comulOp])

include hΔ in
/-- The law defined by `Δ` is admissible. -/
lemma comulOp_act {C : Type u} [CommRing C] [Algebra R C] (l l' : Lie law T C) (x y : B →ₐ[R] C) :
    comulOp Δ (act T l x) (act T l' y) = act T (l * conj (zeroPt law T x) l') (comulOp Δ x y) := by
  rw [act, act, ← comp_comulOp, act]
  congr 1
  refine AlgHom.ext fun b ↦ Subtype.ext (Prod.ext ?_ ?_)
  · have e : transl T (l * conj (zeroPt law T x) l') (comulOp Δ x y) = transl T l x * transl T l' y := by
      have hz : zeroPt law T (comulOp Δ x y) = zeroPt law T x * zeroPt law T y := red_comulOp hΔ T.le' x y
      rw [transl, hz, map_mul, transl, transl]
      change l.1 * (mp _ _ * l'.1 * (mp _ _)⁻¹) * _ = _
      simp only [mul_assoc, inv_mul_cancel_left]
    have h₁ := hΔ _ (transl T l x) (transl T l' y)
    rw [← e] at h₁
    refine Eq.trans ?_ (congr($h₁ b)).symm
    exact congr($(comp_comulOp Δ (fibreFst (tszFst R (C ⧸ extIdeal J C) ((C ⧸ extIdeal J C) ⊗[R] V)) (red J C)) (fibreLift _ x _)
      (fibreLift _ y _)) b)
  · exact congr($(comp_comulOp Δ (fibreSnd (tszFst R (C ⧸ extIdeal J C) ((C ⧸ extIdeal J C) ⊗[R] V)) (red J C)) (fibreLift _ x _)
      (fibreLift _ y _)) b)

lemma toZero_pF {U : (flatAlg R).FullSubcategoryᵒᵖ} (x : (homFlat B).obj U) :
    toZero law T.le' (algF U) (pF law x) = zeroPt law T (xval x) := rfl

/-- The admissible law defined by a homomorphism `Δ` which lifts the group law. -/
noncomputable def lawOfComul : (lawData law T).AdmissibleLaw where
  op U x y := (show (homFlat B).obj U from comulOp Δ (xval x) (xval y))
  map_op f x y := comp_comulOp Δ (algHomF f) (xval x) (xval y)
  p_op _ x y := red_comulOp hΔ le_rfl (xval x) (xval y)
  op_act _ l l' x y := comulOp_act T hΔ (lval T l) (lval T l') (xval x) (xval y)

end Comul

section Smooth

variable {V} (T : ThickeningModule ⊥ 𝔞 J V) {law}

/-- The product of copies of `Spec B`, as a flat algebra. -/
lemma exists_universal_power (B : Type u) [CommRing B] [Algebra R B] [Module.Flat R B] (n : ℕ) :
    ∃ (U : (flatAlg R).FullSubcategoryᵒᵖ) (x : Fin n → (B →ₐ[R] algF U)),
      ∀ (D : Type u) [CommRing D] [Algebra R D] (y : Fin n → (B →ₐ[R] D)), ∃! f : algF U →ₐ[R] D, ∀ i, f.comp (x i) = y i := by
  induction n with
  | zero =>
    refine ⟨op ⟨op (CommAlgCat.of R R), inferInstanceAs (Module.Flat R R)⟩, Fin.elim0, fun D _ _ y ↦
      ⟨Algebra.ofId R D, fun i ↦ i.elim0, fun f _ ↦ Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨U, x, hx⟩ := ih
    refine ⟨op ⟨op (CommAlgCat.of R (algF U ⊗[R] B)), inferInstanceAs (Module.Flat R (algF U ⊗[R] B))⟩,
      Fin.cons Algebra.TensorProduct.includeRight fun i ↦ Algebra.TensorProduct.includeLeft.comp (x i), fun D _ _ y ↦ ?_⟩
    obtain ⟨f, hf, hf'⟩ := hx D (Fin.tail y)
    refine ⟨pairLift f (y 0), fun i ↦ ?_, fun g hg ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact AlgHom.ext fun b ↦ by
          refine (pairLift_tmul f (y 0) 1 b).trans ?_
          rw [map_one, one_mul]
      · have h : (pairLift f (y 0)).comp Algebra.TensorProduct.includeLeft = f := AlgHom.ext fun c ↦ by
          refine (pairLift_tmul f (y 0) c 1).trans ?_
          rw [map_one, mul_one]
        refine Eq.trans ?_ (hf j)
        change ((pairLift f (y 0)).comp (Algebra.TensorProduct.includeLeft : algF U →ₐ[R] algF U ⊗[R] B)).comp (x j) = _
        rw [h]
    · have h₁ : g.comp Algebra.TensorProduct.includeLeft = f := hf' _ fun i ↦ hg i.succ
      have h₂ : g.comp Algebra.TensorProduct.includeRight = y 0 := hg 0
      refine Algebra.TensorProduct.ext' fun c b ↦ ?_
      rw [pairLift_tmul, ← h₁, ← h₂]
      change _ = g (c ⊗ₜ 1) * g (1 ⊗ₜ b)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- If `B` is formally smooth, the points of `X` modulo `𝔞` lift. -/
lemma exists_red_comp_eq [Algebra.FormallySmooth R B] (h𝔞 : 𝔞 * 𝔞 = ⊥) {C : Type u} [CommRing C] [Algebra R C]
    (y : B →ₐ[R] C ⧸ extIdeal 𝔞 C) : ∃ x : B →ₐ[R] C, (red 𝔞 C).comp x = y :=
  Algebra.FormallySmooth.exists_lift (R := R) (A := B) (extIdeal 𝔞 C) ⟨2, by
    rw [pow_two, ← Ideal.map_mul, h𝔞, Ideal.map_bot]; rfl⟩ y

lemma ThickeningModule.mul_self (T : ThickeningModule ⊥ 𝔞 J V) : 𝔞 * 𝔞 = ⊥ :=
  le_bot_iff.mp ((Ideal.mul_mono_left T.le').trans T.mul_le)

lemma pF_surjective [Algebra.FormallySmooth R B] (U : (flatAlg R).FullSubcategoryᵒᵖ) :
    Function.Surjective ((lawData law T).p U) := by
  intro y
  obtain ⟨x, hx⟩ := exists_red_comp_eq (ThickeningModule.mul_self T) (hom (show P law (killed_quot 𝔞 (algF U)) from y))
  exact ⟨x, hx⟩

/-- The comparison of the cohomology of `C ↦ X(C / 𝔞 C)` on flat algebras with the cohomology of `X₀`. -/
noncomputable def comparison : GModuleComparison (lieModuleFlat law T.le' V) (lieModule₀ law T.le' V) where
  β := (flatAlg R).ι.op ⋙ reduction J
  α U := toZero law T.le' (algF U)
  map_α f x := (toZero_natural law T.le' (algHomF f) x).symm
  θ _ := AddMonoidHom.id _
  map_θ _ _ := rfl
  θ_smul _ _ _ := rfl

theorem comparison_isGood [Algebra.FormallySmooth R B] [Module.Flat R B] : (comparison (law := law) T).IsGood := by
  intro n
  obtain ⟨U, x, hx⟩ := exists_universal_power (R := R) B n
  refine ⟨U, fun i ↦ mk law (killed_quot 𝔞 (algF U)) ((red 𝔞 (algF U)).comp (x i)), ?_, ?_, Function.bijective_id⟩
  · intro U' y
    let y' (i : Fin n) : P law (killed_quot 𝔞 (algF U')) := y i
    choose z hz using fun i ↦ exists_red_comp_eq (ThickeningModule.mul_self T) (hom (y' i))
    obtain ⟨f, hf, -⟩ := hx (algF U') z
    refine ⟨(ObjectProperty.homMk (CommAlgCat.ofHom f).op).op, funext fun i ↦ ?_⟩
    refine (hom_injective (law := law) (hD := killed_quot 𝔞 (algF U')) ?_ : _ = y' i)
    refine Eq.trans ?_ (hz i)
    rw [← hf i]
    rfl
  · intro D y
    let y' (i : Fin n) : P law (Killed.mono T.le' D.unop.property) := y i
    obtain ⟨f, hf, hf'⟩ := hx (algK D) fun i ↦ hom (y' i)
    refine ⟨(ObjectProperty.homMk (CommAlgCat.ofHom (kill D f)).op).op, funext fun i ↦ ?_, fun g hg ↦ ?_⟩
    · exact (hom_injective (law := law) (hD := Killed.mono T.le' D.unop.property) (hf i) : _ = y' i)
    · refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun c ↦ ?_))))
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have h := hf' ((algHomK g).comp (red J (algF U))) fun i ↦ congrArg (fun w : P law (Killed.mono T.le' D.unop.property) ↦ hom w)
        (congrFun hg i)
      exact congr($h c)

end Smooth

end LawDeformation

end GroupPoints
