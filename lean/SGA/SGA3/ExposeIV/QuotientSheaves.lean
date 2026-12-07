/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Subsheaf
import SGA.Foundations.GroupScheme.GroupFunctor

/-!
# SGA 3, Exposé IV, 5.2: quotients of sheaves of groups

Let `F` and `F'` be presheaves of groups on a site. A homomorphism `φ : F ⟶ F'` is *locally surjective* if every section of `F'` comes locally from a section of `F`.
If `F` and `F'` are sheaves, then `F'` is the quotient of `F` by the kernel `H` of `φ`. So a quotient sheaf is not constructed here: it is a locally surjective
homomorphism.

* `IsLocal J K`: a subgroup functor `K` is a subsheaf.
* `preimage φ K'`, `localImage J φ K`: the two maps of 5.2.7.
* `subgroupCorrespondence`: 5.2.7, subsheaves of groups of `F` which contain `H` are the same as subsheaves of groups of `F'`; `isNormal_iff_of_correspondence`: normal
  ones correspond to normal ones.
* `exists_desc`: 5.2.5, the universal property of the quotient.
* `mem_preimage_localImage_iff`, `exists_localImage_quotient`: 5.2.8, `(L · H) / H ≅ L / (H ∩ L)`.
* `exists_quotient_quotient`: 5.2.9, `(F / H) / (K / H) ≅ F / K`.
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {F F' F'' : Cᵒᵖ ⥤ GrpCat.{w}}

/-- A subgroup functor is local if a section is in it as soon as it is locally in it. If `F` is a sheaf, this means that the subgroup functor is a sheaf. -/
def IsLocal (K : SubgroupFunctor F) : Prop :=
  ∀ ⦃U : C⦄ (x : F.obj (op U)) (R : Sieve U), R ∈ J U → (∀ ⦃V : C⦄ (f : V ⟶ U), R f → (F.map f.op).hom x ∈ K.obj (op V)) → x ∈ K.obj (op U)

/-- A subgroup functor of a sheaf is local iff it is a sheaf. -/
theorem isLocal_iff_isSheaf (hF : Presieve.IsSheaf J (F ⋙ forget GrpCat)) (K : SubgroupFunctor F) :
    IsLocal J K ↔ Presieve.IsSheaf J K.toSubfunctor.toFunctor := by
  rw [Subfunctor.isSheaf_iff _ hF]
  refine ⟨fun h U s hs ↦ h (U := U.unop) s _ hs fun V f hf ↦ hf, fun h U x R hR hx ↦ h (op U) x (J.superset_covering (fun V f hf ↦ hx f hf) hR)⟩

/-- The preimage of a subgroup functor. -/
def preimage (φ : F ⟶ F') (K' : SubgroupFunctor F') : SubgroupFunctor F where
  obj U := (K'.obj U).comap (φ.app U).hom
  map_mem {U V} f x hx := by
    have h := congr($(φ.naturality f).hom x)
    change (φ.app V).hom ((F.map f).hom x) ∈ K'.obj V
    refine (show (φ.app V).hom ((F.map f).hom x) = (F'.map f).hom ((φ.app U).hom x) from h) ▸ K'.map_mem f hx

lemma mem_preimage (φ : F ⟶ F') (K' : SubgroupFunctor F') {U : Cᵒᵖ} (x : F.obj U) : x ∈ (preimage φ K').obj U ↔ (φ.app U).hom x ∈ K'.obj U := Iff.rfl

lemma naturality_apply (φ : F ⟶ F') {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.obj U) : (φ.app V).hom ((F.map f).hom x) = (F'.map f).hom ((φ.app U).hom x) :=
  congr($(φ.naturality f).hom x)

lemma map_map_apply {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : F.obj (op U)) : (F.map g.op).hom ((F.map f.op).hom x) = (F.map (g ≫ f).op).hom x :=
  congr($((F.map_comp f.op g.op).symm).hom x)

/-- The sieve of the morphisms over which a section comes from a section of `K`. -/
def imageSieve (φ : F ⟶ F') (K : SubgroupFunctor F) {U : C} (y : F'.obj (op U)) : Sieve U where
  arrows V f := ∃ x ∈ K.obj (op V), (φ.app (op V)).hom x = (F'.map f.op).hom y
  downward_closed := by
    rintro V W f ⟨x, hx, h⟩ g
    exact ⟨(F.map g.op).hom x, K.map_mem g.op hx, by rw [naturality_apply, h, map_map_apply]⟩

/-- The local image of a subgroup functor: the sections which come locally from it. If `K` contains the kernel `H` of a locally surjective homomorphism, this is the
quotient `K / H`. -/
def localImage (φ : F ⟶ F') (K : SubgroupFunctor F) : SubgroupFunctor F' where
  obj U :=
    { carrier := {y : F'.obj U | imageSieve φ K (U := U.unop) y ∈ J U.unop}
      mul_mem' := fun {y y'} hy hy' ↦ by
        refine J.superset_covering ?_ (J.intersection_covering hy hy')
        rintro V f ⟨⟨x, hx, h⟩, ⟨x', hx', h'⟩⟩
        exact ⟨x * x', mul_mem hx hx', by rw [map_mul, map_mul, h, h']⟩
      one_mem' := by
        refine J.superset_covering (fun V f _ ↦ ⟨1, one_mem _, ?_⟩) (J.top_mem _)
        rw [map_one, map_one]
      inv_mem' := fun {y} hy ↦ by
        refine J.superset_covering ?_ hy
        rintro V f ⟨x, hx, h⟩
        exact ⟨x⁻¹, inv_mem hx, by rw [map_inv, map_inv, h]⟩ }
  map_mem {U V} f y hy := by
    refine J.superset_covering ?_ (J.pullback_stable f.unop hy)
    rintro W g ⟨x, hx, h⟩
    exact ⟨x, hx, h.trans (map_map_apply (F := F') f.unop g y).symm⟩

lemma mem_localImage (φ : F ⟶ F') (K : SubgroupFunctor F) {U : C} (y : F'.obj (op U)) :
    y ∈ (localImage J φ K).obj (op U) ↔ imageSieve φ K y ∈ J U := Iff.rfl

lemma map_mem_localImage (φ : F ⟶ F') (K : SubgroupFunctor F) {U : C} {x : F.obj (op U)} (hx : x ∈ K.obj (op U)) :
    (φ.app (op U)).hom x ∈ (localImage J φ K).obj (op U) := by
  rw [mem_localImage]
  exact J.superset_covering (fun V f _ ↦ ⟨(F.map f.op).hom x, K.map_mem f.op hx, naturality_apply φ f.op x⟩) (J.top_mem U)

/-- A local image is local. -/
lemma isLocal_localImage (φ : F ⟶ F') (K : SubgroupFunctor F) : IsLocal J (localImage J φ K) := by
  intro U y R hR hy
  rw [mem_localImage]
  refine J.transitive hR _ fun V f hf ↦ J.superset_covering ?_ (hy f hf)
  rintro W g ⟨x, hx, h⟩
  exact ⟨x, hx, h.trans (map_map_apply (F := F') f g y)⟩

/-- A preimage of a local subgroup functor is local. -/
lemma isLocal_preimage (φ : F ⟶ F') {K' : SubgroupFunctor F'} (hK' : IsLocal J K') : IsLocal J (preimage φ K') := fun _ x R hR hx ↦
  hK' _ R hR fun _ f hf ↦ (naturality_apply φ f.op x) ▸ hx f hf

/-- A preimage contains the kernel. -/
lemma ker_le_preimage (φ : F ⟶ F') (K' : SubgroupFunctor F') : SubgroupFunctor.ker φ ≤ preimage φ K' := fun U x hx ↦ by
  rw [mem_preimage, (SubgroupFunctor.mem_ker_obj φ U x).mp hx]
  exact one_mem _

/-- IV 5.2.7: `K = K' ×_{F'} F`, for a subsheaf `K` which contains the kernel. -/
theorem preimage_localImage (φ : F ⟶ F') {K : SubgroupFunctor F} (hK : IsLocal J K) (hker : SubgroupFunctor.ker φ ≤ K) : preimage φ (localImage J φ K) = K := by
  refine SubgroupFunctor.ext fun U ↦ Subgroup.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ map_mem_localImage J φ K (U := U.unop) hx⟩
  refine hK (U := U.unop) x _ hx fun V f hf ↦ ?_
  obtain ⟨z, hz, h⟩ := hf
  have h1 : ((F.map f.op).hom x) * z⁻¹ ∈ K.obj (op V) := hker (op V) (by
    rw [SubgroupFunctor.mem_ker_obj, map_mul, map_inv, h, naturality_apply]
    exact mul_inv_cancel _)
  have h2 := mul_mem h1 hz
  rwa [inv_mul_cancel_right] at h2

/-- IV 5.2.7: `K'` is the image of its preimage, for a subsheaf `K'` of the quotient. -/
theorem localImage_preimage (φ : F ⟶ F') [Presheaf.IsLocallySurjective J φ] {K' : SubgroupFunctor F'} (hK' : IsLocal J K') : localImage J φ (preimage φ K') = K' := by
  refine SubgroupFunctor.ext fun U ↦ Subgroup.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · refine hK' (U := U.unop) y _ hy fun V f hf ↦ ?_
    obtain ⟨z, hz, h⟩ := hf
    exact h ▸ hz
  · refine J.superset_covering ?_ (Presheaf.imageSieve_mem J φ y)
    rintro V f ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rw [mem_preimage]
    exact (show (φ.app (op V)).hom x = (F'.map f.op).hom y from hx) ▸ K'.map_mem f.op hy

lemma localImage_mono (φ : F ⟶ F') {K₁ K₂ : SubgroupFunctor F} (h : K₁ ≤ K₂) : localImage J φ K₁ ≤ localImage J φ K₂ := fun U y hy ↦ by
  refine J.superset_covering ?_ hy
  rintro V f ⟨x, hx, h'⟩
  exact ⟨x, h (op V) hx, h'⟩

lemma preimage_mono (φ : F ⟶ F') {K₁ K₂ : SubgroupFunctor F'} (h : K₁ ≤ K₂) : preimage φ K₁ ≤ preimage φ K₂ := fun U _ hx ↦ h U hx

/-- IV 5.2.7: let `φ : F ⟶ F'` be a locally surjective homomorphism with kernel `H` (so `F' = F / H`). The subsheaves of groups of `F` which contain `H` correspond to the
subsheaves of groups of `F'`, by `K ↦ K / H` and `K' ↦ K' ×_{F'} F`. ("Subsheaf" is `IsLocal`; see `isLocal_iff_isSheaf`.) -/
def subgroupCorrespondence (φ : F ⟶ F') [Presheaf.IsLocallySurjective J φ] :
    {K : SubgroupFunctor F // IsLocal J K ∧ SubgroupFunctor.ker φ ≤ K} ≃o {K' : SubgroupFunctor F' // IsLocal J K'} where
  toFun K := ⟨localImage J φ K.1, isLocal_localImage J φ K.1⟩
  invFun K' := ⟨preimage φ K'.1, isLocal_preimage J φ K'.2, ker_le_preimage φ K'.1⟩
  left_inv K := Subtype.ext (preimage_localImage J φ K.2.1 K.2.2)
  right_inv K' := Subtype.ext (localImage_preimage J φ K'.2)
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ localImage_mono J φ h⟩
    have h1 := preimage_mono φ (show localImage J φ K₁.1 ≤ localImage J φ K₂.1 from h)
    rw [preimage_localImage J φ K₁.2.1 K₁.2.2, preimage_localImage J φ K₂.2.1 K₂.2.2] at h1
    exact h1

lemma isNormal_preimage (φ : F ⟶ F') {K' : SubgroupFunctor F'} (h : K'.IsNormal) : (preimage φ K').IsNormal := fun U ↦ by
  exact Subgroup.Normal.comap (h U) _

/-- The local image of a normal subgroup functor is normal, if the homomorphism is locally surjective. -/
lemma isNormal_localImage (φ : F ⟶ F') [Presheaf.IsLocallySurjective J φ] {K : SubgroupFunctor F} (h : K.IsNormal) : (localImage J φ K).IsNormal := by
  refine fun U ↦ ⟨fun y hy g ↦ ?_⟩
  refine J.superset_covering ?_ (J.intersection_covering hy (Presheaf.imageSieve_mem J φ g))
  rintro V f ⟨⟨x, hx, h1⟩, ⟨z, h2⟩⟩
  refine ⟨z * x * z⁻¹, (h (op V)).conj_mem x hx z, ?_⟩
  have h2' : (φ.app (op V)).hom z = (F'.map f.op).hom g := h2
  rw [map_mul, map_mul, map_inv, h1, h2', map_mul, map_mul, map_inv]

/-- IV 5.2.7, last sentence: invariant subsheaves of groups correspond to invariant subsheaves of groups. -/
theorem isNormal_iff_of_correspondence (φ : F ⟶ F') [Presheaf.IsLocallySurjective J φ]
    (K : {K : SubgroupFunctor F // IsLocal J K ∧ SubgroupFunctor.ker φ ≤ K}) : (subgroupCorrespondence J φ K).1.IsNormal ↔ K.1.IsNormal := by
  refine ⟨fun h ↦ ?_, fun h ↦ isNormal_localImage J φ h⟩
  have h1 := isNormal_preimage φ h
  change (preimage φ (localImage J φ K.1)).IsNormal at h1
  rwa [preimage_localImage J φ K.2.1 K.2.2] at h1

/-- IV 5.2.8: let `L` be a subgroup functor of `F`. The group `L · H` is the preimage of the image of `L`: a section is in it iff it is locally a product of a section
of `H` and a section of `L`. -/
theorem mem_preimage_localImage_iff (φ : F ⟶ F') (L : SubgroupFunctor F) {U : C} (x : F.obj (op U)) :
    x ∈ (preimage φ (localImage J φ L)).obj (op U) ↔
      ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ h ∈ (SubgroupFunctor.ker φ).obj (op V), ∃ l ∈ L.obj (op V), (F.map f.op).hom x = h * l := by
  rw [mem_preimage, mem_localImage]
  refine ⟨fun hx ↦ ⟨_, hx, ?_⟩, ?_⟩
  · rintro V f ⟨l, hl, h⟩
    refine ⟨(F.map f.op).hom x * l⁻¹, ?_, l, hl, (inv_mul_cancel_right _ _).symm⟩
    rw [SubgroupFunctor.mem_ker_obj, map_mul, map_inv, h, naturality_apply]
    exact mul_inv_cancel _
  · rintro ⟨R, hR, h⟩
    refine J.superset_covering (fun V f hf ↦ ?_) hR
    obtain ⟨a, ha, l, hl, e⟩ := h f hf
    refine ⟨l, hl, ?_⟩
    rw [← naturality_apply, e, map_mul, (SubgroupFunctor.mem_ker_obj φ _ _).mp ha, one_mul]

/-- The homomorphism from a subgroup functor to its local image. -/
def toLocalImage (φ : F ⟶ F') (L : SubgroupFunctor F) : L.toPresheaf ⟶ (localImage J φ L).toPresheaf where
  app U := GrpCat.ofHom (((φ.app U).hom.comp (L.obj U).subtype).codRestrict ((localImage J φ L).obj U) fun x ↦ map_mem_localImage J φ L (U := U.unop) x.2)
  naturality U V f := by
    ext x
    exact Subtype.ext (naturality_apply φ f x.1)

/-- IV 5.2.8: the image of `L` in `F' = F / H` is the quotient of `L` by `H ∩ L`: the homomorphism from `L` to its image is locally surjective, and its kernel is the
intersection of `L` with `H`. (With `L` replaced by `L · H`, which has the same image, this is `(L · H) / H ≅ L / (H ∩ L)`.) -/
theorem exists_localImage_quotient (φ : F ⟶ F') (L : SubgroupFunctor F) :
    Presheaf.IsLocallySurjective J (toLocalImage J φ L) ∧ (∀ (U : Cᵒᵖ) (x : L.obj U), x ∈ (SubgroupFunctor.ker (toLocalImage J φ L)).obj U ↔
      x.1 ∈ (SubgroupFunctor.ker φ).obj U) ∧ localImage J φ (preimage φ (localImage J φ L)) = localImage J φ L := by
  refine ⟨⟨fun {U} s ↦ ?_⟩, fun U x ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := s
    refine J.superset_covering ?_ hy
    rintro V f ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  · exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  · refine le_antisymm (fun U y hy ↦ ?_) (localImage_mono J φ fun U x hx ↦ map_mem_localImage J φ L (U := U.unop) hx)
    refine isLocal_localImage J φ L (U := U.unop) y _ hy fun V f hf ↦ ?_
    obtain ⟨z, hz, h⟩ := hf
    exact h ▸ hz

section Descent

variable {J}

/-- IV 5.2.5: the universal property of the quotient. Let `φ : F ⟶ F'` be locally surjective and `χ : F ⟶ F''` a homomorphism to a sheaf of groups, whose kernel contains
the kernel of `φ`. Then `χ` factors through `φ`, in one way. -/
theorem exists_desc (φ : F ⟶ F') [Presheaf.IsLocallySurjective J φ] (χ : F ⟶ F'') (hF'' : Presieve.IsSheaf J (F'' ⋙ forget GrpCat))
    (hker : SubgroupFunctor.ker φ ≤ SubgroupFunctor.ker χ) : ∃! ψ : F' ⟶ F'', φ ≫ ψ = χ := by
  have hwd {U : C} {x x' : F.obj (op U)} (h : (φ.app (op U)).hom x = (φ.app (op U)).hom x') : (χ.app (op U)).hom x = (χ.app (op U)).hom x' := by
    have h1 : x * x'⁻¹ ∈ (SubgroupFunctor.ker φ).obj (op U) := by
      rw [SubgroupFunctor.mem_ker_obj, map_mul, map_inv, h, mul_inv_cancel]
    have h2 := (SubgroupFunctor.mem_ker_obj χ _ _).mp (hker _ h1)
    rwa [map_mul, map_inv, mul_inv_eq_one] at h2
  have hsep {U : C} {z z' : F''.obj (op U)} {R : Sieve U} (hR : R ∈ J U)
      (h : ∀ ⦃V : C⦄ (f : V ⟶ U), R f → (F''.map f.op).hom z = (F''.map f.op).hom z') : z = z' := (hF''.isSeparated R hR).ext h
  have hex {U : C} (y : F'.obj (op U)) : ∃ z : F''.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (x : F.obj (op V)),
      (φ.app (op V)).hom x = (F'.map f.op).hom y → (F''.map f.op).hom z = (χ.app (op V)).hom x := by
    let R := Presheaf.imageSieve φ y
    have hR : R ∈ J U := Presheaf.imageSieve_mem J φ y
    let t : Presieve.FamilyOfElements (F'' ⋙ forget GrpCat) R.arrows := fun V f hf ↦ (χ.app (op V)).hom hf.choose
    have ht : t.Compatible := by
      intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ e
      change (F''.map g₁.op).hom ((χ.app (op V₁)).hom hf₁.choose) = (F''.map g₂.op).hom ((χ.app (op V₂)).hom hf₂.choose)
      rw [← naturality_apply, ← naturality_apply]
      refine hwd ?_
      have e₁ : (φ.app (op V₁)).hom hf₁.choose = (F'.map f₁.op).hom y := hf₁.choose_spec
      have e₂ : (φ.app (op V₂)).hom hf₂.choose = (F'.map f₂.op).hom y := hf₂.choose_spec
      rw [naturality_apply, naturality_apply, e₁, e₂, map_map_apply, map_map_apply, e]
    obtain ⟨z, hz, -⟩ := hF'' R hR t ht
    refine ⟨z, fun V f x hx ↦ ?_⟩
    have hf : R f := ⟨x, hx⟩
    refine (hz f hf).trans (hwd ?_)
    exact (show (φ.app (op V)).hom hf.choose = (F'.map f.op).hom y from hf.choose_spec).trans hx.symm
  choose z hz using fun (U : C) (y : F'.obj (op U)) ↦ hex y
  have hzφ {U : C} (x : F.obj (op U)) : z U ((φ.app (op U)).hom x) = (χ.app (op U)).hom x := by
    have h1 := hz U ((φ.app (op U)).hom x) (𝟙 U) x (by
      rw [op_id, F'.map_id]
      rfl)
    rw [op_id, F''.map_id] at h1
    exact h1
  have hzmul {U : C} (y y' : F'.obj (op U)) : z U (y * y') = z U y * z U y' := by
    refine hsep (J.intersection_covering (Presheaf.imageSieve_mem J φ y) (Presheaf.imageSieve_mem J φ y')) ?_
    rintro V f ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩
    rw [map_mul, hz U y f x hx, hz U y' f x' hx', hz U (y * y') f (x * x'), map_mul]
    rw [map_mul, map_mul]
    exact congrArg₂ _ hx hx'
  have hznat {U V : C} (g : V ⟶ U) (y : F'.obj (op U)) : z V ((F'.map g.op).hom y) = (F''.map g.op).hom (z U y) := by
    refine hsep (J.pullback_stable g (Presheaf.imageSieve_mem J φ y)) ?_
    rintro W f ⟨x, hx⟩
    rw [map_map_apply, hz U y (f ≫ g) x hx, hz V _ f x]
    rw [map_map_apply]
    exact hx
  refine ⟨{ app := fun U ↦ GrpCat.ofHom (MonoidHom.mk' (z U.unop) hzmul), naturality := fun U V g ↦ ?_ }, ?_, fun ψ hψ ↦ ?_⟩
  · ext y
    exact hznat g.unop y
  · ext U x
    exact hzφ x
  · ext U y
    refine hsep (U := U.unop) (Presheaf.imageSieve_mem J φ y) ?_
    rintro V f ⟨x, hx⟩
    have hx' : (φ.app (op V)).hom x = (F'.map f.op).hom y := hx
    refine Eq.trans ?_ (hz U.unop y f x hx').symm
    have h1 : (ψ.app (op V)).hom ((φ.app (op V)).hom x) = (χ.app (op V)).hom x := congr(($hψ).app (op V) x)
    rw [← h1, hx', naturality_apply]

/-- IV 5.2.9, if the bigger group is invariant: let `φ : F ⟶ F'` and `χ : F ⟶ F''` be locally surjective, with kernels `H ≤ K` (so `F' = F / H` and `F'' = F / K`), where
`F''` is a sheaf. Then `F''` is the quotient of `F'` by `K / H`. (SGA also has the case that `H` is invariant in `K`, and `K` not in `F`.) -/
theorem exists_quotient_quotient (φ : F ⟶ F') [Presheaf.IsLocallySurjective J φ] (χ : F ⟶ F'') [Presheaf.IsLocallySurjective J χ]
    (hF'' : Presieve.IsSheaf J (F'' ⋙ forget GrpCat)) (hker : SubgroupFunctor.ker φ ≤ SubgroupFunctor.ker χ) :
    ∃ ψ : F' ⟶ F'', φ ≫ ψ = χ ∧ Presheaf.IsLocallySurjective J ψ ∧ SubgroupFunctor.ker ψ = localImage J φ (SubgroupFunctor.ker χ) := by
  obtain ⟨ψ, hψ, -⟩ := exists_desc φ χ hF'' hker
  have hψ' {U : C} (x : F.obj (op U)) : (ψ.app (op U)).hom ((φ.app (op U)).hom x) = (χ.app (op U)).hom x := congr(($hψ).app (op U) x)
  refine ⟨ψ, hψ, ⟨fun {U} s ↦ ?_⟩, SubgroupFunctor.ext fun U ↦ Subgroup.ext fun y ↦ ?_⟩
  · refine J.superset_covering ?_ (Presheaf.imageSieve_mem J χ s)
    rintro V f ⟨x, hx⟩
    exact ⟨(φ.app (op V)).hom x, (hψ' x).trans hx⟩
  · rw [SubgroupFunctor.mem_ker_obj]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · refine J.superset_covering ?_ (Presheaf.imageSieve_mem J φ y)
      rintro V f ⟨x, hx⟩
      have hx' : (φ.app (op V)).hom x = (F'.map f.op).hom y := hx
      refine ⟨x, ?_, hx'⟩
      rw [SubgroupFunctor.mem_ker_obj, ← hψ', hx', naturality_apply]
      rw [show (ψ.app (op U.unop)).hom y = 1 from hy, map_one]
    · refine (hF''.isSeparated _ hy).ext ?_
      rintro V f ⟨x, hx, h⟩
      change (F''.map f.op).hom ((ψ.app (op U.unop)).hom y) = (F''.map f.op).hom 1
      rw [← naturality_apply, ← h, hψ', (SubgroupFunctor.mem_ker_obj χ _ _).mp hx, map_one]

end Descent

end SGA.SGA3.ExposeIV
