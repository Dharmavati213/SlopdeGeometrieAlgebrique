/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.ImagesCokernels
import SGA.SGA3.ExposeX.InfinitesimalApplications

/-!
# SGA 3, Exposé IX, 2.8 b): monomorphisms and epimorphisms of groups of multiplicative type

* `exists_desc_of_fpqc`: the universal property of a faithfully flat and quasi-compact homomorphism, for homomorphisms.
* `exists_quotient_of_mono`: a subgroup of multiplicative type `H` of a group of multiplicative type and of finite type `G` is the kernel
  of a faithfully flat homomorphism to a group of multiplicative type `G / H`, and it is of finite type.
* 2.8 b): `mono_iff`, `epi_iff`, `isIso_iff`: in the category of groups of multiplicative type and of finite type, the monomorphisms
  (epimorphisms, isomorphisms) are the homomorphisms which are monomorphisms of schemes (faithfully flat, isomorphisms of schemes).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H K L : Grp (Over S)}

section Desc

/-- The points of the target of a faithfully flat and quasi-compact morphism lift, locally for the fpqc topology. -/
lemma exists_lift_fpqc {X Y T : Over S} (q : X ⟶ Y) [Flat q.left] [Surjective q.left] [QuasiCompact q.left] (y : T ⟶ Y) :
    ∃ (T' : Over S) (k : T' ⟶ T) (x : T' ⟶ X), Flat k.left ∧ Surjective k.left ∧ QuasiCompact k.left ∧ x ≫ q = k ≫ y := by
  let k : Over.mk (pullback.fst y.left q.left ≫ T.hom) ⟶ T := Over.homMk (pullback.fst y.left q.left)
  let x : Over.mk (pullback.fst y.left q.left ≫ T.hom) ⟶ X := Over.homMk (pullback.snd y.left q.left) (by
    change pullback.snd y.left q.left ≫ X.hom = pullback.fst y.left q.left ≫ T.hom
    rw [← Over.w q, ← Over.w y, pullback.condition_assoc])
  exact ⟨_, k, x, inferInstanceAs (Flat (pullback.fst y.left q.left)), inferInstanceAs (Surjective (pullback.fst y.left q.left)),
    inferInstanceAs (QuasiCompact (pullback.fst y.left q.left)), Over.OverMorphism.ext pullback.condition.symm⟩

/-- A faithfully flat and quasi-compact morphism is an epimorphism. -/
lemma epi_of_fpqc {X Y : Over S} (k : X ⟶ Y) [Flat k.left] [Surjective k.left] [QuasiCompact k.left] : Epi k :=
  ⟨fun _ _ h ↦ Over.OverMorphism.ext ((cancel_epi k.left).mp congr(($h).left))⟩

/-- The universal property of a faithfully flat and quasi-compact homomorphism `q : G ⟶ K`: homomorphisms `G ⟶ L` which are trivial on
the kernel of `q` factor uniquely through `q`. -/
theorem exists_desc_of_fpqc (q : G ⟶ K) [Flat q.hom.hom.left] [Surjective q.hom.hom.left] [QuasiCompact q.hom.hom.left] (f : G ⟶ L)
    (hf : ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), x ≫ q.hom.hom = 1 → x ≫ f.hom.hom = 1) : ∃ g : K ⟶ L, q ≫ g = f := by
  obtain ⟨N, i, hi⟩ := exists_isKernel q
  have hc := isFpqcCoequalizer_of_isKernel hi
  have hd : (G.X ◁ i.hom.hom ≫ μ[G.X]) ≫ f.hom.hom = fst G.X N.X ≫ f.hom.hom := by
    have e1 : G.X ◁ i.hom.hom ≫ μ[G.X] = fst G.X N.X * (snd G.X N.X ≫ i.hom.hom) := by
      rw [Hom.mul_def]
      congr 1
    rw [e1, MonObj.mul_comp, hf (snd G.X N.X ≫ i.hom.hom) (hi.comp_eq_one _), _root_.mul_one]
  obtain ⟨g, hg⟩ := hc.exists_fac f.hom.hom hd
  have hmul {T : Over S} (x y : T ⟶ K.X) : (x * y) ≫ g = (x ≫ g) * (y ≫ g) := by
    obtain ⟨T₁, k₁, x₁, _, _, _, h₁⟩ := exists_lift_fpqc q.hom.hom x
    obtain ⟨T₂, k₂, y₂, _, _, _, h₂⟩ := exists_lift_fpqc q.hom.hom (k₁ ≫ y)
    have e₁ := epi_of_fpqc k₁
    have e₂ := epi_of_fpqc k₂
    rw [← cancel_epi k₁, ← cancel_epi k₂]
    have hx : k₂ ≫ k₁ ≫ x = (k₂ ≫ x₁) ≫ q.hom.hom := by rw [Category.assoc, h₁]
    rw [← Category.assoc k₁, MonObj.comp_mul, ← Category.assoc k₂, MonObj.comp_mul, hx, ← h₂, ← MonObj.mul_comp, Category.assoc, hg,
      MonObj.mul_comp, MonObj.comp_mul, MonObj.comp_mul, reassoc_of% hx, hg, reassoc_of% h₂.symm, hg, Category.assoc]
  let φ : yonedaGrpObj K.X ⟶ yonedaGrpObj L.X :=
    { app T := GrpCat.ofHom (MonoidHom.mk' (M := T.unop ⟶ K.X) (G := T.unop ⟶ L.X) (fun x ↦ x ≫ g) hmul)
      naturality T T' k := by
        ext x
        exact Category.assoc k.unop (show T.unop ⟶ K.X from x) g }
  refine ⟨yonedaGrpFullyFaithful.preimage φ, Grp.hom_ext _ _ ?_⟩
  have h := yonedaGrpFullyFaithful.map_preimage (X := K) (Y := L) φ
  have h1 : 𝟙 K.X ≫ (yonedaGrpFullyFaithful.preimage (X := K) (Y := L) φ).hom.hom = 𝟙 K.X ≫ g :=
    congr(($(h).app (op K.X)).hom (𝟙 K.X))
  rw [Category.id_comp, Category.id_comp] at h1
  change q.hom.hom ≫ (yonedaGrpFullyFaithful.preimage (X := K) (Y := L) φ).hom.hom = f.hom.hom
  rw [h1, hg]

/-- Two faithfully flat and quasi-compact homomorphisms with the same kernel have isomorphic targets. -/
theorem exists_iso_of_fpqc (q : G ⟶ K) [Flat q.hom.hom.left] [Surjective q.hom.hom.left] [QuasiCompact q.hom.hom.left]
    (q' : G ⟶ L) [Flat q'.hom.hom.left] [Surjective q'.hom.hom.left] [QuasiCompact q'.hom.hom.left]
    (h : ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), x ≫ q.hom.hom = 1 ↔ x ≫ q'.hom.hom = 1) : ∃ e : K ≅ L, q ≫ e.hom = q' := by
  obtain ⟨a, ha⟩ := exists_desc_of_fpqc q q' fun T x ↦ (h x).mp
  obtain ⟨b, hb⟩ := exists_desc_of_fpqc q' q fun T x ↦ (h x).mpr
  have e1 := epi_of_fpqc q.hom.hom
  have e2 := epi_of_fpqc q'.hom.hom
  have e1' : Epi q := ⟨fun _ _ h ↦ Grp.hom_ext _ _ ((cancel_epi q.hom.hom).mp congr(($h).hom.hom))⟩
  have e2' : Epi q' := ⟨fun _ _ h ↦ Grp.hom_ext _ _ ((cancel_epi q'.hom.hom).mp congr(($h).hom.hom))⟩
  exact ⟨⟨a, b, by rw [← cancel_epi q, reassoc_of% ha, hb, Category.comp_id],
    by rw [← cancel_epi q', reassoc_of% hb, ha, Category.comp_id]⟩, ha⟩

end Desc

section Mono

set_option backward.isDefEq.respectTransparency.types false in
/-- IX.2.7, for a monomorphism: a subgroup of multiplicative type `H` of a group of multiplicative type and of finite type `G` is of
finite type, and it is the kernel of a faithfully flat and affine homomorphism from `G` to a group of multiplicative type and of finite
type (the quotient `G / H`). -/
theorem exists_quotient_of_mono (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G) [LocallyOfFiniteType G.X.hom] (h : H ⟶ G)
    [Mono h.hom.hom] : LocallyOfFiniteType H.X.hom ∧ ∃ (C : Grp (Over S)) (q : G ⟶ C), IsKernel h q ∧ IsMultiplicativeType C ∧
      LocallyOfFiniteType C.X.hom ∧ Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ IsAffineHom q.hom.hom.left := by
  obtain ⟨I, C, p, i, q, hpi, hi, hI, hC, hIft, hCft, p1, p2, p3, q1, q2, q3⟩ := exists_image_cokernel hH hG h
  have hmono : Mono p.hom.hom := by
    have : Mono (p.hom.hom ≫ i.hom.hom) := by
      have e : p.hom.hom ≫ i.hom.hom = h.hom.hom := congr(($hpi).hom.hom)
      rw [e]
      infer_instance
    exact mono_of_mono p.hom.hom i.hom.hom
  have hm' : Mono p.hom.hom.left := inferInstanceAs (Mono ((Over.forget S).map p.hom.hom))
  have : QuasiCompact p.hom.hom.left := inferInstance
  have hiso : IsIso p.hom.hom.left := Flat.isIso_of_surjective_of_mono p.hom.hom.left
  have : IsIso ((Over.forget S).map p.hom.hom) := hiso
  have hiso' : IsIso p.hom.hom := isIso_of_reflects_iso p.hom.hom (Over.forget S)
  let e : H ≅ I := Grp.mkIso' (asIso p.hom.hom)
  have he : e.hom ≫ i = h := Grp.hom_ext _ _ congr(($hpi).hom.hom)
  refine ⟨?_, C, q, ?_, hC, hCft, q1, q2, q3⟩
  · exact (hom_iff_of_iso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) e).mpr hIft
  · have e1 : e.hom.hom.hom ≫ i.hom.hom = h.hom.hom := congr(($he).hom.hom)
    refine IsKernel.of_points ?_ fun T x hx ↦ ?_
    · have h1 := hi.comp_eq_one e.hom.hom.hom
      rwa [e1] at h1
    · obtain ⟨y, hy⟩ := hi.exists_fac x hx
      refine ⟨y ≫ e.inv.hom.hom, ?_⟩
      have h2 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
      rw [← e1, Category.assoc, reassoc_of% h2, hy]

end Mono

section Category

/-- The category of groups of multiplicative type and of finite type over `S`. -/
abbrev FTMult (S : Scheme.{u}) := (ftMultiplicativeGroups S).FullSubcategory

variable {A B : FTMult S} (u : A ⟶ B)

lemma isCommMonObj_ftMult (A : FTMult S) : IsCommMonObj A.obj.X := A.property.1.isCommMonObj

attribute [local instance] isCommMonObj_ftMult

/-- IX.2.8 b): a homomorphism is a monomorphism in the category of groups of multiplicative type and of finite type iff it is a
monomorphism of schemes. -/
theorem mono_iff : Mono u ↔ Mono u.hom.hom.hom.left := by
  constructor
  · intro _
    have := B.property.2
    obtain ⟨K, i, hi⟩ := exists_isKernel u.hom
    have := A.property.2
    let K' : FTMult S := ⟨K, A.property.1.of_isKernel B.property.1 hi, B.property.1.locallyOfFiniteType_of_isKernel hi⟩
    let a : K' ⟶ A := (ftMultiplicativeGroups S).homMk i
    let b : K' ⟶ A := (ftMultiplicativeGroups S).homMk (1 : K ⟶ A.obj)
    have hab : a ≫ u = b ≫ u := by
      refine (ftMultiplicativeGroups S).hom_ext (Grp.hom_ext _ _ ?_)
      change i.hom.hom ≫ u.hom.hom.hom = (1 : K.X ⟶ A.obj.X) ≫ u.hom.hom.hom
      have h1 := hi.comp_eq_one (𝟙 K.X)
      rw [Category.id_comp] at h1
      rw [h1, MonObj.one_comp]
    have h2 : i.hom.hom = 1 := congrArg (fun w : K' ⟶ A ↦ w.hom.hom.hom) ((cancel_mono u).mp hab)
    have h3 : Mono u.hom.hom.hom := (GrpObj.mono_iff_kernel u.hom.hom.hom).mpr fun T x hx ↦ by
      obtain ⟨y, rfl⟩ := hi.exists_fac x hx
      rw [h2, MonObj.comp_one]
    exact inferInstanceAs (Mono ((Over.forget S).map u.hom.hom.hom))
  · intro h
    have : Mono ((Over.forget S).map u.hom.hom.hom) := h
    have h1 : Mono u.hom.hom.hom := (Over.forget S).mono_of_mono_map this
    exact ⟨fun a b hab ↦ (ftMultiplicativeGroups S).hom_ext (Grp.hom_ext _ _ ((cancel_mono u.hom.hom.hom).mp
      (congrArg (fun w : _ ⟶ B ↦ w.hom.hom.hom) hab)))⟩

/-- A homomorphism to a separated scheme between affine schemes is affine. -/
lemma isAffineHom_ftMult : IsAffineHom u.hom.hom.hom.left := by
  have := A.property.1.isAffineHom
  have := B.property.1.isAffineHom
  have h1 : u.hom.hom.hom.left ≫ B.obj.X.hom = A.obj.X.hom := Over.w u.hom.hom.hom
  have : IsAffineHom (u.hom.hom.hom.left ≫ B.obj.X.hom) := by rw [h1]; infer_instance
  exact IsAffineHom.of_comp _ B.obj.X.hom

set_option backward.isDefEq.respectTransparency.types false in
/-- IX.2.8 b): a homomorphism is an epimorphism in the category of groups of multiplicative type and of finite type iff it is faithfully
flat. -/
theorem epi_iff : Epi u ↔ Flat u.hom.hom.hom.left ∧ Surjective u.hom.hom.hom.left := by
  constructor
  · intro _
    have := B.property.2
    obtain ⟨I, C, p, i, q, hpi, hi, hI, hC, hIft, hCft, p1, p2, p3, q1, q2, q3⟩ :=
      exists_image_cokernel A.property.1 B.property.1 u.hom
    let C' : FTMult S := ⟨C, hC, hCft⟩
    have : IsCommMonObj C.X := hC.isCommMonObj
    let a : B ⟶ C' := (ftMultiplicativeGroups S).homMk q
    let b : B ⟶ C' := (ftMultiplicativeGroups S).homMk (1 : B.obj ⟶ C)
    have hiq : i.hom.hom ≫ q.hom.hom = 1 := by
      have h1 := hi.comp_eq_one (𝟙 I.X)
      rwa [Category.id_comp] at h1
    have hpi' : p.hom.hom ≫ i.hom.hom = u.hom.hom.hom := congr(($hpi).hom.hom)
    have hab : u ≫ a = u ≫ b := by
      refine (ftMultiplicativeGroups S).hom_ext (Grp.hom_ext _ _ ?_)
      change u.hom.hom.hom ≫ q.hom.hom = u.hom.hom.hom ≫ (1 : B.obj.X ⟶ C.X)
      rw [MonObj.comp_one, ← hpi', Category.assoc, hiq, MonObj.comp_one]
    have h2 : q.hom.hom = 1 := congrArg (fun w : B ⟶ C' ↦ w.hom.hom.hom) ((cancel_epi u).mp hab)
    obtain ⟨j, hj⟩ := hi.exists_fac (𝟙 B.obj.X) (by rw [h2, MonObj.comp_one])
    have := hi.mono_hom
    have hij : i.hom.hom ≫ j = 𝟙 _ := by rw [← cancel_mono i.hom.hom, Category.assoc, hj, Category.comp_id, Category.id_comp]
    have hii : IsIso i.hom.hom := ⟨j, hij, hj⟩
    have hii' : IsIso i.hom.hom.left := inferInstanceAs (IsIso ((Over.forget S).map i.hom.hom))
    rw [← hpi']
    exact ⟨inferInstanceAs (Flat (p.hom.hom.left ≫ i.hom.hom.left)), inferInstanceAs (Surjective (p.hom.hom.left ≫ i.hom.hom.left))⟩
  · rintro ⟨h1, h2⟩
    have := isAffineHom_ftMult u
    have h3 := epi_of_fpqc u.hom.hom.hom
    exact ⟨fun a b hab ↦ (ftMultiplicativeGroups S).hom_ext (Grp.hom_ext _ _ ((cancel_epi u.hom.hom.hom).mp
      (congrArg (fun w : A ⟶ _ ↦ w.hom.hom.hom) hab)))⟩

/-- IX.2.8 b): a homomorphism is an isomorphism in the category of groups of multiplicative type and of finite type iff it is an
isomorphism of schemes. -/
theorem isIso_iff : IsIso u ↔ IsIso u.hom.hom.hom.left := by
  constructor
  · intro _
    exact inferInstanceAs (IsIso (((ftMultiplicativeGroups S).ι ⋙ Grp.forget _ ⋙ Over.forget S).map u))
  · intro h
    have : IsIso ((Over.forget S).map u.hom.hom.hom) := h
    have h1 : IsIso u.hom.hom.hom := isIso_of_reflects_iso _ (Over.forget S)
    let e : A.obj ≅ B.obj := Grp.mkIso' (asIso u.hom.hom.hom)
    let e' : A ≅ B := (ftMultiplicativeGroups S).isoMk e
    have : u = e'.hom := (ftMultiplicativeGroups S).hom_ext (Grp.hom_ext _ _ rfl)
    rw [this]
    infer_instance

end Category

end SGA.SGA3.ExposeIX
