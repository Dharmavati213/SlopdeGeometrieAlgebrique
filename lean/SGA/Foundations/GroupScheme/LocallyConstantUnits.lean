/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import SGA.Foundations.GroupScheme.Diagonalizable
import SGA.Foundations.GroupScheme.GroupFunctorDual

/-!
# The pairing of a constant group and a diagonalizable group

Let `M` be a commutative group and `T` a scheme. A locally constant map `f : T → M` and a character
`χ : M → Γ(T, 𝒪_T)ˣ` define an invertible function on `T`, which is equal to `χ(m)` on the open and
closed subset where `f = m` (`Scheme.evalUnit`). This is the pairing between the constant group
`M_S` and the diagonalizable group `D_S(M)`.

* `unitsFunctor S`, `constantGroupFunctor S M`: the group functors `T ↦ Γ(T, 𝒪_T)ˣ` and
  `T ↦ {locally constant maps T → M}` on `S`-schemes.
* `constantPairing S M`: the pairing of `constantGroupFunctor S M` and `characterFunctor S M`.

## References

* SGA 3, Exposé VIII, 1.0–1.3.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

section Sections

variable {T : Scheme.{u}}

/-- The restriction of a global function to an open subset. -/
noncomputable def Scheme.res (V : T.Opens) : Γ(T, ⊤) →+* Γ(T, V) :=
  (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom

/-- Two functions which are equal in a neighbourhood of every point are equal. -/
lemma Scheme.res_ext {a b : Γ(T, ⊤)}
    (h : ∀ x : T, ∃ V : T.Opens, x ∈ V ∧ Scheme.res V a = Scheme.res V b) : a = b := by
  choose V hV h using h
  refine T.sheaf.eq_of_locally_eq' V ⊤ (fun x ↦ homOfLE le_top) (fun x _ ↦ ?_) a b h
  exact Opens.mem_iSup.mpr ⟨x, hV x⟩

lemma Scheme.res_res_of_le {V V' : T.Opens} (h : V' ≤ V) {a b : Γ(T, ⊤)}
    (hab : Scheme.res V a = Scheme.res V b) : Scheme.res V' a = Scheme.res V' b := by
  have e (c : Γ(T, ⊤)) :
      Scheme.res V' c = (T.presheaf.map (homOfLE h).op).hom (Scheme.res V c) := by
    change _ = ((T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) ≫
      (T.presheaf.map (homOfLE h).op)).hom c
    rw [← T.presheaf.map_comp]
    rfl
  rw [e, e, hab]

/-- Restriction to an open subset and pullback along a morphism. -/
lemma Scheme.res_appTop {T' : Scheme.{u}} (g : T' ⟶ T) (V : T.Opens) {a b : Γ(T, ⊤)}
    (hab : Scheme.res V a = Scheme.res V b) :
    Scheme.res (g ⁻¹ᵁ V) (g.appTop.hom a) = Scheme.res (g ⁻¹ᵁ V) (g.appTop.hom b) := by
  have e (c : Γ(T, ⊤)) :
      Scheme.res (g ⁻¹ᵁ V) (g.appTop.hom c) = (g.app V).hom (Scheme.res V c) := by
    change (g.appTop ≫ T'.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op).hom c =
      (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ g.app V).hom c
    rw [Scheme.Hom.naturality]
    rfl
  rw [e, e, hab]

end Sections

section EvalUnit

variable {M : Type u} {T : Scheme.{u}}

/-- The open subset where a locally constant map is equal to `m`. -/
def Scheme.level (f : LocallyConstant T M) (m : M) : T.Opens := ⟨f ⁻¹' {m}, f.isLocallyConstant _⟩

lemma Scheme.mem_level {f : LocallyConstant T M} {m : M} {x : T} :
    x ∈ Scheme.level f m ↔ f x = m := Iff.rfl

/-- The sections `s m`, for `m ∈ M`, define a function equal to `s m` where `f = m`. -/
lemma Scheme.exists_evalSection (f : LocallyConstant T M) (s : M → Γ(T, ⊤)) :
    ∃ a : Γ(T, ⊤), ∀ m, Scheme.res (Scheme.level f m) a = Scheme.res (Scheme.level f m) (s m) := by
  obtain ⟨a, ha, -⟩ := T.sheaf.existsUnique_gluing' (Scheme.level f) ⊤ (fun m ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.mpr ⟨f x, rfl⟩)
    (fun m ↦ Scheme.res (Scheme.level f m) (s m)) (fun m m' ↦ by
      by_cases h : m = m'
      · subst h
        rfl
      · have hbot : Scheme.level f m ⊓ Scheme.level f m' = ⊥ := by
          ext x
          simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Scheme.mem_level,
            Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl
          exact h
        have : Subsingleton Γ(T, Scheme.level f m ⊓ Scheme.level f m') := by
          rw [hbot]
          infer_instance
        exact @Subsingleton.elim _ this _ _)
  exact ⟨a, ha⟩

/-- The function equal to `s m` where `f = m`. -/
noncomputable def Scheme.evalSection (f : LocallyConstant T M) (s : M → Γ(T, ⊤)) : Γ(T, ⊤) :=
  (Scheme.exists_evalSection f s).choose

lemma Scheme.res_evalSection (f : LocallyConstant T M) (s : M → Γ(T, ⊤)) {m : M} {V : T.Opens}
    (hV : V ≤ Scheme.level f m) : Scheme.res V (Scheme.evalSection f s) = Scheme.res V (s m) :=
  Scheme.res_res_of_le hV ((Scheme.exists_evalSection f s).choose_spec m)

/-- A function which is equal to `s m` where `f = m` is `evalSection f s`. -/
lemma Scheme.eq_evalSection (f : LocallyConstant T M) (s : M → Γ(T, ⊤)) (a : Γ(T, ⊤))
    (h : ∀ m, Scheme.res (Scheme.level f m) a = Scheme.res (Scheme.level f m) (s m)) :
    a = Scheme.evalSection f s :=
  Scheme.res_ext fun x ↦ ⟨Scheme.level f (f x), rfl,
    (h (f x)).trans (Scheme.res_evalSection f s le_rfl).symm⟩

variable [CommGroup M]

/-- The invertible function equal to `χ(m)` where `f = m`, for a locally constant map `f : T → M`
and a character `χ : M → Γ(T, 𝒪_T)ˣ`. -/
noncomputable def Scheme.evalUnit (f : LocallyConstant T M) (χ : M →* Γ(T, ⊤)ˣ) : Γ(T, ⊤)ˣ where
  val := Scheme.evalSection f fun m ↦ (χ m : Γ(T, ⊤))
  inv := Scheme.evalSection f fun m ↦ ((χ m)⁻¹ : Γ(T, ⊤)ˣ)
  val_inv := Scheme.res_ext fun x ↦ ⟨Scheme.level f (f x), rfl, by
    rw [map_mul, Scheme.res_evalSection f _ le_rfl, Scheme.res_evalSection f _ le_rfl, ← map_mul,
      Units.mul_inv]⟩
  inv_val := Scheme.res_ext fun x ↦ ⟨Scheme.level f (f x), rfl, by
    rw [map_mul, Scheme.res_evalSection f _ le_rfl, Scheme.res_evalSection f _ le_rfl, ← map_mul,
      Units.inv_mul]⟩

lemma Scheme.res_evalUnit (f : LocallyConstant T M) (χ : M →* Γ(T, ⊤)ˣ) {m : M} {V : T.Opens}
    (hV : V ≤ Scheme.level f m) :
    Scheme.res V (Scheme.evalUnit f χ : Γ(T, ⊤)) = Scheme.res V (χ m : Γ(T, ⊤)) :=
  Scheme.res_evalSection f _ hV

/-- An invertible function which is locally equal to `χ(m)` where `f = m` is `evalUnit f χ`. -/
lemma Scheme.eq_evalUnit (f : LocallyConstant T M) (χ : M →* Γ(T, ⊤)ˣ) (a : Γ(T, ⊤)ˣ)
    (h : ∀ x : T, ∃ V : T.Opens, x ∈ V ∧ Scheme.res V (a : Γ(T, ⊤)) =
      Scheme.res V (χ (f x) : Γ(T, ⊤))) : a = Scheme.evalUnit f χ := by
  refine Units.ext (Scheme.res_ext fun x ↦ ?_)
  obtain ⟨V, hx, hV⟩ := h x
  refine ⟨V ⊓ Scheme.level f (f x), ⟨hx, rfl⟩, ?_⟩
  rw [Scheme.res_evalUnit f χ inf_le_right]
  exact Scheme.res_res_of_le inf_le_left hV

lemma Scheme.evalUnit_mul_left (f f' : LocallyConstant T M) (χ : M →* Γ(T, ⊤)ˣ) :
    Scheme.evalUnit (f * f') χ = Scheme.evalUnit f χ * Scheme.evalUnit f' χ := by
  refine (Scheme.eq_evalUnit (f * f') χ _ fun x ↦
    ⟨Scheme.level f (f x) ⊓ Scheme.level f' (f' x), ⟨rfl, rfl⟩, ?_⟩).symm
  rw [Units.val_mul, map_mul, Scheme.res_evalUnit f χ inf_le_left,
    Scheme.res_evalUnit f' χ inf_le_right, ← map_mul, ← Units.val_mul, ← map_mul]
  rfl

lemma Scheme.evalUnit_one_left (χ : M →* Γ(T, ⊤)ˣ) :
    Scheme.evalUnit (1 : LocallyConstant T M) χ = 1 := by
  refine (Scheme.eq_evalUnit 1 χ _ fun x ↦ ⟨⊤, trivial, ?_⟩).symm
  rw [show (1 : LocallyConstant T M) x = 1 from rfl, map_one]

lemma Scheme.evalUnit_mul_right (f : LocallyConstant T M) (χ χ' : M →* Γ(T, ⊤)ˣ) :
    Scheme.evalUnit f (χ * χ') = Scheme.evalUnit f χ * Scheme.evalUnit f χ' := by
  refine (Scheme.eq_evalUnit f (χ * χ') _ fun x ↦ ⟨Scheme.level f (f x), rfl, ?_⟩).symm
  rw [Units.val_mul, map_mul, Scheme.res_evalUnit f χ le_rfl, Scheme.res_evalUnit f χ' le_rfl,
    ← map_mul]
  rfl

lemma Scheme.evalUnit_one_right (f : LocallyConstant T M) :
    Scheme.evalUnit f (1 : M →* Γ(T, ⊤)ˣ) = 1 :=
  (Scheme.eq_evalUnit f 1 _ fun _ ↦ ⟨⊤, trivial, rfl⟩).symm

lemma Scheme.evalUnit_const (m : M) (χ : M →* Γ(T, ⊤)ˣ) :
    Scheme.evalUnit (LocallyConstant.const T m) χ = χ m :=
  (Scheme.eq_evalUnit _ χ _ fun _ ↦ ⟨⊤, trivial, rfl⟩).symm

/-- The pullback of a locally constant map along a morphism of schemes. -/
def Scheme.pullbackLocallyConstant {T' : Scheme.{u}} (g : T' ⟶ T) (f : LocallyConstant T M) :
    LocallyConstant T' M := f.comap ⟨g, g.continuous⟩

omit [CommGroup M] in
lemma Scheme.pullbackLocallyConstant_apply {T' : Scheme.{u}} (g : T' ⟶ T) (f : LocallyConstant T M)
    (x : T') : Scheme.pullbackLocallyConstant g f x = f (g x) := rfl

/-- The pullback of a character along a morphism of schemes. -/
noncomputable def Scheme.pullbackCharacter {T' : Scheme.{u}} (g : T' ⟶ T) (χ : M →* Γ(T, ⊤)ˣ) :
    M →* Γ(T', ⊤)ˣ := (Units.map (g.appTop.hom : Γ(T, ⊤) →* Γ(T', ⊤))).comp χ

lemma Scheme.appTop_evalUnit {T' : Scheme.{u}} (g : T' ⟶ T) (f : LocallyConstant T M)
    (χ : M →* Γ(T, ⊤)ˣ) :
    Units.map (g.appTop.hom : Γ(T, ⊤) →* Γ(T', ⊤)) (Scheme.evalUnit f χ) =
      Scheme.evalUnit (Scheme.pullbackLocallyConstant g f) (Scheme.pullbackCharacter g χ) := by
  refine Scheme.eq_evalUnit _ _ _ fun x ↦
    ⟨g ⁻¹ᵁ Scheme.level f (f (g x)), rfl, ?_⟩
  exact Scheme.res_appTop g _ (Scheme.res_evalUnit f χ le_rfl)

end EvalUnit

section Functors

variable (S : Scheme.{u}) (M : Type u) [CommGroup M]

/-- The group functor `T ↦ Γ(T, 𝒪_T)ˣ` on `S`-schemes, with values in commutative groups. -/
noncomputable def unitsFunctor : (Over S)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of Γ(T.unop.left, ⊤)ˣ
  map g := CommGrpCat.ofHom (Units.map (g.unop.left.appTop.hom : _ →* _))
  map_id T := by
    refine CommGrpCat.hom_ext (MonoidHom.ext fun a ↦ Units.ext ?_)
    simp
  map_comp f g := by
    refine CommGrpCat.hom_ext (MonoidHom.ext fun a ↦ Units.ext ?_)
    rfl

/-- The constant group functor `M_S`: it sends an `S`-scheme `T` to the group of locally constant
maps from `T` to `M`. -/
def constantGroupFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (LocallyConstant T.unop.left M)
  map g := GrpCat.ofHom
    { toFun f := Scheme.pullbackLocallyConstant g.unop.left f
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pairing of the constant group `M_S` and the diagonalizable group `D_S(M)` with values in the
multiplicative group: over `T`, it sends `(f, χ)` to the function which is equal to `χ(m)` where
`f = m`. -/
noncomputable def constantPairing :
    GroupPairing (constantGroupFunctor S M) (characterFunctor S M) (unitsFunctor S) where
  toHom T :=
    { toFun f :=
        { toFun χ := Scheme.evalUnit (T := T.unop.left) f χ
          map_one' := Scheme.evalUnit_one_right _
          map_mul' χ χ' := Scheme.evalUnit_mul_right _ χ χ' }
      map_one' := MonoidHom.ext fun χ ↦ Scheme.evalUnit_one_left χ
      map_mul' _ _ := MonoidHom.ext fun χ ↦ Scheme.evalUnit_mul_left _ _ χ }
  map_toHom g f χ := Scheme.appTop_evalUnit g.unop.left f χ

end Functors

end AlgebraicGeometry
