/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceChangeOfBase

/-!
# SGA 1, Exposé XIII, 4.5.3: the fibres of `π₁^L(X/S, g)`

Let `o` be a section of `f : X ⟶ S`. If the sequences of XIII 4.3 are exact at two geometric points of the section, the groups `π₁^L` of the two fibres are
isomorphic, with the actions of `π₁(S)`.

* `nonempty_path`: two geometric points of a connected scheme are joined by a path (for XIII 2.10).
* `FundamentalGroup.mapPath`: the image of a path (an isomorphism of fibre functors) by a morphism.
* `exists_proLQuotient_equiv`: the group theory.
* `exists_path_compatible`: a path between two points of the section which respects the section.
* `exists_proLQuotient_equiv_of_section`: XIII 4.5.3, the fibre at another point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Paths

variable {X S : Scheme.{u}} {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂]

/-- The image of a path by a morphism. A path is an isomorphism of fibre functors. -/
noncomputable def FundamentalGroup.mapPath (f : X ⟶ S) {x₁ : Spec (.of Ω₁) ⟶ X} {x₂ : Spec (.of Ω₂) ⟶ X}
    (γ : ExposeV.FEt.fiber Ω₁ x₁ ≅ ExposeV.FEt.fiber Ω₂ x₂) : ExposeV.FEt.fiber Ω₁ (x₁ ≫ f) ≅ ExposeV.FEt.fiber Ω₂ (x₂ ≫ f) :=
  (fiberPullbackIso f x₁).symm ≪≫ Functor.isoWhiskerLeft (ExposeV.FEt.pullback f) γ ≪≫ fiberPullbackIso f x₂

/-- The maps of fundamental groups respect the change of base point along a path. -/
lemma FundamentalGroup.map_conjAut (f : X ⟶ S) {x₁ : Spec (.of Ω₁) ⟶ X} {x₂ : Spec (.of Ω₂) ⟶ X}
    (γ : ExposeV.FEt.fiber Ω₁ x₁ ≅ ExposeV.FEt.fiber Ω₂ x₂) (σ : FundamentalGroup x₁) :
    FundamentalGroup.map f x₂ (γ.conjAut σ) = (FundamentalGroup.mapPath f γ).conjAut (FundamentalGroup.map f x₁ σ) := by
  rw [FundamentalGroup.map_eq_autHom, FundamentalGroup.map_eq_autHom]
  have h₁ : autHom (ExposeV.FEt.pullback f) (fiberPullbackIso f x₁) σ =
      (fiberPullbackIso f x₁).symm ≪≫ Functor.isoWhiskerLeft (ExposeV.FEt.pullback f) σ ≪≫ fiberPullbackIso f x₁ := rfl
  have h₂ : autHom (ExposeV.FEt.pullback f) (fiberPullbackIso f x₂) (γ.conjAut σ) =
      (fiberPullbackIso f x₂).symm ≪≫ Functor.isoWhiskerLeft (ExposeV.FEt.pullback f) (γ.conjAut σ) ≪≫ fiberPullbackIso f x₂ := rfl
  rw [h₁, h₂, Iso.conjAut_apply, Iso.conjAut_apply, FundamentalGroup.mapPath]
  ext E : 3
  simp

/-- **XIII 2.10, a path exists**: two geometric points of a connected scheme are joined by a path. (This is the path `π₁₂` in the definition of the
specialization map `specializationMap`, where the scheme `X` over the strict localization is connected.) -/
theorem nonempty_path [IsSepClosed Ω₁] [IsSepClosed Ω₂] [ConnectedSpace X] (x₁ : Spec (.of Ω₁) ⟶ X) (x₂ : Spec (.of Ω₂) ⟶ X) :
    Nonempty (ExposeV.FEt.fiber Ω₁ x₁ ≅ ExposeV.FEt.fiber Ω₂ x₂) :=
  ExposeV.nonempty_iso_of_fiberFunctor _ _

end Paths

section Groups

variable {L : Set ℕ} {N₁ N₂ G₁ G₂ Γ₁ Γ₂ : Type*} [Group N₁] [Group N₂] [Group G₁] [Group G₂] [Group Γ₁] [Group Γ₂] [TopologicalSpace N₁]
  [TopologicalSpace N₂] [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]

/-- Let `1 → N₁^L → G₁' → Γ₁ → 1` and `1 → N₂^L → G₂' → Γ₂ → 1` be exact, with sections. If the two maps `G → Γ` are isomorphic, with their sections, then the
groups `N₁^L` and `N₂^L` are isomorphic, with the actions of `Γ₁` and `Γ₂`. -/
theorem exists_proLQuotient_equiv {j₁ : N₁ →* G₁} {p₁ : G₁ →* Γ₁} {j₂ : N₂ →* G₂} {p₂ : G₂ →* Γ₂} (u : G₁ ≃* G₂) (v : Γ₁ ≃* Γ₂) (hu : Continuous u)
    (hu' : Continuous u.symm) (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hpv : ∀ g, p₂ (u g) = v (p₁ g)) (hex₁ : IsProLShortExact L j₁ p₁)
    (hex₂ : IsProLShortExact L j₂ p₂) {w₁ : Γ₁ →* G₁} {w₂ : Γ₂ →* G₂} (hw : ∀ c, u (w₁ c) = w₂ (v c)) {φ₁ : Γ₁ →* MulAut (ProLQuotient L N₁)}
    {φ₂ : Γ₂ →* MulAut (ProLQuotient L N₂)} (e₁ : ProLQuotient L N₁ ⋊[φ₁] Γ₁ ≃* PrimeQuotient L p₁) (e₂ : ProLQuotient L N₂ ⋊[φ₂] Γ₂ ≃* PrimeQuotient L p₂)
    (he₁ : ∀ y, e₁ (SemidirectProduct.inl y) = proLToPrimeQuotient L j₁ p₁ hj₁ hex₁.1.1 y) (he₁' : ∀ c, e₁ (SemidirectProduct.inr c) = QuotientGroup.mk (w₁ c))
    (he₂ : ∀ y, e₂ (SemidirectProduct.inl y) = proLToPrimeQuotient L j₂ p₂ hj₂ hex₂.1.1 y) (he₂' : ∀ c, e₂ (SemidirectProduct.inr c) = QuotientGroup.mk (w₂ c)) :
    ∃ ψ : ProLQuotient L N₁ ≃* ProLQuotient L N₂,
      (∀ (n₁ : N₁) (n₂ : N₂), ψ (QuotientGroup.mk n₁) = QuotientGroup.mk n₂ ↔ (u (j₁ n₁))⁻¹ * j₂ n₂ ∈ primeKernel L p₂) ∧
      ∀ c y, ψ (φ₁ c y) = φ₂ (v c) (ψ y) := by
  -- the two kernels
  have hker₁ : primeKernel L p₁ ≤ (primeKernel L p₂).comap u.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    let k : p₁.ker →* p₂.ker := (u.toMonoidHom.comp p₁.ker.subtype).codRestrict p₂.ker fun y ↦ by
      rw [MonoidHom.mem_ker]
      change p₂ (u y.1) = 1
      rw [hpv, (MonoidHom.mem_ker).1 y.2, map_one]
    have hk : Continuous k := (hu.comp continuous_subtype_val).subtype_mk _
    exact ⟨k x, proLKernel_le_comap L k hk hx, rfl⟩
  have hker₂ : primeKernel L p₂ ≤ (primeKernel L p₁).comap u.symm.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    let k : p₂.ker →* p₁.ker := (u.symm.toMonoidHom.comp p₂.ker.subtype).codRestrict p₁.ker fun y ↦ by
      rw [MonoidHom.mem_ker]
      change p₁ (u.symm y.1) = 1
      refine v.injective ?_
      rw [← hpv, MulEquiv.apply_symm_apply, (MonoidHom.mem_ker).1 y.2, map_one]
    have hk : Continuous k := (hu'.comp continuous_subtype_val).subtype_mk _
    exact ⟨k x, proLKernel_le_comap L k hk hx, rfl⟩
  have hmem (g : G₁) : u g ∈ primeKernel L p₂ ↔ g ∈ primeKernel L p₁ := by
    refine ⟨fun h ↦ ?_, fun h ↦ hker₁ h⟩
    have h₁ : u.symm (u g) ∈ primeKernel L p₁ := hker₂ h
    rwa [MulEquiv.symm_apply_apply] at h₁
  let U : PrimeQuotient L p₁ →* PrimeQuotient L p₂ := QuotientGroup.map _ _ u.toMonoidHom hker₁
  have hUinj : Function.Injective U := (injective_iff_map_eq_one _).2 fun q hq ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => exact (QuotientGroup.eq_one_iff g).2 ((hmem g).1 ((QuotientGroup.eq_one_iff (u g)).1 hq))
  -- the maps of `N^L`
  obtain ⟨hinj₁, hs₁, hr₁⟩ := (isProLShortExact_iff j₁ p₁ hj₁ hex₁.1.1).1 hex₁
  obtain ⟨hinj₂, hs₂, hr₂⟩ := (isProLShortExact_iff j₂ p₂ hj₂ hex₂.1.1).1 hex₂
  let i₁ := proLToPrimeQuotient L j₁ p₁ hj₁ hex₁.1.1
  let i₂ := proLToPrimeQuotient L j₂ p₂ hj₂ hex₂.1.1
  have hlift (q : PrimeQuotient L p₁) : primeQuotientLift L p₂ (U q) = v (primeQuotientLift L p₁ q) := by
    induction q using QuotientGroup.induction_on with
    | H g => exact hpv g
  have hrange (q : PrimeQuotient L p₁) : U q ∈ i₂.range ↔ q ∈ i₁.range := by
    change U q ∈ (proLToPrimeQuotient L j₂ p₂ hj₂ hex₂.1.1).range ↔ q ∈ (proLToPrimeQuotient L j₁ p₁ hj₁ hex₁.1.1).range
    rw [hr₁, hr₂, MonoidHom.mem_ker, MonoidHom.mem_ker, hlift, EmbeddingLike.map_eq_one_iff]
  have hUsurj : Function.Surjective U := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨QuotientGroup.mk (u.symm g), congrArg (QuotientGroup.mk (s := primeKernel L p₂)) (u.apply_symm_apply g)⟩
  choose ψ hψ using fun y : ProLQuotient L N₁ ↦ (MonoidHom.mem_range).1 ((hrange (i₁ y)).2 ⟨y, rfl⟩)
  have hψb : Function.Bijective ψ := by
    refine ⟨fun y y' h ↦ hinj₁ (hUinj ?_), fun z ↦ ?_⟩
    · exact (hψ y).symm.trans ((congrArg i₂ h).trans (hψ y'))
    · obtain ⟨q, hq⟩ := hUsurj (i₂ z)
      obtain ⟨y, rfl⟩ := (hrange q).1 (hq ▸ ⟨z, rfl⟩)
      exact ⟨y, hinj₂ ((hψ y).trans hq)⟩
  let Ψ : ProLQuotient L N₁ →* ProLQuotient L N₂ :=
    { toFun := ψ
      map_one' := hinj₂ ((hψ 1).trans (by rw [map_one, map_one]; exact (map_one i₂).symm))
      map_mul' y y' := hinj₂ ((hψ (y * y')).trans (by
        rw [map_mul, map_mul, ← hψ y, ← hψ y']
        exact (map_mul i₂ _ _).symm)) }
  have hΨ (y : ProLQuotient L N₁) : i₂ (Ψ y) = U (i₁ y) := hψ y
  refine ⟨MulEquiv.ofBijective Ψ hψb, fun n₁ n₂ ↦ ?_, fun c y ↦ ?_⟩
  · have h₁ : i₂ (QuotientGroup.mk n₂) = QuotientGroup.mk (j₂ n₂) := rfl
    have h₂ : U (i₁ (QuotientGroup.mk n₁)) = QuotientGroup.mk (u (j₁ n₁)) := rfl
    change Ψ (QuotientGroup.mk n₁) = QuotientGroup.mk n₂ ↔ _
    rw [← QuotientGroup.eq, ← h₁, ← h₂, ← hΨ]
    exact ⟨fun h ↦ congrArg i₂ h, fun h ↦ hinj₂ h⟩
  · change Ψ (φ₁ c y) = φ₂ (v c) (Ψ y)
    refine hinj₂ ?_
    change i₂ (Ψ (φ₁ c y)) = i₂ (φ₂ (v c) (Ψ y))
    have h₁ : e₁ (SemidirectProduct.inl (φ₁ c y)) = e₁ (SemidirectProduct.inr c) * e₁ (SemidirectProduct.inl y) * (e₁ (SemidirectProduct.inr c))⁻¹ := by
      simp only [SemidirectProduct.inl_aut, map_mul, map_inv]
    have h₂ : e₂ (SemidirectProduct.inl (φ₂ (v c) (Ψ y))) =
        e₂ (SemidirectProduct.inr (v c)) * e₂ (SemidirectProduct.inl (Ψ y)) * (e₂ (SemidirectProduct.inr (v c)))⁻¹ := by
      simp only [SemidirectProduct.inl_aut, map_mul, map_inv]
    have h₃ : U (e₁ (SemidirectProduct.inr c)) = e₂ (SemidirectProduct.inr (v c)) := by
      rw [he₁', he₂', ← hw]
      rfl
    have h₄ : i₂ (Ψ (φ₁ c y)) = U (e₁ (SemidirectProduct.inl (φ₁ c y))) := by rw [hΨ, he₁]
    have h₅ : i₂ (φ₂ (v c) (Ψ y)) = e₂ (SemidirectProduct.inl (φ₂ (v c) (Ψ y))) := (he₂ _).symm
    rw [h₄, h₅, h₁, h₂, map_mul, map_mul, map_inv, h₃, he₁, he₂]
    exact congrArg (fun z ↦ e₂ (SemidirectProduct.inr (v c)) * z * (e₂ (SemidirectProduct.inr (v c)))⁻¹) (hΨ y).symm

end Groups

section Scheme

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂] [ConnectedSpace X]
  [ConnectedSpace S]

omit [ConnectedSpace X] in
/-- Let `o` be a section of `f : X ⟶ S`, and `x₁`, `x₂` two geometric points of `X` on the section. There is a path `γ` from `x₁` to `x₂` which respects the
sections `π₁(S) → π₁(X)` given by `o`. -/
theorem exists_path_compatible (x₁ : Spec (.of Ω₁) ⟶ X) (hx₁ : (x₁ ≫ f) ≫ o = x₁) (x₂ : Spec (.of Ω₂) ⟶ X) (hx₂ : (x₂ ≫ f) ≫ o = x₂)
    {w₁ : FundamentalGroup (x₁ ≫ f) →* FundamentalGroup x₁} (hw₁ : (FundamentalGroup.map f x₁).comp w₁ = MonoidHom.id _)
    (hr₁ : w₁.range = ((nameChange hx₁).toMonoidHom.comp (FundamentalGroup.map o (x₁ ≫ f))).range)
    {w₂ : FundamentalGroup (x₂ ≫ f) →* FundamentalGroup x₂} (hw₂ : (FundamentalGroup.map f x₂).comp w₂ = MonoidHom.id _)
    (hr₂ : w₂.range = ((nameChange hx₂).toMonoidHom.comp (FundamentalGroup.map o (x₂ ≫ f))).range) :
    ∃ γ : ExposeV.FEt.fiber Ω₁ x₁ ≅ ExposeV.FEt.fiber Ω₂ x₂, ∀ c, γ.conjAut (w₁ c) = w₂ ((FundamentalGroup.mapPath f γ).conjAut c) := by
  obtain ⟨δ⟩ := ExposeV.nonempty_iso_of_fiberFunctor (ExposeV.FEt.fiber Ω₁ (x₁ ≫ f)) (ExposeV.FEt.fiber Ω₂ (x₂ ≫ f))
  let γ : ExposeV.FEt.fiber Ω₁ x₁ ≅ ExposeV.FEt.fiber Ω₂ x₂ :=
    (ExposeV.FEt.fiberCongr Ω₁ hx₁).symm ≪≫ FundamentalGroup.mapPath o δ ≪≫ ExposeV.FEt.fiberCongr Ω₂ hx₂
  have hγ (τ : FundamentalGroup ((x₁ ≫ f) ≫ o)) : γ.conjAut (nameChange hx₁ τ) = nameChange hx₂ ((FundamentalGroup.mapPath o δ).conjAut τ) := by
    simp only [γ, nameChange, Iso.conjAut_apply, Iso.trans_symm, Iso.symm_symm_eq]
    ext E : 3
    simp
  refine ⟨γ, fun c ↦ ?_⟩
  have h₁ : w₁ c ∈ w₁.range := ⟨c, rfl⟩
  rw [hr₁] at h₁
  obtain ⟨d, hd⟩ := h₁
  have hd' : nameChange hx₁ (FundamentalGroup.map o (x₁ ≫ f) d) = w₁ c := hd
  have h₂ : γ.conjAut (w₁ c) ∈ w₂.range := by
    rw [hr₂]
    refine ⟨δ.conjAut d, ?_⟩
    change nameChange hx₂ (FundamentalGroup.map o (x₂ ≫ f) (δ.conjAut d)) = _
    rw [FundamentalGroup.map_conjAut, ← hγ, hd']
  obtain ⟨d', hd''⟩ := h₂
  have h₃ := congrArg (FundamentalGroup.map f x₂) hd''
  have h₄ : FundamentalGroup.map f x₂ (w₂ d') = d' := DFunLike.congr_fun hw₂ d'
  have h₅ : FundamentalGroup.map f x₁ (w₁ c) = c := DFunLike.congr_fun hw₁ c
  rw [h₄, FundamentalGroup.map_conjAut, h₅] at h₃
  rw [← hd'', h₃]

/-- **XIII 4.5.3**, the last sentence: let `o` be a section of `f : X ⟶ S`, with `X` and `S` connected, and `x₁`, `x₂` two geometric points of `X` on the section.
Let `J₁ : N₁ → π₁(X, x₁)` and `J₂ : N₂ → π₁(X, x₂)` be continuous maps (the maps from the fundamental groups of the two geometric fibres of `X`). Suppose that
the sequences `1 → N₁^L → π'₁(X) → π₁(S) → 1` and `1 → N₂^L → π'₁(X) → π₁(S) → 1` are exact (XIII 4.3). Consider the actions of `π₁(S)` on `N₁^L` and `N₂^L`
given by `o` (XIII 4.5). Then there is a path `γ` from `x₁` to `x₂` and an isomorphism `ψ : N₁^L ≅ N₂^L` which respects the maps to `π'₁(X)` and the actions
of `π₁(S)`, if the fundamental groups are identified by `γ`. So the fibre of `π₁^L(X/S, o)` at a second point is the group `π₁^L` of the geometric fibre of `X`
at this point.

(The finite étale group schemes over `S` are described here by groups with an action of `π₁(S)`: the fibre at another point is obtained by the choice of
a path.) -/
theorem exists_proLQuotient_equiv_of_section {L : Set ℕ} (x₁ : Spec (.of Ω₁) ⟶ X) (hx₁ : (x₁ ≫ f) ≫ o = x₁) (x₂ : Spec (.of Ω₂) ⟶ X)
    (hx₂ : (x₂ ≫ f) ≫ o = x₂) {N₁ N₂ : Type*} [Group N₁] [TopologicalSpace N₁] [Group N₂] [TopologicalSpace N₂] {J₁ : N₁ →* FundamentalGroup x₁}
    (hJ₁ : Continuous J₁) {J₂ : N₂ →* FundamentalGroup x₂} (hJ₂ : Continuous J₂) (hex₁ : IsProLShortExact L J₁ (FundamentalGroup.map f x₁))
    (hex₂ : IsProLShortExact L J₂ (FundamentalGroup.map f x₂)) {w₁ : FundamentalGroup (x₁ ≫ f) →* FundamentalGroup x₁}
    (hw₁ : (FundamentalGroup.map f x₁).comp w₁ = MonoidHom.id _)
    (hr₁ : w₁.range = ((nameChange hx₁).toMonoidHom.comp (FundamentalGroup.map o (x₁ ≫ f))).range)
    {w₂ : FundamentalGroup (x₂ ≫ f) →* FundamentalGroup x₂} (hw₂ : (FundamentalGroup.map f x₂).comp w₂ = MonoidHom.id _)
    (hr₂ : w₂.range = ((nameChange hx₂).toMonoidHom.comp (FundamentalGroup.map o (x₂ ≫ f))).range)
    {φ₁ : FundamentalGroup (x₁ ≫ f) →* MulAut (ProLQuotient L N₁)} {φ₂ : FundamentalGroup (x₂ ≫ f) →* MulAut (ProLQuotient L N₂)}
    (e₁ : ProLQuotient L N₁ ⋊[φ₁] FundamentalGroup (x₁ ≫ f) ≃* PrimeQuotient L (FundamentalGroup.map f x₁))
    (e₂ : ProLQuotient L N₂ ⋊[φ₂] FundamentalGroup (x₂ ≫ f) ≃* PrimeQuotient L (FundamentalGroup.map f x₂))
    (he₁ : ∀ n : N₁, e₁ (SemidirectProduct.inl (QuotientGroup.mk n)) = QuotientGroup.mk (J₁ n))
    (he₁' : ∀ c, e₁ (SemidirectProduct.inr c) = QuotientGroup.mk (w₁ c))
    (he₂ : ∀ n : N₂, e₂ (SemidirectProduct.inl (QuotientGroup.mk n)) = QuotientGroup.mk (J₂ n))
    (he₂' : ∀ c, e₂ (SemidirectProduct.inr c) = QuotientGroup.mk (w₂ c)) :
    ∃ (γ : ExposeV.FEt.fiber Ω₁ x₁ ≅ ExposeV.FEt.fiber Ω₂ x₂) (ψ : ProLQuotient L N₁ ≃* ProLQuotient L N₂),
      (∀ (n₁ : N₁) (n₂ : N₂), ψ (QuotientGroup.mk n₁) = QuotientGroup.mk n₂ ↔
        (γ.conjAut (J₁ n₁))⁻¹ * J₂ n₂ ∈ primeKernel L (FundamentalGroup.map f x₂)) ∧
      ∀ c y, ψ (φ₁ c y) = φ₂ ((FundamentalGroup.mapPath f γ).conjAut c) (ψ y) := by
  obtain ⟨γ, hγ⟩ := exists_path_compatible x₁ hx₁ x₂ hx₂ hw₁ hr₁ hw₂ hr₂
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_proLQuotient_equiv (L := L) γ.conjAut (FundamentalGroup.mapPath f γ).conjAut (ExposeV.continuous_conjAut γ)
    (ExposeV.continuous_conjAut γ.symm) hJ₁ hJ₂ (fun σ ↦ FundamentalGroup.map_conjAut f γ σ) hex₁ hex₂ hγ e₁ e₂
    (fun y ↦ by induction y using QuotientGroup.induction_on with | H n => exact he₁ n) he₁'
    (fun y ↦ by induction y using QuotientGroup.induction_on with | H n => exact he₂ n) he₂'
  exact ⟨γ, ψ, hψ₁, hψ₂⟩

end Scheme

end SGA.SGA1.ExposeXIII
