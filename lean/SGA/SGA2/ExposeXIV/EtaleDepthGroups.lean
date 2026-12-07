/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthPointwise
import SGA.SGA1.ExposeXIII.CohomologicalProperness

/-!
# SGA 2, XIV.1: étale depth of sheaves of groups

Let `U` be an open subset of `X` with complement `Y`, and `F` an étale sheaf of groups on `X`.

* `HasEtaleDepthGroup U F hF n` (XIV.1.2, groups): étale `Y`-depth `≥ n`, for `n ≤ 3`. This is condition
  (ii) of XIV.1.1 2°: for every `W` étale over `X`, `H⁰(W, F) → H⁰(W_U, F)` is injective (`n ≥ 1`) and
  bijective (`n ≥ 2`), and `H¹(W, F) → H¹(W_U, F)` is injective (`n ≥ 2`) and bijective (`n ≥ 3`). Here
  `W_U` is the part of `W` over `U`, and `H¹` is the set of isomorphism classes of torsors.
* `hasEtaleDepthGroup_iff_bis` (XIV.1.1 2°, (ii) ⇔ (ii bis)): the injectivity on `H¹` is automatic.
* `hasEtaleDepthGroup_iff_locallyTrivial` (XIV.1.1 2°, (i) ⇔ (ii)): `R¹i_*(i^*F) = 0` means that every
  torsor on an open part `W_U` is trivial locally on `W`.
* `hasEtaleDepthGroup_one_iff`, `hasEtaleDepthGroup_two_iff`, `hasEtaleDepthGroup_three_iff` (XIV.1.4,
  first part): for every `W` étale over `X`, the restriction functor from torsors on `W` to torsors on `W_U`
  is faithful, fully faithful, or an equivalence.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open SGA.SGA1.ExposeXIII (restrictGroup isSheaf_restrictGroup pushforwardGroup)

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

/-! ### Depth over an étale scheme -/

section Restrict

variable {X : Scheme.{u}} {U : X.Opens} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- The restriction of `F` to a scheme étale over `X` has the same depth. -/
theorem HasEtaleDepth.etaleRestrict {n : ℕ} (h : HasEtaleDepth U F n) {T : Scheme.{u}} (g : T ⟶ X)
    [Etale g] : HasEtaleDepth (g ⁻¹ᵁ U) ((etaleRestrict g).obj F) n := by
  intro M M' i hi
  refine h ((Etale.map g).map i) ⟨hi.isOpenImmersion, ?_⟩
  refine hi.range_eq.trans ?_
  rfl

end Restrict

/-! ### Torsors on a scheme and on an open subset -/

section Torsors

variable {T : Scheme.{u}} {V : T.Opens} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)}

/-- A torsor has the same depth `≥ 1`, or `≥ 2`, as the sheaf of groups. -/
theorem hasEtaleDepth_torsor {n : ℕ} (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) n)
    (P : Torsor T.smallEtaleTopology G) : HasEtaleDepth V P.toSheaf n := by
  rw [hasEtaleDepth_iff] at h ⊢
  have hinj : 1 ≤ n → ∀ W, Function.Injective ((toOpenSections V P.toSheaf.obj).app (op W)) := by
    intro hn W x x' hxx
    have h₁ : G.map (openPartι V W).op (P.diff x x') = G.map (openPartι V W).op 1 := by
      rw [P.map_diff, map_one]
      refine P.diff_eq_iff.2 ?_
      rw [one_smul]
      exact hxx
    have h₂ : P.diff x x' = 1 := (h W).1 hn h₁
    rw [← P.diff_smul x x', h₂, one_smul]
  refine fun W ↦ ⟨fun hn ↦ hinj hn W, fun hn ↦ ⟨hinj (one_le_two.trans hn) W, fun z ↦ ?_⟩⟩
  refine exists_app_eq_of_forall_exists (isSheaf_type P.toSheaf) (isSheaf_type_openSections V P.toSheaf)
    (toOpenSections V P.toSheaf.obj) (hinj (one_le_two.trans hn)) (W := W) z fun w ↦ ?_
  obtain ⟨M, a, v, ⟨x⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem W) w
  let z' : P.obj.obj (op (openPart V M)) := (openSections V P.toSheaf.obj).map a.op z
  let x' : P.obj.obj (op (openPart V M)) := P.obj.map (openPartι V M).op x
  obtain ⟨g₀, hg⟩ := ((h M).2 hn).2 (P.diff x' z')
  let g : G.obj (op M) := g₀
  have hg' : G.map (openPartι V M).op g = P.diff x' z' := hg
  refine ⟨M, a, (g • x : P.obj.obj (op M)), ⟨v, hv⟩, ?_⟩
  have h₁ : P.obj.map (openPartι V M).op (g • x) = z' := by
    rw [P.map_smul', hg']
    exact P.diff_smul x' z'
  exact h₁

variable (V G) in
/-- Restriction of torsors to an open subset. -/
abbrev torsorRestrict : Torsor T.smallEtaleTopology G ⥤
    Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι) :=
  Torsor.restrictFunctor V.toScheme.smallEtaleTopology (Etale.map V.ι)

variable (V G) in
/-- The restriction `H¹(T, G) → H¹(V, G)` to an open subset. -/
def h1Restrict : H1 T.smallEtaleTopology G → H1 V.toScheme.smallEtaleTopology (restrictGroup G V.ι) :=
  H1.restrict V.toScheme.smallEtaleTopology (Etale.map V.ι)

theorem h1Restrict_class (P : Torsor T.smallEtaleTopology G) :
    h1Restrict V G P.class = ((torsorRestrict V G).obj P).class := rfl

/-- Depth `≥ 1`: the restriction of torsors is faithful. -/
theorem faithful_torsorRestrict (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) 1) :
    (torsorRestrict V G).Faithful := by
  constructor
  intro P Q φ ψ e
  refine Torsor.hom_ext (NatTrans.ext (funext fun W ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  refine ((hasEtaleDepth_iff V Q.toSheaf 1).1 (hasEtaleDepth_torsor h Q) W.unop).1 le_rfl ?_
  have k₁ := NatTrans.naturality_apply φ.hom (openPartι V W.unop).op x
  have k₂ := NatTrans.naturality_apply ψ.hom (openPartι V W.unop).op x
  have k₃ : φ.hom.app (op (openPart V W.unop)) (P.obj.map (openPartι V W.unop).op x) =
      ψ.hom.app (op (openPart V W.unop)) (P.obj.map (openPartι V W.unop).op x) :=
    congrArg (fun ρ : (torsorRestrict V G).obj P ⟶ (torsorRestrict V G).obj Q ↦
      ρ.hom.app (op ((Etale.pullback V.ι).obj W.unop)) (P.obj.map (openPartι V W.unop).op x)) e
  exact k₁.symm.trans (k₃.trans k₂)

/-- The map `M → (M ×_T V)`, for `M` étale over `V`, followed by the projection is the identity. -/
theorem map_unit_comp_openPartι (M : V.toScheme.Etale) :
    (Etale.map V.ι).map ((Etale.mapPullbackAdj V.ι).unit.app M) ≫ openPartι V ((Etale.map V.ι).obj M) =
      𝟙 _ := (Etale.mapPullbackAdj V.ι).left_triangle_components M

theorem map_unit_map_openPartι (B : T.Etaleᵒᵖ ⥤ Type u) (M : V.toScheme.Etale)
    (x : B.obj (op ((Etale.map V.ι).obj M))) :
    B.map ((Etale.map V.ι).map ((Etale.mapPullbackAdj V.ι).unit.app M)).op
      (B.map (openPartι V ((Etale.map V.ι).obj M)).op x) = x := by
  refine (Functor.map_comp_apply B (openPartι V ((Etale.map V.ι).obj M)).op
    ((Etale.map V.ι).map ((Etale.mapPullbackAdj V.ι).unit.app M)).op x).symm.trans ?_
  refine (congrArg (fun r : (Etale.map V.ι).obj M ⟶ (Etale.map V.ι).obj M ↦ B.map r.op x)
    (map_unit_comp_openPartι M)).trans ?_
  exact Functor.map_id_apply B _ x

/-- Depth `≥ 2`: the restriction of torsors is full. -/
theorem full_torsorRestrict (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) 2) :
    (torsorRestrict V G).Full := by
  constructor
  intro P Q φ
  have hQ := fun W ↦ ((hasEtaleDepth_iff V Q.toSheaf 2).1 (hasEtaleDepth_torsor h Q) W).2 le_rfl
  let e (W : T.Etale) : Q.obj.obj (op W) ≃ Q.obj.obj (op (openPart V W)) := Equiv.ofBijective _ (hQ W)
  have he (W : T.Etale) (y : Q.obj.obj (op W)) : e W y = Q.obj.map (openPartι V W).op y := rfl
  let f (W : T.Etale) (x : P.obj.obj (op W)) : Q.obj.obj (op (openPart V W)) :=
    φ.hom.app (op ((Etale.pullback V.ι).obj W)) (P.obj.map (openPartι V W).op x)
  have hf {W W' : T.Etale} (b : W' ⟶ W) (x : P.obj.obj (op W)) :
      Q.obj.map ((openPartFunctor V).map b).op (f W x) = f W' (P.obj.map b.op x) := by
    refine (NatTrans.naturality_apply φ.hom ((Etale.pullback V.ι).map b).op _).symm.trans ?_
    refine congrArg (φ.hom.app (op ((Etale.pullback V.ι).obj W'))) ?_
    exact (NatTrans.naturality_apply (toOpenSections V P.obj) b.op x).symm
  have hψ {W W' : T.Etale} (b : W' ⟶ W) (x : P.obj.obj (op W)) :
      (e W').symm (f W' (P.obj.map b.op x)) = Q.obj.map b.op ((e W).symm (f W x)) := by
    rw [Equiv.symm_apply_eq, he, ← hf]
    have h₁ : f W x = Q.obj.map (openPartι V W).op ((e W).symm (f W x)) := by
      rw [← he, Equiv.apply_symm_apply]
    conv_lhs => rw [h₁]
    exact (NatTrans.naturality_apply (toOpenSections V Q.obj) b.op _).symm
  let ψ : P ⟶ Q :=
    { hom := { app W := TypeCat.ofHom fun x ↦ (e W.unop).symm (f W.unop x)
               naturality W W' b := ConcreteCategory.hom_ext _ _ fun x ↦ hψ b.unop x }
      map_smul W g x := by
        change (e W.unop).symm (f W.unop (g • x)) = g • (e W.unop).symm (f W.unop x)
        rw [Equiv.symm_apply_eq, he, Q.map_smul', ← he, Equiv.apply_symm_apply]
        change φ.hom.app _ (P.obj.map (openPartι V W.unop).op (g • x)) = _
        rw [P.map_smul']
        exact φ.map_smul (op ((Etale.pullback V.ι).obj W.unop)) (G.map (openPartι V W.unop).op g) _ }
  refine ⟨ψ, Torsor.hom_ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))⟩
  -- on `M` étale over `V` this is `φ`
  let N := (Etale.map V.ι).obj M.unop
  let η := (Etale.mapPullbackAdj V.ι).unit.app M.unop
  change (e N).symm (f N x) = φ.hom.app M x
  have h₁ : Q.obj.map ((Etale.map V.ι).map η).op (f N x) = φ.hom.app M x := by
    refine (NatTrans.naturality_apply φ.hom η.op _).symm.trans ?_
    refine congrArg (φ.hom.app M) ?_
    exact map_unit_map_openPartι P.obj M.unop x
  have h₂ : Q.obj.map ((Etale.map V.ι).map η).op (Q.obj.map (openPartι V N).op ((e N).symm (f N x))) =
      (e N).symm (f N x) := map_unit_map_openPartι Q.obj M.unop _
  rw [← he, Equiv.apply_symm_apply] at h₂
  exact h₂.symm.trans h₁

/-- A sheaf of groups is the direct image of a sheaf of groups on `S`, if there are compatible group
isomorphisms between its sections over `N` and the sections over `N ×_E S`. -/
def isoPushforwardGroup {S E : Scheme.{u}} (v : S ⟶ E) {K : E.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {K' : S.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (c : ∀ N : E.Etale, K.obj (op N) ⟶ K'.obj (op ((Etale.pullback v).obj N)))
    (hc : ∀ ⦃N N' : E.Etale⦄ (b : N' ⟶ N), K.map b.op ≫ c N' = c N ≫ K'.map ((Etale.pullback v).map b).op)
    (hb : ∀ N : E.Etale, Function.Bijective (c N)) : K ≅ pushforwardGroup v K' :=
  have : ∀ N : E.Etaleᵒᵖ, IsIso (c N.unop) :=
    fun N ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hb N.unop)
  NatIso.ofComponents (fun N ↦ asIso (c N.unop)) fun b ↦ hc b.unop

/-- Depth `≥ 2`: `G` is the direct image of its restriction to `V`. -/
def isoPushforwardRestrict (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) 2) :
    G ≅ pushforwardGroup V.ι (restrictGroup G V.ι) :=
  isoPushforwardGroup V.ι (fun W ↦ G.map (openPartι V W).op)
    (fun W W' b ↦ by
      change G.map b.op ≫ G.map (openPartι V W').op =
        G.map (openPartι V W).op ≫ G.map ((openPartFunctor V).map b).op
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg (fun r : openPart V W' ⟶ W ↦ G.map r.op)
        (openPartFunctor_map_comp_openPartι V b).symm)
    fun W ↦ ((hasEtaleDepth_iff V _ 2).1 h W).2 le_rfl

/-- Depth `≥ 2`: a torsor on `V` which is trivial locally on `T` extends to `T`. -/
theorem exists_torsorRestrict_iso (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) 2)
    (R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι))
    (hR : R.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback V.ι)) :
    ∃ P : Torsor T.smallEtaleTopology G, Nonempty ((torsorRestrict V G).obj P ≅ R) := by
  let P := R.pushforward (Etale.pullback V.ι) (isoPushforwardRestrict h) hR
  let η (M : V.toScheme.Etale) := (Etale.mapPullbackAdj V.ι).unit.app M
  let φ : (torsorRestrict V G).obj P ⟶ R :=
    { hom := { app M := R.obj.map (η M.unop).op
               naturality M M' b := by
                 change R.obj.map ((Etale.pullback V.ι).map ((Etale.map V.ι).map b.unop)).op ≫ _ = _
                 rw [← R.obj.map_comp, ← R.obj.map_comp, ← op_comp]
                 exact congrArg (fun r : M'.unop ⟶ _ ↦ R.obj.map r.op)
                   ((Etale.mapPullbackAdj V.ι).unit.naturality b.unop).symm }
      map_smul M g x := by
        change R.obj.map (η M.unop).op (R.smul _ (G.map (openPartι V ((Etale.map V.ι).obj M.unop)).op g) x) = _
        refine (R.map_smul (η M.unop).op _ x).trans ?_
        refine congrArg (fun r : G.obj (op ((Etale.map V.ι).obj M.unop)) ↦
          (R.smul M r (R.obj.map (η M.unop).op x))) ?_
        exact map_unit_map_openPartι (G ⋙ CategoryTheory.forget GrpCat) M.unop g }
  exact ⟨P, ⟨asIso φ⟩⟩

/-- A torsor on `T` with a restriction to `V` isomorphic to `R` shows that `R` is trivial locally on `T`. -/
theorem isLocallyTrivialAlong_of_iso {P : Torsor T.smallEtaleTopology G}
    {R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι)}
    (e : (torsorRestrict V G).obj P ≅ R) :
    R.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback V.ι) := by
  intro W
  refine T.smallEtaleTopology.superset_covering (S := P.nonemptySieve W) (fun M a hx ↦ ?_)
    (P.nonemptySieve_mem W)
  obtain ⟨x⟩ := hx
  exact ⟨e.hom.hom.app (op ((Etale.pullback V.ι).obj M)) (P.obj.map (openPartι V M).op x)⟩

variable (V G) in
/-- The restriction of the trivial torsor is the trivial torsor. -/
def restrictTrivialIso (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    (torsorRestrict V G).obj (Torsor.trivial T.smallEtaleTopology G hG) ≅
      Torsor.trivial V.toScheme.smallEtaleTopology (restrictGroup G V.ι)
        (isSheaf_restrictGroup hG V.ι) where
  hom := { hom := 𝟙 _, map_smul := fun _ _ _ ↦ rfl }
  inv := { hom := 𝟙 _, map_smul := fun _ _ _ ↦ rfl }

/-- The unique map `M → W ×_T V` for `M` étale over `V`, over a map `M → W`. -/
theorem map_unit_comp_openPartFunctor_map (M : V.toScheme.Etale) {W : T.Etale}
    (a : (Etale.map V.ι).obj M ⟶ W) :
    ((Etale.map V.ι).map ((Etale.mapPullbackAdj V.ι).unit.app M) ≫ (openPartFunctor V).map a) ≫
      openPartι V W = a := by
  rw [Category.assoc, openPartFunctor_map_comp_openPartι, ← Category.assoc]
  exact (congrArg (· ≫ a) (map_unit_comp_openPartι M)).trans (Category.id_comp a)

/-- If the restriction of torsors is faithful, the restriction of global sections of `G` is injective. -/
theorem injective_of_faithful (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    [(torsorRestrict V G).Faithful] :
    Function.Injective ((toOpenSections V (G ⋙ CategoryTheory.forget GrpCat)).app (op (Etale.top T))) := by
  intro a b hab
  let t := Torsor.trivial T.smallEtaleTopology G hG
  let σ (x : t.obj.obj (op (Etale.top T))) : t.obj.sections :=
    (Functor.sectionsEquivOfIsTerminal (Etale.isTerminalTop T) t.obj).symm x
  let φ (x : t.obj.obj (op (Etale.top T))) : t ⟶ t := Torsor.homOfSection hG t (σ x)
  have h₁ : (torsorRestrict V G).map (φ a) = (torsorRestrict V G).map (φ b) := by
    refine Torsor.hom_ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ ?_))
    let m := (Etale.isTerminalTop T).from ((Etale.map V.ι).obj M.unop)
    have h₂ : t.obj.map m.op a = t.obj.map m.op b := by
      rw [← map_unit_comp_openPartFunctor_map M.unop m, op_comp, Functor.map_comp_apply,
        Functor.map_comp_apply]
      exact congrArg (t.obj.map _) hab
    change (show G.obj (op ((Etale.map V.ι).obj M.unop)) from g) • t.obj.map m.op a =
      (show G.obj (op ((Etale.map V.ι).obj M.unop)) from g) • t.obj.map m.op b
    rw [h₂]
  have h₂ : φ a = φ b := (torsorRestrict V G).map_injective h₁
  have h₃ : σ a = σ b := (Torsor.homTrivialEquiv hG t).symm.injective h₂
  exact (Functor.sectionsEquivOfIsTerminal (Etale.isTerminalTop T) t.obj).symm.injective h₃

/-- If the restriction of torsors is full, the restriction of global sections of `G` is surjective. -/
theorem surjective_of_full (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    [(torsorRestrict V G).Full] :
    Function.Surjective ((toOpenSections V (G ⋙ CategoryTheory.forget GrpCat)).app (op (Etale.top T))) := by
  intro z
  let t := Torsor.trivial T.smallEtaleTopology G hG
  let t' := (torsorRestrict V G).obj t
  let m (M : V.toScheme.Etale) := (Etale.isTerminalTop T).from ((Etale.map V.ι).obj M)
  let m' (M : V.toScheme.Etale) : (Etale.map V.ι).obj M ⟶ openPart V (Etale.top T) :=
    (Etale.map V.ι).map ((Etale.mapPullbackAdj V.ι).unit.app M) ≫ (openPartFunctor V).map (m M)
  have hm' {M M' : V.toScheme.Etale} (b : M' ⟶ M) : (Etale.map V.ι).map b ≫ m' M = m' M' := by
    have := (isOpenPart_openPartι V (Etale.top T)).isOpenImmersion
    have : Mono (openPartι V (Etale.top T)) := ⟨fun p q h ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (openPartι V (Etale.top T)).left).1 (congrArg (·.left) h))⟩
    rw [← cancel_mono (openPartι V (Etale.top T)), Category.assoc, map_unit_comp_openPartFunctor_map,
      map_unit_comp_openPartFunctor_map]
    exact (Etale.isTerminalTop T).hom_ext _ _
  let s : t'.obj.sections := ⟨fun M ↦ t.obj.map (m' M.unop).op z, fun {M M'} b ↦ by
    change t.obj.map ((Etale.map V.ι).map b.unop).op (t.obj.map (m' M.unop).op z) = _
    rw [← Functor.map_comp_apply, ← op_comp, hm']⟩
  let ψ : t' ⟶ t' := (restrictTrivialIso V G hG).hom ≫
    Torsor.homOfSection (isSheaf_restrictGroup hG V.ι) t' s
  obtain ⟨φ, hφ⟩ := (torsorRestrict V G).map_surjective ψ
  let one : t.obj.obj (op (Etale.top T)) := (1 : G.obj (op (Etale.top T)))
  refine ⟨φ.hom.app _ one, ?_⟩
  let N := (Etale.pullback V.ι).obj (Etale.top T)
  have h₁ : t.obj.map (openPartι V (Etale.top T)).op (φ.hom.app _ one) =
      ψ.hom.app (op N) (t.obj.map (openPartι V (Etale.top T)).op one) := by
    rw [← hφ]
    exact (NatTrans.naturality_apply φ.hom (openPartι V (Etale.top T)).op one).symm
  refine h₁.trans ?_
  have h₂ : t.obj.map (openPartι V (Etale.top T)).op one =
      (1 : G.obj (op (openPart V (Etale.top T)))) := map_one (G.map (openPartι V (Etale.top T)).op).hom
  rw [h₂]
  have h₃ : m' N = 𝟙 _ := by
    have := (isOpenPart_openPartι V (Etale.top T)).isOpenImmersion
    have : Mono (openPartι V (Etale.top T)) := ⟨fun p q h ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (openPartι V (Etale.top T)).left).1 (congrArg (·.left) h))⟩
    rw [← cancel_mono (openPartι V (Etale.top T)), map_unit_comp_openPartFunctor_map]
    exact (Etale.isTerminalTop T).hom_ext _ _
  have h₄ : t.obj.map (m' N).op z = z :=
    (congrArg (fun r : openPart V (Etale.top T) ⟶ openPart V (Etale.top T) ↦ t.obj.map r.op z) h₃).trans
      (Functor.map_id_apply _ _ _)
  exact (t'.one_smul (op N) (s.1 (op N))).trans h₄

end Torsors

/-! ### The definition and the equivalent conditions -/

section Definition

variable {X : Scheme.{u}} (U : X.Opens) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))

/-- The depth of a sheaf of sets, with global sections over all étale schemes. -/
theorem hasEtaleDepth_iff_hasSectionDepth (A : Sheaf X.smallEtaleTopology (Type u)) (n : ℕ) :
    HasEtaleDepth U A n ↔ ∀ W : X.Etale,
      have : Etale W.hom := W.prop
      HasSectionDepth (W.hom ⁻¹ᵁ U) ((etaleRestrict W.hom).obj A) n := by
  refine ⟨fun h W ↦ ?_, fun h W W' i hi ↦ ?_⟩
  · have : Etale W.hom := W.prop
    exact (h.etaleRestrict W.hom).hasSectionDepth
  · have hW : Etale W.hom := W.prop
    let t := (Etale.map W.hom).obj (Etale.top W.left)
    let iW : t ≅ W := MorphismProperty.Over.isoMk (Iso.refl _) (by
      refine (Category.id_comp _).trans ?_
      exact (Category.id_comp _).symm)
    let j := (Etale.map W.hom).map (openPartι (W.hom ⁻¹ᵁ U) (Etale.top W.left))
    have hj : IsOpenPart U (j ≫ iW.hom) := by
      have h₁ := isOpenPart_openPartι (W.hom ⁻¹ᵁ U) (Etale.top W.left)
      have h₂ : (j ≫ iW.hom).left = (openPartι (W.hom ⁻¹ᵁ U) (Etale.top W.left)).left :=
        Category.comp_id _
      refine ⟨?_, ?_⟩
      · rw [h₂]
        exact h₁.isOpenImmersion
      · rw [h₂]
        exact h₁.range_eq
    obtain ⟨e, he⟩ := hi.exists_iso hj
    have hm : ⇑(ConcreteCategory.hom (A.obj.map i.op)) =
        A.obj.map e.hom.op ∘ A.obj.map j.op ∘ A.obj.map iW.hom.op := by
      funext x
      rw [← he, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      rfl
    have hb : Function.Bijective (A.obj.map e.hom.op) :=
      (isIso_iff_bijective _).mp (inferInstanceAs (IsIso (A.obj.map e.hom.op)))
    have hb' : Function.Bijective (A.obj.map iW.hom.op) :=
      (isIso_iff_bijective _).mp (inferInstanceAs (IsIso (A.obj.map iW.hom.op)))
    rw [hm]
    exact ⟨fun hn ↦ hb.1.comp (((h W).1 hn).comp hb'.1), fun hn ↦ hb.comp (((h W).2 hn).comp hb')⟩

/-- The restriction `H¹(W, F) → H¹(W_U, F)`, for `W` étale over `X`, where `W_U` is the part of `W` over
`U`. -/
def restrictH1 (W : X.Etale) : have : Etale W.hom := W.prop
    H1 W.left.smallEtaleTopology (restrictGroup F W.hom) →
      H1 (W.hom ⁻¹ᵁ U).toScheme.smallEtaleTopology
        (restrictGroup (restrictGroup F W.hom) (W.hom ⁻¹ᵁ U).ι) :=
  have : Etale W.hom := W.prop
  h1Restrict (W.hom ⁻¹ᵁ U) (restrictGroup F W.hom)

/-- **SGA 2 XIV.1.2**, sheaves of groups: `F` has étale `Y`-depth `≥ n`, where `Y` is the complement of `U`
and `n ≤ 3`. This is condition (ii) of XIV.1.1 2°: for every `W` étale over `X`, the map
`H⁰(W, F) → H⁰(W_U, F)` is injective if `n ≥ 1` and bijective if `n ≥ 2`, and `H¹(W, F) → H¹(W_U, F)` is
injective if `n ≥ 2` and bijective if `n ≥ 3`. (For `n > 3` this is the condition for `n = 3`.) -/
def HasEtaleDepthGroup (n : ℕ) : Prop :=
  HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) n ∧ ∀ W : X.Etale,
    (2 ≤ n → Function.Injective (restrictH1 U F W)) ∧ (3 ≤ n → Function.Bijective (restrictH1 U F W))

variable {U F hF}

theorem HasEtaleDepthGroup.mono {m n : ℕ} (hmn : m ≤ n) (h : HasEtaleDepthGroup U F hF n) :
    HasEtaleDepthGroup U F hF m :=
  ⟨h.1.mono U _ hmn, fun W ↦ ⟨fun hm ↦ (h.2 W).1 (hm.trans hmn), fun hm ↦ (h.2 W).2 (hm.trans hmn)⟩⟩

variable (U F hF)

/-- **XIV.1.1 2°, (ii) ⇔ (ii bis)**: the injectivity of `H¹(W, F) → H¹(W_U, F)` for `n ≥ 2` follows from the
other conditions. -/
theorem hasEtaleDepthGroup_iff_bis (n : ℕ) : HasEtaleDepthGroup U F hF n ↔
    HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) n ∧
      ∀ W : X.Etale, 3 ≤ n → Function.Bijective (restrictH1 U F W) := by
  refine ⟨fun h ↦ ⟨h.1, fun W ↦ (h.2 W).2⟩, fun h ↦ ⟨h.1, fun W ↦ ⟨fun hn ↦ ?_, h.2 W⟩⟩⟩
  have : Etale W.hom := W.prop
  have h₁ : HasEtaleDepth (W.hom ⁻¹ᵁ U) (PresheafOfGroups.toSheaf (restrictGroup F W.hom)
    (isSheaf_restrictGroup hF W.hom)) 2 := (h.1.mono U _ hn).etaleRestrict W.hom
  have hfull := full_torsorRestrict h₁
  have hfaith := faithful_torsorRestrict (h₁.mono _ _ one_le_two)
  intro c c' hcc
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  obtain ⟨Q, rfl⟩ := H1.mk_surjective c'
  obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 hcc
  exact (Torsor.class_eq_class_iff _ _).2 ⟨(torsorRestrict (W.hom ⁻¹ᵁ U) _).preimageIso e⟩

/-- **XIV.1.1 2°, (i) ⇔ (ii)**. In (i), the condition that `F → i_* i^* F` is injective (bijective) is the
condition `HasEtaleDepth` on the sheaf of sets `F` (`hasEtaleDepth_one_iff`, `hasEtaleDepth_two_iff`). The
condition `R¹i_*(i^*F) = 0` is stated without the sheaf `R¹i_*`: for every `W` étale over `X`, every torsor
on `W_U` is trivial locally on `W`. -/
theorem hasEtaleDepthGroup_iff_locallyTrivial (n : ℕ) : HasEtaleDepthGroup U F hF n ↔
    HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) n ∧ (3 ≤ n → ∀ W : X.Etale,
      have : Etale W.hom := W.prop
      ∀ R : Torsor (W.hom ⁻¹ᵁ U).toScheme.smallEtaleTopology
        (restrictGroup (restrictGroup F W.hom) (W.hom ⁻¹ᵁ U).ι),
        R.IsLocallyTrivialAlong W.left.smallEtaleTopology (Etale.pullback (W.hom ⁻¹ᵁ U).ι)) := by
  rw [hasEtaleDepthGroup_iff_bis]
  refine and_congr_right fun h₀ ↦ ⟨fun h hn W ↦ ?_, fun h W hn ↦ ?_⟩
  · intro _ R
    obtain ⟨c, hc⟩ := (h W hn).2 R.class
    obtain ⟨P, rfl⟩ := H1.mk_surjective c
    obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 hc
    exact isLocallyTrivialAlong_of_iso e
  · refine ⟨((hasEtaleDepthGroup_iff_bis U F hF 2).2 ⟨h₀.mono U _ (by lia), fun _ h ↦ by lia⟩).2 W |>.1
      le_rfl, fun c ↦ ?_⟩
    have : Etale W.hom := W.prop
    have h₁ : HasEtaleDepth (W.hom ⁻¹ᵁ U) (PresheafOfGroups.toSheaf (restrictGroup F W.hom)
      (isSheaf_restrictGroup hF W.hom)) 2 := (h₀.mono U _ (by lia)).etaleRestrict W.hom
    obtain ⟨R, rfl⟩ := H1.mk_surjective c
    obtain ⟨P, ⟨e⟩⟩ := exists_torsorRestrict_iso h₁ R (h hn W R)
    exact ⟨P.class, (Torsor.class_eq_class_iff _ _).2 ⟨e⟩⟩

/-- The restriction functor of XIV.1.4, from the torsors on `W` to the torsors on the part `W_U` over
`U`. -/
abbrev torsorRestrictFunctor (W : X.Etale) : have : Etale W.hom := W.prop
    Torsor W.left.smallEtaleTopology (restrictGroup F W.hom) ⥤
      Torsor (W.hom ⁻¹ᵁ U).toScheme.smallEtaleTopology
        (restrictGroup (restrictGroup F W.hom) (W.hom ⁻¹ᵁ U).ι) :=
  have : Etale W.hom := W.prop
  torsorRestrict (W.hom ⁻¹ᵁ U) (restrictGroup F W.hom)

/-- **XIV.1.4**, depth `≥ 1`: if and only if restriction of torsors is faithful over every étale scheme. -/
theorem hasEtaleDepthGroup_one_iff : HasEtaleDepthGroup U F hF 1 ↔
    ∀ W : X.Etale, (torsorRestrictFunctor U F W).Faithful := by
  constructor
  · intro h W
    have : Etale W.hom := W.prop
    exact faithful_torsorRestrict (hG := isSheaf_restrictGroup hF W.hom) (h.1.etaleRestrict W.hom)
  · intro h
    refine ⟨(hasEtaleDepth_iff_hasSectionDepth U _ 1).2 fun W ↦ ⟨fun _ ↦ ?_, fun h2 ↦ by lia⟩,
      fun W ↦ ⟨fun h2 ↦ by lia, fun h2 ↦ by lia⟩⟩
    have : Etale W.hom := W.prop
    have := h W
    exact injective_of_faithful (V := W.hom ⁻¹ᵁ U) (isSheaf_restrictGroup hF W.hom)

/-- **XIV.1.4**, depth `≥ 2`: if and only if restriction of torsors is fully faithful over every étale
scheme. -/
theorem hasEtaleDepthGroup_two_iff : HasEtaleDepthGroup U F hF 2 ↔
    ∀ W : X.Etale, (torsorRestrictFunctor U F W).Full ∧ (torsorRestrictFunctor U F W).Faithful := by
  constructor
  · intro h W
    have : Etale W.hom := W.prop
    have h₁ : HasEtaleDepth (W.hom ⁻¹ᵁ U) (PresheafOfGroups.toSheaf (restrictGroup F W.hom)
      (isSheaf_restrictGroup hF W.hom)) 2 := h.1.etaleRestrict W.hom
    exact ⟨full_torsorRestrict h₁, faithful_torsorRestrict (h₁.mono _ _ one_le_two)⟩
  · intro h
    refine (hasEtaleDepthGroup_iff_bis U F hF 2).2
      ⟨(hasEtaleDepth_iff_hasSectionDepth U _ 2).2 fun W ↦ ?_, fun _ h ↦ by lia⟩
    have : Etale W.hom := W.prop
    obtain ⟨h₁, h₂⟩ := h W
    have h₃ := injective_of_faithful (V := W.hom ⁻¹ᵁ U) (isSheaf_restrictGroup hF W.hom)
    exact ⟨fun _ ↦ h₃, fun _ ↦
      ⟨h₃, surjective_of_full (V := W.hom ⁻¹ᵁ U) (isSheaf_restrictGroup hF W.hom)⟩⟩

/-- **XIV.1.4**, depth `≥ 3`: if and only if restriction of torsors is an equivalence over every étale
scheme. -/
theorem hasEtaleDepthGroup_three_iff : HasEtaleDepthGroup U F hF 3 ↔
    ∀ W : X.Etale, (torsorRestrictFunctor U F W).IsEquivalence := by
  constructor
  · intro h W
    obtain ⟨h₁, h₂⟩ := (hasEtaleDepthGroup_two_iff U F hF).1 (h.mono (by lia)) W
    have h₃ : (torsorRestrictFunctor U F W).EssSurj := ⟨fun R ↦ by
      obtain ⟨c, hc⟩ := ((h.2 W).2 le_rfl).2 R.class
      obtain ⟨P, rfl⟩ := H1.mk_surjective c
      obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 hc
      exact ⟨P, ⟨e⟩⟩⟩
    exact { }
  · intro h
    have h₂ := (hasEtaleDepthGroup_two_iff U F hF).2 fun W ↦ ⟨(h W).full, (h W).faithful⟩
    refine (hasEtaleDepthGroup_iff_bis U F hF 3).2 ⟨?_, fun W _ ↦ ⟨(h₂.2 W).1 le_rfl, fun c ↦ ?_⟩⟩
    · intro W W' i hi
      have h₃ := h₂.1 i hi
      exact ⟨fun _ ↦ h₃.1 one_le_two, fun _ ↦ h₃.2 le_rfl⟩
    · obtain ⟨R, rfl⟩ := H1.mk_surjective c
      have := (h W).essSurj
      let e := (torsorRestrictFunctor U F W).objObjPreimageIso R
      exact ⟨((torsorRestrictFunctor U F W).objPreimage R).class, (Torsor.class_eq_class_iff _ _).2 ⟨e⟩⟩

end Definition

end SGA.SGA2.ExposeXIV
