import SquareKit.ClosedComparison

/-! Canonical exceptional-Hom transport from compatible ordinary, tensor and
exceptional squares. Endpoint maps and their pasting laws are derived as mates. -/
set_option autoImplicit false

namespace CategoryTheory.ExceptionalInternalHom.Transport
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.TwoSquare
universe vC vD vC' vD' vC'' vD'' uC uD uC' uD' uC'' uD''
variable {C : Type uC} {D : Type uD} {C' : Type uC'} {D' : Type uD'}
 [Category.{vC} C] [Category.{vD} D] [Category.{vC'} C'] [Category.{vD'} D']
 [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
 [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
 [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C']
 [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D']
 {pull : D ⥤ C} {push : C ⥤ D} {shriek : C ⥤ D} {extra : D ⥤ C}
 {pull' : D' ⥤ C'} {push' : C' ⥤ D'} {shriek' : C' ⥤ D'} {extra' : D' ⥤ C'}
 (ordinary : pull ⊣ push) (exceptional : shriek ⊣ extra)
 (ordinary' : pull' ⊣ push') (exceptional' : shriek' ⊣ extra')
 {q : D ⥤ D'} {r : C ⥤ C'}
 (μq : TensorComparison q) (μr : TensorComparison r)
 (c : TwoSquare q pull pull' r) (γ : TwoSquare r shriek shriek' q)

/-- Tensor comparison with the exceptional coefficient comparison. -/
def leftSquare (A : C) : TwoSquare q (tensorRight (shriek.obj A))
    (tensorRight (shriek'.obj (r.obj A))) q :=
  (μq.square (shriek.obj A)).whiskerRight ((curriedTensor D').flip.map (γ.app A))

/-- Pasting the ordinary, tensor and exceptional squares. -/
def rightSquare (A : C) : TwoSquare q (pull ⋙ (tensorRight A ⋙ shriek))
    (pull' ⋙ (tensorRight (r.obj A) ⋙ shriek')) q :=
  c ≫ᵥ (μr.square A ≫ᵥ γ)

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [SymmetricCategory D] [MonoidalClosed D] [MonoidalCategory C']
  [SymmetricCategory C'] [MonoidalClosed C'] [SymmetricCategory D']
  [MonoidalClosed D'] in
/-- Components of the left square expose the tensor and reverse exceptional comparisons. -/
theorem leftSquare_app (A : C) (T : D) :
    (leftSquare μq γ A).app T =
      (q.obj T ◁ γ.app A) ≫ (μq.square (shriek.obj A)).app T := rfl

omit [SymmetricCategory C] [MonoidalClosed C] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalClosed D] [SymmetricCategory C']
  [MonoidalClosed C'] [MonoidalCategory D'] [SymmetricCategory D']
  [MonoidalClosed D'] in
/-- Components of the right square expose all three supplied comparisons. -/
theorem rightSquare_app (A : C) (T : D) :
    (rightSquare μr c γ A).app T =
      shriek'.map (c.app T ▷ r.obj A) ≫
        shriek'.map ((μr.square A).app (pull.obj T)) ≫ γ.app (pull.obj T ⊗ A) := by
  simp [rightSquare, TwoSquare.vComp]

/-- Invertible primitive tensor and exceptional maps make the left square invertible. -/
instance leftSquare_isIso (A : C) (T : D)
    [IsIso (γ.app A)] [IsIso ((μq.square (shriek.obj A)).app T)] :
    IsIso ((leftSquare μq γ A).app T) := by
  rw [leftSquare_app]
  infer_instance

/-- Invertibility here concerns primitive squares, not their possibly noninvertible mates. -/
instance rightSquare_isIso (A : C) (T : D)
    [IsIso (c.app T)] [IsIso ((μr.square A).app (pull.obj T))]
    [IsIso (γ.app (pull.obj T ⊗ A))] : IsIso ((rightSquare μr c γ A).app T) := by
  simp only [rightSquare_app]
  infer_instance

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [SymmetricCategory D] [MonoidalClosed D] [MonoidalCategory C']
  [SymmetricCategory C'] [MonoidalClosed C'] [SymmetricCategory D']
  [MonoidalClosed D'] in
/-- The inverse left square is the paper's tensor comparison followed by alpha. -/
theorem leftSquare_inv (A : C) (T : D)
    [IsIso (γ.app A)] [IsIso ((μq.square (shriek.obj A)).app T)] :
    inv ((leftSquare μq γ A).app T) =
      inv ((μq.square (shriek.obj A)).app T) ≫ (q.obj T ◁ inv (γ.app A)) := by
  simp only [leftSquare_app, IsIso.inv_comp]
  congr 1
  exact ((tensorLeft (q.obj T)).map_inv (γ.app A)).symm

omit [SymmetricCategory C] [MonoidalClosed C] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalClosed D] [SymmetricCategory C']
  [MonoidalClosed C'] [MonoidalCategory D'] [SymmetricCategory D']
  [MonoidalClosed D'] in
/-- The inverse right square exposes alpha and the inverse tensor/pullback comparisons. -/
theorem rightSquare_inv (A : C) (T : D)
    [IsIso (c.app T)] [IsIso ((μr.square A).app (pull.obj T))]
    [IsIso (γ.app (pull.obj T ⊗ A))] :
    inv ((rightSquare μr c γ A).app T) =
      inv (γ.app (pull.obj T ⊗ A)) ≫ shriek'.map (inv ((μr.square A).app (pull.obj T))) ≫
        shriek'.map (inv (c.app T) ▷ r.obj A) := by
  simp only [rightSquare_app]
  simp only [IsIso.inv_comp, ← Functor.map_inv, Category.assoc]
  congr 2
  exact congrArg shriek'.map (((tensorRight (r.obj A)).map_inv (c.app T)).symm)

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C']
  [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D'] in
/-- The ordinary mate satisfies its counit characterization without an extra law. -/
theorem ordinary_counit (X : C) :
    pull'.map ((mateEquiv ordinary ordinary' c).app X) ≫ ordinary'.counit.app (r.obj X) =
      c.app (push.obj X) ≫ r.map (ordinary.counit.app X) :=
  mateEquiv_counit ordinary ordinary' c X

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C']
  [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D'] in
/-- The exceptional mate supplies the paper's exceptional counit equation. -/
theorem exceptional_counit (B : D) :
    shriek'.map ((mateEquiv exceptional exceptional' γ).app B) ≫ exceptional'.counit.app (q.obj B) =
      γ.app (extra.obj B) ≫ q.map (exceptional.counit.app B) :=
  mateEquiv_counit exceptional exceptional' γ B

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C'] in
/-- Identification of the left endpoint, including contravariance of gamma. -/
theorem left_mate (A : C) (B : D) :
    (mateEquiv (rightAdj (shriek.obj A)) (rightAdj (shriek'.obj (r.obj A)))
      (leftSquare μq γ A)).app B =
    (μq.closed (shriek.obj A)).app B ≫ (MonoidalClosed.pre (γ.app A)).app (q.obj B) := by
  rw [leftSquare, TensorComparison.closed_pre]
  rfl

omit [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D'] in
/-- Identification of the right endpoint with the three canonical mates. -/
theorem right_mate (A : C) (B : D) :
    (mateEquiv (composite ordinary exceptional A)
      (composite ordinary' exceptional' (r.obj A)) (rightSquare μr c γ A)).app B =
    (mateEquiv ordinary ordinary' c).app ((ihom A).obj (extra.obj B)) ≫
      push'.map ((μr.closed A).app (extra.obj B)) ≫
      push'.map ((ihom (r.obj A)).map ((mateEquiv exceptional exceptional' γ).app B)) := by
  simp only [rightSquare, composite, mateEquiv_hcomp]
  simp [TwoSquare.hComp, TensorComparison.closed, Category.assoc]

/-- The canonical left endpoint map. -/
noncomputable def leftEndpoint (A : C) (B : D) :=
  (μq.closed (shriek.obj A)).app B ≫ (MonoidalClosed.pre (γ.app A)).app (q.obj B)

/-- The canonical right endpoint map. -/
noncomputable def rightEndpoint (A : C) (B : D) :=
  (mateEquiv ordinary ordinary' c).app ((ihom A).obj (extra.obj B)) ≫
    push'.map ((μr.closed A).app (extra.obj B)) ≫
    push'.map ((ihom (r.obj A)).map ((mateEquiv exceptional exceptional' γ).app B))

variable (pf : ProjectionFormula pull shriek) (pf' : ProjectionFormula pull' shriek')

/-- Compatibility with the selected projection formula, before taking any mates. -/
def Compatible : Prop := ∀ (A : C) (T : D),
    (rightSquare μr c γ A).app T ≫ q.map ((pf.iso A).hom.app T) =
      (pf'.iso (r.obj A)).hom.app (q.obj T) ≫ (leftSquare μq γ A).app T

omit [SymmetricCategory C] [MonoidalClosed C] [SymmetricCategory D]
  [MonoidalClosed D] [SymmetricCategory C'] [MonoidalClosed C']
  [SymmetricCategory D'] [MonoidalClosed D'] in
/-- Under invertible structural squares, the oriented compatibility is precisely
PF-BC: inverse exceptional/tensor exchange then target PF equals source PF then
inverse target tensor/exceptional exchange. -/
theorem compatible_iff_pf_baseChange
    [∀ A T, IsIso ((leftSquare μq γ A).app T)]
    [∀ A T, IsIso ((rightSquare μr c γ A).app T)] :
    Compatible μq μr c γ pf pf' ↔ ∀ A T,
      inv ((rightSquare μr c γ A).app T) ≫ (pf'.iso (r.obj A)).hom.app (q.obj T) =
        q.map ((pf.iso A).hom.app T) ≫ inv ((leftSquare μq γ A).app T) := by
  constructor
  · intro h A T
    apply (cancel_epi ((rightSquare μr c γ A).app T)).mp
    apply (cancel_mono ((leftSquare μq γ A).app T)).mp
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using (h A T).symm
  · intro h A T
    have ht := congrArg (fun f => (rightSquare μr c γ A).app T ≫ f ≫
      (leftSquare μq γ A).app T) (h A T)
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id] using ht.symm

/-- The selected exceptional-Hom map transports through the canonical endpoints. -/
theorem hom_transport (h : Compatible μq μr c γ pf pf') (A : C) (B : D) :
    q.map ((iso ordinary exceptional pf A).hom.app B) ≫
        rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B =
      leftEndpoint μq γ A B ≫ (iso ordinary' exceptional' pf' (r.obj A)).hom.app (q.obj B) := by
  have hp : (rightSquare μr c γ A).whiskerLeft (pf.iso A).hom =
      (leftSquare μq γ A).whiskerRight (pf'.iso (r.obj A)).hom := by
    ext T
    exact h A T
  have hm := congrArg
    (mateEquiv (rightAdj (shriek.obj A)) (composite ordinary' exceptional' (r.obj A))) hp
  rw [conjugateEquiv_mateEquiv_vcomp (rightAdj (shriek.obj A))
    (composite ordinary exceptional A) (composite ordinary' exceptional' (r.obj A)),
    mateEquiv_conjugateEquiv_vcomp (rightAdj (shriek.obj A))
      (rightAdj (shriek'.obj (r.obj A))) (composite ordinary' exceptional' (r.obj A))] at hm
  have hb := congr_app hm B
  simpa only [iso, conjugateIsoEquiv_apply_hom, leftEndpoint, rightEndpoint,
    left_mate, right_mate, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] using hb

/-- Inverse H transport needs no inverse for either endpoint comparison. -/
theorem inv_transport (h : Compatible μq μr c γ pf pf') (A : C) (B : D) :
    q.map ((iso ordinary exceptional pf A).inv.app B) ≫ leftEndpoint μq γ A B =
      rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B ≫
        (iso ordinary' exceptional' pf' (r.obj A)).inv.app (q.obj B) := by
  have hh := hom_transport ordinary exceptional ordinary' exceptional' μq μr c γ pf pf' h A B
  apply (cancel_epi (q.map ((iso ordinary exceptional pf A).hom.app B))).mp
  simp only [← Category.assoc, ← q.map_comp, Iso.hom_inv_id_app, Functor.map_id,
    Category.id_comp]
  rw [hh]
  simp
/-- Conjugation needs an invertible left endpoint, separately from the map square. -/
theorem hom_conjugate (h : Compatible μq μr c γ pf pf') (A : C) (B : D)
    [IsIso (leftEndpoint μq γ A B)] :
    inv (leftEndpoint μq γ A B) ≫ q.map ((iso ordinary exceptional pf A).hom.app B) ≫
      rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B =
      (iso ordinary' exceptional' pf' (r.obj A)).hom.app (q.obj B) := by
  rw [hom_transport ordinary exceptional ordinary' exceptional' μq μr c γ pf pf' h A B]
  simp

/-- The inverse conjugation formula needs an invertible right endpoint. -/
theorem inv_conjugate (h : Compatible μq μr c γ pf pf') (A : C) (B : D)
    [IsIso (rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B)] :
    inv (rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B) ≫
      q.map ((iso ordinary exceptional pf A).inv.app B) ≫ leftEndpoint μq γ A B =
      (iso ordinary' exceptional' pf' (r.obj A)).inv.app (q.obj B) := by
  rw [inv_transport ordinary exceptional ordinary' exceptional' μq μr c γ pf pf' h A B]
  simp

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C'] in
/-- Target covariance of the left comparison comes from its natural mate. -/
theorem leftEndpoint_naturality_target (A : C) {B B' : D} (b : B ⟶ B') :
    q.map ((ihom (shriek.obj A)).map b) ≫ leftEndpoint μq γ A B' =
      leftEndpoint μq γ A B ≫ (ihom (shriek'.obj (r.obj A))).map (q.map b) := by
  have h := (mateEquiv (rightAdj (shriek.obj A)) (rightAdj (shriek'.obj (r.obj A)))
    (leftSquare μq γ A)).naturality b
  simpa only [Functor.comp_map, left_mate, leftEndpoint] using h

omit [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D'] in
/-- Target covariance of the right comparison comes from its natural mate. -/
theorem rightEndpoint_naturality_target (A : C) {B B' : D} (b : B ⟶ B') :
    q.map (push.map ((ihom A).map (extra.map b))) ≫
        rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B' =
      rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B ≫
        push'.map ((ihom (r.obj A)).map (extra'.map (q.map b))) := by
  have h := (mateEquiv (composite ordinary exceptional A)
    (composite ordinary' exceptional' (r.obj A)) (rightSquare μr c γ A)).naturality b
  simpa only [Functor.comp_map, right_mate, rightEndpoint] using h

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C'] in
/-- Coefficient contravariance keeps the reverse exceptional square in its actual direction. -/
theorem leftEndpoint_naturality_coefficient {A A' : C} (a : A' ⟶ A) (B : D) :
    q.map ((MonoidalClosed.pre (shriek.map a)).app B) ≫ leftEndpoint μq γ A' B =
      leftEndpoint μq γ A B ≫ (MonoidalClosed.pre (shriek'.map (r.map a))).app (q.obj B) := by
  have hc := congr_app (μq.closed_naturality (shriek.map a)) B
  simp only [TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app] at hc
  have hg := γ.naturality a
  simp only [Functor.comp_map] at hg
  have hp := congrArg (fun f => (MonoidalClosed.pre f).app (q.obj B)) hg
  simp only [MonoidalClosed.pre_map, NatTrans.comp_app] at hp
  unfold leftEndpoint
  rw [← Category.assoc, ← hc, Category.assoc, ← hp, ← Category.assoc]

omit [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D'] in
/-- Coefficient contravariance of beta, chi and delta is derived from naturality. -/
theorem rightEndpoint_naturality_coefficient {A A' : C} (a : A' ⟶ A) (B : D) :
    q.map (push.map ((MonoidalClosed.pre a).app (extra.obj B))) ≫
        rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A' B =
      rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B ≫
        push'.map ((MonoidalClosed.pre (r.map a)).app (extra'.obj (q.obj B))) := by
  have hb := (mateEquiv ordinary ordinary' c).naturality ((MonoidalClosed.pre a).app (extra.obj B))
  simp only [Functor.comp_map] at hb
  have hc := congr_app (μr.closed_naturality a) (extra.obj B)
  simp only [TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app] at hc
  have hd := (MonoidalClosed.pre (r.map a)).naturality ((mateEquiv exceptional exceptional' γ).app B)
  dsimp only [Functor.comp_obj] at hd
  have hcd : r.map ((MonoidalClosed.pre a).app (extra.obj B)) ≫
      (μr.closed A').app (extra.obj B) ≫
        (ihom (r.obj A')).map ((mateEquiv exceptional exceptional' γ).app B) =
      (μr.closed A).app (extra.obj B) ≫
        (ihom (r.obj A)).map ((mateEquiv exceptional exceptional' γ).app B) ≫
          (MonoidalClosed.pre (r.map a)).app (extra'.obj (q.obj B)) := by
    rw [← Category.assoc, ← hc, Category.assoc, ← hd]
  have hm := congrArg push'.map hcd
  simp only [Functor.map_comp] at hm
  unfold rightEndpoint
  rw [← Category.assoc, ← Category.assoc, hb]
  simpa only [Category.assoc] using
    congrArg (fun f => (mateEquiv ordinary ordinary' c).app ((ihom A).obj (extra.obj B)) ≫ f) hm

omit [SymmetricCategory C] [MonoidalClosed C] [SymmetricCategory D]
  [MonoidalClosed D] in
/-- Identity interpretation preserves the selected PF. -/
theorem compatible_identity : Compatible (TensorComparison.identity (C := D))
    (TensorComparison.identity (C := C)) (TwoSquare.hId pull) (TwoSquare.hId shriek) pf pf := by
  intro A T
  simp [rightSquare, leftSquare, TensorComparison.identity, TwoSquare.hId,
    TwoSquare.vComp, TwoSquare.whiskerRight]

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] in
/-- The identity left endpoint is the identity map. -/
theorem leftEndpoint_identity (A : C) (B : D) :
    leftEndpoint TensorComparison.identity (TwoSquare.hId shriek) A B = 𝟙 _ := by
  simp [leftEndpoint, TensorComparison.closed_identity, TwoSquare.hId]

omit [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D] in
/-- The identity right endpoint is the identity map. -/
theorem rightEndpoint_identity (A : C) (B : D) :
    rightEndpoint ordinary exceptional ordinary exceptional TensorComparison.identity
      (TwoSquare.hId pull) (TwoSquare.hId shriek) A B = 𝟙 _ := by
  simp [rightEndpoint, TensorComparison.closed_identity, TwoSquare.hId, mateEquiv]

variable {C'' : Type uC''} {D'' : Type uD''}
 [Category.{vC''} C''] [Category.{vD''} D'']
 [MonoidalCategory C''] [SymmetricCategory C''] [MonoidalClosed C'']
 [MonoidalCategory D''] [SymmetricCategory D''] [MonoidalClosed D'']
 {pull'' : D'' ⥤ C''} {push'' : C'' ⥤ D''} {shriek'' : C'' ⥤ D''} {extra'' : D'' ⥤ C''}
 (ordinary'' : pull'' ⊣ push'') (exceptional'' : shriek'' ⊣ extra'')
 {q' : D' ⥤ D''} {r' : C' ⥤ C''}
 (νq : TensorComparison q') (νr : TensorComparison r')
 (c' : TwoSquare q' pull' pull'' r') (γ' : TwoSquare r' shriek' shriek'' q')

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [SymmetricCategory D] [MonoidalClosed D] [MonoidalCategory C']
  [SymmetricCategory C'] [MonoidalClosed C'] [SymmetricCategory D']
  [MonoidalClosed D'] [MonoidalCategory C''] [SymmetricCategory C'']
  [MonoidalClosed C''] [SymmetricCategory D''] [MonoidalClosed D''] in
/-- The left tensor square for pasted primitive data is the pasted left square. -/
theorem leftSquare_comp (A : C) :
    leftSquare (μq.comp νq) (γ ≫ₕ γ') A =
      leftSquare μq γ A ≫ₕ leftSquare νq γ' (r.obj A) := by
  ext T
  simp only [leftSquare, TensorComparison.comp, TwoSquare.whiskerRight_app,
    TwoSquare.hComp_app, Functor.comp_obj, Functor.map_comp, NatTrans.comp_app]
  change ((q'.obj (q.obj T) ◁ γ'.app (r.obj A)) ≫
      (q'.obj (q.obj T) ◁ q'.map (γ.app A))) ≫
      ((νq.square (q.obj (shriek.obj A))).app (q.obj T) ≫ q'.map ((μq.square (shriek.obj A)).app T)) =
    ((q'.obj (q.obj T) ◁ γ'.app (r.obj A)) ≫ (νq.square (shriek'.obj (r.obj A))).app (q.obj T)) ≫
      (q'.map (q.obj T ◁ γ.app A) ≫ q'.map ((μq.square (shriek.obj A)).app T))
  have hn := νq.naturality (γ.app A) (q.obj T)
  dsimp only [Functor.comp_obj] at hn
  rw [Category.assoc, ← Category.assoc (q'.obj (q.obj T) ◁ q'.map (γ.app A)),
    hn, Category.assoc, Category.assoc]

omit [SymmetricCategory C] [MonoidalClosed C] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalClosed D] [SymmetricCategory C']
  [MonoidalClosed C'] [MonoidalCategory D'] [SymmetricCategory D']
  [MonoidalClosed D'] [SymmetricCategory C''] [MonoidalClosed C'']
  [MonoidalCategory D''] [SymmetricCategory D''] [MonoidalClosed D''] in
/-- Interchange pastes all three left-adjoint squares. -/
theorem rightSquare_comp (A : C) :
    rightSquare (μr.comp νr) (c ≫ₕ c') (γ ≫ₕ γ') A =
      rightSquare μr c γ A ≫ₕ rightSquare νr c' γ' (r.obj A) := by
  unfold rightSquare TensorComparison.comp
  dsimp only
  rw [TwoSquare.hCompVCompHComp, TwoSquare.hCompVCompHComp]

variable (pf'' : ProjectionFormula pull'' shriek'')
omit [SymmetricCategory C] [MonoidalClosed C] [SymmetricCategory D]
  [MonoidalClosed D] [SymmetricCategory C'] [MonoidalClosed C']
  [SymmetricCategory D'] [MonoidalClosed D'] [SymmetricCategory C'']
  [MonoidalClosed C''] [SymmetricCategory D''] [MonoidalClosed D''] in
/-- Selected-PF compatibility is closed under composition of interpretations. -/
theorem compatible_comp (h : Compatible μq μr c γ pf pf')
    (h' : Compatible νq νr c' γ' pf' pf'') :
    Compatible (μq.comp νq) (μr.comp νr) (c ≫ₕ c') (γ ≫ₕ γ') pf pf'' := by
  intro A T
  rw [rightSquare_comp, leftSquare_comp]
  simp only [TwoSquare.hComp_app, Functor.comp_obj, Functor.comp_map]
  rw [Category.assoc, ← q'.map_comp, h A T, q'.map_comp,
    ← Category.assoc, h' (r.obj A) (q.obj T), Category.assoc]

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory C'] [SymmetricCategory C'] [MonoidalClosed C']
  [MonoidalCategory C''] [SymmetricCategory C''] [MonoidalClosed C''] in
/-- The derived left endpoint agrees with sequential transport. -/
theorem leftEndpoint_comp (A : C) (B : D) :
    leftEndpoint (μq.comp νq) (γ ≫ₕ γ') A B =
      q'.map (leftEndpoint μq γ A B) ≫ leftEndpoint νq γ' (r.obj A) (q.obj B) := by
  have h := congr_app (mateEquiv_vcomp (rightAdj (shriek.obj A))
    (rightAdj (shriek'.obj (r.obj A))) (rightAdj (shriek''.obj (r'.obj (r.obj A))))
    (leftSquare μq γ A) (leftSquare νq γ' (r.obj A))) B
  rw [← leftSquare_comp] at h
  have hl := left_mate (μq.comp νq) (γ ≫ₕ γ') A B
  dsimp only [Functor.comp_obj] at hl
  rw [hl] at h
  simpa only [TwoSquare.vComp_app, left_mate, leftEndpoint, Functor.comp_obj] using h

omit [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [MonoidalCategory D'] [SymmetricCategory D'] [MonoidalClosed D']
  [MonoidalCategory D''] [SymmetricCategory D''] [MonoidalClosed D''] in
/-- The derived right endpoint agrees with sequential transport. -/
theorem rightEndpoint_comp (A : C) (B : D) :
    rightEndpoint ordinary exceptional ordinary'' exceptional'' (μr.comp νr)
        (c ≫ₕ c') (γ ≫ₕ γ') A B =
      q'.map (rightEndpoint ordinary exceptional ordinary' exceptional' μr c γ A B) ≫
        rightEndpoint ordinary' exceptional' ordinary'' exceptional'' νr c' γ' (r.obj A) (q.obj B) := by
  have h := congr_app (mateEquiv_vcomp (composite ordinary exceptional A)
    (composite ordinary' exceptional' (r.obj A)) (composite ordinary'' exceptional'' (r'.obj (r.obj A)))
    (rightSquare μr c γ A) (rightSquare νr c' γ' (r.obj A))) B
  rw [← rightSquare_comp] at h
  have hr := right_mate ordinary exceptional ordinary'' exceptional'' (μr.comp νr)
    (c ≫ₕ c') (γ ≫ₕ γ') A B
  dsimp only [Functor.comp_obj] at hr
  rw [hr] at h
  simpa only [TwoSquare.vComp_app, right_mate, rightEndpoint, Functor.comp_obj] using h
end CategoryTheory.ExceptionalInternalHom.Transport
