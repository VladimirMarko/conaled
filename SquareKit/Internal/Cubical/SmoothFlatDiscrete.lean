import SquareKit.Internal.Cubical.SmoothPathChange
import SquareKit.Internal.Cubical.SmoothCrispApplication
import SquareKit.Internal.Cubical.SmoothEquivProjection
import SquareKit.Internal.Cubical.SmoothCohereChange

/-! Project the proof of discreteness at the outer counit and pull
both recoveries. On a box the left recovery uses the restricted
crisp induction application. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling EquivalenceSpace
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ L}
    (s : SmallFibers.{u+1,u} p) (P : LocalOperations p)
    {m : B ⟶ A} {σ : L ⟶ K} (h : IsPullback m q p (delta σ))

abbrev outerExit := Evaluation.fromOps (imageOps (lawful P.lawful))

theorem discrete :
    Represents (Flat.display (Flat.display p)) (Flat.display p) (𝟙 _)
      (idempotent s P).choose_spec.choose (Flat.display (Flat.display p)) (Flat.display p)
      (outerExit P).read (𝟙 _) (𝟙 _) :=
  (idempotent s P).choose_spec.choose_spec.1

def evidence : ProofAt (IsPullback.of_id_fst (f := Flat.display (Flat.display p)))
    (IsPullback.of_id_fst (f := Flat.display p)) (outerExit P).over :=
  Represents.snd _ _ (discrete s P)

def evidenceAt : ProofAt (Flat.square (Flat.square h)) (Flat.square h)
    ((outerExit P).pull (Flat.square h)).over :=
  Represents.snd _ _ ((discrete s P).pre (Flat.square (Flat.square h)) (Flat.square h)
    ((outerExit P).pull (Flat.square h)).over ((outerExit P).pull_read (Flat.square h)))

theorem evidence_pre : (evidenceAt s P h).val = delta σ ≫ (evidence s P).val := rfl

theorem recovery_pre :
    ∃ W : VerticalInverse (Flat.display (Flat.display q)) (Flat.display q)
      ((outerExit P).pull (Flat.square h)).read,
      W.inv = Flat.duplicate (q.app here) ∧
      (recovery s P).Restricts W (Flat.change (Flat.square h)) (Flat.change h) := by
  obtain ⟨f, W, t⟩ := VerticalInverse.restrict_exists (Flat.square (Flat.square h))
    (Flat.square h) (recovery s P)
  have e : f = ((outerExit P).pull (Flat.square h)).read :=
    (Flat.square h).hom_ext (t.forward.trans ((outerExit P).pull_read (Flat.square h)).symm)
      (W.over.trans ((outerExit P).pull (Flat.square h)).over.symm)
  subst f
  refine ⟨W, (Flat.square (Flat.square h)).hom_ext ?_ (W.inv_over.trans (duplicate_over _).symm), t⟩
  have j : (recovery s P).inv = Flat.duplicate (p.app here) :=
    (idempotent s P).choose_spec.choose_spec.2.1
  exact t.backward.trans ((congrArg (Flat.change h ≫ ·) j).trans (duplicate_natural h.w).symm)

variable {T : Ordinary.{u+1}} {a : T ⟶ (etaMotive (p.app here)).total}
    {b : T ⟶ δ (V (q.app here))}
    (k : IsPullback a b (etaMotive (p.app here)).display (delta ((Flat.change h).app here)))

abbrev etaAt := (etaArguments s P).pre (h.app here) k

theorem on_box {W : VerticalInverse (Flat.display (Flat.display q)) (Flat.display q)
    ((outerExit P).pull (Flat.square h)).read}
    (t : (recovery s P).Restricts W (Flat.change (Flat.square h)) (Flat.change h)) :
    (W.left.reindex (Flat.box (Flat.display q))).post (Flat.change (Flat.square h)) =
      (etaMotive (p.app here)).line ((etaAt s P h k).term ≫ a) := by
  have w : (recovery s P).left.reindex (Flat.box (Flat.display p)) = etaLine s P :=
    (idempotent s P).choose_spec.choose_spec.2.2.1
  have y : Flat.box (Flat.display q) ≫ Flat.change (Flat.square h) =
      raw.map (Flat.change h) ≫ Flat.box (Flat.display p) := mapTrees_leaf _
  erw [etaAt, Crisp.Application.term_map, Vertical.Along.line_pre]
  refine (congrArg (fun H => Line.reindex H (Flat.box (Flat.display q))) t.left).trans ?_
  exact (congrArg (recovery s P).left.reindex y).trans
    (congrArg (fun H => Line.reindex H (raw.map (Flat.change h))) w)

abbrev EtaChange := Vertical.Along.Change (etaMotive (q.app here)) (etaMotive (p.app here))
  (Flat.change (Flat.square h)) (raw.map (Flat.change h))

theorem eta_change : Nonempty (EtaChange h) := by
  apply (Vertical.Along.changes (Flat.square (Flat.square h)) (i := raw.map (Flat.change h))
    ?_ (etaMotive (q.app here)) (etaMotive (p.app here))).1
  intro j
  cases j
  · change (Flat.eval (Flat.space q) ≫ Flat.duplicate (q.app here)) ≫
      Flat.change (Flat.square h) = _ ≫ Flat.eval (Flat.space p) ≫ Flat.duplicate (p.app here)
    have u : Flat.duplicate (q.app here) ≫ Flat.change (Flat.square h) =
        Flat.change h ≫ Flat.duplicate (p.app here) := duplicate_natural h.w
    erw [Category.assoc, u, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Flat.duplicate (p.app here))
      (constantMode.adjunction.counit.naturality (Flat.change h)).symm
  · exact mapTrees_leaf _

variable (c : EtaChange h)

theorem eta_datum :
    (etaArguments s P).datum (h.app here) c.square = (reflexivity (q.app here)).choose := by
  apply c.square.hom_ext
  · refine ((etaArguments s P).datum_map (h.app here) c.square).trans ?_
    apply (etaMotive (p.app here)).line_ext
    · erw [Category.assoc, (reflexivity (p.app here)).choose_spec.1, Category.assoc, c.square.w,
        ← Category.assoc, (reflexivity (q.app here)).choose_spec.1]
      exact (congrArg delta (unit_natural (h.app here).w)).symm
    · rw [Vertical.Along.line_pre, (reflexivity (p.app here)).choose_spec.2, c.line_map,
        (reflexivity (q.app here)).choose_spec.2]
      have u : delta (m.app here) ≫ delta (j (p.app here)) ≫ Flat.box (Flat.display p) =
        (delta (j (q.app here)) ≫ Flat.box (Flat.display q)) ≫ Flat.change (Flat.square h) := by
        have x : Flat.box (Flat.display q) ≫ Flat.change (Flat.square h) =
            raw.map (Flat.change h) ≫ Flat.box (Flat.display p) := mapTrees_leaf _
        erw [Category.assoc, x]
        exact congrArg (fun f => delta f ≫ Flat.box (Flat.display p)) (unit_natural (h.app here).w).symm
      exact congrArg Line.const u
  · exact (c.square.lift_snd _ _ _).trans (reflexivity (q.app here)).choose_spec.1.symm

theorem left_box {W : VerticalInverse (Flat.display (Flat.display q)) (Flat.display q)
    ((outerExit P).pull (Flat.square h)).read}
    (t : (recovery s P).Restricts W (Flat.change (Flat.square h)) (Flat.change h)) :
    W.left.reindex (Flat.box (Flat.display q)) =
      (etaMotive (q.app here)).line (etaAt s P h c.square).term := by
  have e := on_box s P h c.square t
  rw [c.line_map] at e
  apply Line.ext
  intro X I z i
  apply Types.ext_of_isPullback (((Flat.square (Flat.square h)).app X).app I)
  · exact congrArg (fun L => Line.val L z i) e
  · have w := (etaMotive (q.app here)).line_above (etaAt s P h c.square).term z i
    have y : (etaAt s P h c.square).term ≫ (etaMotive (q.app here)).display ≫
        raw.map (Flat.display q) = raw.map (Flat.display q) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ raw.map (Flat.display q))
        (etaAt s P h c.square).over).trans (Category.id_comp _))
    exact (W.left_over (atLabel (Flat.box (Flat.display q)) z) i).trans
      ((congrArg (fun f => atLabel f z) (leaf_over (raw.map (Flat.display q)))).trans
        ((congrArg (fun f => atLabel f z) y.symm).trans w.symm))

theorem right_box {W : VerticalInverse (Flat.display (Flat.display q)) (Flat.display q)
    ((outerExit P).pull (Flat.square h)).read}
    (t : (recovery s P).Restricts W (Flat.change (Flat.square h)) (Flat.change h)) :
    W.right.reindex (Flat.box q) = Line.const (Flat.box q) := by
  have e : (recovery s P).right.reindex (Flat.box p) = Line.const (Flat.box p) :=
    (idempotent s P).choose_spec.choose_spec.2.2.2
  have l : Flat.box q ≫ Flat.change h = raw.map m ≫ Flat.box p := mapTrees_leaf _
  have z : (W.right.reindex (Flat.box q)).post (Flat.change h) =
      (Line.const (Flat.box q)).post (Flat.change h) := by
    refine (congrArg (fun H => Line.reindex H (Flat.box q)) t.right).trans ?_
    exact (congrArg (recovery s P).right.reindex l).trans
      ((congrArg (fun H => Line.reindex H (raw.map m)) e).trans (congrArg Line.const l.symm))
  apply Line.ext
  intro X I x i
  apply Types.ext_of_isPullback (((Flat.square h).app X).app I)
  · exact congrArg (fun L => Line.val L x i) z
  · exact W.right_over (atLabel (Flat.box q) x) i

end SquareKit.Cubical.SmoothModes.Flat.Source
