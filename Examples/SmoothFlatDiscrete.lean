import SquareKit.Internal.Cubical.SmoothFlatDiscrete

/-! Change the type presentation before using the induction result
on a box. Read the separate computation and both recoveries. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothFlatDiscrete
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Flat Flat.Source Mixed.Decoding
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ L}
    (s : SmallFibers.{u+1,u} p) (P : LocalOperations p)
    {m : B ⟶ A} {σ : L ⟶ K} (h : IsPullback m q p (delta σ))

theorem discrete_at :
    (evidenceAt s P h).val = delta σ ≫ (idempotent s P).choose_spec.choose ∧
    (evidenceAt s P h).val ≫ EquivalenceSpace.forget (Flat.display (Flat.display p)) (Flat.display p) =
      EquivalenceSpace.transpose (Flat.square (Flat.square h)) (Flat.square h)
        ((outerExit P).pull (Flat.square h)).over ∧
    ∃ (c : EtaChange h) (W : VerticalInverse (Flat.display (Flat.display q)) (Flat.display q)
      ((outerExit P).pull (Flat.square h)).read),
      W.inv = Flat.duplicate (q.app here) ∧
      (recovery s P).Restricts W (Flat.change (Flat.square h)) (Flat.change h) ∧
      W.left.reindex (Flat.box (Flat.display q)) =
        (etaMotive (q.app here)).line (etaAt s P h c.square).term ∧
      W.right.reindex (Flat.box q) = Line.const (Flat.box q) := by
  obtain ⟨c⟩ := eta_change h
  obtain ⟨W, e, t⟩ := recovery_pre s P h
  exact ⟨evidence_pre s P h, (evidenceAt s P h).property, c, W, e, t,
    left_box s P h c t, right_box s P h t⟩

open Crisp
variable (c : EtaChange h)

theorem computation_at :
    let R := etaAt s P h c.square
    delta (j (q.app here)) ≫ R.term = (reflexivity (q.app here)).choose ∧
    (computation (induce_over (first (localMap.app here) _) (motive (localMap.app here) _)
      decoderOps.lawful)).line (delta R.variableMap ≫ (beta decoderOps (localMap.app here)).choose) =
      Line.const ((reflexivity (q.app here)).choose ≫ ((etaCode s P).pre c.square).map) := by
  intro R
  exact ⟨R.on_box.trans (eta_datum s P h c), R.computation_eq.trans
    (congrArg (fun z => Line.const (z ≫ ((etaCode s P).pre c.square).map)) (eta_datum s P h c))⟩

example := (etaArguments s P).pre_id

example {J : Context.{u+1}} {C : Ordinary.{u+1}} {r : C ⟶ δ J}
    {n : C ⟶ B} {τ : J ⟶ L} (k : IsPullback n r q (delta τ)) (d : EtaChange k) :=
  (etaArguments s P).pre_comp (h.app here) c.square (k.app here) d.square

end Examples.SmoothFlatDiscrete
