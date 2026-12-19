import SquareKit.Internal.Cubical.SmoothCrispLine

/-! Pull the motive and its datum through the same argument square.
Retain the chosen induction and the separate computation term. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Application
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u
variable {A B C K L J : Context.{u}} {D M N T : Ordinary.{u}}
    {p : A ⟶ K} {r : B ⟶ L} {m : B ⟶ A} {σ : L ⟶ K} {e : IsPullback m r p σ}
    {q : M ⟶ D} {d : N ⟶ δ (V r)} {Q : LocalOperations q} {P : LocalOperations d}
    {c : LocalCode P Q} {z : δ B ⟶ N} (R : Application Q c z e)
    {s : C ⟶ J} {n : C ⟶ B} {τ : J ⟶ L} (h : IsPullback n s r τ)
    {a : T ⟶ N} {b : T ⟶ δ (V s)} (k : IsPullback a b d (delta ((action h.w).app here)))

def datum := k.lift (delta n ≫ z) (delta (j s)) (by
  have t : z ≫ d = delta (j r) := by rw [← R.on_box, Category.assoc, R.over, Category.comp_id]
  rw [Category.assoc, t]
  exact congrArg delta (unit_natural h.w).symm)

theorem datum_map : R.datum h k ≫ a = delta n ≫ z := k.lift_fst _ _ _

def pre : Application Q (c.pre k) (R.datum h k) (h.paste_horiz e) where
  contextMap := τ ≫ R.contextMap
  variableMap := n ≫ R.variableMap
  square := h.paste_horiz R.square
  term := k.lift (delta ((action h.w).app here) ≫ R.term) (𝟙 _)
    (by rw [Category.assoc, R.over, Category.comp_id, Category.id_comp])
  base_eq := (Category.assoc _ _ _).trans (congrArg (τ ≫ ·) R.base_eq)
  variable_eq := (Category.assoc _ _ _).trans (congrArg (n ≫ ·) R.variable_eq)
  over := k.lift_snd _ _ _
  value := by
    change _ ≫ a ≫ c.map = _
    erw [← Category.assoc, k.lift_fst, Category.assoc, R.value]
    exact congrArg (fun f => delta (NatTrans.app f here) ≫ chosen Q p)
      (action_comp h.w R.square.w).symm
  on_box := by
    apply k.hom_ext
    · rw [Category.assoc, k.lift_fst, R.datum_map]
      refine Eq.trans ?_ (congrArg (delta n ≫ ·) R.on_box)
      exact congrArg (fun f => delta f ≫ R.term) (unit_natural h.w)
    · rw [Category.assoc, k.lift_snd, Category.comp_id, datum, k.lift_snd]
  computation_eq := by
    change (computation (induce_over (first p D) (motive p D) Q.lawful)).line (delta n ≫ delta R.variableMap ≫ (beta Q p).choose) =
      Line.const (R.datum h k ≫ a ≫ c.map)
    rw [Vertical.Along.line_pre, R.computation_eq, ← Category.assoc, R.datum_map]
    rfl

theorem term_map : (R.pre h k).term ≫ a = delta ((action h.w).app here) ≫ R.term :=
  k.lift_fst _ _ _

variable {C' J' : Context.{u}} {s' : C' ⟶ J'} {n' : C' ⟶ C} {τ' : J' ⟶ J}
    (h' : IsPullback n' s' s τ') {T' : Ordinary.{u}}
    {a' : T' ⟶ T} {b' : T' ⟶ δ (V s')} (k' : IsPullback a' b' b (delta ((action h'.w).app here)))

include k k' in
theorem pasted :
    IsPullback (a' ≫ a) b' d (delta ((action (h'.paste_horiz h).w).app here)) := by
  rw [action_comp h'.w h.w]
  exact k'.paste_horiz k

theorem pre_comp :
    ((R.pre h k).pre h' k').term = (R.pre (h'.paste_horiz h) (pasted h k h' k')).term ∧
    (R.pre h k).datum h' k' = R.datum (h'.paste_horiz h) (pasted h k h' k') := by
  have j := pasted h k h' k'
  constructor
  · apply j.hom_ext
    · erw [← Category.assoc, term_map, Category.assoc, term_map, term_map, action_comp h'.w h.w]
      rfl
    · rw [over, over]
  · apply j.hom_ext
    · erw [← Category.assoc, datum_map, Category.assoc, datum_map, datum_map]
      rfl
    · unfold datum
      rw [k'.lift_snd, j.lift_snd]

theorem pre_id :
    (R.pre (IsPullback.of_id_fst (f := r))
      (show IsPullback (𝟙 N) d d (delta ((action (IsPullback.of_id_fst (f := r)).w).app here))
        from by rw [action_id]; exact IsPullback.of_id_fst)).term = R.term := by
  let l := IsPullback.of_id_fst (f := r)
  have w : IsPullback (𝟙 N) d d (delta ((action l.w).app here)) := by
    rw [action_id]
    exact IsPullback.of_id_fst
  have t := R.term_map l w
  erw [Category.comp_id] at t
  refine t.trans ?_
  rw [action_id]
  exact Category.id_comp _

end SquareKit.Cubical.SmoothModes.Crisp.Application
