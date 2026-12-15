import Transfer
namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

abbrev BothUnits := user_Relative user_keepLeft user_keepRight
abbrev Preserved (h : BothUnits) := user_RespectsRules user_keepLeft user_keepRight h

variable {A B : Type}

theorem drop_unit (h : BothUnits) (law : Preserved h) (f : A → A → A) (d : Ops user_profile A)
    (p : user_keepLeft A f d) (q : user_keepRight A f d) (s : A) (b : A → A) :
    user_derive h A f d s b = h A f d p q s b := by
  refine law (PlusOne A) A (user_unital A f) (user_liftedOps A d) f d
    (fun _ => rfl) (user_rightLift A f d) p q (older A s)
    (fun x => older A (b (user_restore A d x))) b (user_restore A d) ?_ ?_ (fun _ => rfl)
  · intro x y
    cases x with
    | none => exact (p _).symm
    | some v =>
      cases y with
      | none => exact (q _).symm
      | some => rfl
  · intro i x y r
    cases i
    · exact congrArg (d red) (funext (fun j => Fin.elim0 j))
    · exact congrArg (d blue) (funext r)

theorem derived_law (h : BothUnits) (law : Preserved h) : Law (n := user_profile) (user_derive h) := by
  intro X Y f g d e s t b c k hs hb hf hd
  subst t
  have restore (x : Option X) :
      k (user_restore X d x) = user_restore Y e (x.map k) := by
    cases x
    · exact hd red _ _ (fun i => Fin.elim0 i)
    · rfl
  refine (restore _).trans (congrArg (user_restore Y e) ?_)
  refine law (PlusOne X) (PlusOne Y) (user_unital X f) (user_liftedOps X d)
    (user_unital Y g) (user_liftedOps Y e)
    (fun _ => rfl) (user_rightLift X f d) (fun _ => rfl) (user_rightLift Y g e)
    (older X s) (fun x => older X (b (user_restore X d x)))
    (fun y => older Y (c (user_restore Y e y))) (Option.map k) ?_ ?_ ?_
  · intro x y
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none => rfl
      | some w => exact congrArg some (hf v w)
  · intro i x y r
    cases i
    · rfl
    · refine congrArg some (hd blue _ _ ?_)
      intro j
      exact (restore (x j)).trans (congrArg (user_restore Y e) (r j))
  · intro x
    exact congrArg some ((hb _).trans (congrArg c (restore x)))

def automatic (h : BothUnits) := recover (request (n := user_profile) (user_derive h))

theorem derived_at (h : BothUnits) (law : Preserved h) (f : A → A → A) (d : Ops user_profile A)
    (p : user_keepLeft A f d) (q : user_keepRight A f d) (s : A) (b : A → A) :
    asHandler (automatic h) A f d s b = h A f d p q s b :=
  (congrArg (fun v : Handler user_profile => v A f d s b)
    (exact_install _ (derived_law h law))).trans (drop_unit h law f d p q s b)

example : automatic user_askTwo = selected user_twoC := rfl

theorem run_derived (h : BothUnits) (law : Preserved h) (x y : Word) (t : user_Term)
    (s : Tail) (z : StackOf s) :
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (automatic h)) t)).code s)
      (((), x, y), z) =
      (localFold (h Word appendWord user_taggedOps List.nil_append List.append_nil)
        appendWord x y t, z) :=
  compiled _ appendWord user_taggedOps _
    (derived_at h law appendWord user_taggedOps List.nil_append List.append_nil) x y t s z

theorem automatic_two : ∀ (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s),
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (automatic user_askTwo)) t)).code s)
      (((), x, y), z) =
      (localFold (user_askTwo Word appendWord user_taggedOps List.nil_append List.append_nil)
        appendWord x y t, z) :=
  run_derived user_askTwo user_lawTwo

end Capability
