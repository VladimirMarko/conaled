import Reverse

namespace Capability.Joint
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

variable {A B : Type}
abbrev PreservesBoth (h : user_Joint) := user_RespectsRules user_unitPair user_inverseTag h

theorem unit_law (f : A → A → A) (d : Ops user_profile A) :
    user_unitPair (user_Layer A) (user_jointOp A f d) (user_jointOps A d) := by
  intro x side
  cases side
  · rfl
  · change extendBy A _ _ _ (user_inspect A d x) = x
    cases x with
    | mk a bit => cases bit <;> cases a <;> rfl

def extend (h : user_Joint) (X : Type) (f : X → X → X) (d : Ops user_profile X)
    (s : X) (b : X → X) : X :=
  user_forgetBoth X d (h _ (user_jointOp X f d) (user_jointOps X d)
    (unit_law f d) (user_jointTag _ f d) (user_injectOld X s) (user_jointBody X d b))

theorem drop (h : user_Joint) (law : PreservesBoth h) (f : A → A → A) (d : Ops user_profile A)
    (u : user_unitPair A f d) (t : user_inverseTag A f d) (s : A) (b : A → A) :
    extend h A f d s b = h A f d u t s b := by
  refine law _ _ _ _ _ _ (unit_law f d) (user_jointTag _ f d) u t (user_injectOld A s)
    (user_jointBody A d b) b (user_forgetBoth A d) ?_ ?_ (fun _ => rfl)
  · intro x y
    unfold user_jointOp
    cases hx : user_inspect A d x with
    | none =>
      exact (u _ red).symm.trans (congrArg (fun a => f (user_restore A d a) _) hx.symm)
    | some v =>
      cases hy : user_inspect A d y with
      | none =>
        change user_forgetBoth A d x = f _ (user_forgetBoth A d y)
        unfold user_forgetBoth
        rw [hy]
        exact (u _ blue).symm
      | some w =>
        change f v w = f (user_forgetBoth A d x) (user_forgetBoth A d y)
        unfold user_forgetBoth
        rw [hx, hy]
        rfl
  · intro i x y r
    cases i
    · exact congrArg (d red) (funext (fun i => Fin.elim0 i))
    · have e := r (0 : Fin 1)
      refine Eq.trans ?_ (congrArg (d blue) (funext (fun j =>
        e.trans (congrArg y (Subsingleton.elim (α := Fin 1) _ j)))))
      change user_forgetBoth A d (user_turn _ (x (0 : Fin 1))) = user_act A d (user_forgetBoth A d (x (0 : Fin 1)))
      obtain ⟨a, bit⟩ := x (0 : Fin 1)
      cases bit
      · rfl
      · exact (t (user_restore A d a)).symm

theorem lift (h : user_Joint) (law : PreservesBoth h) :
    Law (n := user_profile) (extend h) := by
  intro X Y f g d e s t b c k hs hb hf hd
  let m := user_liftFlag _ _ (Option.map k)
  have old (x : Option X) : k (user_restore X d x) = user_restore Y e (x.map k) := by
    cases x
    · exact hd red _ _ (fun i => Fin.elim0 i)
    · rfl
  have step : user_Preserves Letter user_profile (PlusOne X) (PlusOne Y)
      (user_liftedOps X d) (user_liftedOps Y e) (Option.map k) := by
    intro i x y r
    cases i
    · rfl
    · refine congrArg some (hd blue _ _ ?_)
      exact fun j => (old (x j)).trans (congrArg (user_restore Y e) (r j))
  have inspect (x : user_Layer X) :
      Option.map k (user_inspect X d x) = user_inspect Y e (m x) :=
    user_crosses _ _ _ _ _ step x
  have square (x : user_Layer X) :
      k (user_forgetBoth X d x) = user_forgetBoth Y e (m x) :=
    (old _).trans (congrArg (user_restore Y e) (inspect x))
  refine user_through _ _ h law _ _ _ _ _ _ (unit_law f d) (user_jointTag _ f d)
    (unit_law g e) (user_jointTag _ g e) (user_injectOld X s) (user_injectOld Y t)
    (user_jointBody X d b) (user_jointBody Y e c) m
    (congrArg (user_injectOld Y) hs) ?_ ?_
    (user_liftOps _ _ _ _ _ _ _ rfl step) _ _ k _ _ square
  · intro x
    exact congrArg (user_injectOld Y) ((hb _).trans (congrArg c (square x)))
  · intro x y
    unfold user_jointOp
    rw [← inspect x, ← inspect y]
    cases user_inspect X d x with
    | none => rfl
    | some v =>
      cases user_inspect X d y with
      | none => rfl
      | some w => exact congrArg (user_injectOld Y) (hf v w)

def chosen (h : user_Joint) := recover (request (n := user_profile) (extend h))

theorem runs (h : user_Joint) (law : PreservesBoth h) (f : A → A → A) (d : Ops user_profile A)
    (u : user_unitPair A f d) (t : user_inverseTag A f d) (x y : A)
    (term : user_Term) (s : Tail) (z : StackMachine.Stack A s) :
    StackMachine.run (supply f d)
      ((compile (StackMachine.target _ (supply f d))
        (emit (asHandler (chosen h)) term)).code s) (((), x, y), z) =
      (localFold (h A f d u t) f x y term,z) :=
  compiled _ f d _ (fun seed b =>
    (congrArg (fun v : Handler user_profile => v A f d seed b)
      (exact_install _ (lift h law))).trans (drop h law f d u t seed b)) x y term s z

theorem point_map : user_PointMap := by
  intro X Y d e k hd
  exact hd red _ _ (fun i => Fin.elim0 i)

theorem first_law : PreservesBoth user_firstJoint := user_firstLaw point_map

theorem second_law : PreservesBoth user_secondJoint := by
  intro X Y f d g e _ _ _ _ s b c k hf hd hb
  have point : k (user_emptyAt X d) = user_emptyAt Y e := hd red _ _ (fun i => Fin.elim0 i)
  have tag (x : X) : k (user_act X d x) = user_act Y e (k x) :=
    user_carries _ _ _ _ _ hd _ _ rfl
  unfold user_secondJoint
  rw [hb, hf, tag, hf, tag, tag, point]

theorem second_fit : user_Fits user_unitPair user_inverseTag user_secondJoint user_secondDirect := by
  intro X f d u t s b
  apply congrArg b
  refine (congrArg (f (user_act X d (user_emptyAt X d))) ((u _ blue).trans (t s))).trans ?_
  exact congrArg (fun a => f (user_act X d a) s) (congrArg (d red) (funext (fun i => Fin.elim0 i)))

theorem first_syntax : chosen user_firstJoint = selected user_firstDirect := rfl
theorem second_syntax : chosen user_secondJoint = selected user_secondDirect := rfl

theorem unit_last (f : A → A → A) (d : Ops user_profile A) :
    ¬ user_inverseTag (PlusOne A) (user_unital A f) (user_liftedOps A d) := by
  intro t
  have bad : some (user_act A d (user_act A d (user_emptyAt A d))) = none := t (latest A)
  cases bad

theorem flag_last (f : A → A → A) (d : Ops user_profile A) (s : A) :
    ¬ user_unitPair (user_Flag A) (user_binaryFlag A f d) (user_flagged A d s) := by
  intro u
  have bad : red = blue := congrArg Prod.snd (u (s,blue) red)
  cases bad

theorem tag_moves_point (d : Ops user_profile A) :
    user_act _ (user_jointOps A d) (user_emptyAt _ (user_jointOps A d)) ≠
      user_emptyAt _ (user_jointOps A d) := by
  intro h
  have bad : blue = red := congrArg Prod.snd h
  cases bad

def toggle : Word → Word
  | [] => [red]
  | [false] => []
  | xs => xs

def toggleOps : Ops user_profile Word :=
  splitBit (fun i => (Fin (user_profile i) → Word) → Word)
    (fun _ => []) (fun v => toggle (v (0 : Fin 1)))

theorem toggle_unit : user_unitPair Word appendWord toggleOps := by
  intro x side
  cases side
  · exact List.nil_append x
  · exact List.append_nil x

theorem toggle_tag : user_inverseTag Word appendWord toggleOps := by
  intro x
  change toggle (toggle x) = x
  match x with
  | [] | [false] | [true] | false::_::_ | true::_::_ => rfl

theorem separate :
    user_secondJoint Word appendWord toggleOps toggle_unit toggle_tag [] id ≠
      user_firstJoint Word appendWord toggleOps toggle_unit toggle_tag [] id := by
  exact (by decide : [false] ≠ [])

theorem under_binder (x y : Word) (s : Tail) (z : StackOf s) :
    StackMachine.run (supply appendWord toggleOps)
      ((compile (StackMachine.target _ (supply appendWord toggleOps))
        (emit (asHandler (chosen user_secondJoint)) user_capture)).code s) (((),x,y),z) =
      ((red :: y) ++ (red :: x),z) := by
  refine (runs _ second_law _ _ toggle_unit toggle_tag x y user_capture s z).trans ?_
  change ((red :: (toggle (toggle y) ++ [])) ++ (red :: (toggle (toggle x) ++ [])),z) = _
  have cancel (w : Word) : toggle (toggle w) = w := toggle_tag w
  rw [cancel, cancel, List.append_nil, List.append_nil]

end Capability.Joint
