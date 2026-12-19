import Applications.Progress.DeferredFold
import Examples.PacketReplay

/-! Pause the installed packet transition and repair a pending letter. -/

namespace PacketResume
open PartialLoop DeferredFold DeferredFold.Machine PacketParser PacketParser.Quotient
open PacketReplay GrammarTable CommandChange

def update (s : Nat) (x : Bool) :=
  (CommandDriver.build (emit installed.rows) s x).2

theorem letter (w : PacketParser.Word) (x : Bool) :
    update (phase w) x = phase (w ++ [x]) := by
  have h := GrammarTable.step _ _ literal.1 w x
  change CommandDriver.build (emit installed.rows) (FiniteGrammar.code (packet true) List.head? w) x =
    ((),FiniteGrammar.code (packet true) List.head? (w ++ [x])) at h
  rw [phase_calculated, phase_calculated] at h
  exact congrArg Prod.snd h

theorem combine (xs w : PacketParser.Word) :
    xs.foldl update (phase w) = phase (w ++ xs) := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,letter,ih,List.append_assoc]; rfl

abbrev Checkpoint := Machine Bool Nat

def result (t : Checkpoint) := finish update (decode t)

theorem represents (w xs : PacketParser.Word) :
    result (ready xs (phase w)) = phase (w ++ xs) := combine xs w

theorem subsequent (w : PacketParser.Word) (closed : Bool)
    (is : List LanguageWitnesses.ParserSession.Request) :
    SquareKit.FiniteService.run (executeImage installed) (phase w,closed) is =
      Prod.map id (Prod.map phase id)
        (SquareKit.FiniteService.run (oracle (chosen true)) (w,closed) is) := by
  have e := SquareKit.FiniteService.cuts (PacketReplay.square literal) (w,closed) is
  change SquareKit.FiniteService.run (executeImage installed)
    (FiniteGrammar.code (packet true) List.head? w,closed) is =
      Prod.map id (Prod.map (FiniteGrammar.code (packet true) List.head?) id)
        (SquareKit.FiniteService.run
          (oracle (List.head? ∘ FiniteGrammar.answers (packet true))) (w,closed) is) at e
  rw [funext (phase_calculated true),funext (matches_packet true)] at e
  exact e

inductive Edit where
  | replace (x : Bool)
  | delete

def applyEdit : Edit → PacketParser.Word → PacketParser.Word
  | .replace x,xs => x::xs
  | .delete,xs => xs

def patch (change : Edit) (t : Checkpoint) : Option Checkpoint :=
  match decode t with
  | ([],_) => none
  | (_ :: xs,s) => some (ready (applyEdit change xs) s)

theorem repaired (t : Checkpoint) (w xs : PacketParser.Word) (old : Bool)
    (h : decode t = (old :: xs,phase w)) (change : Edit) :
    ∃ u, patch change t = some u ∧ result u = phase (w ++ applyEdit change xs) := by
  exact ⟨_,by simp [patch,h],represents w (applyEdit change xs)⟩

def deadline (t : Checkpoint) := debt t + 2*((decode t).1.length + 1)

theorem after_edit (t : Checkpoint) (w xs : PacketParser.Word) (old : Bool)
    (h : decode t = (old :: xs,phase w)) (change : Edit) (closed : Bool)
    (is : List LanguageWitnesses.ParserSession.Request) :
    ∃ u s, patch change t = some u ∧
      run (split update) (deadline u) (.inr u) = .inl s ∧
      SquareKit.FiniteService.run (executeImage installed) (s,closed) is =
        Prod.map id (Prod.map phase id)
          (SquareKit.FiniteService.run (oracle (chosen true))
            (w ++ applyEdit change xs,closed) is) := by
  obtain ⟨u,e,k⟩ := repaired t w xs old h change
  refine ⟨u,result u,e,split_delivers update u,?_⟩
  rw [k]
  exact subsequent _ _ _

def live : Checkpoint := loaded false [false] 1
def dead : Checkpoint := loaded false [false] 3

theorem cannot_delete :
    ¬ ∃ f : Nat → Option Nat, ∀ t, f (result t) = (patch .delete t).map result := by
  rintro ⟨f,h⟩
  have eq : result live = result dead := rfl
  exact (by decide : some 2 ≠ some 3)
    ((h live).symm.trans ((congrArg f eq).trans (h dead)))

example : patch .delete (ready [] 2) = none ∧
    (patch .delete live).map result = some 2 ∧
    (patch (.replace false) (loaded true [] 1)).map result = some 2 := by decide

def start : Checkpoint := ready [true,false] 0
def paused : Checkpoint := loaded true [false] 0

theorem interrupted :
    run (split update) 1 (.inr start) = .inr paused ∧ decode start = decode paused ∧
      run (split update) 1 (.inr paused) = .inr (ready [false] 1) :=
  ⟨rfl,rfl,rfl⟩

theorem schedules (ns : List Nat) :
    ∃ ms js, RelRefinement.History (split update) (body update)
      (BoundedRefinement.Graph decode debt) 2 start ([true,false],0) 1 ns ms ∧
    RelRefinement.History (body update) (body update) (Ahead update) 1
      ([true,false],0) ([],2) 2 ms js ∧
    RelRefinement.History (split update) (body update) (Combined update)
      2 start ([],2) 5 ns js :=
  sessions update start ([],2) 2 ⟨[true,false],rfl,rfl,rfl⟩ ns

theorem pause_credit :
    BoundedRefinement.Graph decode debt paused ([true,false],0) 0 ∧
    Combined update paused ([],2) 4 ∧
    Matches (Combined update) 2 5 1 0 (run (split update) 1 (.inr start))
      (run (body update) 0 (.inr ([],2))) := by
  have first : BoundedRefinement.Graph decode debt paused ([true,false],0) 0 := ⟨rfl,rfl⟩
  have second : Combined update paused ([],2) 4 :=
    ⟨_,0,2,first,⟨[true,false],rfl,rfl,rfl⟩,rfl⟩
  exact ⟨first,second,4,second,by decide⟩

theorem restart (t : Checkpoint) (ns : List Nat) :
    Accounts (body update) decode debt 2 t ns.sum
      (ns.foldl (fun z n => run (split update) n z) (.inr t)) ∧
    ns.foldl (fun z n => run (split update) n z) (.inr t) =
      run (split update) ns.sum (.inr t) :=
  ⟨pause update t ns,PartialLoop.cuts _ _ _⟩

theorem missed_tick :
    ¬ ∃ f : Cursor Bool Nat → Nat ⊕ Checkpoint, ∀ t,
      f (decode t) = run (split update) 1 (.inr t) := by
  rintro ⟨f,h⟩
  have e := (h start).symm.trans ((congrArg f interrupted.2.1).trans (h paused))
  rw [interrupted.1,interrupted.2.2] at e
  cases e

/-- A readout obeying the one-step equation has no choice on a known prefix. -/
theorem forced (f : Cursor Bool Nat → Nat)
    (law : ∀ t, Sum.elim id f (next update t) = f t) (w xs : PacketParser.Word) :
    f (xs,phase w) = phase (w ++ xs) := by
  rw [unique update f law]
  exact combine xs w

theorem ahead_result (t : Checkpoint) (s : Cursor Bool Nat) (n : Nat)
    (h : Ahead update (decode t) s n) :
    result t = finish update s ∧
    Sum.elim id (finish update) (next update s) = result t :=
  ⟨agreed update _ _ _ h,(normal update s).trans (agreed update _ _ _ h).symm⟩

open SelectedFixedPoint SquareKit.GuardedStreams

theorem observations (t : Checkpoint) (s n : Nat) :
    (s ∈ solution (operator (denote (split update))) t ↔ s = result t) ∧
    solve (trace update t).eqn (trace update t).seed n = run (split update) n (.inr t) :=
  ⟨meaning update t s,snapshot update t n⟩

def fresh (w : PacketParser.Word) : Checkpoint := ready w 0

/-- Check semantic compatibility with the supplied cut. The caller owns the
source version and the closed bit. -/
def checkedPatch (t : Checkpoint) (w xs : PacketParser.Word) (old : Bool) (change : Edit) :=
  if decode t = (old :: xs,phase w) then patch change t else none

theorem clean (w : PacketParser.Word) :
    run (split update) (deadline (fresh w)) (.inr (fresh w)) = .inl (phase w) := by
  refine (split_delivers update (fresh w)).trans ?_
  exact congrArg Sum.inl (represents [] w)

theorem checked (t u : Checkpoint) (w xs : PacketParser.Word) (old : Bool)
    (change : Edit) (h : checkedPatch t w xs old change = some u) :
    let v := fresh (w ++ applyEdit change xs)
    run (split update) (deadline u) (.inr u) =
      run (split update) (deadline v) (.inr v) := by
  unfold checkedPatch at h
  split at h
  · rename_i e
    obtain ⟨v,hv,k⟩ := repaired t w xs old e change
    have eq := Option.some.inj (h.symm.trans hv)
    subst u
    dsimp only
    rw [clean]
    exact (split_delivers update v).trans (congrArg Sum.inl k)
  · contradiction

example :
    run (split update) 3 (.inr (fresh [true,false,false])) = .inr live ∧
    run (split update) 3 (.inr (fresh [false,false,false])) = .inr dead ∧
    checkedPatch live [true] [false] false .delete = some (ready [false] 1) ∧
    checkedPatch dead [true] [false] false .delete = none ∧
    checkedPatch live [true] [false] true .delete = none ∧
    checkedPatch (loaded true [] 1) [true] [] true (.replace false) =
      some (ready [false] 1) := by decide

example :
    run (split update) 0 (.inr start) = .inr start ∧
    run (split update) 4 (.inr start) = .inr (ready [] 2) ∧
    run (split update) 5 (.inr start) = .inl 2 := by decide

open SquareKit.FiniteService

/-- Reusable prefix summaries must work over every tail and live request. -/
theorem reusable (w v : PacketParser.Word) :
    (∀ change xs,
      unfoldAt (oracle (chosen true)) (w ++ applyEdit change xs,false) =
      unfoldAt (oracle (chosen true)) (v ++ applyEdit change xs,false)) ↔
    phase w = phase v := by
  have live_key (a b : PacketParser.Word) :
      unfoldAt (oracle (chosen true)) (a,false) =
      unfoldAt (oracle (chosen true)) (b,false) ↔ phase a = phase b := by
    have e := live_iff (packet true) List.head? a b
    rw [phase_calculated,phase_calculated,funext (matches_packet true)] at e
    exact e
  constructor
  · intro h
    simpa [applyEdit] using (live_key _ _).mp (h .delete [])
  · intro h change xs
    rw [live_key,← combine,← combine,h]

example :
    phase [] ≠ phase [true] ∧
    (∀ change, phase ([] ++ applyEdit change [false,false,false]) =
      phase ([true] ++ applyEdit change [false,false,false])) := by
  refine ⟨by decide,?_⟩
  rintro (x|_)
  · cases x <;> rfl
  · rfl

end PacketResume
