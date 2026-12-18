import Applications.Stack.CommandDriver
import Applications.Languages.ParserSession

namespace CommandParser
open LanguageWitnesses ParserSession SquareKit.FiniteService CommandDriver StreamBlocks
open FirstOrderCompiler

abbrev Tagged (letter : Bool) : Language Bool := fun w => Bool × atom letter w

def grammar (letter tag : Bool) : Parser (Tagged letter) :=
  .scale (.yes tag) (.atom letter)

def encode {a : Bool} {w : List Bool} : Decision (Tagged a w) → Option Bool
  | .yes (b,_) => some b
  | .no _ => none

theorem faithful {a : Bool} {w : List Bool} :
    Function.Injective (encode (a := a) (w := w)) := by
  rintro (⟨x,⟨hx⟩⟩|_) (⟨y,⟨hy⟩⟩|_) <;> simp [encode]
  rintro rfl; rfl

def phase (a : Bool) : List Bool → Nat
  | [] => 0
  | [x] => if x = a then 1 else 2
  | _ => 2

def observe (tag : Bool) (n : Nat) : Option Bool := if n = 1 then some tag else none

theorem native (a tag : Bool) (w : List Bool) :
    encode ((grammar a tag).parse w) = observe tag (phase a w) := by
  by_cases h : w = [a]
  · subst w
    cases a <;> rfl
  have neg : ((grammar a tag).parse w).test = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨_, hw⟩ := ((grammar a tag).parse_correct w).mp e
    exact h hw.proof
  have diff : phase a w ≠ 1 := by
    rcases w with _|⟨x,_|⟨y,ys⟩⟩
    · simp [phase]
    · simp_all [phase]
    · simp [phase]
  rw [observe, ite_eq_right diff]
  cases e : (grammar a tag).parse w with
  | no => rfl
  | yes => rw [e] at neg; contradiction

abbrev Pair := Ty.prod .base .base

/-- Both images receive the same letter. Only the rich image carries a
runtime tag through the update. -/
def transition {s : Ty} (a : Bool) (n : Reg s) (save : Reg s → Term Op [.base,s] s) :
    Block Op [.base,s] (.prod .unit s) :=
  let put := fun k => Block.give (.pair .unit (save (lit k)))
  .branch (.prim (.equal 0) n)
    (.branch (.prim (.equal a.toNat) (.var .here)) (put 1) (put 2)) (put 2)

def small (a : Bool) := build (transition a (state .base) id)

def rich (a : Bool) := build (transition a (.fst (state Pair))
  (fun n => .pair n (.snd (state Pair))))

def extend : Step (List Bool) Bool Unit := fun w x => ((),w ++ [x])

theorem reduced (a : Bool) : Square (rich a) (small a) Prod.fst := by
  rintro ⟨n,t⟩ x
  cases n <;> cases a <;> cases x <;> rfl

theorem accepts (a tag : Bool) :
    Square extend (rich a) (fun w => (phase a w, tag.toNat)) := by
  intro w x
  simp only [extend, rich, build, machine_eq, transition, Block.eval]
  rcases w with _|⟨y,_|⟨z,zs⟩⟩
  · cases a <;> cases x <;> rfl
  · cases a <;> cases y <;> rfl
  · rfl

abbrev Info := List Bool × Status

def protocol : Plan Request Info := fun b i =>
  let (w,ys,t) := plan b i
  (w,(ys,t),decide (t = .finished))

def nativeRead (a tag : Bool) (w : List Bool) (_ : List Unit) (d : Info) :=
  (encode ((grammar a tag).parse w), d)

def read (z : Nat × Nat) (_ : List Unit) (d : Info) :=
  (observe (test z.2) z.1,d)

theorem service (a tag : Bool) :
    Square (reference protocol extend (nativeRead a tag)) (driver protocol (rich a) read)
      (Prod.map (fun w => (phase a w,tag.toNat)) id) := by
  apply lower _ (accepts a tag)
  intro w
  funext es d
  cases tag <;> simp [read, nativeRead, native, test]

theorem extended (w xs : List Bool) : (run extend w xs).2 = w ++ xs := by
  induction xs generalizing w with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run, extend, ih, List.append_assoc]
    rfl

/-- The parser service stores the consumed word. Here the caller tracks
that index via the requests and their unused suffixes. -/
def forgetWord {a : Bool} (r : Reply (Tagged a)) :=
  (encode r.answer.2, r.unused, r.status)

theorem replay_step (a tag : Bool) (z : List Bool × Bool) (i : Request) :
    reference protocol extend (nativeRead a tag) z i =
      Prod.map forgetWord id (replay (grammar a tag) z i) := by
  simp only [reference, protocol, extended]
  rfl

theorem exact_history (a tag : Bool) (w : List Bool) (b : Bool) (is : List Request) :
    run (driver protocol (rich a) read) ((phase a w,tag.toNat),b) is =
      Prod.map (List.map forgetWord) (Prod.map (fun u => (phase a u,tag.toNat)) id)
        (run (replay (grammar a tag)) (w,b) is) := by
  have h (z : List Bool × Bool) :
      run (reference protocol extend (nativeRead a tag)) z is =
        Prod.map (List.map forgetWord) id (run (replay (grammar a tag)) z is) := by
    induction is generalizing z with
    | nil => rfl
    | cons i is ih => simp only [run, replay_step, Prod.map, id_eq, ih, List.map_cons]
  exact (cuts (service a tag) (w,b) is).trans
    (congrArg (Prod.map id (Prod.map (fun u => (phase a u,tag.toNat)) id)) (h (w,b)))

def accept (n : Nat) (_ : List Unit) (d : Info) := (n == 1,d)

theorem discard (a : Bool) :
    Square (driver protocol (rich a) (fun z => accept z.1))
      (driver protocol (small a) accept) (Prod.map Prod.fst id) := by
  rw [correct protocol (rich a)]
  exact lower protocol (reduced a) _ _ (fun _ => rfl)

theorem refusal :
    ¬ ∃ f : Nat → Option Bool, ∀ z : Nat × Nat, f z.1 = observe (test z.2) z.1 := by
  rintro ⟨f,h⟩
  have e : some false = some true := (h (1,0)).symm.trans (h (1,1))
  contradiction

/-- A faulty transition reverses the runtime tag after consuming a letter. -/
def fault (a : Bool) : Step (Nat × Nat) Bool Unit := fun z x =>
  let r := rich a z x
  ((),r.2.1,1-r.2.2)

theorem invisible (a : Bool) :
    Square (driver protocol (fault a) (fun z => accept z.1))
      (driver protocol (small a) accept) (Prod.map Prod.fst id) := by
  rw [correct protocol (fault a)]
  apply lower _ _ _ _ (fun _ => rfl)
  intro z x
  exact reduced a z x

def sample : List Request := [.feedChunk [true,false] 1, .inspect, .finish,
  .feedChunk [false] 2]

example : (run (driver protocol (rich true) read) ((0,1),false) sample).1 =
    [(some true,[false],.exhausted),(some true,[],.waiting),
     (some true,[],.finished),(some true,[false],.finished)] := rfl

example : (driver protocol (fault true) read ((0,1),false) (.feedChunk [true] 1)).1.1 =
    some false := rfl

end CommandParser
