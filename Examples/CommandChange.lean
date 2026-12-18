import Examples.CommandParser

namespace CommandChange
open LanguageWitnesses ParserSession SquareKit.FiniteService CommandDriver StreamBlocks
open FirstOrderCompiler
open CommandParser (Info Pair protocol extend extended)

abbrev Both : Language Bool := fun w =>
  (Bool × atom true w) ⊕ (Bool × Concat (atom true) (atom false) w)

def grammar (tag : Bool) : Parser Both :=
  .union (CommandParser.grammar true tag)
    (.scale (.yes (!tag)) (.concat (.atom true) (.atom false)))

def encode {w : List Bool} : Decision (Both w) → Option (Bool × Bool)
  | .yes (.inl (t,_)) => some (false,t)
  | .yes (.inr (t,_)) => some (true,t)
  | .no _ => none

theorem unique_split {w : List Bool} (x y : Concat (atom true) (atom false) w) : x = y := by
  rcases x with ⟨u,v,_,⟨rfl⟩,⟨rfl⟩⟩
  rcases y with ⟨u,v,_,⟨rfl⟩,⟨rfl⟩⟩
  rfl

theorem faithful {w : List Bool} : Function.Injective (encode (w := w)) := by
  rintro ((⟨x,⟨_⟩⟩|⟨y,_⟩)|_) ((⟨z,⟨_⟩⟩|⟨t,_⟩)|_) <;> simp [encode]
  · rintro rfl; rfl
  · rintro rfl; exact ⟨rfl, unique_split _ _⟩

def phase : List Bool → Nat
  | [] => 0
  | [true] => 1
  | [true,false] => 2
  | _ => 3

def mark (t : Bool) : Nat → Option (Bool × Bool)
  | 1 => some (false,t)
  | 2 => some (true,!t)
  | _ => none

theorem native (t : Bool) (w : List Bool) :
    encode ((grammar t).parse w) = mark t (phase w) := by
  by_cases a : w = [true]
  · subst w; rfl
  by_cases b : w = [true,false]
  · subst w; rfl
  have h : mark t (phase w) = none := by
    rcases w with _|⟨_|_,_|⟨_|_,_|⟨x,xs⟩⟩⟩ <;> first | rfl | contradiction
  rw [h]
  cases (grammar t).parse w with
  | no => rfl
  | yes z =>
    rcases z with ⟨_,e⟩|⟨_,u,v,h,⟨rfl⟩,⟨rfl⟩⟩
    · exact (a e.proof).elim
    · exact (b h.symm).elim

def transition {s : Ty} (n : Reg s) (save : Reg s → Term Op [.base,s] s) :
    Block Op [.base,s] (.prod .unit s) :=
  let put := fun k => Block.give (.pair .unit (save (lit k)))
  let x := Term.var (.here : Var [.base,s] .base)
  .branch (.prim (.equal 0) n) (.branch x (put 1) (put 3))
    (.branch (.prim (.equal 1) n) (.branch x (put 3) (put 2)) (put 3))

def small := build (transition (state .base) id)

def rich := build (transition (.fst (state Pair))
  (fun n => .pair n (.snd (state Pair))))

theorem accepts (t : Bool) : Square extend rich (fun w => (phase w,t.toNat)) := by
  intro w x
  simp only [extend, rich, build, machine_eq, transition, Block.eval]
  rcases w with _|⟨_|_,_|⟨_|_,_|⟨a,zs⟩⟩⟩ <;> cases x <;> rfl

theorem reduced : Square rich small Prod.fst := by
  rintro ⟨n,t⟩ x
  rcases n with _|_|n <;> cases x <;> rfl

def direct (t : Bool) (w : List Bool) (_ : List Unit) (d : Info) :=
  (encode ((grammar t).parse w),d)

def output (z : Nat × Nat) (_ : List Unit) (d : Info) := (mark (test z.2) z.1,d)

def branch (n : Nat) (_ : List Unit) (d : Info) := ((mark false n).map Prod.fst,d)

def project (z : Option (Bool × Bool) × Info) := (z.1.map Prod.fst,z.2)

theorem actual (t : Bool) :
    Square (reference protocol extend (direct t)) (driver protocol rich output)
      (Prod.map (fun w => (phase w,t.toNat)) id) := by
  apply lower _ (accepts t)
  intro w
  funext es d
  cases t <;> simp [direct, output, native, test]

theorem reads (z : Nat × Nat) (es : List Unit) (d : Info) :
    project (output z es d) = branch z.1 es d := by
  rcases z with ⟨_|_|_|n,t⟩ <;> rfl

theorem projected (z : (Nat × Nat) × Bool) (is : List Request) :
    run (driver protocol small branch) (z.1.1,z.2) is =
      Prod.map (List.map project) (Prod.map Prod.fst id)
        (run (driver protocol rich output) z is) := by
  have h : Square (reference protocol rich (fun s => branch s.1))
      (driver protocol small branch) (Prod.map Prod.fst id) :=
    lower _ reduced _ _ (fun _ => rfl)
  have e (u : (Nat × Nat) × Bool) :
      run (reference protocol rich (fun s => branch s.1)) u is =
        Prod.map (List.map project) id (run (driver protocol rich output) u is) := by
    rw [correct]
    induction is generalizing u with
    | nil => rfl
    | cons i is ih =>
      rw [run, run]
      simp only [ih, reference, Prod.map, List.map_cons, reads, id_eq]
  exact (cuts h z is).trans (congrArg (Prod.map id (Prod.map Prod.fst id)) (e z))

def testWord : List Request :=
  [.feedChunk [true,false] 1, .inspect, .feedChunk [false] 0, .feedChunk [false] 1,
    .finish, .feedChunk [true] 1]

example : (run (driver protocol rich output) ((0,1),false) testWord).1 =
    [(some (false,true),[false],.exhausted),(some (false,true),[],.waiting),
     (some (false,true),[false],.exhausted),(some (true,false),[],.waiting),
     (some (true,false),[],.finished),(some (true,false),[true],.finished)] := rfl

example : (run (driver protocol small branch) (0,false) testWord).1 =
    [(some false,[false],.exhausted),(some false,[],.waiting),
     (some false,[false],.exhausted),(some true,[],.waiting),
     (some true,[],.finished),(some true,[true],.finished)] := rfl

theorem whole (t : Bool) :
    unfoldAt (driver protocol rich output) ∘ (Prod.map (fun w => (phase w,t.toNat)) id) =
      unfoldAt (reference protocol extend (direct t)) := coinduct (actual t)

end CommandChange

namespace CommandChange
open LanguageWitnesses ParserSession SquareKit.FiniteService CommandDriver
open CommandParser (Info protocol extend extended)

def forgetWord (r : Reply Both) := (encode r.answer.2,r.unused,r.status)

theorem agreement (t : Bool) (w : List Bool) (b : Bool) (is : List Request) :
    run (driver protocol rich output) ((phase w,t.toNat),b) is =
      Prod.map (List.map forgetWord) (Prod.map (fun u => (phase u,t.toNat)) id)
        (run (replay (grammar t)) (w,b) is) := by
  have h (z : List Bool × Bool) :
      run (reference protocol extend (direct t)) z is =
        Prod.map (List.map forgetWord) id (run (replay (grammar t)) z is) := by
    induction is generalizing z with
    | nil => rfl
    | cons i is ih =>
      simp only [run, ih, reference, protocol, extended]
      rfl
  exact (cuts (actual t) (w,b) is).trans
    (congrArg (Prod.map id (Prod.map (fun u => (phase u,t.toNat)) id)) (h (w,b)))

theorem refusal :
    ¬ ∃ restore : Option Bool → Option (Bool × Bool),
      ∀ (t : Bool) (w : List Bool), restore (mark t (phase w) |>.map Prod.fst) =
        encode ((grammar t).parse w) := by
  rintro ⟨_,h⟩
  have e : some (false,false) = some (false,true) :=
    (h false [true]).symm.trans (h true [true])
  contradiction

end CommandChange
