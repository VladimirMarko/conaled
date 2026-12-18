import Examples.CommandChange

/-! One two-letter packet with two productions and a Boolean annotation.
The command oracle below consumes letters recursively, independently of
the command planner and of either executable parser. -/
namespace PacketParser
open LanguageWitnesses ParserSession SquareKit.FiniteService CommandDriver
open CommandParser (Info protocol extend extended)
open CommandChange (phase rich small)

abbrev Mark := Bool × Bool
abbrev Word := List Bool
abbrev Source := Word × Bool

/-- Order productions left to right and prefer the configured annotation. -/
def successes (prefer : Bool) (w : Word) : List Mark :=
  if w = [true,false] then
    [(false,prefer), (false,!prefer), (true,prefer), (true,!prefer)]
  else []

def chosen (prefer : Bool) (w : Word) := (successes prefer w).head?

def consume : Word → Nat → Word × Word
  | [], _ => ([],[])
  | w, 0 => ([],w)
  | x :: xs, n+1 =>
    let (u,v) := consume xs n
    (x :: u,v)

def request : Bool → Request → Word × Info × Bool
  | _, .finish => ([],([], .finished),true)
  | b, .inspect => ([],([], if b then .finished else .waiting),b)
  | true, .feedChunk w _ => ([],(w,.finished),true)
  | false, .feedChunk w n =>
    let (u,v) := consume w n
    (u,(v, if v.isEmpty then .waiting else .exhausted),false)

def oracle {O : Type} (observe : Word → O) : Step Source Request (O × Info) :=
  fun (w,b) i =>
    let (u,d,c) := request b i
    ((observe (w ++ u),d),w ++ u,c)

abbrev Payload : Language Bool := fun w => Bool × Concat (atom true) (atom false) w
abbrev Packet : Language Bool := fun w => Payload w ⊕ Payload w

def grammar (t : Bool) : Parser Packet :=
  let p : Parser Payload := .scale (.yes t) (.concat (.atom true) (.atom false))
  .union p p

def encode {w : Word} : Decision (Packet w) → Option Mark
  | .yes (.inl (t,_)) => some (false,t)
  | .yes (.inr (t,_)) => some (true,t)
  | .no _ => none

theorem faithful {w : Word} : Function.Injective (encode (w := w)) := by
  rintro ((⟨x,_⟩|⟨y,_⟩)|_) ((⟨z,_⟩|⟨t,_⟩)|_) <;> simp [encode]
  all_goals rintro rfl; exact ⟨rfl, CommandChange.unique_split _ _⟩

theorem enumerates (t : Bool) (w : Word) (m : Mark) :
    m ∈ successes t w ↔ ∃ p : Packet w, encode (.yes p) = some m := by
  constructor
  · intro h
    by_cases e : w = [true,false]
    · subst w
      have s : Concat (atom true) (atom false) [true,false] :=
        ⟨[true],[false],rfl,⟨rfl⟩,⟨rfl⟩⟩
      rcases m with ⟨_|_,b⟩
      · exact ⟨.inl (b,s),rfl⟩
      · exact ⟨.inr (b,s),rfl⟩
    · simp [successes,e] at h
  · rintro ⟨(⟨b,u,v,h,⟨rfl⟩,⟨rfl⟩⟩|⟨b,u,v,h,⟨rfl⟩,⟨rfl⟩⟩),e⟩ <;>
      simp only [encode, Option.some.injEq] at e <;> subst m <;> subst w <;>
      cases b <;> cases t <;> decide

theorem distinct (t : Bool) (w : Word) : (successes t w).Nodup := by
  unfold successes
  split <;> cases t <;> decide

def ordinary (t : Bool) (w : Word) := encode ((grammar t).parse w)

theorem selection (t : Bool) (w : Word) : ordinary t w = chosen t w := by
  by_cases e : w = [true,false]
  · subst w; rfl
  simp only [ordinary, chosen, successes, ite_eq_right e, List.head?_nil]
  cases (grammar t).parse w with
  | no => rfl
  | yes p =>
    rcases p with ⟨_,u,v,h,⟨rfl⟩,⟨rfl⟩⟩ | ⟨_,u,v,h,⟨rfl⟩,⟨rfl⟩⟩ <;>
      exact (e h.symm).elim

private theorem split_input (w : Word) (n : Nat) :
    consume w n = (w.take n,w.drop n) := by
  induction w generalizing n with
  | nil => simp [consume]
  | cons x xs ih => cases n <;> simp [consume,ih]

theorem planned (b : Bool) (i : Request) : protocol b i = request b i := by
  cases i with
  | inspect | finish => cases b <;> rfl
  | feedChunk w n =>
    cases b
    · simp only [protocol, plan, request, split_input, Bool.false_eq_true, ↓reduceIte]
      by_cases h : w.length ≤ n
      · simp [h,List.drop_eq_nil_of_le h]
      · have hn : w.drop n ≠ [] := by simp [h]
        simp [h,hn]
    · rfl

def referenceRun {O : Type} (read : Word → O) :=
  reference protocol extend (fun w _ d => (read w,d))

theorem reference_eq {O : Type} (read : Word → O) :
    referenceRun read = oracle read := by
  funext ⟨w,b⟩ i
  simp only [referenceRun, reference, planned, extended, oracle]

theorem ordinary_eq (t : Bool) :
    referenceRun (ordinary t) = oracle (chosen t) := by
  rw [reference_eq, show ordinary t = chosen t from funext (selection t)]

/-- The only packet-specific inputs to command lowering are a letter square
and a readout that factors through the same state map. -/
def compiled {S O : Type} (step : Step S Bool Unit) (read : S → O) :=
  driver protocol step (fun s _ d => (read s,d))

theorem compile {S O : Type} {step : Step S Bool Unit} {f : Word → S}
    (letters : Square extend step f) {meaning : Word → O} {read : S → O}
    (obs : ∀ w, read (f w) = meaning w) :
    Square (oracle meaning) (compiled step read) (Prod.map f id) := by
  rw [← reference_eq]
  apply lower _ letters
  intro w
  simp only [obs]

theorem accepted (w : Word) : phase w = 2 ↔ w = [true,false] := by
  rcases w with _|⟨_|_,_|⟨_|_,_|⟨a,as⟩⟩⟩ <;> simp [phase]

def interruption : List Request :=
  [.feedChunk [true,false] 1, .inspect, .feedChunk [false] 0,
   .feedChunk [false] 1, .finish, .feedChunk [true] 1]

end PacketParser
