import Applications.Stack.Machine

/-! A style can change without changing the rendered list. -/
namespace Style

abbrev Word := List Bool
abbrev Doc := Word × Bool
abbrev Stored := Word × Bool × Nat

inductive Edit where
  | skip
  | chooseStyle (b : Bool)
  | stamp
  | seq (p q : Edit)
  | locally (p : Edit)

open Edit

variable {A : Type}

def act (paint : Bool → A → A) (mark : A → A) (restore : A → A → A) : Edit → A → A
  | skip => id
  | chooseStyle b => paint b
  | stamp => mark
  | Edit.seq p q => act paint mark restore q ∘ act paint mark restore p
  | locally p => fun d => restore d (act paint mark restore p d)

def paint (b : Bool) (d : Doc) : Doc := (d.1,b)
def mark (d : Doc) : Doc := (d.1 ++ [d.2],d.2)
def restore (d r : Doc) : Doc := (r.1,d.2)
def run := act paint mark restore

def decode (r : Stored) : Doc := (r.1.reverse,r.2.1)
def encode (d : Doc) : Stored := (d.1.reverse,d.2,0)
def change (b : Bool) (r : Stored) : Stored := (r.1,b,r.2.2)
def cons (r : Stored) : Stored := (r.2.1 :: r.1,r.2.1,r.2.2 + 1)
def reset (k : Nat) (d r : Stored) : Stored := (r.1,d.2.1,r.2.2 + k)
def store (k : Nat) := act change cons (reset k)

theorem cover (d : Doc) : decode (encode d) = d := by simp [decode,encode]

theorem no_inverse : ¬∃ f : Doc → Stored, ∀ r, f (decode r) = r := by
  rintro ⟨f,h⟩
  have bad : (([],false,0) : Stored) = ([],false,1) :=
    (h ([],false,0)).symm.trans (h ([],false,1))
  cases bad

theorem simulation (k : Nat) (p : Edit) (r : Stored) :
    decode (store k p r) = run p (decode r) := by
  unfold store run
  induction p generalizing r with
  | skip | chooseStyle _ => rfl
  | stamp => simp [act,cons,decode,mark]
  | seq p q ih jh => simp only [act,Function.comp_apply,jh,ih]
  | locally p ih =>
    have first := congrArg Prod.fst (ih r)
    exact Prod.ext first rfl

def stamps : Edit → Nat
  | skip | chooseStyle _ => 0
  | stamp => 1
  | Edit.seq p q => stamps p + stamps q
  | locally p => stamps p

theorem size (p : Edit) (d : Doc) : (run p d).1.length = d.1.length + stamps p := by
  unfold run
  induction p generalizing d <;>
    simp [*,act,stamps,paint,mark,restore,Nat.add_assoc]

theorem count (p : Edit) (r : Stored) : (store 0 p r).2.2 = r.2.2 + stamps p := by
  unfold store
  induction p generalizing r <;>
    simp [*,act,stamps,change,cons,reset,Nat.add_assoc]

theorem prepend (p : Edit) (w : Word) (d : Doc) :
    run p (w ++ d.1,d.2) = (w ++ (run p d).1,(run p d).2) := by
  unfold run
  induction p generalizing d with
  | skip | chooseStyle _ => rfl
  | stamp => simp [act,mark]
  | seq p q ih jh => simp only [act,Function.comp_apply,ih,jh]
  | locally p ih => simp only [act,restore,ih]

end Style
