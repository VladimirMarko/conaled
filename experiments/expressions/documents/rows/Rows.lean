import Edits

namespace DocumentEdit
open Field

abbrev Row := Field × Word
abbrev Plan := Page Row

def addBit (r : Row) (b : Bool) : Row := (r.1,snoc r.2 b)
def start : Plan := ((heading,[]),(body,[]))
def plan (e : Edit) : Plan := act addBit e start

def lookup (d : Document) (r : Row) : Word := read d r.1 ++ r.2
def decode (p : Plan) (d : Document) : Document := both (lookup d) p

def insert (p : Plan) (r : Row) : Row :=
  ((read p r.1).1,(read p r.1).2 ++ r.2)

def thenDo (p q : Plan) := both (insert p) q
def localHeading (p : Plan) := (start.1,p.2)

theorem correct (e : Edit) (d : Document) : decode (plan e) d = run e d := by
  have h : ∀ r b, lookup d (addBit r b) = snoc (lookup d r) b := by
    simp [lookup,addBit,snoc]
  rw [decode,plan,simulate _ h]
  simp [run,both,start,lookup,read]

theorem compose (p q : Plan) (d : Document) :
    decode (thenDo p q) d = decode q (decode p d) := by
  have law (r : Row) : lookup d (insert p r) = lookup (decode p d) r := by
    obtain ⟨i,w⟩ := r
    cases i <;> simp [lookup,insert,read,decode,both]
  exact Prod.ext (law q.1) (law q.2)

theorem scoped_plan (e : Edit) : plan (.scoped e) = localHeading (plan e) := rfl

theorem decode_localHeading (p : Plan) (d : Document) :
    decode (localHeading p) d = restore (decode p) d := by
  simp [decode,localHeading,start,both,lookup,restore,read]

def marker : Document := ([false],[true])

theorem origin (r s : Row) (h : lookup marker r = lookup marker s) : r = s := by
  obtain ⟨i,w⟩ := r
  obtain ⟨j,v⟩ := s
  cases i <;> cases j <;> simp_all [lookup,marker,read]

theorem sample_iff (p q : Plan) : decode p marker = decode q marker ↔ p = q := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  obtain ⟨a,b⟩ := Prod.mk.inj h
  exact Prod.ext (origin _ _ a) (origin _ _ b)

theorem plan_seq (e f : Edit) : plan (.seq e f) = thenDo (plan e) (plan f) := by
  apply (sample_iff _ _).mp
  rw [compose,correct,correct,correct]
  rfl

def Member (f : Document → Document) := ∃ p, f = decode p

theorem identifies {f g : Document → Document} (u : Member f) (v : Member g) :
    f marker = g marker ↔ f = g := by
  obtain ⟨p,rfl⟩ := u
  obtain ⟨q,rfl⟩ := v
  exact ⟨fun h => congrArg decode ((sample_iff _ _).mp h),fun h => congrFun h _⟩

end DocumentEdit
