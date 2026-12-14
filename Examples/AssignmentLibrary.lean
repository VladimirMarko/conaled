import Examples.FiniteAssignment
import Examples.InterpretationFile

/-! Expression exports for finite vocabularies and function assignments. -/
namespace SquareKit.Author
open FirstOrderCompiler FiniteTheory FiniteTheory.Translation

abbrev Points (n : Nat) := Value n
def residue (n k : Nat) : Points n := Fin.ofNat (n+1) k
def difference (n : Nat) (x y : Points n) : Points n := x - y

abbrev Shape := Arity
def twoInputs : Shape := .binary
def oneInput : Shape := .unary
def noInputs : Shape := .nullary
abbrev Operation := Symbol
def named (i : Nat) (a : Shape) : Operation := ⟨"p" ++ toString i,a⟩
abbrev Signature := Vocabulary
def emptySig : Signature := []
def declare (s : Operation) (σ : Signature) := s :: σ
abbrev Unique (σ : Signature) := (σ.map Symbol.name).Nodup
abbrev Declared (s : Operation) (σ : Signature) := s ∈ σ

abbrev Functions (n : Nat) (σ : Signature) := Assignment σ n
abbrev Arguments (n : Nat) (s : Operation) := Val (Points n) s.arity.input
def constantFunction (n : Nat) (s : Operation) (v : Points n) : Arguments n s → Points n :=
  Function.const _ v
def noFunctions (n : Nat) : Functions n emptySig := fun s => (List.not_mem_nil s.property).elim
def assign (n : Nat) (s : Operation) (σ : Signature) (f : Arguments n s → Points n)
    (fs : Functions n σ) : Functions n (declare s σ) := fun t =>
  if e : t.val = s then e.symm ▸ f
  else fs ⟨t.val,(List.mem_cons.mp t.property).resolve_left e⟩

abbrev RowsOf (n : Nat) := Model n
def tabulate (n : Nat) (σ : Signature) (_ : Unique σ) (fs : Functions n σ) : RowsOf n :=
  Assignment.encode fs

abbrev PairOf (n : Nat) := Points n × Points n
def leftPoint (n : Nat) (p : PairOf n) := p.1
def rightPoint (n : Nat) (p : PairOf n) := p.2

abbrev Maps (σ τ : Signature) := MapOf σ τ
abbrev Body (τ : Signature) (a : Shape) := Expr τ [a.input]
def noImages (τ : Signature) : Maps emptySig τ := empty
def sendTo (s : Operation) (σ τ : Signature) (t : Body τ s.arity) (m : Maps σ τ) :
    Maps (declare s σ) τ := extend s t m
def firstArg (τ : Signature) : Body τ twoInputs := .fst (.var .here)
def secondArg (τ : Signature) : Body τ twoInputs := .snd (.var .here)
def binaryCall (τ : Signature) (i : Nat) (h : Declared (named i twoInputs) τ)
    (x y : Body τ twoInputs) : Body τ twoInputs :=
  .prim (.call _ h) (.pair x y)

abbrev Source (σ : Signature) := Program σ
def binarySource (σ : Signature) (i : Nat) (h : Declared (named i twoInputs) σ) : Source σ :=
  .prim (.call _ h) (.pair (.var (.there .here)) (.var .here))
def translateBy (σ τ : Signature) (m : Maps σ τ) (p : Source σ) : Source τ :=
  Interpretation.translate m p
def execute (n : Nat) (σ : Signature) (M : RowsOf n) (p : Source σ)
    (x y : Points n) := run M p x y

def lookupAt (n : Nat) (σ : Signature) (M : RowsOf n) (s : Operation) (_ : Declared s σ)
    (p : Arguments n s) : Points n := applyTable M s p

theorem recover (n : Nat) (σ : Signature) (u : Unique σ) (fs : Functions n σ)
    (s : Operation) (h : Declared s σ) (p : Arguments n s) :
    lookupAt n σ (tabulate n σ u fs) s h p = fs ⟨s,h⟩ p :=
  congrFun (congrFun (Assignment.read_encode u fs) ⟨s,h⟩) p

def imageAt (σ τ : Signature) (m : Maps σ τ) (s : Operation) (h : Declared s σ) :
    Body τ s.arity := m (.call s h)

end SquareKit.Author
