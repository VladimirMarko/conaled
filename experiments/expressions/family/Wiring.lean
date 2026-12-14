namespace ScopedFamily

/-- Frozen constructor and observation interface. The last expression
in each blue handler below is a hole, filled by the recipe reader. -/
def interfaceText := "
(use Small Large Truth Letter red blue byBit bitcases Equal same chain congruence Number nilIndex nextIndex)
(use Index firstSlot later atStart Extended recent earlier Binding bindingSignature Raw slot operation)
(use Children noCases moreCases beneath ActionOn Inputs splitBit meaningOf RelatedInputs Compatible transfer)
(use Word appendWord snoc emptyWord Product make Tail StackOf pushTail singleTail)
(use binarySig BinaryCode declared firstArg secondArg binaryCall binaryValue binaryRun executes)

(def one () Number (nextIndex nilIndex))
(def two () Number (nextIndex one))
(def lhs () (Index two) (firstSlot one))
(def rhs () (Index two) (later one (firstSlot nilIndex)))
(def twoCases ((P (all ((i (Index two))) Large)) (x (P lhs)) (y (P rhs)))
  (all ((i (Index two))) (P i))
  (moreCases one P x
    (moreCases nilIndex (fn ((j (Index one))) (P (later one j))) y
      (noCases (fn ((k (Index nilIndex))) (P (later one (later nilIndex k))))))))

(def count ((s Letter)) Number two)
(def depth ((s Letter) (i Number)) Number
  (byBit Number s nilIndex (byBit Number (atStart i) one nilIndex)))
(def language () Binding (bindingSignature Letter count depth))
(def Expr ((V Small)) Large (Raw language V))
(def More ((V Small)) Small (Extended one V))
(def ref ((V Small) (i V)) (Expr V) (slot language V i))
(def here ((V Small)) (Expr (More V)) (ref (More V) (recent one V (firstSlot nilIndex))))
(def outer ((V Small) (t (Expr V))) (Expr (More V)) (beneath language V one t))
(def cat ((V Small) (x (Expr V)) (y (Expr V))) (Expr V)
  (operation language V red (twoCases (Children language V red)
    (beneath language V nilIndex x) (beneath language V nilIndex y))))
(def local ((V Small) (x (Expr V)) (b (Expr (More V)))) (Expr V)
  (operation language V blue (twoCases (Children language V blue)
    (beneath language V nilIndex x) b)))

(def Term () Large (Expr Letter))

(def Combine ((A Small)) Small (all ((i A) (j A)) A))
(def Arg ((A Small) (s Letter)) Small (Inputs language A s))
(def Handler ((A Small) (s Letter)) Small (all ((p (Arg A s))) A))
(def ignore ((A Small) (a A) (i (Index nilIndex))) A a)
(def newSlot ((A Small) (a A) (i (Index one))) A a)
(def stage ((A Small) (f (Combine A)) (p (Arg A blue)) (r A)) A r)
(def action ((A Small) (f (Combine A)) (a A)) (ActionOn language A)
  (splitBit (Handler A)
    (fn ((p (Arg A red))) (f (p lhs (ignore A a)) (p rhs (ignore A a))))
    (fn ((p (Arg A blue))) a)))

(def X () BinaryCode (firstArg binarySig))
(def Y () BinaryCode (secondArg binarySig))
(def join () (Combine BinaryCode) (binaryCall binarySig nilIndex declared))
(def code () (ActionOn language BinaryCode) (action BinaryCode join X))
(def words ((x Word)) (ActionOn language Word) (action Word appendWord x))
(def targets ((s Letter)) BinaryCode (byBit BinaryCode s X Y))
(def values ((x Word) (y Word) (s Letter)) Word (byBit Word s x y))
(def lower ((e Term)) BinaryCode (meaningOf language BinaryCode code Letter targets e))
(def direct ((e Term) (x Word) (y Word)) Word (meaningOf language Word (words x) Letter (values x y) e))
(def Result ((k Tail)) Small (Product Word (StackOf k)))
(def run ((e Term) (k Tail) (x Word) (y Word) (z (StackOf k))) (Result k)
  (binaryRun Word appendWord k (lower e) x y z))
"

end ScopedFamily
