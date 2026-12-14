import Source

namespace AuthorSource

inductive Form where
  | atom (x : String)
  | group (items : List Form)

private def flush (w : List Char) (xs : List String) :=
  if w.isEmpty then xs else String.ofList w.reverse :: xs

/-- Read maximal words, keeping the pending word in reverse order.
Lexical validation of a word remains with the grouping stack. -/
def scan : List Char → List Char → List String
  | [], w => flush w []
  | c :: cs, w =>
    if c == '(' || c == ')' then flush w (String.ofList [c] :: scan cs [])
    else if c == ' ' || c == '\t' || c == '\n' || c == '\r' then flush w (scan cs [])
    else scan cs (c :: w)

private def identifier (word : String) : Bool :=
  match word.toList with
  | [] => false
  | x :: xs => x.isAlpha && xs.all fun c => c.isAlphanum

/-- A stack of reversed prefixes. Only the outermost frame may remain at EOF. -/
def group : List String → List (List Form) → Option (List Form)
  | [], [xs] => some xs.reverse
  | "(" :: ts, stack => group ts ([] :: stack)
  | ")" :: ts, xs :: ys :: stack => group ts ((.group xs.reverse :: ys) :: stack)
  | w :: ts, xs :: stack =>
    if identifier w then group ts ((.atom w :: xs) :: stack) else none
  | _, _ => none

private def atom : Form → Option String
  | .atom x => some x
  | _ => none

private def params (read : Form → Option Term) (xs : List Form) : Option (List (String × Term)) :=
  xs.mapM fun
    | .group [.atom x, t] => return (x, ← read t)
    | _ => none

private def wrap (f : String → Term → Term → Term) (ps : List (String × Term)) (body : Term) :=
  ps.foldr (fun (x, a) b => f x a b) body

private def term : Nat → Form → Option Term
  | 0, _ => none
  | _+1, .atom x => some (.ref x)
  | n+1, .group [.atom "fn", .group (a :: rest), body] =>
    return wrap .lam (← params (term n) (a :: rest)) (← term n body)
  | n+1, .group [.atom "all", .group (a :: rest), body] =>
    return wrap .all (← params (term n) (a :: rest)) (← term n body)
  | n+1, .group (head :: x :: xs) => do
    return (← (x :: xs).mapM (term n)).foldl Term.app (← term n head)
  | _, _ => none

private def readEntry : Form → Option (List Entry)
  | .group (.atom "use" :: x :: xs) => return (← (x :: xs).mapM atom).map Entry.use
  | .group [.atom k, .atom name, .group args, ty, value] => do
    guard (k == "def" || k == "prove")
    let ps ← params (term 128) args
    let t := wrap .all ps (← term 128 ty)
    let proof := k == "prove"
    if proof && ps.isEmpty && atom value == some "compute" then
      return [.declare name true t none]
    return [.declare name proof t (some (wrap .lam ps (← term 128 value)))]
  | _ => none

def readForms (xs : List Form) : Option (List Entry) := do
  let entries := (← xs.mapM readEntry).flatten
  guard (entries.any fun | .declare .. => true | _ => false)
  return entries

def readTokens (ts : List String) : Option (List Entry) := do
  readForms (← group ts [[]])

def readFile (bytes : ByteArray) : Option (List Entry) := do
  let s ← String.fromUTF8? bytes
  readTokens (scan s.toList [])

theorem read_utf8 (s : String) :
    readFile s.toUTF8 = readTokens (scan s.toList []) := by
  have h : String.fromUTF8? s.toUTF8 = some s := by
    unfold String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    rfl
  unfold readFile
  rw [h]
  rfl

#guard readFile "(use W)(def keep ((x W)(y W)) W x)".toUTF8 =
    some [.use "W", .declare "keep" false
      (.all "x" (.ref "W") (.all "y" (.ref "W") (.ref "W")))
      (some (.lam "x" (.ref "W") (.lam "y" (.ref "W") (.ref "x"))))]


#guard (readFile "(def x () W x))".toUTF8).isNone
#guard (readFile "(def x () W x".toUTF8).isNone
#guard (readFile "(def x () W x)λ".toUTF8).isNone
#guard (readFile "(def xy () W x)".toUTF8).isSome
#guard (readFile "(def x y () W x)".toUTF8).isNone
#guard (resolve [("x", `A)] [] (.lam "x" (.ref "x") (.ref "x"))).isNone
#guard (resolve [] [] (.ref "later")).isNone

/-- Recognition is narrower than structural checking. Match the selected
program definitions and the actual choice of local action in the source. -/
inductive Variant where
  | once | twice
  deriving DecidableEq

def Variant.label : Variant → String
  | .once => "once"
  | .twice => "twice"

def common := "
(def xref () Term (ref Letter red))
(def yref () Term (ref Letter blue))
(def t () (Expr (More Letter)) (here Letter))
(def u () (Expr (More (More Letter))) (here (More Letter)))
(def finish () (Expr (More (More Letter))) (cat (More (More Letter)) u (outer (More Letter) t)))
(def lower ((e Term)) BinaryCode (meaningOf language BinaryCode code Letter targets e))
(def run ((e Term) (k Tail) (x Word) (y Word) (z (StackOf k))) (Result k)
  (binaryRun Word appendWord k (lower e) x y z))"

def Variant.pattern : Variant → String
  | .once => "
(def rhsOfU () (Expr (More Letter)) (cat (More Letter) t (outer Letter xref)))
(def example () Term (local Letter (cat Letter xref yref) (local (More Letter) rhsOfU finish)))
(def action ((A Small) (f (Combine A)) (a A)) (ActionOn language A)
  (splitBit (Handler A)
    (fn ((p (Arg A red))) (f (p lhs (ignore A a)) (p rhs (ignore A a))))
    (fn ((p (Arg A blue))) (p rhs (newSlot A (p lhs (ignore A a)))))))"
  | .twice => "
(def rhsOfU () (Expr (More Letter)) (outer Letter yref))
(def example () Term (local Letter xref (local (More Letter) rhsOfU finish)))
(def emitBoth ((A Small) (f (Combine A)) (p (Arg A blue)) (r A)) A
  (f r (p rhs (newSlot A r))))
(def action ((A Small) (f (Combine A)) (a A)) (ActionOn language A)
  (splitBit (Handler A)
    (fn ((p (Arg A red))) (f (p lhs (ignore A a)) (p rhs (ignore A a))))
    (fn ((p (Arg A blue)))
      (emitBoth A f p (p rhs (newSlot A (p lhs (ignore A a))))))))"

def Variant.recognizes (v : Variant) (entries : List Entry) : Bool :=
  match readFile (common ++ v.pattern).toUTF8 with
  | none => false
  | some expected => expected.all fun e => decide (e ∈ entries)

structure Selection where
  variant : Variant
  count : Nat

def check (base live : Snapshot) (bytes : ByteArray) : Except String Selection :=
  match readFile bytes with
  | none => .error "input"
  | some es =>
    match firstError base live [] es with
    | some x => .error ("declaration " ++ x)
    | none =>
      let count := es.countP fun | .declare .. => true | _ => false
      if Variant.once.recognizes es then .ok ⟨.once, count⟩
      else if Variant.twice.recognizes es then .ok ⟨.twice, count⟩
      else .error "unsupported program or action"

theorem check_sound {base live bytes choice} (h : check base live bytes = .ok choice) :
    ∃ es, readFile bytes = some es ∧ Corresponds base live [] es ∧
      choice.variant.recognizes es = true := by
  unfold check at h
  split at h
  · contradiction
  next es he =>
    split at h
    · contradiction
    next ok =>
      refine ⟨es, he, firstError_sound ok, ?_⟩
      dsimp only at h
      split at h
      next hx => cases h; exact hx
      · split at h
        next hx => cases h; exact hx
        · cases h

end AuthorSource
