import Typed

namespace SelectionTrial.Many

abbrev Names := List (String × String)

def allowed (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all Char.isAlphanum &&
      !(["Number","Valid","checked","evenOdd","fn","all","compute","pick"].contains s)

def fresh (names : Names) : Bool :=
  let xs := names.flatMap fun p => [p.1,p.2]
  xs.all allowed && decide xs.Nodup

def parameter (p : String × String) : String :=
  "(" ++ p.1 ++ " Number) (" ++ p.2 ++ " (Valid " ++ p.1 ++ "))"

def source (names : Names) (p : Pick names.length) : String :=
  let arg := names.get p.1
  let checked := "(checked " ++ arg.1 ++ " " ++ arg.2 ++ ")"
  let body := match p.2 with
    | .parity => "(evenOdd " ++ checked ++ ")"
    | .value => checked
  "(use Number Valid checked evenOdd)\n(def pick (" ++
    String.intercalate " " (names.map parameter) ++ ") Number " ++ body ++ ")\n"

/-- Independent spelling and all-input semantics for a supplied selector witness. -/
def Admits (src : String) (names : Names) (p : Pick names.length)
    (f : Telescope names.length) : Prop :=
  fresh names ∧ src = source names p ∧ applyArgs _ f = eval p

theorem rename {xs ys : Names} (eq : xs.length = ys.length) (p : Pick xs.length) :
    eval (replace p (Fin.cast eq)) = fun x => eval p (x ∘ Fin.cast eq) := rfl

end SelectionTrial.Many
