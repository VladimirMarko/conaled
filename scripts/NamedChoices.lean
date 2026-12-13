import Examples.NamedChoices

open SquareKit.NamedChoices SquareKit.FlagPacket FirstOrderCompiler

private def address : Var Γ a → Nat
  | .here => 0
  | .there v => address v + 1

private def unary (op : String) (f : Nat → Nat) (arg : String) : String :=
  match arg.toNat? with
  | some k => toString (f k)
  | none => s!"{op}({arg})"

private def render : Term Prim Γ a → String
  | .var v => s!"${address v}"
  | .prim .zero _ => "0"
  | .prim (.old .succ) x => unary "succ" Nat.succ (render x)
  | .prim (.old .twice) x => unary "double" (2 * ·) (render x)
  | .prim .mux args => s!"mux{render args}"
  | .pair x y => s!"({render x}, {render y})"
  | .unit => "()"
  | .fst x => s!"fst({render x})"
  | .snd x => s!"snd({render x})"
  | .letE x y => s!"let({render x}, {render y})"

private def explain : {Γ : Ctx} → Program Γ → IO Unit
  | _, .result _ size term => IO.println s!"-- return {render term} < {render size}"
  | _, .bind v rest => do
    IO.println s!"-- let {render v}"
    explain rest
  | _, .take _ name size v rest => do
    IO.println s!"-- take {name} < {render size} = {render v}"
    explain rest

def main (args : List String) : IO UInt32 := do
  match parse args with
  | .error msg => IO.eprintln msg; return 1
  | .ok (n, p) =>
    match run machine p ((), n) with
    | .error msg => IO.eprintln msg; return 1
    | .ok (slots, k, v) =>
      IO.println s!"-- input {n}"
      explain p
      for (name, size, x) in slots, i in [1:slots.length+1] do
        IO.println s!"-- slot {i} {name} = {x} : Fin {size}"
      IO.println s!"-- selected {v} : Fin {k}"
      IO.println "import Examples.NamedChoices"
      IO.println "open SquareKit.NamedChoices"
      IO.println s!"theorem checkedRun : execute {reprStr args} = .ok {reprStr (slots, k, v)} := by"
      IO.println "  rw [replay]"
      IO.println "  rfl"
      IO.println s!"example : Admitted {reprStr args} {reprStr (slots, k, v)} := admission.mp checkedRun"
      return 0
