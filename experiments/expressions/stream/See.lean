import Grammar

namespace PrefixTrial
open LanguageWitnesses LanguageDerivatives

abbrev Bits := List Bool
abbrev Exact (w : Bits) := Decision (witnessLanguage grammar w)

structure Record where
  right : Bool
  factors : List Nat
  finalSize : Nat
  deriving Repr, DecidableEq

def record {w : Bits} (side : Bool) (p : U w) : Record :=
  ⟨side,p.leftParse.val.map (fun a => a.1.length),p.rightWord.length⟩

def inspect {w : Bits} : Exact w → Option Record
  | .no _ => none
  | .yes (.inl p) => some (record false p)
  | .yes (.inr p) => some (record true p)

def flipBit (m : Bool) (_ : Bool) := !m

def observe (t : WitnessTrie (witnessLanguage grammar) n) (u v : Bits) :
    Option (Option Record) := do
  let q ← t.continueWith u
  if h : v.length ≤ n - u.length then some (inspect (q v h)) else none

def observeRun (n : Nat) (u v : Bits) := observe (compiled id flipBit false n) u v

#eval [([],[]),([],[false]),([false],[false]),([false],[true]),([true],[]),([false,false],[false])].map
  fun (u,v) => observeRun 2 u v

end PrefixTrial
