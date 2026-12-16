import Mark

/-! A single hole for the reviewed group. Each layer contributes one
actual application step. Binder edits take place at the outer telescope. -/
namespace AuthorSource.History
open Auxiliary

inductive Frame where
  | left (a : Term)
  | right (f : Term)

abbrev Shell := List Frame

def plug : Shell → Term → Term
  | [], t => t
  | .left a :: p, t => .app (plug p t) a
  | .right f :: p, t => .app f (plug p t)

def steps : Shell → List Side
  | [] => []
  | .left _ :: p => .fn :: steps p
  | .right _ :: p => .arg :: steps p

theorem hole (p : Shell) (t : Term) (xs : List String) (r : List Side) :
    localTerm (steps p ++ r) xs (plug p t) = localTerm r xs t := by
  induction p with
  | nil => rfl
  | cons f p ih => cases f <;> exact ih

abbrev Params := List (String × Term)

def bind (ps : Params) (t : Term) := ps.foldr (fun p => Term.lam p.1 p.2) t
def quantify (ps : Params) (t : Term) := ps.foldr (fun p => Term.all p.1 p.2) t

theorem telescope (ps : Params) (t : Term) (xs : List String) (r : List Side) :
    localTerm (List.replicate ps.length .body ++ r) xs (bind ps t) =
      localTerm r ((ps.map Prod.fst).reverse ++ xs) t := by
  induction ps generalizing xs with
  | nil => simp [bind]
  | cons p ps ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,bind,List.foldr_cons,
      localTerm,List.map_cons,List.reverse_cons,List.append_assoc]
    exact ih _

structure Place where
  leading : List Entry
  name : String
  params : Params
  result : Term
  locals : Params
  around : Shell
  group : Term

def Place.body (p : Place) := bind (p.params ++ p.locals) (plug p.around p.group)

def Place.entries (p : Place) := p.leading ++
  [Entry.declare p.name true (quantify p.params p.result) (some p.body)]

def Place.prefix (p : Place) :=
  List.replicate (p.params ++ p.locals).length Side.body ++ steps p.around

def Place.names (p : Place) := ((p.params ++ p.locals).map Prod.fst).reverse

theorem Place.address (p : Place) (r : List Side) :
    localTerm (p.prefix ++ r) [] p.body = localTerm r p.names p.group := by
  simp only [Place.prefix,body,List.append_assoc,telescope,List.append_nil,hole,names]

end AuthorSource.History
