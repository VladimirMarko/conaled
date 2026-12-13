import Discovery

set_option autoImplicit false
set_option warningAsError true

namespace ZipperTrial
universe u
variable {α : Type u}

structure Zipper (α : Type u) where
  back : List α
  focus : α
  rest : List α

def pack (l : List α) (x : α) (r : List α) : Zipper α := ⟨l.reverse, x, r⟩

def restore (z : Zipper α) : List α × Nat :=
  (z.back.reverse ++ z.focus :: z.rest, z.back.length)

variable (l : List α) (x : α) (r : List α)

theorem direct : restore (pack l x r) = (l ++ x :: r, l.length) := by
  simp [restore, pack]


open Discovery Discovery.Recipe
def skeleton : List (Rule String) :=
  [⟨"pair", text "Prod.ext (" ++ need "list" ++ text ") (" ++ need "index" ++ text ")"⟩,
   ⟨"list", text "congrArg (fun p => p ++ x :: r) (" ++ need "prefix" ++ text ")"⟩,
   ⟨"prefix", text "List.reverse_reverse l"⟩]

def viaPerm : Rule String :=
  ⟨"index", text "List.Perm.length_eq (" ++ need "permutation" ++ text ")"⟩

def size : Rule String := ⟨"index", text "List.length_reverse"⟩
def perm : Rule String := ⟨"permutation", text "List.reverse_perm l"⟩

def initial := skeleton ++ [viaPerm, size]
def changed := skeleton ++ [viaPerm, perm]

def explicitRequest := request (skeleton ++ [size]) 3 "pair"
def inferred := request initial 3 "pair"
def repaired := request changed 3 "pair"

example : inferred.missing = [] := rfl
example : inferred.used = ["pair", "list", "prefix", "index"] := rfl
example : inferred.term = explicitRequest.term := rfl
example : (request (skeleton ++ [perm]) 3 "pair").missing = ["index"] := rfl
example : (request (skeleton ++ [viaPerm, perm]) 3 "pair").missing = [] := rfl
example : repaired.used = ["pair", "list", "prefix", "index", "permutation"] := rfl
#eval inferred.term
#eval repaired.term

theorem emitted : restore (pack l x r) = (l ++ x :: r, l.length) :=
  Prod.ext (congrArg (fun p => p ++ x :: r) (List.reverse_reverse l)) (List.length_reverse)

theorem emitted_after : restore (pack l x r) = (l ++ x :: r, l.length) :=
  Prod.ext (congrArg (fun p => p ++ x :: r) (List.reverse_reverse l)) (List.Perm.length_eq (List.reverse_perm l))

theorem restricted : restore (pack l x r) = (l ++ x :: r, l.length) := by
  simp only [restore, pack, List.reverse_reverse, List.length_reverse]

theorem restricted_after : restore (pack l x r) = (l ++ x :: r, l.length) := by
  simp only [restore, pack, List.reverse_reverse, (List.reverse_perm l).length_eq]

example : restore (pack [7, 3] 7 [4]) = ([7, 3, 7, 4], 2) := emitted [7, 3] 7 [4]
example : restore (pack [] 7 [3, 7, 4]) = ([7, 3, 7, 4], 0) := emitted_after [] 7 [3, 7, 4]
example : restore (pack [] 7 []) = ([7], 0) := emitted_after [] 7 []

end ZipperTrial
