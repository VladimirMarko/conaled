import JointPull

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull.LibraryChoice

def source (a : Nat × Nat) (gate : Demand) : Loop two where
  seed := .pair (num a.1) (num a.2)
  read := Row.term ⟨1,2,0⟩
  update := .pair (Row.term ⟨0,2,0⟩) (Row.term ⟨1,1,1⟩)
  policy := gate

def project (a : Nat × Nat) : Pipeline two two :=
  ⟨source a (multiples 3 (some 62)), (twin 3 (some 8)).rich, keep⟩

theorem ordinary (a : Nat × Nat) (ns : List Nat) :
    let k := project a
    ns.foldl (Pulls.resume (sticky (generate k).step)) ([],some (generate k).beginAt) =
      Prod.map id (Option.map save) (ns.foldl (Pulls.resume (sticky k.tick)) ([],some k.beginAt)) :=
  history _ ns

end StreamBlocks.Pull.LibraryChoice
