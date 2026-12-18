import Applications.Memoization.Slots
import Applications.Memoization.TupleCases

/-! # Compare complete slot results and distinguish the strict visit models -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.SlotVisits
open Applications Applications.Memoization Slots TupleCases
variable {V : Type}
attribute [local simp] select_zero select_succ

def inductionRead : {n : Nat} → Data n V → Fin n → Resources.Measured V Nat
  | 0, _, i => Fin.elim0 i
  | _ + 1, s, i => Fin.cases (s.1,1)
      (fun j => let r := inductionRead s.2 j; (r.1,r.2+1)) i

def inductionWrite : {n : Nat} → Data n V → Fin n → V → Resources.Measured (Data n V) Nat
  | 0, _, i, _ => Fin.elim0 i
  | _+1, s, i, v => Fin.cases ((v,s.2),1)
      (fun j => let w := inductionWrite s.2 j v; ((s.1,w.1),w.2+1)) i

theorem read_eq {n : Nat} (s : Data n V) (i : Fin n) : inductionRead s i = read s i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => induction i using Fin.cases <;> simp [inductionRead,Slots.read,ih]

theorem write_eq {n : Nat} (s : Data n V) (i : Fin n) (v : V) :
    inductionWrite s i v = write s i v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => induction i using Fin.cases <;> simp [inductionWrite,write,ih]

def inductionRepresentation (n : Nat) : Representation (Fin n) where
  Carrier := Data n
  meaning _ := {
    toFun := fun s i => (inductionRead s i).1
    invFun := tabulate n
    left_inv := by simp only [read_eq]; exact tabulate_read n
    right_inv := by intro f; funext i; simp only [read_eq,read_tabulate] }

def inductionStorage (n : Nat) : Storage (Fin n) where
  representation := inductionRepresentation n
  read := inductionRead
  read_value := fun _ _ => rfl
  write := inductionWrite
  write_lookup := by
    intro V s i v j
    change Data n V at s
    change (inductionRead (inductionWrite s i v).1 j).1 =
      if j = i then v else (inductionRead s j).1
    simp only [read_eq,write_eq,read_write]

theorem storage_eq (n : Nat) : inductionStorage n = storage n := by
  unfold inductionStorage storage
  erw [Storage.mk.injEq]
  refine ⟨?_,heq_of_eq ?_,heq_of_eq ?_⟩
  · unfold inductionRepresentation representation
    erw [Representation.mk.injEq]
    refine ⟨rfl,heq_of_eq ?_⟩
    funext V
    exact Equiv.ext fun s => funext fun i => congrArg Prod.fst (read_eq s i)
  · funext V s i
    exact read_eq s i
  · funext V s i v
    exact write_eq s i v

theorem charges {n : Nat} (s : Data n V) (i : Fin n) (v : V) :
    (read s i).2 = visits .direct n i ∧ (write s i v).2 = visits .direct n i ∧
    visits .induction n i = 2 ^ i.val := by
  simp [read_cost,write_cost,visits_eq]

end Examples.SlotVisits
