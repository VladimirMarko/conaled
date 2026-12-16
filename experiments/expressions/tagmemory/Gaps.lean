import Search
import Mathlib.Tactic.FinCases

namespace PolicySearch.Gaps

def counter (k : Nat) (label : Nat → Bool) : Monitor Unit (Fin (k+1)) where
  start := 0
  next s _ := ⟨min (s.val + 1) k, by omega⟩
  nullable s := label s.val

def grammar := counter 5 fun n => n == 2 || n == 4
def tag := counter 4 fun n => n == 4

def cycle : Monitor Unit (Fin 3) where
  start := 0
  next s _ := s + 1
  nullable s := s == 1

theorem count (k : Nat) (l : Nat → Bool) (w : List Unit) :
    (counter k l).answer w = l (min w.length k) := by
  have h : (w.foldl (counter k l).next 0).val = min w.length k := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w i ih =>
      rw [List.foldl_append,List.length_append]
      change min ((w.foldl (counter k l).next 0).val + 1) k = min (w.length + 1) k
      omega
  exact congrArg l h

theorem lengths (w : List Unit) :
    grammar.answer w = true ↔ w.length = 2 ∨ w.length = 4 := by
  simp only [grammar,count,Bool.or_eq_true,beq_iff_eq]
  omega

def Clash (u v : List Unit) :=
  ∃ w, grammar.answer (u ++ w) = true ∧ grammar.answer (v ++ w) = true ∧
    tag.answer (u ++ w) ≠ tag.answer (v ++ w)

theorem gap {u v : List Unit} (h : Clash u v) :
    u.length + 2 = v.length ∨ v.length + 2 = u.length := by
  obtain ⟨w,ha,hb,hd⟩ := h
  rw [lengths,List.length_append] at ha hb
  have diff : u.length ≠ v.length := by
    intro eq
    apply hd
    simp only [tag,count,List.length_append,eq]
  omega

theorem no_triangle (u v w : List Unit) :
    ¬(Clash u v ∧ Clash v w ∧ Clash u w) := by
  rintro ⟨a,b,c⟩
  have := gap a
  have := gap b
  have := gap c
  omega

theorem valid : Covers grammar tag cycle := by
  apply (agree_iff ..).mp
  decide +kernel

variable {Z : Type} (q : Monitor Unit Z)

def atTime (n : Nat) := (List.replicate n ()).foldl q.next q.start

theorem step (n : Nat) : atTime q (n+1) = q.next (atTime q n) () := by
  unfold atTime
  rw [List.replicate_succ', List.foldl_append]
  rfl

theorem different (ok : Covers grammar tag q) : atTime q 2 ≠ atTime q 4 := by
  intro h
  have eq := congrArg q.nullable h
  change q.answer [(),()] = q.answer [(),(),(),()] at eq
  rw [← ok _ (by decide),← ok _ (by decide)] at eq
  contradiction

theorem propagate {i j} (h : atTime q i = atTime q j) : atTime q (i+1) = atTime q (j+1) := by
  rw [step,step,h]

theorem lower_bound [Fintype Z] (ok : Covers grammar tag q) : 3 ≤ Fintype.card Z := by
  have diff := different q ok
  have h02 : atTime q 0 ≠ atTime q 2 := fun h => diff (propagate q (propagate q h))
  have h01 : atTime q 0 ≠ atTime q 1 := fun h => h02 (h.trans (propagate q h))
  have h12 : atTime q 1 ≠ atTime q 2 := fun h => diff ((propagate q h).trans (propagate q (propagate q h)))
  rw [← Fintype.card_fin 3]
  apply Fintype.card_le_of_injective (fun i : Fin 3 => atTime q i.val)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

end PolicySearch.Gaps
