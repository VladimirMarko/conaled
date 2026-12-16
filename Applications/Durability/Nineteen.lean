import Applications.Durability.Trade
/-! A fixed journal length where optimizing for varying ranks needs
more states than a factor of two on stable ranks. -/
namespace Durability.RetryChoice.Nineteen

variable {S : Type} [DecidableEq S] (r : Nat → S → Option S)

/-- Remaining allowances, in units of 1/35, against scanning and
against a purchase after the original first hit. -/
structure Bound (s : S) (scan direct : Nat) : Prop where
  ok : ∀ l : List Nat, (∀ x ∈ l, x ≤ 30) →
    35 * bill 31 r s l ≤ 86 * l.length + min (scan + 86*l.sum) direct

variable {r} {s v : S} {e a b : Nat}

theorem no_loop (h : Bound r s a b) (lo : 2 ≤ e) (hi : e ≤ 30) :
    r e s ≠ some s := by
  intro eq
  have w := h.ok (List.replicate (b+1) e) (fun _ m => by rwa [List.eq_of_mem_replicate m])
  rw [bill_replicate,steady _ _ _ eq,List.length_replicate] at w
  have u := Nat.mul_le_mul_left (b+1) (show 3 ≤ 1+e by omega)
  omega

theorem enough (h : Bound r s a b) : 2119 ≤ b := by
  have w := h.ok [30,30,30] (by simp)
  rw [bill] at w
  cases eq : r 30 s with
  | none => have p := h.ok [30] (by simp); simp [bill,eq] at p; omega
  | some u =>
    have z : 62 ≤ bill 31 r u [30,30] := Paired.last_two 31 r (by decide) u
    rw [eq] at w
    simp only [List.length_cons,List.length_nil] at w
    omega

theorem must_wait (h : Bound r s a b) (hi : e ≤ 30)
    (early : a + 51 * (e+1) < 1120) :
    ∃ v, r e s = some v := by
  cases eq : r e s with
  | none =>
    have w := h.ok [e] (by simpa using hi)
    simp [bill,eq] at w
    omega
  | some u => exact ⟨u,rfl⟩

theorem advance (h : Bound r s a b) (lo : 2 ≤ e) (hi : e ≤ 30)
    (wait : r e s = some v) :
    Bound r v (a + 51*e + 16) (b + 16 - 35*e) := by
  have ne : s ≠ v := by rintro rfl; exact no_loop h lo hi wait
  constructor
  intro l hl
  have w := h.ok (e::l) (by simpa using And.intro hi hl)
  simp [bill,wait,ne] at w
  rw [Nat.add_comm 1 (bill 31 r v l)] at w
  omega

theorem jump (h : Bound r s a b) (lo : 2 ≤ e) (hi : e ≤ 30)
    (late : b + 16 < 2119 + 35*e) : r e s = none := by
  cases eq : r e s with
  | none => rfl
  | some u =>
    have z := enough (advance h lo hi eq)
    omega

/-- The sharp guarantee with the compulsory first scan. -/
def Safe (r : Nat → S → Option S) (s : S) :=
  ∀ es : List Nat, (∀ e ∈ es, e ≤ 30) →
    35*bill 31 r s es ≤ 86*(es.length+min es.sum (es.headD 0+32))

theorem initial (h : Safe r s) : Bound r s 0 2803 := by
  cases z : r 0 s with
  | none => have w := h [0] (by simp); simp [bill,z] at w
  | some u =>
    by_cases eq : s = u
    · subst u
      constructor
      intro l hl
      have w := h (0::l) (by simpa using hl)
      have g := h l hl
      simp [bill,z] at w
      omega
    have b : Bound r u 16 2768 := by
      constructor
      intro l hl
      have w := h (0::l) (by simpa using hl)
      simp [bill,z,eq] at w
      rw [Nat.add_comm 1 (bill 31 r u l)] at w
      omega
    obtain ⟨v,w⟩ := must_wait b (e:=18) (by decide) (by decide)
    have a := advance b (by decide) (by decide) w
    obtain ⟨x,y⟩ := must_wait a (e:=2) (by decide) (by decide)
    rw [jump a (e:=2) (by decide) (by decide) (by decide)] at y
    contradiction

def node (r : Nat → S → Option S) (s : S) (i : Fin 19) :=
  if i.val = 0 then s else (r (i.val+1) s).getD s

theorem separate (h : Safe r s) (i j : Fin 19) (lt : i < j) :
    node r s i ≠ node r s j := by
  have g := initial h
  obtain ⟨v,w⟩ := must_wait g (e:=j.val+1) (by omega) (by omega)
  unfold node
  rw [ite_eq_right (by omega : j.val ≠ 0),w,Option.getD_some]
  split
  · rintro rfl
    exact no_loop g (by omega) (by omega) w
  next nz =>
    obtain ⟨u,y⟩ := must_wait g (e:=i.val+1) (by omega) (by omega)
    rw [y,Option.getD_some]
    rintro rfl
    have a := advance g (by omega) (by omega) w
    have b := advance g (by omega) (by omega) y
    obtain ⟨x,z⟩ := must_wait b (e:=19-i.val) (by omega) (by omega)
    rw [jump a (e:=19-i.val) (by omega) (by omega) (by omega)] at z
    contradiction

theorem capacity {c : Nat} (h : Safe r s) (size : HoldsAtMost S c) : 19 ≤ c := by
  apply size 19 (node r s)
  intro i j eq
  by_cases lt : i < j
  · exact False.elim (separate h i j lt eq)
  by_cases gt : j < i
  · exact False.elim (separate h j i gt eq.symm)
  omega

def decode (s : Fin 19) := if s.val = 0 then 0 else s.val + 1

def pack (i : Fin 21) : Fin 19 := ⟨min 18 (i.val - 1),by omega⟩

/-- Skip unit excesses and combine the last two credits. -/
def small (e : Nat) (s : Fin 19) : Option (Fin 19) :=
  if e ≤ 1 then some s else
  if h : decode s+e < 21 then some (pack ⟨decode s+e,h⟩) else none

def strip (l : List Nat) := l.filter (· != 1)

theorem simulate (i : Fin 21) (ok : i.val ≠ 1) (l : List Nat) :
    bill 31 small (pack i) l ≤ Trade.price 31 i (strip l) + 2*(l.length-(strip l).length) := by
  induction l generalizing i with
  | nil => simp [strip,bill,Trade.price]
  | cons e l ih =>
    have len : (strip l).length ≤ l.length := List.length_filter_le _ _
    by_cases one : e = 1
    · subst e
      have eq : strip (1::l) = strip l := by simp [strip]
      rw [bill,eq,List.length_cons]
      have a := ih i ok
      have b : small 1 (pack i) = some (pack i) := by simp [small]
      rw [b]
      simp only [ite_true]
      omega
    have eq : strip (e::l) = e::strip l := by simp [strip,one]
    rw [bill,eq,List.length_cons,List.length_cons,Trade.price,bill]
    by_cases lt : i.val+e < 21
    · let j : Fin 21 := ⟨i.val+e,lt⟩
      have a := ih j (by dsimp [j]; omega)
      have b : small e (pack i) = some (pack j) := by
        simp only [small,decode,pack,j]
        by_cases z : min 18 (i.val - 1) = 0 <;> simp only [z, ite_true, ite_false] <;> split <;> try split
        all_goals first | (congr 1; apply Fin.ext; simp only; omega) | omega
      have c : Trade.step e i = some j := dite_eq_left lt
      rw [b,c]
      simp only [Trade.price] at a
      by_cases same : i = j
      · rw [same] at *
        simp only [ite_true]
        omega
      simp only [same,ite_false]
      split <;> omega
    · have b : small e (pack i) = none := by
        simp only [small,decode,pack]
        by_cases z : min 18 (i.val - 1) = 0 <;> simp only [z, ite_true, ite_false] <;> split <;> try split
        all_goals first | rfl | omega
      have c : Trade.step e i = none := dite_eq_right lt
      rw [b,c]
      simp only
      omega

theorem achieves : Safe small 0 := by
  intro es h
  cases es with
  | nil => decide
  | cons e l =>
    have len : (strip l).length ≤ l.length := List.length_filter_le _ _
    have sum : (strip l).sum ≤ l.sum := by
      clear h len
      induction l with
      | nil => decide
      | cons a l ih =>
        simp only [strip,List.filter_cons,List.sum_cons] at *
        split <;> try simp only [List.sum_cons]
        all_goals omega
    have ok : ∀ x ∈ strip l, x ≤ 30 := fun x hx => h x (.tail _ (List.mem_filter.mp hx).1)
    by_cases one : e = 1
    · subst e
      have a := simulate 0 (by decide) l
      have b := Trade.worst31 (0::strip l) (by simpa using ok)
      have c : Trade.price 31 (0 : Fin 21) (0::strip l) = 1+Trade.price 31 (0 : Fin 21) (strip l) := by
        rw [Trade.price,bill,show Trade.step 0 (0 : Fin 21) = some 0 from rfl]
        simp
      rw [c] at b
      change bill 31 small 0 l ≤ _ at a
      rw [bill,show small 1 0 = some 0 from rfl]
      simp only [ite_true,Nat.zero_add,List.headD_cons,List.sum_cons,List.length_cons] at b ⊢
      omega
    have a := simulate 0 (by decide) (e::l)
    have eq : strip (e::l) = e :: strip l := by simp [strip,one]
    rw [eq] at a
    have b := Trade.worst31 (e::strip l) (by simpa using And.intro (h e (.head _)) ok)
    change bill 31 small 0 (e::l) ≤ _ at a
    simp only [List.headD_cons,List.sum_cons,List.length_cons] at a b ⊢
    omega

theorem uniform {c : Nat} (size : HoldsAtMost S c)
    (h : ∀ n, 35 * charged (r 2) 2 32 s (n+1) ≤ 86 * (n+1+min (2*(n+1)) 34)) :
    10 ≤ c := by
  by_cases hit : ∃ n, Delay (r 2) s n
  · obtain ⟨n,g⟩ := hit
    have u := delay_bound (r 2) size g
    have p := h n
    rw [← Nat.add_zero (n+1),at_purchase _ _ _ g] at p
    omega
  have a := (floorCost_lower (r 2) 2 32 s 199).1 (fun i _ b => hit ⟨i,b⟩)
  have b := floor_le_charged (r 2) 2 32 s (199+1)
  have d := h 199
  omega

end Durability.RetryChoice.Nineteen
