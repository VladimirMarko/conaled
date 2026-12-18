import Applications.Matroid.StoredCoordinates

/-! # A binary minimum-cost decoder with stored suffix reductions -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open ColumnReduction
abbrev Bit := ZMod 2
variable {E : Type*} {r n : ℕ}

/-- Winning history is a shared chain, with the most recent choice first. -/
structure Node (E : Type*) (r : ℕ) where
  syndrome : Vector Bit r
  score : ℤ
  history : List (E × Bit)

def initial : Node E r := ⟨Vector.replicate r 0,0,[]⟩

/-- Keep the earliest candidate in a tie. Replacing a winner retains
the position of its syndrome in the table. -/
def put (x : Node E r) : List (Node E r) → List (Node E r)
  | [] => [x]
  | y :: ys =>
    if x.syndrome = y.syndrome then
      (if x.score ≤ y.score then x else y) :: ys
    else y :: put x ys

def winners (xs : List (Node E r)) := xs.foldr put []

/-- Suffix tests are independent of the received word and costs. -/
structure Layer (E : Type*) (r : ℕ) where
  label : E
  column : Vector Bit r
  feasible : Vector Bit r → Bool

variable (p : E ≃ Fin n) (v : E → Fin r → Bit)

def layer (e : E) (es : List E) : Layer E r :=
  let s := recover p v es
  ⟨e,Vector.ofFn (v e),fun z ↦ decide ((s.run z.get).residual.get = 0)⟩

def prepare : List E → List (Layer E r)
  | [] => []
  | e :: es => layer p v e es :: prepare es

variable (cost : E → Bit → ℤ)

def advance (l : Layer E r) (x : Node E r) (b : Bit) : Node E r :=
  ⟨Vector.ofFn (fun i ↦ x.syndrome.get i + b * l.column.get i),
    x.score + cost l.label b,(l.label,b) :: x.history⟩

def candidates (l : Layer E r) (xs : List (Node E r)) :=
  xs.flatMap fun x ↦ [advance cost l x 0,advance cost l x 1]

def step (xs : List (Node E r)) (l : Layer E r) : List (Node E r) :=
  winners ((candidates cost l xs).filter fun x ↦ l.feasible x.syndrome)

def run (layers : List (Layer E r)) : List (Node E r) :=
  layers.foldl (step cost) [initial]

/-- Recover the word by traversing the winning predecessor chain once. -/
def backtrack (p : E ≃ Fin n) (xs : List (E × Bit)) : Vector Bit n :=
  xs.foldl (fun w a ↦ w.set (p a.1).val a.2 (p a.1).isLt) (Vector.replicate n 0)

def result (p : E ≃ Fin n) (xs : List (Node E r)) : Vector Bit n :=
  match xs with
  | [] => Vector.replicate n 0
  | x :: _ => backtrack p x.history

def decode (es : List E) : Vector Bit n := result p (run cost (prepare p v es))

theorem feasible_iff (e : E) (es : List E) (z : Vector Bit r) :
    (layer p v e es).feasible z = true ↔
      z.get ∈ Submodule.span Bit (v '' labels es) := by
  simp only [layer,decide_eq_true_eq]
  exact recover_kernel p v es _

section Winners
variable {x y : Node E r} {xs : List (Node E r)}

theorem mem_put (h : y ∈ put x xs) : y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simpa [put] using h
  | cons a xs ih =>
    rw [put] at h
    split at h
    · split at h <;> simp_all only [List.mem_cons] <;> tauto
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inr List.mem_cons_self
    exact (ih h).imp_right (List.mem_cons_of_mem _)

theorem mem_winners (h : y ∈ winners xs) : y ∈ xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih => exact List.mem_cons.mpr ((mem_put h).imp_right ih)

private theorem nodup_put (h : (xs.map Node.syndrome).Nodup) :
    ((put x xs).map Node.syndrome).Nodup := by
  induction xs with
  | nil => simp [put]
  | cons a xs ih =>
    rw [put]
    split
    next he => split <;> simpa [he] using h
    next he =>
      rw [List.map_cons,List.nodup_cons] at h ⊢
      refine ⟨?_,ih h.2⟩
      rintro hm
      obtain ⟨y,hy,hy'⟩ := List.mem_map.mp hm
      rcases mem_put hy with rfl|hy
      · exact he hy'
      exact h.1 (List.mem_map.mpr ⟨_,hy,hy'⟩)

theorem winners_nodup (ys : List (Node E r)) : ((winners ys).map Node.syndrome).Nodup := by
  induction ys with
  | nil => exact List.nodup_nil
  | cons _ _ ih => exact nodup_put ih

def Covers (ys : List (Node E r)) (x : Node E r) : Prop :=
  ∃ y ∈ ys, y.syndrome = x.syndrome ∧ y.score ≤ x.score

private theorem covers_put (h : y = x ∨ Covers xs y) : Covers (put x xs) y := by
  induction xs with
  | nil =>
    have he : y = x := h.resolve_right (by simp [Covers])
    exact ⟨x,by simp [put],by rw [he],by rw [he]⟩
  | cons a xs ih =>
    rw [put]
    split
    next he =>
      have hm : Covers (a :: xs) y ∨ y = x := h.symm
      rcases hm with ⟨z,hz,hz',hle⟩|rfl
      · rcases List.mem_cons.mp hz with rfl|hz
        · split
          next ht => exact ⟨_,List.mem_cons_self,he.trans hz',ht.trans hle⟩
          exact ⟨_,List.mem_cons_self,hz',hle⟩
        exact ⟨z,List.mem_cons_of_mem _ hz,hz',hle⟩
      split
      · exact ⟨_,List.mem_cons_self,rfl,le_rfl⟩
      next ht => exact ⟨_,List.mem_cons_self,he.symm,le_of_not_ge ht⟩
    next he =>
      by_cases ha : a.syndrome = y.syndrome ∧ a.score ≤ y.score
      · exact ⟨_,List.mem_cons_self,ha⟩
      have hk : y = x ∨ Covers xs y := by
        rcases h with h|⟨z,hz,hz',hle⟩
        · exact Or.inl h
        rcases List.mem_cons.mp hz with rfl|hz
        · exact (ha ⟨hz',hle⟩).elim
        exact Or.inr ⟨_,hz,hz',hle⟩
      obtain ⟨z,hz,hz',hle⟩ := ih hk
      exact ⟨z,List.mem_cons_of_mem _ hz,hz',hle⟩

theorem covers_winners (h : y ∈ xs) : Covers (winners xs) y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih => exact covers_put ((List.mem_cons.mp h).imp_right ih)

end Winners
end Applications.Matroid.SyndromeDecoder
