import Applications.Languages.GrammarMigration

/-! Preparing a checkpoint before a known grammar change. Keep the old
logical code and bound the number of values of one additional field. -/
namespace FiniteGrammar.Migration
variable {A B O P : Type} [DecidableEq O] [DecidableEq P]
variable (g : Grammar A) (old : List A → O) (h : Grammar B) (view : List B → P)

def targets := options g old h (live h view)

theorem mem_targets (n j : Nat) :
    j ∈ targets g old h view n ↔ ∃ u, code g old u = n ∧ code h view u = j := by
  simp only [targets,mem_options,live_after]

def attach (n j : Nat) := (n,(targets g old h view n).idxOf j)

def recover (s : Nat × Nat) := ((targets g old h view s.1)[s.2]?).getD 0

def record (u : Word) := attach g old h view (code g old u) (code h view u)

theorem recorded (u : Word) :
    recover g old h view (record g old h view u) = code h view u := by
  have e := (mem_targets g old h view _ _).mpr ⟨u,rfl,rfl⟩
  simp only [recover,record,attach,List.getElem?_idxOf e,Option.getD_some]

def Fits (k : Nat) :=
  ∀ n ∈ List.range (classes g old).length, (targets g old h view n).length ≤ k

instance (k : Nat) : Decidable (Fits g old h view k) := by
  unfold Fits
  infer_instance

def width :=
  (List.range (classes g old).length).foldr
    (fun n m => max (targets g old h view n).length m) 0

theorem fits_iff (k : Nat) :
    Fits g old h view k ↔ width g old h view ≤ k := by
  unfold Fits width
  generalize List.range (classes g old).length = xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons,max_le_iff,← ih,List.forall_mem_cons]

theorem bounded {k : Nat} (ok : Fits g old h view k) (u : Word) :
    (record g old h view u).2 < k := by
  have e := (mem_targets g old h view _ _).mpr ⟨u,rfl,rfl⟩
  exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem e) (ok _ (cover g old u))

theorem minimum (k : Nat) :
    Fits g old h view k ↔
    ∃ (tag : Word → Nat) (read : Nat × Nat → Nat),
      ∀ u, tag u < k ∧ read (code g old u,tag u) = code h view u := by
  constructor
  · exact fun ok => ⟨fun u => (record g old h view u).2,recover g old h view,
      fun u => ⟨bounded _ _ _ _ ok u,recorded _ _ _ _ u⟩⟩
  · rintro ⟨tag,read,ok⟩ n _
    have sub : targets g old h view n ⊆ (List.range k).map (fun i => read (n,i)) := by
      intro j hj
      obtain ⟨u,rfl,rfl⟩ := (mem_targets _ _ _ _ _ _).mp hj
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (ok u).1,(ok u).2⟩
    have nd : (targets g old h view n).Nodup := List.nodup_dedup _
    simpa using nd.length_le_of_subset sub

/-- Each transition can come from a separate installed image. -/
def advance (before afterStep : Nat → Bool → Nat) (s : Nat × Nat) (x : Bool) :=
  attach g old h view (before s.1 x) (afterStep (recover g old h view s) x)

theorem update (before afterStep : Nat → Bool → Nat)
    (left : ∀ u x, before (code g old u) x = code g old (u ++ [x]))
    (right : ∀ u x, afterStep (code h view u) x = code h view (u ++ [x]))
    (u : Word) (x : Bool) :
    advance g old h view before afterStep (record g old h view u) x =
      record g old h view (u ++ [x]) := by
  rw [advance,recorded,right]
  exact congrArg (fun n => attach g old h view n (code h view (u ++ [x]))) (left u x)

/-- Even just testing the current word against an arbitrary later
literal forces unbounded information within an old dead class. -/
theorem unannounced (k : Nat) :
    ¬ ∃ tag : Word → Nat, (∀ u, tag u < k) ∧
      ∀ w : Word, ∃ test : Nat × Nat → Bool,
        ∀ u, test (code g old u,tag u) = decide (u = w) := by
  rintro ⟨tag,bound,ready⟩
  let long := fun i => List.replicate (limit g + 1 + i) false
  have deadAt (i : Nat) : after g (long i) = [] := by
    apply empty_after
    intro hu
    have h := short hu
    simp [long] at h
    omega
  have inj : Function.Injective (tag ∘ long) := by
    intro i j e
    obtain ⟨test,ht⟩ := ready (long j)
    have same : code g old (long i) = code g old (long j) := by
      rw [code,code,← sig_after,← sig_after,deadAt,deadAt]
    have f := ht (long i)
    change tag (long i) = tag (long j) at e
    rw [same,e,ht] at f
    have eq : long i = long j := of_decide_eq_true (by simpa using f.symm)
    simpa [long] using congrArg List.length eq
  have sub : (List.range (k+1)).map (tag ∘ long) ⊆ List.range k := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (bound _)
  have bad := (List.nodup_range.map inj).length_le_of_subset sub
  simp at bad
  omega

end FiniteGrammar.Migration
