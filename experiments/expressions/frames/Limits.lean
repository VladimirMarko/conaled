import Final

namespace BitFrame
open SquareKit.Author FirstOrderCompiler MissingPoint

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => copies w n ++ w

theorem add (w : Word) (m n : Nat) :
    copies w (m+n) = copies w m ++ copies w n := by
  induction n with
  | zero => exact (List.append_nil _).symm
  | succ n ih => rw [Nat.add_succ,copies,ih,copies,List.append_assoc]

theorem mul (w : Word) (m n : Nat) :
    copies (copies w m) n = copies w (m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih => rw [copies,ih,Nat.mul_succ,add]

theorem diagonal (w : Word) (t : BinaryCode) :
    ∃ n, binaryValue Word appendWord t w w = copies w (n+1) := by
  apply binary_rel appendWord appendWord (fun x _ => ∃ n, x = copies w (n+1))
    _ t (u := w) (v := w) ⟨0,rfl⟩ ⟨0,rfl⟩
  rintro a b c d ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i+1+j,(add w (i+1) (j+1)).symm⟩

def Repeatable (d : Word → Option Word) (u x : Word) :=
  ∀ n, d (copies u (n+1)) = some (copies x (n+1))

theorem repeated_result {d : Word → Option Word} (start : d [] = some [])
    {u x : Word} (h : Complete d u x) : Repeatable d u x := by
  intro n
  apply Complete.result _ start
  induction n with
  | zero => exact h
  | succ n ih => exact ih.app h

theorem collision (d : Word → Option Word) (a z : BinaryCode) (w x : Word) (hx : x ≠ [])
    (read : Repeatable d (binaryValue Word appendWord a w w) x)
    (reset : Repeatable d (binaryValue Word appendWord z w w) []) : False := by
  obtain ⟨m,r⟩ := diagonal w a
  obtain ⟨n,s⟩ := diagonal w z
  have hr := read n
  have hz := reset m
  rw [r,mul,Nat.mul_comm] at hr
  rw [s,mul] at hz
  have nil (k : Nat) : copies [] k = [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [copies,ih]; rfl
  rw [nil] at hz
  exact hx (List.append_eq_nil_iff.mp (Option.some.inj (hr.symm.trans hz))).2


open AuthorText Capability

theorem distinct (d : Word → Option Word) (l r : Word → Word) (emit : user_Term → BinaryCode)
    (correct : ∀ x y t, Repeatable d (binaryValue Word appendWord (emit t) (l x) (r y))
      (user_direct t x y)) (x : Word) (hx : x ≠ []) : l x ≠ r x := by
  intro eq
  have read := correct x x user_xref
  have reset := correct x x need
  rw [eq] at read reset
  exact collision d (emit user_xref) (emit need) (r x) x hx read reset

theorem final_run (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s) :
    Prod.map (scan .skip) id
      (binaryRun Word appendWord s (finalCode t) (payload x) (payload y) z) =
      (some (user_direct t x y),z) := by
  rw [SquareKit.Author.executes]
  exact Prod.ext (final_correct _ _ _) rfl

example :
    let u := binaryValue Word appendWord (finalCode user_xref) (payload [true]) (payload [])
    scan .skip (u ++ u) = some [true,true,true] := rfl

end BitFrame

namespace BitFrame
open SquareKit.Author MissingPoint AuthorText

def pad (k : Nat) (w : Word) : Word := List.replicate k false ++ true :: w

theorem unique_pad {x y : Word} (n m : Nat) (h : pad n x = pad m y) : x = y := by
  induction n generalizing m with
  | zero => cases m <;> simp [pad,List.replicate_succ] at h; exact h
  | succ n ih =>
    cases m with
    | zero => simp [pad,List.replicate_succ] at h
    | succ m =>
      apply ih m
      simpa [pad,List.replicate_succ] using h

def words : Nat → List Word
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem contains (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => exact List.Mem.head _
  | cons b x ih =>
    rw [List.length_cons,words]
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,ih,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨x,ih,rfl⟩)

theorem escape {A : Type} [DecidableEq A] (f : A → A) (p : A → Prop) [DecidablePred p]
    (inj : Function.Injective f) (s : List A) (x : A) (mem : x ∈ s) (ok : A → Prop)
    (hx : ok x) (step : ∀ y ∈ s, ok y → ¬ p y → f y ∈ s ∧ ok (f y) ∧ f y ≠ x) :
    ∃ y, ok y ∧ p y := by
  by_cases h : p x
  · exact ⟨x,hx,h⟩
  obtain ⟨m,o,ne⟩ := step x mem hx h
  let rest := s.filter (fun y => decide (y ≠ x))
  have small : rest.length < s.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x,mem,by simp⟩
  refine escape f p inj rest (f x) (List.mem_filter.mpr ⟨m,decide_eq_true ne⟩) ok o ?_
  intro y hy hq hp
  obtain ⟨hy,hn⟩ := List.mem_filter.mp hy
  obtain ⟨my,oy,ny⟩ := step y hy hq hp
  exact ⟨List.mem_filter.mpr ⟨my,decide_eq_true ny⟩,oy,
    fun eq => of_decide_eq_true hn (inj eq)⟩
termination_by s.length

theorem long (l : Word → Word) (inj : Function.Injective l) (k : Nat) :
    ∃ x, x.length = k ∧ k ≤ (l x).length := by
  let f := fun x => pad (k - (l x).length - 1) (l x)
  have injective : Function.Injective f := fun _ _ h => inj (unique_pad _ _ h)
  let z := List.replicate k false
  have hz : z.length = k := List.length_replicate
  refine escape f (fun y => k ≤ (l y).length) injective (words k) z
    (hz ▸ contains z) (fun y => y.length = k) hz ?_
  intro y _ _ short
  have size : (f y).length = k := by simp [f,pad]; omega
  have marker : true ∈ f y := by simp [f,pad]
  refine ⟨size ▸ contains (f y),size,?_⟩
  intro eq
  rw [eq] at marker
  simp [z] at marker

/-- Even a constant empty answer can require a long raw word. -/
theorem lower (d : Word → Option Word) (l r : Word → Word) (a b : BinaryCode)
    (ha : ∀ x y, d (binaryValue Word appendWord a (l x) (r y)) = some x)
    (hb : ∀ x y, d (binaryValue Word appendWord b (l x) (r y)) = some y)
    (k : Nat) : ∃ x y, x.length = k ∧ y.length = k ∧
      ∀ c, k ≤ (binaryValue Word appendWord c (l x) (r y)).length := by
  have il : Function.Injective l := by
    intro x y h
    have e := ha x []
    rw [h,ha] at e
    exact (Option.some.inj e).symm
  have ir : Function.Injective r := by
    intro x y h
    have e := hb [] x
    rw [h,hb] at e
    exact (Option.some.inj e).symm
  obtain ⟨x,hx,u⟩ := long l il k
  obtain ⟨y,hy,v⟩ := long r ir k
  refine ⟨x,y,hx,hy,fun c => ?_⟩
  exact binary_rel appendWord appendWord (fun w _ => k ≤ w.length)
    (fun _ _ _ _ h _ => by rw [appendWord,List.length_append]; omega)
    c (x := l x) (y := r y) (u := []) (v := []) u v

end BitFrame
