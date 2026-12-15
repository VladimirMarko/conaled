import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Group.Hom.Defs

/-! Words in one generator with a unary operation. Every occurrence of
the generator and every application contributes one to the bound. -/

namespace BoundedProbe

inductive Word where
  | empty
  | seed (rest : Word)
  | call (arg rest : Word)
  deriving DecidableEq, Repr

namespace Word

def size : Word → Nat
  | .empty => 0
  | .seed r => r.size + 1
  | .call x r => x.size + r.size + 1

def cat : Word → Word → Word
  | .empty, y => y
  | .seed r, y => .seed (r.cat y)
  | .call x r, y => .call x (r.cat y)

theorem size_cat (x y : Word) : (x.cat y).size = x.size + y.size := by
  induction x <;> simp_all only [size, cat] <;> omega

instance : Monoid Word where
  one := .empty
  mul := cat
  one_mul _ := rfl
  mul_one x := by change x.cat .empty = x; induction x <;> simp_all [cat]
  mul_assoc x y z := by
    change (x.cat y).cat z = x.cat (y.cat z)
    induction x <;> simp_all [cat]

def wrap (w : Word) := call w empty
def generator := seed empty

variable {A : Type} [Monoid A] (a : A) (b : A → A)

def read : Word → A
  | .empty => 1
  | .seed r => a * read r
  | .call x r => b (read x) * read r

theorem read_cat (x y : Word) :
    read a b (x.cat y) = read a b x * read a b y := by
  induction x <;> simp_all [cat, read, mul_assoc]

def interpret : Word →* A where
  toFun := read a b
  map_one' := rfl
  map_mul' := read_cat a b

def list : Nat → List Word
  | 0 => [.empty]
  | n+1 =>
    let xs := list n
    .empty :: xs.map seed ++ xs.flatMap fun x =>
      (xs.filter fun y => x.size + y.size ≤ n).map (call x)

theorem contains (n : Nat) (w : Word) (h : w.size ≤ n) : w ∈ list n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | empty => exact .head _
    | seed r => exact (Nat.not_succ_le_zero _ h).elim
    | call x r => exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    rw [list]
    cases w with
    | empty => exact List.mem_append.mpr (.inl (.head _))
    | seed r =>
      exact List.mem_append.mpr (.inl (.tail _ (List.mem_map.mpr ⟨r,ih r (Nat.le_of_succ_le_succ h),rfl⟩)))
    | call x r =>
      have e : x.size + r.size ≤ n := Nat.le_of_succ_le_succ h
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,ih x (by omega),?_⟩))
      exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨ih r (by omega),decide_eq_true e⟩,rfl⟩

theorem complete (n : Nat) (w : Word) : w ∈ list n ↔ w.size ≤ n := by
  refine ⟨?_,contains n w⟩
  induction n generalizing w with
  | zero => cases w <;> simp [list,size]
  | succ n ih =>
    intro hw
    rw [list] at hw
    rcases List.mem_append.mp hw with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Nat.zero_le _
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih r hr)
    · obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (of_decide_eq_true (List.mem_filter.mp hr).2)

end Word

def Cap (n : Nat) := Option { w : Word // w.size ≤ n }

namespace Cap

variable {n : Nat}

def clip (n : Nat) (w : Word) : Cap n :=
  if h : w.size ≤ n then some ⟨w,h⟩ else none

theorem hit {w : Word} {v : {x : Word // x.size ≤ n}} :
    clip n w = some v ↔ w = v.val := by
  constructor
  · intro e
    by_cases h : w.size ≤ n
    · have he : some (⟨w,h⟩ : {x : Word // x.size ≤ n}) = some v :=
        (show clip n w = some ⟨w,h⟩ from dite_eq_left h).symm.trans e
      exact congrArg Subtype.val (Option.some.inj he)
    · cases (show clip n w = none from dite_eq_right h).symm.trans e
  · rintro rfl
    exact dite_eq_left v.property

instance : DecidableEq (Cap n) := inferInstanceAs (DecidableEq (Option {w : Word // w.size ≤ n}))

def states (n : Nat) : List (Cap n) := none :: (Word.list n).map (clip n)

end Cap

theorem Word.distinct (n : Nat) : (list n).Nodup := by
  induction n with
  | zero => simp [list]
  | succ n ih =>
    rw [list,List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨by simp, ih.map (fun _ _ h => Word.seed.inj h)⟩,?_,?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun x _ => (ih.filter _).map (fun _ _ h => (Word.call.inj h).2),?_⟩
      refine List.Pairwise.imp ?_ ih
      intro x y ne
      apply List.disjoint_left.mpr
      simp only [List.mem_map]
      rintro _ ⟨z,_,rfl⟩ ⟨u,_,eq⟩
      exact ne (Word.call.inj eq.symm).1
    · intro a ha b hb eq
      obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      subst a
      simp at ha

theorem Cap.distinct (n : Nat) : (states n).Nodup := by
  unfold states
  erw [List.nodup_cons]
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    have k := (Word.complete n x).mp hx
    rw [show clip n x = some ⟨x,k⟩ from dite_eq_left k] at e
    contradiction
  · refine (Word.distinct n).map_on ?_
    intro x hx y hy h
    have k := (Word.complete n x).mp hx
    have l := (Word.complete n y).mp hy
    rw [show clip n x = some ⟨x,k⟩ from dite_eq_left k,
        show clip n y = some ⟨y,l⟩ from dite_eq_left l] at h
    exact congrArg Subtype.val (Option.some.inj h)

namespace Cap
variable {n : Nat}

instance : Fintype (Cap n) where
  elems := ⟨states n,distinct n⟩
  complete x := by
    change x ∈ (states n : List (Cap n))
    rcases x with _ | ⟨w,h⟩
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨w,(Word.complete n w).mpr h,dite_eq_left h⟩)

theorem card (n : Nat) : Fintype.card (Cap n) = (Word.list n).length + 1 := by
  change (states n).length = _
  unfold states
  erw [List.length_cons,List.length_map]

def times : Cap n → Cap n → Cap n
  | some a, some b => clip n (a.val.cat b.val)
  | _, _ => none

def wrap : Cap n → Cap n
  | some x => clip n x.val.wrap
  | none => none

theorem clip_cat (x y : Word) :
    clip n (x.cat y) = times (clip n x) (clip n y) := by
  by_cases h : x.size ≤ n
  · by_cases k : y.size ≤ n
    · rw [show clip n x = some ⟨x,h⟩ from dite_eq_left h,show clip n y = some ⟨y,k⟩ from dite_eq_left k]
      rfl
    · have e : ¬(x.cat y).size ≤ n := by rw [Word.size_cat]; omega
      rw [show clip n y = none from dite_eq_right k,show clip n (x.cat y) = none from dite_eq_right e, show clip n x = some ⟨x,h⟩ from dite_eq_left h]
      rfl
  · have e : ¬(x.cat y).size ≤ n := by rw [Word.size_cat]; omega
    rw [show clip n x = none from dite_eq_right h,show clip n (x.cat y) = none from dite_eq_right e]
    rfl

theorem clip_wrap (x : Word) : clip n x.wrap = wrap (clip n x) := by
  by_cases h : x.size ≤ n
  · rw [show clip n x = some ⟨x,h⟩ from dite_eq_left h]; rfl
  · have e : ¬x.wrap.size ≤ n := by simp only [Word.wrap,Word.size]; omega
    rw [show clip n x = none from dite_eq_right h,show clip n x.wrap = none from dite_eq_right e]
    rfl

theorem generator_size (i : Nat) : (Word.generator ^ i).size = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    change ((Word.generator ^ i).cat Word.generator).size = _
    rw [Word.size_cat, ih]
    rfl

theorem onto (n : Nat) : Function.Surjective (clip n) := by
  rintro (_ | ⟨w,h⟩)
  · refine ⟨Word.generator ^ (n+1), dite_eq_right ?_⟩
    rw [generator_size]; omega
  · exact ⟨w,dite_eq_left h⟩

instance : Monoid (Cap n) where
  one := clip n 1
  mul := times
  one_mul y := by
    obtain ⟨y,rfl⟩ := onto n y
    exact (clip_cat 1 y).symm.trans (congrArg (clip n) (one_mul y))
  mul_one x := by
    obtain ⟨x,rfl⟩ := onto n x
    exact (clip_cat x 1).symm.trans (congrArg (clip n) (mul_one x))
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := onto n x
    obtain ⟨y,rfl⟩ := onto n y
    obtain ⟨z,rfl⟩ := onto n z
    change times (times _ _) _ = times _ (times _ _)
    simp only [← clip_cat]
    exact congrArg (clip n) (mul_assoc x y z)

def quotient (n : Nat) : Word →* Cap n where
  toFun := clip n
  map_one' := rfl
  map_mul' := clip_cat

end Cap
end BoundedProbe
