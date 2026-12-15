import Applications.Parallel.Dissection
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Nodup

/-! Ordered holes in a fixed product shape. Each choice removes one leaf
from the shape available for subsequent choices. -/
namespace Applications.Parallel.Holes
open Dissection
variable {A : Type}

/-- A position is an address, independent of the stored values. -/
@[reducible] def Pos : Shape → Type
  | .empty => Empty
  | .leaf => Unit
  | .prod l r => Pos l ⊕ Pos r

def erase : (s : Shape) → Pos s → Shape
  | .empty, p => nomatch p
  | .leaf, _ => .empty
  | .prod l r, .inl p => .prod (erase l p) r
  | .prod l r, .inr p => .prod l (erase r p)

/-- Residual addresses still refer to their original leaves. -/
def keep : (s : Shape) → (p : Pos s) → Pos (erase s p) → Pos s
  | .empty, p => nomatch p
  | .leaf, _ => Empty.elim
  | .prod l _, .inl p => Sum.map (keep l p) id
  | .prod _ r, .inr p => Sum.map id (keep r p)

theorem keep_ne (s : Shape) (p : Pos s) (q : Pos (erase s p)) : keep s p q ≠ p := by
  induction s with
  | empty => cases p
  | leaf => cases q
  | prod l r hl hr =>
    cases p <;> cases q <;> simp [keep, hl, hr]

theorem keep_injective (s : Shape) (p : Pos s) : Function.Injective (keep s p) := by
  induction s with
  | empty => cases p
  | leaf => intro q; cases q
  | prod l r hl hr =>
    intro x y
    cases p <;> cases x <;> cases y <;> simp [keep, (hl _).eq_iff, (hr _).eq_iff] <;> rintro rfl <;> rfl

/-- Ordered contexts. Zero holes retain the entire payload. -/
@[reducible] def Context (A : Type) : (s : Shape) → ℕ → Type
  | s, 0 => s.Data A
  | s, n+1 => Σ p : Pos s, Context A (erase s p) n

@[reducible] def Marks : (s : Shape) → ℕ → Type
  | _, 0 => Unit
  | s, n+1 => Σ p : Pos s, Marks (erase s p) n

def addresses : (s : Shape) → (n : ℕ) → Marks s n → List (Pos s)
  | _, 0, _ => []
  | s, n+1, ⟨p, ps⟩ => p :: (addresses (erase s p) n ps).map (keep s p)

theorem distinct (s : Shape) (n : ℕ) (m : Marks s n) :
    (addresses s n m).Nodup ∧ (addresses s n m).length = n := by
  induction n generalizing s with
  | zero => simp [addresses]
  | succ n ih =>
    obtain ⟨p,ps⟩ := m
    obtain ⟨h,e⟩ := ih _ ps
    rw [addresses, List.nodup_cons]
    refine ⟨⟨?_, h.map (keep_injective s p)⟩, by simp [e]⟩
    intro hp
    obtain ⟨q,_,hq⟩ := List.mem_map.mp hp
    exact keep_ne s p q hq

theorem exists_keep (s : Shape) (p q : Pos s) (h : q ≠ p) :
    ∃ u, keep s p u = q := by
  induction s with
  | empty => cases p
  | leaf => exact (h (Subsingleton.elim _ _)).elim
  | prod l r hl hr =>
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        obtain ⟨u,rfl⟩ := hl p q (fun e => h (congrArg Sum.inl e))
        exact ⟨.inl u,rfl⟩
      | inr q => exact ⟨.inr q,rfl⟩
    | inr p =>
      cases q with
      | inl q => exact ⟨.inl q,rfl⟩
      | inr q =>
        obtain ⟨u,rfl⟩ := hr p q (fun e => h (congrArg Sum.inr e))
        exact ⟨.inr u,rfl⟩

private theorem lift_tail (s : Shape) (p : Pos s) (xs : List (Pos s)) (h : p ∉ xs) :
    ∃ ys, List.map (keep s p) ys = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons q xs ih =>
    obtain ⟨u,rfl⟩ := exists_keep s p q (fun e => h (by simp [e]))
    obtain ⟨ys,rfl⟩ := ih (fun e => h (List.mem_cons_of_mem _ e))
    exact ⟨u :: ys,rfl⟩

/-- Every ordered list of distinct addresses has exactly one removal history. -/
theorem unique_marks (s : Shape) (n : ℕ) (xs : List (Pos s)) (hd : xs.Nodup)
    (hl : xs.length = n) : ∃! m : Marks s n, addresses s n m = xs := by
  induction n generalizing s xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨(),rfl,fun _ _ => rfl⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨ys,rfl⟩ := lift_tail s p xs (List.nodup_cons.mp hd).1
      obtain ⟨m,e,u⟩ := ih (erase s p) ys (List.Nodup.of_map _ (List.nodup_cons.mp hd).2)
        (by simpa using hl)
      refine ⟨⟨p,m⟩, by simp [addresses, e], ?_⟩
      rintro ⟨q,k⟩ he
      obtain ⟨rfl,ht⟩ := List.cons.inj he
      exact congrArg (Sigma.mk q) (u k (List.map_injective_iff.mpr (keep_injective s q) ht))

def put : (s : Shape) → (p : Pos s) → A → (erase s p).Data A → s.Data A
  | .empty, p => nomatch p
  | .leaf, _ => fun a _ => a
  | .prod l _, .inl p => fun a y => (put l p a y.1, y.2)
  | .prod _ r, .inr p => fun a y => (y.1, put r p a y.2)

def take : (s : Shape) → (p : Pos s) → s.Data A → A × (erase s p).Data A
  | .empty, p => nomatch p
  | .leaf, _ => fun a => (a,PUnit.unit)
  | .prod l _, .inl p => fun y =>
    let v := take l p y.1
    (v.1, (v.2, y.2))
  | .prod _ r, .inr p => fun y =>
    let v := take r p y.2
    (v.1, (y.1, v.2))

theorem take_put (s : Shape) (p : Pos s) (a : A) (y : (erase s p).Data A) :
    take s p (put s p a y) = (a,y) := by
  induction s with
  | empty => cases p
  | leaf => cases y; rfl
  | prod l r hl hr => cases p <;> simp [take, put, hl, hr] <;> rfl

theorem put_take (s : Shape) (p : Pos s) (y : s.Data A) :
    put s p (take s p y).1 (take s p y).2 = y := by
  induction s with
  | empty => cases p
  | leaf => rfl
  | prod l r hl hr => cases p <;> simp [take, put, hl, hr]

def marks : (s : Shape) → (n : ℕ) → Context A s n → Marks s n
  | _, 0, _ => ()
  | s, n+1, ⟨p,c⟩ => ⟨p, marks (erase s p) n c⟩

def fill : (s : Shape) → (n : ℕ) → Context A s n → (Fin n → A) → s.Data A
  | _, 0, y, _ => y
  | s, n+1, ⟨p,c⟩, f => put s p (f 0) (fill (erase s p) n c (fun i => f i.succ))

def remove : (s : Shape) → (n : ℕ) → Marks s n → s.Data A → Context A s n × (Fin n → A)
  | _, 0, _, y => (y,Fin.elim0)
  | s, n+1, ⟨p,ps⟩, y =>
    let z := take s p y
    let rest := remove (erase s p) n ps z.2
    (⟨p,rest.1⟩, Fin.cons z.1 rest.2)

/-- The selected addresses are retained even if plugging makes them indistinguishable. -/
def marked (A : Type) (s : Shape) (n : ℕ) :
    Context A s n × (Fin n → A) ≃ Marks s n × s.Data A where
  toFun x := (marks s n x.1, fill s n x.1 x.2)
  invFun x := remove s n x.1 x.2
  left_inv := by
    rintro ⟨c,f⟩
    induction n generalizing s with
    | zero => exact Prod.ext rfl (funext fun i => Fin.elim0 i)
    | succ n ih =>
      obtain ⟨p,c⟩ := c
      have h := ih (erase s p) c (fun i => f i.succ)
      simp only at h ⊢
      simp only [marks, fill, remove, take_put, h]
      exact Prod.ext rfl (by funext i; cases i using Fin.cases <;> simp)
  right_inv := by
    rintro ⟨ps,y⟩
    induction n generalizing s with
    | zero => cases ps; rfl
    | succ n ih =>
      obtain ⟨p,ps⟩ := ps
      have h := ih (erase s p) ps (take s p y).2
      simp only [Prod.mk.injEq] at h
      simp only [remove, marks, fill, Fin.cons_zero, Fin.cons_succ, h.1, h.2, put_take]

/-- Separate a single selected leaf from the unchosen siblings. -/
def toCut : (s : Shape) → Context A s 1 → Cut s A A
  | .empty, ⟨p,_⟩ => nomatch p
  | .leaf, _ => ()
  | .prod l _, ⟨.inl p,y⟩ => .inl (toCut l ⟨p,y.1⟩,y.2)
  | .prod _ r, ⟨.inr p,y⟩ => .inr (y.1,toCut r ⟨p,y.2⟩)

def ofCut : (s : Shape) → Cut s A A → Context A s 1
  | .empty, c => nomatch c
  | .leaf, _ => ⟨(),PUnit.unit⟩
  | .prod l _, .inl (c,y) =>
    let z := ofCut l c
    ⟨.inl z.1,(z.2,y)⟩
  | .prod _ r, .inr (y,c) =>
    let z := ofCut r c
    ⟨.inr z.1,(y,z.2)⟩

def single (s : Shape) (A : Type) : Context A s 1 ≃ Cut s A A where
  toFun := toCut s
  invFun := ofCut s
  left_inv := by
    rintro ⟨p,y⟩
    induction s with
    | empty => cases p
    | leaf => cases p; cases y; rfl
    | prod l r hl hr =>
      cases p with
      | inl p =>
        exact congrArg (fun z : Context A l 1 =>
          (⟨.inl z.1, (z.2,y.2)⟩ : Context A (.prod l r) 1)) (hl p y.1)
      | inr p =>
        exact congrArg (fun z : Context A r 1 =>
          (⟨.inr z.1, (y.1,z.2)⟩ : Context A (.prod l r) 1)) (hr p y.2)
  right_inv := by
    intro c
    induction s with
    | empty => cases c
    | leaf => cases c; rfl
    | prod l r hl hr =>
      rcases c with ⟨c,y⟩ | ⟨y,c⟩ <;> simp [toCut, ofCut, hl, hr]

theorem fill_single (s : Shape) (h : Context A s 1) (f : Fin 1 → A) :
    fill s 1 h f = plug id id (f 0) s ((single s A).toFun h) := by
  change fill s 1 h f = plug id id (f 0) s (toCut s h)
  obtain ⟨p,y⟩ := h
  induction s with
  | empty => cases p
  | leaf => rfl
  | prod l r hl hr =>
    cases p with
    | inl p => simpa [fill, toCut, put, plug] using congrArg (fun x => (x,y.2)) (hl p y.1)
    | inr p => simpa [fill, toCut, put, plug] using congrArg (fun x => (y.1,x)) (hr p y.2)

/-- The fixed product shape is a container with a single shape and these positions. -/
def tabulate : (s : Shape) → (Pos s → A) → s.Data A
  | .empty, _ => PUnit.unit
  | .leaf, f => f ()
  | .prod l r, f => (tabulate l (f ∘ Sum.inl), tabulate r (f ∘ Sum.inr))

def read : (s : Shape) → s.Data A → Pos s → A
  | .empty, _, p => nomatch p
  | .leaf, a, _ => a
  | .prod l _, y, .inl p => read l y.1 p
  | .prod _ r, y, .inr p => read r y.2 p

def dataEquiv (s : Shape) (A : Type) : s.Data A ≃ (Pos s → A) where
  toFun := read s
  invFun := tabulate s
  left_inv := by
    intro y
    induction s with
    | empty => rfl
    | leaf => rfl
    | prod l r hl hr =>
      exact congrArg₂ Prod.mk (hl y.1) (hr y.2)
  right_inv := by
    intro f
    induction s with
    | empty => funext p; cases p
    | leaf => funext p; cases p; rfl
    | prod l r hl hr =>
      funext p
      cases p with
      | inl p => exact congrFun (hl (f ∘ Sum.inl)) p
      | inr p => exact congrFun (hr (f ∘ Sum.inr)) p

theorem read_put (s : Shape) (p : Pos s) (a : A) (y : (erase s p).Data A) :
    read s (put s p a y) p = a := by
  induction s with
  | empty => cases p
  | leaf => rfl
  | prod l r hl hr => cases p <;> simp [read, put, hl, hr]

theorem read_keep (s : Shape) (p : Pos s) (a : A) (y : (erase s p).Data A)
    (q : Pos (erase s p)) :
    read s (put s p a y) (keep s p q) = read (erase s p) y q := by
  induction s with
  | empty => cases p
  | leaf => cases q
  | prod l r hl hr => cases p <;> cases q <;> simp [read, erase, keep, put, hl, hr]

/-- Reading the marked leaves in order returns the supplied tuple. -/
theorem read_fill (s : Shape) (n : ℕ) (h : Context A s n) (f : Fin n → A) :
    (addresses s n (marks s n h)).map (read s (fill s n h f)) = List.ofFn f := by
  induction n generalizing s with
  | zero => simp [addresses]
  | succ n ih =>
    obtain ⟨p,c⟩ := h
    simp only [marks, addresses, fill, List.map_cons, read_put, List.map_map,
      Function.comp_def, read_keep, List.ofFn_succ]
    exact congrArg (f 0 :: ·) (ih _ c (fun i => f i.succ))

end Applications.Parallel.Holes
