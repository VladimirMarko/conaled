import Applications.Progress.Demand

/-! Close the consumer over private copies or over the bounded implementation.
The source reply and the consumer emission are both observable at each tick. -/
namespace Progress.Demand
open Feedback Fanout Reader

variable {A B S Q : Type} {p : Consumer A B Q} {k : Nat}

abbrev Event (A B : Type) := Reader × A × Option B

def ideal (p : Consumer A B Q) (c : Coalgebra S A) :
    Mealy (Q × S × S) Unit (Event A B) := fun (q,x) _ =>
  let y := copies c x (p.ask q)
  let v := p.feed q y.1.2
  ((p.ask q,y.1.2,v.1),v.2,y.2)

def compile (p : Consumer A B Q) (k : Nat) (c : Coalgebra S A) :
    Mealy (Q × Shared S A) Unit (Option (Event A B)) := fun (q,x) _ =>
  match bounded k c x (p.ask q) with
  | (none,t) => (none,q,t)
  | (some (d,a),t) =>
    let v := p.feed q a
    (some (d,a,v.1),v.2,t)

variable (h : Bound p 0 k) (c : Coalgebra S A) (s : S)

/-- The consumer residual, including held values, is shared by the two
semantics. The signed residual of a zero-rate proof is the actual skew. -/
def Bound.At (i j : Nat) (x : Q × Shared S A) (y : Q × S × S) : Prop :=
  h.inv y.1 ((i : Int) - j) ∧ x = (y.1,frontier c s i j) ∧
    y.2 = (advance c s i,advance c s j)

theorem Bound.start {q} (init : h.inv q 0) :
    h.At c s 0 0 (q,empty s) (q,s,s) := ⟨init,rfl,rfl⟩

private theorem skew {i j : Nat} (hz : ((i : Int) - j).natAbs ≤ k) :
    lag i j ≤ k := by unfold lag; omega

private theorem advance_one (i : Nat) :
    advance c s (i+1) = (c (advance c s i)).2 := by
  rw [advance_add]
  rfl

theorem Bound.tick {i j x y} (ok : h.At c s i j x y) :
    let a := compile p k c x ()
    let b := ideal p c y ()
    a.1 = some b.1 ∧ h.At c s (bump left i b.1.1) (bump right j b.1.1) a.2 b.2 := by
  rcases y with ⟨q,t⟩
  change h.inv q _ ∧ x = (q,_) ∧ t = _ at ok
  obtain ⟨inv,rfl,rfl⟩ := ok
  have next (a : A) : h.inv (p.feed q a).2
      ((bump left i (p.ask q) : Int) - bump right j (p.ask q)) := by
    have e := h.step inv a
    convert e using 1
    cases p.ask q <;> cases (p.feed q a).1 <;> simp [bump,charge,paid] <;> omega
  have e := next (copies c (advance c s i,advance c s j) (p.ask q)).1.2
  have permitted := (allow_iff k c s i j (p.ask q) (skew (h.limit inv))).mpr
    (skew (h.limit e))
  simp only [compile,bounded,permitted,ite_true,Fanout.step,ideal,Bound.At]
  cases d : p.ask q <;> simp [d,copies,bump,advance_one] at e ⊢ <;> exact e

def requests (xs : List (Event A B)) := xs.map Prod.fst

private theorem offset (i : Nat) (r d : Reader) (ds : List Reader) :
    i + (d::ds).count r = bump r i d + ds.count r := by
  cases r <;> cases d <;> simp [bump] <;> omega

/-- Every prefix fits. The compiled run returns all replies and leaves
the very relation needed to invoke the theorem again after a suspension. -/
theorem Bound.resume {i j x y} (ok : h.At c s i j x y) (ds : List Unit) :
    let a := run (compile p k c) x ds
    let b := run (ideal p c) y ds
    let rs := requests b.1
    Fits k i j rs ∧ a.1 = b.1.map some ∧
      h.At c s (i+rs.count left) (j+rs.count right) a.2 b.2 := by
  induction ds generalizing i j x y with
  | nil =>
    refine ⟨?_,rfl,ok⟩
    intro pre hp
    change pre <+: [] at hp
    have : pre = [] := by simpa using hp
    subst pre
    exact skew (h.limit ok.1)
  | cons d ds ih =>
    cases d
    obtain ⟨e,t⟩ := h.tick c s ok
    obtain ⟨fits,eq,post⟩ := ih t
    simp only [run,requests,List.map_cons,fits_cons,offset,e]
    exact ⟨⟨skew (h.limit ok.1),fits⟩,congrArg (List.cons _) eq,post⟩

def Bound.square {q} (init : h.inv q 0) :
    Relational.RelSquare (streamRep (Eq (α := Unit)))
      (streamRep (fun (a : Option (Event A B)) b => a = some b)) :=
  solutionSquare
    ⟨fun (d,x) => compile p k c x d,(q,empty s)⟩
    ⟨fun (d,y) => ideal p c y d,(q,s,s)⟩
    Eq (fun x y => ∃ i j, h.At c s i j x y) (fun a b => a = some b)
    ⟨0,0,h.start c s init⟩ (by
      rintro ⟨⟩ ⟨⟩ x y _ ⟨i,j,ok⟩
      obtain ⟨e,t⟩ := h.tick c s ok
      exact ⟨e,_,_,t⟩)

end Progress.Demand
