import Examples.TheoryReplay
open SquareKit.FiniteTheory

variable {n : Nat} (o : View n) (L R : Model n) (name : String)

def Factors (f : Nat → Nat → Nat) : Prop :=
  ∀ x y : Value n,
    o (applyTable L ⟨name, .binary⟩ (x,y)) = f (o x) (o y) ∧
    o (applyTable R ⟨name, .binary⟩ (x,y)) = f (o x) (o y)

instance (f : Nat → Nat → Nat) : Decidable (Factors o L R name f) := by
  unfold Factors
  infer_instance

theorem factor_law {f : Nat → Nat → Nat} (h : Factors o L R name f) :
    Law o L R ⟨name, .binary⟩ := by
  intro x y e
  have a : o x.1 = o y.1 := e.1
  have b : o x.2 = o y.2 := e.2
  exact (h x.1 x.2).1.trans ((congrArg₂ f a b).trans (h y.1 y.2).2.symm)

theorem recover_factor (r : Nat → Value n) (hr : ∀ x, o (r (o x)) = o x)
    (h : Law o L R ⟨name, .binary⟩) :
    Factors o L R name (fun a b => o (applyTable L ⟨name, .binary⟩ (r a,r b))) := by
  intro x y
  have e := h (r (o x), r (o y)) (x,y) ⟨hr x,hr y⟩
  exact ⟨(h (x,y) (x,y) ⟨rfl,rfl⟩).trans e.symm, e.symm⟩

def src := include_str "rows.theory"
def coarse : View 2 := view [0,1,1]
def broken : Model 2 := [("get",[0,1,0,0,1,0,0,1,0])]

def Checked (q : Query n σ) (name : String) (f : Nat → Nat → Nat) : Prop :=
  σ = [⟨name,.binary⟩] ∧ q.middle = [] ∧
  Factors (view q.labels) q.source q.target name f ∧
  Closed q.limit q.source q.term ∧ Closed q.limit q.target q.term

instance (q : Query n σ) (name : String) (f : Nat → Nat → Nat) :
    Decidable (Checked q name f) := by
  unfold Checked
  infer_instance

theorem sufficient (q : Query n σ) (name : String) (f : Nat → Nat → Nat)
    (h : Checked q name f) : q.Requirements := by
  refine ⟨?_,h.2.2.2⟩
  rw [h.2.1, Chain]
  intro s hs
  rw [h.1] at hs
  have eq := List.mem_singleton.mp hs
  subst s
  exact factor_law _ _ _ name h.2.2.1

def test (source route program name : String) (f : Nat → Nat → Nat) : Bool :=
  match request source route program with
  | .error _ => false
  | .ok p => decide (Checked p.2.2 name f)

theorem sound (source route program name : String) (f : Nat → Nat → Nat)
    (h : test source route program name f = true) : Certified source route program := by
  apply certify
  unfold test at h
  unfold Obligations
  revert h
  cases request source route program with
  | error => exact fun h => False.elim (Bool.false_ne_true h)
  | ok p => exact fun h => sufficient p.2.2 name f (of_decide_eq_true h)

theorem via_factor : Certified src "pass" "client" :=
  sound src "pass" "client" "get" (fun _ b => b) (by decide +kernel)

example : ¬ ∃ f, Factors coarse broken broken "get" f := by
  rintro ⟨f,h⟩
  have e := factor_law _ _ _ _ h ((0,1) : Value 2 × Value 2) ((0,2) : Value 2 × Value 2) ⟨rfl,rfl⟩
  exact (by decide : (1 : Nat) ≠ 0) e
