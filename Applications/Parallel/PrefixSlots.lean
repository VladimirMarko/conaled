import Applications.Parallel.PrefixIndex

/-! Specialize the two-slot incidence table to additive measures. Lookup
uses the child ports in the original table. Only widths need evaluation. -/
namespace Applications.Parallel.PrefixDAG.Slots

abbrev Weight := Multiplicative Nat
abbrev Pair := Measure Weight

def seeds {V : Type} (a b : V) (i : Nat) := if i = 0 then a else b

def unit := seeds (⟨1,1⟩ : Pair) ⟨0,Multiplicative.ofAdd 1⟩

def scale (x y : Nat) (c : Pair) := c.width * x + c.total.toAdd * y

def applyTo (a b c : Pair) : Pair :=
  ⟨scale a.width b.width c,Multiplicative.ofAdd (scale a.total.toAdd b.total.toAdd c)⟩

variable (a b : Pair)

theorem applyTo_unit (i : Nat) : applyTo a b (unit i) = seeds a b i := by
  cases a; cases b
  simp [applyTo,unit,seeds,scale]
  split <;> simp

theorem applyTo_combine (u v : Pair) :
    applyTo a b (combine u v) = combine (applyTo a b u) (applyTo a b v) := by
  simp [applyTo,combine,scale,Nat.add_mul]
  constructor <;> ac_rfl

def specialize (r : Row Weight) : Row Weight :=
  {r with data := applyTo a b r.data}

theorem read_map (t : Table Weight) (p : Port n) :
    read (seeds a b) (t.map (specialize a b)) p = applyTo a b (read unit t p) := by
  cases p with
  | input i => exact (applyTo_unit a b i).symm
  | one => simp [read,applyTo,scale]
  | gate i =>
    simp only [read,Array.getElem?_map]
    cases t[i.val]? <;> simp [specialize,applyTo,scale]

theorem index_map (w : Network n) :
    (index unit w).map (specialize a b) = index (seeds a b) w := by
  induction w with
  | empty => simp [index]
  | push w l r ih =>
    simp only [index,Array.map_push,← ih,read_map,specialize,applyTo_combine]

abbrev Address := Option (Nat × Nat)

def fetch {A : Type} (xs : Nat → List A) (addr : Address) :=
  addr.bind fun (s,i) => (xs s)[i]?

def locate (x y : Nat) (t : Table Weight) :
    Nat → {n : Nat} → Port n → Nat → Address × Nat
  | _, _, .input j, i => (some (j,i),0)
  | _, _, .one, _ => (none,0)
  | 0, _, .gate _, _ => (none,0)
  | fuel+1, _, .gate j, i =>
    match t[j.val]? with
    | none => (none,0)
    | some row =>
      let width := scale x y (read unit t row.left)
      let u := if i < width then locate x y t fuel row.left i
               else locate x y t fuel row.right (i-width)
      (u.1,u.2+1)

theorem locate_eq {A : Type} (xs : Nat → List A) (t : Table Weight)
    (fuel : Nat) (p : Port n) (i : Nat) :
    let u := locate a.width b.width t fuel p i
    (fetch xs u.1,u.2) = seek xs (seeds a b) (t.map (specialize a b)) fuel p i := by
  induction fuel generalizing n i with
  | zero => cases p <;> rfl
  | succ k ih =>
    cases p with
    | one | input => rfl
    | gate j =>
      simp only [locate,seek,Array.getElem?_map]
      cases t[j.val]? with
      | none => rfl
      | some r =>
        simp only [Option.map_some,specialize,read_map,applyTo]
        split <;> simp only [← ih]

end Applications.Parallel.PrefixDAG.Slots
