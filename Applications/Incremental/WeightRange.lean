import Applications.Incremental.WeightSide

/-! Descend once to the fork of two ordered byte offsets. -/
namespace Incremental.Cursor.Weight
variable {A D : Type} {m : Layout A D} {t : Tree A D} {i j : Nat}

structure Span (A D : Type) where
  first : Half A D
  last : Half A D
  shared : Nat

def Span.visits (z : Span A D) := z.first.visits + z.last.visits - z.shared

/-- Internal traversal for ordered endpoints. Use `takeSpan` to enforce
order, range and the balance invariant at the call site. -/
def fused (t : Tree A D) (i j : Nat) : Option (Span A D) :=
  match t with
  | .empty => none
  | .leaf a w _ =>
    if j < w then some ⟨⟨.empty,a,i,1,0,0⟩,⟨.empty,a,j,1,0,0⟩,1⟩ else none
  | .node _ l r =>
    let w := l.info.width
    if j < w then
      (fused l i j).map fun z =>
        ⟨z.first.up,z.last.fromLeft .suffixRows r,z.shared+1⟩
    else if i < w then do
      let a ← side .prefixRows l i
      let b ← side .suffixRows r (j-w)
      return ⟨a.up,b.up,1⟩
    else
      (fused r (i-w) (j-w)).map fun z =>
        ⟨z.first.fromRight .prefixRows l,z.last.up,z.shared+1⟩

theorem fused_eq (le : i ≤ j) {a b : Half A D}
    (ha : side .prefixRows t i = some a) (hb : side .suffixRows t j = some b) :
    ∃ n, fused t i j = some ⟨a,b,n⟩ ∧ 0 < n ∧ n ≤ a.visits ∧ n ≤ b.visits ∧
      (i = j → n = a.visits) := by
  induction t generalizing a b i j with
  | empty => contradiction
  | leaf x w _ =>
    simp only [side] at ha hb
    split at hb
    · rename_i lt
      rw [ite_eq_left (show i < w by omega)] at ha
      cases ha; cases hb
      exact ⟨1,by simp [fused,lt],by decide,le_rfl,le_rfl,fun _ => rfl⟩
    · contradiction
  | node _ l r il ir =>
    simp only [side] at ha hb
    rw [fused]
    split
    · rename_i lt
      rw [ite_eq_left lt] at hb
      rw [ite_eq_left (show i < l.info.width by omega)] at ha
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨n,eq,_,na,nb,h⟩ := il le hx hy
      exact ⟨n+1,by rw [eq]; rfl,Nat.succ_pos _,Nat.succ_le_succ na,Nat.succ_le_succ nb,
        fun e => congrArg Nat.succ (h e)⟩
    · rename_i ge
      rw [ite_eq_right ge] at hb
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hb
      split
      · rename_i lt
        rw [ite_eq_left lt] at ha
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
        exact ⟨1,by rw [hx,hy]; rfl,by decide,Nat.succ_pos _,Nat.succ_pos _,by omega⟩
      · rename_i right
        rw [ite_eq_right right] at ha
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨n,eq,_,na,nb,h⟩ := ir (Nat.sub_le_sub_right le _) hx hy
        exact ⟨n+1,by rw [eq]; rfl,Nat.succ_pos _,Nat.succ_le_succ na,Nat.succ_le_succ nb,
          fun e => congrArg Nat.succ (h (by rw [e]))⟩

structure Across (p q : Parts A D) (z : Span A D) : Prop where
  first : Projects z.first p.left p
  last : Projects z.last q.right q
  positive : 0 < z.shared
  left : z.shared ≤ z.first.visits
  right : z.shared ≤ z.last.visits

theorem across {p q : Parts A D} (le : i ≤ j)
    (hp : partition t i = some p) (hq : partition t j = some q) :
    ∃ z, fused t i j = some z ∧ Across p q z := by
  obtain ⟨a,ha,pa⟩ := project .prefixRows hp
  obtain ⟨b,hb,pb⟩ := project .suffixRows hq
  obtain ⟨n,h,hn,na,nb,_⟩ := fused_eq le ha hb
  exact ⟨_,h,pa,pb,hn,na,nb⟩

theorem coincident {p : Parts A D} {z : Span A D}
    (hp : partition t i = some p) (hz : fused t i i = some z) :
    z.visits = p.visits ∧ z.first.calls + z.last.calls = p.calls ∧
      z.first.copies + z.last.copies = p.copies := by
  obtain ⟨a,b,ha,hb,pa,pb,cl,cp⟩ := sides hp
  obtain ⟨n,h,_,_,_,eq⟩ := fused_eq le_rfl ha hb
  cases Option.some.inj (hz.symm.trans h)
  exact ⟨by simp [Span.visits,eq rfl,pa.visits,pb.visits],cl,cp⟩

theorem Across.cost {p q : Parts A D} {z : Span A D} (h : Across p q z)
    (ht : Balanced m t) (hp : Divides m t i p) (hq : Divides m t j q) :
    let r := rank t.info.count
    z.visits ≤ 2*r + 1 ∧ z.first.calls + z.last.calls ≤ 6*r ∧
      z.first.copies + z.last.copies ≤ 18*r := by
  have old := hp.cost ht
  have new := hq.cost ht
  obtain ⟨⟨_,_,_,va,ca,pa⟩,⟨_,_,_,vb,cb,pb⟩,pos,_⟩ := h
  unfold Span.visits
  omega

/-- Extract the computed value with a proof-only witness of its contract. -/
private def result {X : Type} (x : Option X) (P : X → Prop)
    (h : ∃ a, x = some a ∧ P a) : { a // P a ∧ x = some a } :=
  let present : x.isSome := Option.isSome_iff_exists.mpr (let ⟨a,e,_⟩ := h; ⟨a,e⟩)
  ⟨x.get present,by
    obtain ⟨a,e,p⟩ := h
    have eq : x.get present = a := Option.some.inj ((Option.some_get present).trans e)
    rw [eq]
    exact ⟨p,e⟩⟩

def takeSide (s : Side) (ht : Balanced m t) (i : Nat) (hi : i < t.info.width) :=
  result (side s t i) (fun a => Projects a (s.survivor (divide ht i hi).val) (divide ht i hi).val)
    (project s (divide ht i hi).property.2)

def takeSpan (ht : Balanced m t) (i j : Nat) (le : i ≤ j) (hj : j < t.info.width) :=
  result (fused t i j) (Across (divide ht i (le.trans_lt hj)).val (divide ht j hj).val)
    (across le (divide ht i (le.trans_lt hj)).property.2 (divide ht j hj).property.2)

end Incremental.Cursor.Weight
