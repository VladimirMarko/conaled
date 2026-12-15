import Applications.Incremental.WeightGroup
import Applications.Incremental.WeightRange

/-! Collect an ordered context without rebuilding any subtree. -/
namespace Incremental.Cursor.Weight
open Side
variable {A D : Type} {m : Layout A D} {t : Tree A D} {i j : Nat}

structure Wing (A D : Type) where
  item : A
  offset : Nat
  path : Path A D
  visits : Nat

def wing (s : Side) (t : Tree A D) (k : Nat) : Option (Wing A D) :=
  match t with
  | .empty => none
  | .leaf x w _ => if k < w then some ⟨x,k,.hole,1⟩ else none
  | .node _ l r =>
    if k < l.info.width then
      (wing s l k).map fun a =>
        ⟨a.item,a.offset,match s with
          | .prefixRows => a.path
          | .suffixRows => .right a.path r, a.visits+1⟩
    else
      (wing s r (k-l.info.width)).map fun a =>
        ⟨a.item,a.offset,match s with
          | .prefixRows => .left l a.path
          | .suffixRows => a.path, a.visits+1⟩

def Outside (m : Layout A D) (s : Side) (p : Path A D) (xs : List A) : Prop :=
  match s with
  | .prefixRows => Fits m p xs []
  | .suffixRows => Fits m p [] xs

theorem wing_spec (ht : Balanced m t) (s : Side) {a : Half A D}
    (hit : side s t i = some a) :
    ∃ p, wing s t i = some ⟨a.item,a.offset,p,a.visits⟩ ∧
      Balanced m a.tree ∧ Outside m s p a.tree.items ∧ p.frames < a.visits := by
  induction ht generalizing i a with
  | empty => contradiction
  | single x =>
    simp only [Tree.single,side] at hit
    split at hit
    · rename_i lt
      cases hit
      exact ⟨.hole,by simp [wing,Tree.single,lt],.empty,by cases s <;> exact .hole,Nat.le_refl _⟩
    · contradiction
  | cat hl hr _ il ir =>
    simp only [Tree.cat,side] at hit
    simp only [Tree.cat,wing]
    split at hit
    · rename_i lt
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨p,hp,bal,fit,cost⟩ := il hu
      rw [ite_eq_left lt,hp,Option.map_some]
      cases s with
      | prefixRows => exact ⟨_,rfl,bal,fit,Nat.lt_succ_of_lt cost⟩
      | suffixRows =>
        have z := join_spec bal hr
        refine ⟨_,rfl,z.balanced,?_,Nat.succ_lt_succ cost⟩
        simp only [Half.fromLeft,Half.attach,z.rows,Outside]
        exact .right fit hr
    · rename_i ge
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨p,hp,bal,fit,cost⟩ := ir hu
      rw [ite_eq_right ge,hp,Option.map_some]
      cases s with
      | suffixRows => exact ⟨_,rfl,bal,fit,Nat.lt_succ_of_lt cost⟩
      | prefixRows =>
        have z := join_spec hl bal
        refine ⟨_,rfl,z.balanced,?_,Nat.succ_lt_succ cost⟩
        simp only [Half.fromRight,Half.attach,z.rows,Outside]
        exact .left hl fit

structure Site (A D : Type) where
  first : A
  start : Nat
  last : A
  stop : Nat
  path : Path A D
  visits : Nat
  sameLeaf : Bool

/-- The caller supplies ordered in-range endpoints. A fork stores the
prefix context outside the suffix context, so the latter runs first. -/
def locate (t : Tree A D) (i j : Nat) : Option (Site A D) :=
  match t with
  | .empty => none
  | .leaf x w _ => if j < w then some ⟨x,i,x,j,.hole,1,true⟩ else none
  | .node _ l r =>
    let w := l.info.width
    if j < w then
      (locate l i j).map fun z => {z with path := .right z.path r, visits := z.visits+1}
    else if i < w then do
      let a ← wing prefixRows l i
      let b ← wing suffixRows r (j-w)
      return ⟨a.item,a.offset,b.item,b.offset,.compose a.path b.path,a.visits+b.visits+1,false⟩
    else
      (locate r (i-w) (j-w)).map fun z => {z with path := .left l z.path, visits := z.visits+1}

theorem locate_spec (ht : Balanced m t) (le : i ≤ j) {a b : Half A D}
    (ha : side prefixRows t i = some a) (hb : side suffixRows t j = some b) :
    ∃ p n flag, locate t i j = some ⟨a.item,a.offset,b.item,b.offset,p,n,flag⟩ ∧
      Balanced m a.tree ∧ Balanced m b.tree ∧ Fits m p a.tree.items b.tree.items ∧
      p.frames < n ∧ n < a.visits + b.visits ∧
      (flag → Focus m p t) ∧ (i = j → flag) := by
  induction ht generalizing i j a b with
  | empty => contradiction
  | single x =>
    simp only [Tree.single,side] at ha hb
    split at hb
    · rename_i lt
      rw [ite_eq_left (le.trans_lt lt)] at ha
      cases ha; cases hb
      exact ⟨.hole,1,true,by simp [locate,Tree.single,lt],.empty,.empty,.hole,
        Nat.le_refl _,Nat.le_refl _,fun _ => .leaf x,fun _ => rfl⟩
    · contradiction
  | @cat l r hl hr c il ir =>
    simp only [Tree.cat,side] at ha hb
    simp only [Tree.cat,locate]
    split
    · rename_i lt
      rw [ite_eq_left lt] at hb
      rw [ite_eq_left (le.trans_lt lt)] at ha
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨p,n,f,eq,bx,by',w,sz,v,one,same⟩ := il le hx hy
      have z := join_spec by' hr
      rw [eq,Option.map_some]
      refine ⟨_,_,_,rfl,bx,z.balanced,?_,Nat.succ_lt_succ sz,?_,
        fun e => .right (one e) c,same⟩
      · simp only [Half.fromLeft,Half.attach,z.rows]
        exact .right w hr
      · simp only [Half.fromLeft,Half.attach,Half.up]; omega
    · rename_i ge
      rw [ite_eq_right ge] at hb
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hb
      split
      · rename_i lt
        rw [ite_eq_left lt] at ha
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨p,eq,bx,u,sz⟩ := wing_spec hl _ hx
        obtain ⟨q,eq',by',v,sz'⟩ := wing_spec hr _ hy
        rw [eq,eq']
        refine ⟨.compose p q,x.visits+y.visits+1,false,rfl,bx,by',.compose u v,?_,?_,
          by simp,by omega⟩
        · rw [Path.frames]; omega
        · simp only [Half.fromLeft,Half.fromRight,Half.up]; omega
      · rename_i right
        rw [ite_eq_right right] at ha
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨p,n,f,eq,bx,by',w,sz,v,one,same⟩ := ir (Nat.sub_le_sub_right le _) hx hy
        have z := join_spec hl bx
        rw [eq,Option.map_some]
        refine ⟨_,_,_,rfl,z.balanced,by',?_,Nat.succ_lt_succ sz,?_,
          fun e => .left (one e) c,fun e => same (by rw [e])⟩
        · simp only [Half.fromRight,Half.attach,z.rows]
          exact .left hl w
        · simp only [Half.fromRight,Half.attach,Half.up]; omega

theorem wing_light (ht : Balanced m t) (s : Side) {z : Wing A D}
    (hit : wing s t i = some z) : z.path.Light ∧ z.path.mass ≤ t.info.count := by
  induction ht generalizing i z with
  | empty => contradiction
  | single x =>
    simp only [Tree.single,wing] at hit
    split at hit
    · cases hit; exact ⟨trivial,Nat.zero_le _⟩
    · contradiction
  | @cat l r _ _ c il ir =>
    simp only [Tree.cat,wing] at hit
    change _ ∧ _ ≤ l.info.count + r.info.count
    split at hit
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
      have a := il hx
      cases s with
      | prefixRows => exact ⟨a.1,a.2.trans (Nat.le_add_right ..)⟩
      | suffixRows => exact ⟨⟨a.1,a.2.trans c.2.2.1⟩,Nat.add_le_add_right a.2 _⟩
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
      have a := ir hx
      cases s with
      | prefixRows => exact ⟨⟨a.1,a.2.trans c.2.2.2⟩,Nat.add_le_add_left a.2 _⟩
      | suffixRows => exact ⟨a.1,a.2.trans (Nat.le_add_left ..)⟩

theorem locate_light (ht : Balanced m t) {z : Site A D}
    (hit : locate t i j = some z) : z.path.Light ∧ z.path.mass ≤ t.info.count := by
  induction ht generalizing i j z with
  | empty => contradiction
  | single x =>
    simp only [Tree.single,locate] at hit
    split at hit
    · cases hit; exact ⟨trivial,Nat.zero_le _⟩
    · contradiction
  | @cat l r hl hr c il ir =>
    simp only [Tree.cat,locate] at hit
    change _ ∧ _ ≤ l.info.count + r.info.count
    split at hit
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
      have a := il hx
      exact ⟨⟨a.1,a.2.trans c.2.2.1⟩,Nat.add_le_add_right a.2 _⟩
    · split at hit
      · obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨y,hy,e⟩ := Option.bind_eq_some_iff.mp rest
        cases e
        have a := wing_light hl _ hx
        have b := wing_light hr _ hy
        exact ⟨⟨a.1,b.1⟩,Nat.add_le_add a.2 b.2⟩
      · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
        have a := ir hx
        exact ⟨⟨a.1,a.2.trans c.2.2.2⟩,Nat.add_le_add_left a.2 _⟩

private def checked {X : Type} (x : Option X) (P : X → Prop)
    (h : ∃ a, x = some a ∧ P a) : { a // P a } :=
  let ok : x.isSome := Option.isSome_iff_exists.mpr (let ⟨a,e,_⟩ := h; ⟨a,e⟩)
  ⟨x.get ok,by
    obtain ⟨a,e,p⟩ := h
    rwa [Option.some.inj ((Option.some_get ok).trans e)]⟩

structure Gathered (m : Layout A D) (s : Side) (p : Parts A D) (z : Wing A D) : Prop where
  item : z.item = p.item
  offset : z.offset = p.offset
  outside : Outside m s z.path (s.survivor p).items
  light : z.path.Light
  frames : z.path.frames < z.visits
  visits : z.visits = p.visits

def gather (s : Side) (ht : Balanced m t) (i : Nat) (hi : i < t.info.width) :=
  checked (wing s t i) (Gathered m s (divide ht i hi).val) (by
    obtain ⟨a,ha,u⟩ := project s (divide ht i hi).property.2
    obtain ⟨p,e,_,w,c⟩ := wing_spec ht s ha
    rw [u.tree] at w
    exact ⟨_,e,u.item,u.offset,w,(wing_light ht s e).1,c,u.visits⟩)

structure Located (m : Layout A D) (t : Tree A D) (p q : Parts A D) (z : Site A D) : Prop where
  first : z.first = p.item
  start : z.start = p.offset
  last : z.last = q.item
  stop : z.stop = q.offset
  fits : Fits m z.path p.left.items q.right.items
  light : z.path.Light
  frames : z.path.frames < z.visits
  visits : z.visits < p.visits + q.visits
  focus : z.sameLeaf → Focus m z.path t

def collectRange (ht : Balanced m t) (i j : Nat) (le : i ≤ j) (hj : j < t.info.width) :=
  checked (locate t i j)
    (Located m t (divide ht i (le.trans_lt hj)).val (divide ht j hj).val) (by
      obtain ⟨a,ha,u⟩ := project prefixRows (divide ht i (le.trans_lt hj)).property.2
      obtain ⟨b,hb,v⟩ := project suffixRows (divide ht j hj).property.2
      obtain ⟨p,n,f,e,_,_,w,c,bound,one,_⟩ := locate_spec ht le ha hb
      rw [u.tree,v.tree] at w
      rw [u.visits,v.visits] at bound
      exact ⟨_,e,u.item,u.offset,v.item,v.offset,w,(locate_light ht e).1,c,bound,one⟩)

end Incremental.Cursor.Weight
