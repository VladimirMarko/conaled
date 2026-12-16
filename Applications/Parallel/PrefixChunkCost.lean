import Applications.Parallel.PrefixChunks

/-! Charge source-level calls and links. The pool witnesses a bounded
representation with sharing across all rows, including dead gates. -/
namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight
variable {M : Type} {width : Nat → Nat} {t : Table M}

structure Fits (width : Nat → Nat) (k : Nat) (r : Rope) : Prop where
  balance : Balanced (layout width) r
  count : r.info.count ≤ 2^k

structure Budget (width : Nat → Nat) (k : Nat) (z : Result Nat Unit) : Prop where
  fits : Fits width (k+1) z.tree
  calls : z.calls ≤ 1+3*k
  copies : z.copies ≤ 3*z.calls

theorem fetch_fits {rows : Rows} {k : Nat}
    (h : ∀ (i : Nat) (x : Result Nat Unit), rows[i]? = some x → Fits width k x.tree)
    (p : Port n) : Fits width k (fetch width rows p) := by
  cases p with
  | one => exact ⟨.empty,Nat.zero_le _⟩
  | input i =>
    simp only [fetch]
    split
    · exact ⟨.empty,Nat.zero_le _⟩
    · exact ⟨.single _, Nat.one_le_two_pow⟩
  | gate i =>
    simp only [fetch]
    cases e : rows[i.val]? with
    | none => exact ⟨.empty,Nat.zero_le _⟩
    | some x => exact h _ _ e

theorem join_budget {a b : Rope} {k : Nat} (ha : Fits width k a) (hb : Fits width k b) :
    Budget width k (Weight.join a b) := by
  have ok := join_spec ha.balance hb.balance
  have le : max a.info.count b.info.count ≤ 2^k := max_le ha.count hb.count
  have r := (rank_le _).trans (Nat.mul_le_mul_left 3 (Nat.clog_le_of_le_pow le))
  refine ⟨⟨ok.balanced,?_⟩,?_,ok.copies⟩
  · rw [ok.count ha.balance hb.balance,pow_succ]
    omega
  · have := ok.calls
    omega

theorem row_budget (width : Nat → Nat) (t : Table M) (k : Nat) :
    Budget width k (step width t (build width t k) k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have allRows : ∀ (i : Nat) (x : Result Nat Unit), (build width t k)[i]? = some x →
        Fits width k x.tree := by
      intro i x e
      have lt : i < k := by
        by_contra hi
        rw [Array.getElem?_eq_none (by rw [size_build];omega)] at e
        contradiction
      rw [row _ _ lt] at e
      cases e
      have ok := (ih i lt).fits
      exact ⟨ok.balance,ok.count.trans (Nat.pow_le_pow_right (by decide) lt)⟩
    unfold step
    cases t[k]? with
    | none => exact ⟨⟨.empty,Nat.zero_le _⟩,Nat.zero_le _,Nat.zero_le _⟩
    | some r => exact join_budget (fetch_fits allRows r.left) (fetch_fits allRows r.right)

end Applications.Parallel.PrefixDAG.Chunks

namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight

/-- Leaf descriptors are immediate. Each distinct internal node can be
described by one row with two child references in the same pool. -/
inductive Held (pool : List Rope) : Rope → Prop where
  | empty : Held pool .empty
  | leaf (x n e) : Held pool (.leaf x n e)
  | node {s a b} : Tree.node s a b ∈ pool → Held pool a → Held pool b →
      Held pool (.node s a b)

variable {a b c d : Rope} {p r : List Rope} {rev : Bool}

theorem Held.mono (h : Held p a) (inc : p ⊆ r) : Held r a := by
  induction h with
  | empty => exact .empty
  | leaf => exact .leaf _ _ _
  | node m _ _ l k => exact .node (inc m) l k

theorem Held.children (h : Held p a) (e : fork rev a = some (b,c)) :
    Held p b ∧ Held p c := by
  cases h with
  | empty | leaf => contradiction
  | node _ l k =>
    cases rev <;> cases e
    · exact ⟨l,k⟩
    · exact ⟨k,l⟩

def Adds (p : List Rope) (a : Rope) (k : Nat) :=
  ∃ r, p ⊆ r ∧ r.length = p.length + k ∧ Held r a

theorem Held.pair (rev : Bool) (l : Held p a) (r : Held p b) :
    Adds p (link rev a b) 1 := by
  refine ⟨link rev a b :: p,List.subset_cons_of_subset _ (by exact fun _ e => e),rfl,?_⟩
  cases rev
  · exact .node (by simp [link,Tree.cat]) (l.mono (by simp)) (r.mono (by simp))
  · exact .node (by simp [link,Tree.cat]) (r.mono (by simp)) (l.mono (by simp))

theorem repair_adds (rev : Bool) (l : Held p a) (r : Held p b) :
    Adds p (repair rev a b).1 (repair rev a b).2 := by
  unfold repair
  split
  · exact l.pair rev r
  split
  · exact l.pair rev r
  next c d e =>
    obtain ⟨hc,hd⟩ := r.children e
    split
    · obtain ⟨u,hu,one,h⟩ := l.pair rev hc
      obtain ⟨v,hv,two,z⟩ := h.pair rev (hd.mono hu)
      exact ⟨v,fun _ e => hv (hu e),by omega,z⟩
    split
    · exact l.pair rev r
    next x y f =>
      obtain ⟨hx,hy⟩ := hc.children f
      obtain ⟨u,hu,one,h⟩ := l.pair rev hx
      obtain ⟨v,hv,two,j⟩ := (hy.mono hu).pair rev (hd.mono hu)
      obtain ⟨w,hw,three,z⟩ := (h.mono hv).pair rev j
      exact ⟨w,fun _ e => hw (hv (hu e)),by omega,z⟩

theorem descend_adds (rev : Bool) (n : Nat) (l : Held p a) (r : Held p b) :
    Adds p (descend rev b n a).tree (descend rev b n a).copies := by
  induction n generalizing a with
  | zero => exact l.pair rev r
  | succ n ih =>
    simp only [descend]
    split
    · exact l.pair rev r
    split
    · exact l.pair rev r
    next x y e =>
      obtain ⟨hx,hy⟩ := l.children e
      obtain ⟨u,hu,one,h⟩ := ih hy
      obtain ⟨v,hv,two,z⟩ := repair_adds rev (hx.mono hu) h
      exact ⟨v,fun _ m => hv (hu m),by dsimp;omega,z⟩

theorem join_adds (l : Held p a) (r : Held p b) :
    Adds p (Weight.join a b).tree (Weight.join a b).copies := by
  unfold Weight.join
  split
  · exact ⟨p,fun _ e => e,rfl,r⟩
  split
  · exact ⟨p,fun _ e => e,rfl,l⟩
  split
  · exact l.pair false r
  split
  · exact descend_adds false _ l r
  · exact descend_adds true _ r l

variable {M : Type} (width : Nat → Nat) (t : Table M)

def Contains (p : List Rope) (rows : Rows) : Prop :=
  ∀ (i : Nat) (x : Result Nat Unit), rows[i]? = some x → Held p x.tree

theorem fetch_held {rows : Rows} (h : Contains p rows) (port : Port n) :
    Held p (fetch width rows port) := by
  cases port with
  | one => exact .empty
  | input i =>
    simp only [fetch]
    split
    · exact .empty
    · exact .leaf _ _ _
  | gate i =>
    simp only [fetch]
    cases e : rows[i.val]? with
    | none => exact .empty
    | some x => exact h _ _ e

theorem step_adds {rows : Rows} (h : Contains p rows) (i : Nat) :
    Adds p (step width t rows i).tree (step width t rows i).copies := by
  unfold step
  cases t[i]? with
  | none => exact ⟨p,fun _ e => e,rfl,.empty⟩
  | some z => exact join_adds (fetch_held width h z.left) (fetch_held width h z.right)

def charge : Nat → Nat
  | 0 => 0
  | k+1 => charge k + (step width t (build width t k) k).copies

theorem shared (n : Nat) :
    ∃ pool, Contains pool (build width t n) ∧ pool.length = charge width t n ∧
      pool.length ≤ n * (3 + 9*n) := by
  induction n with
  | zero => exact ⟨[],by simp [Contains,build],rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨u,ok,e,le⟩ := ih
    obtain ⟨v,inc,len,h⟩ := step_adds width t ok n
    refine ⟨v,?_,by rw [charge,len,e],?_⟩
    · intro i x hx
      rw [build,Array.getElem?_push] at hx
      split at hx
      · cases hx; exact h
      · exact (ok i x hx).mono inc
    · have cap := row_budget width t n
      have := cap.calls
      have := cap.copies
      rw [Nat.succ_mul]
      have := Nat.mul_le_mul_left n (show 3 + 9*n ≤ 3 + 9*(n+1) by omega)
      omega

end Applications.Parallel.PrefixDAG.Chunks
