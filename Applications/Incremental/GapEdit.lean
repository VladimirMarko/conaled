import Applications.Incremental.GapSpans
import Applications.Incremental.KeySupport

namespace Incremental.Postings.Gaps
open Cursor Weight

/-- Keep the hits at or after an in-bounds cut, rebased at the cut. -/
def Block.rest (b : Block) (cut : Nat) : Block :=
  if b.lead < cut then
    if ok : cut-b.lead-1 < b.tree.info.width then
      let p := takeSide .suffixRows b.balanced _ ok
      ⟨p.val.item-p.val.offset,p.val.tree,
        p.property.1.balanced (divide b.balanced _ ok).property.1⟩
    else blank 0
  else {b with lead := b.lead-cut}

theorem Block.rest_eq (b : Block) (cut : Nat) (le : cut ≤ b.width) (n : Nat) :
    (b.rest cut).width + cut = b.width ∧
    (b.rest cut).hits (n+cut) = (b.hits n).filter (n+cut ≤ ·) := by
  unfold width at le
  rw [rest]
  split
  · rename_i gt
    split
    · rename_i ok
      have h := boundary b cut gt ok
      have q := (takeSide .suffixRows b.balanced _ ok).property.1
      have d := (divide b.balanced _ ok).property.1
      rw [h.right]
      simp only [width,hits,q.tree,q.item,q.offset,Side.survivor]
      rw [b.size,h.rows,Format.size_append,Format.size,d.right.valid.correct.width,
        ← span_size]
      have pos := h.position
      have inside := h.inside
      simp only [spans,Format.width,id_eq] at *
      exact ⟨by omega,trivial⟩
    · omega
  · rename_i lo
    have same : n+cut+(b.lead-cut) = n+b.lead := by omega
    simp only [hits,width,same]
    refine ⟨by omega,(List.filter_eq_self.mpr ?_).symm⟩
    intro i hi
    have := (bounds spans hi).1
    simp; omega

/-- Keep the hits strictly before an in-bounds cut and attach the
replacement. The final prefix span absorbs its initial silence. -/
def Block.front (b : Block) (cut : Nat) (z : Block) : Block :=
  if b.lead < cut then
    if ok : cut-b.lead-1 < b.tree.info.width then
      let p := takeSide .prefixRows b.balanced _ ok
      let h := p.property.1.balanced (divide b.balanced _ ok).property.1
      let a := join_spec (m := layout) h (.single (p.val.offset+z.lead))
      ⟨b.lead,_,(join_spec a.balanced z.balanced).balanced⟩
    else z
  else {z with lead := cut+z.lead}

theorem Block.front_eq (b z : Block) (cut : Nat) (le : cut ≤ b.width) (n : Nat) :
    (b.front cut z).width = cut + z.width ∧
    (b.front cut z).hits n = (b.hits n).filter (· < n+cut) ++ z.hits (n+cut) := by
  unfold width at le
  rw [front]
  split
  · rename_i gt
    split
    · rename_i ok
      have h := boundary b cut gt ok
      let p := takeSide .prefixRows b.balanced _ ok
      have q := p.property.1
      have a := join_spec (m := layout)
        (q.balanced (divide b.balanced _ ok).property.1) (.single (p.val.offset+z.lead))
      have j := join_spec a.balanced z.balanced
      rw [h.left]
      simp only [width,hits]
      rw [j.balanced.valid.correct.width,← span_size,j.rows,a.rows]
      simp only [Tree.single,Tree.items,q.tree,q.offset,Side.survivor,z.size]
      have pos := h.position
      simp only [Format.size_append,Format.size,starts,sites_append,List.append_assoc]
      simp only [sites,spans,Format.width,id_eq,ite_true,List.cons_append,List.nil_append]
      simp only [spans] at pos
      refine ⟨by omega,?_⟩
      congr 3
      omega
    · omega
  · rename_i lo
    have empty : (b.hits n).filter (· < n+cut) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      have := (bounds spans hi).1
      simp; omega
    rw [empty,List.nil_append]; simp only [width,hits,Nat.add_assoc,and_self]

variable {A K : Type} [DecidableEq K]

/-- Encode the fresh events backwards, taking in the leading silence
of the retained suffix. -/
def encode (m : Format A K) (a : K) (q : Nat) : List A → Nat × List Nat
  | [] => (q,[])
  | x :: xs =>
    let z := encode m a q xs
    if m.key x = some a then (0,(m.payload x + z.1) :: z.2)
    else (m.width x + z.1,z.2)

theorem encode_eq (m : Format A K) (a : K) (q n : Nat) (xs : List A) :
    let z := encode m a q xs
    z.1 + spans.size z.2 = m.size xs + q ∧ starts (n+z.1) z.2 = sites m a n xs := by
  induction xs generalizing n with
  | nil => simp [encode,Format.size,starts,sites]
  | cons x xs ih =>
    obtain ⟨w,r⟩ := ih (n+m.width x)
    simp only [encode,sites,Format.size]
    split
    · simp only [starts_cons,Nat.add_zero,Format.size,Format.width,spans,id_eq]
      simp only [spans] at w
      unfold Format.width at r
      rw [← r,show n+(m.payload x + (encode m a q xs).1 + 1) =
        n+(m.payload x+1)+(encode m a q xs).1 by omega]
      simp; omega
    · exact ⟨by dsimp only; omega,by rw [← Nat.add_assoc]; exact r⟩

def prepend (m : Format A K) (a : K) (us : List A) (b : Block) : Block :=
  let z := encode m a b.lead us
  ⟨z.1,_,(join_spec (build_spec layout z.2).1 b.balanced).balanced⟩

theorem prepend_eq (m : Format A K) (a : K) (us : List A) (b : Block) (n : Nat) :
    (prepend m a us b).width = m.size us + b.width ∧
    (prepend m a us b).hits n = sites m a n us ++ b.hits (n + m.size us) := by
  obtain ⟨w,r⟩ := encode_eq m a b.lead n us
  let z := encode m a b.lead us
  have h := build_spec layout z.2
  have j := join_spec h.1 b.balanced
  rw [Block.width,Block.hits,prepend]
  dsimp only
  rw [j.balanced.valid.correct.width,← span_size,j.rows,h.2.1,Format.size_append,
    starts,sites_append]
  unfold Block.width Block.hits
  rw [b.size,← r]
  change z.1 + (spans.size z.2 + _) = _ ∧ starts (n+z.1) z.2 ++ _ = _ ++ _
  change z.1 + spans.size z.2 = _ at w
  rw [show n+z.1+spans.size z.2 = n+m.size us+b.lead by omega]
  exact ⟨by omega,rfl⟩

def edit (m : Format A K) (a : K) (b : Block) (lo hi : Nat) (us : List A) :=
  b.front lo (prepend m a us (b.rest hi))

theorem edit_eq (m : Format A K) (a : K) (b : Block) (lo hi : Nat) (us : List A)
    (l : lo ≤ b.width) (r : hi ≤ b.width) (n : Nat) :
    let z := edit m a b lo hi us
    z.width = lo + m.size us + (b.width-hi) ∧
    z.hits n = replace (n+lo) (n+hi) (n+lo+m.size us) (sites m a (n+lo) us) (b.hits n) := by
  let t := b.rest hi
  have tail := b.rest_eq hi r n
  have mid := prepend_eq m a us t (n+lo)
  have start := b.front_eq (prepend m a us t) lo l n
  have moved := shift_sites spans () (n+hi) (n+lo+m.size us) (n+hi+t.lead)
    (Nat.le_add_right ..) t.tree.items
  rw [Nat.add_sub_cancel_left] at moved
  change shift _ _ (t.hits (n+hi)) = t.hits _ at moved
  dsimp only [edit]
  rw [start.1,start.2,mid.1,mid.2,replace,← tail.2,moved,List.append_assoc]
  have tail_width := tail.1
  change t.width + hi = _ at tail_width
  exact ⟨by omega,rfl⟩

end Incremental.Postings.Gaps
