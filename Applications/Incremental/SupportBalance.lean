import Applications.Incremental.SupportJoin
import Applications.Incremental.WeightBuild

/-! Cut by row counts while retaining byte positions for queries.
Only the proof needs the scalar tree witnessing the balance of a
retained index. A freshly inserted fragment uses a scalar build. -/
namespace Incremental.Postings.Support.Overlay
open Cursor.Weight
variable {A K : Type} (u : KeyMerge K) (m : Format A K)

def unitRows : Cursor.Layout A Unit := ⟨fun _ => 1,fun _ => []⟩

def Exact (t : Tree K) (xs : List A) : Prop :=
  ∃ a : Cursor.Tree A Unit, Balanced unitRows a ∧ a.items = xs ∧ image u m a = t

/-- Erasure keeps the classified row, which need not determine the
original text. The scalar layout gives every row weight one. -/
def erase : Tree K → Cursor.Tree (Nat × Option K) Unit
  | .empty => .empty
  | .leaf w e => .single unitRows (w,e)
  | .branch c l r => .node ⟨c.count,c.count,0⟩ (erase l) (erase r)

theorem erase_count (t : Tree K) : (erase t).info.count = (info t).count := by
  cases t <;> rfl

theorem erase_cat (a b : Cursor.Tree A Unit) :
    erase (image u m (a.cat b)) =
      (erase (image u m a)).cat (erase (image u m b)) := by
  have e (t : Tree K) : (erase t).info = ⟨(info t).count,(info t).count,0⟩ := by
    cases t <;> rfl
  conv => rhs; unfold Cursor.Tree.cat; rw [e,e,count,count]
  rfl

variable {u m} {t s : Tree K} {xs ys : List A}

theorem Exact.erasure (h : Exact u m t xs) :
    Balanced unitRows (erase t) ∧
    (erase t).items = xs.map (fun x => (m.width x,m.key x)) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  induction ha with
  | empty => exact ⟨.empty,rfl⟩
  | single x => exact ⟨.single _,rfl⟩
  | cat hl hr c il ir =>
    rw [erase_cat]
    refine ⟨.cat il.1 ir.1 (by rwa [erase_count,erase_count,count,count]),?_⟩
    rw [Cursor.Tree.items_cat,il.2,ir.2,Cursor.Tree.items_cat,List.map_append]

theorem Exact.height_le (h : Exact u m t xs) :
    (erase t).height ≤ 3 * Nat.clog 2 xs.length + 1 := by
  have a := h.erasure
  apply a.1.height_le.trans
  rw [a.1.valid.correct.count,a.2,List.length_map]
  exact Nat.add_le_add_right (rank_le _) _

theorem Exact.join (h : Exact u m t xs) (g : Exact u m s ys) :
    Exact u m (Overlay.join u t s).tree (xs ++ ys) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl,rfl⟩ := g
  have j := join_spec ha hb
  exact ⟨_,j.balanced,j.rows,(image_join u m a b).1.symm⟩

/-- Transfer the scalar bounds for one join. Key comparisons at
each branch are additional. -/
theorem Exact.join_budget (h : Exact u m t xs) (g : Exact u m s ys) :
    let z := (Overlay.join u t s).work
    z.branches ≤ 3*z.calls ∧
      z.calls + rank (min xs.length ys.length) ≤ 1 + rank (max xs.length ys.length) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl,rfl⟩ := g
  have j := join_spec ha hb
  obtain ⟨_,calls,copies⟩ := image_join u m a b
  dsimp only
  rw [calls,copies,← ha.valid.correct.count,← hb.valid.correct.count]
  exact ⟨j.copies,j.calls⟩

theorem Exact.count_eq (h : Exact u m t xs) : (info t).count = xs.length := by
  rw [← erase_count,h.erasure.1.valid.correct.count,h.erasure.2,List.length_map]

theorem Exact.empty : Exact u m .empty [] := ⟨.empty,.empty,rfl,rfl⟩

theorem Exact.build (u : KeyMerge K) (m : Format A K) (xs : List A) :
    Exact u m (paint u m (Cursor.Weight.build unitRows xs)).tree xs :=
  ⟨_,(build_spec unitRows xs).1,(build_spec unitRows xs).2.1,rfl⟩

/-- For the proof only, choose a tree using the original list merge.
Search observes membership but follows the order of children. -/
private theorem companion [DecidableEq K] (h : Exact u m t xs) :
    ∃ b, Valid m b xs ∧ (info t).width = (info b).width ∧
      (∀ x, x ∈ (info t).keys ↔ x ∈ (info b).keys) ∧
      ∀ v k n, seek v k n t = seek v k n b := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  induction ha with
  | empty => exact ⟨_,.empty,rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  | single x => exact ⟨_,.leaf x,rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  | @cat l r hl hr c il ir =>
    obtain ⟨p,hp,wp,mp,sp⟩ := il
    obtain ⟨q,hq,wq,mq,sq⟩ := ir
    let b := (u.run (info (image u m l)).keys (info (image u m r)).keys).1
    have mem (x : K) : x ∈ b ↔ x ∈ (merge (info p) (info q)).keys := by
      simp only [b,u.mem,mp,mq,merge,List.mem_append,List.mem_filter,decide_eq_true_eq]
      grind
    refine ⟨_,.branch hp hq,congrArg₂ Nat.add wp wq,mem,?_⟩
    intro v k n
    have any : b.any v = (merge (info p) (info q)).keys.any v := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,mem]
    change seek v k n (.branch ⟨_,(info (image u m l)).width + (info (image u m r)).width,b⟩
      (image u m l) (image u m r)) = _
    simp only [seek,wp,wq,any,sp,sq]
    rfl

theorem Exact.seek_eq [DecidableEq K] (h : Exact u m t xs) (v : K → Bool) (k n : Nat) :
    seek v k n t = scan k v m n xs := by
  obtain ⟨_,g,_,_,e⟩ := companion h
  exact (e v k n).trans (g.seek_eq v k n)

variable (u)

/-- Take or drop the first i rows, using a join only when a sibling
also belongs to the retained side. -/
def crop (prefixRows : Bool) (i : Nat) : Tree K → Built K
  | .empty => ⟨.empty,{visits := 1}⟩
  | .leaf w e =>
    ⟨if (decide (0 < i)) == prefixRows then .leaf w e else .empty,{visits := 1}⟩
  | .branch c l r =>
    let t := Tree.branch c l r
    if i = 0 then ⟨if prefixRows then .empty else t,{visits := 1}⟩
    else if c.count ≤ i then ⟨if prefixRows then t else .empty,{visits := 1}⟩
    else if i = (info l).count then ⟨if prefixRows then l else r,{visits := 1}⟩
    else if i < (info l).count then
      let x := crop prefixRows i l
      if prefixRows then x.charge {visits := 1}
      else (join u x.tree r).charge {x.work with visits := x.work.visits + 1}
    else
      let x := crop prefixRows (i - (info l).count) r
      if prefixRows then (join u l x.tree).charge {x.work with visits := x.work.visits + 1}
      else x.charge {visits := 1}

variable {u}

theorem Exact.crop (h : Exact u m t xs) (p : Bool) (i : Nat) :
    Exact u m (Overlay.crop u p i t).tree (if p then xs.take i else xs.drop i) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  induction ha generalizing i with
  | empty =>
    simpa [image,paint,wrap,Cursor.Tree.items,Overlay.crop] using (Exact.empty (m := m) (u := u))
  | single x =>
    have e : Exact u m (leaf m x) [x] := ⟨_,.single x,rfl,rfl⟩
    cases i <;> cases p <;> simp [image,paint,leaf,Cursor.Tree.items,Cursor.Tree.single,
      Overlay.crop] <;> first | exact e | exact Exact.empty
  | @cat l r hl hr c il ir =>
    have a : Exact u m (image u m l) l.items := ⟨_,hl,rfl,rfl⟩
    have b : Exact u m (image u m r) r.items := ⟨_,hr,rfl,rfl⟩
    have full : Exact u m (image u m (l.cat r)) (l.items ++ r.items) := ⟨_,hl.cat hr c,rfl,rfl⟩
    rw [Cursor.Tree.items_cat]
    rw [image_cat] at full ⊢
    simp only [cat,node,wrap,Overlay.crop,a.count_eq,b.count_eq] at full ⊢
    split
    · subst i
      cases p <;> simp only [List.take_zero,List.drop_zero,ite_false,ite_true,Bool.false_eq_true]
      · exact full
      · exact Exact.empty
    split
    · rename_i big
      rw [← List.length_append] at big
      cases p <;> simp only [ite_false,ite_true,Bool.false_eq_true,List.take_of_length_le big,
        List.drop_eq_nil_of_le big]
      · exact Exact.empty
      · exact full
    split
    · subst i
      cases p <;> simp only [ite_false,ite_true,Bool.false_eq_true,List.take_left,List.drop_left]
      · exact b
      · exact a
    split
    · rename_i lt
      cases p <;> simp only [ite_false,ite_true,Bool.false_eq_true,Built.charge] at *
      · rw [List.drop_append_of_le_length lt.le]
        exact (il _).join b
      · rw [List.take_append_of_le_length lt.le]
        exact il _
    · rename_i ge
      cases p <;> simp only [ite_false,ite_true,Bool.false_eq_true,Built.charge] at *
      · rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_lt ge),List.nil_append]
        exact ir _
      · rw [List.take_append,List.take_of_length_le (Nat.le_of_not_lt ge)]
        exact a.join (ir _)

def splice (u : KeyMerge K) (m : Format A K) (old : Tree K) (before after : Nat) (us : List A) :=
  let a := crop u true before old
  let b := crop u false ((info old).count-after) old
  let f := paint u m (Cursor.Weight.build unitRows us)
  let t := join u f.tree b.tree
  (join u a.tree t.tree).charge (((a.work.add b.work).add f.work).add t.work)

theorem Exact.splice {zs : List A} (h : Exact u m t (xs ++ (ys ++ zs))) (us : List A) :
    Exact u m (Overlay.splice u m t xs.length zs.length us).tree (xs ++ (us ++ zs)) := by
  have a := h.crop true xs.length
  have b := h.crop false ((info t).count-zs.length)
  simp only [ite_true,List.take_left] at a
  simp only [Overlay.splice,Built.charge,h.count_eq,← List.append_assoc,List.length_append,
    Nat.add_sub_cancel,ite_false,Bool.false_eq_true] at b ⊢
  rw [← List.length_append,List.drop_left,List.length_append] at b
  rw [List.append_assoc]
  exact a.join ((Exact.build u m us).join b)

theorem Exact.sorted [LinearOrder K] (h : Exact .sorted m t xs) :
    (info t).keys.Pairwise (· < ·) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  induction ha with
  | empty => exact .nil
  | single x => change (m.key x).toList.Pairwise _; cases m.key x <;> simp
  | cat _ _ _ il ir => exact KeyMerge.ordered _ _ il ir

end Incremental.Postings.Support.Overlay
