import Applications.Search.PositiveTrie.Overlay

/-! Count occupied old nodes read and changed nodes staged while
materializing an overlay. The zero-write branch keeps the old link. -/
namespace Search.PositiveTrie.SparseMap

universe u
variable {α : Type u}

structure Staged (α : Type u) where
  tree : SparseMap α
  reads : Nat
  writes : Nat

def stage (d : Option α) : SparseMap α → SparseMap α → Staged α
  | t, .nil => ⟨t,0,0⟩
  | .nil, .node b x y =>
    if d.isSome then ⟨.nil,0,0⟩
    else ⟨.node b x y,0,(BinaryTree.node b x y).numNodes⟩
  | t@(.node a l r), .node b x y =>
    let m := stage d l x
    let n := stage d r y
    let reads := 1 + m.reads + n.reads
    if m.writes = 0 ∧ n.writes = 0 ∧ (a.isSome ∨ b.isNone) then
      ⟨t,reads,0⟩
    else
      ⟨.node (a <|> b) m.tree n.tree,reads,1 + m.writes + n.writes⟩

theorem stage_spec (d : Option α) (t b : SparseMap α) :
    let s := stage d t b
    s.tree = overlay d t b ∧ (s.writes = 0 → s.tree = t) ∧
      s.reads ≤ b.numNodes ∧ s.writes ≤ b.numNodes := by
  induction b generalizing t with
  | nil => simp [stage,overlay]
  | node b x y ihx ihy =>
    cases t with
    | nil => cases d <;> simp [stage,overlay,BinaryTree.numNodes]
    | node a l r =>
      obtain ⟨el,zl,rl,wl⟩ := ihx l
      obtain ⟨er,zr,rr,wr⟩ := ihy r
      simp only [stage,overlay,BinaryTree.numNodes]
      split <;> dsimp only
      · rename_i h
        have ez : (a <|> b) = a := by
          have ok := h.2.2
          cases a <;> cases b <;> simp at ok ⊢
        rw [ez,← el,← er,zl h.1,zr h.2.1]
        exact ⟨rfl,fun _ => rfl,by omega,Nat.zero_le _⟩
      · rw [el,er]
        exact ⟨rfl,by omega,by omega,by omega⟩

end Search.PositiveTrie.SparseMap
