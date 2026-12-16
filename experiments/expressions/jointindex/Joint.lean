import Examples.NativeBitWordOverlap

namespace SquareKit.DependentPairTheoryTransport.IndexTerm
variable {V W I : Type}

/-- One outer word must work in every observation. -/
def Separated (f : I → V → IndexTerm W) :=
  ∀ (v : V) (t : IndexTerm V), (∀ i, t.act (f i) = f i v) → t.base = v

theorem separated_iff [Nonempty I] (f : I → V → IndexTerm W) :
    Separated f ↔ Function.Injective (fun t : IndexTerm V => fun i => t.act (f i)) := by
  have root (d : Separated f) (v : V) (t : IndexTerm V) (e : ∀ i, t.act (f i) = f i v) :
      t = .var v := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have b := d v t e
    have h := act_depth (f i) t
    rw [e i, b] at h
    cases t <;> simp [depth, base] at *
    exact b
  constructor
  · intro d x
    induction x with
    | var v => exact fun y h => (root d v y (congrFun h.symm)).symm
    | successor x ih | double x ih =>
      intro y h
      cases y with
      | var v => exact root d v _ (congrFun h)
      | successor y | double y =>
        obtain ⟨i⟩ := ‹Nonempty I›
        have e := congrFun h i
        simp [act] at e
        all_goals
          congr 1
          apply ih
          funext j
          simpa [act] using congrFun h j
  · intro inj v t e
    have h : t = .var v := inj (funext e)
    rw [h, base]

end SquareKit.DependentPairTheoryTransport.IndexTerm
