import Examples.StyleDirectWork

/-! Group surviving sides for large changes. When replacing exactly
one covering leaf by one or two leaves, use direct joins. -/
namespace StyleRepair.TextEdit.Window.Group
open Incremental.Cursor Weight Local Direct

private theorem grouped_spec {a b : Cut} {z : Job} (r : Ready a b z) (xs : List Line) :
    Replaced measure z.path groupLimit (a.left.rows ++ xs ++ b.right.rows)
      (grouped z.path (build measure xs)) := by
  have g := r.fits.grouped r.light (build_spec measure xs).1
  rwa [(build_spec measure xs).2.1] at g

def always : Method where
  run z xs := grouped z.path (build measure xs)
  limit := groupLimit
  spec := grouped_spec

def choose (z : Job) (xs : List Line) :=
  match xs with
  | [_] | [_,_] => if z.sameLeaf then Direct.direct.run z xs else always.run z xs
  | _ => always.run z xs

theorem singleton {z : Job} {t} (same : z.sameLeaf)
    (one : Weight.Focus measure z.path t) (x : Line) :
    choose z [x] = ⟨plain (Tree.single measure x) z.path,z.path.frames,z.path.frames⟩ := by
  simp only [choose,ite_eq_left same]
  exact (one.singleton x).2

def limit (f n : Nat) := max (2*f) (groupLimit f n)

private theorem fallback {a b : Cut} {z : Job} (r : Ready a b z) (xs : List Line) :
    Replaced measure z.path limit (a.left.rows ++ xs ++ b.right.rows) (always.run z xs) := by
  have h := always.spec r xs
  exact ⟨h.balanced,h.items,h.calls.trans (le_max_right ..),h.copies⟩

def adaptive : Method where
  run := choose
  limit := limit
  spec := by
    intro a b z r xs
    unfold choose
    split
    · rename_i x
      split
      · rename_i same
        obtain ⟨t,h⟩ := r.focus same
        have d := Direct.direct.spec r [x]
        refine ⟨d.balanced,d.items,?_,d.copies⟩
        apply le_trans _ (le_max_left ..)
        change (plug _ (Tree.single measure x)).calls ≤ _
        rw [(h.singleton x).2]
        simp only
        omega
      · exact fallback r _
    · rename_i x y
      split
      · rename_i same
        obtain ⟨t,h⟩ := r.focus same
        have d := Direct.direct.spec r [x,y]
        exact ⟨d.balanced,d.items,(h.extra r.fits (build_spec measure [x,y]).1 rfl).2.trans
          (le_max_left ..),d.copies⟩
      · exact fallback r _
    · exact fallback r _

theorem calls (s : State) (p : Patch) :
    (adaptive.work s p).calls ≤ 4*(rank (rows s)+1) + 4 +
      4 * rank (rows (adaptive.step s p)) := by
  have b := adaptive.bound s p
  have v := b.visits
  have f := b.frames
  have c := b.calls
  change _ ≤ limit _ _ at c
  unfold limit groupLimit at c
  omega

end StyleRepair.TextEdit.Window.Group
