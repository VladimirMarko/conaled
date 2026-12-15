import Price

namespace BitFrame
open Phase SquareKit.Author AuthorText Capability

def nested : user_Term :=
  let lift := fun t => user_outer (user_More Letter) (user_outer Letter t)
  let both := user_More (user_More Letter)
  user_local Letter user_xref
    (user_local (user_More Letter) (user_outer Letter user_yref)
      (user_cat both (user_cat both (lift user_yref) user_u)
        (user_cat both (user_outer (user_More Letter) user_t) (lift user_xref))))

theorem order (x y : Word) : user_direct nested x y = y ++ x := by
  change (y ++ []) ++ ([] ++ x) = _
  rw [List.append_nil,List.nil_append]

theorem malformed (x y : Word) (t : user_Term) :
    scan start (binaryValue Word appendWord (Frames.framed t)
      (token false x) (token true y) ++ [false]) = none := by
  exact observed x y t [false]

example :
    Prod.map (scan start) id
      (binaryRun Word appendWord singleTail (Frames.framed nested)
        (token false [false]) (token true [true]) (pushTail [false])) =
      (some [true,false],pushTail [false]) :=
  executes [false] [true] nested _ _

example : scan start (token false [] ++ token false []) = some [] := rfl
example : scan start (token true [true] ++ token true [true]) = some [true] := rfl
example : scan start (token false [true] ++ token true [true]) = some [] := rfl

/-- Two concrete outputs cannot share an encoding on equal nonempty inputs,
even if only concatenating copies of the very same answer is observed. -/
theorem role_test (x : Word) (h : x ≠ []) : token false x ≠ token true x :=
  distinct (scan start) (token false) (token true) Frames.framed
    (fun a b t => repeated_result (d := scan start) rfl (observed a b t)) x h

theorem unavoidable (k : Nat) :
    ∃ x y, x.length = k ∧ y.length = k ∧
      k ≤ (binaryValue Word appendWord (Frames.framed need) (token false x) (token true y)).length := by
  obtain ⟨x,y,a,b,p⟩ := lower (scan start) (token false) (token true)
    (Frames.framed user_xref) (Frames.framed user_yref)
    (fun u v => Complete.result (observed u v user_xref) rfl)
    (fun u v => Complete.result (observed u v user_yref) rfl) k
  exact ⟨x,y,a,b,p _⟩

#print axioms executes
#print axioms final_run
#print axioms collision
#print axioms lower
#print axioms charges
end BitFrame
