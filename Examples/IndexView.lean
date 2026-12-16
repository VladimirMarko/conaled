import Applications.Resources.IndexView

/-! Sharp separation tests for each edit alphabet and the two short tails. -/

namespace Examples.IndexView
open Resources.SignedHit Incremental.Future
private def x : Input 3 := ⟨#v[-1000,-8,2],0⟩
private def y : Input 3 := ⟨#v[0,0,2],0⟩

private theorem hidden :
    answers ask (stopAt 0 0) x = answers ask (stopAt 0 0) y := by
  rw [request_iff (by decide)]
  refine Prod.ext rfl ?_
  change proper 0 x = proper 0 y
  funext j
  match j with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  | ⟨_+3,h⟩ => omega

private theorem short (es : List (Edit 3)) (h : es.length ≤ 1) :
    answers change (stopAt 0 0) x es = answers change (stopAt 0 0) y es := by
  match es with
  | [] => exact congrFun hidden []
  | [.threshold t] => exact congrFun hidden [t]
  | [.set j v] => rfl
  | _::_::_ => simp at h

private theorem sharp :
    answers change (stopAt 0 0) x [.set 1 1000,.threshold 1] = 3 ∧
    answers change (stopAt 0 0) y [.set 1 1000,.threshold 1] = 2 := by decide +kernel

private theorem hidden_last (p q u v : ℤ) (hp : p ≤ 0) (hq : q ≤ 0) (t : ℤ) :
    answers change (stopAt 0 0) (⟨#v[p,u],t⟩ : Input 2) =
      answers change (stopAt 0 0) (⟨#v[q,v],t⟩ : Input 2) := by
  rw [index_edits (by decide)]
  refine Prod.ext ?_ (by rfl)
  change view 0 _ = view 0 _
  funext j
  have e : j = 0 := by ext; simp
  rw [e]
  change (0,max 0 p) = ((0 : ℤ),max 0 q)
  simp [max_eq_left hp,max_eq_left hq]

private theorem empty (z w : Input 3) :
    answers change (stopAt 3 7) z = answers change (stopAt 3 7) w := by
  rw [trimmed (by decide)]
  have e (q : Input 3) : tail 3 q = [] := List.drop_eq_nil_of_le (by simp)
  simp [mode,e]

private theorem singleton (v w : ℤ) :
    answers change (stopAt 0 0) (⟨#v[v],1⟩ : Input 1) =
      answers change (stopAt 0 0) (⟨#v[w],9⟩ : Input 1) := by
  rw [trimmed (by decide)]
  exact ⟨rfl,rfl⟩

private theorem tie :
    stopAt 0 0 (⟨#v[4,0,-3],4⟩ : Input 3) = 1 ∧
      stopAt 0 0 (⟨#v[4,0,-3],5⟩ : Input 3) = 3 := by decide +kernel

private theorem next_request :
    let z : Input 2 := ⟨#v[3,1],0⟩
    let w : Input 2 := ⟨#v[2,1],0⟩
    stopAt 0 0 z = stopAt 0 0 w ∧
      answers ask (stopAt 0 0) z [3] ≠ answers ask (stopAt 0 0) w [3] := by decide +kernel

private theorem threshold_control :
    let z : Input 2 := ⟨#v[0,1],3⟩
    let w : Input 2 := ⟨#v[0,1],4⟩
    answers ask (stopAt 0 0) z = answers ask (stopAt 0 0) w ∧
      answers change (stopAt 0 0) z [.set 0 3] ≠ answers change (stopAt 0 0) w [.set 0 3] := by
  refine ⟨one_enough (by decide) ?_,by decide +kernel⟩
  intro ts h
  match ts with
  | [] => rfl
  | [_] => rfl
  | _::_::_ => simp at h

private theorem requests {n i : Nat} (hi : i ≤ n) (u v : Input n)
    (h : ProbeTwo i 0 u v) (ts : List ℤ) :
    answers ask (stopAt i 0) u ts = answers ask (stopAt i 0) v ts := by
  apply congrFun
  apply one_enough hi
  intro xs l
  match xs with
  | [] => exact congrFun (two_enough hi h) []
  | [t] => exact congrFun (two_enough hi h) [.threshold t]
  | _::_::_ => simp at l

end Examples.IndexView
