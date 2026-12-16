import Applications.Resources.SignedProfile

/-! Shortest distinguishing continuations in the two alphabets. -/
namespace Examples.SignedProfile
open Resources.SignedHit Incremental.Future
variable {n i : Nat} {a : ℤ} {x y : Input n}

private def left : Input 2 := ⟨#v[-1000,999],0⟩
private def right : Input 2 := ⟨#v[0,-1],0⟩

private theorem hidden :
    answers ask (meaning 0 0) left = answers ask (meaning 0 0) right := by
  rw [threshold_iff (by decide)]
  refine Prod.ext (by rfl) ?_
  change profile 0 left = profile 0 right
  funext j
  match j with
  | 0 | 1 => rfl
  | k+2 =>
    simp only [profile,show ¬ k+2 < 2-0 by omega,ite_false]
    rfl

private theorem short (es : List (Edit 2)) (h : es.length ≤ 1) :
    answers change (meaning 0 0) left es = answers change (meaning 0 0) right es := by
  match es with
  | [] => exact congrFun hidden []
  | [.threshold t] => exact congrFun hidden [t]
  | [.set j v] => rfl
  | _::_::_ => simp at h

private theorem sharp :
    answers change (meaning 0 0) left [.set 0 0,.threshold 1000] = (2,999) ∧
    answers change (meaning 0 0) right [.set 0 0,.threshold 1000] = (2,-1) := by decide +kernel

private theorem endpoint (x y : Input n) (a : ℤ) :
    answers change (meaning n a) x = answers change (meaning n a) y := by
  rw [edits_iff le_rfl]
  simp [editKey,tail,mode,List.drop_eq_nil_of_le]

private theorem last (t u : ℤ) (p : a < t) (q : a < u) :
    answers change (meaning 1 a) (⟨#v[1,-7],t⟩ : Input 2) =
      answers change (meaning 1 a) ⟨#v[2,-7],u⟩ := by
  rw [edits_iff (by decide)]
  refine Prod.ext (by rfl) ?_
  change mode 1 (t-a) = mode 1 (u-a)
  simp [mode,show ¬t-a ≤ 0 by omega,show ¬u-a ≤ 0 by omega]

private theorem tie :
    meaning 0 0 (⟨#v[2,0,-8],2⟩ : Input 3) = (1,2) ∧
    meaning 0 0 (⟨#v[2,0,-8],3⟩ : Input 3) = (3,-6) := by decide +kernel

private theorem current :
    let x : Input 2 := ⟨#v[0,5],1⟩
    let y : Input 2 := ⟨#v[0,5],2⟩
    answers ask (meaning 0 0) x = answers ask (meaning 0 0) y ∧
      meaning 0 0 (touch x 0 1) = (1,1) ∧ meaning 0 0 (touch y 0 1) = (2,6) := by
  refine ⟨(threshold_iff (by decide) ..).mpr ?_,by decide +kernel⟩
  exact Prod.ext (by rfl) (by rfl)

private theorem threshold_needed :
    let x : Input 1 := ⟨#v[0],0⟩
    let y : Input 1 := ⟨#v[-1],0⟩
    meaning 0 0 x = meaning 0 0 y ∧
      meaning 0 0 (ask x 1) ≠ meaning 0 0 (ask y 1) := by decide +kernel

private theorem short_complete (hi : i ≤ n) (h : SameTwo i a x y) :
    answers change (meaning i a) x = answers change (meaning i a) y ∧
    answers ask (meaning i a) x = answers ask (meaning i a) y := by
  refine ⟨two_suffice hi h,one_request hi ?_⟩
  rintro (_|⟨t,_|⟨u,us⟩⟩) b
  · exact h [] (by simp)
  · exact h [.threshold t] (by simp)
  · simp at b

open Incremental

private theorem separate {r : Stateful.Ops (changes 2) (replacement (Nat × ℤ))}
    {v : Input 2 → r.State → Prop} (law : Stateful.Laws (meaning 0 0) r v)
    {s : r.State} (hx : v left s) (hy : v right s) : False := by
  have h := retained_edits (by decide) law hx hy
  have t : tail 0 left = tail 0 right := congrArg Prod.fst h
  exact absurd t (by decide +kernel)

private theorem separate_request {r : Stateful.Ops (requests 1) (replacement (Nat × ℤ))}
    {v : Input 1 → r.State → Prop} (law : Stateful.Laws (meaning 0 0) r v)
    {s : r.State} (hx : v ⟨#v[0],0⟩ s) (hy : v ⟨#v[-1],0⟩ s) : False := by
  have h := retained_threshold (by decide) law hx hy
  have t := congrFun (congrArg Prod.snd h) 1
  exact absurd t (by decide +kernel)

end Examples.SignedProfile
