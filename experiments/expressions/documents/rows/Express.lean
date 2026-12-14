import Rows

namespace DocumentEdit
open Field

def Ordered (p : Plan) : Prop := p.1.1 = heading ∨ p.2.1 = body

theorem Ordered.thenDo {p q : Plan} (hp : Ordered p) (hq : Ordered q) :
    Ordered (thenDo p q) := by
  obtain ⟨⟨i,u⟩,⟨j,v⟩⟩ := q
  cases i <;> cases j <;> simp [Ordered,DocumentEdit.thenDo,both,insert,read] at hq ⊢
  · cases p.1.1 <;> simp
  · exact hp
  · cases p.2.1 <;> simp

theorem ordered (e : Edit) : Ordered (plan e) := by
  induction e with
  | skip => exact .inl rfl
  | add i _ => cases i <;> exact .inl rfl
  | copy i => cases i
              · exact .inl rfl
              · exact .inr rfl
  | seq p q ih jh => rw [plan_seq]; exact ih.thenDo jh
  | «scoped» _ _ => exact .inl rfl

def appendAll (i : Field) : Word → Edit
  | [] => .skip
  | b :: w => .seq (.add i b) (appendAll i w)

theorem append_heading (w : Word) :
    plan (appendAll heading w) = ((heading,w),(body,[])) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [appendAll,plan_seq,ih]; rfl

theorem append_body (w : Word) :
    plan (appendAll body w) = ((heading,[]),(body,w)) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [appendAll,plan_seq,ih]; rfl

private def seed : Field → Field → Edit
  | heading, heading => .copy heading
  | body, body => .copy body
  | _, _ => .skip

def realize (p : Plan) (_ : Ordered p) : Edit :=
  .seq (seed p.1.1 p.2.1) (.seq (appendAll heading p.1.2) (appendAll body p.2.2))

theorem plan_realize (p : Plan) (h : Ordered p) : plan (realize p h) = p := by
  rw [realize,plan_seq,plan_seq,append_heading,append_body]
  obtain ⟨⟨i,u⟩,⟨j,v⟩⟩ := p
  cases i <;> cases j <;> simp [Ordered,seed,plan,thenDo,insert,both,read,act,copy,start] at h ⊢

theorem representable (p : Plan) : (∃ e, plan e = p) ↔ Ordered p := by
  constructor
  · rintro ⟨e,rfl⟩
    exact ordered e
  · exact fun h => ⟨_,plan_realize p h⟩

theorem all_inputs (p : Plan) : (∃ e, run e = decode p) ↔ Ordered p := by
  rw [← representable]
  apply exists_congr
  intro e
  rw [← show decode (plan e) = run e from funext (correct e)]
  exact ⟨fun h => (sample_iff _ _).mp (congrFun h _),congrArg decode⟩

end DocumentEdit
