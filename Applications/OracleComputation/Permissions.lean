import Applications.OracleComputation.Realization

/-! Permissions for deterministic producers and consumers of natural numbers.
The transcript is write-only. An oracle is fixed throughout a run. -/
namespace OracleComputation.Plan

variable {o : Nat →. Nat} {p q : Plan} {t u : Log} {v w : Nat}

theorem Runs.seq (h : Runs o p t v) {k : Nat → Plan} (g : Runs o (k v) u w) :
    Runs o (p.thenDo k) (t ++ u) w := by
  induction h with
  | done => exact g
  | ask a _ ih => exact .ask a (ih g)

variable {X : Type}

theorem Runs.compare (h : Runs o p t v) (g : Runs o q u w) (view : Log → Nat → X) :
    Refines o view p q ↔ view t v = view u w := by
  unfold Refines
  simp only [h.observed, g.observed]
  exact ⟨fun f => (f _ rfl).symm, fun e _ hx => e.symm.trans hx⟩

/-- An answer-preserving replacement in any terminating consuming context.
The condition on logs only has to hold after appending that consumer's log. -/
theorem Runs.context (h : Runs o p t v) (g : Runs o q u v)
    {k : Nat → Plan} {s : Log} (c : Runs o (k v) s w) (view : Log → Nat → X) :
    Refines o view (p.thenDo k) (q.thenDo k) ↔ view (t ++ s) w = view (u ++ s) w :=
  (h.seq c).compare (g.seq c) view

/-- Ignore the producer's returned value. Only its completion and visible
transcript matter. Equality can be required in both directions. -/
theorem Runs.erase (h : Runs o p t v) (g : Runs o q u w) (view : Log → Nat → X) :
    Refines o view (p.thenDo fun _ => q) q ↔ view (t ++ u) w = view u w := by
  exact h.context (.done v) (k := fun _ => q) g view

/-- No completion assumption on the ignored computation. This direction
for answers alone is still safe if the computation gets stuck. -/
theorem suppress (o : Nat →. Nat) (p q : Plan) :
    Refines o (fun _ a => a) (p.thenDo fun _ => q) q := by
  intro x
  simp only [answer, result_thenDo, Part.mem_bind_iff]
  rintro ⟨_,_,hx⟩
  exact hx

theorem force_iff (o : Nat →. Nat) (p : Plan) (g : Runs o q u w) :
    Refines o (fun _ a => a) q (p.thenDo fun _ => q) ↔ (result o p).Dom := by
  unfold Refines
  simp only [answer, result_thenDo, Part.mem_bind_iff]
  constructor
  · intro f
    obtain ⟨_,hv,_⟩ := f w ((adequate o q w).mpr ⟨_,g⟩)
    exact hv.choose
  · exact fun h _ hx => ⟨_, Part.get_mem h, hx⟩

/-- Repeat a deterministic producer instead of copying its answer. -/
theorem Runs.repeat_iff (h : Runs o p t v) (k : Nat → Nat → Plan)
    (g : Runs o (k v v) u w) (view : Log → Nat → X) :
    Refines o view (p.thenDo fun x => p.thenDo (k x)) (p.thenDo fun x => k x x) ↔
      view (t ++ (t ++ u)) w = view (t ++ u) w :=
  (h.seq (k := fun x => p.thenDo (k x)) (h.seq g)).compare
    (h.seq (k := fun x => k x x) g) view

theorem Runs.swap_iff (h : Runs o p t v) (g : Runs o q u w) (k : Nat → Nat → Plan)
    {s : Log} {a : Nat} (c : Runs o (k v w) s a) (view : Log → Nat → X) :
    Refines o view (p.thenDo fun x => q.thenDo (k x))
      (q.thenDo fun y => p.thenDo fun x => k x y) ↔
      view (t ++ (u ++ s)) a = view (u ++ (t ++ s)) a :=
  (h.seq (k := fun x => q.thenDo (k x)) (g.seq c)).compare
    (g.seq (k := fun y => p.thenDo fun x => k x y)
      (h.seq (k := fun x => k x w) c)) view

end OracleComputation.Plan
