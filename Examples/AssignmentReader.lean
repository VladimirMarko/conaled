import Examples.FiniteAssignment

/-! Successful reads give unique names, exact row dimensions and a source token for each lookup. -/

namespace SquareKit.FiniteTheory

variable {α β : Type}
attribute [local simp] Bind.bind Except.bind Pure.pure Except.pure Functor.map Except.map

private theorem decode_values {xs : List α} {ys : List β} (f : α → Except String β)
    (h : xs.mapM f = .ok ys) : ys.length = xs.length ∧
      ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases a : f x with
    | error => simp [a] at h
    | ok y =>
      cases b : xs.mapM f with
      | error => simp [a,b] at h
      | ok zs =>
        simp [a,b] at h
        subst ys
        refine ⟨by simp [(ih b).1],?_⟩
        intro i z hz
        cases i with
        | zero =>
          simp at hz
          exact ⟨x,rfl,hz ▸ a⟩
        | succ i => exact (ih b).2 i z hz

private theorem vector_width {n : Nat} {xs : Row} {vs : List Nat} (h : vector n xs = .ok vs) :
    vs.length = n := by
  by_cases k : xs.length = n
  · simp [vector,k] at h
    exact (decode_values number h).1.trans k
  · simp [vector,k] at h

def Decoded (σ : Vocabulary) (rs : List Row) (M : Model n) : Prop :=
  ∀ name vs, (name,vs) ∈ M → ∃ es, (name :: es) ∈ rs.take σ.length ∧
    ∀ (i : Nat) (y : Value n), vs[i]? = some y → ∃ token, es[i]? = some token ∧ number token = .ok y.val

private theorem row_cells {n w : Nat} {es : Row} {vs : List Nat} {us : List (Value n)}
    (v : vector w es = .ok vs) (t : vs.mapM (value n) = .ok us) :
    ∀ (i : Nat) (y : Value n), us[i]? = some y →
      ∃ token, es[i]? = some token ∧ number token = .ok y.val := by
  intro i y hy
  obtain ⟨k,hk,ok⟩ := (decode_values _ t).2 i y hy
  have good : es.length = w := by
    by_contra bad
    simp [vector,bad] at v
  simp [vector,good] at v
  obtain ⟨token,atPos,parsed⟩ := (decode_values _ v).2 i k hk
  refine ⟨token,atPos,?_⟩
  unfold value at ok
  split at ok
  · cases ok; exact parsed
  contradiction

theorem read_complete {n : Nat} {σ : Vocabulary} {rs rest : List Row} {M : Model n}
    (h : readModel n σ rs = .ok (M,rest)) : Complete σ M ∧ Decoded σ rs M := by
  induction σ generalizing rs M with
  | nil =>
    simp [readModel] at h
    simp [Complete,Decoded,h.1]
  | cons a σ ih =>
    match rs with
    | [] | [] :: _ => simp [readModel] at h
    | (name :: es) :: rs =>
      by_cases e : name = a.name
      · subst name
        simp [readModel] at h
        split at h
        · contradiction
        next vs v =>
          split at h
          · contradiction
          next us t =>
            split at h
            · contradiction
            next result u =>
              obtain ⟨m,r⟩ := result
              simp at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨tail,raw⟩ := ih u
              constructor
              · simp only [Complete,List.map_cons] at tail ⊢
                rw [tail,(decode_values _ t).1,vector_width v]
              intro name row mem
              rcases List.mem_cons.mp mem with eq | prev
              · cases eq
                exact ⟨es,by simp,row_cells v t⟩
              · obtain ⟨es',old,r⟩ := raw name row prev
                exact ⟨es',by simp [old],r⟩
      · simp [readModel,e] at h

theorem read_unique {ops σ : Vocabulary} {rs rest : List Row} (u : UniqueNames ops)
    (h : readOps ops rs = .ok (σ,rest)) : UniqueNames σ := by
  induction ops,rs using readOps.induct with
  | case2 ops rows stop =>
    rw [readOps.eq_2 _ _ stop] at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj h)
    simpa [UniqueNames] using u
  | case1 ops name arity rest ih =>
    by_cases k : ∃ a ∈ ops, a.name = name
    · cases c : SquareKit.NamedChoices.checkName 2 name <;> simp [readOps,c,k] at h
    have fresh : name ∉ ops.map Symbol.name := fun e => k (List.mem_map.mp e)
    have step (a : Arity) : UniqueNames (⟨name,a⟩::ops) := List.nodup_cons.mpr ⟨fresh,u⟩
    cases c : SquareKit.NamedChoices.checkName 2 name with
    | error => simp [readOps,c] at h
    | ok x =>
      simp [readOps,c,k] at h
      split at h <;> first | exact ih _ (step _) h | contradiction

open FirstOrderCompiler

theorem read_cell {n : Nat} {σ : Vocabulary} {rs rest : List Row} {M : Model n}
    (u : UniqueNames σ) (h : readModel n σ rs = .ok (M,rest))
    (a : Symbol) (ha : a ∈ σ) (x : Val (Value n) a.arity.input) :
    ∃ es token, (a.name :: es) ∈ rs.take σ.length ∧
      es[column (n := n) a.arity x]? = some token ∧
      number token = .ok (applyTable M a x).val := by
  obtain ⟨k,d⟩ := read_complete h
  have e := Assignment.encode_read u M k
  have mem : (a.name,Assignment.pack a.arity (applyTable M a)) ∈ M := by
    have z : (a.name,Assignment.pack a.arity (applyTable M a)) ∈
        Assignment.encode (Assignment.readBack M : Assignment σ n) :=
      List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,rfl⟩
    rwa [e] at z
  obtain ⟨es,hes,all⟩ := d _ _ mem
  obtain ⟨tok,pos,y⟩ := all _ _ (Assignment.pack_get _ _ x)
  exact ⟨es,tok,hes,pos,y⟩

theorem read_roundtrip {n : Nat} {σ : Vocabulary} {src rs rest : List Row} {M : Model n}
    (v : readOps [] src = .ok (σ,rs)) (m : readModel n σ rs = .ok (M,rest)) :
    Assignment.encode (Assignment.readBack M : Assignment σ n) = M :=
  Assignment.encode_read (read_unique (by simp [UniqueNames]) v) M (read_complete m).1

end SquareKit.FiniteTheory
