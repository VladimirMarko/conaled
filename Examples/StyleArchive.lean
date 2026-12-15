import Examples.StyleResidual

/-! Distinguishing possible commitments for a fixed ordered journal. -/
namespace StyleRepair.Publication.Switch
open Durability Durability.Publication Evolution Evidence

def observe (h : Book) (xs : List Exact.Attempt) (k : Nat × Nat) :=
  let t := Exact.runAll Remote.spec h xs
  (t.1, display t.2 k)

def Unique {A : Type} (h : List (Record A)) := (h.map Record.key).Nodup

def Complete (h : Book) : Prop :=
  ∀ e ∈ h, e.payload.2.length = (view e.payload.1.lines).length

private theorem separate {h g : Book} {q : Record Program} {vs ws : Values}
    (len : vs.length = (view q.payload.lines).length)
    (left : lookup q.key h = some (keep q vs))
    (right : lookup q.key g = some (keep q ws)) (eq : observe h = observe g) :
    vs = ws := by
  have trial := congrArg Prod.fst
    (congrFun (congrFun eq [⟨q,packet q.payload vs,.complete⟩]) q.key)
  simp only [observe, Exact.runAll, List.cons.injEq] at trial
  exact (replay_iff len g ws right).mp (trial.1 ▸ (replay_iff len h vs left).mpr rfl)

/-- With fixed ordered requests, unique keys make every historical
entry visible. The separating continuation uses just one retry. -/
theorem observe_iff {h g : Book} (same : h.map History.request = g.map History.request)
    (uniq : Unique (h.map History.request)) (len : Complete h) :
    observe h = observe g ↔ h = g := by
  refine ⟨fun eq => ?_, congrArg observe⟩
  have other := same ▸ uniq
  have uh : Unique h := by simpa only [Unique, List.map_map] using! uniq
  have ug : Unique g := by simpa only [Unique, List.map_map] using! other
  refine List.ext_getElem (by simpa using congrArg List.length same) ?_
  intro i ih ig
  have req : History.request h[i] = History.request g[i] := by
    simpa [List.getElem?_eq_getElem ih, List.getElem?_eq_getElem ig] using
      congrArg (fun j => j[i]?) same
  have hit := lookup_mem uh (List.getElem_mem ih)
  have hit' := lookup_mem ug (List.getElem_mem ig)
  have he := len _ (List.getElem_mem ih)
  generalize h[i] = left at hit he req ⊢
  generalize g[i] = right at hit' req ⊢
  rcases left with ⟨s,i,p,vs⟩
  rcases right with ⟨t,j,q,ws⟩
  simp only [History.request, Record.mk.injEq] at req
  obtain ⟨rfl,rfl,rfl⟩ := req
  have hv := separate (q := ⟨s,i,p⟩) (vs := vs) (ws := ws) he hit hit' eq
  rw [hv]

theorem Unique.next {h : Book} (u : Unique h) (a : Exact.Attempt) :
    Unique (Remote.spec h a.request a.packet a.cut).2 := by
  have fresh (miss : lookup a.request.key h = none) :
      Unique (h ++ [History.evaluate current a.request]) := by
    have free := lookup_none (e := History.evaluate current a.request) (h := h) miss
    unfold Unique
    rw [List.map_append, List.map_singleton, List.nodup_append_comm, List.singleton_append,
      List.nodup_cons]
    exact ⟨fun mem => by
      obtain ⟨r,hr,hk⟩ := List.mem_map.mp mem
      exact free r hr hk, u⟩
  unfold Remote.spec
  dsimp only
  split_ifs <;> try exact u
  unfold History.send
  cases miss : lookup a.request.key h with
  | some => exact u
  | none => cases a.cut <;> first | exact u | exact fresh miss

theorem Unique.history {h : Book} (u : Unique h) (xs : List Exact.Attempt) :
    Unique (Exact.runAll Remote.spec h xs).2 := by
  induction xs generalizing h with
  | nil => exact u
  | cons a _ ih => exact ih (u.next a)

abbrev Flags := History.Archive Program Bool

def differs (q : Record Program) := !(check q.payload).1

def align (j : Exact.Journal) : Flags :=
  j.map (History.evaluate fun p => !(check p).1)

/-- The input flags identify the positions at which either producer
would matter. The output flags tell the current reader what to invert.
Theorems below supply exactly one bit at each differing position. -/
def place : Flags → List Bool → Flags
  | [], _ => []
  | e :: es, bits =>
    if e.payload.2 then
      {e with payload := (e.payload.1,bits.headD false)} :: place es bits.tail
    else e :: place es bits

def full (j : Exact.Journal) (bits : List Bool) : Book :=
  (place (align j) bits).map (Evidence.decode recover)

theorem full_cons (q : Record Program) (j : Exact.Journal) (bits : List Bool) :
    full (q :: j) bits =
      keep q (produced q.payload (bits.headD false)) ::
        full j (if differs q then bits.tail else bits) := by
  have h := recover_eq q.payload (bits.headD false)
  unfold residual at h
  cases hc : (check q.payload).1 <;>
    simp [hc, full, align, History.evaluate, place, History.request, Evidence.decode,
      differs] at h ⊢ <;> rw [h]

theorem captures (j : Exact.Journal) (bits : List Bool) :
    (full j bits).map History.request = j := by
  induction j generalizing bits with
  | nil => rfl
  | cons q j ih => rw [full_cons, List.map_cons, ih]; rfl

theorem complete (j : Exact.Journal) (bits : List Bool) : Complete (full j bits) := by
  induction j generalizing bits with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons q j ih =>
    rw [full_cons]
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact produced_length _ _
    · exact ih _ _ tail

/-- Every independent word is exposed by typed retries. -/
theorem independent {j : Exact.Journal} (u : Unique j) {a b : List Bool}
    (ha : a.length = j.countP differs) (hb : b.length = j.countP differs) :
    observe (full j a) = observe (full j b) ↔ a = b := by
  refine ⟨fun eq => ?_, fun h => by rw [h]⟩
  have same := (observe_iff ((captures j a).trans (captures j b).symm)
    (by rw [captures]; exact u) (complete _ _)).mp eq
  clear u eq
  induction j generalizing a b with
  | nil => simp_all
  | cons q j ih =>
    rw [full_cons, full_cons, List.cons.injEq] at same
    by_cases d : differs q
    · rw [List.countP_cons_of_pos d] at ha hb
      cases a <;> cases b <;> try contradiction
      rename_i x xs y ys
      simp only [d, ite_true, List.tail_cons] at same
      have tail := ih (Nat.succ.inj ha) (Nat.succ.inj hb) same.2
      have ne := (check_iff _).not.mp (show ¬(check q.payload).1 by
        intro h; simp [differs,h] at d)
      have head := same.1
      cases x <;> cases y <;> simp_all [keep, produced, Ne.symm ne]
    · rw [List.countP_cons_of_neg d] at ha hb
      simp only [ite_eq_right d] at same
      exact ih ha hb same.2

/-- Arbitrary per-capture choices reduce to one word on differing positions. -/
theorem unrestricted (h : Flags) :
    let j := h.map History.request
    ∃ bits : List Bool, bits.length = j.countP differs ∧
      full j bits = h.map (Evidence.decode produced) := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons e h ih =>
    obtain ⟨bits,len,eq⟩ := ih
    rcases e with ⟨s,i,p,b⟩
    let q : Record Program := ⟨s,i,p⟩
    change ∃ xs : List Bool, xs.length = (q :: h.map History.request).countP differs ∧
      full (q :: h.map History.request) xs = keep q (produced p b) :: _
    by_cases d : differs q
    · exact ⟨b :: bits, by rw [List.countP_cons_of_pos d, List.length_cons, len],
        by rw [full_cons, ite_eq_left d, List.tail_cons, eq]; rfl⟩
    · have same := (check_iff p).mp (by simpa [differs, q] using d)
      refine ⟨bits, by rw [List.countP_cons_of_neg d, len], ?_⟩
      rw [full_cons, ite_eq_right d, eq]
      simp [q, produced, same]

end StyleRepair.Publication.Switch
