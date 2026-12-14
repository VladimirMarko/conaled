import Examples.NativeBitInventory
import Examples.NativeBitPayload

/-! The three ways in which substitution of checked terms can destroy rejection. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed.Images
open DependentPairTheoryTransport Query
variable {V W : Type} {G : Frame V} {H : Frame W} (u : Images G H)

def Separate := IndexTerm.Disjoint (Root G) u.word ∧
  (∀ i j w, u.fiber i = some w → u.fiber j = some w →
    u.origin (some i) = u.origin (some j) → i = j) ∧
  (∀ i w, u.fiber i = some (.successor w) → u.origin (some i) ≠ none)

variable [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in
theorem item_key (p : Item G) : (u.item p).key.nf = p.key.nf.act u.word :=
  u.key_nf p.key

def Stable := ∀ q : Query G, (u.query q).check = q.check

theorem recover_origin (h : u.Stable) (p q : Item G)
    (k : p.key.nf = q.key.nf) (o : u.origin p.origin = u.origin q.origin) :
    p.origin = q.origin := by
  have same : (u.query (.same p q p.key)).check = true := by
    simp only [query, check, Bool.and_eq_true, match_iff, decide_eq_true_eq,
      item_key, key_nf, item_origin, k, o, and_self]
  rw [h] at same
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at same
  exact same.2

theorem required (h : u.Stable) : u.Separate := by
  refine ⟨(IndexTerm.disjoint_iff _ _).mpr ?_, ?_, ?_⟩
  · intro x y a b eq
    obtain ⟨p,rfl⟩ := u.realizes x a
    obtain ⟨q,rfl⟩ := u.realizes y b
    have yes : (u.query (.equal p q)).check = true :=
      (match_iff _ _).mpr (by rw [u.key_nf, u.key_nf, eq])
    rw [h] at yes
    exact (match_iff _ _).mp yes
  · intro i j w a b o
    obtain ⟨p,pv,pk⟩ := u.payload_at a
    obtain ⟨q,qv,qk⟩ := u.payload_at b
    rw [← pv, ← qv] at o
    exact Option.some.inj (pv.symm.trans ((u.recover_origin h p q (pk.trans qk.symm) o).trans qv))
  · intro i w a e
    obtain ⟨p,pv,pk⟩ := u.payload_at a
    have r := rooted p.key
    rw [pk] at r
    obtain ⟨x,b⟩ := u.realizes w r
    have key : p.key.nf = (Item.chosen x).key.nf := pk.trans (congrArg _ b.symm)
    rw [← pv] at e
    have impossible : some i = none := pv.symm.trans (u.recover_origin h p _ key e)
    contradiction

omit [DecidableEq W] in
theorem distinguish_section (d : u.Separate) (p q : Item G)
    (k : p.key.nf = q.key.nf) {i : V} (pv : p.origin = some i) (qv : q.origin = none) :
    u.origin (some i) ≠ none := by
  obtain ⟨w,eq⟩ := is_step q qv
  exact d.2.2 i w ((u.origin_at p pv).trans (congrArg some (k.trans eq)))

omit [DecidableEq W] in
theorem reflect_origin (d : u.Separate) (p q : Item G)
    (k : p.key.nf = q.key.nf) (o : u.origin p.origin = u.origin q.origin) :
    p.origin = q.origin := by
  cases pv : p.origin <;> cases qv : q.origin <;> rw [pv,qv] at o
  · exact (u.distinguish_section d q p k.symm qv pv o.symm).elim
  · exact (u.distinguish_section d p q k pv qv o).elim
  · exact congrArg some (d.2.1 _ _ _ (u.origin_at p pv)
      ((u.origin_at q qv).trans (congrArg some k.symm)) o)

theorem sufficient (d : u.Separate) : u.Stable := by
  have reflect (p q : Key G) : p.nf.act u.word = q.nf.act u.word ↔ p.nf = q.nf :=
    ⟨(IndexTerm.disjoint_iff _ _).mp d.1 _ _ (rooted p) (rooted q), congrArg _⟩
  intro r
  apply Bool.eq_iff_iff.mpr
  cases r with
  | equal x y | member x y =>
    simp only [query, check, match_iff, item_key, key_nf]
    exact reflect _ _
  | same p q x =>
    simp only [query, check, Bool.and_eq_true, match_iff, decide_eq_true_eq, item_key,
      key_nf, item_origin, reflect p.key x, reflect q.key x]
    exact ⟨fun ⟨k,o⟩ => ⟨k,u.reflect_origin d p q (k.1.trans k.2.symm) o⟩,
      fun ⟨k,o⟩ => ⟨k,congrArg _ o⟩⟩

end SquareKit.NativeBit.Reflection.Telescope.Computed.Images
