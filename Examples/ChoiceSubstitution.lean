import Examples.GuardedChoices

/-! Compare explicit substitutions with extension by pairing on one
order-sensitive, executable dependent term. -/
namespace SquareKit.GuardedChoices
open FirstOrderCompiler FlagPacket
open FirstOrderCompiler.Display (Point Valid Map Section)
open FirstOrderCompiler.Term (Sub subst)
open Internal.NestedSetting Examples.NestedSetting

def input (k : Nat) : Point interpret base := ⟨((), k), trivial⟩
def positive : Expr [.base] := mux newest zero one

def raw : Sub Prim Slots [.base]
  | _, .here => positive
  | _, .there .here => positive
  | _, .there (.there .here) => newest
  | _, .there (.there (.there v)) => nomatch v

theorem raw_selected (k : Nat) :
    Sub.pull interpret raw ((), k) = encode (classify selected k) := by
  cases k <;> rfl

def explicit : Map interpret base stage2 where
  raw := raw
  valid x := by
    rcases x with ⟨⟨⟨⟩, k⟩, _⟩
    rw [raw_selected]
    exact legal _

def pickFirst : Section interpret base
    (subst (Map.ident (m := interpret) base).raw (choice newest)) where
  body := positive
  valid x := by
    rcases x with ⟨⟨⟨⟩, k⟩, _⟩
    cases k
    · exact Nat.zero_lt_succ 0
    · exact Nat.lt_succ_self 1

def once : Map interpret base stage1 := Map.pair (Map.ident base) pickFirst

def pickSecond : Section interpret base (subst once.raw (choice newest)) where
  body := positive
  valid x := by
    rcases x with ⟨⟨⟨⟩, k⟩, _⟩
    cases k
    · exact Nat.zero_lt_succ 0
    · exact Nat.lt_succ_self 1

def paired : Map interpret base stage2 := once.pair pickSecond

theorem same_maps : explicit = paired := by
  apply Map.ext
  funext _ v
  cases v with
  | here => rfl
  | there v =>
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there w => nomatch w

def change (p : LanguagePacket.Op .base .base) : Map interpret base base where
  raw := Sub.pair Sub.terminal (.prim (.old p) newest)
  valid _ := trivial

theorem agrees (s : Map interpret base base) (k : Nat) :
    (chosen.reindex (paired.comp s)).observe (input k) =
      chosen.observe (point (classify selected (s.act (input k)).val.2)) := by
  rw [← same_maps, Section.observe_reindex, Map.act_comp]
  apply congrArg chosen.observe
  exact Subtype.ext (raw_selected _)

def payload (s : Map interpret base base) :=
  (chosen.reindex explicit).reindex s

theorem recovers (s : Map interpret base base) (k : Nat) :
    (payload s).observe (input k) =
      (⟨_, payloadChoice (classify selected (s.act (input k)).val.2)⟩ : (l : Nat) × Fin l) := by
  unfold payload
  rw [Section.observe_comp, same_maps, agrees, old_payload]

def forward := (change .succ).comp (change .twice)
def reverse := (change .twice).comp (change .succ)

theorem ordered (k : Nat) :
    (payload forward).observe (input k) = ⟨2*k+3, ⟨2*k+2, Nat.lt_succ_self _⟩⟩ ∧
    (payload reverse).observe (input k) = ⟨2*(k+1)+2, ⟨2*(k+1)+1, Nat.lt_succ_self _⟩⟩ := by
  rw [recovers, recovers]
  constructor
  · rfl
  · rfl

theorem distinct (k : Nat) :
    ((payload forward).observe (input k)).2.val ≠ ((payload reverse).observe (input k)).2.val := by
  rw [(ordered k).1, (ordered k).2]
  dsimp only
  omega

/-- Keep an extra choice open during substitution, even though this
particular payload uses just the previous two. -/
theorem under_choice (s : Map interpret base base)
    (x : Point interpret (base.extend (subst (paired.comp s).raw agreement))) :
    ((chosen.reindex (Map.drop stage2 agreement)).reindex
      ((paired.comp s).lift agreement)).observe x =
    (payload s).observe (input x.val.1.2) := by
  rw [Section.observe_weaken]
  unfold payload
  rw [Section.observe_comp, same_maps]
  rfl

/-- The new choice is 0. A mistaken read of the nearest variable instead
of b would choose zero in a singleton fiber. -/
def openPoint : Point interpret (base.extend (subst (paired.comp forward).raw agreement)) :=
  ⟨(((), 2), 0), trivial, Nat.zero_lt_succ 1⟩

example : ((chosen.reindex (Map.drop stage2 agreement)).reindex
    ((paired.comp forward).lift agreement)).observe openPoint = ⟨7, ⟨6, by decide⟩⟩ := by
  rw [under_choice]
  exact (ordered 2).1

example : eval interpret (mux newest zero (inc (.var (.there .here)))) openPoint.val = 0 := rfl

example : (((paired.comp forward).lift agreement).act openPoint).val.2 = 0 := rfl

/-- An out-of-range address fails before constructing a term. -/
def resolve : (Γ : Ctx) → Nat → Option (Var Γ .base)
  | [], _ => none
  | .base :: _, 0 => some .here
  | _ :: _, 0 => none
  | _ :: Γ, k+1 => (resolve Γ k).map .there

theorem reject {Γ : Ctx} {k : Nat} (h : Γ.length ≤ k) : resolve Γ k = none := by
  induction Γ generalizing k with
  | nil => rfl
  | cons a Γ ih =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ k => simp only [resolve, ih (Nat.le_of_succ_le_succ h), Option.map_none]

example : resolve Slots 2 = some (.there (.there .here)) := rfl
example : resolve Slots 3 = none := reject (Nat.le_refl _)

/-- Compile fiber size and selected value as an ordinary pair. -/
def fields {Γ : Ctx} {G : Display Prim Γ} {A : Expr Γ} (u : Section interpret G A) :
    Term Prim Γ (.prod .base .base) := .pair A u.body

theorem run_fields {Γ : Ctx} {G : Display Prim Γ} {A : Expr Γ}
    (u : Section interpret G A) (x : Point interpret G) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run interpret ((compile (StackMachine.target Prim interpret) (fields u)).code tail)
      (x.val, z) = (((u.observe x).1, (u.observe x).2.val), z) :=
  StackMachine.compile_correct interpret (fields u) tail x.val z

def run (s : Map interpret base base) (k : Nat) :=
  (StackMachine.run interpret ((compile (StackMachine.target Prim interpret)
    (fields (payload s))).code []) (((), k), ())).1

theorem run_eq (s : Map interpret base base) (k : Nat) :
    run s k = (((payload s).observe (input k)).1, ((payload s).observe (input k)).2.val) :=
  congrArg Prod.fst (run_fields (payload s) (input k) (tail := []) ())

example : run forward 2 = (7,6) ∧ run reverse 2 = (8,7) := by
  rw [run_eq, run_eq, (ordered 2).1, (ordered 2).2]
  exact ⟨rfl, rfl⟩

/-- Add an independent value in the computed fiber. The old variable
assignment lifts without choosing a representative for the new input. -/
def independent := (paired.comp reverse).lift size

def supplied (k : Nat) (v : Fin (IndependentPacket.key IndependentPacket.twiceThenTwo k + 2)) :
    Point interpret (base.extend (subst (paired.comp reverse).raw size)) :=
  ⟨(((), k), v.val), trivial, v.isLt⟩

theorem independent_replay (k : Nat)
    (v : Fin (IndependentPacket.key IndependentPacket.twiceThenTwo k + 2)) :
    IndependentPacket.readBack IndependentPacket.twiceThenTwo k
      (independent.act (supplied k v)).val.2 =
      some (IndependentPacket.direct IndependentPacket.twiceThenTwo k v) :=
  IndependentPacket.replay _ _ v

theorem independent_pairing :
    independent = Map.pair ((Map.drop stage2 size).comp independent) independent.last :=
  (Map.pair_unique independent).symm
section Original
open DependentPairTheoryTransport DependentPairPresentations

abbrev prior : LanguagePacket.Input := .successor (.double (.var m))

/-- The #319 fiber at the forward index has one fewer element than the
#902 fiber at its successor. Include the actual selection unchanged. -/
def originalValue (k : Nat) : Fin (IndependentPacket.key IndependentPacket.twiceThenTwo k + 2) :=
  ⟨((payload forward).observe (input k)).2.val, by
    rw [(ordered k).1]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self (2*k+2))⟩

theorem original_value (k : Nat) :
    (independent.act (supplied k (originalValue k))).val.2 = IndependentPacket.key prior k + 1 := by
  change ((payload forward).observe (input k)).2.val = 2*k+2
  rw [(ordered k).1]

/-- Supply t(e) by the original typed object substitution in #902.
The scoped lift passes its selected number unchanged to the executable. -/
theorem original_recovery (k : Nat) :
    Nonempty (DependentPairTypedClient.Proof
      (DependentPairSharedTyping.sourceJudgment (.second prior))) ∧
    DependentTheoryMaps.Expr.subst
      (fun v => projectionToElimination.act (IndependentPacket.original prior v))
      (IndependentPacket.target (IndependentPacket.indexCode IndependentPacket.twiceThenTwo)) =
        (LanguagePacket.emitted prior).targetQuote ∧
    IndependentPacket.readBack IndependentPacket.twiceThenTwo k
      (independent.act (supplied k (originalValue k))).val.2 = LanguagePacket.result prior k := by
  refine ⟨⟨IndependentPacket.specialized prior⟩, IndependentPacket.target_original prior, ?_⟩
  rw [original_value]
  exact IndependentPacket.replay_original prior k

end Original

/-- Swapping the first and second bits preserves simple types. A map
must also send each legal pair to a legal pair. -/
def swap : Term.Ren Slots Slots
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there v) => .there (.there v)

theorem reject_swap :
    ¬ ∀ x : Point interpret stage2,
      Valid interpret stage2 (Sub.pull interpret (fun v => .var (swap v)) x.val) :=
  fun h => Nat.lt_irrefl 1 (h (point firstOnly)).2

end SquareKit.GuardedChoices
