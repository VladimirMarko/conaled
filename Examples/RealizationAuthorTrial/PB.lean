import Applications.Languages.IndexedCompositional
import Examples.ObservationExtension

namespace RealizationAuthorTrial.PB

open LanguageWitnesses
open LanguageWitnesses.IndexedCompositional
open SquareKit.IndexedCompositional

universe u
variable {α : Type u} {P Q : LanguageWitnesses.Language α}

abbrev Composed (P Q : LanguageWitnesses.Language α) := Concat (Star P) (fun w => Q w ⊕ Q w)

def native (p : Parser P) (q r : Parser Q) : Parser (Composed P Q) :=
  .concat (.star p) (.union q r)

def composition (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source (Composed P Q, n) :=
  .node (.concat (Star P) (fun w => Q w ⊕ Q w) n)
    (fun k => Fin.cases
      (.node (.star P n) (fun _ => .leaf p))
      (fun _ => .node (.union Q Q n)
        (fun k => Fin.cases (.leaf q) (fun _ => .leaf r) k)) k)

def restricted (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source (Composed P Q, n) :=
  cutTerm (cutTerm (composition p q r (n+2)))

def finite [DecidableEq α] (p : Parser P) (q r : Parser Q) (n : Nat) :
    WitnessTrie (Composed P Q) n :=
  Term.fold targetAlgebra unfold (restricted p q r n)

theorem complete_parser (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term.fold sourceAlgebra (fun _ x => x) (restricted p q r n) = native p q r := rfl

theorem exact_observation [DecidableEq α] (p : Parser P) (q r : Parser Q)
    (n : Nat) (w : List α) (h : w.length ≤ n) :
    (finite p q r n).lookup w h = (native p q r).parse w :=
  recovered (restricted p q r n) w h

theorem whole_tree [DecidableEq α] (p : Parser P) (q r : Parser Q) (n : Nat) :
    finite p q r n = WitnessTrie.unfold (native p q r) n :=
  recovered_tree (restricted p q r n)

theorem two_restrictions [DecidableEq α] (p : Parser P) (q r : Parser Q) (n : Nat) :
    finite p q r n =
      WitnessTrie.truncate n (Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n+1)))
        (Term.fold targetAlgebra unfold (composition p q r (n+2))) :=
  fold_cut_twice unfold (composition p q r (n+2))

theorem restriction_coherence [DecidableEq α] (p : Parser P) (q r : Parser Q)
    (n m : Nat) (h : n ≤ m) :
    WitnessTrie.truncate n h (finite p q r m) = finite p q r n := by
  rw [whole_tree, whole_tree, WitnessTrie.truncate_unfold]

theorem recognition [DecidableEq α] (p : Parser P) (q r : Parser Q)
    (n : Nat) (w : List α) (h : w.length ≤ n) :
    ((finite p q r n).lookup w h).test = ((native p q r).parse w).test :=
  congrArg Decision.test (exact_observation p q r n w h)

abbrev AtomOrEmpty : LanguageWitnesses.Language Char := fun w => epsilon w ⊕ atom 'b' w
def p : Parser AtomOrEmpty := .union .epsilon (.atom 'b')
def q : Parser (atom 'a') := .atom 'a'
abbrev Result := Composed AtomOrEmpty (atom 'a')

def expectedA : Result ['a'] :=
  ⟨[], ['a'], rfl, ⟨[], rfl⟩, .inl ⟨rfl⟩⟩

def expectedBA : Result ['b', 'a'] :=
  ⟨['b'], ['a'], rfl, ⟨[⟨['b'], Sum.inr ⟨rfl⟩⟩], rfl⟩, .inl ⟨rfl⟩⟩

theorem native_a : (native p q q).parse ['a'] = .yes expectedA := rfl
theorem native_ba : (native p q q).parse ['b', 'a'] = .yes expectedBA := rfl

theorem finite_a : (finite p q q 2).lookup ['a'] (by decide) = .yes expectedA := by
  rw [exact_observation, native_a]

theorem finite_ba :
    (finite p q q 2).lookup ['b', 'a'] (by decide) = .yes expectedBA := by
  rw [exact_observation, native_ba]

theorem finite_empty : ((finite p q q 2).lookup [] (by decide)).test = false := by
  rw [recognition]
  rfl

theorem finite_bb : ((finite p q q 2).lookup ['b', 'b'] (by decide)).test = false := by
  rw [recognition]
  rfl

theorem rejectOfFalse {A : Type u} (d : Decision A) (h : d.test = false) : A → False :=
  fun a => Bool.noConfusion (h.symm.trans ((Decision.test_correct d).mpr ⟨a⟩))

theorem exact_no {A : Type u} (d : Decision A) (h : d.test = false) :
    d = .no (rejectOfFalse d h) := by
  cases d with
  | yes a => cases h
  | no na => rfl

theorem finite_empty_exact :
    (finite p q q 2).lookup [] (by decide) =
      .no (rejectOfFalse _ finite_empty) :=
  exact_no _ finite_empty

theorem finite_bb_exact :
    (finite p q q 2).lookup ['b', 'b'] (by decide) =
      .no (rejectOfFalse _ finite_bb) :=
  exact_no _ finite_bb

namespace Ambiguity
open Examples.ObservationExtension.Parsing

theorem bounded_distinguishes (n : Nat) :
    (WitnessTrie.unfold left n).lookup [] (Nat.zero_le n) ≠
      (WitnessTrie.unfold right n).lookup [] (Nat.zero_le n) := by
  simp only [WitnessTrie.lookup_unfold]
  exact selected_different

theorem bounded_no_factor (n : Nat) :
    ¬ ∃ f : Quotient Examples.ObservationExtension.Parsing.recognition →
      Decision (Examples.ObservationExtension.Parsing.P []),
      ∀ s, f (Quotient.mk Examples.ObservationExtension.Parsing.recognition s) =
        (WitnessTrie.unfold s n).lookup [] (Nat.zero_le n) := by
  simpa only [WitnessTrie.lookup_unfold, selected] using selected_no_factor

def demanded (s : Parser Examples.ObservationExtension.Parsing.P) :=
  (finite Parser.zero s left 0).lookup [] (by decide)

theorem demanded_different : demanded left ≠ demanded right := by
  intro h
  have tags := congrArg (fun d =>
    match d with
    | .no _ => false
    | .yes c => match c.rightParse with
      | .inl (.inl _) => true
      | _ => false) h
  change true = false at tags
  cases tags

theorem demanded_no_factor :
    ¬ ∃ f : Quotient Examples.ObservationExtension.Parsing.recognition →
      Decision (Composed (fun _ : List Char => PEmpty)
        Examples.ObservationExtension.Parsing.P []),
      ∀ s, f (Quotient.mk Examples.ObservationExtension.Parsing.recognition s) =
        demanded s :=
  SquareKit.ObservationExtension.no_factor _ _
    (old_agreement left right) demanded_different

end Ambiguity

def intersectionTerm (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source ((fun w => Composed P Q w × Composed P Q w), n) :=
  .node (.intersection (Composed P Q) (Composed P Q) n)
    (fun k => Fin.cases (composition p q r n) (fun _ => composition p q r n) k)

def finitePair [DecidableEq α] (p : Parser P) (q r : Parser Q) (n : Nat) :
    WitnessTrie (fun w => Composed P Q w × Composed P Q w) n :=
  Term.fold targetAlgebra unfold (cutTerm (cutTerm (intersectionTerm p q r (n+2))))

theorem pair_complete_parser (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term.fold sourceAlgebra (fun _ x => x)
      (cutTerm (cutTerm (intersectionTerm p q r (n+2)))) =
      Parser.intersection (native p q r) (native p q r) := rfl

theorem pair_exact_observation [DecidableEq α] (p : Parser P) (q r : Parser Q)
    (n : Nat) (w : List α) (h : w.length ≤ n) :
    (finitePair p q r n).lookup w h =
      (Parser.intersection (native p q r) (native p q r)).parse w :=
  recovered (cutTerm (cutTerm (intersectionTerm p q r (n+2)))) w h

theorem parse_intersection [DecidableEq α] (p : Parser P) (q : Parser Q) (w : List α) :
    (Parser.intersection p q).parse w = (p.parse w).prod (q.parse w) := by
  induction w generalizing P Q with
  | nil => rfl
  | cons a w ih => exact ih (p.derive a) (q.derive a)

theorem pair_selected [DecidableEq α] (p : Parser P) (q r : Parser Q)
    (n : Nat) (w : List α) (h : w.length ≤ n) :
    (finitePair p q r n).lookup w h =
      ((native p q r).parse w).prod ((native p q r).parse w) := by
  rw [pair_exact_observation, parse_intersection]

theorem pair_whole_tree [DecidableEq α] (p : Parser P) (q r : Parser Q) (n : Nat) :
    finitePair p q r n =
      WitnessTrie.unfold (.intersection (native p q r) (native p q r)) n :=
  recovered_tree (cutTerm (cutTerm (intersectionTerm p q r (n+2))))

theorem pair_two_restrictions [DecidableEq α] (p : Parser P) (q r : Parser Q) (n : Nat) :
    finitePair p q r n =
      WitnessTrie.truncate n (Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n+1)))
        (Term.fold targetAlgebra unfold (intersectionTerm p q r (n+2))) :=
  fold_cut_twice unfold (intersectionTerm p q r (n+2))

theorem pair_restriction_coherence [DecidableEq α] (p : Parser P) (q r : Parser Q)
    (n m : Nat) (h : n ≤ m) :
    WitnessTrie.truncate n h (finitePair p q r m) = finitePair p q r n := by
  rw [pair_whole_tree, pair_whole_tree, WitnessTrie.truncate_unfold]

theorem pair_a :
    (finitePair p q q 2).lookup ['a'] (by decide) = .yes (expectedA, expectedA) := by
  rw [pair_selected, native_a]
  rfl

theorem pair_ba :
    (finitePair p q q 2).lookup ['b', 'a'] (by decide) = .yes (expectedBA, expectedBA) := by
  rw [pair_selected, native_ba]
  rfl

theorem pair_empty : ((finitePair p q q 2).lookup [] (by decide)).test = false := by
  rw [pair_selected]
  rfl

theorem pair_bb : ((finitePair p q q 2).lookup ['b', 'b'] (by decide)).test = false := by
  rw [pair_selected]
  rfl

theorem pair_empty_exact :
    (finitePair p q q 2).lookup [] (by decide) = .no (rejectOfFalse _ pair_empty) :=
  exact_no _ pair_empty

theorem pair_bb_exact :
    (finitePair p q q 2).lookup ['b', 'b'] (by decide) = .no (rejectOfFalse _ pair_bb) :=
  exact_no _ pair_bb

def summary {w : List Char} : Decision (Result w) → String
  | .no _ => "no"
  | .yes c =>
    let tag := match c.rightParse with | .inl _ => "left" | .inr _ => "right"
    s!"yes prefix={String.ofList c.leftWord} segments={c.leftParse.val.length} suffix={String.ofList c.rightWord} branch={tag}"

def pairSummary {w : List Char} : Decision (Result w × Result w) → String
  | .no _ => "no"
  | .yes (a, b) => s!"({summary (.yes a)}; {summary (.yes b)})"

def run : IO Unit := do
  let t := finite p q q 2
  IO.println (summary (t.lookup [] (by decide)))
  IO.println (summary (t.lookup ['a'] (by decide)))
  IO.println (summary (t.lookup ['b', 'a'] (by decide)))
  IO.println (summary (t.lookup ['b', 'b'] (by decide)))
  let s := finitePair p q q 2
  IO.println (pairSummary (s.lookup [] (by decide)))
  IO.println (pairSummary (s.lookup ['a'] (by decide)))
  IO.println (pairSummary (s.lookup ['b', 'a'] (by decide)))
  IO.println (pairSummary (s.lookup ['b', 'b'] (by decide)))

end RealizationAuthorTrial.PB
