import Applications.Languages.IndexedCompositional
import SquareKit.ExecutableRealization
import Examples.ObservationExtension

namespace RealizationAuthorTrial.PC

open LanguageWitnesses
open LanguageWitnesses.IndexedCompositional
open SquareKit.IndexedCompositional
open SquareKit.ExecutableRealization

universe u
variable {α : Type u} [DecidableEq α] {P Q : LanguageWitnesses.Language α}

abbrev Composed (P Q : LanguageWitnesses.Language α) : LanguageWitnesses.Language α :=
  Concat (Star P) (fun w => Q w ⊕ Q w)

def composed (p : Parser P) (q r : Parser Q) : Parser (Composed P Q) :=
  .concat (.star p) (.union q r)

def compositionTerm (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source (Composed P Q, n) :=
  .node (.concat (Star P) (fun w => Q w ⊕ Q w) n) (fun k =>
    Fin.cases (.node (.star P n) (fun _ => .leaf p))
      (fun _ => .node (.union Q Q n)
        (fun k => Fin.cases (.leaf q) (fun _ => .leaf r) k)) k)

def bounded {L : LanguageWitnesses.Language α} (n : Nat) (p : Parser L) :
    (w : List α) → w.length ≤ n → Decision (L w) :=
  fun w _ => p.parse w

def realizeTerm {L : LanguageWitnesses.Language α} {n : Nat}
    (t : Term signature Source (L, n)) : Realization (bounded (α := α) (L := L) n) where
  model := Erased.mk (Term.fold sourceAlgebra (fun _ x => x) t)
  value := fun w h => (Term.fold targetAlgebra unfold t).lookup w h
  correct := by
    simp only [Erased.out_mk]
    funext w h
    exact recovered t w h

def restrictedTerm (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source (Composed P Q, n) :=
  cutTerm (cutTerm (compositionTerm p q r (n+2)))

def realization (p : Parser P) (q r : Parser Q) (n : Nat) :
    Realization (bounded (α := α) (L := Composed P Q) n) :=
  realizeTerm (restrictedTerm p q r n)

theorem recover_realization (p : Parser P) (q r : Parser Q) (n : Nat) :
    (realization p q r n).recover = composed p q r := by
  simp only [realization, realizeTerm, Realization.recover, Erased.out_mk]
  rfl

theorem exact_observation (p : Parser P) (q r : Parser Q) (n : Nat)
    (w : List α) (h : w.length ≤ n) :
    (realization p q r n).value w h = (composed p q r).parse w :=
  recovered (restrictedTerm p q r n) w h

theorem whole_tree (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term.fold targetAlgebra unfold (restrictedTerm p q r n) =
      WitnessTrie.unfold (composed p q r) n :=
  recovered_tree (restrictedTerm p q r n)

theorem two_restrictions (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term.fold targetAlgebra unfold (restrictedTerm p q r n) =
      WitnessTrie.truncate n (Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n+1)))
        (Term.fold targetAlgebra unfold (compositionTerm p q r (n+2))) :=
  fold_cut_twice unfold (compositionTerm p q r (n+2))

theorem restriction_coherence (p : Parser P) (q r : Parser Q)
    (n m : Nat) (h : n ≤ m) :
    WitnessTrie.truncate n h
        (Term.fold targetAlgebra unfold (restrictedTerm p q r m)) =
      Term.fold targetAlgebra unfold (restrictedTerm p q r n) := by
  rw [whole_tree, whole_tree, WitnessTrie.truncate_unfold]

theorem recognition (p : Parser P) (q r : Parser Q) (n : Nat)
    (w : List α) (h : w.length ≤ n) :
    ((realization p q r n).value w h).test = true ↔ Nonempty (Composed P Q w) := by
  rw [exact_observation]
  exact Parser.parse_correct _ _

namespace Concrete

abbrev OptionalB : LanguageWitnesses.Language Char := fun w => epsilon w ⊕ atom 'b' w
def p : Parser OptionalB := .union .epsilon (.atom 'b')
def q : Parser (atom 'a') := .atom 'a'
abbrev L := Composed OptionalB (atom 'a')
def observed := realization p q q 2

def aWitness : L ['a'] :=
  ⟨[], ['a'], rfl, ⟨[], rfl⟩, .inl ⟨rfl⟩⟩

def baWitness : L ['b', 'a'] :=
  ⟨['b'], ['a'], rfl, ⟨[⟨['b'], .inr ⟨rfl⟩⟩], rfl⟩, .inl ⟨rfl⟩⟩

theorem exact_a : observed.value ['a'] (by decide) = .yes aWitness := by
  rw [observed, exact_observation]
  rfl

theorem exact_ba : observed.value ['b', 'a'] (by decide) = .yes baWitness := by
  rw [observed, exact_observation]
  rfl

theorem reject_empty : L [] → False := fun c => by
  have h := (List.append_eq_nil_iff.mp c.joined).2
  rcases c.rightParse with a | a <;>
    exact List.cons_ne_nil _ _ (a.proof.symm.trans h)

theorem reject_bb : L ['b', 'b'] → False := fun c => by
  rcases c.rightParse with a | a <;>
    have h := c.joined <;> rw [a.proof] at h <;>
    have ht := congrArg List.getLast? h <;> simp at ht

theorem exact_empty : observed.value [] (by decide) = .no reject_empty := by
  rw [observed, exact_observation]
  rfl

theorem exact_bb : observed.value ['b', 'b'] (by decide) = .no reject_bb := by
  rw [observed, exact_observation]
  rfl

def summarize {w : List Char} (d : Decision (L w)) : String :=
  match d with
  | .no _ => "no"
  | .yes c =>
    let branch := match c.rightParse with | .inl _ => "left" | .inr _ => "right"
    s!"yes prefix={String.ofList c.leftWord} segments={c.leftParse.val.length} branch={branch}"

def run : IO Unit := do
  IO.println (summarize (observed.value [] (by decide)))
  IO.println (summarize (observed.value ['a'] (by decide)))
  IO.println (summarize (observed.value ['b', 'a'] (by decide)))
  IO.println (summarize (observed.value ['b', 'b'] (by decide)))

end Concrete

namespace Control
open Examples.ObservationExtension.Parsing

def composedSelected (q : Parser Examples.ObservationExtension.Parsing.P) :=
  (realization (Parser.zero (α := Char)) q q 2).value [] (by decide)

theorem composed_selected_different : composedSelected left ≠ composedSelected right := by
  intro h
  simp only [composedSelected, exact_observation] at h
  cases h

theorem composed_no_factor :
    ¬ ∃ f : Quotient Examples.ObservationExtension.Parsing.recognition →
        Decision (Composed (fun _ : List Char => PEmpty)
          Examples.ObservationExtension.Parsing.P []),
      ∀ p, f (Quotient.mk Examples.ObservationExtension.Parsing.recognition p) =
        composedSelected p :=
  SquareKit.ObservationExtension.no_factor _ _ (old_agreement left right)
    composed_selected_different

theorem bounded_no_factor :
    ¬ ∃ f : Quotient Examples.ObservationExtension.Parsing.recognition →
        ((w : List Char) → w.length ≤ 2 →
          Decision (Examples.ObservationExtension.Parsing.P w)),
      ∀ p w h, f (Quotient.mk Examples.ObservationExtension.Parsing.recognition p) w h =
        (realizeTerm (n := 2) (.leaf p)).value w h := by
  rintro ⟨f, hf⟩
  apply selected_no_factor
  refine ⟨fun x => f x [] (by decide), ?_⟩
  intro p
  exact (hf p [] (by decide)).trans (recovered (n := 2) (.leaf p) [] (by decide))

end Control

namespace Reuse

abbrev Both (P Q : LanguageWitnesses.Language α) : LanguageWitnesses.Language α :=
  fun w => Composed P Q w × Composed P Q w

def intersectionTerm (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source (Both P Q, n) :=
  .node (.intersection (Composed P Q) (Composed P Q) n)
    (fun k => Fin.cases (compositionTerm p q r n)
      (fun _ => compositionTerm p q r n) k)

def restrictedIntersection (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term signature Source (Both P Q, n) :=
  cutTerm (cutTerm (intersectionTerm p q r (n+2)))

def realization (p : Parser P) (q r : Parser Q) (n : Nat) :
    Realization (bounded (α := α) (L := Both P Q) n) :=
  realizeTerm (restrictedIntersection p q r n)

theorem recover_realization (p : Parser P) (q r : Parser Q) (n : Nat) :
    (realization p q r n).recover =
      Parser.intersection (composed p q r) (composed p q r) := by
  simp only [realization, realizeTerm, Realization.recover, Erased.out_mk]
  rfl

theorem exact_observation (p : Parser P) (q r : Parser Q) (n : Nat)
    (w : List α) (h : w.length ≤ n) :
    (realization p q r n).value w h =
      (Parser.intersection (composed p q r) (composed p q r)).parse w :=
  recovered (restrictedIntersection p q r n) w h

theorem whole_tree (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term.fold targetAlgebra unfold (restrictedIntersection p q r n) =
      WitnessTrie.unfold (Parser.intersection (composed p q r) (composed p q r)) n :=
  recovered_tree (restrictedIntersection p q r n)

theorem two_restrictions (p : Parser P) (q r : Parser Q) (n : Nat) :
    Term.fold targetAlgebra unfold (restrictedIntersection p q r n) =
      WitnessTrie.truncate n (Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n+1)))
        (Term.fold targetAlgebra unfold (intersectionTerm p q r (n+2))) :=
  fold_cut_twice unfold (intersectionTerm p q r (n+2))

theorem restriction_coherence (p : Parser P) (q r : Parser Q)
    (n m : Nat) (h : n ≤ m) :
    WitnessTrie.truncate n h
        (Term.fold targetAlgebra unfold (restrictedIntersection p q r m)) =
      Term.fold targetAlgebra unfold (restrictedIntersection p q r n) := by
  rw [whole_tree, whole_tree, WitnessTrie.truncate_unfold]

theorem parse_intersection (p : Parser P) (q : Parser Q) (w : List α) :
    (Parser.intersection p q).parse w = (p.parse w).prod (q.parse w) := by
  induction w generalizing P Q with
  | nil => rfl
  | cons a w ih => exact ih (p.derive a) (q.derive a)

theorem selected_pair (p : Parser P) (q r : Parser Q) (n : Nat)
    (w : List α) (h : w.length ≤ n) (v : Composed P Q w)
    (hv : (composed p q r).parse w = .yes v) :
    (realization p q r n).value w h = .yes (v, v) := by
  rw [exact_observation, parse_intersection, hv]
  rfl

theorem recognition (p : Parser P) (q r : Parser Q) (n : Nat)
    (w : List α) (h : w.length ≤ n) :
    ((realization p q r n).value w h).test = true ↔ Nonempty (Both P Q w) := by
  rw [exact_observation]
  exact Parser.parse_correct _ _

namespace Concrete
open PC.Concrete

def observed := realization p q q 2

theorem exact_a :
    observed.value ['a'] (by decide) = .yes (aWitness, aWitness) := by
  apply selected_pair
  rfl

theorem exact_ba :
    observed.value ['b', 'a'] (by decide) = .yes (baWitness, baWitness) := by
  apply selected_pair
  rfl

theorem exact_empty :
    observed.value [] (by decide) = .no (fun v => reject_empty v.1) := by
  rw [observed, exact_observation]
  rfl

theorem exact_bb :
    observed.value ['b', 'b'] (by decide) = .no (fun v => reject_bb v.1) := by
  rw [observed, exact_observation]
  rfl

def summarize {w : List Char} (d : Decision (Both OptionalB (atom 'a') w)) : String :=
  match d with
  | .no _ => "no"
  | .yes (l, r) =>
      s!"({PC.Concrete.summarize (.yes l)}; {PC.Concrete.summarize (.yes r)})"

def run : IO Unit := do
  IO.println (summarize (observed.value [] (by decide)))
  IO.println (summarize (observed.value ['a'] (by decide)))
  IO.println (summarize (observed.value ['b', 'a'] (by decide)))
  IO.println (summarize (observed.value ['b', 'b'] (by decide)))

end Concrete
end Reuse
end RealizationAuthorTrial.PC
