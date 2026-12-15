import Open

namespace LanguageWitnesses.IndexedCompositional
universe u v
variable {α : Type u} {X : Index α → Type v} (c : behavior.Coalgebra X)

def atDepth : ∀ (n : Nat) (P : Language α), X (P,n) → WitnessTrie P n
  | 0, _, x => .leaf (c _ x).1
  | n+1, P, x => .node (c _ x).1 (fun a => atDepth n (derivative P a) ((c _ x).2 a))

def machine (j : Index α) : X j → Target j := atDepth c j.2 j.1

theorem machine_morphism : behavior.Morphism c target (machine c) where
  output := by
    rintro ⟨P,n⟩ x
    cases n <;> rfl
  next := by
    rintro ⟨P,n⟩ x a
    cases n with
    | zero => nomatch a
    | succ => rfl

theorem machine_lookup {P : Language α} {n : Nat} (x : X (P,n))
    (w : List α) (h : w.length ≤ n) :
    (machine c _ x).lookup w h = read c x w h :=
  (read_target _ w h).symm.trans (read_morphism c target _ (machine_morphism c) x w h)

theorem unique (f : ∀ j, X j → Target j) (h : behavior.Morphism c target f) :
    f = machine c := by
  funext ⟨P,n⟩ x
  apply WitnessTrie.ext_lookup
  intro w hw
  rw [machine_lookup, ← read_target, read_morphism c target f h]

theorem replay_eq {P : Language α} {n : Nat} (x : X (P,n)) :
    WitnessTrie.tabulate (read c x) = machine c _ x := by
  apply WitnessTrie.ext_lookup
  intro w hw
  rw [WitnessTrie.lookup_tabulate, machine_lookup]

end LanguageWitnesses.IndexedCompositional
