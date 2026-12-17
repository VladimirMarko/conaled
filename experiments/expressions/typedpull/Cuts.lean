import Budgets

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open Progress.Sequence
variable {S T A B : Type} {p : Step S A} {q : Step T A} {f : S → T}

theorem chain {U : Type} {r : Step U A} {g : T → U}
    (h : Simulates p q f) (k : Simulates q r g) : Simulates p r (g ∘ f) := by
  intro s
  rw [Function.comp_apply,k,h]
  rcases p s with (_|⟨_,_⟩)|_ <;> rfl

theorem stopped (p : Step S A) (k : Nat) :
    Pulls.run (sticky p) none k = ([],none) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

theorem cuts (h : Simulates p q f) (s : Option S) (k : Nat) :
    Pulls.run (sticky q) (s.map f) k =
      Prod.map id (Option.map f) (Pulls.run (sticky p) s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases s with
    | none => exact ih none
    | some s =>
      rcases e : p s with (_|⟨a,t⟩)|t
      · simp [Pulls.run, sticky,h s,e,stopped]
      · have next := ih (some t)
        simp only [Option.map_some] at next
        simp [Pulls.run,sticky,h s,e,next]
      · simpa [Pulls.run,sticky,h s,e] using ih (some t)

theorem resume (h : Simulates p q f) (s : Option S) (ns : List Nat) :
    ns.foldl (Pulls.resume (sticky q)) ([],s.map f) =
      Prod.map id (Option.map f) (ns.foldl (Pulls.resume (sticky p)) ([],s)) := by
  rw [Pulls.history,Pulls.history,cuts h]

theorem pushes (h : Simulates p q f) (c : A → Option B) :
    Simulates (through c p) (through c q) f := by
  intro s
  unfold through
  rw [h]
  rcases p s with (_|⟨a,t⟩)|t
  · rfl
  · cases e : c a <;> simp [e]
  · rfl

def both {U V : Type} (f : S → T) (g : U → V) (s : Cursor S U A) :
    Cursor T V A := ⟨f s.left, g s.right, s.held⟩

theorem coupled {U V : Type} {r : Step U B} {t : Step V B} {g : U → V}
    (h : Simulates p q f) (k : Simulates r t g) :
    Simulates (pair p r) (pair q t) (both f g) := by
  rintro ⟨s,u,_|a⟩
  · simp only [both,pair,h s]
    rcases p s with (_|⟨_,_⟩)|_ <;> rfl
  · simp only [both,pair,k u]
    rcases r u with (_|⟨_,_⟩)|_ <;> rfl

end StreamBlocks.Pull
