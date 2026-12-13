import Discovery
import Trial

namespace Weaving.Search
open Discovery Recipe Wedge

inductive Need where
  | lift | holes | composite | mapLaw | substitution | result
  deriving DecidableEq, Repr

open Need

def rules : List (Rule Need) :=
  [⟨result, text "Eq.trans (" ++ need mapLaw ++ text ") (" ++ need substitution ++ text ")"⟩,
   ⟨mapLaw, text "Preserves.run_map (" ++ need composite ++ text ") (w.reindex s) x"⟩,
   ⟨substitution, text "run_reindex card w s x"⟩,
   ⟨composite, text "Preserves.comp " ++ need holes ++ text " " ++ need lift⟩,
   ⟨lift, text "raiseWarp_preserves"⟩]

def complete := rules ++ [⟨holes, text "punch_preserves"⟩]
def answer := request complete 4 result

example : (request rules 4 result).missing = [holes] := rfl
example : answer.missing = [] := rfl
example : answer.used = [result, mapLaw, composite, holes, lift, substitution] := rfl

variable {Γ Δ : FirstOrderCompiler.Ctx} {G : FirstOrderCompiler.Display Op Γ}
  {D : FirstOrderCompiler.Display Op Δ}
open FirstOrderCompiler.Display

def Obligation (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) : Need → Prop
  | lift => Preserves top loom raiseWarp
  | holes => Preserves loom card punch
  | composite => Preserves top card (punch ∘ raiseWarp)
  | mapLaw => map (punch ∘ raiseWarp) (run top (w.reindex s) x) = run card (w.reindex s) x
  | substitution => run card (w.reindex s) x = run card w (s.act x)
  | result => map (punch ∘ raiseWarp) (run top (w.reindex s) x) = run card w (s.act x)

theorem valid (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    Valid complete (Obligation w s x) := by
  intro r hr
  simp only [complete, rules, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => Eq.trans h.1.1.1.2 h.1.2
  · exact fun h => Preserves.run_map h.1.2 (w.reindex s) x
  · exact fun _ => run_reindex card w s x
  · exact fun h => Preserves.comp h.1.1.2 h.2
  · exact fun _ => raiseWarp_preserves
  · exact fun _ => punch_preserves

theorem solved (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map (punch ∘ raiseWarp) (run top (w.reindex s) x) = run card w (s.act x) :=
  answer.closed rfl _ (valid w s x)

#eval IO.println answer.term

end Weaving.Search
