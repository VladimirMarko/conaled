import Executable

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open FirstOrderCompiler
open Progress.Sequence (Step Simulates meaning)
variable {s t u v : Ty}

structure Reduction (l : Loop s) (t : Ty) where
  target : Loop t
  project : V s → V t
  seed : target.beginAt = project l.beginAt
  step : Simulates l.tick target.tick project

def retainLoop (l : Loop s) : Reduction l s :=
  ⟨l,id,rfl,by
    intro x
    rcases h : l.tick x with (_|⟨_,_⟩)|_ <;> simp [h]⟩

variable (k : Pipeline s t) (l : Reduction k.left u) (r : Reduction k.right v)

def optimize : Pipeline u v := ⟨l.target,r.target,k.post⟩

def projectAt (x : Private s t) : V (layout u v) :=
  save (both l.project r.project x)

theorem init_small :
    (generate (optimize k l r)).beginAt = projectAt k l r k.beginAt := by
  rw [initialization]
  simp only [Pipeline.beginAt,optimize,l.seed,r.seed]
  rfl

theorem tick_small :
    Simulates k.tick (generate (optimize k l r)).step (projectAt k l r) :=
  chain (pushes (coupled l.step r.step) (some ∘ applyTo k.post))
    (transition (optimize k l r))

theorem small_sequence :
    meaning (generate (optimize k l r)).step (generate (optimize k l r)).beginAt = k.ideal := by
  rw [init_small,(tick_small k l r).meaning_eq,k.sequence]

theorem small_replay (ns : List Nat) :
    let code := generate (optimize k l r)
    ns.foldl (Pulls.resume (sticky code.step)) ([],some code.beginAt) =
      Prod.map id (Option.map (projectAt k l r))
        (ns.foldl (Pulls.resume (sticky k.tick)) ([],some k.beginAt)) := by
  dsimp only
  rw [init_small]
  exact resume (tick_small k l r) (some k.beginAt) ns

end StreamBlocks.Pull
