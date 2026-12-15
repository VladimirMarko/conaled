import Applications.Durability.JournalTail
import Examples.StyleWarm

/-! Store the historical evidence of each phase in a retry directory.
An activation still needs the original ordered history. -/
namespace StyleRepair.Publication.Restart
open Durability Durability.Publication Journal Handoff Suffix

abbrev Catalog := Phase (Directory Program) (Directory (Program × Bool))

def build : Owner → Catalog
  | .first xs => .first (.build xs)
  | .last xs => .last (.build xs)

def Matches : Catalog → Owner → Prop
  | .first d, .first xs => d.Agrees xs
  | .last d, .last xs => d.Agrees xs
  | _, _ => False

theorem matches_build (s : Owner) : Matches (build s) s := by
  cases s <;> exact Directory.agrees_build _

def project (v : Catalog) (k : Key) : Owner :=
  match v with
  | .first d => .first (d.find k).toList
  | .last d => .last (d.find k).toList

def extend (period : Nat) (v : Catalog) (q : Record Program) : Catalog :=
  match v with
  | .first d => .first (d.add period q)
  | .last d => .last (d.add period (History.evaluate (fun _ => false) q))

variable {v : Catalog} {s : Owner}

theorem Matches.project_eq (h : Matches v s) (k : Key) :
    project v k = Warm.one (Warm.load .linear s) k := by
  cases v <;> cases s <;> simp only [Matches] at h
  all_goals simp only [project,h k,Warm.one,Warm.load,load,Rows.find]

theorem Matches.read (h : Matches v s) (k : Key) : inspect (project v k) k = inspect s k := by
  obtain ⟨g,e⟩ := Warm.load_ok .linear s
  rw [h.project_eq,g.read,e]

theorem Matches.offer (h : Matches v s) (q : Record Program) (w : Shared.Packet) :
    let a := Action.offer ⟨q,w,.complete⟩
    (step (project v q.key) a).1 = (step s a).1 := by
  obtain ⟨g,e⟩ := Warm.load_ok .linear s
  dsimp only
  rw [h.project_eq,g.offer q w,e]

theorem Matches.extend (h : Matches v s) (period : Nat) (q : Record Program) (w : Shared.Packet)
    (pub : Bank.writes (step s (.offer ⟨q,w,.complete⟩)).1) :
    Matches (Restart.extend period v q) (step s (.offer ⟨q,w,.complete⟩)).2 := by
  obtain ⟨g,e⟩ := Warm.load_ok .linear s
  have p := g.keep (.offer q w) .complete
  simp only [Warm.keep,Bank.Command.action,e,pub,ite_true,Warm.Tracks] at p
  rw [← p.2]
  cases v <;> cases s <;> simp only [Matches] at h
  all_goals exact h.add period _

end StyleRepair.Publication.Restart
