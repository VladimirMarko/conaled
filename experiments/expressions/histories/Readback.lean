import Recovery

/-! A canonical representative at the ordered fold instance. -/
namespace HistoryReadback
open Histories Branches

def path : List Bool → Bool → {n : Nat} → P n
  | [], b, _ => .pure b
  | a::w, b, _ => .seq (.emit a) (path w b)

def listCode : Runs → P 0
  | [] => .fail
  | (w,b)::xs => .alt (path w b) (listCode xs)

theorem run_path (w : List Bool) (b : Bool) (v : Fin n → Bool) :
    run full (path w b) v = [(w,b)] := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    simp only [path,run,joinRuns,full,List.flatMap_cons,ih,List.map_cons,List.map_nil]
    rfl

theorem run_listCode (xs : Runs) : run full (listCode xs) Fin.elim0 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨w,b⟩
    rw [listCode,run,run_path,ih]
    rfl

def quoteRuns (p : Experiment) := listCode (raw p)

theorem correct (p : Experiment) (g : Generated p) :
    encode (quoteRuns p) Fin.elim0 = p := by
  apply (eq_iff _ p (generated _ _) g).mpr
  rw [run_raw,quoteRuns,run_listCode]

theorem fixed_iff (p : Experiment) : encode (quoteRuns p) Fin.elim0 = p ↔ Generated p := by
  refine ⟨fun h => ?_,correct p⟩
  exact (generated_iff p).mpr ⟨_,h⟩

def normalize (p : P 0) := listCode (run full p Fin.elim0)

theorem normal_iff (p : P 0) : normalize p = p ↔ ∃ xs, listCode xs = p := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨xs,rfl⟩
    rw [normalize,run_listCode]

theorem normalize_idem (p : P 0) : normalize (normalize p) = normalize p :=
  (normal_iff _).mpr ⟨_,rfl⟩

theorem canonical (p q : P 0) : normalize p = normalize q ↔
    encode p Fin.elim0 = encode q Fin.elim0 := by
  rw [eq_iff _ _ (generated _ _) (generated _ _),run_raw,run_raw]
  refine ⟨fun h => ?_, fun h => congrArg listCode h⟩
  have e := congrArg (fun t => run full t Fin.elim0) h
  rwa [normalize,normalize,run_listCode,run_listCode] at e

def compare (p q : Experiment) : Bool := decide (raw p = raw q)

theorem compare_iff (p q : Experiment) (hp : Generated p) (hq : Generated q) :
    compare p q = true ↔ p = q := by
  rw [eq_iff _ _ hp hq, compare, decide_eq_true_eq]

end HistoryReadback
