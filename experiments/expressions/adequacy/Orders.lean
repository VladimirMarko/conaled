import Promises
import Source

set_option autoImplicit false
set_option warningAsError true
namespace Promises
open Segment

structure Packet where
  x : Word
  y : Word
  z : Word
  deriving Repr

def size (i : Packet) := i.z.length + (i.x.length + i.y.length)
def Fits (cap : Nat) (i : Packet) : Prop := size i ≤ cap
def run (e : Expr) (i : Packet) := e.word i.x i.y i.z

/-- The promise is stated over every factor window, including overflow. -/
def Windows (e : Expr) (i : Packet) (w : Word) : Prop :=
  ∀ s, read s w = e.summary s (read s i.x) (read s i.y) (read s i.z)

theorem reflect (e : Expr) (i : Packet) (w : Word) :
    Windows e i w ↔ w = run e i := by
  unfold Windows run
  simp only [Expr.square, all_windows]

def Conserves (i : Packet) (w : Word) : Prop := w.length = size i

/-- A consumer can recover the fields by reading offsets. -/
def Fields (i : Packet) (w : Word) : Prop :=
  w.take i.z.length = i.z ∧
  (w.drop i.z.length).take i.x.length = i.x ∧
  (w.drop i.z.length).drop i.x.length = i.y

theorem fields_iff (i : Packet) (w : Word) :
    Fields i w ↔ w = run requested i := by
  change _ ↔ w = i.z ++ (i.x ++ i.y)
  constructor
  · rintro ⟨z,x,y⟩
    have suffix := List.take_append_drop i.x.length (w.drop i.z.length)
    rw [x,y] at suffix
    have full := List.take_append_drop i.z.length w
    rw [z,← suffix] at full
    exact full.symm
  · rintro rfl
    simp [Fields]

theorem checks (cap : Nat) :
    Implements (Fits cap) (Windows requested) (run requested) ∧
    Ensures (Fits cap) (Windows requested) Fields ∧
    Ensures (Fits cap) Fields Conserves := by
  refine ⟨fun i _ => (reflect ..).mpr rfl,
    fun i _ w h => (fields_iff ..).mpr ((reflect ..).mp h),?_⟩
  intro i _ w h
  rw [(fields_iff ..).mp h]
  simp [Conserves,size,run,requested,Expr.word,Expr.fold]

def swapped : Expr := .app .c (.app .b .a)

/-- A compiler square and even every window of the wrong contract agree. -/
theorem attached (cap : Nat) :
    Implements (Fits cap) (Windows swapped) (run swapped) ∧
    Ensures (Fits cap) (Windows swapped) Conserves := by
  refine ⟨fun i _ => (reflect ..).mpr rfl,?_⟩
  intro i _ w h
  rw [(reflect ..).mp h]
  simp [Conserves,size,run,swapped,Expr.word,Expr.fold,Nat.add_comm]

theorem compiled (k : Provider) (s : Word) (i : Packet) :
    execute k swapped s (read s i.x) (read s i.y) (read s i.z) [] () =
      (read s (run swapped i),()) :=
  projected k swapped s i.x i.y i.z [] ()

def sample : Packet := ⟨[false],[true],[]⟩

theorem violation :
    Fits 2 sample ∧ Windows swapped sample [true,false] ∧
    ¬ Fields sample [true,false] := by
  rw [reflect,fields_iff]
  exact ⟨by unfold Fits; decide,rfl,by decide⟩

theorem permissive :
    Covered (Fits 2) Conserves ∧ ¬ Ensures (Fits 2) Conserves Fields ∧
    ¬ ∃! w, Conserves sample w := by
  have a := (attached 2).2 _ violation.1 _ violation.2.1
  have b := checks 2
  have valid := (implements (implements b.1 b.2.1).2 b.2.2).2
  refine ⟨fun i hi => ⟨_, valid i hi⟩,
    fun h => violation.2.2 (h _ violation.1 _ a),?_⟩
  rintro ⟨w,_,h⟩
  have eq := (h _ a).trans (h _ (valid _ violation.1)).symm
  exact violation.2.2 ((fields_iff ..).mpr eq)

theorem lost (cap : Nat) :
    Ensures (Fits cap) (fun i => Set.image List.length {w | Windows swapped i w})
      (fun i => Set.image List.length {w | Fields i w}) := by
  rintro i hi _ ⟨w,hw,rfl⟩
  have h := (implements (checks cap).1 (checks cap).2.1).2 i hi
  exact ⟨_,h, ((checks cap).2.2 i hi _ h).trans ((attached cap).2 i hi _ hw).symm⟩

theorem impossible :
    Ensures (Fits 2) (fun _ _ => False) Fields ∧
    ¬ Covered (Fits 2) (fun _ (_ : Word) => False) :=
  ⟨fun _ _ _ h => h.elim,fun h => (h _ violation.1).elim fun _ e => e⟩

theorem vacuous :
    Covered (fun _ : Packet => False) (fun _ (_ : Word) => False) ∧
    Ensures (fun _ => False) (Windows swapped) Fields :=
  ⟨fun _ h => h.elim,fun _ h => h.elim⟩

end Promises
