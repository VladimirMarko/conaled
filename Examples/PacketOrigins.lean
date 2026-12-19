import Examples.PacketReplay
import SquareKit.FirstOrderContext

/-! Derive origin labels before expansion. Keep the selected source
position through reversed storage and compilation of the command driver. -/
namespace PacketOrigins
open PacketParser FiniteGrammar GrammarTable SquareKit.FiniteService

inductive Slot where
  | bound
  | outer (parameter : Bool)
  deriving Repr, DecidableEq

structure Rule where
  word : PacketParser.Word
  branch : Bool
  argument : Slot
  deriving Repr, DecidableEq

abbrev Source := List (Option Rule)

structure Origin where
  position : Nat
  slot : Slot
  alternate : Bool
  deriving Repr, DecidableEq

abbrev Event := Mark × Origin

def value (env : Bool → Bool) (localValue : Bool) : Slot → Bool
  | .bound => localValue
  | .outer i => env i

/-- An omitted rule has an empty group. Each active rule generates a
preferred and an alternate witness, retaining its old source position. -/
def group (env : Bool → Bool) (x : Bool) : Option Rule × Nat → Grammar Event
  | (none,_) => []
  | (some r,n) =>
    let a := value env x r.argument
    [(r.word, (r.branch,a), ⟨n,r.argument,false⟩),
     (r.word, (r.branch,!a), ⟨n,r.argument,true⟩)]

def expand (rs : Source) (env : Bool → Bool) (x : Bool) :=
  rs.zipIdx.flatMap (group env x)

/-- Direct request against the source. -/
def selected (env : Bool → Bool) (x : Bool) (w : PacketParser.Word) :
    List (Option Rule × Nat) → Option Event
  | [] => none
  | (none,_) :: rs => selected env x w rs
  | (some r,n) :: rs =>
    if r.word = w then some ((r.branch,value env x r.argument),⟨n,r.argument,false⟩)
    else selected env x w rs

theorem expansion (env : Bool → Bool) (x : Bool) (w : PacketParser.Word)
    (rs : List (Option Rule × Nat)) :
    (answers (rs.flatMap (group env x)) w).head? = selected env x w rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨_|r,n⟩ := r
    · exact ih
    · by_cases e : r.word = w <;> simp [group,selected,e,answers] at ih ⊢
      exact ih

def store (rs : Source) (env : Bool → Bool) (x : Bool) := (expand rs env x).reverse

theorem reversed (g : Grammar Event) (w : PacketParser.Word) :
    (answers g.reverse w).getLast? = (answers g w).head? := by
  simp [answers,List.filterMap_reverse]

def image (rs : Source) (env : Bool → Bool) (x : Bool) :=
  direct (store rs env x) List.getLast?

def service (data : Image (Option Event)) :=
  compiled (CommandDriver.build (emit data.rows)) (read data none)

theorem histories (rs : Source) (env : Bool → Bool) (x : Bool)
    (is : List LanguageWitnesses.ParserSession.Request) :
    run (service (image rs env x)) ((image rs env x).start,false) is =
      Prod.map id (Prod.map (code (store rs env x) List.getLast?) id)
        (run (oracle (fun w => selected env x w rs.zipIdx)) ([],false) is) := by
  let g := store rs env x
  have h := valid g List.getLast?
  refine cuts (q := service (image rs env x)) (f := Prod.map (code g List.getLast?) id)
    ?_ ([],false) is
  apply PacketParser.compile
  · exact step _ _ h
  · intro w
    exact (readout _ _ h w none).trans ((reversed (expand rs env x) w).trans
      (expansion env x w _))

def compact (e : Event) := (e.1,e.2.position)

def restore (rs : Source) (v : Mark × Nat) : Option Event := do
  let some r ← rs[v.2]? | none
  return (v.1,⟨v.2,r.argument,false⟩)

theorem small (rs : Source) (env : Bool → Bool) (x : Bool) (w : PacketParser.Word) :
    ((selected env x w rs.zipIdx).map compact).bind (restore rs) =
      selected env x w rs.zipIdx := by
  suffices ∀ ys : List (Option Rule × Nat), ys ⊆ rs.zipIdx →
      ((selected env x w ys).map compact).bind (restore rs) = selected env x w ys from
    this _ (fun _ h => h)
  intro ys
  induction ys with
  | nil => intro; rfl
  | cons a ys ih =>
    intro sub
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨_|r,i⟩ := a
    · exact tail
    · have hit : rs[i]? = some (some r) :=
        List.mem_zipIdx_iff_getElem?.mp (sub (List.mem_cons_self ..))
      by_cases h : r.word = w
      · simp [selected,h,compact,restore,hit]
      · simpa only [selected,ite_eq_right h] using tail

def original (i : Slot) : Source :=
  [some ⟨[true,false],false,.outer false⟩,none,some ⟨[true,false],true,i⟩]

def shifted : Source := none :: original (.outer false)

theorem project (t : Bool) (x : Bool) :
    ((expand (original (.outer false)) (fun _ => t) x).map
      (fun p => (p.1,p.2.1))) = PacketParser.Quotient.packet t := rfl

theorem same_outputs (env : Bool → Bool) (x : Bool) (w : PacketParser.Word) :
    (selected env x w shifted.zipIdx).map Prod.fst =
      (selected env x w (original (.outer false)).zipIdx).map Prod.fst := by
  by_cases h : [true,false] = w <;> simp [selected,shifted,original,List.zipIdx_cons,h]

theorem matched (t x : Bool) (w : PacketParser.Word) :
    (selected (fun _ => t) x w (original (.outer false)).zipIdx).map Prod.fst = ordinary t w := by
  rw [selection]
  by_cases h : [true,false] = w
  · subst w
    rfl
  · simp [selected,original,List.zipIdx_cons,h,chosen,successes,Ne.symm h]

def compactImage (rs : Source) (env : Bool → Bool) (x : Bool) :=
  direct (store rs env x) (fun es => es.getLast?.map compact)

theorem restored (rs : Source) (env : Bool → Bool) (x : Bool) (w : PacketParser.Word) :
    let view := fun es : List Event => es.getLast?.map compact
    (read (compactImage rs env x) none (code (store rs env x) view w)).bind (restore rs) =
      selected env x w rs.zipIdx := by
  intro view
  rw [compactImage,readout _ view (valid _ _)]
  unfold view store
  rw [reversed,expand,expansion,small]

example :
    (store (original (.outer false)) id true).head?.map Prod.snd ≠
    selected id true [true,false] (original (.outer false)).zipIdx := by decide

def erase (g : Grammar Event) : Grammar Mark := g.map (fun p => (p.1,p.2.1))

theorem erased_too_soon :
    ¬ ∃ recover : Grammar Mark → Option Event, ∀ rs : Source,
        recover (erase (expand rs id true)) = selected id true [true,false] rs.zipIdx := by
  rintro ⟨f,h⟩
  have e : erase (expand shifted id true) = erase (expand (original (.outer false)) id true) := rfl
  have ne : selected id true [true,false] shifted.zipIdx ≠
      selected id true [true,false] (original (.outer false)).zipIdx := by decide
  exact ne ((h shifted).symm.trans ((congrArg f e).trans (h _)))

theorem image_loss :
    ¬ ∃ recover : Image (Option Event) → Grammar Event, ∀ rs : Source,
        recover (image rs id true) = store rs id true := by
  rintro ⟨f,h⟩
  have e : image (original .bound) id true = image (original (.outer true)) id true := by decide
  have ne : store (original .bound) id true ≠ store (original (.outer true)) id true := by decide
  exact ne ((h _).symm.trans ((congrArg f e).trans (h _)))

example :
    (store (original (.outer false)) id true).length = 4 ∧
    (image (original (.outer false)) id true).outputs.length = 4 ∧
    ((image (original (.outer false)) id true).outputs.filter Option.isSome).length = 1 :=
  by decide

open FirstOrderCompiler

def EmptyOp (_ _ : Ty) := Empty

def meaning {a b : Ty} (p : EmptyOp a b) : Val Bool a → Val Bool b := nomatch p

abbrev Outer : Ctx := [.base,.base]

def argument : Bool → Term EmptyOp Outer .base
  | false => .var (.there .here)
  | true => .var .here

def assignment (i : Bool) : Term.Sub EmptyOp [.base] Outer
  | _, .here => argument i
  | _, .there v => nomatch v

/-- The hole is one binder outside the local value. -/
def hole : Term EmptyOp [.base,.base] .base := .var (.there .here)

def fill : Slot → Term EmptyOp (.base :: Outer) .base
  | .bound => .var .here
  | .outer i => hole.subst (Term.liftSub (assignment i))

theorem fill_value (env : Bool → Bool) (x : Bool) (s : Slot) :
    eval meaning (fill s) ((((),env false),env true),x) = value env x s := by
  cases s with
  | bound => rfl
  | outer i => cases i <;> rfl

def repair (i : Bool) (x : Bool) (env : Bool → Bool) :=
  eval meaning (fill (.outer i)) ((((),env false),env true),x)

theorem clean (i : Bool) (x : Bool) (env : Bool → Bool) :
    repair i x env = eval meaning (argument i) (((),env false),env true) := by
  cases i <;> rfl

def one (s : Slot) : Source := [some ⟨[true,false],false,s⟩]

def focus (s : Slot) (env : Bool → Bool) (x : Bool) :=
  selected env x [true,false] (one s).zipIdx

theorem repaired (env : Bool → Bool) (x i : Bool) :
    focus (.outer i) env x = some ((false,repair i x env),⟨0,.outer i,false⟩) := by
  rw [repair,fill_value]
  rfl

example : focus .bound id true ≠ focus (.outer false) id true ∧
    (focus .bound id false).map Prod.fst = (focus (.outer false) id false).map Prod.fst ∧
    focus .bound id false ≠ focus (.outer false) id false := by decide

example : (compact <$> focus (.outer false) id false).bind (restore shifted) = none := by decide

/-- A call site asks for one designated outer argument. Checking the
declared source slot also rejects coincidences at the current input. -/
inductive Finding where
  | clean
  | capture
  | reassigned (fromParameter : Bool)
  deriving DecidableEq, Repr

def diagnose (i : Bool) : Slot → Finding
  | .bound => .capture
  | .outer j => if i = j then .clean else .reassigned j

def patchSlot (i : Bool) (s : Slot) :=
  if diagnose i s = .clean then s else Slot.outer i

theorem patch_target (i : Bool) (s : Slot) : patchSlot i s = .outer i := by
  cases s with
  | bound => rfl
  | outer j => by_cases h : i = j <;> simp [patchSlot,diagnose,h]

theorem patch_correct (i : Bool) (s : Slot) (env : Bool → Bool) (x : Bool) :
    focus (patchSlot i s) env x = some ((false,env i),⟨0,.outer i,false⟩) := by
  have e := patch_target i s
  rw [e,repaired,clean]
  cases i <;> rfl

example : diagnose false .bound = .capture ∧
    diagnose false (.outer true) = .reassigned true ∧
    diagnose false (.outer false) = .clean := by decide

theorem patched_execution (env : Bool → Bool) (i : Bool) (s : Slot)
    (binder : Term EmptyOp Outer .base) (tail : List Ty) (z : StackMachine.Stack Bool tail) :
    StackMachine.run meaning
      (StackMachine.compileCode (.letE binder (fill (patchSlot i s))) tail)
      ((((),env false),env true),z) = (env i,z) := by
  rw [StackMachine.compileCode_correct,eval,fill_value]
  have e := patch_target i s
  rw [e]
  rfl

/-- The stale index still names an active rule. Restoring the old
mark with the new slot gives a plausible but incorrect combination. -/
example :
    let stale := (compact <$> focus (.outer false) id true).bind (restore (one .bound))
    stale = some ((false,false),⟨0,.bound,false⟩) ∧ stale ≠ focus .bound id true := by
  decide

/-- When the source intent is missing, equal observations can leave
both outer assignments possible. -/
example :
    (focus (.outer false) (fun _ => true) false).map Prod.fst =
      (focus (.outer true) (fun _ => true) false).map Prod.fst ∧
    focus (.outer false) (fun _ => true) false ≠ focus (.outer true) (fun _ => true) false :=
  by decide

end PacketOrigins
