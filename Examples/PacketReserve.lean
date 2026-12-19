import Applications.Languages.GrammarReserve
import Examples.PacketMigration

/-! Track two installed transitions using an old phase and an extra tag. -/
namespace PacketReserve
open FiniteGrammar Migration PacketParser PacketParser.Quotient
open GrammarTable PacketReplay PacketMigration SquareKit.FiniteService

def block (x : Image Answer) (n : Nat) (b : Bool) :=
  (CommandDriver.build (emit x.rows) n b).2

def oldView := Mode.branch.view

variable (g h : Grammar Mark) (m : Mode)

def keep := record g oldView h m.view

def act (x y : Image Answer) (s : Nat × Nat) (b : Bool) :=
  ((),advance g oldView h m.view (block x) (block y) s b)

def ready (x y : Image Answer) :=
  compiled (act g h m x y) (fun s => read x none s.1)

theorem prepares {x y : Image Answer}
    (hx : Valid g oldView x) (hy : Valid h m.view y) :
    Square (oracle (oldView ∘ answers g)) (ready g h m x y)
      (Prod.map (keep g h m) id) := by
  apply PacketParser.compile
  · intro u b
    exact congrArg (Prod.mk ()) (update g oldView h m.view (block x) (block y)
      (fun w a => congrArg Prod.snd (step g oldView hx w a))
      (fun w a => congrArg Prod.snd (step h m.view hy w a)) u b)
  · exact fun u => readout g oldView hx u none

def swap (s : (Nat × Nat) × Bool) :=
  save (recover g oldView h m.view s.1,s.2)

theorem planned (before xs ys : List LanguageWitnesses.ParserSession.Request) :
    let x := direct g oldView
    let y := direct h m.view
    let prior := run (ready g h m x y) (keep g h m [],false) before
    let spec := run (oracle (oldView ∘ answers g)) ([],false) before
    let next := stored save restore (service m y)
    let a := next (swap g h m prior.2) xs
    let b := next a.2 ys
    prior.1 = spec.1 ∧
      (a.1 ++ b.1,b.2) =
        Prod.map id (save ∘ Prod.map (code h m.view) id)
          (run (oracle (m.view ∘ answers h)) spec.2 (xs ++ ys)) := by
  have e := cuts (prepares g h m (valid g oldView) (valid h m.view)) ([],false) before
  let t := (run (oracle (oldView ∘ answers g)) ([],false) before).2
  have he : restore (swap g h m (Prod.map (keep g h m) id t)) =
      Prod.map (code h m.view) id t := by
    simp only [swap,saved _,Prod.map,keep,recorded]
  constructor
  · exact congrArg Prod.fst e
  · rw [show (keep g h m [],false) = Prod.map (keep g h m) id ([],false) from rfl,e]
    exact stored_cuts save restore (service m (direct h m.view))
      (square (direct_checked h m)) he xs ys saved

def first (is : List LanguageWitnesses.ParserSession.Request) :=
  run (ready g h m (direct g oldView) (direct h m.view)) (keep g h m [],false) is

theorem retained {k : Nat} (fit : Fits g oldView h m.view k)
    (is : List LanguageWitnesses.ParserSession.Request) :
    let a := first g h m is
    a.2.1.2 < k ∧
    Prod.map id (Prod.map Prod.fst id) a =
      run (service .branch (direct g oldView)) (code g oldView [],false) is := by
  have e := cuts (prepares g h m (valid g oldView) (valid h m.view)) ([],false) is
  have f := cuts (square (direct_checked g .branch)) ([],false) is
  change first g h m is = _ at e
  change run (service .branch (direct g oldView)) (code g oldView [],false) is = _ at f
  simp only [e,f]
  exact ⟨bounded _ _ _ _ fit _,rfl⟩

theorem three :
    Fits (packet false) oldView extension Mode.exact.view 3 ∧
    ¬ Fits (packet false) oldView extension Mode.exact.view 2 := by decide

theorem fork_budget :
    Fits fork oldView fork Mode.branch.view 1 ∧
    Fits fork oldView fork Mode.exact.view 2 ∧
    ¬ Fits fork oldView fork Mode.exact.view 1 := by decide

def pre (w : PacketParser.Word) :=
  first (packet false) extension .exact [.feedChunk w w.length]

theorem three_tags :
    (pre [false]).2 = ((3,1),false) ∧
    (pre [false,false]).2 = ((3,2),false) ∧
    (pre [false,false,false]).2 = ((3,0),false) := by decide

def next (w : PacketParser.Word) :=
  installed (swap (packet false) extension .exact (pre w).2) [.feedChunk [false] 1]

theorem separates :
    next [false] = ([(some (true,true),[],.waiting)],true,3) ∧
      next [false,false,false] = ([(none,[],.waiting)],true,7) := by constructor <;> rfl

example :
    ¬ ∃ (tag : PacketParser.Word → Nat) (read : Nat × Nat → Nat),
      ∀ u, tag u < 2 ∧ read (code (packet false) oldView u,tag u) =
        code extension Mode.exact.view u :=
  fun possible => three.2 ((minimum _ _ _ _ 2).mpr possible)

example (is : List LanguageWitnesses.ParserSession.Request) :
    (first (packet false) extension .exact is).2.1.2 < 3 :=
  (retained (packet false) extension .exact three.1 is).1

example : width (packet false) oldView extension Mode.exact.view = 3 := by
  have le := (fits_iff _ _ _ _ 3).mp three.1
  have gt := mt (fits_iff _ _ _ _ 2).mpr three.2
  omega

example :
    let a := next [false]
    (pre [false]).1 = (run (oracle (oldView ∘ answers (packet false))) ([],false)
      [.feedChunk [false] 1]).1 ∧
    (a.1 ++ (installed a.2 [.finish]).1, (installed a.2 [.finish]).2) =
      Prod.map id (save ∘ Prod.map (code extension Mode.exact.view) id)
        (run (oracle (Mode.exact.view ∘ answers extension)) ([false],false)
          [.feedChunk [false] 1,.finish]) :=
  planned (packet false) extension .exact [.feedChunk [false] 1] [.feedChunk [false] 1] [.finish]

def literal (w : PacketParser.Word) : Grammar Mark := [(w,(true,true))]

theorem current (u w : PacketParser.Word) :
    (Mode.exact.view (answers (literal w) u)).isSome = decide (u = w) := by
  by_cases h : w = u
  · subst w
    simp [Mode.view,Mode.observe,literal,answers]
  · simp [Mode.view,Mode.observe,literal,answers,h,Ne.symm h]

theorem arbitrary (k : Nat) :
    ¬ ∃ tag : PacketParser.Word → Nat, (∀ u, tag u < k) ∧
      ∀ h : Grammar Mark, ∃ read : Nat × Nat → Answer,
        ∀ u, read (code (packet false) oldView u,tag u) = Mode.exact.view (answers h u) := by
  rintro ⟨tag,h,ok⟩
  apply unannounced (packet false) oldView k
  refine ⟨tag,h,fun w => ?_⟩
  obtain ⟨read,e⟩ := ok (literal w)
  exact ⟨fun s => (read s).isSome, fun u => (congrArg Option.isSome (e u)).trans (current u w)⟩

end PacketReserve
