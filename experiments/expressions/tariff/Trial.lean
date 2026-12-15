import Prepare

namespace Fork
open FirstOrderCompiler SquareKit.Author ScopedSharing StackMachine StackMachine.Assembly

def cells : Ty → Nat
  | .unit => 0
  | .base => 1
  | .prod a b => cells a + cells b

def peak : {a : Ty} → {s : Tail} → Program Ops a s b t → Nat × Nat
  | a,s,.nil => (s.length, cells a + (s.map cells).sum)
  | a,s,.cons _ p =>
    let k := peak p
    (max s.length k.1, max (cells a + (s.map cells).sum) k.2)

def seed : Code 0 := Ordinary.join xref (secondArg binarySig)

def many : Nat → Flat 0
  | 0 => .join .arg .arg
  | k+1 => .join (many k) (.input .here false)

def stats (p : Code n) (b : Flat n) (c : Choice) :=
  (actual p b.code [] c, peak (emitFork p b.code [] c))

def contest (p : Code n) (b : Flat n) :=
  [Choice.inlineSeed,.retainSeed,.bindSeed].map (stats p b)

#eval contest seed (many 7)
#eval contest seed (many 6)
#eval contest xref (many 0)
#eval contest seed (.input .here true)
#eval contest seed (many 0)
#eval [0,1,2].map fun w => choose w seed (many 7)
#eval price (Ordinary.localH AuthorText.user_active seed (many 7).code)

def deep : Flat 8 :=
  let a : Var (ctx 8) .base := .there (.there .here)
  .join .arg (.join (.older a)
    (.join (.older (.there (.there (.there .here))))
    (.join .arg
    (.join (.older (.there (.there (.there (.there .here)))))
    (.join (.older (.there (.there (.there (.there (.there .here))))))
    (.join (.older (.there (.there (.there (.there (.there (.there .here)))))))
      (.older (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))

def near : Code 8 := Ordinary.join (.var .here) (.var (.there .here))
#eval contest near deep

def mixed : ScopedFamily.Recipe := .pair (.body .seed) .seed
def constant : Flat 0 := .input .here true

example : needed false mixed = true := rfl
example : needed false SuppliedLaw.plan.action = false := rfl

def mixedCode : Code 0 := fromRecipe mixed xref constant.code

def sentry : Tail := [.base]
def saved : Stack Word sentry := ([false,true],())
def observe (t : Program Ops (context (ctx 0)) sentry .base sentry) :=
  run (binaryMeaning Word appendWord) t (((),[false],[true]),saved)

example : observe (compileCode mixedCode sentry) = ([true,false],saved) := rfl
example : observe (selectFork 0 (fun _ => xref) constant sentry) = ([true,true],saved) := rfl

def oneStep (s : Tail) :=
  (compileCode xref s).append ((finish s).append (finish s))

example : price (Ordinary.join (Ordinary.join xref xref) (Ordinary.join xref xref)) = ⟨32,3⟩ := rfl
example : price (loop xref double 1) = ⟨36,2⟩ := rfl
example : (oneStep []).instructions = 6 := rfl

theorem run_oneStep {A : Type} (f : A → A → A) (x y : A) (s : Tail) (z : Stack A s) :
    run (binaryMeaning A f) (oneStep s) (((),x,y),z) =
      (val f (loop xref double 1) ((),x,y),z) := rfl

example : Traversal.calls (oneStep []) = 2 := rfl
example : stats seed (many 7) .inlineSeed = (⟨104,11⟩,9,13) := by decide +kernel
example : stats seed (many 7) .retainSeed = (⟨105,10⟩,8,13) := by decide +kernel
example : choose 0 seed (many 7) = .inlineSeed := rfl
example : choose 1 seed (many 7) = .inlineSeed := rfl
example : choose 2 seed (many 7) = .retainSeed := rfl
example : choose 2 near deep = .retainSeed := rfl
example : choose 0 near deep = .inlineSeed := rfl
example : choose 2 xref (many 0) = .inlineSeed := rfl

#eval costs seed (many 7)
#eval costs near deep
#eval costs seed (many 0)
#eval costs xref (many 0)
#eval costs seed constant

def expensive : Nat → Code 0
  | 0 => xref
  | k+1 => twice (expensive k)

#eval costs (expensive 32) (many 0)
#eval contest (expensive 32) (many 0)
example : discovery (fun _ => expensive 1000000) constant = 2 := rfl
example : (selectFork 0 (fun _ => expensive 1000000) constant []).instructions = 4 := rfl

/-- Binding both the seed and the common result with source lets. -/
def source (p : Code n) (b : Code (n+1)) : Code n := twice (.letE p b)

theorem source_value {A : Type} (f : A → A → A) (p : Code n) (b : Code (n+1))
    (ρ : Val A (context (ctx n))) :
    val f (source p b) ρ = val f (Ordinary.localH AuthorText.user_active p b) ρ := by
  rw [Ordinary.value _ AuthorText.user_activeLaw]
  rfl

example : price (source seed (many 7).code) = ⟨123,10⟩ := by decide +kernel

/-- Two calls at the same body site with different arguments. -/
def different : ScopedFamily.Recipe := .pair (.body .seed) (.body (.body .seed))

example : different.eval appendWord [false] (· ++ [true]) =
    [false,true,false,true,true] := rfl

example : SuppliedLaw.plan.action.eval appendWord [false] (· ++ [true]) =
    [false,true,false,true] := rfl

example (s : Tail) :
    let prog := selectFork 2 (fun _ => seed) (many 7) s
    score 2 ⟨prog.instructions,Traversal.calls prog⟩ ≤ score 2 (actual seed (many 7).code s .inlineSeed) :=
  live_best 2 seed (many 7) s rfl .inlineSeed

example (f : Word → Word → Word) (x y z : Word) :
    SuppliedLaw.plan.action.eval f x (fun _ => z) = SuppliedLaw.plan.action.eval f y (fun _ => z) :=
  independent (readsArg := false) f (fun _ => z) x y (fun _ _ _ => rfl) _ rfl

end Fork
