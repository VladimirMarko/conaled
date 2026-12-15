import Fork
import Applications.Stack.AssemblyCost

namespace Fork
open FirstOrderCompiler SquareKit.Author ScopedSharing StackMachine StackMachine.Assembly
open StackMachine.Traversal (calls calls_compile calls_append)

structure Price where
  instructions : Nat
  dispatches : Nat
  deriving DecidableEq, Repr

def Price.join (l r : Price) : Price :=
  ⟨l.instructions + r.instructions + 8, l.dispatches + r.dispatches + 1⟩

def price (t : Code n) : Price := ⟨(estimate t).size, Ordinary.cost t⟩

theorem price_join (x y : Code n) :
    price (Ordinary.join x y) = (price x).join (price y) := by
  unfold price
  simp only [Ordinary.join, output_size, walk, forks, Price.join]
  congr 1
  omega

inductive Flat (n : Nat) where
  | arg
  | older (v : Var (ctx n) .base)
  | input (v : Var (ctx n) (.prod .base .base)) (right : Bool)
  | join (l r : Flat n)

def Flat.code : Flat n → Code (n+1)
  | .arg => .var .here
  | .older v => .var (.there v)
  | .input v false => .fst (.var (.there v))
  | .input v true => .snd (.var (.there v))
  | .join l r => Ordinary.join l.code r.code

/-- Both prices use one traversal. The first substitutes the seed and the
second projects it from the extended context. -/
def Flat.analyze (seed : Price) : Flat n → Price × Price
  | .arg => (seed,⟨1,0⟩)
  | .older v =>
    let d := Assembly.older v
    (⟨1+d,0⟩,⟨1+(d+1),0⟩)
  | .input v _ =>
    let d := Assembly.older v
    (⟨1+d+1,0⟩,⟨1+(d+1)+1,0⟩)
  | .join l r =>
    let a := l.analyze seed
    let b := r.analyze seed
    (a.1.join b.1,a.2.join b.2)

theorem Flat.correct (p : Code n) (t : Flat n) :
    t.analyze (price p) = (price (substCode p t.code),price t.code) := by
  induction t with
  | arg => rfl
  | older v =>
    change _ = (price (.var v : Code n), _)
    simp only [analyze,code,price,output_size,walk,Assembly.older,forks,Nat.mul_zero,Nat.add_zero]
    rfl
  | input v right =>
    cases right
    · change _ = (price (.fst (.var v) : Code n), _)
      simp only [analyze,code,price,output_size,walk,Assembly.older,forks,Nat.mul_zero,Nat.add_zero]
      rfl
    · change _ = (price (.snd (.var v) : Code n), _)
      simp only [analyze,code,price,output_size,walk,Assembly.older,forks,Nat.mul_zero,Nat.add_zero]
      rfl
  | join l r ih jh =>
    rw [analyze, ih, jh, code, price_join]
    exact congrArg (fun z => (z,_)) (price_join (substCode p l.code) (substCode p r.code)).symm

def forecast (seed : Price) (body : Price × Price) : Choice → Price
  | .inlineSeed => ⟨body.1.instructions + 2, body.1.dispatches + 1⟩
  | .retainSeed => ⟨seed.instructions + 4 + body.2.instructions + 2,
                    seed.dispatches + body.2.dispatches + 1⟩
  | .bindSeed => ⟨seed.instructions + body.2.instructions + 7 + 2,
                  seed.dispatches + body.2.dispatches + 1⟩

def actual (p : Code n) (b : Code (n+1)) (s : Tail) (c : Choice) : Price :=
  let prog := emitFork p b s c
  ⟨prog.instructions,calls prog⟩

theorem retain_calls (p : Code n) (s : Tail) :
    calls (retain p s) = Ordinary.cost p := by
  simp only [retain, calls, calls_append, compileCode, calls_compile, Traversal.charge, Nat.zero_add, Nat.add_zero]
  rfl

theorem exact_price (p : Code n) (b : Flat n) (s : Tail) (c : Choice) :
    forecast (price p) (b.analyze (price p)) c = actual p b.code s c := by
  rw [b.correct]
  unfold actual emitFork
  simp only [Program.instructions_append, calls_append]
  cases c with
  | inlineSeed =>
    rw [block, estimate_size]
    exact congrArg (fun z => Price.mk _ (z+1)) (calls_compile unitMeaning (substCode p b.code) s).symm
  | retainSeed =>
    simp only [block]
    erw [Program.instructions_append, calls_append, retain_instructions, retain_calls,
      estimate_size,estimate_size]
    exact congrArg (fun z => Price.mk _ (Ordinary.cost p+z+1)) (calls_compile unitMeaning b.code s).symm
  | bindSeed =>
    erw [block,estimate_size, let_work]
    simp only [compileCode,calls_compile]
    rfl

def score (weight : Nat) (x : Price) := x.instructions + weight * x.dispatches

def choose (weight : Nat) (p : Code n) (b : Flat n) : Choice :=
  let seed := price p
  let menu := forecast seed (b.analyze seed)
  if score weight (menu .inlineSeed) ≤ score weight (menu .retainSeed) then
    .inlineSeed
  else .retainSeed

theorem best (weight : Nat) (p : Code n) (b : Flat n) (s : Tail) (c : Choice) :
    score weight (actual p b.code s (choose weight p b)) ≤ score weight (actual p b.code s c) := by
  rw [← exact_price, ← exact_price]
  unfold choose
  dsimp only
  have h : score weight (forecast (price p) (b.analyze (price p)) .retainSeed) ≤
      score weight (forecast (price p) (b.analyze (price p)) .bindSeed) := by
    simp only [score,forecast]
    omega
  split <;> cases c <;> omega

end Fork
