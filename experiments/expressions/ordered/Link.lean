import Installation
import Cache
namespace NamedTrial
open ScopedFamily Installed AuthorText Ordered

structure Link (n : Nat) (e : user_Expr (Vars n)) where
  tree : Tree n
  matchesSource : e = encode tree
  job : Job n
  needs : Book → Prop
  sound : ∀ {book}, needs book → ∀ {A : Type} (f : Nat → A) z op, Sound f z op book tree job

variable {n : Nat} {x y : user_Expr (Vars n)} {b : user_Expr (Vars (n+1))}

def input (i : Bool) : Link 0 (user_ref Bool i) :=
  ⟨.input i,rfl,fun u s => (s,u i),fun _ => True,
    fun {_} _ {_} _ _ _ _ _ _ g env => ⟨g,fun h => h,env i⟩⟩

def here (n : Nat) : Link (n+1) (user_here (Vars n)) :=
  ⟨.here,rfl,fun u s => (s,u none),fun _ => True,
    fun {_} _ {_} _ _ _ _ _ _ g env => ⟨g,fun h => h,env none⟩⟩

def outer (v : Link n x) : Link (n+1) (user_outer (Vars n) x) :=
  ⟨.outer v.tree,congrArg (user_outer _) v.matchesSource,
    fun u => v.job (fun i => u (some i)),v.needs,
    fun {_} a {_} f z op s u w g env =>
      v.sound a f z op s (fun i => u (some i)) (fun i => w (some i)) g (fun i => env (some i))⟩

def cat (v : Link n x) (w : Link n y) : Link n (user_cat (Vars n) x y) :=
  ⟨.cat v.tree w.tree,congrArg₂ (user_cat _) v.matchesSource w.matchesSource,
    pair v.job w.job,fun book => v.needs book ∧ w.needs book,
    fun {_} a {_} f z op => pair_sound f z op (v.sound a.1 f z op) (w.sound a.2 f z op)⟩

def bind (v : Link n x) (w : Link (n+1) b) : Link n (user_local (Vars n) x b) :=
  ⟨.bind v.tree w.tree,congrArg₂ (user_local _) v.matchesSource w.matchesSource,
    localJob v.job w.job,fun book => v.needs book ∧ w.needs book,
    fun {_} a {_} f z op => local_sound f z op (v.sound a.1 f z op) (w.sound a.2 f z op)⟩

/-- Leave a proof obligation at each named row. Generated theorems
resolve these once per declaration, reusing immediate dependency proofs. -/
def cacheRow (id : Nat) (v : Link n x) : Link n x :=
  ⟨v.tree,v.matchesSource,memo id v.job,
    fun book => book id = ⟨n,v.tree⟩ ∧ v.needs book,
    fun {_} a {_} f z op => Sound.memoize f z op (v.sound a.2 f z op) id a.1⟩
