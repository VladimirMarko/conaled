import Tables

/-! Weak König’s lemma with a binary set path or a function graph. -/
namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

attribute [local simp] all ex conj disj imp equiv not sets some_set functions
  holds_less holds_mem holds_seq holds_same holds_call Arg.val Binary.run
  var zero one pairOf nth

def binary (s : Fin n) : Form m n :=
  seq (var s) ⋏ (∀¹ (less (var 0) (var s.succ).len 🡒
    (same (nth (var s.succ) (var 0)) zero ⋎ same (nth (var s.succ) (var 0)) one)))

theorem binary_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (s : Fin n) :
    Holds S v (binary s) ↔ IsBinarySeq (v s) := by simp [binary, IsBinarySeq]

/-- Check the sequence premise before using the entrywise test for a prefix. -/
def tree (i : Fin m) : Form m n :=
  (∀¹ (mem i (var 0) 🡒 binary 0)) ⋏
  (∀¹ ∀¹ (mem i (var 1) 🡒 seq (var 0) 🡒
    (∼(less (var 1).len (var 0).len) ⋏
      (∀¹ (less (var 0) (var 1).len 🡒
        same (nth (var 1) (var 0)) (nth (var 2) (var 0))))) 🡒 mem i (var 0)))

theorem tree_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (i : Fin m) :
    Holds S v (tree i) ↔ IsBinaryTree (S i) := by
  simp [tree, binary_iff]
  constructor
  · rintro ⟨h, g⟩
    refine ⟨⟨fun s hs => (h s hs).1, ?_⟩, h⟩
    intro s hs t ht hts
    obtain ⟨hl, he⟩ := ((ht.subset_iff (h s hs).1).mp hts)
    exact g s t hs ht hl he
  · intro h
    exact ⟨h.2, fun s t hs ht hl he => h.1.2 s hs t ht
      ((ht.subset_iff (h.1.1 s hs)).mpr ⟨hl, he⟩)⟩

/-- Unbounded codes, as in revmat’s definition of an infinite tree. -/
def unbounded (i : Fin m) : Form m n :=
  ∀¹ ∃¹ (mem i (var 0) ⋏ less (var 1) (var 0))

theorem unbounded_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (i : Fin m) :
    Holds S v (unbounded i) ↔ IsInfinite (S i) := by simp [unbounded, IsInfinite]

def path (t x : Fin m) : Form m n :=
  ∀¹ ∃¹ (mem t (var 0) ⋏ same (var 0).len (var 1) ⋏
    (∀¹ (less (var 0) (var 2) 🡒 (same (nth (var 1) (var 0)) one 🡘 mem x (var 0)))))

theorem path_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (t x : Fin m) :
    Holds S v (path t x) ↔ IsPath (S t) (S x) := by simp [path, IsPath]

def funPath (t f : Fin m) : Form m n :=
  ∀¹ ∃¹ (mem t (var 0) ⋏ same (var 0).len (var 1) ⋏
    (∀¹ (less (var 0) (var 2) 🡒 call f (var 0) (nth (var 1) (var 0)))))

theorem funPath_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (t : Fin (m+1))
    (f : 𝔐.N → 𝔐.N) :
    Holds (Model.graph f :> S) v (funPath t 0) ↔ IsFunPath ((Model.graph f :> S) t) f := by
  simp [funPath, IsFunPath]

theorem closed (𝔐 : Model) (p : Form 0 0) : 𝔐.Models p ↔ Holds (𝔐 := 𝔐) ![] ![] p := by
  rfl

def someFun (p : Form (m+1) n) : Form m n := ∃² (total 0 ⋏ p)

theorem some_functions (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (p : Form (m+1) n) :
    Holds S v (someFun p) ↔ ∃ f ∈ 𝔐.funs, Holds (Model.graph f :> S) v p := by
  simp only [someFun, some_set, conj]
  constructor
  · rintro ⟨X, hx, ht, hp⟩
    obtain ⟨f, hf, he⟩ := (graph_total _ _ _ hx).mp ht
    change Model.graph f = X at he
    exact ⟨f, hf, he.symm ▸ hp⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨_, hf, (graph_total _ _ _ hf).mpr ⟨f, hf, rfl⟩, h⟩

def weak : Form 0 0 := ∀² (tree 0 🡒 unbounded 0 🡒 (∃² path 1 0))

def weakFun : Form 0 0 := ∀² (tree 0 🡒 unbounded 0 🡒 someFun (funPath 1 0))

theorem weak_iff (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models weak ↔ WKL 𝔐 := by
  simp [closed, weak, tree_iff, unbounded_iff, path_iff, WKL]

theorem weakFun_iff (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models weakFun ↔ WKLFun 𝔐 := by
  simp [closed, weakFun, tree_iff, unbounded_iff, some_functions, funPath_iff, WKLFun]

end ReverseMath.Monitor.Sentences
