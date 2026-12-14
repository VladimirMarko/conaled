import LKMonitor
import RichReversal

/-! Inspect a total code by four components. Both graphs use this same dispatch. -/

namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

def plus (z x y : Fin n) : Form m n := eqFormula #z (.func Language.ORing.Func.add ![#x, #y])

omit [RCA₀ 𝔐] in
theorem plus_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (z x y : Fin n) :
    Holds S v (plus z x y) ↔ v z = v x + v y := by
  rw [Holds, plus, eval_eqFormula]
  rfl

/-- Pairing is onto three times, including at nonstandard inputs. -/
theorem codes (p : 𝔐.N → Prop) :
    (∀ t x a b, p ⟪t,⟪x,⟪a,b⟫⟫⟫) ↔ ∀ c, p c := by
  refine ⟨fun h c => ?_, fun h _ _ _ _ => h _⟩
  simpa only [pair_unpair] using h (π₁ c) (π₁ (π₂ c)) (π₁ (π₂ (π₂ c))) (π₂ (π₂ (π₂ c)))

def select (p a b : Form m n) := (p ⋏ a) ⋎ ((∼p) ⋏ b)

omit [RCA₀ 𝔐] in
theorem select_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (p a b : Form m n) :
    Holds S v (select p a b) ↔ branch (Holds S v p) (Holds S v a) (Holds S v b) := by
  simp only [select, disj, conj, Sentences.not, branch]

/-- Every tag except 0 through 4 denotes bounded until. -/
def dispatch (t : Fin n) (old atom flip shift both wait : Form m n) : Form m n :=
  select (same (var t) zero) old <|
  select (same (var t) one) atom <|
  select (same (var t) one.next) flip <|
  select (same (var t) one.next.next) shift <|
  select (same (var t) one.next.next.next) both wait

theorem dispatch_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (t : Fin n)
    (o a f s b w : Form m n) :
    Holds S v (dispatch t o a f s b w) ↔
      branch (v t = 0) (Holds S v o) (branch (v t = 1) (Holds S v a)
        (branch (v t = 2) (Holds S v f) (branch (v t = 3) (Holds S v s)
          (branch (v t = 4) (Holds S v b) (Holds S v w))))) := by
  simp [dispatch, select_iff, holds_same, var, one, zero, Arg.val]
  norm_num

theorem portable_select {p a b : Form m n} (hp : Portable p) (ha : Portable a)
    (hb : Portable b) : Portable (select p a b) :=
  Portable.disj (Portable.conj hp ha) (Portable.conj (Portable.neg hp) hb)

theorem portable_dispatch (t : Fin n) {o a f s b w : Form m n}
    (ho : Portable o) (ha : Portable a) (hf : Portable f) (hs : Portable s)
    (hb : Portable b) (hw : Portable w) : Portable (dispatch t o a f s b w) :=
  portable_select (Portable.same _ _) ho <| portable_select (Portable.same _ _) ha <|
    portable_select (Portable.same _ _) hf <| portable_select (Portable.same _ _) hs <|
    portable_select (Portable.same _ _) hb hw

theorem portable_plus (z x y : Fin n) : Portable (m := m) (plus z x y) := Portable.rel _ _

end ReverseMath.Monitor.Rich.Logic
