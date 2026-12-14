import RichRead
import RichWidth

/-! Bind the rich graphs first. This leaves precisely the old two slots in the client. -/
namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

/-- Some pair of simple graphs underlies these two rich graphs. -/
def admissible : Form 2 0 := ∼(tables (∼(widths ⋏ direct)))

def available : Form 0 0 := someFun (someFun admissible)

def onTables (p : Form 2 0) : Form 0 0 :=
  available ⋏ allFun (allFun (admissible 🡒 p))

theorem admissible_iff (r w : 𝔐.N → 𝔐.N) :
    Holds ![Model.graph r, Model.graph w] ![] admissible ↔
      ∃ (H : Horizon 𝔐) (E : Evaluation 𝔐),
        (∀ c, w c = (measure H.h).atCode c w) ∧
        (∀ c s k, Reads r c s k ↔
          inspect c (fun a => Reads E.r a s k) (fun a d => Reads r a s (k+d))) := by
  simp only [admissible, Sentences.not, tables_iff, conj, measure_iff, direct_iff,
    Classical.not_forall, not_not]

theorem available_valid (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models available := by
  obtain ⟨H⟩ := horizon_exists 𝔐
  obtain ⟨E⟩ := evaluation_exists 𝔐
  obtain ⟨W⟩ := width_exists H
  obtain ⟨D⟩ := direct_exists E
  rw [closed, available, some_functions]
  exact ⟨W.h, W.mem, (some_functions _ _ _).mpr
    ⟨D.r, D.mem, (admissible_iff _ _).mpr ⟨H, E, W.eq, D.eq⟩⟩⟩

theorem onTables_iff (𝔐 : Model) [RCA₀ 𝔐] (p : Form 2 0) :
    𝔐.Models (onTables p) ↔
      ∀ (H : Horizon 𝔐) (E : Evaluation 𝔐) (W : Width H) (D : Direct E),
        Holds ![Model.graph D.r, Model.graph W.h] ![] p := by
  rw [closed, onTables, conj, ← closed, and_iff_right (available_valid 𝔐)]
  simp only [functions, imp, admissible_iff]
  constructor
  · exact fun f H E W D => f W.h W.mem D.r D.mem ⟨H, E, W.eq, D.eq⟩
  · rintro f w hw r hr ⟨H, E, ww, rr⟩
    exact f H E ⟨w, hw, ww⟩ ⟨r, hr, rr⟩

theorem portable_admissible : Portable admissible :=
  Portable.neg (Portable.tables (Portable.neg (Portable.conj portable_widths portable_direct)))

theorem portable_someFun {p : Form (m+1) n} (h : Portable p) : Portable (someFun p) :=
  Portable.some_set (Portable.conj (Portable.total _) h)

theorem portable_available : Portable available :=
  portable_someFun (portable_someFun portable_admissible)

theorem portable_onTables {p : Form 2 0} (h : Portable p) : Portable (onTables p) :=
  Portable.conj portable_available <| Portable.function <| Portable.function <|
    Portable.imp portable_admissible h

end ReverseMath.Monitor.Rich.Logic
