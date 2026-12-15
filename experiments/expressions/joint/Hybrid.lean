import Rows
import Overlay
import Receipt
open Lean Frontier AuthorSource Joint

noncomputable def refTable := fill (get tested) base
noncomputable def newTable := fill (get observed) live

def Fits (es : List Entry) := ∀ e ∈ es, Visible base live refTable newTable e

theorem fits_nil : Fits [] := by
  intro e h
  cases h

theorem fits_use (x : String) (es : List Entry)
    (a : base (Entry.use x).key.2 = refTable (Entry.use x).key.2)
    (b : live (Entry.use x).key.2 = newTable (Entry.use x).key.2)
    (h : Fits es) : Fits (.use x :: es) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl|i
  · exact ⟨b,a⟩
  · exact h _ i

theorem fits_declare (x : String) (p : Bool) (ty : AuthorSource.Term) (body : Option AuthorSource.Term)
    (es : List Entry)
    (b : live (.str `AuthorText ("user_" ++ x)) = newTable (.str `AuthorText ("user_" ++ x)))
    (h : Fits es) : Fits (.declare x p ty body :: es) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl|i
  · exact ⟨b,True.intro⟩
  · exact h _ i
