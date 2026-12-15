import Applications.Containers.Calculus
import Applications.Parallel.Holes
import Mathlib.Logic.Equiv.Prod

/-! Read the homogeneous shape dissection as the derivative of a power. -/
namespace Applications.Parallel.ShapeContainer
open Applications.Containers Holes
variable {X : Type}

noncomputable section

/-- The leaves of the residual tree enumerate the complement once each. -/
def complement (s : Shape) (p : Pos s) :
    Pos (erase s p) ≃ {q : Pos s // q ≠ p} :=
  Equiv.ofBijective (fun q => ⟨keep s p q,keep_ne s p q⟩) (by
    constructor
    · exact fun _ _ e => keep_injective s p (congrArg Subtype.val e)
    · rintro ⟨q,h⟩
      obtain ⟨u,rfl⟩ := exists_keep s p q h
      exact ⟨u,rfl⟩)

def one (s : Shape) (X : Type) : Context X s 1 ≃ Hole (Pos s) X :=
  Equiv.sigmaCongrRight fun p =>
    (dataEquiv (erase s p) X).trans ((complement s p).arrowCongr (Equiv.refl X))

def diagonal (s : Shape) (X : Type) : Dissection.Cut s X X ≃ Hole (Pos s) X :=
  (single s X).symm.trans (one s X)

theorem fill_one (s : Shape) (h : Context X s 1) (x : X) :
    read s (Holes.fill s 1 h (fun _ => x)) = Containers.fill (one s X h) x := by
  obtain ⟨p,y⟩ := h
  funext q
  by_cases e : q = p
  · subst q
    change read s (put s p x y) p = _
    rw [read_put]
    exact (at_hole _ _).symm
  · obtain ⟨u,rfl⟩ := exists_keep s p q e
    change read s (put s p x y) _ = _
    rw [read_keep, away (one s X ⟨p,y⟩) x _ e]
    change read _ y u = read _ y ((complement s p).symm (complement s p u))
    rw [Equiv.symm_apply_apply]

theorem fill_diagonal (s : Shape) (c : Dissection.Cut s X X) (x : X) :
    read s (Dissection.plug id id x s c) = Containers.fill (diagonal s X c) x := by
  have h := fill_one s ((single s X).symm c) x
  rw [fill_single, show (single s X).toFun ((single s X).symm c) = c from (single s X).apply_symm_apply c] at h
  exact h

def nested : (s t : Shape) → Pos (s.subst t) ≃ Pos s × Pos t
  | .empty, t => (Equiv.emptyProd (Pos t)).symm
  | .leaf, _ => ⟨fun q => ((),q),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  | .prod l r, t => (Equiv.sumCongr (nested l t) (nested r t)).trans
    (Equiv.sumProdDistrib (Pos l) (Pos r) (Pos t)).symm

theorem read_join (s t : Shape) (y : s.Data (t.Data X)) (p : Pos (s.subst t)) :
    read _ (s.join t y) p =
      read t (read s y (nested s t p).1) (nested s t p).2 := by
  induction s with
  | empty => cases p
  | leaf => rfl
  | prod l r hl hr =>
    cases p with
    | inl p => exact hl y.1 p
    | inr p => exact hr y.2 p

/-- The container chain rule plugs a nested block exactly as shape join does. -/
theorem join_chain (s t : Shape) (c : Dissection.Cut s (t.Data X) (t.Data X))
    (i : Dissection.Cut t X X) (x : X) :
    read _ (s.join t (Dissection.plug id id (Dissection.plug id id x t i) s c)) =
      Containers.fill (chain (Pos s) (Pos t) X
        (mapHole (read t) (diagonal s (t.Data X) c),diagonal t X i)) x ∘ nested s t := by
  rw [fill_chain, ← fill_diagonal t i, fill_map, ← fill_diagonal s c]
  funext p
  exact read_join s t _ p

/-- Compare the direct and container calculations at every output leaf. -/
theorem agree (s t : Shape) (c : Dissection.Cut s (t.Data X) (t.Data X))
    (i : Dissection.Cut t X X) (x : X) :
    Containers.fill (diagonal (s.subst t) X (Dissection.chain (A := X) (B := X) s t (c,i))) x =
      Containers.fill (chain (Pos s) (Pos t) X
        (mapHole (read t) (diagonal s (t.Data X) c),diagonal t X i)) x ∘ nested s t := by
  rw [← fill_diagonal, ← join_chain]
  have e : t.map (id : X → X) = id := funext t.map_id
  have h := Dissection.plug_chain id id x s t c i
  rw [e] at h
  exact congrArg (read _) h

end
end Applications.Parallel.ShapeContainer
