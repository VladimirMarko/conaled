import WideChecks

namespace EditExtension
open AuthorText EditComparison DocumentEdit SquareKit.GuardedTheory

def restoreOld : (o : Old) → (Fin (arity o) → user_Wide) → user_Wide
  | .skip, _ => embedded .skip
  | .add f b, _ => embedded (.add f b)
  | .copy f, _ => embedded (.copy f)
  | .seq, xs => user_more (xs (0 : Fin 2)) (xs (1 : Fin 2))
  | .scoped, xs => user_temporary (xs (0 : Fin 1))

def authors : Algebra.{0,1} full where
  Carrier := user_Wide
  operation
    | .inl o => restoreOld o
    | .inr _ => fun xs => user_splice (xs (0 : Fin 2)) (xs (1 : Fin 2))
  Predicate
    | .inl p => nomatch p
    | .inr p => nomatch p

def describe (t : Program) : user_Wide := t.eval authors Empty.elim

theorem from_old (p : Edit) : describe (inc p) = embedded p := by
  induction p with
  | skip | add _ _ | copy _ => rfl
  | seq p q ih jh => exact congrArg₂ user_more ih jh
  | «scoped» p ih => exact congrArg user_temporary ih

theorem polymorphic {p : user_Wide} (h : user_Extends p) :
    describe (recoverWide p) = p := by
  refine h (fun e => describe (recoverWide e) = e) ?_ ?_ ?_ ?_
  · intro e g
    rw [unchanged_tree g,from_old]
    exact congrArg user_embed (uniform g)
  · intro x y u v
    exact congrArg₂ user_more u v
  · intro x u
    exact congrArg user_temporary u
  · intro x y u v
    exact congrArg₂ user_splice u v

theorem produced (t : Program) : user_Extends (describe t) := by
  induction t with
  | leaf v => nomatch v
  | node op args ih =>
    change Old ⊕ Unit at op
    rcases op with (o|_)
    · cases o with
      | skip => exact old_program .skip
      | add f b => exact old_program (.add f b)
      | copy f => exact old_program (.copy f)
      | seq => exact fun P i s l j => s _ _ (ih (0 : Fin 2) P i s l j) (ih (1 : Fin 2) P i s l j)
      | «scoped» => exact fun P i s l j => l _ (ih (0 : Fin 1) P i s l j)
    · exact fun P i s l j => j _ _ (ih (0 : Fin 2) P i s l j) (ih (1 : Fin 2) P i s l j)

private theorem binary {f g : Fin 2 → Program} (a : f 0 = g 0) (b : f 1 = g 1) : f = g :=
  funext (Fin.cases a (Fin.cases b (fun j => Fin.elim0 j)))

theorem recover_describe (t : Program) : recoverWide (describe t) = t := by
  induction t with
  | leaf v => nomatch v
  | node op args ih =>
    change Old ⊕ Unit at op
    rcases op with (o|⟨⟩)
    · cases o with
      | skip | add _ _ | copy _ =>
        change recoverWide (user_embed (EditComparison.encode _)) = _
        rw [earlier]
        change SquareKit.FinitaryTerm.node _ _ = _
        congr 1
        exact funext (fun i => Fin.elim0 i)
      | seq =>
        change SquareKit.FinitaryTerm.node _ _ = _
        congr 1
        exact binary (ih (0 : Fin 2)) (ih (1 : Fin 2))
      | «scoped» =>
        change SquareKit.FinitaryTerm.node _ _ = _
        congr 1
        exact funext (Fin.cases (ih (0 : Fin 1)) (fun j => Fin.elim0 j))
    · change SquareKit.FinitaryTerm.node _ _ = _
      congr 1
      exact binary (ih (0 : Fin 2)) (ih (1 : Fin 2))

def correspondence : Program ≃ { e : user_Wide // user_Extends e } where
  toFun t := ⟨describe t,produced t⟩
  invFun e := recoverWide e.val
  left_inv := recover_describe
  right_inv e := Subtype.ext (polymorphic e.property)

end EditExtension
