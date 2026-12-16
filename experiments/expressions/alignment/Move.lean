import Target
import Select
import Mathlib.Logic.Equiv.Basic

namespace Weaving
open SquareKit.Author SquareKit.DependentTheoryMaps OpenFold SingleDraw

abbrev extended (base : Binding) := Checked.join base triple

def permute (base : Binding) : Alignment (extended base) (extended base) where
  symbol := id
  child _ := Equiv.refl _
  slot
    | .inl _, _ => Equiv.refl _
    | .inr (), i => Fin.cases (Equiv.swap (0 : Fin 2) (1 : Fin 2))
        (fun _ => Equiv.refl _) i

abbrev exchange := permute Impressions.sig

def moved : Kit sig := restrict exchange both

section
variable (base : Binding)

theorem twice_slot (s : (extended base).Symbol) (i : Fin ((extended base).arity s)) (j : Fin ((extended base).binds s i)) :
    (permute base).slot s i ((permute base).slot s i j) = j := by
  rcases s with s|⟨⟩
  · rfl
  · change Fin 3 at i
    fin_cases i
    · exact Equiv.swap_apply_self _ _ _
    · rfl
    · rfl

theorem cancel {V} (t : Raw (extended base) V) :
    (permute base).operations.act ((permute base).operations.act t) = t := by
  induction t with
  | var => rfl
  | @app W s a ih =>
    refine congrArg (Expr.app (S := (extended base)) (V := W) s) (funext fun i => ?_)
    change Fin ((extended base).arity s) at i
    let f : Fin ((extended base).binds s i) ⊕ W → Fin ((extended base).binds s i) ⊕ W := Sum.map ((permute base).slot s i) (id : W → W)
    change Expr.rename f ((permute base).operations.act (Expr.rename f ((permute base).operations.act (a i)))) = a i
    rw [OperationMap.act_rename,Expr.rename_comp]
    have sq : f ∘ f = id := by
      funext x
      cases x with
      | inr => rfl
      | inl j => exact congrArg Sum.inl (twice_slot base s i j)
    rw [sq,Expr.rename_id]
    exact ih i

end

theorem twice {V} (t : Raw sig V) :
    exchange.operations.act (exchange.operations.act t) = t :=
  cancel Impressions.sig t

theorem meaning {V} (ρ : V → Command) (t : Raw sig V) :
    meaningOf sig Command moved.direct V ρ (exchange.operations.act t) =
    meaningOf sig Command both.direct V ρ t := by
  exact (restrict_meaning exchange both ρ _).symm.trans
    (congrArg (meaningOf sig Command both.direct V ρ) (twice t))

theorem compiled (t : Raw sig Bool) :
    assemble sig moved.code (exchange.operations.act t) = assemble sig both.code t := by
  unfold SingleDraw.assemble moved
  erw [← restrict_code exchange both (g := Layout),twice]

def wrong := evaluate sig both.direct (exchange.operations.act sample) [] []

theorem exchanged (a b c : Bool) (tail : Word) :
    wrong (a :: b :: c :: tail) = some ([a,c,b,a],tail) := rfl

theorem blind_iff (a b c : Bool) (tail : Word) :
    wrong (a :: b :: c :: tail) = value (a :: b :: c :: tail) ↔ a = b := by
  rw [exchanged,sample_result]
  cases a <;> cases b <;> simp

theorem installed_wrong (s : Tail) (z : TailState s) :
    run (assemble sig both.code (exchange.operations.act sample)) [] [] [false,true,false,true] s z =
      (pack (some ([false,false,true,false],[true])),z) :=
  correct both _ _ _ _ s z

theorem installed_corrected (s : Tail) (z : TailState s) :
    run (assemble sig moved.code (exchange.operations.act sample)) [] [] [false,true,false,true] s z =
      (pack (some ([true,false,false,true],[true])),z) := by
  rw [compiled]
  exact actual s z

theorem nested {V W} (t : Raw sig V) (σ : V → Raw sig W) :
    (exchange.thenMap exchange).operations.act (Expr.subst σ t) =
      Expr.subst σ t := (exchange.then_act exchange _).trans (twice _)

theorem substitute {V W} (t : Raw sig V) (σ : V → Raw sig W) :
    exchange.operations.act (Expr.subst σ t) =
      Expr.subst (fun i => exchange.operations.act (σ i)) (exchange.operations.act t) :=
  exchange.operations.act_subst σ t

end Weaving
