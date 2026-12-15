import Weave

namespace Weaving
open SingleDraw SquareKit.Author OpenFold.Checked SquareKit.DependentTheoryMaps

def next := inclusion Impressions.sig triple
def lift {V : Type} (t : Ordinary.Tree V) := next.act (Impressions.old.act t)

theorem unchanged {V : Type} (t : Ordinary.Tree V) (ρ : V → Command) :
    meaningOf sig Command both.direct V ρ (lift t) =
      meaningOf Ordinary.sig Command Ordinary.direct V ρ t :=
  (Impressions.first.meaning extra ρ _).trans (initial.meaning Impressions.extra ρ t)

theorem same_machine (t : Ordinary.Tree Bool) :
    assemble sig both.code (lift t) = assemble Ordinary.sig Ordinary.code t :=
  (preserve Impressions.first extra _).trans (preserve initial Impressions.extra t)

theorem replay_twice (t : Ordinary.Tree Bool) (x y w : Word)
    (s : Tail) (z : TailState s) :
    run (assemble sig both.code (lift t)) x y w s z =
      run (assemble Ordinary.sig Ordinary.code t) x y w s z :=
  (replay Impressions.first extra (Impressions.old.act t) x y w s z).trans
    (replay initial Impressions.extra t x y w s z)

theorem renamed {V W : Type} (f : V → W) (t : Ordinary.Tree V) :
    lift (Expr.rename f t) = Expr.rename f (lift t) := by simp only [lift,OperationMap.act_rename]

theorem substituted {V W : Type} (f : V → Ordinary.Tree W) (t : Ordinary.Tree V) :
    lift (Expr.subst f t) = Expr.subst (fun i => lift (f i)) (lift t) := by
  simp only [lift,OperationMap.act_subst]

def weave {V : Type} (body : Raw sig (Extended 2 V)) (left right : Raw sig V) : Raw sig V :=
  .app (.inr ()) (Fin.cases body (Fin.cases (beneath sig V 0 left)
    (Fin.cases (beneath sig V 0 right) (fun i => Fin.elim0 i))))

def sample : Raw sig Bool :=
  let x := Expr.var (S := Ordinary.sig) (V := Extended 2 Bool) (.inl 0)
  let y := Expr.var (S := Ordinary.sig) (V := Extended 2 Bool) (.inl 1)
  weave (lift (Ordinary.cat x (Ordinary.cat Ordinary.take (Ordinary.cat y x))))
    (lift Ordinary.take) (lift Ordinary.take)

def value := evaluate sig both.direct sample [] []

private theorem right_first :
    value [false,true,false,true] = some ([true,false,false,true],[true]) := rfl

private theorem short : value [false,true] = none := rfl

theorem actual (s : Tail) (z : TailState s) :
    run (assemble sig both.code sample) [] [] [false,true,false,true] s z =
      (pack (some ([true,false,false,true],[true])),z) :=
  correct both sample [] [] _ s z

theorem sample_result (a b c : Bool) (tail : Word) :
    value (a :: b :: c :: tail) = some ([b,c,a,b],tail) := rfl

def outer : Raw sig Bool :=
  weave (.var (.inr true)) (lift Ordinary.take) (lift Ordinary.take)

theorem keep_outer (input answer : Word) (a b : Bool) (tail : Word) :
    evaluate sig both.direct outer input answer (a :: b :: tail) = some (answer,tail) := rfl

private theorem short_right : value [] = none := rfl
private theorem short_left (a : Bool) : value [a] = none := rfl

end Weaving
