import Impression

namespace Weaving
open SingleDraw FirstOrderCompiler SquareKit.Author OpenFold.Checked

def triple : Binding where
  Symbol := Unit
  arity _ := 3
  binds _ i := if i.val == 0 then 2 else 0

def bindPair {α : Type} (x y : α) (i : Fin 2) := if i.val == 0 then x else y

def source (body : Input 2) (left right : Input 0) : Command :=
  after false (right Fin.elim0) fun y =>
    after false (left Fin.elim0) fun x => body (bindPair (constant x) (constant y))

def lowerThree (g : Ctx) (body : Child g 2) (left right : Child g 0) : Script g :=
  build false (right g (fun v => v) Fin.elim0) fun y =>
    build false (left (Packet :: g) (fun v => .there v) Fin.elim0) fun x =>
      body (Packet :: Packet :: g) (fun v => .there (.there v))
        (bindPair x (Term.rename (fun v => .there v) y))

theorem local_proof (g : Ctx) (ρ : Store g) (body : Input 2) (left right : Input 0)
    (b : Child g 2) (l r : Child g 0)
    (hb : Good g ρ 2 body b) (hl : Good g ρ 0 left l) (hr : Good g ρ 0 right r) :
    Fits ρ (source body left right) (lowerThree g b l r) := by
  apply build_ok
  · exact hr g (fun v => v) ρ (fun _ => rfl) _ _ (fun i => Fin.elim0 i)
  intro y t
  apply build_ok
  · exact hl (Packet :: g) (fun v => .there v) (ρ,(some y,some t))
      (fun _ => rfl) _ _ (fun i => Fin.elim0 i)
  intro x u
  refine hb (Packet :: Packet :: g) (fun v => .there (.there v))
    ((ρ,(some y,some t)),(some x,some u)) (fun _ => rfl) _ _ ?_
  intro i
  fin_cases i
  · exact ⟨x,rfl,rfl⟩
  · exact ⟨y,rfl,rfl⟩

def extra : Kit triple where
  direct _ p := source (p (0 : Fin 3)) (p (1 : Fin 3)) (p (2 : Fin 3))
  code g _ q := lowerThree g (q (0 : Fin 3)) (q (1 : Fin 3)) (q (2 : Fin 3))
  local_law _ := by
    intro g ρ p q h
    exact local_proof g ρ _ _ _ _ _ _ (h (0 : Fin 3)) (h (1 : Fin 3)) (h (2 : Fin 3))

abbrev sig := join Impressions.sig triple
def both : Kit sig := Impressions.first.extend extra

end Weaving
