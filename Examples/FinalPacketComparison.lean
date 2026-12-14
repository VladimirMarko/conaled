import Examples.FinalPacket
import Examples.PacketInteraction

/-! Compare the final encoding with the frozen explicit packet syntax. -/
namespace SquareKit.FinalPacket
open FirstOrderCompiler LanguagePacket PacketInteraction
open OpenPacket (Index Env)

variable {Γ Δ Θ : Ctx}

def initial : Algebra where
  Carrier := Tree
  host := Tree.host
  extra := Tree.extra
  bind := Tree.bind

def fold (A : Algebra) : {Γ : Ctx} → Tree Γ → A.Carrier Γ
  | _, .host x => A.host x
  | _, .extra x => A.extra x
  | _, .bind x b => A.bind x (fold A b)

def interpret (A : Algebra) : Hom initial A where
  map := fold A
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem fold_map {A B : Algebra} (h : Hom A B) (t : Tree Γ) :
    h.map (fold A t) = fold B t := by
  induction t with
  | host x => exact h.host x
  | extra x => exact h.extra x
  | bind x b ih => exact (h.bind x _).trans (congrArg _ ih)

def encode (t : Tree Γ) : Code Γ := ⟨fun A => fold A t, fun h => fold_map h t⟩

def Code.tree (p : Code Γ) : Tree Γ := p.run initial

theorem decode_encode (t : Tree Γ) : (encode t).tree = t := by
  induction t with
  | host | extra => rfl
  | bind x b ih => exact congrArg (Tree.bind x) ih

theorem uniform_iff (p : Raw Γ) :
    Uniform p ↔ ∀ A, fold A (p initial) = p A := by
  refine ⟨fun h A => h (interpret A), ?_⟩
  intro h A B f
  rw [← h A, ← h B]
  exact fold_map f _

theorem Code.ext {p q : Code Γ} (h : p.run = q.run) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem encode_decode (p : Code Γ) : encode p.tree = p :=
  Code.ext (funext ((uniform_iff p.run).mp p.uniform))

def rebuild : Hom initial (shifted initial) where
  map {_} p {_} s := Tree.subst s p
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem Code.subst_tree (p : Code Γ) (s : Term.Sub Op Γ Δ) :
    (p.subst s).tree = p.tree.subst s :=
  congrArg (fun f : (shifted initial).Carrier Γ => f s) (p.uniform rebuild).symm

theorem Code.subst_comp (p : Code Γ) (s : Term.Sub Op Γ Δ) (u : Term.Sub Op Δ Θ) :
    (p.subst s).subst u = p.subst (Term.Sub.comp s u) := by
  rw [← encode_decode ((p.subst s).subst u), ← encode_decode (p.subst (Term.Sub.comp s u))]
  rw [subst_tree, subst_tree, subst_tree, Tree.subst_comp]

def assemble : Hom initial certified where
  map := Tree.assemble
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem Code.agrees (p : Code Γ) :
    p.run quotation = p.tree.emit ∧ p.run evaluate = p.tree.meaning := by
  have h : p.run certified = p.tree.assemble := (p.uniform assemble).symm
  rw [← p.uniform target, ← p.uniform meaning, h, Tree.check]
  exact ⟨rfl, rfl⟩

/-- Exact scoped syntax and both chosen fields agree after arbitrary
substitution, including in the body of nested lets. -/
theorem Code.replay (p : Code Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    (p.subst s).run quotation = (p.tree.subst s).emit ∧
    recover (StackMachine.run denote
      ((compile (StackMachine.target Op denote) ((p.subst s).run quotation)).code [])
      (ρ, ())).1 = some ((p.tree.subst s).meaning ρ) := by
  rw [← p.subst_tree s, (p.subst s).execute, (p.subst s).agrees.2, recover_fields]
  exact ⟨(p.subst s).agrees.1, rfl⟩

def read (p : Code One) (y z : Nat) :=
  Option.map fields (recover (StackMachine.run denote
    ((compile (StackMachine.target Op denote) ((p.subst forX).run quotation)).code [])
    ((((), y), z), ())).1)

theorem read_eq (t : Tree One) (y z : Nat) :
    read (encode t) y z = readFields t y z := by
  unfold read
  rw [((encode t).replay forX (((), y), z)).2, decode_encode, readFields_eq]
  rfl

theorem integrated (y z : Nat) :
    read (encode (unused .host)) y z = some (y+2, y+2) ∧
    read (encode (unused .extra)) y z = some (y+2, y+3) ∧
    read (encode (captured .host)) y z = some (2*y+2, 2*y+2) ∧
    read (encode (captured .extra)) y z = some (2*y+2, 2*y+3) := by
  simp only [read_eq]
  exact PacketInteraction.integrated y z

theorem orders :
    read (encode (twice (unused .extra) .succ .twice)) 2 9 = some (7,8) ∧
    read (encode (twice (unused .extra) .twice .succ)) 2 9 = some (8,9) := by
  simp only [read_eq, readFields_eq]
  exact ⟨rfl, rfl⟩

theorem emit_injective (t u : Tree Γ) (e : t.emit = u.emit) : t = u := by
  induction t with
  | host x | extra x =>
    cases u with
    | bind _ v => cases v <;> simp [Tree.emit] at e
    | _ => simp_all [Tree.emit]
  | bind x t ih =>
    cases u with
    | bind y u =>
      simp [Tree.emit] at e
      exact congrArg₂ Tree.bind e.1 (ih _ e.2)
    | _ => cases t <;> simp [Tree.emit] at e

/-- For this particular emitter an exact target fixes the run in
every later interpretation. The proof gives no inverse parser. -/
theorem Code.quote_reflects {p q : Code Γ} (h : p.run quotation = q.run quotation) : p = q := by
  have e := emit_injective p.tree q.tree (p.agrees.1.symm.trans (h.trans q.agrees.1))
  exact (encode_decode p).symm.trans ((congrArg encode e).trans (encode_decode q))

theorem no_history (x : Index Γ) : Code.inlined x = Code.extra x := rfl

/-- Count the consecutive lets along the body, ignoring arbitrary index expressions. -/
def spine : {G : Ctx} → {T : Ty} → Term Op G T → Nat
  | _, _, .letE _ body => spine body + 1
  | _, _, _ => 0

theorem spine_subst (s : Term.Sub Op Γ Δ) (t : Tree Γ) :
    spine (Term.subst s t.emit) = spine t.emit := by
  rw [← Tree.emit_subst]
  induction t generalizing Δ with
  | host | extra => rfl
  | bind x b ih => exact congrArg Nat.succ (ih (Term.liftSub s))

theorem stable (s : Term.Sub Op Γ Δ) (p : Code Γ) :
    spine ((p.subst s).run quotation) = spine (p.run quotation) := by
  rw [Code.subst_quotation, p.agrees.1]
  exact spine_subst s _

theorem separation (s : Term.Sub Op Γ Δ) (x : Index Γ) :
    spine (((Code.retained x).subst s).run quotation) = 2 ∧
    spine (((Code.inlined x).subst s).run quotation) = 1 ∧
    ((Code.retained x).subst s).run evaluate = ((Code.inlined x).subst s).run evaluate := by
  rw [stable, stable]
  refine ⟨rfl, rfl, ?_⟩
  funext ρ
  rw [Code.subst_evaluate, Code.subst_evaluate, Code.same_packet]

/-- Substituting for a product variable can supply a fresh leading let. -/
def productSub : Term.Sub Op [.prod .base .base] [.base] :=
  Term.Sub.pair Term.Sub.terminal (quotation.host (.var .here))

theorem variable_control :
    spine (Term.subst productSub (.var .here)) ≠
      spine (G := [.prod .base .base]) (.var .here) := by decide

/-- The statistic alone cannot recover capture or selection. -/
theorem blind :
    spine ((unused .host).subst forX).emit = 2 ∧
    spine ((captured .extra).subst forX).emit = 2 ∧
    readFields (unused .host) 2 9 = some (4,4) ∧
    readFields (captured .extra) 2 9 = some (6,7) :=
  ⟨rfl, rfl, (PacketInteraction.integrated 2 9).1, (PacketInteraction.integrated 2 9).2.2.2⟩

end SquareKit.FinalPacket
