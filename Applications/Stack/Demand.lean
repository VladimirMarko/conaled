import Applications.Stack.Compact

/-! Nonempty requests, stored layouts and projected contexts.
A missing slot is different from a requested unit. Each retained access
is a variable with a path no longer than the original. -/

namespace FirstOrderCompiler.Support.Demand
open Representation

inductive Slice : Ty → Type where
  | atom : Slice .base
  | one : Slice .unit
  | left : Slice a → Slice (.prod a b)
  | right : Slice b → Slice (.prod a b)
  | both : Slice a → Slice b → Slice (.prod a b)

namespace Slice

def ty : {a : Ty} → Slice a → Ty
  | _, .atom => .base
  | _, .one => .unit
  | _, .left d | _, .right d => d.ty
  | _, .both d e => .prod d.ty e.ty

def read {A : Type} : {a : Ty} → (d : Slice a) → Val A a → Val A d.ty
  | _, .atom, v => v
  | _, .one, _ => ()
  | _, .left d, v => d.read v.1
  | _, .right d, v => d.read v.2
  | _, .both d e, v => (d.read v.1, e.read v.2)

def full : (a : Ty) → Slice a
  | .base => .atom
  | .unit => .one
  | .prod a b => .both (full a) (full b)

def Fits : {a : Ty} → Slice a → Slice a → Prop
  | _, .atom, .atom | _, .one, .one => True
  | _, .left d, .left e | _, .left d, .both e _ => Fits d e
  | _, .right d, .right e | _, .right d, .both _ e => Fits d e
  | _, .both d e, .both u v => Fits d u ∧ Fits e v
  | _, _, _ => False

def merge : {a : Ty} → Slice a → Slice a → Slice a
  | _, .atom, .atom => .atom
  | _, .one, .one => .one
  | _, .left d, .left e => .left (merge d e)
  | _, .right d, .right e => .right (merge d e)
  | _, .left d, .right e | _, .right e, .left d => .both d e
  | _, .left d, .both u v => .both (merge d u) v
  | _, .right d, .both u v => .both u (merge d v)
  | _, .both u v, .left d => .both (merge u d) v
  | _, .both u v, .right d => .both u (merge v d)
  | _, .both d e, .both u v => .both (merge d u) (merge e v)

variable {a : Ty}

theorem refl (d : Slice a) : Fits d d := by
  induction d <;> simp_all [Fits]

theorem top (d : Slice a) : Fits d (full a) := by
  induction d <;> simp_all [Fits, full]

theorem parts (d e k : Slice a) : Fits (merge d e) k ↔ Fits d k ∧ Fits e k := by
  induction d <;> cases e <;> cases k <;> simp_all [Fits, merge, and_assoc, and_left_comm, and_comm]

theorem exact_full (d : Slice a) (h : Fits (full a) d) : d = full a := by
  induction d <;> simp_all [Fits, full]

end Slice
end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler

abbrev Use (a : Ty) := Option (Slice a)

def Use.Fits : Use a → Use a → Prop
  | none, _ => True
  | some _, none => False
  | some d, some e => d.Fits e

def Use.join : Use a → Use a → Use a
  | none, e => e
  | some d, none => some d
  | some d, some e => some (d.merge e)

theorem Use.parts (x y z : Use a) : Fits (join x y) z ↔ Fits x z ∧ Fits y z := by
  cases x <;> cases y <;> cases z <;> simp [join, Fits, Slice.parts]

def Frame : Ctx → Type
  | [] => Unit
  | a :: Γ => Use a × Frame Γ

namespace Frame

def empty : (Γ : Ctx) → Frame Γ
  | [] => ()
  | _ :: Γ => (none, empty Γ)

def single : {Γ : Ctx} → {a : Ty} → Var Γ a → Slice a → Frame Γ
  | _ :: Γ, _, .here, d => (some d, empty Γ)
  | _ :: _, _, .there v, d => (none, single v d)

def join : {Γ : Ctx} → Frame Γ → Frame Γ → Frame Γ
  | [], _, _ => ()
  | _ :: _, x, y => (Use.join x.1 y.1, join x.2 y.2)

def Fits : {Γ : Ctx} → Frame Γ → Frame Γ → Prop
  | [], _, _ => True
  | _ :: _, x, y => Use.Fits x.1 y.1 ∧ Fits x.2 y.2

theorem parts (x y z : Frame Γ) : Fits (join x y) z ↔ Fits x z ∧ Fits y z := by
  induction Γ <;> simp_all [join, Fits, Use.parts, and_assoc, and_left_comm, and_comm]

theorem empty_fits (z : Frame Γ) : Fits (empty Γ) z := by
  induction Γ <;> simp_all [empty, Fits, Use.Fits]

def target : {Γ : Ctx} → Frame Γ → Ctx
  | [], _ => []
  | _ :: _, (none, r) => target r
  | _ :: _, (some d, r) => d.ty :: target r

def project {A : Type} : {Γ : Ctx} → (r : Frame Γ) →
    Val A (context Γ) → Val A (context (target r))
  | [], _, _ => ()
  | _ :: _, (none, r), ρ => project r ρ.1
  | _ :: _, (some d, r), ρ => (project r ρ.1, d.read ρ.2)

end Frame

variable {P : Ty → Ty → Type}

structure Access (v : Var Γ a) (d : Slice a) (r : Frame Γ) where
  shape : Slice a
  covers : d.Fits shape
  slot : Var (Frame.target r) shape.ty
  reads : ∀ {A : Type} (ρ : Val A (context Γ)),
    lookup slot (Frame.project r ρ) = shape.read (lookup v ρ)
  cost : ∀ (P Q : Ty → Ty → Type) (s : List Ty),
    (compileCode (Term.var (Prim := Q) slot) s).instructions ≤
    (compileCode (Term.var (Prim := P) v) s).instructions

def locate : {Γ : Ctx} → {a : Ty} → (v : Var Γ a) → (d : Slice a) → (r : Frame Γ) →
    Frame.Fits (Frame.single v d) r → Access v d r
  | _, _, .here, d, r, h => by
    obtain ⟨_|e, r⟩ := r
    · exact False.elim h.1
    exact ⟨e, h.1, .here, fun _ => rfl, fun _ _ _ => le_rfl⟩
  | _, _, .there v, d, r, h => by
    obtain ⟨_|e, r⟩ := r
    · let b := locate v d r h.2
      exact ⟨b.shape, b.covers, b.slot, fun ρ => b.reads ρ.1,
        fun P Q s => (b.cost P Q s).trans (Nat.le_add_left _ 1)⟩
    · let b := locate v d r h.2
      exact ⟨b.shape, b.covers, .there b.slot, fun ρ => b.reads ρ.1,
        fun P Q s => Nat.add_le_add_left (b.cost P Q s) 1⟩

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation FirstOrderRelations

def Slice.Ready : {a : Ty} → Slice a → Mask a → Prop
  | _, .atom, m => m.isSome
  | _, .one, _ => True
  | _, .left d, m => d.Ready m.1
  | _, .right d, m => d.Ready m.2
  | _, .both d e, m => d.Ready m.1 ∧ e.Ready m.2

theorem Slice.merge_ready (d e : Slice a) (m : Mask a) :
    (d.merge e).Ready m ↔ d.Ready m ∧ e.Ready m := by
  induction d <;> cases e <;> simp_all [Slice.merge, Slice.Ready, and_assoc, and_comm, and_left_comm]

theorem Slice.all_ready (a : Ty) : (Slice.full a).Ready (Support.full a) := by
  induction a with
  | unit | base => trivial
  | prod _ _ ih jh => exact ⟨ih, jh⟩

theorem Slice.ty_full (a : Ty) : (Slice.full a).ty = a := by
  induction a <;> simp_all [Slice.full, Slice.ty]

theorem Slice.read_full (a : Ty) (x : Val A a) : HEq ((Slice.full a).read x) x := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh =>
    have pair {A B C D : Type} {x : A} {y : B} {u : C} {v : D}
        (h : HEq x u) (k : HEq y v) : HEq (x, y) (u, v) := by cases h; cases k; rfl
    exact pair (ih x.1) (jh x.2)

def Use.Ready : Use a → Mask a → Prop
  | none, _ => True
  | some d, m => d.Ready m

def Frame.Ready : {Γ : Ctx} → Frame Γ → Mask (context Γ) → Prop
  | [], _, _ => True
  | _ :: _, d, m => Use.Ready d.1 m.2 ∧ Frame.Ready d.2 m.1

theorem Frame.ready_join (d e : Frame Γ) (m : Mask (context Γ))
    (h : d.Ready m) (g : e.Ready m) : (d.join e).Ready m := by
  induction Γ with
  | nil => trivial
  | cons a Γ ih =>
    obtain ⟨x, d⟩ := d
    obtain ⟨y, e⟩ := e
    refine ⟨?_, ih d e m.1 h.2 g.2⟩
    have p := h.1
    have q := g.1
    cases x <;> cases y <;> simp_all [Use.join, Use.Ready, Frame.join, Slice.merge_ready]

theorem Frame.ready_empty (m : Mask (context Γ)) : (empty Γ).Ready m := by
  induction Γ with
  | nil => trivial
  | cons a Γ ih => exact ⟨True.intro, ih _⟩

theorem Frame.ready_single (v : Var Γ a) (d : Slice a) (m : Mask (context Γ))
    (h : d.Ready (lookup v m)) : (single v d).Ready m := by
  induction v with
  | here => exact ⟨h, ready_empty _⟩
  | there v ih => exact ⟨True.intro, ih _ _ h⟩

end FirstOrderCompiler.Support.Demand
