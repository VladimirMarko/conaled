import SquareKit.FiniteGeneration
import Examples.InterpretedPaths

/-! Closure of required input pairs under the two pulled interpretations.
A pair is forced precisely when a common open source can deliver it. -/
namespace SquareKit.FiniteTheory
open FirstOrderCompiler

abbrev Arity.count : Arity → Nat
  | .nullary => 0
  | .unary => 1
  | .binary => 2

def Arity.pack {X : Type} : (a : Arity) → (Fin a.count → X) → Val X a.input
  | .nullary, _ => ()
  | .unary, v => v 0
  | .binary, v => (v 0,v 1)

namespace Translation.Completion
open FirstOrderRelations
variable {σ : Vocabulary} {n m : Nat}

abbrev Cell (n m : Nat) := Value n × Value m
abbrev Letter (σ : Vocabulary) := {s : Symbol // s ∈ σ}

def asLink (s : Set (Cell n m)) : Link n m := fun x y => (x,y) ∈ s

theorem respects_iff (r : Link n m) (a : Arity)
    (f : Val (Value n) a.input → Value n) (g : Val (Value m) a.input → Value m) :
    Link.Respects r a f g ↔
      ∀ (v : Fin a.count → Cell n m), (∀ i, r (v i).1 (v i).2) →
        r (f (a.pack (fun i => (v i).1))) (g (a.pack (fun i => (v i).2))) := by
  cases a with
  | nullary =>
    exact ⟨fun h _ _ => h () () trivial,fun h _ _ _ => h Fin.elim0 fun i => i.elim0⟩
  | unary =>
    exact ⟨fun h v k => h _ _ (k 0),fun h x y k => h (fun _ => (x,y)) fun _ => k⟩
  | binary =>
    refine ⟨fun h v k => h _ _ ⟨k 0,k 1⟩,?_⟩
    intro h x y k
    apply h (fun i => if i.val = 0 then (x.1,y.1) else (x.2,y.2))
    intro i
    split
    · exact k.1
    · exact k.2

variable (l : Destination σ n) (r : Destination σ m)

abbrev width (s : Letter σ) := s.val.arity.count

def applyBoth (s : Letter σ) (v : Fin (width s) → Cell n m) : Cell n m :=
  let p := Op.call s.val s.property
  (l.pulled p (s.val.arity.pack fun i => (v i).1),
   r.pulled p (s.val.arity.pack fun i => (v i).2))

theorem closed_iff (s : Set (Cell n m)) :
    FiniteGeneration.Closed (applyBoth l r) s ↔ Destination.Local (asLink s) l r := by
  rw [← Destination.check_iff]
  constructor
  · exact fun h p _ => (respects_iff ..).mpr (h p)
  · exact fun h p => (respects_iff ..).mp (h p (List.mem_attach ..))

instance letters (σ : Vocabulary) : Fintype (Letter σ) :=
  Fintype.ofList σ.attach (List.mem_attach _)

def forced (s : Finset (Cell n m)) := FiniteGeneration.generate (applyBoth l r) s

theorem local_forced (s : Finset (Cell n m)) :
    Destination.Local (asLink (forced l r s)) l r :=
  (closed_iff l r _).mp (FiniteGeneration.closed _ _)

def span {Γ : Ctx} (x : Val (Value n) (context Γ)) (y : Val (Value m) (context Γ)) :
    Set (Cell n m) :=
  {z | ∃ t : Term (Op σ) Γ .base, (eval l.pulled t x, eval r.pulled t y) = z}

theorem span_closed {Γ : Ctx} (x : Val (Value n) (context Γ))
    (y : Val (Value m) (context Γ)) :
    FiniteGeneration.Closed (applyBoth l r) (span l r (Γ := Γ) x y) := by
  rintro ⟨⟨name,a⟩,h⟩ v hv
  cases a with
  | nullary => exact ⟨.prim (.call _ h) .unit,rfl⟩
  | unary =>
    obtain ⟨t,e⟩ := hv 0
    refine ⟨.prim (.call _ h) t,?_⟩
    change _ = (l.pulled (.call _ h) (v 0).1,r.pulled (.call _ h) (v 0).2)
    rw [← e]
    rfl
  | binary =>
    obtain ⟨t,e⟩ := hv 0
    obtain ⟨u,f⟩ := hv 1
    refine ⟨.prim (.call _ h) (.pair t u),?_⟩
    change _ = (l.pulled (.call _ h) ((v 0).1,(v 1).1),r.pulled (.call _ h) ((v 0).2,(v 1).2))
    rw [← e,← f]
    rfl

theorem environment (s : Set (Cell n m)) (vs : List (Cell n m)) (h : ∀ z ∈ vs, z ∈ s) :
    ∃ (Γ : Ctx) (x : Val (Value n) (context Γ)) (y : Val (Value m) (context Γ)),
      Related (Link.representation (asLink s)) (context Γ) x y ∧
      ∀ z ∈ vs, ∃ i : Var Γ .base, (lookup i x,lookup i y) = z := by
  induction vs with
  | nil => exact ⟨[],(),(),trivial,by simp⟩
  | cons a vs ih =>
    obtain ⟨Γ,x,y,k,v⟩ := ih fun z hz => h z (by simp [hz])
    refine ⟨.base :: Γ,(x,a.1),(y,a.2),⟨k,h a (by simp)⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · exact ⟨.here,rfl⟩
    · obtain ⟨i,e⟩ := v z tail
      exact ⟨.there i,e⟩

theorem weaken {s t : Set (Cell n m)} (k : s ⊆ t) (a : Ty)
    (x : Val (Value n) a) (y : Val (Value m) a)
    (h : Related (Link.representation (asLink s)) a x y) :
    Related (Link.representation (asLink t)) a x y := by
  induction a with
  | base => exact k h
  | unit => exact trivial
  | prod a b i j => exact ⟨i _ _ h.1,j _ _ h.2⟩

theorem attainable (s : Finset (Cell n m)) (z : Cell n m) :
    z ∈ forced l r s ↔
      ∃ (Γ : Ctx) (x : Val (Value n) (context Γ)) (y : Val (Value m) (context Γ)),
        Related (Link.representation (asLink s)) (context Γ) x y ∧
        z ∈ span l r (Γ := Γ) x y := by
  constructor
  · intro hz
    obtain ⟨Γ,x,y,k,v⟩ := environment s s.toList fun _ e => Finset.mem_toList.mp e
    refine ⟨Γ,x,y,k,?_⟩
    apply (FiniteGeneration.least _ s _ (span_closed l r (Γ := Γ) x y)).mpr _ hz
    intro a ha
    obtain ⟨i,hi⟩ := v a (Finset.mem_toList.mpr ha)
    exact ⟨.var i,hi⟩
  · rintro ⟨Γ,x,y,k,t,rfl⟩
    have h : (s : Set (Cell n m)) ⊆ forced l r s :=
      fun _ e => FiniteGeneration.subset_generate _ s e
    exact eval_related _ _ _ (local_forced l r s) t (weaken h _ x y k)

def Delivers (s : Finset (Cell n m)) (z : Cell n m) : Prop :=
  ∃ (Γ : Ctx) (x : Val (Value n) (context Γ)) (y : Val (Value m) (context Γ)),
    Related (Link.representation (asLink s)) (context Γ) x y ∧
    ∃ t : Term (Op σ) Γ .base, ∀ (a b : List Ty)
      (u : StackMachine.Stack (Value n) a) (v : StackMachine.Stack (Value m) b),
      StackMachine.run (meaning l.model)
        ((StackMachine.interpreted l.images (meaning l.model) t).code a) (x,u) = (z.1,u) ∧
      StackMachine.run (meaning r.model)
        ((StackMachine.interpreted r.images (meaning r.model) t).code b) (y,v) = (z.2,v)

theorem forced_iff (s : Finset (Cell n m)) (z : Cell n m) :
    z ∈ forced l r s ↔ Delivers l r s z := by
  rw [attainable]
  constructor
  · rintro ⟨Γ,x,y,k,t,rfl⟩
    refine ⟨Γ,x,y,k,t,?_⟩
    intro a b u v
    rw [StackMachine.interpreted_correct,StackMachine.interpreted_correct]
    exact ⟨rfl,rfl⟩
  · rintro ⟨Γ,x,y,k,t,h⟩
    have e := h [] [] () ()
    rw [StackMachine.interpreted_correct,StackMachine.interpreted_correct] at e
    have a := congrArg Prod.fst e.1
    have b := congrArg Prod.fst e.2
    exact ⟨Γ,x,y,k,t,Prod.ext a b⟩

def CompatibleSet (s : Set (Cell n m)) : Prop :=
  StackMachine.Across (Link.representation (asLink s)) l.images r.images
    (meaning l.model) (meaning r.model)

theorem compatible_iff (s : Set (Cell n m)) :
    CompatibleSet l r s ↔ FiniteGeneration.Closed (applyBoth l r) s :=
  (StackMachine.across_iff ..).trans (closed_iff l r s).symm

theorem least_forced (s : Finset (Cell n m)) (t : Set (Cell n m))
    (k : CompatibleSet l r t) :
    (forced l r s : Set (Cell n m)) ⊆ t ↔ (s : Set (Cell n m)) ⊆ t :=
  FiniteGeneration.least _ _ _ ((compatible_iff l r t).mp k)

theorem forced_by (s : Finset (Cell n m)) (z : Cell n m)
    (tree : FinitaryTerm (Letter σ) width ↥s)
    (e : tree.fold (applyBoth l r) Subtype.val = z) : z ∈ forced l r s :=
  (FiniteGeneration.mem_iff (applyBoth l r) s z).mpr ⟨tree,e⟩

theorem unavoidable (s : Finset (Cell n m)) (z : Cell n m)
    (tree : FinitaryTerm (Letter σ) width ↥s)
    (e : tree.fold (applyBoth l r) Subtype.val = z)
    (t : Set (Cell n m)) (h : CompatibleSet l r t) (k : (s : Set (Cell n m)) ⊆ t) :
    z ∈ t :=
  (least_forced l r s t h).mpr k (forced_by l r s z tree e)

theorem forced_compatible (s : Finset (Cell n m)) :
    CompatibleSet l r (forced l r s) :=
  (compatible_iff l r _).mpr (FiniteGeneration.closed _ _)

end Translation.Completion
end SquareKit.FiniteTheory
