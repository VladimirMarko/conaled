import Applications.Incremental.LocalFirst

/-! A missing dependency bit certifies reuse. A present one can
also be caused by a key in the same bucket. -/
open Incremental.Ordered
namespace Incremental.Postings.Affected
open LocalFirst
section
variable {A K : Type}

structure Bits where
  value : Nat

instance : Monoid Bits where
  mul u v := ⟨u.value ||| v.value⟩
  one := ⟨0⟩
  one_mul u := congrArg Bits.mk (Nat.zero_or u.value)
  mul_one u := congrArg Bits.mk (Nat.or_zero u.value)
  mul_assoc x y z := congrArg Bits.mk (Nat.or_assoc x.value y.value z.value)

variable (m : Format A K) (bucket : K → Nat)

def flags (v : K → Bool) (a : A) : First K × Bits :=
  (weight m v a,⟨match m.key a with | none => 0 | some k => 2^bucket k⟩)

def miss (i : Nat) (x : First K × Bits) := !(x.2.value.testBit i)

theorem miss_mul (i : Nat) (a b : First K × Bits) (h : miss i (a*b)) :
    miss i a ∧ miss i b := by
  change !((a.2.value ||| b.2.value).testBit i) = true at h
  simpa [miss,Nat.testBit_or] using h

theorem repair {t : Segment A (First K × Bits)} {xs : List A} {v w : K → Bool}
    (h : t.Represents (flags m bucket v) xs) (i : Nat)
    (off : ∀ k, bucket k ≠ i → v k = w k) :
    (t.reweight (flags m bucket w) (miss i)).Represents (flags m bucket w) xs := by
  apply (Segment.Represents.reweight h (g := flags m bucket w) (skip := miss i) ?_ ?_).1
  · intro a ha
    cases e : m.key a with
    | none => simp [flags,weight,e]
    | some k =>
      simp [flags,miss,e,Nat.testBit_two_pow] at ha
      simp [flags,weight,e,Option.filter,off k ha]
  · exact miss_mul i
end

variable {A K : Type} [DecidableEq K]
variable (m : Format A K) (bucket : K → Nat)

inductive Edit (A K : Type)
  | set (i : Nat) (x : A)
  | append (ys : List A)
  | touch (key : K) (visible : Bool)

def change (x : Input A K) : Edit A K → Input A K
  | .set i a => (x.1.set i a,x.2)
  | .append ys => (x.1++ys,x.2)
  | .touch k b => (x.1,Function.update x.2 k b)

abbrev Store (A K : Type) := Segment A (First K × Bits) × (K → Bool)

def update (s : Store A K) : Edit A K → Store A K
  | .set i a => ((s.1.replace (flags m bucket s.2) a i).tree,s.2)
  | .append ys => (s.1.join (Segment.prepare (flags m bucket s.2) ys),s.2)
  | .touch k b =>
    let next := Function.update s.2 k b
    (s.1.reweight (flags m bucket next) (miss (bucket k)),next)

def Correct (s : Store A K) (x : Input A K) :=
  s.2 = x.2 ∧ s.1.Represents (flags m bucket x.2) x.1

theorem preserve {s : Store A K} {x : Input A K} (h : Correct m bucket s x) (e : Edit A K) :
    Correct m bucket (update m bucket s e) (change x e) := by
  cases e with
  | set i a =>
    simp only [Correct,update,change,h.1,true_and]
    exact (h.2.replace a i).1
  | append ys =>
    simp only [Correct,update,change,h.1,true_and]
    exact .join h.2 (Segment.prepare_spec _ _).1
  | touch k b =>
    simp only [Correct,update,change,h.1,true_and]
    apply repair m bucket h.2
    intro a ha
    exact (Function.update_of_ne (fun e => ha (congrArg bucket e)) _ _).symm

def build (x : Input A K) : Store A K :=
  (Segment.prepare (flags m bucket x.2) x.1,x.2)

theorem history (x : Input A K) (es : List (Edit A K)) (k n : Nat) :
    let s := es.foldl (update m bucket) (build m bucket x)
    let y := es.foldl change x
    queryWith Prod.fst (fun _ => true) k n s.1 = scan k y.2 m n y.1 := by
  suffices ∀ s x, Correct m bucket s x →
      Correct m bucket (es.foldl (update m bucket) s) (es.foldl change x) by
    have g := this (build m bucket x) x ⟨rfl,(Segment.prepare_spec _ _).1⟩
    exact queryWith_eq m (MonoidHom.fst _ _) (v := (es.foldl change x).2) (w := (es.foldl change x).2)
      (fun _ => rfl) (fun _ => by simp) (g := fun _ => true) g.2 k n
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih => exact fun _ _ h => ih _ _ (preserve m bucket h e)
end Incremental.Postings.Affected
