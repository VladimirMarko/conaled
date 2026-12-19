import Applications.Progress.RelationalFusion

/-! Left-first fusion for two independent producers. The held value
determines which input owns the next transition. -/
namespace Progress.StreamRefinement
open Sequence SpineObservations

variable {S T U Z A B C D E F : Type}
  {f : Producer S A} {g : Producer T B} {h : Producer U C} {j : Producer Z D}
  {R : S → T → Nat → Prop} {P : U → Z → Nat → Prop}
  {V : A → B → Prop} {W : C → D → Prop} {H : E → F → Prop}
  {k l : Nat}

/-- The left emission is internal. A right emission consumes the held
value and produces the combined result in that same transition. -/
def zipWith (op : A × C → E) (f : Producer S A) (h : Producer U C) :
    Producer (Cursor S U A) E
  | ⟨s,u,none⟩ =>
    match f s with
    | .inr t => .inr ⟨t,u,none⟩
    | .inl (a,t) => .inr ⟨t,u,some a⟩
  | ⟨s,u,some a⟩ =>
    match h u with
    | .inr v => .inr ⟨s,v,some a⟩
    | .inl (c,v) => .inl (op (a,c),⟨s,v,none⟩)

def Paired (R : S → T → Nat → Prop) (P : U → Z → Nat → Prop) (V : A → B → Prop)
    (x : Cursor S U A) (y : Cursor T Z B) (p : Nat) : Prop :=
  ∃ i r, R x.left y.left i ∧ P x.right y.right r ∧
    Option.Rel V x.held y.held ∧ p = i + r

theorem paired_start {s t u z i r} (left : R s t i) (right : P u z r) :
    Paired R P V ⟨s,u,none⟩ ⟨t,z,none⟩ (i+r) :=
  ⟨i,r,left,right,.none,rfl⟩

theorem zip (left : StreamRefinement f g R V k) (right : StreamRefinement h j P W l)
    {op : A × C → E} {spec : B × D → F}
    (law : ∀ a b c d, V a b → W c d → H (op (a,c)) (spec (b,d))) :
    StreamRefinement (zipWith op f h) (zipWith spec g j) (Paired R P V) H (max k l) := by
  rintro ⟨s,u,x⟩ ⟨t,z,y⟩ _ ⟨i,r,hs,hu,held,rfl⟩
  change Option.Rel V x y at held
  cases held with
  | none =>
    have step := left hs
    change Pulse R V k i t (f s) (g t) at step
    rw [zipWith, zipWith]
    generalize f s = a at step ⊢
    generalize g t = b at step ⊢
    cases step with
    | wait e cost => exact .wait ⟨_,_,e,hu,.none,rfl⟩ (by omega)
    | skip e cost => exact .skip ⟨_,_,e,hu,.none,rfl⟩ (by omega)
    | emit v e cost => exact .skip ⟨_,_,e,hu,.some v,rfl⟩ (by omega)
  | some v =>
    have step := right hu
    change Pulse P W l r z (h u) (j z) at step
    rw [zipWith, zipWith]
    generalize h u = a at step ⊢
    generalize j z = b at step ⊢
    cases step with
    | wait e cost => exact .wait ⟨_,_,hs,e,.some v,rfl⟩ (by omega)
    | skip e cost => exact .skip ⟨_,_,hs,e,.some v,rfl⟩ (by omega)
    | emit w e cost => exact .emit (law _ _ _ _ v w) ⟨_,_,hs,e,.none,rfl⟩ (by omega)

/-- Equality on the entire cursor, including starts partway through a pair. -/
theorem zip_step (op : A × C → E) (f : Producer S A) (h : Producer U C) :
    embed (zipWith op f h) = through (some ∘ op) (pair (embed f) (embed h)) := by
  funext x
  rcases x with ⟨s,u,_|a⟩
  · cases e : f s with
    | inl v => rcases v with ⟨_,_⟩; simp [embed, zipWith, through, pair, e]
    | inr => simp [embed, zipWith, through, pair, e]
  · cases e : h u with
    | inl v => rcases v with ⟨_,_⟩; simp [embed, zipWith, through, pair, e]
    | inr => simp [embed, zipWith, through, pair, e]

def binary (op : A × C → E) (x : Pipeline Source A) (y : Pipeline Source C) :
    Pipeline Source E :=
  Pipeline.send op (Pipeline.combine x y)

/-- Substitute independently compiled subpipelines by supplying their
observation laws. No lockstep timing assumption enters the semantic fold. -/
theorem zip_square (op : A × C → E) {s : S} {u : U}
    {x : Pipeline Source A} {y : Pipeline Source C}
    (left : observations f s = x.fold semantic (fun _ => decode))
    (right : observations h u = y.fold semantic (fun _ => decode)) :
    observations (zipWith op f h) ⟨s,u,none⟩ =
      (binary op x y).fold semantic (fun _ => decode) := by
  rw [← embed_square, zip_step, map_square, pair_square, embed_square, embed_square, left, right]
  rfl

variable {op : A × C → E} {s t : S} {u v : U} {a : A} {c : C} {m n : Nat}

theorem held_next (op : A × C → E) (f : Producer S A) (s : S) (a : A)
    (right : Evaluates h u (c,v) n) :
    Evaluates (zipWith op f h) ⟨s,u,some a⟩ (op (a,c),⟨s,v,none⟩) n := by
  generalize eq : (c,v) = out at right
  induction right with
  | done e => cases eq; exact .done (by rw [zipWith,e])
  | next e _ ih => exact .next (by rw [zipWith,e]) (ih eq)

theorem zip_next (op : A × C → E) (left : Evaluates f s (a,t) m)
    (right : Evaluates h u (c,v) n) :
    Evaluates (zipWith op f h) ⟨s,u,none⟩ (op (a,c),⟨t,v,none⟩) (m+n) := by
  generalize eq : (a,t) = out at left
  induction left with
  | done e =>
    cases eq
    rw [Nat.one_add]
    exact .next (by rw [zipWith,e]) (held_next op f t a right)
  | next e _ ih =>
    rw [Nat.succ_add]
    exact .next (by rw [zipWith,e]) (ih eq)

theorem zip_delivery (op : A × C → E) {xs ys}
    (left : Delivers f s xs t m) (right : Delivers h u ys v n)
    (len : xs.length = ys.length) :
    Delivers (zipWith op f h) ⟨s,u,none⟩ ((xs.zip ys).map op) ⟨t,v,none⟩ (m+n) := by
  induction left generalizing u ys n with
  | nil =>
    cases right with
    | nil => exact .nil _
    | cons => contradiction
  | cons first _ ih =>
    cases right with
    | nil => contradiction
    | cons second rest =>
      simpa only [List.zip_cons_cons, List.map_cons, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using
        Delivers.cons (zip_next op first second) (ih rest (Nat.succ.inj len))

/-- A held left value has already paid its entire left cost. -/
private theorem split_next {x : Cursor S U A} {out : E × Cursor S U A}
    (e : Evaluates (zipWith op f h) x out n) :
    ∃ a c t v i r, (match x.held with
      | none => Evaluates f x.left (a,t) i
      | some b => a = b ∧ t = x.left ∧ i = 0) ∧
      Evaluates h x.right (c,v) r ∧ out = (op (a,c),⟨t,v,none⟩) ∧ n = i+r := by
  induction e with
  | @done x out e =>
    rcases x with ⟨s,u,_|b⟩
    · rw [zipWith] at e
      split at e <;> contradiction
    · rw [zipWith] at e
      split at e
      · contradiction
      · rename_i c v he
        cases e
        exact ⟨b,c,s,v,0,1,⟨rfl,rfl,rfl⟩,.done he,rfl,rfl⟩
  | @next x y out n e _ ih =>
    rcases x with ⟨s,u,_|b⟩
    · rw [zipWith] at e
      split at e
      · rename_i t he
        cases e
        obtain ⟨a,c,w,v,i,r,l,d,eq,cost⟩ := ih
        exact ⟨a,c,w,v,i+1,r,.next he l,d,eq,by omega⟩
      · rename_i a t he
        cases e
        obtain ⟨b,c,w,v,i,r,l,d,eq,cost⟩ := ih
        change b = a ∧ w = t ∧ i = 0 at l
        obtain ⟨rfl,rfl,rfl⟩ := l
        exact ⟨_,c,_,v,1,r,.done he,d,eq,by omega⟩
    · rw [zipWith] at e
      split at e
      · rename_i v he
        cases e
        obtain ⟨a,c,t,w,i,r,l,d,eq,cost⟩ := ih
        exact ⟨a,c,t,w,i,r+1,l,.next he d,eq,by omega⟩
      · contradiction

theorem split_delivery {xs : List E} {z : Cursor S U A}
    (e : Delivers (zipWith op f h) ⟨s,u,none⟩ xs z n) :
    ∃ ys ws i r, Delivers f s ys z.left i ∧ Delivers h u ws z.right r ∧
      ys.length = xs.length ∧ ws.length = xs.length ∧ xs = (ys.zip ws).map op ∧
      z.held = none ∧ n = i+r := by
  generalize eq : (⟨s,u,none⟩ : Cursor S U A) = x at e
  induction e generalizing s u with
  | nil => cases eq; exact ⟨[],[],0,0,.nil _,.nil _,rfl,rfl,rfl,rfl,rfl⟩
  | cons first _ ih =>
    cases eq
    obtain ⟨a,c,t,v,i,r,l,d,eq,cost⟩ := split_next first
    cases eq
    obtain ⟨ys,ws,j,k,dy,dw,ly,lw,rfl,endHeld,sum⟩ := ih (s := t) (u := v) rfl
    exact ⟨a::ys,c::ws,i+j,r+k,.cons l dy,.cons d dw,congrArg Nat.succ ly,congrArg Nat.succ lw,
      rfl,endHeld,by omega⟩

theorem zip_productive_iff :
    Productive (zipWith op f h) ⟨s,u,none⟩ ↔ Productive f s ∧ Productive h u := by
  constructor
  · intro prod
    constructor
    · intro n
      obtain ⟨_,_,_,len,e⟩ := prod n
      obtain ⟨_,_,_,_,d,_,l,_⟩ := split_delivery e
      exact ⟨_,_,_,l.trans len,d⟩
    · intro n
      obtain ⟨_,_,_,len,e⟩ := prod n
      obtain ⟨_,_,_,_,_,d,_,l,_⟩ := split_delivery e
      exact ⟨_,_,_,l.trans len,d⟩
  · rintro ⟨left,right⟩ n
    obtain ⟨_,_,_,l,x⟩ := left n
    obtain ⟨_,_,_,r,y⟩ := right n
    exact ⟨_,_,_,by simp [l,r],zip_delivery op x y (l.trans r.symm)⟩

open SquareKit PartialSpine

/-- Recover the left observation already consumed by the cursor before
comparing the two remaining input ideals. -/
theorem held_square (op : A × C → E) (f : Producer S A) (h : Producer U C)
    (s : S) (u : U) (a : A) :
    observations (zipWith op f h) ⟨s,u,some a⟩ =
      Observations.map op (Observations.zipLeft (Observations.cons a (observations f s))
        (observations h u)) := by
  rw [← embed_square, zip_step, map_square, ← embed_square f, ← embed_square h]
  apply congrArg (Observations.map op)
  apply SetLike.ext
  intro x
  rw [Observations.mem_zipLeft]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨_,(Observations.mem_cons _ _ _).mpr (.inr ⟨_,⟨n,le_rfl⟩,rfl⟩),
      _,⟨n,le_rfl⟩,le_trans e (upper _ _ _ _ _ n)⟩
  · rintro ⟨y,hy,z,⟨n,hz⟩,e⟩
    obtain ⟨m,hm⟩ : ∃ m, y ≤ cons a (observe (embed f) m s) := by
      rcases (Observations.mem_cons _ _ _).mp hy with rfl | ⟨_,⟨m,hx⟩,rfl⟩
      · exact ⟨0,bot_le⟩
      · exact ⟨m,Below.cons a hx⟩
    exact ⟨m+n,le_trans e (le_trans (zipLeft_mono_left _ hm)
      (le_trans (zipLeft_mono_right _ hz) (lower (embed f) (embed h) s u (some a) m n)))⟩

/-- Exact compiler connection for two fused filter/map sources followed
by zip and a binary operation. Includes seeds and all reachable or
unreachable cursor transitions. -/
theorem compiled_binary {X Y : Type} (op : A × C → E)
    (p : X → Bool) (a : X → A) (x : Producer S X) (s : S)
    (q : Y → Bool) (c : Y → C) (y : Producer U Y) (u : U) :
    (binary op (plan p a ⟨S,s,embed x⟩) (plan q c ⟨U,u,embed y⟩)).fold machine
      (fun _ => id) =
      (⟨Cursor S U A,⟨s,u,none⟩,embed (zipWith op (fuse p a x) (fuse q c y))⟩ : Source E) := by
  rw [zip_step, fuse_step, fuse_step]
  rfl

end Progress.StreamRefinement
