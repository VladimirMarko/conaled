import Applications.Containers.OpenTerm

/-! Single-sorted scoped arithmetic. The same fold handles ordinary values,
smooth maps and computations reading a stream of independent inputs. -/
namespace Applications.AD.Scalar
open SquareKit.DependentTheoryMaps Applications.Containers.OpenTerm

inductive Op where
  | plus | times | square | bind

abbrev sig : Signature where
  Symbol := Op
  arity s := match s with
    | .square => 1
    | _ => 2
  binds s i := match s with
    | .bind => i.val
    | _ => 0

abbrev Term := Expr sig
variable {V W X Y : Type}

def add (a b : Term V) : Term V :=
  .app Op.plus (fun i => (if i.val = 0 then a else b).rename Sum.inr)

def mul (a b : Term V) : Term V :=
  .app Op.times (fun i => (if i.val = 0 then a else b).rename Sum.inr)

def square (a : Term V) : Term V :=
  .app Op.square (fun _ => a.rename Sum.inr)

def letE (a : Term V) (b : Term (Fin 1 ⊕ V)) : Term V :=
  .app Op.bind (fun i => match (show Fin 2 from i) with
    | ⟨0,_⟩ => a.rename Sum.inr
    | ⟨1,_⟩ => b)

structure Ops (X : Type) where
  add : X → X → X
  mul : X → X → X
  square : X → X
  bind : X → (X → X) → X

def base (ρ : V → X) : Fin 0 ⊕ V → X := Sum.elim Fin.elim0 ρ
def push (ρ : V → X) (x : X) : Fin 1 ⊕ V → X := Sum.elim (fun _ => x) ρ

def eval (o : Ops X) : {V : Type} → Term V → (V → X) → X
  | _, .var v, ρ => ρ v
  | _, .app Op.plus a, ρ => o.add (eval o (a 0) (base ρ)) (eval o (a 1) (base ρ))
  | _, .app Op.times a, ρ => o.mul (eval o (a 0) (base ρ)) (eval o (a 1) (base ρ))
  | _, .app Op.square a, ρ => o.square (eval o (a 0) (base ρ))
  | _, .app Op.bind a, ρ => o.bind (eval o (a 0) (base ρ)) (fun x => eval o (a 1) (push ρ x))

theorem rename (o : Ops X) (t : Term V) (f : V → W) (ρ : W → X) :
    eval o (t.rename f) ρ = eval o t (ρ ∘ f) := by
  induction t generalizing W with
  | var => rfl
  | app s a ih =>
    have h : base ρ ∘ Sum.map (id : Fin 0 → _) f = base (ρ ∘ f) := by
      funext i; cases i <;> rfl
    have k (x : X) : push ρ x ∘ Sum.map (id : Fin 1 → _) f = push (ρ ∘ f) x := by
      funext i; cases i <;> rfl
    cases s <;> simp only [Expr.rename,eval,ih,h]
    congr 1
    · exact (ih 0 (Sum.map id f) (base ρ)).trans (congrArg _ h)
    · funext x
      exact (ih 1 (Sum.map id f) (push ρ x)).trans (congrArg _ (k x))

theorem subst (o : Ops X) (t : Term V) (σ : V → Term W) (ρ : W → X) :
    eval o (t.subst σ) ρ = eval o t (fun i => eval o (σ i) ρ) := by
  induction t generalizing W with
  | var => rfl
  | app s a ih =>
    have lift (n : Nat) (x : Fin n → X) :
        (fun i => eval o (Expr.lift σ i) (Sum.elim x ρ)) =
          Sum.elim x (fun i => eval o (σ i) ρ) := by
      funext i
      cases i with
      | inl => rfl
      | inr => rw [Expr.lift,rename]; rfl
    cases s <;> simp only [Expr.subst,eval,ih,base,push,lift]
    congr 1
    · exact (ih 0 (Expr.lift σ) (base ρ)).trans (congrArg _ (lift 0 Fin.elim0))
    · funext x
      exact (ih 1 (Expr.lift σ) (push ρ x)).trans (congrArg _ (lift 1 (fun _ => x)))

theorem eval_let (o : Ops X) (a : Term V) (b : Term (Fin 1 ⊕ V)) (ρ : V → X) :
    eval o (letE a b) ρ = o.bind (eval o a ρ) (fun x => eval o b (push ρ x)) := by
  change o.bind (eval o (a.rename Sum.inr) (base ρ)) _ = _
  rw [rename]
  rfl

/-- A stream processor consumes one value per free use, even when
the binder receiving that value discards it. -/
abbrev Read (X : Type) := List X → X × List X

def next (fallback : X) : Read X
  | [] => (fallback, [])
  | x :: xs => (x,xs)

def binary (f : X → X → X) (a b : Read X) : Read X := fun xs =>
  let (x,ys) := a xs
  let (y,zs) := b ys
  (f x y,zs)

def stream (o : Ops X) : Ops (Read X) where
  add := binary o.add
  mul := binary o.mul
  square a xs := let r := a xs; (o.square r.1,r.2)
  bind a b xs := let r := a xs; b (fun ys => (r.1,ys)) r.2

def blocks (t : Term V) (k : V → List X) :=
  Positions.collect (fun _ _ => ()) (fun v _ => k v) () t

theorem blocks_eq (t : Term V) (k : V → List X) :
    blocks t k = (ports t).flatMap k := by
  rw [blocks,Positions.collect_eq,ports,List.flatMap_map]

/-- A read realizes a value on one block, leaving every suffix intact. -/
def Realizes (p : X → Y) (r : Read X) (l : List X) (y : Y) : Prop :=
  ∀ tail, ∃ x, r (l ++ tail) = (x,tail) ∧ p x = y

structure Model (o : Ops X) (q : Ops Y) (p : X → Y) : Prop where
  add : ∀ x y, p (o.add x y) = q.add (p x) (p y)
  mul : ∀ x y, p (o.mul x y) = q.mul (p x) (p y)
  square : ∀ x, p (o.square x) = q.square (p x)
  bind : ∀ x f, q.bind x f = f x

theorem Realizes.binary {p : X → Y} {a b : Read X} {l r : List X} {x y : Y}
    (ha : Realizes p a l x) (hb : Realizes p b r y)
    {f : X → X → X} {g : Y → Y → Y} (h : ∀ u v, p (f u v) = g (p u) (p v)) :
    Realizes p (Scalar.binary f a b) (l ++ r) (g x y) := by
  intro tail
  obtain ⟨u,e,rfl⟩ := ha (r ++ tail)
  obtain ⟨v,d,rfl⟩ := hb tail
  exact ⟨f u v,by simp [Scalar.binary,e,d],h _ _⟩

private theorem split_blocks (s : sig.Symbol) (b : (i : Fin (sig.arity s)) →
    Term (Fin (sig.binds s i) ⊕ V)) (k : V → List X) :
    blocks (.app s b) k = (List.finRange (sig.arity s)).flatMap
      (fun i => blocks (b i) (Sum.elim (fun _ => []) k)) := by
  unfold blocks
  rw [Positions.collect]
  congr 1
  funext i
  congr 1
  funext z u
  cases z <;> rfl

private theorem empty (k : V → List X) :
    Sum.elim (fun _ : Fin 0 => []) k = base k := by
  funext z
  rcases z with j|v
  · exact Fin.elim0 j
  · rfl

theorem realize {o : Ops X} {q : Ops Y} {p : X → Y} (m : Model o q p)
    (t : Term V) (a : V → Read X) (k : V → List X) (ρ : V → Y)
    (h : ∀ i, Realizes p (a i) (k i) (ρ i)) :
    Realizes p (eval (stream o) t a) (blocks t k) (eval q t ρ) := by
  induction t with
  | var i => simpa [blocks,Positions.collect,eval] using h i
  | app s b ih =>
    have zero : ∀ i, Realizes p (base a i) (base k i) (base ρ i) := by
      rintro (j|v)
      · exact Fin.elim0 j
      · exact h v
    rw [split_blocks]
    cases s with
    | plus | times =>
      have l := ih 0 _ _ _ zero
      have r := ih 1 _ _ _ zero
      all_goals
        rw [show List.finRange 2 = [0,1] by rfl]
        simp only [eval,List.flatMap_cons,List.flatMap_nil,List.append_nil,empty]
        first | exact l.binary r m.add | exact l.binary r m.mul
    | square =>
      have l := ih 0 _ _ _ zero
      intro tail
      obtain ⟨x,hx,ex⟩ := l tail
      refine ⟨o.square x,?_,(m.square _).trans (congrArg _ ex)⟩
      rw [show List.finRange 1 = [0] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,empty]
      simp only [stream] at hx
      simp only [eval,stream,hx]
    | bind =>
      have l := ih 0 _ _ _ zero
      intro tail
      let r := blocks (b 1) (push k [])
      obtain ⟨x,hx,ex⟩ := l (r ++ tail)
      have hh : ∀ i, Realizes p (push a (fun ys => (x,ys)) i) (push k [] i)
          (push ρ (p x) i) := by
        rintro (j|v)
        · exact fun _ => ⟨x,rfl,rfl⟩
        · exact h v
      obtain ⟨y,hy,ey⟩ := ih 1 _ _ _ hh tail
      refine ⟨y,?_,?_⟩
      · rw [show List.finRange 2 = [0,1] by rfl]
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
        erw [empty k]
        change eval (stream o) (b 1) (push a (fun ys =>
          ((eval (stream o) (b 0) (base a) (_ ++ (r ++ tail))).1,ys)))
          (eval (stream o) (b 0) (base a) (_ ++ (r ++ tail))).2 = _
        rw [hx]
        exact hy
      · simp [eval,m.bind,← ex,ey]

theorem read_values {o : Ops X} {q : Ops Y} {p : X → Y} (m : Model o q p)
    (t : Term V) (d : X) (x : V → X) (tail : List X) :
    ∃ z, eval (stream o) t (fun _ => next d) ((ports t).map x ++ tail) = (z,tail) ∧
      p z = eval q t (p ∘ x) := by
  have h := realize m t (fun _ => next d) (fun i => [x i]) (p ∘ x)
    (fun i _ => ⟨x i,rfl,rfl⟩)
  rw [blocks_eq] at h
  have e : (ports t).flatMap (fun i => [x i]) = (ports t).map x := by
    induction ports t <;> simp_all
  rw [e] at h
  exact h tail

/-- Substituted expressions consume an ordered block per outer use. -/
theorem read_subst {o : Ops X} {q : Ops Y} {p : X → Y} (m : Model o q p)
    (t : Term V) (σ : V → Term W) (d : X) (x : W → X) (tail : List X) :
    ∃ z, eval (stream o) (t.subst σ) (fun _ => next d)
        ((ports t).flatMap (fun i => (ports (σ i)).map x) ++ tail) = (z,tail) ∧
      p z = eval q t (fun i => eval q (σ i) (p ∘ x)) := by
  rw [subst]
  have h := realize m t (fun i => eval (stream o) (σ i) (fun _ => next d))
    (fun i => (ports (σ i)).map x) (fun i => eval q (σ i) (p ∘ x))
    (fun i => read_values m (σ i) d x)
  rw [blocks_eq] at h
  exact h tail

/-- Simulate the processor on every input, including unequal values for
two uses of a single name. The suffix is part of the observation. -/
def Sim (p : X → Y) (a : Read X) (b : Read Y) : Prop :=
  ∀ xs, b (xs.map p) = (p (a xs).1,(a xs).2.map p)

theorem Sim.binary {p : X → Y} {a b : Read X} {u v : Read Y}
    (ha : Sim p a u) (hb : Sim p b v)
    {f : X → X → X} {g : Y → Y → Y} (h : ∀ x y, p (f x y) = g (p x) (p y)) :
    Sim p (Scalar.binary f a b) (Scalar.binary g u v) := by
  intro xs
  simp [Scalar.binary,ha xs,hb (a xs).2,h]

theorem simulate {o : Ops X} {q : Ops Y} {p : X → Y} (m : Model o q p)
    (t : Term V) (a : V → Read X) (b : V → Read Y)
    (h : ∀ i, Sim p (a i) (b i)) :
    Sim p (eval (stream o) t a) (eval (stream q) t b) := by
  induction t with
  | var i => exact h i
  | app s c ih =>
    have zero : ∀ i, Sim p (base a i) (base b i) := by
      rintro (j|v)
      · exact Fin.elim0 j
      · exact h v
    cases s with
    | plus | times =>
      have l := ih 0 _ _ zero
      have r := ih 1 _ _ zero
      first | exact l.binary r m.add | exact l.binary r m.mul
    | square =>
      intro xs
      have e := ih 0 _ _ zero xs
      simp only [stream] at e
      simp only [eval,stream,e,m.square]
    | bind =>
      intro xs
      let x := (eval (stream o) (c 0) (base a) xs).1
      have e := ih 0 _ _ zero xs
      have hh : ∀ i, Sim p (push a (fun ys => (x,ys)) i)
          (push b (fun ys => (p x,ys)) i) := by
        rintro (j|v)
        · exact fun _ => rfl
        · exact h v
      simp only [stream] at e
      simp only [eval,stream,e]
      exact ih 1 _ _ hh _

/-- Evaluate a sequence of readers, retaining the unconsumed tail. -/
def scan (a : W → Read X) : List W → List X → List X × List X
  | [], xs => ([],xs)
  | w :: ws, xs =>
    let u := a w xs
    let r := scan a ws u.2
    (u.1 :: r.1,r.2)

theorem scan_append (a : W → Read X) (l r : List W) (xs : List X) :
    scan a (l ++ r) xs =
      let u := scan a l xs
      let v := scan a r u.2
      (u.1 ++ v.1,v.2) := by
  induction l generalizing xs with
  | nil => rfl
  | cons w l ih => simp [scan,ih]

/-- Running the left processor directly agrees with running the right
one after preprocessing its block. Both residual streams are specified. -/
def Factors (a : W → Read X) (l : List W) (b c : Read X) : Prop :=
  ∀ xs, (b xs).2 = (scan a l xs).2 ∧
    ∀ ys, c ((scan a l xs).1 ++ ys) = ((b xs).1,ys)

theorem Factors.binary {a : W → Read X} {l r : List W} {b c u v : Read X}
    (h : Factors a l b c) (k : Factors a r u v) (f : X → X → X) :
    Factors a (l ++ r) (Scalar.binary f b u) (Scalar.binary f c v) := by
  intro xs
  obtain ⟨e,d⟩ := h xs
  obtain ⟨g,j⟩ := k (scan a l xs).2
  simp [scan_append,Scalar.binary,e,d,g,j]

theorem fusion (o : Ops X) (t : Term V) (a : W → Read X) (k : V → List W)
    (b c : V → Read X) (h : ∀ v, Factors a (k v) (b v) (c v)) :
    Factors a (blocks t k) (eval (stream o) t b) (eval (stream o) t c) := by
  induction t with
  | var v => simpa [blocks,Positions.collect,eval] using h v
  | app s d ih =>
    have zero : ∀ i, Factors a (base k i) (base b i) (base c i) := by
      rintro (j|v)
      · exact Fin.elim0 j
      · exact h v
    rw [split_blocks]
    cases s with
    | plus | times =>
      rw [show List.finRange 2 = [0,1] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,empty]
      exact (ih 0 _ _ _ zero).binary (ih 1 _ _ _ zero) _
    | square =>
      rw [show List.finRange 1 = [0] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,empty]
      intro xs
      obtain ⟨e,r⟩ := ih 0 _ _ _ zero xs
      simp only [stream] at e r
      simp [eval,stream,e,r]
    | bind =>
      rw [show List.finRange 2 = [0,1] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      erw [empty k]
      intro xs
      obtain ⟨e,r⟩ := ih 0 _ _ _ zero xs
      let x := (eval (stream o) (d 0) (base b) xs).1
      let pureX : Read X := fun ys => (x,ys)
      have hh : ∀ i, Factors a (push k [] i) (push b pureX i) (push c pureX i) := by
        rintro (j|v)
        · exact fun _ => ⟨rfl,fun _ => rfl⟩
        · exact h v
      have z := ih 1 _ _ _ hh (scan a (blocks (d 0) (base k)) xs).2
      simp only [stream] at e r
      simp only [eval,stream,scan_append,List.append_assoc,e,r]
      exact z

theorem fusion_subst (o : Ops X) (t : Term V) (σ : V → Term W) (d : X) :
    Factors (fun v => eval (stream o) (σ v) (fun _ => next d)) (ports t)
      (eval (stream o) (t.subst σ) (fun _ => next d))
      (eval (stream o) t (fun _ => next d)) := by
  rw [subst]
  have e : blocks t (fun v => [v]) = ports t := by
    rw [blocks_eq]
    induction ports t <;> simp_all
  rw [← e]
  exact fusion o t _ _ _ _ (fun _ _ => ⟨rfl,fun _ => rfl⟩)


private theorem scan_next (d : X) (l : List V) (xs tail : List X)
    (h : xs.length = l.length) :
    scan (fun _ => next d) l (xs ++ tail) = (xs,tail) := by
  induction l generalizing xs with
  | nil => simp at h; subst xs; rfl
  | cons v l ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => simp [scan,next,ih xs (by simpa using h)]

theorem suffix (o : Ops X) (t : Term V) (d : X) (xs tail : List X)
    (h : xs.length = (ports t).length) :
    eval (stream o) t (fun _ => next d) (xs ++ tail) =
      ((eval (stream o) t (fun _ => next d) xs).1,tail) := by
  have e := (fusion_subst o t (fun v => .var v) d xs).2 tail
  have k := scan_next d (ports t) xs [] h
  rw [List.append_nil] at k
  simp only [Expr.subst_id,eval,k] at e
  exact e

end Applications.AD.Scalar
