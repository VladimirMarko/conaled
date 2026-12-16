import Code
import Search

namespace FirstOrderCompiler.Supply

def Seen (s : Nat → List α) (x : α) := ∃ m, ∀ n ≥ m, x ∈ s n

theorem Seen.next {s : Nat → List α} {x : α} {t : Nat → α → List β} {y : β}
    (h : Seen s x) (k : Seen (fun n => t n x) y) :
    Seen (fun n => (s n).flatMap (t n)) y := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨max a b, fun n hn => List.mem_flatMap.mpr ⟨x,h n (by omega),k n (by omega)⟩⟩

theorem Seen.later {s t : Nat → List α} {x : α} (h : Seen s x)
    (k : ∀ n, x ∈ s n → x ∈ t (n+1)) : Seen t x := by
  obtain ⟨a,h⟩ := h
  refine ⟨a+1, ?_⟩
  rintro (_ | n) hn
  · exfalso; omega
  · exact k n (h n (by omega))

def types : Nat → List Ty
  | 0 => []
  | n+1 =>
    let xs := types n
    [.base,.unit] ++ xs.flatMap fun a => xs.map fun b => .prod a b

theorem types_seen (a : Ty) : Seen types a := by
  induction a with
  | base | unit =>
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · exfalso; omega
    · simp [types]
  | prod a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨max i j + 1, ?_⟩
    rintro (_ | n) hn
    · exfalso; omega
    · simp [types, hi n (by omega), hj n (by omega)]

def contexts : Nat → List Ctx
  | 0 => []
  | n+1 => [] :: (types n).flatMap fun a => (contexts n).map (a :: ·)

theorem contexts_seen (Γ : Ctx) : Seen contexts Γ := by
  induction Γ with
  | nil =>
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · exfalso; omega
    · simp [contexts]
  | cons a Γ h =>
    obtain ⟨i,hi⟩ := types_seen a
    obtain ⟨j,hj⟩ := h
    refine ⟨max i j + 1, ?_⟩
    rintro (_ | n) hn
    · exfalso; omega
    · simp [contexts, hi n (by omega), hj n (by omega)]

def vars (a : Ty) : (Γ : Ctx) → List (Var Γ a)
  | [] => []
  | b :: Γ =>
    let tail := (vars a Γ).map (fun v => Var.there (b := b) v)
    if h : b = a then (h ▸ (Var.here : Var (b :: Γ) b)) :: tail else tail

theorem mem_vars (v : Var Γ a) : v ∈ vars a Γ := by
  induction v with
  | here => simp [vars]
  | there v ih =>
    rw [vars]
    split <;> simp [ih]

variable {P : Ty → Ty → Type}

abbrev Pool (P : Ty → Ty → Type) := (Γ : Ctx) → (a : Ty) → List (Term P Γ a)

def heads (t : Pool P) (Γ : Ctx) : (a : Ty) → List (Term P Γ a)
  | .unit => [.unit]
  | .base => []
  | .prod a b => (t Γ a).flatMap fun x => (t Γ b).map fun y => .pair x y

abbrev Ops (P : Ty → Ty → Type) := (a b : Ty) → List (P a b)

def terms (ps : Nat → Ops P) : Nat → Pool P
  | 0 => fun _ _ => []
  | n+1 => fun Γ a =>
    let t := terms ps n
    (vars a Γ).map Term.var ++ heads t Γ a ++
    (types n).flatMap fun b =>
      (t Γ (.prod a b)).map Term.fst ++
      (t Γ (.prod b a)).map Term.snd ++
      (t Γ b).flatMap fun x =>
        (t (b :: Γ) a).map (Term.letE x ·) ++ (ps n b a).map (Term.prim · x)

variable {ps : Nat → Ops P}

theorem terms_seen (hp : ∀ a b (p : P a b), Seen (fun n => ps n a b) p)
    (x : Term P Γ a) : Seen (fun n => terms ps n Γ a) x := by
  induction x with
  | var v =>
    refine ⟨1, ?_⟩
    rintro (_|n) hn
    · exfalso; omega
    simp only [terms]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem_vars v,rfl⟩))
  | unit =>
    refine ⟨1, ?_⟩
    rintro (_|n) hn
    · exfalso; omega
    simp only [terms,heads]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  | pair x y hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j+1, ?_⟩
    rintro (_|n) hn
    · exfalso; omega
    simp only [terms,heads]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hi n (by omega), List.mem_map.mpr ⟨_, hj n (by omega),rfl⟩⟩))
  | @fst Γ a b x h | @snd Γ b a x h =>
    obtain ⟨i,hi⟩ := types_seen b
    obtain ⟨j,hj⟩ := h
    refine ⟨max i j+1, ?_⟩
    rintro (_|n) hn
    · exfalso; omega
    simp only [terms]
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨b,hi n (by omega),List.mem_append_left _ ?_⟩
    rw [List.mem_append]
    first | exact Or.inl (List.mem_map.mpr ⟨x,hj n (by omega),rfl⟩)
          | exact Or.inr (List.mem_map.mpr ⟨x,hj n (by omega),rfl⟩)
  | @letE Γ b a x y hx hy | @prim b a Γ y x hx =>
    obtain ⟨i,hi⟩ := types_seen b
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := by first | exact hy | exact hp b a y
    refine ⟨max i (max j k)+1, ?_⟩
    rintro (_|n) hn
    · exfalso; omega
    simp only [terms]
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨b,hi n (by omega),List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x,hj n (by omega),?_⟩)⟩
    rw [List.mem_append]
    first | exact Or.inl (List.mem_map.mpr ⟨y,hk n (by omega),rfl⟩)
          | exact Or.inr (List.mem_map.mpr ⟨y,hk n (by omega),rfl⟩)

def substitutions (t : Pool P) (Δ : Ctx) : (Γ : Ctx) → List (Term.Sub P Γ Δ)
  | [] => [Term.Sub.terminal]
  | a :: Γ => (t Δ a).flatMap fun x =>
    (substitutions t Δ Γ).map fun s => Term.Sub.pair s x

theorem subs_seen {t : Nat → Pool P}
    (ht : ∀ Γ a (x : Term P Γ a), Seen (fun n => t n Γ a) x)
    (s : Term.Sub P Γ Δ) : Seen (fun n => substitutions (t n) Δ Γ) (@s) := by
  induction Γ with
  | nil =>
    exact ⟨0, fun _ _ => List.mem_singleton.mpr (Term.Sub.terminal_unique s)⟩
  | cons a Γ ih =>
    let tail : Term.Sub P Γ Δ := Term.Sub.comp Term.Sub.drop s
    obtain ⟨i,hi⟩ := ht Δ a (s .here)
    obtain ⟨j,hj⟩ := ih tail
    refine ⟨max i j, fun n hn => ?_⟩
    simp only [substitutions]
    refine List.mem_flatMap.mpr ⟨_,hi n (by omega), List.mem_map.mpr ⟨_,hj n (by omega),?_⟩⟩
    exact Term.Sub.pair_unique s

end FirstOrderCompiler.Supply
