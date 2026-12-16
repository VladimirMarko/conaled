import Supply

namespace FirstOrderCompiler.Supply
open Equation
variable {I : Type} {P : Ty → Ty → Type} (A : I → Equation P)

def entry (s : Step A ps e) : Label A := ⟨ps,e,s⟩

def block (cs : List Ctx) (ts : List Ty) (t : Pool P) (x : Term P Γ a) :
    List (Label A) :=
  entry A (.refl x) ::
    ((ts.flatMap fun b =>
       ((t Γ b).flatMap fun y => [entry A (.fst x y),entry A (.snd x y)]) ++
       (t (a :: Γ) b).map fun u => entry A (.beta x u)) ++
    (t Γ a).flatMap fun y =>
      entry A (.symm x y) ::
       ((t Γ a).map (fun z => entry A (.trans x y z)) ++
        (cs.flatMap fun Δ => (substitutions t Δ Γ).map fun s => entry A (.inst x y s)) ++
        ts.flatMap fun b => (t (a :: Γ) b).map fun u => entry A (.use x y u)))

def labels (ks : List I) (cs : List Ctx) (ts : List Ty) (t : Pool P) : List (Label A) :=
  ks.map (fun k => entry A (.law k)) ++
    cs.flatMap fun Γ => ts.flatMap fun a => (t Γ a).flatMap (block A cs ts t)

theorem block_mem {Γ : Ctx} {a : Ty} {x : Term P Γ a} {cs ts t ks}
    (hc : Γ ∈ cs) (ha : a ∈ ts) (hx : x ∈ t Γ a) (h : l ∈ block A cs ts t x) :
    l ∈ labels A ks cs ts t :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hc,List.mem_flatMap.mpr
    ⟨_,ha,List.mem_flatMap.mpr ⟨_,hx,h⟩⟩⟩)

def full (ks : Nat → List I) (ps : Nat → Ops P) (n : Nat) :=
  labels A (ks n) (contexts n) (types n) (terms ps n)

theorem from_block {ks : Nat → List I} {ps : Nat → Ops P}
    (hp : ∀ a b (p : P a b), Seen (fun n => ps n a b) p)
    (x : Term P Γ a)
    (h : Seen (fun n => block A (contexts n) (types n) (terms ps n) x) l) :
    Seen (full A ks ps) l := by
  obtain ⟨i,hi⟩ := contexts_seen Γ
  obtain ⟨j,hj⟩ := types_seen a
  obtain ⟨k,hx⟩ := terms_seen hp x
  obtain ⟨m,hm⟩ := h
  exact ⟨i+j+k+m, fun n hn => block_mem A (hi n (by omega)) (hj n (by omega))
    (hx n (by omega)) (hm n (by omega))⟩

theorem fair {ks : Nat → List I} {ps : Nat → Ops P}
    (hk : ∀ k, Seen ks k)
    (hp : ∀ a b (p : P a b), Seen (fun n => ps n a b) p)
    (l : Label A) : Seen (full A ks ps) l := by
  have ht := fun Γ a (x : Term P Γ a) => terms_seen hp x
  rcases l with ⟨_,_,s⟩
  cases s with
  | law k =>
    obtain ⟨m,h⟩ := hk k
    exact ⟨m, fun n hn => List.mem_append_left _ (List.mem_map.mpr ⟨_,h n hn,rfl⟩)⟩
  | @refl Γ a x =>
    apply from_block A hp x
    refine ⟨0, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    exact Or.inl rfl
  | @symm Γ a x y =>
    apply from_block A hp x
    obtain ⟨m,hy⟩ := terms_seen hp y
    refine ⟨m, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inr (List.mem_flatMap.mpr ⟨y,hy n (by omega),?_⟩))
    simp only [List.mem_cons,List.mem_append]
    exact Or.inl rfl
  | @trans Γ a x y z =>
    apply from_block A hp x
    obtain ⟨m,hy⟩ := terms_seen hp y
    obtain ⟨o,hz⟩ := terms_seen hp z
    refine ⟨m+o, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inr (List.mem_flatMap.mpr ⟨y,hy n (by omega),?_⟩))
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl (Or.inl (List.mem_map.mpr ⟨z,hz n (by omega),rfl⟩)))
  | @inst Γ a Δ x y s =>
    apply from_block A hp x
    obtain ⟨m,hy⟩ := terms_seen hp y
    obtain ⟨o,hz⟩ := contexts_seen Δ
    obtain ⟨p,hu⟩ := subs_seen ht s
    refine ⟨m+o+p, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inr (List.mem_flatMap.mpr ⟨y,hy n (by omega),?_⟩))
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨Δ,hz n (by omega),
      List.mem_map.mpr ⟨_,hu n (by omega),rfl⟩⟩)))
  | @use Γ a b x y u =>
    apply from_block A hp x
    obtain ⟨m,hy⟩ := terms_seen hp y
    obtain ⟨o,hz⟩ := types_seen b
    obtain ⟨p,hu⟩ := terms_seen hp u
    refine ⟨m+o+p, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inr (List.mem_flatMap.mpr ⟨y,hy n (by omega),?_⟩))
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨b,hz n (by omega),
      List.mem_map.mpr ⟨u,hu n (by omega),rfl⟩⟩))
  | @beta Γ a b x u =>
    apply from_block A hp x
    obtain ⟨o,hz⟩ := types_seen b
    obtain ⟨p,hu⟩ := terms_seen hp u
    refine ⟨o+p, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inl (List.mem_flatMap.mpr ⟨b,hz n (by omega),?_⟩))
    rw [List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨u,hu n (by omega),rfl⟩)
  | @fst Γ a b x y | @snd Γ a b x y =>
    apply from_block A hp x
    obtain ⟨m,hy⟩ := terms_seen hp y
    obtain ⟨o,hz⟩ := types_seen b
    refine ⟨m+o, fun n hn => ?_⟩
    simp only [block, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inl (List.mem_flatMap.mpr ⟨b,hz n (by omega),?_⟩))
    rw [List.mem_append]
    refine Or.inl (List.mem_flatMap.mpr ⟨y,hy n (by omega),?_⟩)
    first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self

variable [∀ a b, DecidableEq (P a b)]

def findProof (ks : Nat → List I) (ps : Nat → Ops P) (e : Equation P) (n : Nat) :
    Option (Proof A e) :=
  (rules A).ask (full A ks ps) e n

theorem findProof_iff {ks : Nat → List I} {ps : Nat → Ops P}
    (hk : ∀ k, Seen ks k) (hp : ∀ a b (p : P a b), Seen (fun n => ps n a b) p)
    (e : Equation P) :
    (∃ n, (findProof A ks ps e n).isSome) ↔ Nonempty (Proof A e) :=
  (rules A).succeeds_iff (full A ks ps) (fair A hk hp) e

#print axioms findProof_iff
end FirstOrderCompiler.Supply
