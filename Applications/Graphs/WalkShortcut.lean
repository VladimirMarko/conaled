module

public import Applications.Graphs.WalkPotential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Integrating weights by shortening closed walks across graphs -/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Graphs.WalkPotential
open SimpleGraph
variable {V G : Type*} [Group G] {Γ Δ : SimpleGraph V} {w v : V → V → G}
  {x a b y : V}

@[simp] theorem transport_nil (w : V → V → G) : transport w (Walk.nil : Γ.Walk x x) = 1 := rfl

theorem transport_cons (w : V → V → G) (e : Γ.Adj x a) (p : Γ.Walk a y) :
    transport w (.cons e p) = w x a * transport w p := rfl

theorem transport_append (w : V → V → G) (p : Γ.Walk x a) (q : Γ.Walk a y) :
    transport w (p.append q) = transport w p * transport w q := by
  simp [transport,Walk.darts_append]

/-- Trivial transport on all closed walks suffices even for disconnected
graphs. Choose one starting point per component. -/
theorem exists_potential_of_closed (h : ∀ ⦃x⦄ (p : Γ.Walk x x), transport w p = 1) :
    ∃ t, Realizes Γ w t := by
  choose root hr using fun c : Γ.ConnectedComponent ↦ c.exists_rep
  let r := fun x ↦ root (Γ.connectedComponentMk x)
  have reach (x : V) : Γ.Reachable (r x) x := ConnectedComponent.exact (hr _)
  let path := fun x ↦ (reach x).some
  refine ⟨fun x ↦ transport w (path x),?_⟩
  intro i j e
  have he : r i = r j := congrArg root (ConnectedComponent.sound e.reachable)
  have aux {z t : V} (hz : z = t) (p : Γ.Walk z i) (q : Γ.Walk t j) :
      transport w p * w i j = transport w q := by
    subst t
    apply mul_right_cancel (b := transport w q.reverse)
    rw [mul_assoc,← transport_cons w e,← transport_append,← transport_append,h,h]
  exact aux he (path i) (path j)

private def Interior (P : V → Prop) (p : Γ.Walk x y) :=
  ∀ ⦃z⦄ (l : Γ.Walk x z) (r : Γ.Walk z y), p = l.append r →
    0 < l.length → 0 < r.length → P z

private theorem lift_walk {P : V → Prop}
    (step : ∀ ⦃i j⦄, Γ.Adj i j → P i ∨ P j → Δ.Adj i j ∧ w i j = v i j)
    (p : Γ.Walk x y) (h : Interior P p) (hx : P x ∨ 1 < p.length) :
    ∃ q : Δ.Walk x y, q.length = p.length ∧ transport v q = transport w p := by
  induction p with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons i j k e p ih =>
    have he : P i ∨ P j := by
      rcases hx with hi|hp
      · exact Or.inl hi
      exact Or.inr (h (.cons e .nil) p rfl (by simp) (by simpa using hp))
    obtain ⟨e',hw⟩ := step e he
    have h' : Interior P p := by
      intro z l r hl _ hr
      exact h (.cons e l) r (by rw [Walk.cons_append,hl]) (by simp) hr
    cases p with
    | nil => exact ⟨.cons e' .nil,rfl,by simp only [transport_cons,hw,transport_nil]⟩
    | cons f p =>
      obtain ⟨q,hl,hq⟩ := ih h' (Or.inl (h (.cons e .nil) _ rfl (by simp) (by simp)))
      exact ⟨.cons e' q,by simp [hl],by rw [transport_cons,transport_cons,hw,hq]⟩

variable {I : Type*}

/-- A three-edge segment with distinct nonadjacent endpoints can be replaced
in another graph. Edges touching a vertex adjacent to neither middle
vertex must survive with their weights. -/
structure Shortcut (graph : I → SimpleGraph V) (weight : I → V → V → G) : Prop where
  laws : ∀ i, Local (graph i) (weight i)
  shorten : ∀ i ⦃x a b y⦄, (graph i).Adj x a → (graph i).Adj a b → (graph i).Adj b y →
    x ≠ y → ¬ (graph i).Adj x y →
    ∃ j, (graph j).Adj x y ∧ weight j x y = weight i x a * (weight i a b * weight i b y) ∧
      ∀ ⦃u z⦄, (graph i).Adj u z →
        (¬ (graph i).Adj a u ∧ ¬ (graph i).Adj b u) ∨
        (¬ (graph i).Adj a z ∧ ¬ (graph i).Adj b z) →
        (graph j).Adj u z ∧ weight i u z = weight j u z

private theorem close_across {x a b y : V} (h : Local Γ w)
    (e : Γ.Adj x a) (f : Γ.Adj a b) (g : Γ.Adj b y) (p : Γ.Walk y x)
    (small : ∀ ⦃z⦄ (q : Γ.Walk z z), q.length < p.length + 3 → transport w q = 1)
    (bad : w x a * (w a b * (w b y * transport w p)) ≠ 1) :
    Interior (fun z ↦ ¬ Γ.Adj a z ∧ ¬ Γ.Adj b z) p := by
  intro z l r hp hl hr
  subst p
  rw [transport_append] at bad
  have cut {i j : V} (k : Γ.Adj i j) (u : Γ.Walk i j) (v : Γ.Walk j i)
      (hu : u.length + 1 < (l.append r).length + 3)
      (hv : v.length + 1 < (l.append r).length + 3) :
      transport w u * transport w v = 1 := by
    have h₁ := small (u.append (.cons k.symm .nil)) (by simpa using hu)
    have h₂ := small (.cons k v) (by simpa using hv)
    rw [transport_append,transport_cons,transport_nil,mul_one] at h₁
    rw [transport_cons] at h₂
    exact (congrArg (· * transport w v) (mul_right_cancel (h₁.trans (h.reverse k).symm))).trans h₂
  constructor
  · intro k
    have hc := cut k (.cons f (.cons g l)) (r.append (.cons e .nil))
      (by simp; omega) (by simp)
    simp only [transport_cons,transport_append,transport_nil,mul_one,mul_assoc] at hc
    apply bad
    exact mul_right_cancel (b := w x a) (by simp only [one_mul,mul_assoc,hc,mul_one])
  intro k
  have hc := cut k (.cons g l) (r.append (.cons e (.cons f .nil)))
    (by simp) (by simp; omega)
  simp only [transport_cons,transport_append,transport_nil,mul_one,mul_assoc] at hc
  apply bad
  exact mul_right_cancel (b := w x a * w a b) (by simp only [one_mul,mul_assoc,hc,mul_one])

variable {graph : I → SimpleGraph V} {weight : I → V → V → G}

theorem Shortcut.closed (h : Shortcut graph weight) (i : I) (p : (graph i).Walk x x) :
    transport (weight i) p = 1 := by
  generalize hp : p.length = n
  induction n using Nat.strong_induction_on generalizing i x with
  | h n ih =>
    cases p with
    | nil => rfl
    | cons e p =>
      cases p with
      | nil => exact (e.ne rfl).elim
      | cons f p =>
        cases p with
        | nil => simpa only [transport_cons,transport_nil,mul_one] using (h.laws i).reverse e
        | @cons b y _ g p =>
          simp only [Walk.length_cons] at hp
          have small : ∀ ⦃z⦄ (q : (graph i).Walk z z), q.length < p.length + 3 →
              transport (weight i) q = 1 :=
            fun _ q hq ↦ ih _ (by omega) i q rfl
          simp only [transport_cons]
          by_cases he : (graph i).Adj x y
          · have ht := small (.cons he p) (by simp)
            rw [transport_cons] at ht
            rw [← mul_assoc,← mul_assoc,(h.laws i).diamond e f he g.symm,mul_assoc,mul_assoc,← mul_assoc (weight i y _),
              (h.laws i).reverse g.symm,one_mul,ht]
          by_cases hy : y = x
          · subst y
            have ht := small p (by omega)
            rw [ht,mul_one,← mul_assoc,(h.laws i).triangle e f g.symm,(h.laws i).reverse g.symm]
          have hl : 1 < p.length := by
            cases p with
            | nil => exact (hy rfl).elim
            | cons k p =>
              cases p with
              | nil => exact (he k.symm).elim
              | cons => simp
          by_contra bad
          have hi := close_across (h.laws i) e f g p small bad
          obtain ⟨j,k,hw,keep⟩ := h.shorten i e f g (Ne.symm hy) he
          obtain ⟨q,hq,ht⟩ := lift_walk keep p hi (Or.inr hl)
          have hc := ih _ (show (Walk.cons k q).length < n by rw [Walk.length_cons]; omega)
            j (.cons k q) rfl
          rw [transport_cons,hw,ht,mul_assoc,mul_assoc] at hc
          exact bad hc

theorem Shortcut.exists_potential (h : Shortcut graph weight) (i : I) :
    ∃ t, Realizes (graph i) (weight i) t :=
  exists_potential_of_closed (fun _ p ↦ h.closed i p)

end Applications.Graphs.WalkPotential
