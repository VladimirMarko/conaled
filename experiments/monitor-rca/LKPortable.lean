import LKNormalize

/-! Formulas invariant under direct image. A membership observation binds
an output witness, allowing its representative to change. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences (Form)
variable {m n : ℕ} {p q : Form m n}

/-- Compare all assignments, even values of free slots outside the set domain. -/
def Portable (p : Form m n) := ∀ {s u : Raw} (c : Cover s u) (E : Fin m → Set s.Dom)
    (e : Fin n → s.Dom), At u (Set.image c.π ∘ E) (c.π ∘ e) p ↔ At s E e p

namespace Portable

lemma rel {k} (r : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ Empty n) :
    Portable (m := m) (.rel r v) := fun c _ e => c.pred r v e

lemma neg (hp : Portable p) : Portable (∼p) := by
  intro s u c E e
  simpa [At] using not_congr (hp c E e)

lemma conj (hp : Portable p) (hq : Portable q) : Portable (p ⋏ q) :=
  fun c E e => and_congr (hp c E e) (hq c E e)

lemma disj (hp : Portable p) (hq : Portable q) : Portable (p ⋎ q) :=
  fun c E e => or_congr (hp c E e) (hq c E e)

lemma imp (hp : Portable p) (hq : Portable q) : Portable (p 🡒 q) := disj (neg hp) hq
lemma equiv (hp : Portable p) (hq : Portable q) : Portable (p 🡘 q) :=
  conj (imp hp hq) (imp hq hp)

lemma all {r : Form m (n+1)} (h : Portable r) : Portable (∀¹ r) := by
  intro s u c E e
  change (∀ x, At u _ (x :> (c.π ∘ e)) r) ↔ ∀ x, At s E (x :> e) r
  rw [c.onto.forall]
  exact forall_congr' fun x => by rw [←c.project, h c]

lemma ex {r : Form m (n+1)} (h : Portable r) : Portable (∃¹ r) := by
  intro s u c E e
  change (∃ x, At u _ (x :> (c.π ∘ e)) r) ↔ ∃ x, At s E (x :> e) r
  rw [c.onto.exists]
  exact exists_congr fun x => by rw [←c.project, h c]

lemma push (f : α → β) (E : Fin m → α) (x : α) :
    f ∘ (x :> E) = f x :> (f ∘ E) := by
  funext i; cases i using Fin.cases <;> rfl

lemma sets {r : Form (m+1) n} (h : Portable r) : Portable (∀² r) := by
  intro s u c E e
  change (∀ X ∈ u.sets, At u (X :> (Set.image c.π ∘ E)) _ r) ↔
    ∀ X ∈ s.sets, At s (X :> E) e r
  rw [c.image, Set.forall_mem_image]
  exact forall_congr' fun X => imp_congr_right fun _ => by rw [←push, h c]

lemma some_set {r : Form (m+1) n} (h : Portable r) : Portable (∃² r) := by
  intro s u c E e
  change (∃ X ∈ u.sets, At u (X :> (Set.image c.π ∘ E)) _ r) ↔
    ∃ X ∈ s.sets, At s (X :> E) e r
  rw [c.image, Set.exists_mem_image]
  exact exists_congr fun X => and_congr_right fun _ => by rw [←push, h c]

/-- A related output in the image has a representative in the original set.
The test already transfers at that representative, with no functionality premise. -/
lemma observe {r : Form m (n+1)} (h : Portable r) (i : Fin m) :
    Portable (∃¹ (r ⋏ SecondOrder.Semiformula.bvar i #0)) := by
  intro s u c E e
  change (∃ y, At u _ (y :> (c.π ∘ e)) r ∧ y ∈ c.π '' E i) ↔
    ∃ x, At s E (x :> e) r ∧ x ∈ E i
  constructor
  · rintro ⟨_, a, x, hx, rfl⟩
    rw [←c.project, h c] at a
    exact ⟨x, a, hx⟩
  · rintro ⟨x, a, hx⟩
    exact ⟨c.π x, by rw [←c.project, h c];exact a, x, hx, rfl⟩

lemma first (r : FirstOrder.Semiformula ℒₒᵣ Empty n) : Portable (r.toSecondOrder Empty m) := by
  induction r using FirstOrder.Semiformula.rec' with
  | hrel r v => exact rel r v
  | hnrel r v => exact fun c _ e => not_congr (c.pred r v e)
  | hverum | hfalsum => exact fun _ _ _ => Iff.rfl
  | hand _ _ ih jh => exact conj ih jh
  | hor _ _ ih jh => exact disj ih jh
  | hall _ ih => exact all ih
  | hexs _ ih => exact ex ih

open Sentences (Arg Binary)
lemma graph (x : Arg n) {k} (σ : Fin n → Fin k) (z : Fin k) :
    Portable (m := m) (x.graph σ z) := by
  induction x generalizing k with
  | var i => exact rel _ _
  | zero => exact rel _ _
  | next x ih => exact ex (conj (ih _ _) (rel _ _))
  | len x ih => exact ex (conj (ih _ _) (first _))
  | bin b x y ih jh =>
    rw [Arg.graph]
    refine ex (conj (ih _ _) (ex (conj (jh _ _) ?_)))
    cases b <;> exact first _

lemma mem (i : Fin m) (x : Arg n) : Portable (Sentences.mem i x) :=
  observe (graph x Fin.succ 0) i

lemma seq (x : Arg n) : Portable (m := m) (Sentences.seq x) :=
  ex (conj (graph x Fin.succ 0) (first _))

lemma less (x y : Arg n) : Portable (m := m) (Sentences.less x y) :=
  ex (conj (graph x _ _) (ex (conj (graph y _ _) (rel _ _))))

lemma same (x y : Arg n) : Portable (m := m) (Sentences.same x y) :=
  ex (conj (graph x _ _) (ex (conj (graph y _ _) (rel _ _))))

end Portable

end ReverseMath.Monitor.Restricted
