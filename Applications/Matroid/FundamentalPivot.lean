import Applications.Matroid.Krasner
import Applications.Matroid.ExchangeComponents
import Applications.Graphs.WalkShortcut

/-! # Pivoting on an edge of the fundamental graph -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Quadrangles
open Set
variable {E : Type*} {M : _root_.Matroid E} {B : Set E} {a b x y : E}

def replace (B : Set E) (a x : E) := insert x (B \ {a})

@[simp] theorem mem_replace {z : E} :
    z ∈ replace B a x ↔ z = x ∨ z ∈ B ∧ z ≠ a := Iff.rfl

/-- Directed from a basis element to a possible replacement. -/
structure Step (M : _root_.Matroid E) (B : Set E) (a x : E) : Prop where
  inside : a ∈ B
  outside : x ∉ B
  base : M.IsBase (replace B a x)

def graph (M : _root_.Matroid E) (B : Set E) : SimpleGraph E where
  Adj a x := Step M B a x ∨ Step M B x a
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ (Or.elim h id id).outside (Or.elim h id id).inside⟩

theorem Step.edge (e : Step M B a x) : (graph M B).Adj a x := Or.inl e

theorem Step.ne (e : Step M B a x) : a ≠ x := ne_of_mem_of_not_mem e.inside e.outside

theorem Step.commute (e : Step M B a x) (f : Step M B b y) :
    replace (replace B a x) b y = replace (replace B b y) a x := by
  have := e.inside
  have := e.outside
  have := f.inside
  have := f.outside
  ext
  simp only [mem_replace]
  grind

/-- The two replacements can be performed together if either crossed
replacement is missing. This follows from simultaneous basis exchange. -/
theorem Step.double (e : Step M B a x) (f : Step M B b y)
    (h : ¬ Step M B a y ∨ ¬ Step M B b x) :
    Step M (replace B a x) b y := by
  have ha := e.inside
  have hx := e.outside
  have hb := f.inside
  have hy := f.outside
  have hab : a ≠ b := by rintro rfl; tauto
  have hxy : x ≠ y := by rintro rfl; tauto
  refine ⟨by simp [hb,hab.symm],by simp [hy,hxy.symm],?_⟩
  obtain ⟨z,hz,h₁,h₂⟩ := KrasnerRecovery.simultaneous_exchange e.base f.base
    (e := y) (by simp [hy,hxy.symm])
  have hz' : z = x ∨ z = b := by
    simp only [mem_sdiff,mem_replace] at hz
    grind
  rcases hz' with rfl | rfl
  · have h₃ : insert y (replace B a z) \ {z} = replace B a y := by ext; simp [mem_replace]; grind
    have h₄ : insert z (replace B b y) \ {y} = replace B b z := by ext; simp [mem_replace]; grind
    rw [h₃] at h₁
    rw [h₄] at h₂
    exact (h.elim (fun hn ↦ hn ⟨ha,hy,h₁⟩) (fun hn ↦ hn ⟨hb,hx,h₂⟩)).elim
  rw [show replace (replace B a x) z y = insert y (replace B a x) \ {z} by
    ext; simp [mem_replace]; grind]
  exact h₁

theorem Step.survives (e : Step M B a x) (f : Step M B b y)
    (h : (¬ (graph M B).Adj a b ∧ ¬ (graph M B).Adj x b) ∨
         (¬ (graph M B).Adj a y ∧ ¬ (graph M B).Adj x y)) :
    Step M (replace B a x) b y :=
  e.double f (h.elim (fun hd ↦ Or.inr (fun k ↦ hd.2 k.edge.symm))
    (fun hd ↦ Or.inl (fun k ↦ hd.1 k.edge)))

/-- Pivot the middle edge of the path x-a-y-b. The endpoint exchange
in the new basis has the same double replacement as the two end steps. -/
theorem Step.shortcut (e : Step M B a x) (m : Step M B a y) (f : Step M B b y)
    (h : ¬ (graph M B).Adj x b) :
    Step M (replace B a y) b x ∧
      replace (replace B a y) b x = replace (replace B a x) b y := by
  have hx := e.outside
  have hb := f.inside
  have hab : b ≠ a := by rintro rfl; exact h e.edge.symm
  have hxy : x ≠ y := by rintro rfl; exact h f.edge.symm
  have he : replace (replace B a y) b x = replace (replace B a x) b y := by
    have := m.outside
    ext; simp only [mem_replace]; grind
  refine ⟨⟨by simp [hb,hab],by simp [hx,hxy],?_⟩,he⟩
  rw [he]
  exact (e.double f (.inr fun k ↦ h k.edge.symm)).base

end Applications.Matroid.Quadrangles
