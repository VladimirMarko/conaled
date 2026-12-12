import SquareKit.Internal.Cubical.SmoothEquivSum

/-! Evaluate the same internal evidence after any further change of parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.EquivalenceSpace
open CategoryTheory Limits IndexedTree FunctionGraph
universe u
variable {W T A V X Y : Ordinary.{u}} {t : T ⟶ W} {a : A ⟶ W} {e : T ⟶ A}
    {r : X ⟶ V} {s : Y ⟶ V} {g : X ⟶ Y} {i : V ⟶ W}
    {j : X ⟶ T} {k : Y ⟶ A}

def Represents (t : T ⟶ W) (a : A ⟶ W) (i : V ⟶ W) (z : V ⟶ total t a)
    (r : X ⟶ V) (s : Y ⟶ V) (g : X ⟶ Y) (j : X ⟶ T) (k : Y ⟶ A) : Prop :=
  g ≫ s = r ∧ z ≫ display t a = i ∧ ∃ (m : X ⟶ pullback (base t a) t) (n : Y ⟶ pullback (base t a) a),
    IsPullback m r (domain t a) (z ≫ forget t a) ∧
    IsPullback n s (rangeMap t a) (z ≫ forget t a) ∧ g ≫ n = m ≫ universal t a ∧
    m ≫ arg t a = j ∧ n ≫ output t a = k

theorem Represents.pre {z : W ⟶ total t a} (u : Represents t a (𝟙 W) z t a e (𝟙 _) (𝟙 _))
    (l : IsPullback j r t i) (h : IsPullback k s a i) (o : g ≫ s = r)
    (w : g ≫ k = j ≫ e) :
    Represents t a i (i ≫ z) r s g j k := by
  obtain ⟨_, p, m, n, b, c, d, x, y⟩ := u
  refine ⟨o, by rw [Category.assoc, p, Category.comp_id], j ≫ m, k ≫ n, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc i]
    exact l.paste_horiz b
  · rw [Category.assoc i]
    exact h.paste_horiz c
  · rw [← Category.assoc, w, Category.assoc, d, Category.assoc]
  · rw [Category.assoc, x, Category.comp_id]
  · rw [Category.assoc, y, Category.comp_id]

theorem represents (v : VerticalInverse t a e) {F : Composition a} {G : Composition t}
    (hF : F.Lawful) (hG : G.Lawful) :
    ∃ z : W ⟶ total t a, Represents t a (𝟙 W) z t a e (𝟙 _) (𝟙 _) := by
  obtain ⟨z, i, w, h, u, b, _⟩ := introduce v hF hG
  subst i
  exact ⟨z, v.over, u, _, _, square w t, square w a, b, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _⟩
end SquareKit.Cubical.SmoothModes.EquivalenceSpace
