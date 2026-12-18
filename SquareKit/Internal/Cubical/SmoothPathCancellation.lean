import SquareKit.Internal.Cubical.SmoothWitnessComparison
import SquareKit.Internal.Cubical.SmoothAlongPull

/-! A map out of a based path family that preserves the moving endpoint
reflects vertical paths. Use suffixes to compare the original lines. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Box PathStart
universe u
namespace Witness
variable {M W X B P N : Ordinary.{u}} {p : X ⟶ W} {d : M ⟶ X}
    {β : X ⟶ B} {y : W ⟶ X} {i : P ⟶ X} {x z : P ⟶ M}

theorem Joined.post {a : N ⟶ X} (u : Joined d i x z) {f : M ⟶ N} (w : f ≫ a = d) :
    Joined a i (x ≫ f) (z ≫ f) := by
  obtain ⟨H, h, l, r⟩ := u
  exact ⟨H.post f, fun b s => (congrArg (fun m => atLabel m (H.val b s)) w).trans (h b s),
    congrArg (· ≫ f) l, congrArg (· ≫ f) r⟩

theorem fixed_square_over {q : M ⟶ W} {base : P ⟶ W} {F : Composition q} (hp : F.Lawful)
    (c : W ⟶ M) (C : Line M M) (u : C.Above q (Line.const q))
    (l : C.atEnd false = 𝟙 M) (r : C.atEnd true = q ≫ c)
    {L K : Line P M} (a : L.Above q (Line.const base))
    (b : K.Above q (Line.const base))
    (s : ∀ j, L.atEnd j = K.atEnd j) :
    ∃ H : Line (cylinder P) M,
      H.Above q (Line.const (parameter (Extent.top P) ≫ base)) ∧
      H.atEnd false = L.traceMap ∧ H.atEnd true = K.traceMap ∧
      ∀ j, H.reindex (Vertical.insert P j) = Line.const (L.atEnd j) := by
  have f : L.traceMap ≫ q = parameter (Extent.top P) ≫ base :=
    congrArg Line.traceMap (show L.post q = Line.const base from Line.ext a)
  have g : K.traceMap ≫ q = parameter (Extent.top P) ≫ base :=
    congrArg Line.traceMap (show K.post q = Line.const base from Line.ext b)
  have v {m : cylinder P ⟶ M} (h : m ≫ q = parameter (Extent.top P) ≫ base) :
      (C.reindex m).Above q (Line.const (parameter (Extent.top P) ≫ base)) :=
    fun t j => (u (atLabel m t) j).trans (congrArg (fun k => atLabel k t) h)
  have w : (C.reindex L.traceMap).atEnd true = (C.reindex K.traceMap).atEnd true := by
    change L.traceMap ≫ C.atEnd true = K.traceMap ≫ C.atEnd true
    rw [r, ← Category.assoc, f, ← Category.assoc K.traceMap, g]
  obtain ⟨H, over, j, k, h⟩ := parallel hp _ _ (v f) (v g) (fun t => congrArg C.reindex (s t)) w
  have e (n : cylinder P ⟶ M) : (C.reindex n).atEnd false = n :=
    (congrArg (n ≫ ·) l).trans (Category.comp_id _)
  exact ⟨H, over, j.trans (e _), k.trans (e _), fun t => (h t).trans
    (congrArg Line.const (congrArg (Vertical.insert P t ≫ ·) (e _)))⟩

theorem fixed_square {F : Composition (d ≫ p)} (hp : F.Lawful)
    (c : W ⟶ M) (C : Line M M) (u : C.Above (d ≫ p) (Line.const (d ≫ p)))
    (l : C.atEnd false = 𝟙 M) (r : C.atEnd true = (d ≫ p) ≫ c)
    {L K : Line P M} (a : L.Above (d ≫ p) (Line.const (i ≫ p)))
    (b : K.Above (d ≫ p) (Line.const (i ≫ p)))
    (s : ∀ j, L.atEnd j = K.atEnd j) :
    ∃ H : Line (cylinder P) M,
      H.atEnd false = L.traceMap ∧ H.atEnd true = K.traceMap ∧
      ∀ j, H.reindex (Vertical.insert P j) = Line.const (L.atEnd j) := by
  obtain ⟨H, _, x, y, e⟩ := fixed_square_over hp c C u l r a b s
  exact ⟨H, x, y, e⟩

open LineTransport
variable (b : Bool → (W ⟶ B)) (m : Bool → (X ⟶ B))
    (h : IsPullback β p (toUnit B) (toUnit W))
    (hy : y ≫ p = 𝟙 W) (m₀ : m false = β) (m₁ : m true = p ≫ y ≫ β)

include h hy m₀ m₁ in
/-- Contract based paths over W so that the moving source traces the original path. -/
theorem suffix :
    ∃ (c : W ⟶ (paths m).total) (C : Line (paths m).total (paths m).total),
      C.Above ((paths m).display ≫ p) (Line.const ((paths m).display ≫ p)) ∧
      C.atEnd false = 𝟙 _ ∧ C.atEnd true = ((paths m).display ≫ p) ≫ c ∧
      C.post ((paths m).display ≫ β) = generic m := by
  obtain ⟨f, q, e⟩ := (Based.family hy).change (paths m) h (i := 𝟙 X) (by
    intro j
    rw [Category.id_comp]
    cases j
    · rw [m₀]; exact Category.id_comp _
    · rw [m₁]; exact Category.assoc _ _ _)
  have : IsIso f := q.isIso_fst_of_isIso
  have d : f ≫ (paths m).display = Based.display hy := q.w.trans (Category.comp_id _)
  have g : inv f ≫ Based.display hy = (paths m).display := by rw [← d, IsIso.inv_hom_id_assoc]
  obtain ⟨K, k, z, o⟩ := Based.contraction hy
  have a : K.post (Based.display hy) = Based.path hy := Line.ext k
  have v : K.post (Based.display hy ≫ p) = Line.const (Based.base hy) :=
    (congrArg (fun L => Line.post L p) a).trans (Line.ext (Based.above hy))
  refine ⟨Based.center hy ≫ f, (K.reindex (inv f)).post f, ?_, ?_, ?_, ?_⟩
  · have w : f ≫ (paths m).display ≫ p = Based.display hy ≫ p := by rw [← Category.assoc, d]
    intro X I t r
    refine (Patching.square w _).trans ?_
    exact (congrArg (fun L => Line.val L (atLabel (inv f) t) r) v).trans
      (congrArg (fun n => atLabel n t) (congrArg (· ≫ p) g))
  · change (inv f ≫ K.atEnd false) ≫ f = _
    rw [z, Category.comp_id, IsIso.inv_hom_id]
  · change (inv f ≫ K.atEnd true) ≫ f = _
    rw [o, Based.base, ← Category.assoc, ← Category.assoc, g, Category.assoc]
  · have w : f ≫ (paths m).display ≫ β = Based.display hy ≫ β := by rw [← Category.assoc, d]
    change (K.post (f ≫ (paths m).display ≫ β)).reindex (inv f) = _
    rw [w]
    have u : K.post (Based.display hy ≫ β) = (paths m).line f :=
      (congrArg (fun L => Line.post L β) a).trans e.symm
    rw [u, ← Vertical.Along.line_pre, IsIso.inv_hom_id]

/-- Move the start of one lift to match the other. Compare the lifts in
the contracted total and project the comparison to their base lines. -/
theorem project_square {F : Composition d} (hd : F.Lawful) {G : Composition p} (hp : G.Lawful)
    (c : W ⟶ M) (C : Line M M) (u : C.Above (d ≫ p) (Line.const (d ≫ p)))
    (l : C.atEnd false = 𝟙 M) (r : C.atEnd true = (d ≫ p) ≫ c)
    {f : M ⟶ M} (w : f ≫ d = d) (a : x ≫ d = i) (b : z ≫ d = i)
    (j : Joined d i (x ≫ f) (z ≫ f)) :
    ∃ H : Line (cylinder P) X, H.atEnd false = ((C.post d).reindex x).traceMap ∧
      H.atEnd true = ((C.post d).reindex z).traceMap ∧
      ∀ k, H.reindex (Vertical.insert P k) = Line.const (((C.post d).reindex x).atEnd k) := by
  obtain ⟨J, hj, j₀, j₁⟩ := j
  let A := (C.post d).reindex x
  let B := (C.post d).reindex z
  let K := (C.reindex x).post f
  let L := (C.reindex z).post f
  have k : K.Above d A := fun t s => congrArg (fun g => atLabel g (C.val (atLabel x t) s)) w
  have n : L.Above d B := fun t s => congrArg (fun g => atLabel g (C.val (atLabel z t) s)) w
  have q (m : P ⟶ M) : ((C.reindex m).post f).atEnd false = m ≫ f := by
    change (m ≫ C.atEnd false) ≫ f = _
    rw [l, Category.comp_id]
  have e : A.atEnd false = i := by
    change x ≫ C.atEnd false ≫ d = _
    rw [l, Category.id_comp, a]
  rw [← e] at hj
  have t := Composition.homogeneous_lawful hd
  have s := j₀.trans (q x).symm
  let R := changeStart K J F.homogeneous k hj s
  have vr : R.Above d A := above _ _ k hj s t
  have v {m : P ⟶ M} (h : m ≫ d = i) {T : Line P M} (j : T.Above d ((C.post d).reindex m)) :
      T.Above (d ≫ p) (Line.const (i ≫ p)) := by
    intro X I x r
    exact (congrArg (atLabel p) (j x r)).trans ((u (atLabel m x) r).trans
      (congrArg (fun g => atLabel g x) (congrArg (· ≫ p) h)))
  have ends (j) : R.atEnd j = L.atEnd j := by
    cases j
    · exact (zero _ _ k hj s t).trans (j₁.trans (q z).symm)
    · refine (one _ _ k hj s t).trans ?_
      change (x ≫ C.atEnd true) ≫ f = (z ≫ C.atEnd true) ≫ f
      rw [r, ← Category.assoc x, ← Category.assoc x, a, ← Category.assoc z, ← Category.assoc z, b]
  obtain ⟨H, h₀, h₁, g⟩ := fixed_square (Composition.total_lawful hd hp) c C u l r
    (v a vr) (v b n) ends
  refine ⟨H.post d, (congrArg (· ≫ d) h₀).trans
    (congrArg Line.traceMap (show R.post d = A from Line.ext vr)),
    (congrArg (· ≫ d) h₁).trans (congrArg Line.traceMap (show L.post d = B from Line.ext n)), ?_⟩
  intro j
  exact (congrArg (fun T => Line.post T d) (g j)).trans (congrArg Line.const (Line.Above.atEnd vr j))

include h hy m₀ m₁ in
/-- An endomorphism over the moving source reflects paths between based
paths. Read the resulting comparison in the original fixed path display. -/
theorem cancel {F : Composition (toUnit B)} (hF : F.Lawful)
    {v : P ⟶ W} {a b' : P ⟶ (paths b).total}
    (a₀ : a ≫ (paths b).display = v) (b₀ : b' ≫ (paths b).display = v)
    {x z : P ⟶ (paths m).total}
    (u : x ≫ (paths m).display = i) (t : z ≫ (paths m).display = i)
    (l : (generic m).reindex x = (paths b).line a) (r : (generic m).reindex z = (paths b).line b')
    {f : (paths m).total ⟶ (paths m).total} (w : f ≫ (paths m).display = (paths m).display)
    (j : Joined (paths m).display i (x ≫ f) (z ≫ f)) :
    Joined (paths b).display v a b' := by
  obtain ⟨c, C, g, s, o, d⟩ := suffix m h hy m₀ m₁
  obtain ⟨H, H₀, H₁, k⟩ := project_square ((paths m).lawful hF) (Composition.pull_lawful hF h)
    c C g s o w u t j
  rw [← d] at l r
  refine encode _ a₀ b₀ (H.post β) (fun _ _ => rfl)
    ((congrArg (· ≫ β) H₀).trans (congrArg Line.traceMap l))
    ((congrArg (· ≫ β) H₁).trans (congrArg Line.traceMap r)) ?_
  intro j
  have e := (congrArg (fun L => Line.atEnd L j) l).trans
    (((paths b).line_end a j).trans (congrArg (· ≫ _) a₀))
  exact (congrArg (fun L => Line.post L β) (k j)).trans (congrArg Line.const e)

end Witness
end SquareKit.Cubical.SmoothModes
