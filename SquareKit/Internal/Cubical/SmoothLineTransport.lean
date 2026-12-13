import SquareKit.Internal.Cubical.SmoothLiftComparison
import SquareKit.Internal.Cubical.SmoothEquivParameter

/-! Transport on endpoint pullbacks of a uniformly composable display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.LineTransport
open CategoryTheory Limits IndexedTree
universe u
variable {M B W T A : Ordinary.{u}} {p : M ⟶ B}
    {t : T ⟶ W} {a : A ⟶ W} {α : T ⟶ M} {β : A ⟶ M}
    {F : Composition p} (hF : F.Lawful) (L : Line W B)
    (s : IsPullback α t p (L.atEnd false)) (q : IsPullback β a p (L.atEnd true))

abbrev forward (F : Composition p) (s : IsPullback α t p (L.atEnd false)) :=
  F.followLine (L.reindex t) α s.w

def map (hF : F.Lawful) (s : IsPullback α t p (L.atEnd false))
    (q : IsPullback β a p (L.atEnd true)) :=
  q.lift ((forward L F s).atEnd true) t
    (Line.Above.atEnd (F.followLine_over hF (L := L.reindex t) s.w) true)

theorem label : map L hF s q ≫ β = (forward L F s).atEnd true := q.lift_fst _ _ _
theorem over : map L hF s q ≫ a = t := q.lift_snd _ _ _

include hF in
private theorem cancel {e : T ⟶ A} {d : A ⟶ T}
    {K : Line T M} {J : Line A M}
    (h : e ≫ a = t) (i : d ≫ t = a)
    (k : K.Above p (L.reindex t)) (j : J.Above p (L.reindex a))
    (k₀ : K.atEnd false = α) (k₁ : K.atEnd true = e ≫ β)
    (j₀ : J.atEnd false = d ≫ α) (j₁ : J.atEnd true = β)
    (b : IsPullback α t p (L.atEnd false)) :
    ∃ H : Line T T, H.Above t (Line.const t) ∧ H.atEnd false = e ≫ d ∧ H.atEnd true = 𝟙 T := by
  have v : (J.reindex e).Above p (L.reindex t) := by
    rw [← h]
    exact fun x r => j (atLabel e x) r
  obtain ⟨R, r, l, u⟩ := compare_lifts hF v k
    (show e ≫ J.atEnd true = K.atEnd true by rw [j₁, k₁])
  obtain ⟨H, m, n⟩ := Line.pullback b R (Line.const t) (Line.ext r)
  have w (z) : H.atEnd z ≫ α = R.atEnd z := congrArg (fun D => Line.atEnd D z) m
  have y (z) : H.atEnd z ≫ t = t := congrArg (fun D => Line.atEnd D z) n
  refine ⟨H, fun x r => congrArg (fun D => Line.val D x r) n,
    b.hom_ext ?_ ?_, b.hom_ext ?_ ?_⟩
  · rw [w, l, Category.assoc, ← j₀]; rfl
  · rw [y, Category.assoc, i, h]
  · rw [w, u, k₀, Category.id_comp]
  · rw [y, Category.id_comp]

theorem inverse : Nonempty (VerticalInverse t a (map L hF s q)) := by
  let K := forward L F s
  let J := F.returnLine (L.reindex a) β q.w
  have k : K.Above p (L.reindex t) := F.followLine_over hF _
  have j : J.Above p (L.reindex a) := F.returnLine_over hF _
  let d := s.lift (J.atEnd false) a (Line.Above.atEnd j false)
  have i : d ≫ t = a := s.lift_snd _ _ _
  have j₀ : J.atEnd false = d ≫ α := (s.lift_fst _ _ _).symm
  have j₁ : J.atEnd true = β := F.returnLine_start hF _
  have k₀ : K.atEnd false = α := F.followLine_start hF _
  have k₁ : K.atEnd true = map L hF s q ≫ β := (label hF L s q).symm
  have h := over hF L s q
  obtain ⟨R, r, r₀, r₁⟩ := cancel hF L h i k j k₀ k₁ j₀ j₁ s
  have b : IsPullback β a p (L.reverse.atEnd false) := by rw [Line.reverse_atEnd]; exact q
  obtain ⟨S, u, u₀, u₁⟩ := cancel hF L.reverse (K := J.reverse) (J := K.reverse) i h
    (fun x z => j x (Chain.reverse z)) (fun x z => k x (Chain.reverse z))
    ((J.reverse_atEnd false).trans j₁) ((J.reverse_atEnd true).trans j₀)
    ((K.reverse_atEnd false).trans k₁) ((K.reverse_atEnd true).trans k₀) b
  exact ⟨h, d, i, R, r, r₀, r₁, S, u, u₀, u₁⟩

variable {V X Y : Ordinary.{u}} {r : X ⟶ V} {b : Y ⟶ V}
    {i : V ⟶ W} {j : X ⟶ T} {k : Y ⟶ A}
    (l : IsPullback j r t i) (m : IsPullback k b a i)

include l m in
theorem pre (u : IsPullback (j ≫ α) r p ((L.reindex i).atEnd false))
    (v : IsPullback (k ≫ β) b p ((L.reindex i).atEnd true)) :
    map (L.reindex i) hF u v ≫ k = j ≫ map L hF s q := by
  apply q.hom_ext
  · rw [Category.assoc, label, Category.assoc, label]
    have w := F.fill_uniform (Composition.emptyBox (L := L.reindex t) s.w) hF j
    have d : (L.reindex t).reindex j = (L.reindex i).reindex r :=
      congrArg L.reindex l.w
    have aux {U Z : Line X B} (e : U = Z) {o : X ⟶ M}
        (h : o ≫ p = U.atEnd false) (g : o ≫ p = Z.atEnd false) :
        F.followLine U o h = F.followLine Z o g := by subst Z; rfl
    have y : (forward L F s).reindex j = forward (L.reindex i) F u :=
      w.trans (aux d (by rw [Category.assoc, s.w]; rfl) u.w)
    exact (congrArg (fun K => Line.atEnd K true) y).symm
  · rw [Category.assoc, m.w, ← Category.assoc, over, Category.assoc, over, l.w]

open FunctionGraph SectionSpace EquivalenceSpace

private theorem graph {D : Ordinary.{u}} {d : D ⟶ W} {z : X ⟶ D}
    (h : IsPullback z r d i) {f : V ⟶ functions t a} (w : f ≫ base t a = i) :
    ∃ n : X ⟶ pullback (base t a) d, IsPullback n r (pullback.fst _ _) f ∧
      n ≫ pullback.snd _ _ = z := by
  let n := pullback.lift (r ≫ f) z (by rw [Category.assoc, w, h.w])
  refine ⟨n, IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (base t a) d).flip, pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd, w]
  exact h

include l m in
theorem package {g : X ⟶ Y} (v : VerticalInverse r b g)
    {G : Composition r} {H : Composition b} (hr : G.Lawful) (hb : H.Lawful) :
    ∃ z : V ⟶ EquivalenceSpace.total t a, Represents t a i z r b g j k := by
  obtain ⟨f, w, d⟩ := atSquare_exists l.flip (i := t) (q := a) (g ≫ k)
    (by rw [Category.assoc, m.w, ← Category.assoc, v.over, l.w])
  obtain ⟨x, hx, u⟩ := graph l w
  obtain ⟨y, hy, o⟩ := graph m w
  have e : g ≫ y = x ≫ universal t a := by
    apply pullback.hom_ext
    · change (g ≫ y) ≫ rangeMap t a = (x ≫ universal t a) ≫ rangeMap t a
      rw [Category.assoc, hy.w, ← Category.assoc, v.over, Category.assoc, FunctionGraph.over, hx.w]
    · change (g ≫ y) ≫ output t a = (x ≫ universal t a) ≫ output t a
      have p := atSquare_pre (IsPullback.of_hasPullback (base t a) t) l.flip f x w hx.w u
        (i := t) (q := a) (𝟙 _) (Category.id_comp _)
      simp only [Category.comp_id] at p
      rw [Category.assoc, Category.assoc, FunctionGraph.result]
      exact (congrArg (g ≫ ·) o).trans (d.symm.trans p)
  obtain ⟨z, hz, _⟩ := v.relative hx hy e hb hr (FunctionGraph.over t a)
  change z ≫ EquivalenceSpace.forget t a = f at hz
  subst f
  exact ⟨z, v.over, (Category.assoc _ _ _).symm.trans w, x, y, hx, hy, e, u, o⟩

/- Read a contraction at a specified fiber element, then specialize it to
the reflexive path to obtain the left inverse homotopy. -/
namespace Read
open DisplayedFiber
variable {D N P : Ordinary.{u}} {d : D ⟶ N} {z : P ⟶ ContractionSpace.total d}
    {y : P ⟶ D}

theorem contract (w : z ≫ ContractionSpace.projection d = y ≫ d) :
    ∃ H : Line P D, H.Above d (Line.const (y ≫ d)) ∧
      H.atEnd false = z ≫ ContractionSpace.display d ∧ H.atEnd true = y := by
  let c := z ≫ ContractionSpace.display d
  let m := pullback.lift c y ((Category.assoc _ _ _).trans w : c ≫ d = y ≫ d)
  have u : m ≫ ContractionSpace.first d = c := pullback.lift_fst _ _ _
  have v : m ≫ ContractionSpace.second d = y := pullback.lift_snd _ _ _
  let h := pullback.lift z m u.symm
  let b := ContractionSpace.family d
  let x := h ≫ evaluation (ContractionSpace.first d) (𝟙 _) b.display
  have r : x ≫ b.display = m := by
    unfold x
    rw [Category.assoc, evaluation_over, Category.comp_id]
    exact pullback.lift_snd _ _ _
  have e : (b.line x).Above d (Line.const (x ≫ b.display ≫ ContractionSpace.second d ≫ d)) := b.line_above x
  rw [← Category.assoc, r, ← Category.assoc, v] at e
  exact ⟨b.line x, e, (b.line_end x false).trans ((congrArg (· ≫ _) r).trans u),
    (b.line_end x true).trans ((congrArg (· ≫ _) r).trans v)⟩

variable {e : T ⟶ A} (h : e ≫ a = t)
include l m in
theorem inverse (z : V ⟶ proofs a (DisplayedFiber.target h))
    (w : z ≫ isEquiv a (DisplayedFiber.target h) = i)
    {g : X ⟶ Y} (o : g ≫ b = r) (u : g ≫ k = j ≫ e) :
    Nonempty (VerticalInverse r b g) := by
  let Z := atSquare m.flip (q := ContractionSpace.projection (DisplayedFiber.target h))
    (i := 𝟙 _) z w
  let c := Z ≫ ContractionSpace.display (DisplayedFiber.target h)
  have v : c ≫ DisplayedFiber.target h = k :=
    (Category.assoc _ _ _).trans ((atSquare_over m.flip z w).trans (Category.comp_id _))
  have a₀ : DisplayedFiber.source h ≫ t = DisplayedFiber.target h ≫ a := by
    rw [DisplayedFiber.source, DisplayedFiber.target, Category.assoc, Category.assoc, pullback.condition]
  have d : (c ≫ DisplayedFiber.source h) ≫ t = b ≫ i := by
    rw [Category.assoc, a₀, ← Category.assoc, v, m.w]
  let f := l.lift _ _ d
  have fj : f ≫ j = c ≫ DisplayedFiber.source h := l.lift_fst _ _ _
  have fr : f ≫ r = b := l.lift_snd _ _ _
  obtain ⟨y, ys, yt, _⟩ := realize h j (g ≫ k) (Line.const (g ≫ k))
    (fun _ _ => rfl) u rfl
  have w' : (g ≫ Z) ≫ ContractionSpace.projection (DisplayedFiber.target h) =
      y ≫ DisplayedFiber.target h := by
    rw [yt, Category.assoc, show Z ≫ _ = k from (Category.assoc _ _ _).symm.trans v]
  obtain ⟨H, ha, hl, hr⟩ := contract w'
  have lt : (H.post (DisplayedFiber.source h)).post t = (Line.const r).post i := by
    have p : (y ≫ DisplayedFiber.target h) ≫ a = r ≫ i := by
      rw [yt, Category.assoc, m.w, ← Category.assoc, o]
    exact Line.ext fun x s => (Patching.square a₀ (H.val x s)).trans
      ((congrArg (atLabel a) (ha x s)).trans (congrArg (fun n => atLabel n x) p))
  obtain ⟨L, lj, lr⟩ := Line.pullback l _ _ lt
  let K := (family h).line c
  have kt : K.post a = (Line.const b).post i := by
    have p : K.Above a (Line.const (c ≫ (family h).display ≫ pullback.snd t a ≫ a)) := (family h).line_above c
    rw [← Category.assoc (family h).display, ← Category.assoc c, v, m.w] at p
    exact Line.ext p
  obtain ⟨R, rk, rb⟩ := Line.pullback m _ _ kt
  have le (s) : L.atEnd s ≫ j = H.atEnd s ≫ DisplayedFiber.source h :=
    congrArg (fun J => Line.atEnd J s) lj
  have re (s) : R.atEnd s ≫ k = (c ≫ (family h).display) ≫ ends t a e s :=
    (congrArg (fun J => Line.atEnd J s) rk).trans ((family h).line_end c s)
  have lo (s) : L.atEnd s ≫ r = r := congrArg (fun J => Line.atEnd J s) lr
  have ro (s) : R.atEnd s ≫ b = b := congrArg (fun J => Line.atEnd J s) rb
  refine ⟨o, f, fr, L, fun x s => congrArg (fun J => Line.val J x s) lr,
    l.hom_ext ?_ ?_, l.hom_ext ?_ ?_, R, fun x s => congrArg (fun J => Line.val J x s) rb,
    m.hom_ext ?_ ?_, m.hom_ext ?_ ?_⟩
  · rw [le, hl, Category.assoc, Category.assoc, Category.assoc, fj, Category.assoc]
  · rw [lo, Category.assoc, fr, o]
  · rw [le, hr, ys, Category.id_comp]
  · rw [lo, Category.id_comp]
  · rw [re, Category.assoc f, u, ← Category.assoc f, fj, Category.assoc]
    exact Category.assoc _ _ _
  · rw [ro, Category.assoc, o, fr]
  · rw [re, Category.id_comp, Category.assoc]; exact v
  · rw [ro, Category.id_comp]

end Read

include l m in
theorem read (z : V ⟶ EquivalenceSpace.total t a)
    (w : z ≫ EquivalenceSpace.display t a = i) :
    ∃ g : X ⟶ Y, Represents t a i z r b g j k ∧ Nonempty (VerticalInverse r b g) := by
  obtain ⟨x, hx, u⟩ := graph l (f := z ≫ EquivalenceSpace.forget t a)
    ((Category.assoc _ _ _).trans w)
  obtain ⟨y, hy, o⟩ := graph m (f := z ≫ EquivalenceSpace.forget t a)
    ((Category.assoc _ _ _).trans w)
  have d : (x ≫ universal t a) ≫ rangeMap t a = r ≫ z ≫ EquivalenceSpace.forget t a := by
    rw [Category.assoc, FunctionGraph.over, hx.w]
  let g := hy.lift _ _ d
  have e : g ≫ y = x ≫ universal t a := hy.lift_fst _ _ _
  have f : g ≫ b = r := hy.lift_snd _ _ _
  exact ⟨g, ⟨f, w, x, y, hx, hy, e, u, o⟩,
    Read.inverse hx hy (FunctionGraph.over t a) z rfl f e⟩

theorem restrict {g : X ⟶ Y} {z : V ⟶ EquivalenceSpace.total t a}
    (u : Represents t a i z r b g j k)
    {D N P : Ordinary.{u}} {r' : D ⟶ P} {b' : N ⟶ P} {g' : D ⟶ N}
    {σ : P ⟶ V} {x : D ⟶ X} {y : N ⟶ Y}
    (l' : IsPullback x r' r σ) (m' : IsPullback y b' b σ)
    (o : g' ≫ b' = r') (w : g' ≫ y = x ≫ g) :
    Represents t a (σ ≫ i) (σ ≫ z) r' b' g' (x ≫ j) (y ≫ k) := by
  obtain ⟨_, p, n, h, a₁, a₂, d, e, f⟩ := u
  refine ⟨o, by rw [Category.assoc, p], x ≫ n, y ≫ h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc σ]; exact l'.paste_horiz a₁
  · rw [Category.assoc σ]; exact m'.paste_horiz a₂
  · rw [← Category.assoc, w, Category.assoc, d, Category.assoc]
  · rw [Category.assoc, e]
  · rw [Category.assoc, f]

open Box PathStart
include l in
private theorem eval_eq {g : X ⟶ Y} {z : V ⟶ EquivalenceSpace.total t a}
    (u : Represents t a i z r b g j k) (w : (z ≫ EquivalenceSpace.forget t a) ≫ base t a = i) :
    atSquare l.flip (i := t) (q := a) _ w = g ≫ k := by
  obtain ⟨_, _, x, y, hx, _, d, e, f⟩ := u
  have p := atSquare_pre (IsPullback.of_hasPullback (base t a) t) l.flip _ x w hx.w e
    (i := t) (q := a) (𝟙 _) (Category.id_comp _)
  simp only [Category.comp_id] at p
  refine p.trans ?_
  change x ≫ value t a = _
  rw [← FunctionGraph.result, ← Category.assoc, ← d, Category.assoc, f]

include l m in
/-- Transpose a homotopy of represented maps into the original function object. -/
theorem functions_path {g f : X ⟶ Y} {z z' : V ⟶ EquivalenceSpace.total t a}
    (u : Represents t a i z r b g j k) (v : Represents t a i z' r b f j k)
    (H : Line X Y) (p : H.Above b (Line.const r)) (h : H.atEnd false = g) (o : H.atEnd true = f) :
    ∃ K : Line V (functions t a), K.Above (base t a) (Line.const i) ∧
      K.atEnd false = z ≫ EquivalenceSpace.forget t a ∧
      K.atEnd true = z' ≫ EquivalenceSpace.forget t a := by
  let s := (cylinder_square r).flip.paste_horiz l
  have d : (H.traceMap ≫ k) ≫ a = (parameter (Extent.top X) ≫ j) ≫ t := by
    rw [Category.assoc, m.w, ← Category.assoc, Category.assoc (parameter _), l.w, ← Category.assoc]
    have e : H.traceMap ≫ b = parameter (Extent.top X) ≫ r :=
      congrArg Line.traceMap (show H.post b = Line.const r from Line.ext p)
    rw [e]
  obtain ⟨n, w, y⟩ := atSquare_exists s.flip (i := t) (q := a) _ d
  have e (j' : Bool) : atSquare l.flip (i := t) (q := a) (Vertical.insert V j' ≫ n)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans rfl)) =
      H.atEnd j' ≫ k := by
    have z := atSquare_pre s.flip l.flip (Vertical.insert V j') (Vertical.insert X j')
      rfl rfl rfl n w
    rw [y] at z
    exact z
  refine ⟨Line.fromTrace n, ?_, ?_, ?_⟩
  · intro X I x r
    exact congrArg (fun f : cylinder V ⟶ W => atLabel f (X := X) (I := I) ⟨x,rfl,r⟩) w
  · have a₀ := (Category.assoc _ _ _).trans u.2.1
    exact atSquare_ext l.flip _ a₀ ((e false).trans
      ((congrArg (· ≫ k) h).trans (eval_eq l u a₀).symm))
  · have a₁ := (Category.assoc _ _ _).trans v.2.1
    exact atSquare_ext l.flip _ a₁ ((e true).trans
      ((congrArg (· ≫ k) o).trans (eval_eq l v a₁).symm))

end SquareKit.Cubical.SmoothModes.LineTransport
