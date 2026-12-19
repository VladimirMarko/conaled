import SquareKit.Internal.Cubical.SmoothPathCancellation
import SquareKit.Internal.Cubical.SmoothReflectTotal

/-! Recenter a fiber contraction at a prescribed point, then transport
the datum and compute there by a path in the motive. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory IndexedTree Box PathStart
universe u
namespace Recenter
variable {T W D P : Ordinary.{u}} {p : T ⟶ W} {d : D ⟶ T}
    {F : Composition p} {G : Composition d} {point : W ⟶ T}

/-- The center supplied by contraction can differ from the point used for induction. -/
theorem from_point (hp : F.Lawful) (sectionPt : point ≫ p = 𝟙 _)
    (c : W ⟶ T) (C : Line T T) (a : C.Above p (Line.const p))
    (l : C.atEnd false = 𝟙 _) (r : C.atEnd true = p ≫ c) :
    ∃ L : Line T T, L.Above p (Line.const p) ∧
      L.atEnd false = p ≫ point ∧ L.atEnd true = 𝟙 _ := by
  have e : (p ≫ point) ≫ p = p := by rw [Category.assoc, sectionPt, Category.comp_id]
  have b : (C.reindex (p ≫ point)).Above p (Line.const p) := by
    intro X I z t
    exact (a (atLabel (p ≫ point) z) t).trans (congrArg (fun m => atLabel m z) e)
  obtain ⟨L, v, s, t⟩ := compare_lifts hp b a (by
    change (p ≫ point) ≫ C.atEnd true = C.atEnd true
    rw [r, ← Category.assoc, e])
  exact ⟨L, v, s.trans ((congrArg ((p ≫ point) ≫ ·) l).trans (Category.comp_id _)), t.trans l⟩

theorem from_point_refl (hp : F.Lawful) (sectionPt : point ≫ p = 𝟙 _)
    (L : Line T T) (a : L.Above p (Line.const p))
    (l : L.atEnd false = p ≫ point) (r : L.atEnd true = 𝟙 _) :
    ∃ H : Line (cylinder W) T, H.Above p (Line.const (parameter (Extent.top W))) ∧
      H.atEnd false = (L.reindex point).traceMap ∧
      H.atEnd true = (Line.const point).traceMap ∧
      ∀ j, H.reindex (Vertical.insert W j) = Line.const point := by
  have s (j) : (L.reindex point).atEnd j = point := by
    change point ≫ L.atEnd j = _
    cases j
    · rw [l, ← Category.assoc, sectionPt, Category.id_comp]
    · rw [r, Category.comp_id]
  have b : (L.reindex point).Above p (Line.const (point ≫ p)) :=
    fun z t => a (atLabel point z) t
  have k : (Line.const point).Above p (Line.const (point ≫ p)) := fun _ _ => rfl
  obtain ⟨H, v, x, y, f⟩ := Witness.fixed_square_over hp
    point L.reverse (fun z t => a z (Chain.reverse t))
    ((L.reverse_atEnd false).trans r) ((L.reverse_atEnd true).trans l) b k s
  rw [sectionPt, Category.comp_id] at v
  exact ⟨H, v, x, y, fun j => (f j).trans (congrArg Line.const (s j))⟩

variable (G : Composition d) {z : W ⟶ D}

theorem follow_pre {L : Line W T} (e : z ≫ d = L.atEnd false)
    (hg : G.Lawful) (k : P ⟶ W) :
    (G.followLine L z e).reindex k =
      G.followLine (L.reindex k) (k ≫ z) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) e)) :=
  G.fill_uniform (Composition.emptyBox e) hg k

theorem follow_congr {L K : Line W T} (e : z ≫ d = L.atEnd false)
    (f : z ≫ d = K.atEnd false) (a : L = K) :
    G.followLine L z e = G.followLine K z f := by subst K; rfl

/-- Transport along a based loop homotopic to reflexivity computes by a vertical path. -/
theorem transport_loop (hg : G.Lawful) {L : Line W T} (e : z ≫ d = point)
    (u : L.atEnd false = point)
    (H : Line (cylinder W) T) (h₀ : H.atEnd false = L.traceMap)
    (h₁ : H.atEnd true = (Line.const point).traceMap)
    (fix : ∀ j, H.reindex (Vertical.insert W j) = Line.const point) :
    Witness.Joined d point ((G.followLine L z (e.trans u.symm)).atEnd true) z := by
  let m := parameter (Extent.top W)
  have endEq (j) : (Witness.turn H).atEnd j = m ≫ point := congrArg Line.traceMap (fix j)
  have start : (m ≫ z) ≫ d = (Witness.turn H).atEnd false := by
    rw [Category.assoc, e, endEq]
  let Z := G.followLine (Witness.turn H) (m ≫ z) start
  let J := Line.fromTrace (Z.atEnd true)
  have v : J.Above d (Line.const point) := by
    have w : Z.atEnd true ≫ d = m ≫ point :=
      (Line.Above.atEnd (G.followLine_over hg start) true).trans (endEq true)
    intro X I x t
    exact congrArg (fun r : cylinder W ⟶ T => atLabel r (X := X) (I := I) ⟨x,rfl,t⟩) w
  have edge (j) {U : Line W T} (a : H.atEnd j = U.traceMap) (b : z ≫ d = U.atEnd false) :
      J.atEnd j = (G.followLine U z b).atEnd true := by
    have k : (Witness.turn H).reindex (Vertical.insert W j) = U := congrArg Line.fromTrace a
    have g : Z.reindex (Vertical.insert W j) = G.followLine U z b :=
      (follow_pre G start hg _).trans (follow_congr G _ b k)
    exact congrArg (fun A => Line.atEnd A true) g
  have b : z ≫ d = (Line.const point).atEnd false := e
  obtain ⟨R, r, l, t⟩ := compare_lifts hg v (G.followLine_over hg b) (edge true h₁ b)
  exact ⟨R, r, l.trans (edge false h₀ _), t.trans (G.followLine_start hg b)⟩

/-- Transport using the supplied contraction square. -/
theorem eliminate_along (G : Composition d) (hg : G.Lawful) (sectionPt : point ≫ p = 𝟙 _)
    (L : Line T T)
    (l : L.atEnd false = p ≫ point) (r : L.atEnd true = 𝟙 _) (e : z ≫ d = point)
    (H : Line (cylinder W) T)
    (x : H.atEnd false = (L.reindex point).traceMap)
    (y : H.atEnd true = (Line.const point).traceMap)
    (f : ∀ i, H.reindex (Vertical.insert W i) = Line.const point) :
    let K := G.followLine L (p ≫ z) (by rw [Category.assoc, e, l])
    K.Above d L ∧ K.atEnd false = p ≫ z ∧ K.atEnd true ≫ d = 𝟙 _ ∧
      Witness.Joined d point (point ≫ K.atEnd true) z := by
  have b : (p ≫ z) ≫ d = L.atEnd false := by rw [Category.assoc, e, l]
  have v : (G.followLine L (p ≫ z) b).Above d L := G.followLine_over hg b
  refine ⟨v, G.followLine_start hg b, (Line.Above.atEnd v true).trans r, ?_⟩
  have s : (L.reindex point).atEnd false = point := by
    change point ≫ L.atEnd false = _
    rw [l, ← Category.assoc, sectionPt, Category.id_comp]
  have w : point ≫ p ≫ z = z := by rw [← Category.assoc, sectionPt, Category.id_comp]
  have compare {j : W ⟶ D} (h : j = z) (u : j ≫ d = (L.reindex point).atEnd false) :
      G.followLine (L.reindex point) j u =
        G.followLine (L.reindex point) z (e.trans s.symm) := by subst j; rfl
  have g := (follow_pre G b hg point).trans (compare w _)
  have eq := congrArg (fun A => Line.atEnd A true) g
  change Witness.Joined d point (((G.followLine L (p ≫ z) b).reindex point).atEnd true) z
  rw [eq]
  exact transport_loop G hg e s H x y f

/-- Transport the specified datum along the recentered contraction.
Keep the lift itself and its computation at the prescribed point. -/
theorem eliminate (hp : F.Lawful) (hg : G.Lawful) (sectionPt : point ≫ p = 𝟙 _)
    (L : Line T T) (a : L.Above p (Line.const p))
    (l : L.atEnd false = p ≫ point) (r : L.atEnd true = 𝟙 _) (e : z ≫ d = point) :
    let K := G.followLine L (p ≫ z) (by rw [Category.assoc, e, l])
    K.Above d L ∧ K.atEnd false = p ≫ z ∧ K.atEnd true ≫ d = 𝟙 _ ∧
      Witness.Joined d point (point ≫ K.atEnd true) z := by
  obtain ⟨H, _, x, y, f⟩ := from_point_refl hp sectionPt L a l r
  exact eliminate_along G hg sectionPt L l r e H x y f

/-- Pull contractibility back along a fiberwise homotopy retract.
Only the recovery on the retract is needed. -/
theorem retract {Y : Ordinary.{u}} {q : Y ⟶ W} (hp : F.Lawful)
    {f : T ⟶ Y} {g : Y ⟶ T} (hf : f ≫ q = p) (hg : g ≫ p = q)
    (j : Witness.Joined p p (f ≫ g) (𝟙 T))
    (c : W ⟶ Y) (C : Line Y Y) (a : C.Above q (Line.const q))
    (l : C.atEnd false = 𝟙 _) (r : C.atEnd true = q ≫ c) :
    Witness.Joined p p (𝟙 T) (p ≫ c ≫ g) := by
  obtain ⟨J, v, u, w⟩ := j
  have k : ((C.reverse.reindex f).post g).Above p (Line.const p) := by
    intro X I z t
    exact (congrArg (fun m => atLabel m (C.val (atLabel f z) (Chain.reverse t))) hg).trans
      ((a (atLabel f z) (Chain.reverse t)).trans (congrArg (fun m => atLabel m z) hf))
  have h (b) : ((C.reverse.reindex f).post g).atEnd b = (f ≫ C.atEnd (!b)) ≫ g :=
    congrArg (fun m => (f ≫ m) ≫ g) (C.reverse_atEnd b)
  have b : J.reverse.Above p (Line.const p) := fun z i => v z (Chain.reverse i)
  obtain ⟨H, m, n, o⟩ := compare_lifts hp b k
    (((J.reverse_atEnd true).trans u).trans ((h true).trans
      (congrArg (· ≫ g) ((congrArg (f ≫ ·) l).trans (Category.comp_id _)))).symm)
  refine ⟨H, m, n.trans ((J.reverse_atEnd false).trans w), o.trans ((h false).trans ?_)⟩
  change (f ≫ C.atEnd true) ≫ g = _
  rw [r, ← Category.assoc, hf, Category.assoc]

variable {Y : Ordinary.{u}} {q : Y ⟶ W} {y : W ⟶ Y}

theorem reverse_exists {a b : Bool → (Y ⟶ Y)} (e : Vertical.Along q q a)
    (f : Vertical.Along q q b) (k : ∀ j, a (!j) = b j) :
    ∃ m : e.total ⟶ f.total, m ≫ f.display = e.display ∧
      f.line m = (e.line (𝟙 _)).reverse := by
  apply f.line_exists
  · exact fun {_ _} z t => e.line_above (𝟙 _) z (Chain.reverse t)
  · intro j
    rw [Line.reverse_atEnd, e.line_end, Category.id_comp, k]

theorem reverse_inverse {a b : Bool → (Y ⟶ Y)} (e : Vertical.Along q q a)
    (f : Vertical.Along q q b) {m : e.total ⟶ f.total} {n : f.total ⟶ e.total}
    (hm : m ≫ f.display = e.display) (lm : f.line m = (e.line (𝟙 _)).reverse)
    (hn : n ≫ e.display = f.display) (ln : e.line n = (f.line (𝟙 _)).reverse) :
    m ≫ n = 𝟙 _ := by
  apply e.line_ext
  · rw [Category.assoc, hn, hm, Category.id_comp]
  rw [e.line_pre, ln]
  have h : (f.line (𝟙 _)).reindex m = f.line m := by
    rw [← f.line_pre, Category.comp_id]
  change ((f.line (𝟙 _)).reindex m).reverse = _
  rw [h, lm]
  apply Line.ext
  intro X I z t
  exact congrArg ((e.line (𝟙 _)).val z) (Chain.reverse_reverse t)

def ends (q : Y ⟶ W) (y : W ⟶ Y) : Bool → (Y ⟶ Y) := Bool.rec (q ≫ y) (𝟙 _)

theorem singleton (hy : y ≫ q = 𝟙 _) : Vertical.Along q q (ends q y) := by
  constructor
  intro j
  cases j
  · exact (Based.family hy).over true
  · exact Category.id_comp _

theorem singleton_contraction {Q : Composition q} (hq : Q.Lawful) (hy : y ≫ q = 𝟙 _) :
    ∃ c : W ⟶ (singleton hy).total, Witness.Joined ((singleton hy).display ≫ q)
      ((singleton hy).display ≫ q) (𝟙 _) (((singleton hy).display ≫ q) ≫ c) := by
  obtain ⟨m, a, l⟩ := reverse_exists (singleton hy) (Based.family hy) (by intro j; cases j <;> rfl)
  obtain ⟨n, b, r⟩ := reverse_exists (Based.family hy) (singleton hy) (by intro j; cases j <;> rfl)
  have inv := reverse_inverse _ _ a l b r
  obtain ⟨C, u, s, t⟩ := Based.contraction hy
  have v : C.Above (Based.base hy) (Line.const (Based.base hy)) :=
    fun z i => (congrArg (atLabel q) (u z i)).trans (Based.above hy z i)
  refine ⟨Based.center hy ≫ n, retract (Composition.total_lawful ((singleton hy).lawful hq) hq)
    (f := m) (g := n) (q := Based.base hy) ?_ ?_ ?_ _ C v s t⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) a)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) b)
  · exact ⟨Line.const (𝟙 _), fun _ _ => rfl, inv.symm, rfl⟩

/-- A fixed recentering and the computation line for transport in its motive. -/
structure Induction (G : Composition d) (point : W ⟶ T) (p : T ⟶ W) (z : W ⟶ D) where
  path : Line T T
  over : path.Above p (Line.const p)
  start : path.atEnd false = p ≫ point
  finish : path.atEnd true = 𝟙 _
  datum : z ≫ d = point
  beta : Line W D
  vertical : beta.Above d (Line.const point)
  begin_at : beta.atEnd false = point ≫
    (G.followLine path (p ≫ z) (by rw [Category.assoc, datum, start])).atEnd true
  end_at : beta.atEnd true = z

variable {G} (I : Induction G point p z)

abbrev Induction.lift := G.followLine I.path (p ≫ z) (by rw [Category.assoc, I.datum, I.start])

theorem Induction.section_over (hg : G.Lawful) : I.lift.atEnd true ≫ d = 𝟙 _ :=
  (Line.Above.atEnd (G.followLine_over hg (L := I.path) (a := p ≫ z)
    (by rw [Category.assoc, I.datum, I.start])) true).trans I.finish

theorem Induction.restrict (hg : G.Lawful) (k : P ⟶ T) :
    I.lift.reindex k = G.followLine (I.path.reindex k) (k ≫ p ≫ z)
      (by rw [Category.assoc, Category.assoc, I.datum]; exact congrArg (k ≫ ·) I.start.symm) :=
  follow_pre G _ hg k

theorem Induction.compute (k : P ⟶ W) :
    (I.beta.reindex k).Above d (Line.const (k ≫ point)) ∧
    (I.beta.reindex k).atEnd false = (k ≫ point) ≫ I.lift.atEnd true ∧
    (I.beta.reindex k).atEnd true = k ≫ z :=
  ⟨fun t j => I.vertical (atLabel k t) j, congrArg (k ≫ ·) I.begin_at,
    congrArg (k ≫ ·) I.end_at⟩

theorem induce (hp : F.Lawful) (hg : G.Lawful) (sectionPt : point ≫ p = 𝟙 _)
    (e : z ≫ d = point) (c : W ⟶ T) (j : Witness.Joined p p (𝟙 _) (p ≫ c)) :
    Nonempty (Induction G point p z) := by
  obtain ⟨C, a, l, r⟩ := j
  obtain ⟨L, v, s, t⟩ := from_point hp sectionPt c C a l r
  obtain ⟨B, b, u, w⟩ := (eliminate G hp hg sectionPt L v s t e).2.2.2
  exact ⟨⟨L, v, s, t, e, B, b, u, w⟩⟩

/-- The recentered path and square, chosen before the motive and datum. -/
structure Centered (p : T ⟶ W) (x : W ⟶ T) where
  section_eq : x ≫ p = 𝟙 _
  path : Line T T
  over : path.Above p (Line.const p)
  start : path.atEnd false = p ≫ x
  finish : path.atEnd true = 𝟙 _
  square : Line (cylinder W) T
  vertical : square.Above p (Line.const (parameter (Extent.top W)))
  loop : square.atEnd false = (path.reindex x).traceMap
  flat : square.atEnd true = (Line.const x).traceMap
  fixed : ∀ j, square.reindex (Vertical.insert W j) = Line.const x

theorem Centered.induce (C : Centered p point) {G : Composition d} (hg : G.Lawful)
    (e : z ≫ d = point) : ∃ I : Induction G point p z, I.path = C.path := by
  obtain ⟨B, b, u, w⟩ := (eliminate_along G hg C.section_eq C.path C.start C.finish e
    C.square C.loop C.flat C.fixed).2.2.2
  exact ⟨⟨C.path, C.over, C.start, C.finish, e, B, b, u, w⟩, rfl⟩

theorem Centered.of_fiber {Y : Ordinary.{u}} {q : Y ⟶ W} {y : W ⟶ Y}
    {a : T ⟶ Y} {A : Composition a} {Q : Composition q}
    (ha : A.Lawful) (hq : Q.Lawful) (hy : y ≫ q = 𝟙 _)
    {f : T ⟶ (singleton hy).total} (v : VerticalInverse a (singleton hy).display f)
    (h : point ≫ a = y) : Nonempty (Centered (a ≫ q) point) := by
  have ht := Composition.total_lawful ha hq
  obtain ⟨c, C, u, l, r⟩ := singleton_contraction hq hy
  let w := v.total q
  have j : Witness.Joined (a ≫ q) (a ≫ q) (f ≫ w.inv) (𝟙 _) :=
    ⟨w.left, w.left_over, w.left_start, w.left_finish⟩
  have e : point ≫ a ≫ q = 𝟙 _ := by rw [← Category.assoc, h, hy]
  obtain ⟨R, o, s, t⟩ := retract ht w.over w.inv_over j c C u l r
  obtain ⟨L, m, i, k⟩ := from_point ht e _ R o s t
  obtain ⟨H, a, b, d, f⟩ := from_point_refl ht e L m i k
  exact ⟨⟨e, L, m, i, k, H, a, b, d, f⟩⟩

/-- The source's fiber equivalence over the moving endpoint suffices.
There is no condition on the image of the chosen point. -/
theorem of_fiber {a : T ⟶ Y} {A : Composition a} {Q : Composition q}
    (ha : A.Lawful) (hq : Q.Lawful) (hy : y ≫ q = 𝟙 _)
    {f : T ⟶ (singleton hy).total} (v : VerticalInverse a (singleton hy).display f)
    (hg : G.Lawful) (h : point ≫ a = y) (e : z ≫ d = point) :
    Nonempty (Induction G point (a ≫ q) z) := by
  obtain ⟨C⟩ := Centered.of_fiber ha hq hy v h
  obtain ⟨I, _⟩ := C.induce hg e
  exact ⟨I⟩

/-- Read the transported section and the same computation line in the
original coordinates of a branch. -/
theorem Induction.read {X M : Ordinary.{u}} {i : X ⟶ T} {n : M ⟶ D} {a : M ⟶ X}
    {x : W ⟶ X} {datum : W ⟶ M} (hg : G.Lawful) (s : IsPullback n a d i)
    (hx : x ≫ i = point) (hd : datum ≫ a = x) (hz : datum ≫ n = z) :
    ∃ (j : X ⟶ M) (B : Line W M), j ≫ a = 𝟙 _ ∧ j ≫ n = i ≫ I.lift.atEnd true ∧
      B.Above a (Line.const x) ∧ B.atEnd false = x ≫ j ∧ B.atEnd true = datum ∧
      B.post n = I.beta := by
  have e : (i ≫ I.lift.atEnd true) ≫ d = 𝟙 _ ≫ i := by
    rw [Category.assoc, I.section_over hg, Category.comp_id, Category.id_comp]
  let j := s.lift _ _ e
  have u : j ≫ a = 𝟙 _ := s.lift_snd _ _ _
  have v : j ≫ n = i ≫ I.lift.atEnd true := s.lift_fst _ _ _
  have k : I.beta.post d = (Line.const x).post i :=
    (Line.ext I.vertical).trans (congrArg Line.const hx.symm)
  obtain ⟨B, b, r⟩ := Line.pullback s _ _ k
  have o (t) : B.atEnd t ≫ n = I.beta.atEnd t := congrArg (fun L => Line.atEnd L t) b
  have y (t) : B.atEnd t ≫ a = x := congrArg (fun L => Line.atEnd L t) r
  refine ⟨j, B, u, v, fun t w => congrArg (fun L => Line.val L t w) r,
    s.hom_ext ?_ ?_, s.hom_ext ((o true).trans (I.end_at.trans hz.symm)) ((y true).trans hd.symm), b⟩
  · rw [o, Category.assoc, v, ← Category.assoc, hx]
    exact I.begin_at
  · rw [y, Category.assoc, u, Category.comp_id]

end Recenter
end SquareKit.Cubical.SmoothModes
