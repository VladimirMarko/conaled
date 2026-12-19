import SquareKit.Internal.Cubical.SmoothParameterChange

/-! A Flat argument over ordinary parameters, followed by two changes
of parameters. Use the same rule and pull the original classification. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothParameterElimination
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
  SectionSpace Mixed Decoding Flat SectionSpace.Dependent
universe u v
variable {K : SquareKit.Cubical.Presheaf.Context.{max (u+1) (v+1)}}
    {A M X D Y Z : Ordinary.{max (u+1) (v+1)}} {p : A ⟶ δ K}
    {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ raw.obj A} {d : Y ⟶ Flat.space p} {r : X ⟶ δ K}
    (e : IsPullback a c r (box p ≫ Flat.display p)) (k : IsPullback b d r (Flat.display p))
    {q : M ⟶ Y} (s : SmallFibers.{max (u+1) (v+1),v} q) (Q : LocalOperations q)
    (z : D ⟶ M) (P : LocalOperations p) (w : z ≫ q = pulledInput e k)

include P w in
theorem apply_family (small : SmallFibers.{max (u+1) (v+1),u} p)
    {f : Z ⟶ X} {y : Z ⟶ Flat.space p} (h : f ≫ r = y ≫ Flat.display p)
    {x : Z ⟶ raw.obj A} (l : f ≫ r = x ≫ box p ≫ Flat.display p) :
    SmallFibers.{max (u+1) (v+1),u} (Flat.display p) ∧
    ∃ (V : Universal (box p) (Flat.display p) (raise.{v+1,u+1}.map localMap.{v}))
      (J : Dependent e k V (Wide.localFamily.{v,u+1} s Q) z),
      J.applyAt h ≫ q = k.lift f y h ∧
      J.applyAt (l.trans (Category.assoc _ _ _).symm) = e.lift f x l ≫ z := by
  obtain ⟨V⟩ := eliminate_wide.{v,u+1} P
  obtain ⟨J⟩ := dependent e k V (Wide.localFamily.{v,u+1} s Q) z w
  exact ⟨Flat.small small, V, J, J.apply_over h, J.apply_box l⟩

variable {X' D' Y' M' X'' D'' Y'' M'' : Ordinary.{max (u+1) (v+1)}}
    {a' : D' ⟶ X'} {b' : Y' ⟶ X'} {c' : D' ⟶ raw.obj A} {d' : Y' ⟶ Flat.space p} {r' : X' ⟶ δ K}
    {a'' : D'' ⟶ X''} {b'' : Y'' ⟶ X''} {c'' : D'' ⟶ raw.obj A} {d'' : Y'' ⟶ Flat.space p}
    {r'' : X'' ⟶ δ K}
    (e' : IsPullback a' c' r' (box p ≫ Flat.display p)) (k' : IsPullback b' d' r' (Flat.display p))
    (e'' : IsPullback a'' c'' r'' (box p ≫ Flat.display p)) (k'' : IsPullback b'' d'' r'' (Flat.display p))
    {f : X' ⟶ X} {g : X'' ⟶ X'} (o : f ≫ r = r') (t : g ≫ r' = r'')
    {q' : M' ⟶ Y'} {q'' : M'' ⟶ Y''} {m : M' ⟶ M} {n : M'' ⟶ M'}
    (h : IsPullback m q' q (induced k k' o)) (l : IsPullback n q'' q' (induced k' k'' t))

include P w in
theorem twice {j : Z ⟶ X'} {y : Z ⟶ Flat.space p} (hy : j ≫ r' = y ≫ Flat.display p) :
    ∃ (V : Universal (box p) (Flat.display p) (raise.{v+1,u+1}.map localMap.{v}))
      (J : Dependent e k V (Wide.localFamily.{v,u+1} s Q) z)
      (R : J.Changed e' k' o h) (S : R.Changed e'' k'' t l)
      (W : J.Changed e'' k'' (f := g ≫ f) (by rw [Category.assoc, o, t])
        (show IsPullback (n ≫ m) q'' q _ by rw [← induced_paste k k' o k'' t]; exact l.paste_horiz h)),
      R.applyAt hy ≫ m = J.applyAt (f := j ≫ f) (y := y) (by rw [Category.assoc, o]; exact hy) ∧
      S.value = W.value ∧ S.run.result.value = W.run.result.value := by
  obtain ⟨V⟩ := eliminate_wide.{v,u+1} P
  obtain ⟨J⟩ := dependent e k V (Wide.localFamily.{v,u+1} s Q) z w
  obtain ⟨R⟩ := J.specialize e' k' o h
  obtain ⟨S⟩ := R.specialize e'' k'' t l
  obtain ⟨W⟩ := J.specialize e'' k'' (f := g ≫ f) (by rw [Category.assoc, o, t])
    (show IsPullback (n ≫ m) q'' q _ by rw [← induced_paste k k' o k'' t]; exact l.paste_horiz h)
  obtain ⟨a, _, b⟩ := J.paste k'' t R e'' l S W
  exact ⟨V, J, R, S, W, J.apply_change R hy, a, b⟩

end Examples.SmoothParameterElimination
