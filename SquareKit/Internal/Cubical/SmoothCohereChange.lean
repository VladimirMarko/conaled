import SquareKit.Internal.Cubical.SmoothFlatPreservation

/-! Read counit at a fixed presentation, then change both endpoints. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical
universe u
variable {K L J : Context.{u}} {A B C : Ordinary.{u}} {p : A ⟶ δ K} {q : B ⟶ δ L} {r : C ⟶ δ J}
    {s : K ⟶ L} {m : A ⟶ B} (h : IsPullback m p q (delta s))
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)}
    (ha : ∀ j, a j ≫ p = 𝟙 _) (hb : ∀ j, b j ≫ q = 𝟙 _)
    (k : ∀ j, a j ≫ m = delta s ≫ b j)

structure Evaluation (p : A ⟶ δ K) where
  read : space p ⟶ A
  over : read ≫ p = display p
  leaf : box p ≫ read = eval A

namespace Evaluation
def fromOps (P : LocalOperations p) : Evaluation p := ⟨exit P, exit_over P, exit_box P⟩
variable (V : Evaluation q)
def pull : Evaluation p where
  read := h.lift (change h ≫ V.read) (display p) (by erw [Category.assoc, V.over, (square h).w])
  over := h.lift_snd _ _ _
  leaf := by
    apply h.hom_ext
    · erw [Category.assoc, h.lift_fst]
      erw [← Category.assoc, change, box, mapTrees_leaf, Category.assoc, V.leaf]
      exact constantMode.adjunction.counit.naturality m
    · erw [Category.assoc, h.lift_snd, eval_over]
      exact leaf_over _

theorem pull_read : (V.pull h).read ≫ m = change h ≫ V.read := h.lift_fst _ _ _

variable (U : Evaluation p)
theorem intro (x : δ K ⟶ A) : introMap p x ≫ U.read = x := by
  erw [introMap, Category.assoc, U.leaf, raw_eval]

def path (a : Bool → (δ K ⟶ A)) :=
  pathMap (U.over.trans (Category.comp_id _).symm) (a := introEnds p a) (b := a)
    (fun j => (U.intro (a j)).trans (Category.id_comp _).symm)

theorem path_over : U.path a ≫ proj p a = target p a :=
  (pathMap_over (U.over.trans (Category.comp_id _).symm) (a := introEnds p a) (b := a)
    (fun j => (U.intro (a j)).trans (Category.id_comp _).symm)).trans (Category.comp_id _)

theorem path_eval {D : Ordinary.{u}} (x : D ⟶ paths (display p) (introEnds p a)) :
    Vertical.eval (x ≫ U.path a) = (Vertical.eval x).post U.read :=
  pathMap_eval _ _ x

theorem path_change :
    (V.pull h).path a ≫ pathMap h.w k = onTarget h k ≫ V.path b := by
  apply paths_ext
  · rw [Category.assoc, pathMap_over, ← Category.assoc, path_over, Category.assoc, path_over]
    exact (pathMap_over (square h).w (change_ends h k)).symm
  · have eq (x : paths (display p) (introEnds p a) ⟶ paths q b) : 𝟙 _ ≫ x = x := Category.id_comp _
    rw [← eq (_ ≫ pathMap h.w k), ← eq (onTarget h k ≫ _), ← Category.assoc,
      ← Category.assoc (𝟙 _) (onTarget h k)]
    have j := pathMap_eval (square h).w (change_ends h k) (𝟙 _)
    rw [pathMap_eval h.w k, path_eval, V.path_eval]
    refine Eq.trans ?_ (congrArg (fun l => Line.post l V.read) j).symm
    exact congrArg ((Vertical.eval (𝟙 (paths (display p) (introEnds p a)))).post) (V.pull_read h)


variable {R : Evaluation r} {t : L ⟶ J} {n : B ⟶ C} (l : IsPullback n q r (delta t))

theorem pull_comp : ((R.pull l).pull h).read = (R.pull (composite h l)).read := by
  apply (composite h l).hom_ext
  · rw [pull_read, ← Category.assoc, pull_read, Category.assoc, pull_read, change_comp, Category.assoc]
  · rw [over, over]

end Evaluation

section
variable {X Y D E W V : Ordinary.{u}} {d : X ⟶ W} {e : Y ⟶ V}
    {i : X ⟶ Y} {j : W ⟶ V} (u : IsPullback i d e j)
    {z : D ⟶ W} {w : E ⟶ V} {a' b' : D ⟶ X} {c' f' : E ⟶ Y}
    {m' : D ⟶ E} (v : m' ≫ w = z ≫ j) (g : a' ≫ d = z) (g' : b' ≫ d = z)
    (x : a' ≫ i = m' ≫ c') (y : b' ≫ i = m' ≫ f')
    {H : Line E Y}

include u v g g' x y in
theorem pull_join (o : H.Above e (Line.const w)) (r : H.atEnd false = c') (t : H.atEnd true = f') :
    ∃ L : Line D X, L.Above d (Line.const z) ∧ L.atEnd false = a' ∧
      L.atEnd true = b' ∧ L.post i = H.reindex m' := by
  have l : (H.reindex m').post e = (Line.const z).post j := by
    have z' : H.post e = Line.const w := Line.ext o
    exact (congrArg (fun L => Line.reindex L m') z').trans (congrArg Line.const v)
  obtain ⟨L, q, p⟩ := Line.pullback u _ _ l
  have a (b) : L.atEnd b ≫ i = m' ≫ H.atEnd b := congrArg (fun T => Line.atEnd T b) q
  have d' (b) : L.atEnd b ≫ d = z := congrArg (fun T => Line.atEnd T b) p
  refine ⟨L, fun s b => congrArg (fun T => Line.val T s b) p, u.hom_ext ?_ ((d' false).trans g.symm),
    u.hom_ext ?_ ((d' true).trans g'.symm), q⟩
  · rw [a, r, x]
  · rw [a, t, y]
end

variable (V : Evaluation q) (W : Evaluation (proj q b))
    {f : space (proj p a) ⟶ paths (display p) (introEnds p a)}
    {g : space (proj q b) ⟶ paths (display q) (introEnds q b)}
    {F : VerticalInverse (source p a) (target p a) f}
    {G : VerticalInverse (source q b) (target q b) g}
    (u : G.Restricts F (onSource h k ha hb) (onTarget h k))

include u in
theorem counit_change {H : Line (space (proj q b)) (paths q b)}
    (o : H.Above (proj q b) (Line.const (source q b)))
    (r : H.atEnd false = g ≫ V.path b) (t : H.atEnd true = W.read) :
    ∃ L : Line (space (proj p a)) (paths p a), L.Above (proj p a) (Line.const (source p a)) ∧
      L.atEnd false = f ≫ (V.pull h).path a ∧
      L.atEnd true = (W.pull (pathMap_square h k ha hb)).read ∧
      L.post (pathMap h.w k) = H.reindex (onSource h k ha hb) := by
  refine pull_join (pathMap_square h k ha hb) (source_square h k ha hb).w ?_
    (Evaluation.over _) ?_ (W.pull_read _) o r t
  · erw [Category.assoc, Evaluation.path_over, F.over]
  · erw [Category.assoc, Evaluation.path_change, ← Category.assoc, u.forward, Category.assoc]

end SquareKit.Cubical.SmoothModes.Flat
