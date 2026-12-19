import SquareKit.Internal.Cubical.SmoothBoxPath
import SquareKit.Internal.Cubical.SmoothBasedDecode
import SquareKit.Internal.Cubical.SmoothPathResult
import SquareKit.Internal.Cubical.SmoothPathComposite

/-! Apply crisp induction to the composite of the mapped box-path
computation and reversed transport at reflexivity. Extend the resulting
recovery through the Code match while retaining the entire line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.AtType
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    (E : AtType a b x) {T D Y : Ordinary.{u+1}} {p : T ⟶ D} {q : Y ⟶ D}
    {f : T ⟶ Y} (v : VerticalInverse p q f) {i : δ X ⟶ T} {j : δ X ⟶ Y}
    (u : i ≫ f = j) (Q : LocalOperations p) (s : SmallFibers.{u+1,u} p)

abbrev recoverEnds (i : δ X ⟶ T) (j : δ X ⟶ Y) : Bool → (δ X ⟶ T) :=
  Bool.rec (j ≫ v.inv) i

include u in
theorem recover_along : Along p (i ≫ p) (recoverEnds v i j) := by
  constructor
  intro c
  cases c
  · change (j ≫ v.inv) ≫ p = _
    rw [Category.assoc, v.inv_over, ← u, Category.assoc, v.over]
  · rfl

variable {z : δ A ⟶ Y} (B : Line (δ A) Y)
    (o : B.Above q (Line.const (delta x ≫ i ≫ p)))
    (l : B.atEnd false = delta x ≫ j) (r : B.atEnd true = z)
    (H : Line (δ A) T) (g : H.Above p (Line.const (delta x ≫ i ≫ p)))
    (m : H.atEnd false = z ≫ v.inv) (n : H.atEnd true = delta x ≫ i)

include o l r g m n in
theorem encode_branch :
    ∃ C : PathComposite p (delta x ≫ i ≫ p) (B.post v.inv) H,
      Nonempty (PathResult E (recover_along v u) Q s C.path) := by
  have d : (B.post v.inv).Above p (Line.const (delta x ≫ i ≫ p)) := by
    intro Z I t k
    exact (congrArg (fun h => atLabel h (B.val t k)) v.inv_over).trans (o t k)
  have y : (B.post v.inv).atEnd true = H.atEnd false :=
    (congrArg (· ≫ v.inv) r).trans m.symm
  obtain ⟨C⟩ := compose_lines Q.lawful d g y
  refine ⟨C, path_result E (recover_along v u) Q s C.path C.above ?_⟩
  intro k
  cases k
  · exact C.start.trans ((congrArg (· ≫ v.inv) l).trans (Category.assoc _ _ _))
  · exact C.finish.trans n

variable (S : PathResult E (recover_along v u) Q s H)

include S in
theorem extend_recovery (t : LocalLifting i) :
    ∃ V : VerticalInverse p q f, V.inv = v.inv ∧ V.right = v.right ∧ V.left.reindex i = S.line := by
  have a : (f ≫ v.inv) ≫ p = p := by rw [Category.assoc, v.inv_over, v.over]
  have b : S.line.atEnd false = i ≫ f ≫ v.inv := by
    rw [← Category.assoc, u]
    exact S.endpoint false
  obtain ⟨K, d, r, h, c⟩ := t.line Q.patch Q.lawful a (Category.id_comp _) S.line S.above b
    ((S.endpoint true).trans (Category.comp_id _).symm)
  exact ⟨{ v with left := K, left_over := d, left_start := r, left_finish := h }, rfl, rfl, c⟩

end SquareKit.Cubical.SmoothModes.Crisp.AtType

namespace SquareKit.Cubical.SmoothModes.Flat.Decoded
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Recenter
universe u
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {hx : x ≫ p = 𝟙 _}
    {a : Bool → (δ (A.obj here) ⟶ B)}
    {c : Extension (box p) (source q a)} (D : Decoded hx c)

def encodeRefl := (D.transport.reindex D.reflBox).reverse

theorem encodeRefl_start :
    D.encodeRefl.atEnd false = D.reflBox ≫ D.laws.inv := by
  rw [encodeRefl, Line.reverse_atEnd, D.encode]
  rfl

theorem encodeRefl_finish :
    D.encodeRefl.atEnd true = raw.map D.reflPath ≫ inner c := by
  rw [encodeRefl, Line.reverse_atEnd]
  change D.reflBox ≫ D.transport.atEnd false = _
  erw [D.start, ← Category.assoc D.reflBox, ← Category.assoc D.reflBox, D.base, intro_over p hx, Category.id_comp]

theorem encodeRefl_above :
    D.encodeRefl.Above c.display (Line.const (raw.map D.reflPath ≫ inner c ≫ c.display)) := by
  have u : ((singleton (intro_over p hx)).line (𝟙 _)).reindex D.reflBox =
      Line.const (raw.map D.reflPath ≫ inner c ≫ c.display) := by
    rw [← Along.line_pre, Category.comp_id, D.line, ← Category.assoc]
    exact congrArg Line.const (boxed_point c.unit_square D.over).symm
  intro X I t j
  exact (D.above (atLabel D.reflBox t) (Chain.reverse j)).trans
    (congrArg (fun L => Line.val L t (Chain.reverse j)) u)
end SquareKit.Cubical.SmoothModes.Flat.Decoded

namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) {π : K ⟶ L} (E : AtType π (projection p q a) M.reflIndex)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (c : Extension (Flat.box p) (source q a))
    {b : δ K ⟶ M.boxPaths.total} (R : M.Branch E P s c b)
    (D : Decoded M.point c) (u : D.reflPath = M.reflPath)
    (v : D.reflBox = b) (t : Flat.inner c ≫ D.decode = R.value)

def codeOps : LocalOperations c.display := ⟨_, c.filled, c.patch⟩

include u v in
theorem encode_box_path :
    ∃ (C : PathComposite c.display (delta M.reflIndex ≫ Flat.inner c ≫ c.display)
        (R.beta.post D.laws.inv) D.encodeRefl)
      (S : AtType.PathResult E (AtType.recover_along D.laws t) (codeOps c) c.small C.path)
      (V : VerticalInverse c.display M.boxPaths.display D.decode),
      V.inv = D.laws.inv ∧ V.right = D.laws.right ∧ V.left.reindex (Flat.inner c) = S.line := by
  have y : D.encodeRefl.Above c.display (Line.const (delta M.reflIndex ≫ Flat.inner c ≫ c.display)) := by
    have h : D.encodeRefl.Above c.display (Line.const (raw.map D.reflPath ≫ Flat.inner c ≫ c.display)) :=
      D.encodeRefl_above
    rw [u] at h
    exact @h
  have n : D.encodeRefl.atEnd true = delta M.reflIndex ≫ Flat.inner c := by
    rw [D.encodeRefl_finish, u]
    rfl
  obtain ⟨C, ⟨S⟩⟩ := AtType.encode_branch E D.laws t (codeOps c) c.small R.beta R.vertical R.start
    (R.finish.trans v.symm) D.encodeRefl y D.encodeRefl_start n
  obtain ⟨V, g, i, j⟩ := AtType.extend_recovery E D.laws t (codeOps c) c.small C.path S (inner_lifting c)
  exact ⟨C, S, V, g, i, j⟩

end SquareKit.Cubical.SmoothModes.Crisp.Marked
