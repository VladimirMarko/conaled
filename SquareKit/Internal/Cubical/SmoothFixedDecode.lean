import SquareKit.Internal.Cubical.SmoothBoxPath
import SquareKit.Internal.Cubical.SmoothUniformJ
import SquareKit.Internal.Cubical.SmoothSolution
import SquareKit.Internal.Cubical.SmoothSplitTriple

/-! Extend the fixed box-path application and recover its value and
computation line at the resulting decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) {π : K ⟶ L} (E : AtType π (projection p q a) M.reflIndex)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (c : Extension (Flat.box p) (source q a))

variable {b : δ K ⟶ M.boxPaths.total} (h : b ≫ M.boxPaths.display = introMap p x)
    (t : M.boxPaths.line b = Line.const (introMap p x)) (R : M.Branch E P s c b)

include h t in
theorem decode :
    ∃ D : Decoded M.point c, D.reflPath = M.reflPath ∧ D.reflBox = b ∧
      Flat.inner c ≫ D.decode = R.value ∧
      R.beta.Above M.boxPaths.display (Line.const (raw.map D.reflPath ≫ Flat.inner c ≫ c.display)) ∧
      R.beta.atEnd false = raw.map D.reflPath ≫ Flat.inner c ≫ D.decode ∧
      R.beta.atEnd true = D.reflBox := by
  have J : BasedInduction (raw.map M.reflPath) := E.based
  obtain ⟨D, a, e, v⟩ := reconstruct_with M.point P c s M.refl_over M.refl_line J h t
    R.over ⟨R.beta, R.vertical, R.start, R.finish⟩
  refine ⟨D, a, e, v, ?_, ?_, ?_⟩
  · rw [a]
    exact R.vertical
  · rw [a, v]
    exact R.start
  · exact R.finish.trans e.symm

end SquareKit.Cubical.SmoothModes.Crisp.Marked

namespace SquareKit.Cubical.SmoothModes.Crisp.Triple
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Diagonal
universe u
variable {W A B C : Ordinary.{u+1}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a) (e : x ≫ m = Flat.eval A)
    {V D E : Ordinary.{u+1}} {p' : D ⟶ V} {q' : E ⟶ δ (D.obj here)}
    {m' : E ⟶ D} {y : δ (D.obj here) ⟶ E}
    (h' : IsPullback m' q' p' (raw.map p' ≫ Flat.eval V))
    (e' : y ≫ m' = Flat.eval D)
    {f : A ⟶ D} {g : W ⟶ V} (k : IsPullback f p p' g)
    {F : Ordinary.{u+1}} {r' : F ⟶ δ (E.obj here)} {n' : F ⟶ E} {b : Bool → (δ (E.obj here) ⟶ F)}
    (N : Marked q' y r' n' b)

include h h' e e' k M N in
theorem indices :
    ∃ (z : (paths r a).obj here ⟶ (paths r' b).obj here),
      IsPullback z (Marked.projection q r a) (Marked.projection q' r' b) (f.app here) ∧
      M.reflIndex ≫ z = f.app here ≫ N.reflIndex ∧
      ∃ (i : B ⟶ E) (j : C ⟶ F) (u : IsPullback j r r' (delta (i.app here)))
        (w : ∀ t, a t ≫ j = delta (i.app here) ≫ b t),
        IsPullback i q q' (delta (f.app here)) ∧ i ≫ m' = m ≫ f ∧
        x ≫ i = delta (f.app here) ≫ y ∧ j ≫ n' = n ≫ i ∧
        z = (pathMap u.w w).app here := by
  obtain ⟨i, u, d, v⟩ := first_change h e h' e' N.point k M.point
  obtain ⟨j, w, o, t, c, a₁⟩ := M.change_paths N u v
  exact ⟨_, c, NatTrans.congr_app a₁ here, i, j, w, o, u, d, v, t, rfl⟩

variable (R : Rule (p'.app here) (Marked.projection q' r' b) N.reflIndex N.diagonal
    Decoding.localMap.{u})

def fromRule : AtType (p.app here) (Marked.projection q r a) M.reflIndex :=
  let t := indices h M e h' e' k N
  ⟨_, _, _, _, _, _, _, R, _, _, t.choose, k.app here, t.choose_spec.1,
    M.diagonal, t.choose_spec.2.1⟩

theorem fromRule_paths :
    ∃ (i : B ⟶ E) (j : C ⟶ F) (u : IsPullback j r r' (delta (i.app here)))
      (w : ∀ t, a t ≫ j = delta (i.app here) ≫ b t),
      IsPullback i q q' (delta (f.app here)) ∧ i ≫ m' = m ≫ f ∧
      x ≫ i = delta (f.app here) ≫ y ∧ j ≫ n' = n ≫ i ∧
      (fromRule h M e h' e' k N R).n = (pathMap u.w w).app here :=
  (indices h M e h' e' k N).choose_spec.2.2

def fromSquares (u : Identity.OnSquares p' q' m' r' n') :
    AtType (p.app here) (Marked.projection q r a) M.reflIndex :=
  let v := u.choose_spec.choose_spec
  fromRule h M e h' v.choose_spec.1 k v.choose v.choose_spec.2.some

def fromType (u : Identity.HasRules p') :
    AtType (p.app here) (Marked.projection q r a) M.reflIndex :=
  fromSquares h M e (IsPullback.of_hasPullback p' (raw.map p' ≫ Flat.eval V)) k u

end SquareKit.Cubical.SmoothModes.Crisp.Triple

namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A X K B Y L C : Context.{u}} {x : A ⟶ X}
    {U M D T : Ordinary.{u}} {P : δ X ⟶ D} {d : M ⟶ U} {z : δ A ⟶ T}
    {f : T ⟶ M} {g : D ⟶ U} {q : T ⟶ D} {π : B ⟶ K} {r : C ⟶ B}
    {t : Y ⟶ C} {y : B ⟶ Y} {a : A ⟶ L} {b : X ⟶ A} {l : L ⟶ K} {m : A ⟶ B} {n : X ⟶ Y}
    {hy : y ≫ t ≫ r = 𝟙 _} {R : Rule π (t ≫ r) y hy d}
    (S : Instance R a b x l m n f g P q z)

theorem curried (types : δ K ⟶ unitContext) :
    S.value ≫ f = R.run types (motives π (t ≫ r) U) (branches π (t ≫ r) y hy U d)
      (last π (t ≫ r) y hy U d) (second π r t y hy d) (third π r t y hy d) (delta S.pathMap) ∧
    S.beta.post f = R.runBeta types (motives π (t ≫ r) U) (branches π (t ≫ r) y hy U d)
      (last π (t ≫ r) y hy U d) (delta S.firstMap) := by
  exact ⟨S.value_eq.trans (R.value_at types (motives π (t ≫ r) U) (branches π (t ≫ r) y hy U d)
    (last π (t ≫ r) y hy U d) (second π r t y hy d) (third π r t y hy d) (delta S.pathMap)).symm,
    S.beta_eq.trans (R.beta_at types (motives π (t ≫ r) U) (branches π (t ≫ r) y hy U d)
      (last π (t ≫ r) y hy U d) (delta S.firstMap)).symm⟩

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
