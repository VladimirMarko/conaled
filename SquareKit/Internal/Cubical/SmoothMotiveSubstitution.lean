import SquareKit.Internal.Cubical.SmoothMotiveInduction

/-! Simultaneously replace the open motive and datum. Compare fresh
applications by their interpreted endpoints and the same datum line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Datum
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    (D : N.Decoder E) {U V : Scope.{v}} {i j : Node}

variable {D} {r : Valuation D U} {s : Valuation D V}
    {f : Substitution U V} (h : Acts r f s)
    {a : Input U i j} {H : DatumLine N}

def Acts.read (d : Reads (Datum.diagonal D) r.lines a.datum H) :
    Reads (Datum.diagonal D) s.lines (a.subst f).datum H :=
  d.subst f.lines (s := s.lines) h.lines

variable {W : Scope.{v}} {t : Valuation D W} {g : Substitution V W}

def Acts.paste (k : Acts s g t) : Acts r (f.paste g) t where
  heads x := (eval_subst k (f.heads x)).trans (h.heads x)
  lines x := (h.lines x).subst g.lines (s := t.lines) k.lines

private theorem compare {A X L : Presheaf.Context.{u+1}}
    {π : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X} {G : AtType π b x}
    {T B : Ordinary.{u+1}} {q : T ⟶ B} {P : δ X ⟶ B}
    {Q : LocalOperations q} {c : SmallFibers.{u+1,u} q}
    {z : Line (δ A) T} {m n : Bool → (δ X ⟶ T)}
    {e : Along q P m} {e' : Along q P n} (u : m = n)
    (S : AtType.PathResult G e Q c z) (J : AtType.PathResult G e' Q c z) :
    S.term.parameter = J.term.parameter ∧ S.term.firstMap = J.term.firstMap ∧
    S.term.pathMap = J.term.pathMap ∧ S.line = J.line ∧
    e.line S.term.beta.traceMap = e'.line J.term.beta.traceMap := by
  subst n
  rw [AtType.PathResult.unique S J]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

include h in
theorem compare_subst (S : Run r a H) (J : Run s (a.subst f) H) :
    S.term.parameter = J.term.parameter ∧ S.term.firstMap = J.term.firstMap ∧
    S.term.pathMap = J.term.pathMap ∧ value r a S = value s (a.subst f) J ∧
    betaSquare r a S = betaSquare s (a.subst f) J :=
  compare (c := N.code.innerCode.small) (ends_subst a h).symm S J

include h in
theorem apply_subst (a : Input U i j) :
    ∃ H, Nonempty (Reads (Datum.diagonal D) r.lines a.datum H) ∧
      Nonempty (Reads (Datum.diagonal D) s.lines (a.subst f).datum H) ∧
      ∃ (S : Run r a H) (J : Run s (a.subst f) H),
        value r a S = value s (a.subst f) J ∧ betaSquare r a S = betaSquare s (a.subst f) J := by
  obtain ⟨H, ⟨d⟩, ⟨S⟩⟩ := interpret r a
  have k := h.read (a := a) d
  obtain ⟨J⟩ := run s (a.subst f) k
  exact ⟨H, ⟨d⟩, ⟨k⟩, S, J, (compare_subst h S J).2.2.2⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
