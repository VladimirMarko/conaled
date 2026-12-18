import Applications.Containers.Higher

/-! Iterating the linear adjunction. Argument zero is the first removed
position and the last one restored by the nested plugs. -/
noncomputable section
namespace Applications.Containers.Abstraction
open Higher
variable {P Q : Container} {X : Type}

/-- The source gains one position at each successor. -/
def inputs (P : Container) : ℕ → Container
  | 0 => P
  | n+1 => extra (inputs P n)

def holes (Q : Container) : ℕ → Container
  | 0 => Q
  | n+1 => holes (D Q) n

def curry (P Q : Container) : (n : ℕ) →
    Linear (inputs P n) Q ≃ Linear P (holes Q n)
  | 0 => Equiv.refl _
  | n+1 => (transpose (inputs P n) Q).trans (curry P (D Q) n)

def supply (x : P.Obj X) (v : X) : (extra P).Obj X :=
  ⟨x.1,fun p => Option.elim p v x.2⟩

def arguments (P : Container) (x : P.Obj X) : (n : ℕ) → (Fin n → X) → (inputs P n).Obj X
  | 0, _ => x
  | n+1, v => supply (P := inputs P n) (arguments P x n (v ∘ Fin.succ)) (v 0)

def applyAll (Q : Container) : (n : ℕ) → (holes Q n).Obj X → (Fin n → X) → Q.Obj X
  | 0, c, _ => c
  | n+1, c, v => run (plug Q)
      (supply (P := D Q) (applyAll (D Q) n c (v ∘ Fin.succ)) (v 0))

private theorem run_extend (f : Linear P Q) (x : P.Obj X) (v : X) :
    run (extend f) (supply x v) = supply (run f x) v := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  cases i <;> rfl

theorem uncurry_apply (n : ℕ) (f : Linear P (holes Q n)) (x : P.Obj X) (v : Fin n → X) :
    run ((curry P Q n).symm f) (arguments P x n v) = applyAll Q n (run f x) v := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih =>
    change run ((transpose (inputs P n) Q).symm ((curry P (D Q) n).symm f))
      (supply (P := inputs P n) _ _) = _
    rw [factor, run_then, run_extend]
    exact congrArg (fun z => run (plug Q) (supply (P := D Q) z (v 0)))
      (ih (Q := D Q) f (v ∘ Fin.succ))

theorem beta (n : ℕ) (g : Linear (inputs P n) Q) (x : P.Obj X) (v : Fin n → X) :
    applyAll Q n (run (curry P Q n g) x) v = run g (arguments P x n v) := by
  rw [← uncurry_apply, Equiv.symm_apply_apply]

def frames (Q : Container) (X : Type) : (n : ℕ) →
    (holes Q n).Obj X ≃ (Σ s : Q.A, Frame (Q.B s) X n)
  | 0 => Equiv.sigmaCongrRight fun s => Higher.zero (Q.B s) X
  | n+1 => (frames (D Q) X n).trans
      ((Equiv.sigmaAssoc (fun s i => Frame (Others (I := Q.B s) i) X n)).trans
        (Equiv.sigmaCongrRight fun s => step (Q.B s) X n))

def filled (Q : Container) (n : ℕ) (c : Σ s : Q.A, Frame (Q.B s) X n) (v : Fin n → X) :
    Q.Obj X := ⟨c.1,Higher.fill c.2 v⟩

private theorem plug_step (s : Q.A) (i : Q.B s) (n : ℕ) (h : Frame (Others i) X n)
    (v : Fin (n+1) → X) :
    run (plug Q) (supply (P := D Q) ⟨⟨s,i⟩,Higher.fill h (v ∘ Fin.succ)⟩ (v 0)) =
      filled Q (n+1) ⟨s,step _ _ _ ⟨i,h⟩⟩ v := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  change Containers.fill ⟨i,Higher.fill h (v ∘ Fin.succ)⟩ (v 0) j = _
  by_cases e : j = i
  · subst j
    exact (at_hole _ _).trans (fill_step i h v).symm
  · exact (away _ _ _ e).trans (fill_skip i h v ⟨j,e⟩).symm

theorem apply_frames (Q : Container) (n : ℕ) (c : (holes Q n).Obj X) (v : Fin n → X) :
    applyAll Q n c v = filled Q n (frames Q X n c) v := by
  induction n generalizing Q with
  | zero =>
    exact congrArg (fun k => (⟨c.1,k⟩ : Q.Obj X)) (fill_zero c.2 v).symm
  | succ n ih =>
    refine (congrArg (fun z => run (plug Q) (supply (P := D Q) z (v 0)))
      (ih (D Q) c (v ∘ Fin.succ))).trans ?_
    let z := frames (D Q) X n c
    exact plug_step (Q := Q) z.1.1 z.1.2 n z.2 v

end Applications.Containers.Abstraction
