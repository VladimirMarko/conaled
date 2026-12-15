import SquareKit.DependentTheoryMaps.Site
import SquareKit.DependentTheoryMaps.Support

/-! Free uses with identical labels may have different substitution origins. -/
namespace Examples.ScopedSites
open SquareKit.DependentTheoryMaps
open SquareKit.DependentTheoryMaps.Positions

namespace Indices
open SquareKit.DependentTheoryMaps.Occurrences

variable {A B : Type}

private theorem skip_equal (a : A) : (split a [a,a] (.inr (.inl ⟨rfl⟩))).val = ([a],[]) := rfl

/-- Empty images cannot supply a selected site. -/
private theorem empty_image (b : B) (x : A) (c : Origin (fun _ => []) b [x]) : False := by
  rcases c with h|h <;> cases h

private def binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩
private def twice : Expr binary Unit := .app () fun _ => .var (.inr ())
private def labels : Labels binary Nat := fun _ _ => 7

private theorem repeated_uses : uses labels 0 (Expr.subst (fun _ => twice) twice) =
    [((),7), ((),7), ((),7), ((),7)] := by rfl

private theorem hidden_locals : uses labels 0 (.app () fun _ => .var (.inl ⟨0, by decide +revert⟩) : Expr binary Unit) = [] := by rfl

private theorem inherited_label : uses labels 0 (Expr.subst (fun x => .var x) twice) =
    [((),7), ((),7)] := by rfl

/-- The third equal output came from the first use at the second site. -/
private theorem third_origin : (flatten (fun _ : Unit => [7,7]) 7 [(),()]).toFun
    (.inr (.inr (.inl ⟨rfl⟩))) = .inr (.inl (.inl ⟨rfl⟩)) := rfl

private theorem image_index : Nonempty (Slot ((), 7) (uses labels 0 (Expr.subst (fun _ => twice) twice))) :=
  ⟨(substitution labels 0 twice (fun _ => twice) ((), 7)).invFun
    (.inr (.inl (.inl ⟨rfl⟩)))⟩

end Indices

namespace Edits
open SquareKit.DependentTheoryMaps.Site

private abbrev binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩

private def children (a b : Bool) (i : Fin 2) : Expr binary (Fin 1 ⊕ Bool) :=
  .var (.inr (if i.val = 0 then a else b))

private def pair (a b : Bool) : Expr binary Bool := .app () (children a b)

private def second : Site binary (pair false false) false :=
  .child (S := binary) (s := ()) (xs := children false false) 1 (.here (Sum.inr false))

private theorem second_only : second.edit true = pair false true := by
  apply congrArg (Expr.app (S := binary) (V := Bool) ())
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private def labels : Labels binary Nat := fun _ _ => 7

private theorem third_at_split : ∃ p : Site binary (Expr.subst (fun _ => pair false false) (pair false false)) false,
    uses labels 0 (p.edit true) = [(false,7),(false,7),(true,7),(false,7)] := by
  obtain ⟨p,hp⟩ := locate (t := Expr.subst (fun _ => pair false false) (pair false false))
    (x := false) labels 0 7 [(false,7),(false,7)] [(false,7)] rfl
  exact ⟨p,hp true⟩

private theorem merging_names : (second.rename (fun _ => ())).edit () =
    Expr.rename (fun _ => ()) (second.edit true) :=
  second.natural (fun _ => ()) true

private theorem fixed_neighbors : ∃ l b u, uses labels 0 (pair false false) = l ++ (false,b) :: u ∧
    uses labels 0 (second.edit true) = l ++ (true,b) :: u := by
  obtain ⟨l,b,u,h,k⟩ := second.uses_edit labels 0
  exact ⟨l,b,u,h,k true⟩

/-- Find the origin of the third output and edit via that origin. -/
private theorem third_via_origin : ∃ p : Site binary (Expr.subst (fun _ => pair false false) (pair false false)) false,
    uses labels 0 (p.edit true) = [(false,7),(false,7),(true,7),(false,7)] := by
  let t := pair false false
  let σ := fun _ : Bool => t
  let j : Occurrences.Slot (false,7) (uses labels 0 (Expr.subst σ t)) :=
    .inr (.inr (.inl ⟨rfl⟩))
  have h := edit_origin (t := t) labels 0 σ false 7
    ((Occurrences.substitution labels 0 t σ (false,7)).toFun j)
  dsimp only at h
  rw [Equiv.left_inv] at h
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp true⟩

private def duplicate := pair false false
private def localOnly : Expr binary Bool := .app () fun _ => .var (.inl ⟨0, by decide +revert⟩)
private def four := Expr.subst (fun _ => duplicate) duplicate
private def run (t : Expr binary Bool) (n : Nat) :=
  (lookup labels 0 t n).map fun p => uses labels 0 (p.2.edit true)

private theorem third : run four 2 = some [(false,7),(false,7),(true,7),(false,7)] := by rfl
private theorem invalid : run four 4 = none := by rfl
private theorem hidden : run localOnly 0 = none := by rfl
private def secondSlot : Occurrences.Slot (false,7) (uses labels 0 duplicate) :=
  .inr (.inl ⟨rfl⟩)

private def edits (image : Expr binary Bool) :=
  (descendants (t := duplicate) (x := false) (b := 7) labels 0 (fun _ => image) secondSlot).map
    fun z => uses labels 0 ((chooseSlot (t := Expr.subst (fun _ => image) duplicate)
      (x := z.1.1) (b := z.1.2) labels 0 z.2).val.edit true)

private theorem erased : edits localOnly = [] := by rfl
private theorem carried : edits (.var false) = [[(false,7),(true,7)]] := by rfl
private theorem duplicated : edits duplicate =
    [[(false,7),(false,7),(true,7),(false,7)],[(false,7),(false,7),(false,7),(true,7)]] := by
  rfl

private theorem indices :
    (descendants (t := duplicate) (x := false) (b := 7) labels 0 (fun _ => duplicate)
      secondSlot).map (fun z =>
        Occurrences.ranks (fun p : Bool × Nat => uses labels p.2 duplicate) z.1
          (uses labels 0 duplicate)
          ((Occurrences.substitution labels 0 duplicate (fun _ => duplicate) z.1).toFun z.2)) =
      [(1,0),(1,1)] :=
  descendants_ranks (t := duplicate) (x := false) (b := 7) labels 0 (fun _ => duplicate) secondSlot

private theorem merged (g : Bool → Unit) :
    prefixUses labels (second.rename g) 0 (fun v k => [(v,k)]) = [((),7)] :=
  (prefixUses_rename second labels 0 g (fun v k => [(v,k)])).trans rfl

private theorem same_name : support labels 0 four = [false] := by decide

private theorem necessary_here :
    Expr.rename (fun v => decide (v = false)) four ≠ Expr.rename (fun _ => false) four :=
  necessary labels 0 four false (by simp [same_name])

private theorem exact_site (v : Bool) (p : Site binary four v)
    (h : lookup labels 0 four 2 = some ⟨v,p⟩) :
    (prefixUses labels p 0 (fun x k => [(x,k)])).length = 2 :=
  (lookup_exact labels 0 four 2 v p h).1

#eval edits duplicate

end Edits
end Examples.ScopedSites

namespace Examples.ScopedSites.Work
open SquareKit.DependentTheoryMaps Positions

private def visits {S : Signature} : {V : Type} → Expr S V → Nat
  | _, .var _ => 1
  | _, .app s xs => 1 + ((List.finRange (S.arity s)).map fun i => visits (xs i)).sum

private abbrev binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩
private def copy {V : Type} (x : V) : Nat → Expr binary V
  | 0 => .var x
  | n+1 => .app () fun _ => copy (.inr x) n

private def labels : Labels binary Unit := fun _ _ => ()
private def changed : Fin 1 ⊕ Bool → Bool := Sum.elim (fun _ => false) id

private def batch (n : Nat) : Expr binary Bool :=
  .app () fun i => copy (.inr (i.val == 0)) n

private def prepared (n : Nat) (b : Bool) :=
  prepare labels () (copy (Sum.inr (α := Fin 1) b) n)

private abbrev Child (n : Nat) (b : Bool) :=
  Prepared labels () (copy (Sum.inr (α := Fin 1) b) n)

private def patched {n : Nat} (left : Child n true) (right : Child n false)
    (σ : Bool → Expr binary Bool) : Expr binary Bool :=
  .app () fun i => if i.val = 0 then left.update changed (Expr.lift σ)
    else right.update changed (Expr.lift σ)

private theorem patch_correct {n : Nat} (left : Child n true) (right : Child n false)
    (σ : Bool → Expr binary Bool) (h : σ false = .var false) :
    patched left right σ = Expr.subst σ (batch n) := by
  have passive : ∀ x, changed x = false → Expr.lift σ x = .var x := by
    rintro (i|(_|_)) <;> simp [changed,Expr.lift,h]
  simp only [patched, batch, Expr.subst, Prepared.update_eq _ _ _ passive]
  congr 1
  funext i
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl

private def cost {n : Nat} {b : Bool} (c : Child n b) :=
  if c.vars.any changed then visits (copy (Sum.inr (α := Fin 1) b) n) else 0

private def trial (n repetitions : Nat) :=
  let l := prepared n true
  let r := prepared n false
  let full := visits (batch n)
  let build := full - 1
  (build, l.vars.length + r.vars.length,
    repetitions * full, build + repetitions * (1 + cost l + cost r))

private theorem cold : trial 3 1 = (30,2,31,46) := by decide
private theorem warm : trial 3 8 = (30,2,248,158) := by decide
#eval trial 10 8
end Examples.ScopedSites.Work
