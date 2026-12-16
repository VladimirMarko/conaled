import LetterTests

/-! The terminal views jointly detect validity, even though the
root can lack a finite witness. -/

namespace Branch
open Cut Cut.Fork FreeMagma FactorModel CategoryTheory
def p := of l * of r
def q := of l' * of r'

theorem exactly_terminal (w : Stage) : Detect w p q ↔ w ≠ none := by
  rw [detect_iff]
  constructor
  · rintro ⟨f, hf, ne⟩ rfl
    exact ne (invisible f hf)
  · intro h
    refine ⟨fun z => (view w z).2, ?_, ?_⟩
    · rintro v (he|rfl) a b e
      · exact (h he).elim
      · exact congrArg Prod.snd e
    · cases w with
      | none => contradiction
      | some b => cases b <;> decide

theorem root_success : Detect none p (of r * of l) := by
  obtain ⟨f, hf, h⟩ := observed none l r (by
    intro v _ e
    exact Bool.false_ne_true (congrArg Prod.fst e))
  exact (detect_iff _ _ _).mpr ⟨f, hf, fun e => h (List.cons.inj e).1⟩

def root : World := Opposite.op ⟨none⟩
def tip (b : Bool) : World := Opposite.op ⟨some b⟩
def branch (b : Bool) : root ⟶ tip b := (homOfLE (show Later none (some b) from .inl rfl)).op

def HasCounter (w : World) :=
  Branch.Counter letters w (tree w p) (tree w q)

theorem where_counter (w : World) : HasCounter w ↔ w.unop.point ≠ none :=
  (local_iff w p q).trans (exactly_terminal _)

theorem invalid (w : World) : ¬ Holds letters w (tree w p) (tree w q) := by
  intro h
  have e := congrArg (spell (X := letters.obj w)) ((Identities.criterion _ _).mp
    ((criterion_at _ _).mp h))
  change word (tree w p) = word (tree w q) at e
  unfold tree at e
  rw [word_map, word_map] at e
  exact unequal w.unop.point (congrArg (List.map (fun x : letters.obj w => x.val)) e)

def Deny (P : World → Prop) (w : World) : Prop :=
  ∀ v : World, (w ⟶ v) → ¬ P v

theorem dense (w : World) : Deny (Deny HasCounter) w := by
  intro v _ h
  by_cases e : v.unop.point = none
  · exact h (tip false) (homOfLE (show Later v.unop.point (some false) from .inl e)).op
      ((where_counter _).mpr (by decide))
  · exact h v (𝟙 v) ((where_counter _).mpr e)

theorem gap : ¬ HasCounter root ∧ ¬ Deny HasCounter root :=
  ⟨fun h => (where_counter root).mp h rfl, dense root root (𝟙 root)⟩


open Cut Cut.Fork FreeMagma FactorModel CategoryTheory

theorem joint (s t : List Letter)
    (h : ∀ b, s.map (view (some b)) = t.map (view (some b))) : s = t := by
  induction s generalizing t with
  | nil => simpa using (h false).symm
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have pair (i) := List.cons.inj (h i)
      have head : a = b := by
        have e := (pair (!a.1)).1
        have g : a.1 = b.1 := by have eq := congrArg Prod.fst e; exact eq
        apply Prod.ext g
        have keep : some (!a.1) ≠ some a.1 := by cases a.1 <;> decide
        simpa only [view, ← g, ite_eq_right keep] using congrArg Prod.snd e
      exact congrArg₂ List.cons head (ih t fun i => (pair i).2)

theorem terminal (a b : FreeMagma Letter) (i : Bool)
    (fail : ¬ Branch.Counter letters (tip i) (tree (tip i) a) (tree (tip i) b)) :
    (word a).map (view (some i)) = (word b).map (view (some i)) := by
  by_contra ne
  obtain ⟨f, d⟩ := distinguish_lists _ _ ne
  apply fail
  rw [local_iff, detect_iff]
  refine ⟨f ∘ view (some i), ?_, by simpa only [List.map_map] using d⟩
  rintro v (hv|hv) x y e
  · contradiction
  · subst v
    exact congrArg f e

theorem internal_complete (w : World) (a b : FreeMagma Letter)
    (agree : ∀ (v : World) (_ : w ⟶ v) (D : Model letters v), D.Lists → D.Decides →
       D.eval (tree v a) = D.eval (tree v b)) :
    Holds letters w (tree w a) (tree w b) := by
  have tip_eq (i : Bool) (j : w ⟶ tip i) :
      (word a).map (view (some i)) = (word b).map (view (some i)) := by
    apply terminal
    rintro ⟨D, l, d, ne⟩
    exact ne _ (𝟙 _) (congrArg (D.send (𝟙 _)) (agree _ j D l d))
  have eq : (word a).map (view w.unop.point) = (word b).map (view w.unop.point) := by
    cases h : w.unop.point with
    | none => rw [joint _ _ (fun i => tip_eq i (homOfLE (show Later w.unop.point (some i)
        from .inl h)).op)]
    | some i => exact tip_eq i (homOfLE (show Later w.unop.point (some i) from .inr h)).op
  apply (criterion_at _ _).mpr
  apply (Identities.criterion _ _).mpr
  apply spell_injective
  change word (tree w a) = word (tree w b)
  unfold tree
  rw [word_map, word_map]
  apply List.map_injective_iff.mpr (show Function.Injective
    (fun x : letters.obj w => x.val) from Subtype.val_injective)
  rw [List.map_map, List.map_map]
  exact eq


theorem tree_onto (w : World) : Function.Surjective (tree w) := by
  intro a
  let read : letters.obj w → Letter := fun x => x.val
  refine ⟨FreeMagma.map read a, ?_⟩
  exact DFunLike.congr_fun (show (tree w).comp (FreeMagma.map read) = MulHom.id _ by
    apply FreeMagma.hom_ext
    funext x
    exact congrArg FreeMagma.of (show showAt w x.val = x from Subtype.ext x.property)) a

theorem tree_move {w v : World} (i : w ⟶ v) (a : FreeMagma Letter) :
    FreeMagma.map (letters.map i) (tree w a) = tree v a :=
  DFunLike.congr_fun (show (FreeMagma.map (letters.map i)).comp (tree w) = tree v by
    apply FreeMagma.hom_ext
    funext x
    exact congrArg FreeMagma.of (move i x)) a

theorem complete (w : World) (p q : FreeMagma (letters.obj w))
    (agree : ∀ (v : World) (i : w ⟶ v) (D : Model letters v), D.Lists → D.Decides →
       D.eval (FreeMagma.map (letters.map i) p) = D.eval (FreeMagma.map (letters.map i) q)) :
    Holds letters w p q := by
  obtain ⟨a, rfl⟩ := tree_onto w p
  obtain ⟨b, rfl⟩ := tree_onto w q
  apply internal_complete
  simpa only [tree_move] using agree


end Branch
