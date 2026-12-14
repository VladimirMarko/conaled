import Examples.NativeBitPayload

/-! Extend the substitution one source image at a time and lift it through a changing fiber. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
variable {V W : Type} {G : Frame V} {H : Frame W}

def Entry.older (b : Binder G) {i : V} {z : PExpr W} :
    Entry G H i z → Entry b.push H (.inr i) z
  | .root x r n y e => .root (x.map b.older)
      (by change Expr.rename Sum.inr x.raw = _; rw [r]; rfl)
      (by change renameWord Sum.inr x.nf = _; rw [n]; rfl) y e
  | .payload p r o q e => .payload (p.map b.older)
      (by change Expr.rename Sum.inr p.raw = _; rw [r]; rfl)
      (by change p.origin.map Sum.inr = _; rw [o]; rfl) q e

namespace Images

def start (H : Frame W) : Images empty H where
  raw := Empty.elim
  typed := ⟨H.wf, fun v => v.elim⟩
  entry v := v.elim

variable (u : Images G H)

def addRoot (y : Key H) : Images (root G).push H where
  raw := Sum.elim (fun _ => y.raw) u.raw
  typed := TypedSubstitution.extendSource u.typed N y.raw
    (by rw [DependentPairDeclarations.Terms.subst_N]; exact y.typed)
  entry
    | .inl i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact .root (Key.fresh G) rfl rfl y rfl
    | .inr i => (u.entry i).older _

def add (x : Key G) (q : Item H) (e : q.key.nf = (u.key x).nf) :
    Images x.fiber.push H where
  raw := Sum.elim (fun _ => q.raw) u.raw
  typed := TypedSubstitution.extendSource u.typed (B x.raw) q.raw
    (by
      rw [DependentPairDeclarations.Terms.subst_B]
      exact convertTerm q.typed (congrB H (q.key.join (u.key x) e)))
  entry
    | .inl i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact .payload (Item.fresh x) rfl rfl q rfl
    | .inr i => (u.entry i).older _

def attempt [DecidableEq W] (x : Key G) (q : Item H) : Option (Images x.fiber.push H) :=
  if h : Query.matchWord q.key.nf (u.key x).nf then
    some (u.add x q ((Query.match_iff _ _).mp h))
  else none

theorem attempt_iff [DecidableEq W] (x : Key G) (q : Item H) :
    (u.attempt x q).isSome = true ↔ Nonempty (After (Query.member q (u.key x)).claim) := by
  rw [← Query.exact_check]
  unfold attempt
  split <;> simp_all only [Query.check, Option.isSome_some, Option.isSome_none,
    Bool.false_eq_true, iff_self]

def weaken (b : Binder H) : Images G b.push where
  raw i := Expr.rename Sum.inr (u.raw i)
  typed := by
    refine ⟨b.push.wf, fun i => ?_⟩
    have h := b.older.act (.term _ _) (u.typed.component i)
    simp only [Form.rename, Expr.rename_subst] at h
    exact h
  entry i := by
    cases u.entry i with
    | root x r n y e =>
      exact .root x r n (y.map b.older) (congrArg (Expr.rename Sum.inr) e)
    | payload p r o q e =>
      exact .payload p r o (q.map b.older) (congrArg (Expr.rename Sum.inr) e)

def lift (x : Key G) : Images x.fiber.push (u.key x).fiber.push where
  raw := Expr.lift u.raw
  typed := by
    have ty : Old (type H.ctx (Expr.subst u.raw (B x.raw))) := by
      rw [DependentPairDeclarations.Terms.subst_B]
      exact (u.key x).fiber.formed
    have h := TypedSubstitution.lift (TypedSubstitution.fullProjectionStructural false) u.typed _ ty
    rw [DependentPairDeclarations.Terms.subst_B] at h
    exact h
  entry
    | .inl i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact .payload (Item.fresh x) rfl rfl (Item.fresh (u.key x)) rfl
    | .inr i => ((u.weaken (u.key x).fiber).entry i).older _

end Images
end SquareKit.NativeBit.Reflection.Telescope.Computed
