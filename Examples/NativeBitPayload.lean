import Examples.NativeBitImages

/-! Transport payloads and requests by normalizing the right endpoint of an old equation. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed.Images
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open OpenInput (two)
variable {V W : Type} {G : Frame V} {H : Frame W} (u : Images G H)

def variableImage (v : V) (h : 2 ≤ num (G.env on v)) :
    { q : Item H // q.raw = u.raw v ∧ q.origin = u.origin (some v) } := by
  rw [origin]
  cases u.entry v with
  | root x r n y e =>
    have b := rooted x
    rw [n] at b
    change num (G.env on v) = 1 at b
    omega
  | payload p r o q e => exact ⟨q,e,rfl⟩

def representative (p : Item G) :
    { q : Item H // q.raw = Expr.subst u.raw (normal p.key.nf p.origin) ∧
      q.origin = u.origin p.origin } := by
  cases e : p.origin with
  | some v => exact u.variableImage v (origin_payload p e)
  | none =>
    have existsStep := is_step p e
    have r := rooted p.key
    cases k : p.key.nf with
    | successor w =>
      rw [k] at r
      exact ⟨Item.chosen (u.interpret w r), by
        simp only [Item.chosen, normal, DependentPairDeclarations.Terms.subst_t,
          u.interpret_raw w r], rfl⟩
    | _ => exact False.elim (by obtain ⟨_,eq⟩ := existsStep; rw [k] at eq; contradiction)

variable [DecidableEq W]

def align (x : Key H) (q : Item H) (z : PExpr W)
    (typing : Old (term H.ctx z (B x.raw)))
    (eq : Old (termEq H.ctx z q.raw (B x.raw))) : Item H :=
  let e := q.necessary x fun f => by
    have sem := prior_valid two (fun _ h => h.elim) eq _ (H.fits f)
    exact sem.2 ▸ sem.1
  { raw := z
    key := x
    origin := q.origin
    typed := typing
    law := by
      have l := convertLaw q.law (congrB H (q.key.join x e))
      rw [e] at l
      exact chain eq l
    value := fun f => by
      rw [← e]
      exact (prior_valid two (fun _ h => h.elim) eq _ (H.fits f)).2.trans (q.value f) }

def item (p : Item G) : Item H :=
  align (u.key p.key) (u.representative p).1 (Expr.subst u.raw p.raw)
    (by
      have t := u.act (.term _ _) p.typed
      simp only [Form.subst, DependentPairDeclarations.Terms.subst_B] at t
      exact t)
    (by
      rw [(u.representative p).2.1]
      have t := u.act (.termEq _ _ _) p.law
      simp only [Form.subst, DependentPairDeclarations.Terms.subst_B] at t
      exact t)

theorem item_origin (p : Item G) : (u.item p).origin = u.origin p.origin :=
  (u.representative p).2.2

def query : Query G → Query H
  | .equal x y => .equal (u.key x) (u.key y)
  | .member p x => .member (u.item p) (u.key x)
  | .same p q x => .same (u.item p) (u.item q) (u.key x)

theorem query_form (q : Query G) : (u.query q).form = q.form.subst u.raw := by
  cases q <;> simp only [query, Query.form, Form.subst, DependentPairDeclarations.Terms.subst_N,
    DependentPairDeclarations.Terms.subst_B] <;> rfl

end SquareKit.NativeBit.Reflection.Telescope.Computed.Images
