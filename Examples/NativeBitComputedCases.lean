import Examples.NativeBitCompose

/-! Examples of reflection, collision, scope extension and composition on actual requests. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed.Trial
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics

abbrev rootFrame := (root empty).push
def x : Key rootFrame := Key.fresh empty
abbrev sourceFrame := x.fiber.push
abbrev targetFrame := x.step.fiber.push

def a : Item sourceFrame := Item.fresh x
def b : Item targetFrame := Item.fresh x.step

/-- x ↦ fst (s y, b) and a ↦ t y. The normal key comparison reduces
to reflexivity. The builder inserts the conversion on the actual terms. -/
def first : Images sourceFrame targetFrame :=
  ((Images.start targetFrame).addRoot b.project).add x
    (Item.chosen (x.map x.step.fiber.older)) rfl

/-- y ↦ d z and b ↦ t (d z). This identifies b with t y. -/
def second : Images targetFrame rootFrame :=
  ((Images.start rootFrame).addRoot x.double).add x.step (Item.chosen x.double) rfl

example : first.verify = true := by decide +kernel
example : second.verify = false := by decide +kernel
example : (first.comp second).verify = true := by decide +kernel

def beta : Query sourceFrame := .same a.unpack a a.project
example : (first.query beta).form = beta.form.subst first.raw := first.query_form _
example : (first.query beta).check = true := by decide +kernel

def collision : Images (root rootFrame).push rootFrame :=
  ((Images.start rootFrame).addRoot x.double).addRoot x.double.step
example : collision.verify = false := by decide +kernel

def stepped : Images rootFrame rootFrame := (Images.start rootFrame).addRoot x.step
example : stepped.verify = true := by decide +kernel

theorem escapes :
    ¬ ∃ f, (prior OpenInput.two).eval (rootFrame.env on) (stepped.raw (.inl 0)) =
      rootFrame.env f (.inl 0) := by
  rintro ⟨f,h⟩
  have e := congrArg num h
  change 3 = (f (.inl 0)).toNat at e
  cases hb : f (.inl 0) <;> rw [hb] at e <;> contradiction

def overlap := Query.equal ((x.map (root rootFrame).older).step) (Key.fresh rootFrame)
example : overlap.check = false := by decide +kernel
example : (collision.query overlap).check = true := by decide +kernel

def shared := ((Images.start rootFrame).addRoot x.step).addRoot x.double
example : shared.verify = true := by decide +kernel

def named := Query.same b (Item.chosen (x.map x.step.fiber.older)) b.project
example : named.check = false := by decide +kernel
example : (second.query named).check = true := by decide +kernel

/-- Distinct variables with identical fiber indices can also collide
without either image being a declaration. -/
def twins := first.identity.add a.key a rfl
def other := Item.fresh a.key
def distinct := Query.same other (a.map a.key.fiber.older) other.key
example : distinct.check = false := by decide +kernel
example : (twins.query distinct).check = true := by decide +kernel
example : twins.verify = false := by decide +kernel

def bad := ((Images.start rootFrame).addRoot x.step).attempt x (Item.chosen x.double)
example : bad.isNone = true := by decide +kernel

def changed := second.lift b.project
def fresh := Item.fresh b.project
def compareNew := Query.same fresh (b.map b.project.fiber.older) fresh.key
example : compareNew.check = false := by decide +kernel
example : (changed.query compareNew).check = false := by decide +kernel

/-- Close the lifted slot with the same declaration as its rival. -/
def closeSlot :=
  ((Images.start rootFrame).addRoot x).add (second.key b.project) (Item.chosen x.double) rfl

theorem after_close : ((changed.comp closeSlot).query compareNew).check = true := by
  decide +kernel

def liftedProof : Old (closeSlot.query (changed.query compareNew)).claim :=
  (closeSlot.query (changed.query compareNew)).certify
    ((changed.answers closeSlot compareNew).trans after_close)

def ask := Query.member a a.key.step
example : ask.check = false := by decide +kernel
example : ((first.comp second).query ask).check = false := by decide +kernel

theorem composed :
    (second.query (first.query beta)).form = ((first.comp second).query beta).form :=
  first.forms second beta

example : (second.query (first.query beta)).check = ((first.comp second).query beta).check :=
  first.answers second beta

def sectionValue := t (x.map x.step.fiber.older).raw
def packet := Projection.pair N familyB b.project.raw sectionValue
def expected : Form projectionSignature (More (More Empty)) :=
  .termEq (Projection.snd N familyB packet) sectionValue (B (Projection.fst N familyB packet))

theorem literal : (first.query beta).form = expected := by
  rw [Images.query_form]
  change Form.subst first.raw (.termEq (Projection.snd N familyB a.pair) a.raw
    (B (Projection.fst N familyB a.pair))) = expected
  simp only [Form.subst, Projection.subst_snd, Projection.subst_fst, Item.pair,
    Projection.subst_pair, familyB,
    DependentPairDeclarations.Terms.subst_N, DependentPairDeclarations.Terms.subst_B]
  rfl

def proof : Old ⟨_, targetFrame.ctx, expected⟩ := by
  rw [← literal]
  exact (first.query beta).certify (by decide +kernel)

theorem stable_first : first.Stable := first.verify_iff.mp (by decide +kernel)
theorem unstable : ¬ second.Stable := mt second.verify_iff.mpr (by decide +kernel)
theorem stable_composite : (first.comp second).Stable :=
  (first.comp second).verify_iff.mp (by decide +kernel)

theorem preserved (q : Query sourceFrame) (h : q.check = false) :
    (second.query (first.query q)).check = false := by
  rw [first.answers second]
  exact ((first.comp second).verify_rejection.mp (by decide +kernel)) q h

theorem still_different : ¬ Nonempty (After (changed.query compareNew).claim) := by
  rw [← Query.exact_check]
  decide +kernel

theorem malformed : ¬ Nonempty (After
    (Query.member (Item.chosen x.double) (stepped.key x)).claim) :=
  mt (stepped.attempt_iff x _).mpr (by decide +kernel)

example : (first.identity.query beta).form = beta.form := by
  rw [Images.query_form]
  exact Form.subst_identity _

/-- On two root names the same merge is available through both interfaces. -/
def merge := (root rootFrame).merge (.inl 0) x.typed (fun _ => rfl)
def together := ((Images.start rootFrame).addRoot x).addRoot x

theorem agrees : together.verify = true ↔ Query.Separates merge := by
  rw [Images.verify_iff]
  apply together.name_case merge
  funext i
  rcases i with i | i | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · exact i.elim

example : ¬ Query.Separates merge := mt agrees.mpr (by decide +kernel)

end SquareKit.NativeBit.Reflection.Telescope.Computed.Trial
