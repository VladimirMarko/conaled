import SquareKit.FirstOrder

/-! Compare two ordinary primitive interpretations through the existing
relational compiler. The representation of a product in its left projection
can be converted to and from the corresponding ordinary product value. -/
namespace FirstOrderRelations
open FirstOrderCompiler Relational

variable (R : RelRep)

def pack : (a : Ty) → Val R.R a → (encoding R a).R
  | .unit, _ => ()
  | .base, x => x
  | .prod a b, (x, y) => (pack a x, pack b y)

def unpack : (a : Ty) → (encoding R a).R → Val R.R a
  | .unit, _ => ()
  | .base, x => x
  | .prod a b, (x, y) => (unpack a x, unpack b y)

theorem unpack_pack (a : Ty) (x : Val R.R a) :
    unpack R a (pack R a x) = x := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih x.1) (jh x.2)

theorem pack_unpack (a : Ty) (x : (encoding R a).R) :
    pack R a (unpack R a x) = x := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih x.1) (jh x.2)

def Related (a : Ty) (x : Val R.R a) (y : Val R.S a) :=
  (encoding R a).Rel (pack R a x) y

variable {P : Ty → Ty → Type}
  (left : {a b : Ty} → P a b → Val R.R a → Val R.R b)
  (right : {a b : Ty} → P a b → Val R.S a → Val R.S b)

def Compatible : Prop :=
  ∀ {a b} (p : P a b) {x y}, Related R a x y → Related R b (left p x) (right p y)


def paired (h : Compatible R left right) : Primitives R P right where
  impl {a b} p x := pack R b (left p (unpack R a x))
  correct {a b} p {x y} hxy := by
    apply h p
    unfold Related
    rwa [pack_unpack]

def implementation (h : Compatible R left right) :
    Sound R.R (target R (paired R left right h)) left where
  denote {a b} f x := unpack R b (f.impl (pack R a x))
  ident x := unpack_pack R _ x
  comp {a b c} g f x := by
    change unpack R c (g.impl (f.impl (pack R a x))) =
      unpack R c (g.impl (pack R b (unpack R b (f.impl (pack R a x)))))
    erw [pack_unpack]
  terminal _ := rfl
  fst x := unpack_pack R _ x.1
  snd x := unpack_pack R _ x.2
  pair _ _ _ := rfl
  primitive {a b} p x := by
    change unpack R b (pack R b (left p (unpack R a (pack R a x)))) = _
    rw [unpack_pack, unpack_pack]

theorem eval_related {Γ : Ctx} {a : Ty} (h : Compatible R left right)
    (t : Term P Γ a) {x y} (hxy : Related R (context Γ) x y) :
    Related R a (eval left t x) (eval right t y) := by
  have l := FirstOrderCompiler.compile_sound _ (implementation R left right h) t x
  rw [← l]
  unfold Related
  change (encoding R a).Rel (pack R a (unpack R a _)) _
  erw [pack_unpack]
  exact compile_preserves R (paired R left right h) t hxy

end FirstOrderRelations
