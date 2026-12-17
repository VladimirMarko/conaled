import Applications.Matroid.FreeBand
import Applications.Matroid.GrassmannPlucker

/-! # Homogeneous Plücker coordinates over bands

All ordered tuples are generators. The cone includes the zero solution. Only
after restricting to nonzero points over idylls do we take scalar classes.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand
open Coefficients Coefficients.Band
universe u v w
variable {E : Type u} {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type w} [CommMonoidWithZero C] [NullRelation C] [Band C] {r n : ℕ}

/-- Same ordered factors and starting exponent as PluckerCoordinates.relationTerms. -/
def terms (q : (Fin (n+1) → E) → B) (x : Fin (n+2) → E) (y : Fin n → E)
    (i : Fin (n+2)) : B :=
  negative 1 ^ (i.val+1) * q (x ∘ i.succAbove) * q (Fin.cons (x i) y)

def Strong : {r : ℕ} → ((Fin r → E) → B) → Prop
  | 0, _ => True
  | _+1, q => ∀ x y, NullFamily (terms q x y)

/-- The equations on a point, independent of their presentation by formal sums. -/
structure Point (B : Type v) [CommMonoidWithZero B] [NullRelation B] [Band B]
    (E : Type u) (r : ℕ) where
  val : (Fin r → E) → B
  repeated : ∀ x i j, i ≠ j → x i = x j → val x = 0
  swap : ∀ x i j, i ≠ j → val (x ∘ Equiv.swap i j) = negative (val x)
  strong : Strong val

@[ext] theorem Point.ext {p q : Point B E r} (h : ∀ x, p.val x = q.val x) : p = q := by
  cases p; cases q
  congr 1
  exact funext h

/-- Relations of degree two, with no indexing pairs at rank zero. -/
def quadratic : {r : ℕ} → ((Fin r → E) → B) → Multiset B → Prop
  | 0, _, _ => False
  | _+1, q, s => ∃ x y, s = Finset.univ.val.map (terms q x y)

variable (E r) in
def relations (s : Multiset (FreeBand.Carrier (Fin r → E))) : Prop :=
  let g := FreeBand.generator (Fin r → E)
  (∃ x i j, i ≠ j ∧ x i = x j ∧ s = g x ::ₘ 0) ∨
  (∃ x i j, i ≠ j ∧ s = g x ::ₘ g (x ∘ Equiv.swap i j) ::ₘ 0) ∨
  quadratic g s

abbrev Algebra (E : Type u) (r : ℕ) := FreeBand.Presented (relations E r)
def coordinate (x : Fin r → E) : Algebra E r :=
  (NullIdeal.generated (relations E r)).quotientMap (FreeBand.generator _ x)

theorem terms_map (f : Hom B C) (q : (Fin (n+1) → E) → B) (x : Fin (n+2) → E)
    (y : Fin n → E) : f ∘ terms q x y = terms (f ∘ q) x y := by
  have hp (a : B) (k : ℕ) : f (a^k) = f a ^ k := map_pow f.toMonoidWithZeroHom a k
  funext i
  simp only [Function.comp_apply, terms, Hom.map_mul, hp, Hom.map_bandNegative, Hom.map_one]

private theorem quadratic_iff (q : (Fin r → E) → B) :
    (∀ s, quadratic (FreeBand.generator (Fin r → E)) s →
      IsNull (s.map (FreeBand.evaluate q))) ↔ Strong q := by
  cases r with
  | zero => simp [quadratic, Strong]
  | succ n =>
    have h : FreeBand.evaluate q ∘ FreeBand.generator (Fin (n+1) → E) = q :=
      funext (FreeBand.evaluate_generator q)
    constructor
    · intro hq x y
      simpa only [Multiset.map_map, terms_map, h, NullFamily] using hq _ ⟨x,y,rfl⟩
    · rintro hq s ⟨x,y,rfl⟩
      rw [Multiset.map_map, terms_map, h]
      exact hq x y

private theorem satisfies_iff (q : (Fin r → E) → B) :
    FreeBand.Satisfies (relations E r) q ↔
      (∀ x i j, i ≠ j → x i = x j → q x = 0) ∧
      (∀ x i j, i ≠ j → q (x ∘ Equiv.swap i j) = negative (q x)) ∧ Strong q := by
  rw [← quadratic_iff]
  constructor
  · intro h
    refine ⟨fun x i j hij he => ?_, fun x i j hij => ?_, fun s hs => h s (.inr (.inr hs))⟩
    · simpa only [Multiset.map_cons, Multiset.map_zero, FreeBand.evaluate_generator,
        null_singleton_iff] using h _ (.inl ⟨x,i,j,hij,he,rfl⟩)
    · apply eq_negative
      simpa only [Multiset.map_cons, Multiset.map_zero, FreeBand.evaluate_generator] using
        h _ (.inr (.inl ⟨x,i,j,hij,rfl⟩))
  · rintro ⟨hr,hs,hq⟩ s (⟨x,i,j,hij,he,rfl⟩ | ⟨x,i,j,hij,rfl⟩ | h)
    · simp only [Multiset.map_cons, Multiset.map_zero, FreeBand.evaluate_generator,
        null_singleton_iff, hr x i j hij he]
    · simp only [Multiset.map_cons, Multiset.map_zero, FreeBand.evaluate_generator,
        hs x i j hij, null_pair]
    · exact hq s h

def homEquiv (E : Type u) (r : ℕ) : Hom (Algebra E r) B ≃ Point B E r :=
  (FreeBand.presentedHomEquiv (relations E r)).trans
    { toFun := fun q =>
        let h := (satisfies_iff q.val).mp q.property
        ⟨q.val, h.1, h.2.1, h.2.2⟩
      invFun := fun p => ⟨p.val, (satisfies_iff _).mpr ⟨p.repeated, p.swap, p.strong⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem homEquiv_apply (f : Hom (Algebra E r) B) (x : Fin r → E) :
    (homEquiv E r f).val x = f (coordinate x) := rfl

@[simp] theorem homEquiv_symm_coordinate (q : Point B E r) (x : Fin r → E) :
    (homEquiv E r).symm q (coordinate x) = q.val x :=
  congrArg (fun p : Point B E r => p.val x) ((homEquiv E r).apply_symm_apply q)

@[ext] theorem hom_ext {f g : Hom (Algebra E r) B}
    (h : ∀ x, f (coordinate x) = g (coordinate x)) : f = g :=
  (homEquiv E r).injective (Point.ext h)

def Point.map (f : Hom B C) (q : Point B E r) : Point C E r where
  val := f ∘ q.val
  repeated x i j h e := by simp only [Function.comp_apply, q.repeated x i j h e, f.map_zero]
  swap x i j h := by simp only [Function.comp_apply, q.swap x i j h, f.map_bandNegative]
  strong := by
    cases r with
    | zero => trivial
    | succ n =>
      intro x y
      rw [← terms_map]
      exact f.map_family (q.strong x y)

theorem homEquiv_natural (f : Hom (Algebra E r) B) (g : Hom B C) :
    homEquiv E r (g.comp f) = (homEquiv E r f).map g := rfl

variable {D : Type*}

/-- Pullback permits collisions, which may send a point to the vertex. -/
def Point.pull (a : D → E) (q : Point B E r) : Point B D r where
  val x := q.val (a ∘ x)
  repeated x i j h e := q.repeated _ i j h (congrArg a e)
  swap x i j h := q.swap (a ∘ x) i j h
  strong := by
    cases r with
    | zero => trivial
    | succ n =>
      intro x y
      refine (congrArg NullFamily ?_).mpr (q.strong (a ∘ x) (a ∘ y))
      funext i
      simp only [terms, Fin.comp_cons, Function.comp_assoc, Function.comp_apply]

def relabel (a : D → E) (r : ℕ) : Hom (Algebra D r) (Algebra E r) :=
  (homEquiv D r).symm ((homEquiv E r (Hom.id _)).pull a)

@[simp] theorem relabel_coordinate (a : D → E) (x : Fin r → D) :
    relabel a r (coordinate x) = coordinate (a ∘ x) := by
  rw [relabel, homEquiv_symm_coordinate]
  rfl

theorem homEquiv_relabel (a : D → E) (f : Hom (Algebra E r) B) :
    homEquiv D r (f.comp (relabel a r)) = (homEquiv E r f).pull a := by
  ext x
  rw [homEquiv_apply, Hom.comp_apply, relabel_coordinate]
  rfl

/-- Homogeneity extends to arbitrary scalars, including zero divisors. -/
def Point.scale (b : B) (q : Point B E r) : Point B E r where
  val x := b * q.val x
  repeated x i j h e := by rw [q.repeated x i j h e, mul_zero]
  swap x i j h := by rw [q.swap x i j h, negative_eq_mul (b * q.val x), negative_eq_mul (q.val x), mul_assoc]
  strong := by
    cases r with
    | zero => trivial
    | succ n =>
      intro x y
      have h := Band.scale (b*b) (q.strong x y)
      unfold NullFamily at *
      rw [Multiset.map_map] at h
      refine (congrArg (fun f => IsNull (Finset.univ.val.map f)) ?_).mpr h
      funext i
      simp only [Function.comp_apply, terms]
      ac_rfl

def vertex (B : Type v) [CommMonoidWithZero B] [NullRelation B] [Band B]
    (E : Type u) (r : ℕ) : Point B E r where
  val _ := 0
  repeated _ _ _ _ _ := rfl
  swap _ _ _ _ := negative_zero.symm
  strong := by
    cases r with
    | zero => trivial
    | succ n =>
      intro x y
      have h : terms (fun _ => (0 : B)) x y = fun _ => 0 := by funext i; simp [terms]
      rw [h]
      exact nullFamily_zero

def Point.Nonzero (q : Point B E r) : Prop := ∃ x, q.val x ≠ 0

theorem Point.map_nonzero_iff (f : Hom B C) (q : Point B E r) :
    (q.map f).Nonzero ↔ ∃ x, f (q.val x) ≠ 0 := Iff.rfl

theorem Point.eq_vertex_of_overrank [Fintype E] (q : Point B E r)
    (h : Fintype.card E < r) : q = vertex B E r := by
  ext x
  change q.val x = 0
  by_contra hn
  have hi : Function.Injective x := fun i j he =>
    Classical.byContradiction fun hij => hn (q.repeated x i j hij he)
  exact h.not_ge (by simpa using Fintype.card_le_of_injective x hi)

def rankZeroEquiv : Point B E 0 ≃ B where
  toFun q := q.val Fin.elim0
  invFun b := ⟨fun _ => b, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, trivial⟩
  left_inv q := Point.ext fun x => congrArg q.val (Subsingleton.elim _ x)
  right_inv _ := rfl

instance [Subsingleton B] : Subsingleton (Point B E r) :=
  ⟨fun _ _ => Point.ext fun _ => Subsingleton.elim _ _⟩

/-- Preservation on all cones is equivalent to reflecting zero already in rank zero. -/
theorem preserves_nonzero_iff (f : Hom B C) :
    (∀ (r : ℕ) (q : Point B E r), q.Nonzero → (q.map f).Nonzero) ↔
      ∀ b, f b = 0 → b = 0 := by
  constructor
  · intro h b hb
    by_contra hn
    obtain ⟨x,hx⟩ := h 0 (rankZeroEquiv.symm b) ⟨Fin.elim0, hn⟩
    exact hx hb
  · rintro h r q ⟨x,hx⟩
    exact ⟨x, fun e => hx (h _ e)⟩

section Idyll
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

private theorem sign_eq : negative (1 : F) = Tract.epsilon :=
  Tract.eq_epsilon (Band.null_pair 1)

theorem strong_iff (p : PluckerCoordinates F E r) :
    Strong p.toFun ↔ p.Strong := by
  cases r with
  | zero => exact Iff.rfl
  | succ n =>
    have h (x : Fin (n+2) → E) (y : Fin n → E) :
        terms p.toFun x y = p.relationTerms x y := by
      funext i
      rw [terms, sign_eq, PluckerCoordinates.relationTerms]
    simp only [Strong, PluckerCoordinates.Strong, h]

/-- Install tractOfBand locally when only an idyll instance is available. -/
def strongEquiv :
    {q : Point F E r // q.Nonzero} ≃ {p : PluckerCoordinates F E r // p.Strong} where
  toFun q :=
    let p : PluckerCoordinates F E r :=
      ⟨q.val.val, q.property, q.val.repeated, fun x i j h => by
        rw [q.val.swap x i j h, negative_eq_mul, sign_eq, mul_comm]⟩
    ⟨p, (strong_iff p).mp q.val.strong⟩
  invFun p := ⟨⟨p.val.toFun, p.val.repeated, fun x i j h => by
      rw [p.val.swap x i j h, negative_eq_mul, sign_eq, mul_comm],
    (strong_iff p.val).mpr p.property⟩, p.val.nonzero⟩
  left_inv _ := rfl
  right_inv _ := rfl

def project (q : {q : Point F E r // q.Nonzero}) : StrongCoefficientMatroid F E r :=
  StrongCoefficientMatroid.mk (strongEquiv q).val (strongEquiv q).property

theorem project_surjective : Function.Surjective (project (F := F) (E := E) (r := r)) := by
  intro m
  refine Quotient.inductionOn m ?_
  intro p
  exact ⟨strongEquiv.symm p, rfl⟩

theorem project_eq_iff (p q : {q : Point F E r // q.Nonzero}) :
    project p = project q ↔ ∃ u : Fˣ, p.val = q.val.scale (u : F) := by
  rw [project, project, StrongCoefficientMatroid.mk_eq_mk]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u, Point.ext fun x => congrArg (fun a : PluckerCoordinates F E r => a x) h⟩
  · rintro ⟨u,h⟩
    exact ⟨u, PluckerCoordinates.ext fun x => congrArg (fun a : Point F E r => a.val x) h⟩

theorem project_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]
    (f : Hom F G) (p : {q : Point F E r // q.Nonzero}) :
    StrongCoefficientMatroid.map f (project p) =
      project ⟨p.val.map f, (preserves_nonzero_iff f).mpr
        (fun b => (f.map_eq_zero_iff b).mp) r p.val p.property⟩ := rfl

theorem project_relabel (a : E ≃ D) (p : {q : Point F E r // q.Nonzero}) :
    StrongCoefficientMatroid.relabel a (project p) =
      project ⟨p.val.pull a.symm, by
        obtain ⟨x,hx⟩ := p.property
        refine ⟨a ∘ x, ?_⟩
        change p.val.val (a.symm ∘ (a ∘ x)) ≠ 0
        simpa only [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp] using hx⟩ := rfl

end Idyll
end Applications.Matroid.PluckerBand
