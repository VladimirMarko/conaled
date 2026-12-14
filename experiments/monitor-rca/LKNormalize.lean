import LKCover

/-! Pull set parameters back along the quotient. A bounded instance of the deep
comprehension scheme supplies the required saturated sets. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Deduction
open scoped FirstOrder
open Sentences (Form)

namespace Cover
variable {m n : ℕ} {s u : Raw} (c : Cover s u)

lemma project (e : Fin n → s.Dom) (a : s.Dom) :
    c.π ∘ (a :> e) = c.π a :> (c.π ∘ e) := by
  funext i
  cases i using Fin.cases <;> rfl

lemma pred {k : ℕ} (r : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ Empty n)
    (e : Fin n → s.Dom) :
    FirstOrder.Tarski.Structure.rel r (Semiterm.val (c.π ∘ e) Empty.elim ∘ v) ↔
      FirstOrder.Tarski.Structure.rel r (Semiterm.val e Empty.elim ∘ v) := by
  have eq : Semiterm.val (c.π ∘ e) Empty.elim ∘ v =
      c.π ∘ (Semiterm.val e Empty.elim ∘ v) := funext fun i => c.term (v i) e
  rw [eq, c.rel]

lemma arith {p : Form m n} (h : IsArith p) (E : Fin m → Set u.Dom) (e : Fin n → s.Dom) :
    At u E (c.π ∘ e) p ↔ At s (fun i => c.π ⁻¹' E i) e p := by
  induction h with
  | rel r v => exact c.pred r v e
  | nrel r v => exact not_congr (c.pred r v e)
  | bvar | nbvar => simp [At, c.term]
  | fvar | nfvar => rename_i _ i _; exact nomatch i
  | verum | falsum => rfl
  | and _ _ _ _ ih jh => exact and_congr (ih e) (jh e)
  | or _ _ _ _ ih jh => exact or_congr (ih e) (jh e)
  | all₁ p _ ih =>
    change (∀ y, At u E (y :> (c.π ∘ e)) p) ↔ ∀ x, At s _ (x :> e) p
    rw [c.onto.forall]
    exact forall_congr' fun x => by rw [←c.project, ih]
  | exs₁ p _ ih =>
    change (∃ y, At u E (y :> (c.π ∘ e)) p) ↔ ∃ x, At s _ (x :> e) p
    rw [c.onto.exists]
    exact exists_congr fun x => by rw [←c.project, ih]

variable {B : Model.{0}} (d : Cover s B.toStruc)

lemma eq_iff (x y : s.Dom) :
    FirstOrder.Tarski.Structure.rel (L := ℒₒᵣ) (M := s.Dom) Language.ORing.Rel.eq ![x, y] ↔
      d.π x = d.π y := by
  rw [← d.rel]
  change FirstOrder.Tarski.Structure.rel (L := ℒₒᵣ) (M := B.N) Language.ORing.Rel.eq (d.π ∘ ![x, y]) ↔ _
  exact Iff.rfl

lemma room (x y : s.Dom) (e : d.π y = d.π x) :
    At s ![] ![y, x] (ltFormula #0 (succTerm #1)) := by
  have b : B.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := d.basic
  let t : Form 0 2 := ltFormula #0 (succTerm #1)
  have m : IsArith t := .rel _ _
  have z := (d.arith m ![] ![y, x])
  rw [Subsingleton.elim (fun i : Fin 0 => d.π ⁻¹' (![ ] : Fin 0 → Set B.toStruc.Dom) i) ![]] at z
  apply z.mp
  change t.Eval B.sets Empty.elim Empty.elim ![] (d.π ∘ ![y, x])
  simp [t, ltFormula, succTerm]
  let a : B.N := d.π y
  let b : B.N := d.π x
  change a < b + 1
  rw [show a = b from e]
  exact lt_add_one _

/-- The raw structure need not interpret equality as identity. The quotient
supplies the bound on y and the raw scheme supplies the set. -/
lemma saturation (h : s ⊧* rca₀) (X : Set s.Dom) (hx : X ∈ s.sets) :
    d.π ⁻¹' (d.π '' X) ∈ s.sets := by
  have w : ∀ i, (![X] : Fin 1 → Set s.Dom) i ∈ s.sets := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hx
  obtain ⟨Y, hY, k⟩ := delta_out h (FormulaClass.mem_of_isBounded bounded_sat)
    (FormulaClass.mem_of_isBounded bounded_sat) ![X] w ![] (fun _ => Iff.rfl)
  suffices Y = d.π ⁻¹' (d.π '' X) from this ▸ hY
  ext x
  rw [k]
  have ax (y : s.Dom) : At s ![X] ![y, x] (eqFormula #0 #1) ↔ d.π y = d.π x := by
    simp [At, eqFormula]
    exact d.eq_iff y x
  simp [At, saturate, eqFormula]
  exact ⟨fun ⟨y, _, e, a⟩ => ⟨y, a, (ax y).mp e⟩,
    fun ⟨y, a, e⟩ => ⟨y, d.room x y e, (ax y).mpr e, a⟩⟩

lemma preimage (h : s ⊧* rca₀) {Y : Set B.toStruc.Dom} (hy : Y ∈ B.toStruc.sets) :
    d.π ⁻¹' Y ∈ s.sets := by
  rw [d.image] at hy
  obtain ⟨X, hx, rfl⟩ := hy
  exact d.saturation h X hx

include c in
lemma tuples (e : Fin n → u.Dom) : ∃ v, c.π ∘ v = e := by
  choose v hv using fun i => c.onto (e i)
  exact ⟨v, funext hv⟩

end Cover

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Deduction
open scoped FirstOrder
open Sentences (Form)
namespace Cover
variable {m n : ℕ} {s : Raw} {B : Model.{0}} (d : Cover s B.toStruc)
include d

lemma induction (h : s ⊧* rca₀) {p : Form m (n+1)} (hp : (𝚺⁰ 1).Mem p) :
    B.Models (closure m n (indBody p)) := by
  refine (Model.models_closure _).mpr ?_
  intro E hE e
  obtain ⟨v, hv⟩ := d.tuples e
  have a := close_out (p := indBody p)
    (Semantics.modelsSet_iff.mp h (.inl (.inr ⟨m, n, p, hp, rfl⟩)))
    (fun i => d.π ⁻¹' E i) (fun i => d.preimage h (hE i)) v
  have eq := (d.arith (induction_arith (IsArithHier.isArith hp)) E v).mpr a
  rw [hv] at eq
  exact eq

lemma comprehension (h : s ⊧* rca₀) {p q : Form m (n+1)}
    (hp : (𝚺⁰ 1).Mem p) (hq : (𝚷⁰ 1).Mem q) :
    B.Models (closure m n (deltaBody p q)) := by
  refine (Model.models_closure _).mpr ?_
  intro E hE e
  rw [eval_deltaBody]
  intro he
  obtain ⟨v, hv⟩ := d.tuples e
  have eq {r : Form m (n+1)} (a : IsArith r) (x : s.Dom) :
      At B.toStruc E (d.π x :> e) r ↔ At s (fun i => d.π ⁻¹' E i) (x :> v) r := by
    have z := d.arith a E (x :> v)
    rw [project, hv] at z
    exact z
  have l := eq (IsArithHier.isArith hp)
  have r := eq (IsArithHier.isArith hq)
  obtain ⟨X, hX, a⟩ := delta_out h hp hq (fun i => d.π ⁻¹' E i)
    (fun i => d.preimage h (hE i)) v
    (fun x => (l x).symm.trans ((he (d.π x)).trans (r x)))
  refine ⟨d.π '' X, ?_, ?_⟩
  · change d.π '' X ∈ B.toStruc.sets
    rw [d.image]
    exact ⟨X, hX, rfl⟩
  · intro z
    change (∃ x ∈ X, d.π x = z) ↔ At B.toStruc E (z :> e) p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (l x).mpr ((a x).mp hx)
    · obtain ⟨x, rfl⟩ := d.onto z
      exact fun hz => ⟨x, (a x).mpr ((l x).mp hz), rfl⟩

theorem normal (h : s ⊧* rca₀) : B.toStruc ⊧* rca₀ := by
  rw [Semantics.modelsSet_iff]
  rintro σ ((a | ⟨m, n, p, hp, rfl⟩) | ⟨m, n, p, q, hp, hq, rfl⟩)
  · exact Semantics.modelsSet_iff.mp ((Model.models_toSecondOrder B _).mpr d.basic) a
  · exact d.induction h hp
  · exact d.comprehension h hp hq

theorem rca (h : s ⊧* rca₀) : RCA₀ B := RCA₀.of_models_rca₀ B (d.normal h)

end Cover

end ReverseMath.Monitor.Restricted
