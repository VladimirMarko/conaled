import Examples.MatchingPairs
import Examples.OrderedRecognition
import Applications.Incremental.Reach.Distinctions
import Applications.Incremental.Coordinates

/-! Finite-word and graph clients, a change of command semantics and a
two-state machine attaining the worst-case distinguishing length. -/
namespace Examples.Coordinates
open Incremental Incremental.Coordinates LanguageDerivatives
variable {A S : Type} {n : Nat}

def recognizes (m : Machine A S) (s : S) (x : Fin n → A) := m.run s (List.ofFn x)

theorem word_answers_iff (m : Machine A S) (s : S) (x y : Fin n → A) :
    Future.answers write (recognizes m s) x = Future.answers write (recognizes m s) y ↔
    ∀ i (c : Fin n → A),
      m.run s ((List.ofFn c).set i.val (x i)) = m.run s ((List.ofFn c).set i.val (y i)) := by
  have e (i : Fin n) (c : Fin n → A) (a : A) :
      List.ofFn (Function.update c i a) = (List.ofFn c).set i.val a := by
    apply List.ext_getElem
    · simp
    · intro j h h'
      by_cases d : i.val = j
      · subst j; simp
      · simp [Fin.ext_iff,d,Ne.symm d]
  rw [answers_iff _ (List.finRange n) (by simp)]
  simp only [funext_iff,response,recognizes,e]

open OrderedRecognition OrderedRecognition.Letter

def identityWord : Fin 2 → Letter := fun _ => keep
def resetWord : Fin 2 → Letter := fun _ => reset

private theorem position :
    response (recognizes toggle 0) identityWord 0 = response (recognizes toggle 0) resetWord 0 ∧
    response (recognizes toggle 0) identityWord 1 ≠ response (recognizes toggle 0) resetWord 1 := by
  constructor
  · funext c
    simp [response,recognizes,List.ofFn_succ,Machine.run,toggle,identityWord,resetWord]
  · intro h
    have e := congrFun h (fun _ => advance)
    exact (by decide +kernel : response (recognizes toggle 0) identityWord 1 (fun _ => advance) ≠
        response (recognizes toggle 0) resetWord 1 (fun _ => advance)) e

private theorem word_probe :
    Future.answers write (recognizes toggle 0) identityWord ≠
      Future.answers write (recognizes toggle 0) resetWord := by
  intro h
  have e := (word_answers_iff toggle 0 identityWord resetWord).mp h 1 (fun _ => advance)
  exact (by decide +kernel : toggle.run 0 [advance,keep] ≠ toggle.run 0 [advance,reset]) e

open Matching

def single (x : Fin 1 → Counts) := (x 0).1 * (x 0).2

private theorem increments :
    let x : Fin 1 → Counts := fun _ => (1,2)
    let y : Fin 1 → Counts := fun _ => (2,1)
    Future.answers write single x = Future.answers write single y ∧
    single (insertOne x (0,true)) ≠ single (insertOne y (0,true)) := by
  refine ⟨(answers_iff single (List.finRange 1) (by simp) _ _).mpr ?_,by decide +kernel⟩
  funext i c
  have e : i = 0 := Subsingleton.elim _ _
  simp [e,response,single]

namespace Paired

open Examples.MatchingPairs

def advance (z : ℤ × ℤ) (d : ℤ) : ℤ × ℤ :=
  (z.1+d*z.2+d*d,z.2+2*d)

theorem advance_eq (x : Counts) (d : ℤ) : advance (symmetric x) d = symmetric (x+(d,d)) := by
  ext <;> simp [advance,symmetric] <;> ring

def allowed (z : ℤ × ℤ) := decide (0 ≤ z.1 ∧ 0 ≤ z.2)

theorem allowed_iff (x : Counts) : allowed (symmetric x) = true ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  rw [allowed,decide_eq_true_eq,symmetric]
  constructor
  · rintro ⟨prod,sum⟩
    rcases Int.mul_nonneg_iff.mp prod with h|h
    · exact h
    · omega
  · rintro ⟨a,b⟩
    exact ⟨Int.mul_nonneg a b,Int.add_nonneg a b⟩

def step (x : Counts) (d : ℤ) : Counts :=
  let y := x+(d,d)
  if 0 ≤ y.1 ∧ 0 ≤ y.2 then y else x

def repair (z : ℤ × ℤ) (d : ℤ) :=
  let u := advance z d
  if allowed u then (u,true) else (z,false)

theorem exact_step (x : Counts) (d : ℤ) :
    repair (symmetric x) d = (symmetric (step x d),decide (0 ≤ x.1+d ∧ 0 ≤ x.2+d)) := by
  have h := allowed_iff (x+(d,d))
  simp only [repair,step,advance_eq,h,Prod.fst_add,Prod.snd_add]
  split <;> simp_all

theorem answers_iff_key (x y : Counts) (hx : 0 ≤ x.1 ∧ 0 ≤ x.2) (hy : 0 ≤ y.1 ∧ 0 ≤ y.2) :
    Future.answers step (fun t => (symmetric t).1) x =
      Future.answers step (fun t => (symmetric t).1) y ↔ symmetric x = symmetric y := by
  constructor
  · intro eq
    have e := congrFun eq []
    have f := congrFun eq [1]
    have move (z : Counts) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) : symmetric (step z 1) = advance (symmetric z) 1 := by
      rw [advance_eq]
      simp [step,show 0 ≤ z.1 + 1 by omega,show 0 ≤ z.2 + 1 by omega]
    change (symmetric x).1 = (symmetric y).1 at e
    change (symmetric (step x 1)).1 = (symmetric (step y 1)).1 at f
    rw [move _ hx,move _ hy] at f
    simp [advance,e] at f
    exact Prod.ext e f
  · intro eq
    have stable : Future.Stable step (fun t => (symmetric t).1) symmetric :=
      ⟨fun _ _ e => congrArg Prod.fst e,by
        intro d u v h
        have p := congrArg (fun z => (repair z d).1) h
        simpa only [exact_step] using p⟩
    exact stable.least eq

private theorem rejection_checks :
    advance (symmetric (1,2)) (-2) = (0,-1) ∧
    advance (symmetric (1,2)) (-3) = (2,-3) ∧
    advance (symmetric (1,3)) (-2) = (-1,0) ∧
    repair (symmetric (1,3)) (-2) = (symmetric (1,3),false) := by
  decide +kernel

private theorem same_paired_future :
    Future.answers step (fun t => (symmetric t).1) (1,2) =
      Future.answers step (fun t => (symmetric t).1) (2,1) ∧
    repair (symmetric (1,2)) (-2) = (symmetric (1,2),false) ∧
    repair (symmetric (1,2)) (-1) = (symmetric (0,1),true) ∧
    repair (symmetric (1,2)) (-3) = (symmetric (1,2),false) := by
  refine ⟨(answers_iff_key _ _ (by decide) (by decide)).mpr rfl,?_⟩
  decide +kernel

end Paired

private theorem recognition_only :
    let m : Machine Letter (Fin 2) := {toggle with nullable := fun _ => true}
    let x : Fin 1 → Letter := fun _ => keep
    let y : Fin 1 → Letter := fun _ => advance
    Future.answers write (recognizes m 0) x = Future.answers write (recognizes m 0) y ∧
    (Ordered.transition m [keep]).get 0 ≠ (Ordered.transition m [advance]).get 0 := by
  refine ⟨(answers_iff _ (List.finRange 1) (by simp) _ _).mpr ?_,by decide +kernel⟩
  funext i c
  simp [response,recognizes,List.ofFn_succ,Machine.run]

open Reach
abbrev Bits (n : Nat) := (Vertex n × Vertex n) → Bool
def graph (x : Bits n) : Edges n := fun i j => x (i,j) = true
def change (p : Cell (Vertex n × Vertex n) Bool) : Edit n :=
  ⟨p.1.1,p.1.2,p.2⟩

theorem graph_write (x : Bits n) (a : Cell (Vertex n × Vertex n) Bool) :
    graph (write x a) = revise (graph x) (change a) := by
  obtain ⟨⟨u,v⟩,b⟩ := a
  funext i j
  simp [graph,write,Function.update_apply,revise,change,Prod.mk.injEq]
  split_ifs <;> grind

def reachable (s : Vertex n) (x : Bits n) := paths s (graph x)

theorem reach_response (s : Vertex n) (x y : Bits n) :
    response (reachable s) x = response (reachable s) y ↔
    relevant s (graph x) = relevant s (graph y) := by
  have run (z : Bits n) (ds : List (Cell (Vertex n × Vertex n) Bool)) :
      Future.answers write (reachable s) z ds =
      Future.answers revise (paths s) (graph z) (ds.map change) := by
    induction ds generalizing z with
    | nil => rfl
    | cons a ds ih =>
      change Future.answers write (reachable s) (write z a) ds =
        Future.answers revise (paths s) (revise (graph z) (change a)) (ds.map change)
      rw [ih,graph_write]
  rw [← answers_iff _ Finset.univ.toList (by simp),← answers_eq_iff]
  constructor
  · intro h
    funext es
    let ps := es.map fun a => ((a.src,a.dst),a.present)
    have e : ps.map change = es := by simp [ps,List.map_map,Function.comp_def,change]
    have t := congrFun h ps
    rwa [run,run,e] at t
  · intro h
    funext ds
    rw [run,run,h]

theorem retained_edges {s : Vertex n}
    {r : Stateful.Ops (store (Vertex n × Vertex n) Bool) (replacement (Set (Vertex n)))}
    {Valid : Bits n → r.State → Prop}
    (h : Stateful.Laws (reachable s) r Valid)
    {x y : Bits n} {z : r.State} (hx : Valid x z) (hy : Valid y z) :
    relevant s (graph x) = relevant s (graph y) :=
  (reach_response s x y).mp (necessary Finset.univ.toList (by simp) h hx hy)

private theorem untouched {I : Type} [DecidableEq I] (x : I → Bool)
    (ds : List (Cell I Bool)) (j : I) (h : j ∉ ds.map Prod.fst) :
    ds.foldl write x j = x j := by
  induction ds generalizing x with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [List.foldl_cons,ih _ h.2,write,Function.update_of_ne h.1]

def allBits (x : Fin n → Bool) := decide (∀ i, x i = true)

theorem allBits_sharp (n : Nat) :
    let x : Fin (n+1) → Bool := fun _ => false
    let y : Fin (n+1) → Bool := fun j => decide (j = 0)
    let apart (ds : List (Cell (Fin (n+1)) Bool)) :=
      Future.answers write allBits x ds ≠ Future.answers write allBits y ds
    (∀ ds, apart ds → n ≤ ds.length) ∧ ∃ ds, apart ds ∧ ds.length = n := by
  intro x y apart
  have lower (ds : List (Cell (Fin (n+1)) Bool)) (h : apart ds) : n ≤ ds.length := by
    have sub : Finset.univ.erase (0 : Fin (n+1)) ⊆ (ds.map Prod.fst).toFinset := by
      intro j hj
      have ne := (Finset.mem_erase.mp hj).1
      apply List.mem_toFinset.mpr
      by_contra miss
      have no (z : Fin (n+1) → Bool) (e : z j = false) :
          Future.answers write allBits z ds = false := by
        simp only [Future.answers,allBits,decide_eq_false_iff_not]
        intro p
        have q := p j
        rw [untouched _ _ _ miss,e] at q
        contradiction
      exact h ((no x rfl).trans (no y (by simp [y,ne])).symm)
    simpa using (Finset.card_le_card sub).trans (ds.map Prod.fst).toFinset_card_le
  refine ⟨lower,?_⟩
  have ne : response allBits x ≠ response allBits y := by
    intro eq
    have e := congrFun (congrFun eq 0) (fun _ => true)
    have p (i : Fin (n+1)) :
        Function.update (fun _ => true) (0 : Fin (n+1)) (y 0) i = true := by
      simp [y,Function.update_apply]
    simp only [response,p,implies_true,allBits,decide_true] at e
    have h := of_decide_eq_true e 0
    simp [x] at h
  rw [Ne,← short_iff _ (List.finRange (n+1)) (by simp)] at ne
  push Not at ne
  obtain ⟨ds,b,d⟩ := ne
  rw [List.length_finRange] at b
  exact ⟨ds,d,Nat.le_antisymm (Nat.le_of_lt_succ b) (lower ds d)⟩

def ones : Machine Bool (Fin 2) where
  nullable s := s == 1
  next s b := if b then s else 0

private theorem ones_run (s : Fin 2) (w : List Bool) :
    ones.run s w = true ↔ s = 1 ∧ ∀ b ∈ w, b = true := by
  induction w generalizing s with
  | nil => simp [Machine.run,ones]
  | cons a w ih =>
    rw [Machine.run,ih]
    cases a <;> simp [ones]

theorem ones_eq (x : Fin n → Bool) : recognizes ones 1 x = allBits x := by
  apply Bool.eq_iff_iff.mpr
  simp only [recognizes,ones_run,allBits,List.mem_ofFn,decide_eq_true_eq]
  simp

private theorem word_sharp (n : Nat) :
    let x : Fin (n+1) → Bool := fun _ => false
    let y : Fin (n+1) → Bool := fun j => decide (j = 0)
    let apart (ds : List (Cell (Fin (n+1)) Bool)) :=
      Future.answers write (recognizes ones 1) x ds ≠
      Future.answers write (recognizes ones 1) y ds
    (∀ ds, apart ds → n ≤ ds.length) ∧ ∃ ds, apart ds ∧ ds.length = n := by
  rw [show recognizes (n := n+1) ones 1 = allBits from funext ones_eq]
  exact allBits_sharp n

theorem ones_distinguishes (x y : Fin n → Bool) :
    Future.answers write (recognizes ones 1) x =
      Future.answers write (recognizes ones 1) y ↔ x = y := by
  constructor
  · intro h
    funext i
    have e := (answers_iff (recognizes ones 1) (List.finRange n) (by simp) x y).mp h
    have read (z : Fin n → Bool) :
        response (recognizes ones 1) z i (fun _ => true) = z i := by
      apply Bool.eq_iff_iff.mpr
      rw [response,ones_eq,allBits,decide_eq_true_eq]
      constructor
      · intro h
        simpa using h i
      · intro hi j
        simp [hi,Function.update_apply]
    exact (read x).symm.trans ((congrFun (congrFun e i) (fun _ => true)).trans (read y))
  · exact fun h => congrArg _ h

private theorem all_bits_required (x y : Fin n → Bool) (h : x ≠ y) :
    Future.answers write (recognizes ones 1) x ≠ Future.answers write (recognizes ones 1) y :=
  fun agree => h ((ones_distinguishes x y).mp agree)

end Examples.Coordinates
