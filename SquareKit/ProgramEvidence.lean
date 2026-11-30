import SquareKit.TrackedRecursionAssembly
import Mathlib.Computability.Primrec.List

/-! Effective finite positive evidence for saturated observations of partial programs.
The Rice–Shapiro equivalence starts from `Assembly.Admissible`; neither graph
monotonicity nor finite dependence is assumed. -/

namespace Realizability.TrackedRecursion
open Encodable Denumerable
open Nat.Partrec (Code)
open Assembly

/-- Inclusion of partial-function graphs. -/
def GraphBelow (p q : Computation) : Prop := ∀ x y, y ∈ p.val x → y ∈ q.val x

/-- A consistent finite piece of a program, obtained by bounded evaluation. -/
def finiteApprox (c : Code) (s : Nat) : Computation :=
  ⟨fun x => (Code.evaln s c x : Part Nat), Partrec.nat_iff.mp
    ((Code.primrec_evaln.to_comp.comp
      ((Computable.const (s, c)).pair Computable.id)).ofOption)⟩

@[simp] theorem finiteApprox_mem (c : Code) (s x y : Nat) :
    y ∈ (finiteApprox c s).val x ↔ y ∈ Code.evaln s c x := by
  simp [finiteApprox]

theorem finiteApprox_below (c : Code) (s : Nat) :
    GraphBelow (finiteApprox c s) (represented c) := by
  intro x y h
  exact Code.evaln_sound ((finiteApprox_mem c s x y).mp h)

theorem finiteApprox_bound (c : Code) (s x y : Nat)
    (h : y ∈ (finiteApprox c s).val x) : x < s :=
  Code.evaln_bound ((finiteApprox_mem c s x y).mp h)

/-- A finite-domain represented function occurs in the bounded-evaluation basis. -/
theorem exists_finiteApprox (c : Code) (t : Nat)
    (ht : ∀ x y, y ∈ c.eval x → x < t) :
    ∃ s, finiteApprox c s = represented c := by
  classical
  have h : ∀ n, ∃ s, ∀ x < n, ∀ y ∈ c.eval x, y ∈ Code.evaln s c x := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      by_cases hd : (c.eval n).Dom
      · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
        obtain ⟨r, hr⟩ := Code.evaln_complete.mp hy
        refine ⟨max s r, fun x hx z hz => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
        · exact Code.evaln_mono (le_max_left _ _) (hs x hx z hz)
        · have he : z = y := Part.mem_unique hz hy
          exact he ▸ Code.evaln_mono (le_max_right _ _) hr
      · exact ⟨s, fun x hx y hy => hs x (lt_of_le_of_ne (Nat.le_of_lt_succ hx)
          (fun he => hd (he ▸ hy).1)) y hy⟩
  obtain ⟨s, hs⟩ := h t
  refine ⟨s, Subtype.ext (funext fun x => Part.ext fun y => ?_)⟩
  exact (finiteApprox_mem c s x y).trans ⟨Code.evaln_sound, fun hy => hs x (ht x y hy) y hy⟩

/-- Searching coherent stage outputs finds precisely the values that occur. -/
theorem search_mem {f : Nat → Option Nat}
    (h : ∀ s t y z, y ∈ f s → z ∈ f t → y = z) (y : Nat) :
    y ∈ Nat.rfindOpt f ↔ ∃ s, y ∈ f s := by
  constructor
  · exact Nat.rfindOpt_spec
  · rintro ⟨s, hs⟩
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ⟨s, y, hs⟩)
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hz
    exact h s t y z hs ht ▸ hz

/-- Admissibility is exactly one index recognizer, correct for every code. -/
theorem admissible_iff_recognizer (P : Computation → Prop) :
    Admissible computationAssembly P ↔
      ∃ a : Code, ∀ c : Code, (a.eval (encode c)).Dom ↔ P (represented c) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    obtain ⟨a, ha⟩ := Code.exists_code.mp hf
    refine ⟨a, fun c => ?_⟩
    rw [ha]
    exact hs (represented c) (encode c) (by simp [computationAssembly, represented])
  · rintro ⟨a, ha⟩
    refine ⟨a.eval, Code.exists_code.mpr ⟨a, rfl⟩, fun p n hn => ?_⟩
    have he : represented (ofNat Code n) = p := Subtype.ext hn
    simpa only [encode_ofNat, he] using ha (ofNat Code n)

/-- A stage search agrees with a deterministic target when it is sound and complete. -/
theorem search_eq (f : Nat → Option Nat) (p : Part Nat)
    (hs : ∀ s y, y ∈ f s → y ∈ p)
    (hc : ∀ y ∈ p, ∃ s, y ∈ f s) : Nat.rfindOpt f = p := by
  apply Part.ext
  intro y
  rw [search_mem (fun s t y z hy hz => Part.mem_unique (hs s y hy) (hs t z hz))]
  exact ⟨fun ⟨s, hy⟩ => hs s y hy, hc y⟩

def switchStage (a f g self : Code) (x s : Nat) : Option Nat :=
  if (Code.evaln s a (encode self)).isSome then Code.evaln s g x else Code.evaln s f x

theorem switchStage_primrec (a f g : Code) :
    Primrec (fun z : (Code × Nat) × Nat => switchStage a f g z.1.1 z.1.2 z.2) := by
  unfold switchStage
  apply Primrec.ite
  · exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const a)).pair (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))))).primrecPred
  · exact Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const g)).pair
      (Primrec.snd.comp Primrec.fst))
  · exact Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const f)).pair
      (Primrec.snd.comp Primrec.fst))

/-- Saturated semidecision forces monotonicity under graph extension. -/
theorem admissible_mono {P : Computation → Prop}
    (hP : Admissible computationAssembly P) {p q : Computation}
    (hp : P p) (hpq : GraphBelow p q) : P q := by
  obtain ⟨a, ha⟩ := (admissible_iff_recognizer P).mp hP
  obtain ⟨f, rfl⟩ := represented_surjective p
  obtain ⟨g, rfl⟩ := represented_surjective q
  obtain ⟨c, hc⟩ := Code.fixed_point₂
    (Partrec.rfindOpt (switchStage_primrec a f g).to_comp.to₂).to₂
  have hsound : ∀ x s y, y ∈ switchStage a f g c x s → y ∈ g.eval x := by
    intro x s y hy
    unfold switchStage at hy
    split_ifs at hy
    · exact Code.evaln_sound hy
    · exact hpq x y (Code.evaln_sound hy)
  have hd : (a.eval (encode c)).Dom := by
    by_contra hd
    have hn : ∀ s, Code.evaln s a (encode c) = none := by
      intro s
      cases he : Code.evaln s a (encode c) with
      | none => rfl
      | some y => exact False.elim (hd (Code.evaln_sound he).1)
    have he : represented c = represented f := by
      apply Subtype.ext
      funext x
      change c.eval x = f.eval x
      rw [show c.eval x = Nat.rfindOpt (switchStage a f g c x) from congrFun hc x]
      have heq : switchStage a f g c x = fun s => Code.evaln s f x := by
        funext s
        simp [switchStage, hn s]
      rw [heq]
      exact (Code.eval_eq_rfindOpt f x).symm
    exact hd ((ha c).mpr (he.symm ▸ hp))
  have he : represented c = represented g := by
    apply Subtype.ext
    funext x
    change c.eval x = g.eval x
    rw [show c.eval x = Nat.rfindOpt (switchStage a f g c x) from congrFun hc x]
    apply search_eq _ _ (hsound x)
    intro y hy
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp hy
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := Code.evaln_complete.mp hz
    refine ⟨max s t, ?_⟩
    have hr := Code.evaln_mono (le_max_right s t) ht
    simp only [switchStage, Option.mem_def.mp hr, Option.isSome_some, ↓reduceIte]
    exact Code.evaln_mono (le_max_left _ _) hs
  exact he ▸ (ha c).mp hd

/-- Stop emitting approximations once this code's observation has been recognized. -/
def cutStage (a f self : Code) (x s : Nat) : Option Nat :=
  if (Code.evaln s a (encode self)).isSome then none else Code.evaln s f x

theorem cutStage_primrec (a f : Code) :
    Primrec (fun z : (Code × Nat) × Nat => cutStage a f z.1.1 z.1.2 z.2) := by
  unfold cutStage
  apply Primrec.ite
  · exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const a)).pair (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))))).primrecPred
  · exact Primrec.const none
  · exact Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const f)).pair
      (Primrec.snd.comp Primrec.fst))

/-- Every admitted observation has an accepted finite subcomputation. -/
theorem admissible_finite_witness {P : Computation → Prop}
    (hP : Admissible computationAssembly P) {p : Computation} (hp : P p) :
    ∃ c s, P (finiteApprox c s) ∧ GraphBelow (finiteApprox c s) p := by
  obtain ⟨a, ha⟩ := (admissible_iff_recognizer P).mp hP
  obtain ⟨f, rfl⟩ := represented_surjective p
  obtain ⟨c, hc⟩ := Code.fixed_point₂
    (Partrec.rfindOpt (cutStage_primrec a f).to_comp.to₂).to₂
  have hsound : ∀ x y, y ∈ c.eval x → y ∈ f.eval x := by
    intro x y hy
    rw [congrFun hc x] at hy
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
    unfold cutStage at hs
    split_ifs at hs
    · simp at hs
    · exact Code.evaln_sound hs
  have hd : (a.eval (encode c)).Dom := by
    by_contra hd
    have hn : ∀ s, Code.evaln s a (encode c) = none := by
      intro s
      cases he : Code.evaln s a (encode c) with
      | none => rfl
      | some y => exact False.elim (hd (Code.evaln_sound he).1)
    have he : represented c = represented f := by
      apply Subtype.ext
      funext x
      change c.eval x = f.eval x
      rw [congrFun hc x]
      have heq : cutStage a f c x = fun s => Code.evaln s f x := by
        funext s
        simp [cutStage, hn s]
      change Nat.rfindOpt (cutStage a f c x) = f.eval x
      rw [heq, ← Code.eval_eq_rfindOpt]
    exact hd ((ha c).mpr (he.symm ▸ hp))
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨t, ht⟩ := Code.evaln_complete.mp hz
  have hb : ∀ x y, y ∈ c.eval x → x < t := by
    intro x y hy
    rw [congrFun hc x] at hy
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
    have hst : s < t := by
      by_contra hn
      have hr := Code.evaln_mono (Nat.le_of_not_gt hn) ht
      simp [cutStage, Option.mem_def.mp hr] at hs
    unfold cutStage at hs
    split_ifs at hs
    · simp at hs
    · exact (Code.evaln_bound hs).trans hst
  obtain ⟨s, hs⟩ := exists_finiteApprox c t hb
  exact ⟨c, s, hs.symm ▸ (ha c).mp hd, hs.symm ▸ hsound⟩

/-- The noneffective finite-witness equivalence is derived from saturation. -/
theorem admissible_iff_finite_witness {P : Computation → Prop}
    (hP : Admissible computationAssembly P) (p : Computation) :
    P p ↔ ∃ c s, P (finiteApprox c s) ∧ GraphBelow (finiteApprox c s) p :=
  ⟨admissible_finite_witness hP, fun ⟨_, _, hp, he⟩ => admissible_mono hP hp he⟩

/-- One fixed program implements the finite-information basis uniformly. -/
theorem finiteApprox_template_exists : ∃ e : Code, ∀ c s x,
    e.eval (Nat.pair (Nat.pair (encode c) s) x) = (finiteApprox c s).val x := by
  have hp : Partrec (fun z : Nat => (Code.evaln z.unpair.1.unpair.2
      (ofNat Code z.unpair.1.unpair.1) z.unpair.2 : Part Nat)) := by
    apply Computable.ofOption
    exact Code.primrec_evaln.to_comp.comp
      (((Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))).pair
        ((Computable.ofNat Code).comp (Computable.fst.comp
          (Computable.unpair.comp (Computable.fst.comp Computable.unpair))))).pair
        (Computable.snd.comp Computable.unpair))
  obtain ⟨e, he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  exact ⟨e, fun c s x => by simp [he, finiteApprox]⟩

/-- A supplied code template for finite information, with its checked semantics.
The record keeps executable code selection distinct from its existence proof. -/
structure FiniteApproxCompiler where
  code : Code
  correct : ∀ c s x,
    code.eval (Nat.pair (Nat.pair (encode c) s) x) = (finiteApprox c s).val x

theorem finiteApproxCompiler_nonempty : Nonempty FiniteApproxCompiler := by
  obtain ⟨e, he⟩ := finiteApprox_template_exists
  exact ⟨⟨e, he⟩⟩

/-- Parameterization is executable once a compiler template is supplied. -/
def FiniteApproxCompiler.compile (T : FiniteApproxCompiler) (c : Code) (s : Nat) : Code :=
  T.code.curry (Nat.pair (encode c) s)

theorem FiniteApproxCompiler.compile_computable (T : FiniteApproxCompiler) :
    Computable₂ T.compile :=
  Code.primrec₂_curry.to_comp.comp (Computable.const T.code)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).to_comp

theorem FiniteApproxCompiler.represented_compile (T : FiniteApproxCompiler) (c : Code) (s : Nat) :
    represented (T.compile c s) = finiteApprox c s := by
  apply Subtype.ext
  funext x
  exact (Code.eval_curry _ _ _).trans (T.correct c s x)

/-- A stage verifies every positive fact of a finite approximation. -/
def Matches (c : Code) (s : Nat) (d : Code) (t : Nat) : Prop :=
  ∀ x < s, Code.evaln s c x = none ∨ Code.evaln t d x = Code.evaln s c x

instance (c : Code) (s : Nat) (d : Code) (t : Nat) : Decidable (Matches c s d t) :=
  inferInstanceAs (Decidable (∀ x < s, Code.evaln s c x = none ∨ Code.evaln t d x = Code.evaln s c x))

theorem matches_primrec : PrimrecPred
    (fun z : ((Code × Nat) × Code) × Nat => Matches z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have h : PrimrecRel (fun x : Nat => fun z : ((Code × Nat) × Code) × Nat =>
      Code.evaln z.1.1.2 z.1.1.1 x = none ∨
        Code.evaln z.2 z.1.2 x = Code.evaln z.1.1.2 z.1.1.1 x) := by
    have hf : Primrec (fun v : Nat × (((Code × Nat) × Code) × Nat) =>
        Code.evaln v.2.1.1.2 v.2.1.1.1 v.1) :=
      Code.primrec_evaln.comp (((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))).pair Primrec.fst)
    have hg : Primrec (fun v : Nat × (((Code × Nat) × Code) × Nat) =>
        Code.evaln v.2.2 v.2.1.2 v.1) :=
      Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).pair Primrec.fst)
    exact (Primrec.eq.comp hf (Primrec.const none)).or (Primrec.eq.comp hg hf)
  exact (h.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.id).of_eq
      (fun z => by simp [Matches])

theorem matches_sound {c d : Code} {s t : Nat} (h : Matches c s d t) :
    GraphBelow (finiteApprox c s) (represented d) := by
  intro x y hy
  have hx := finiteApprox_bound c s x y hy
  have hy' := (finiteApprox_mem c s x y).mp hy
  rcases h x hx with hn | he
  · simp [hn] at hy'
  · exact Code.evaln_sound (he ▸ hy')

theorem matches_complete {c d : Code} {s : Nat}
    (h : GraphBelow (finiteApprox c s) (represented d)) : ∃ t, Matches c s d t := by
  have hb : ∀ n, ∃ t, ∀ x < n, Code.evaln s c x = none ∨
      Code.evaln t d x = Code.evaln s c x := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      cases he : Code.evaln s c n with
      | none => exact ⟨t, fun x hx => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
          · exact ht x hx
          · exact Or.inl he⟩
      | some y =>
        obtain ⟨r, hr⟩ := Code.evaln_complete.mp (h n y ((finiteApprox_mem c s n y).mpr he))
        refine ⟨max t r, fun x hx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
        · rcases ht x hx with hn | he'
          · exact Or.inl hn
          · cases ho : Code.evaln s c x with
            | none => exact Or.inl rfl
            | some z => exact Or.inr (Code.evaln_mono (le_max_left _ _) (he'.trans ho))
        · exact Or.inr ((Code.evaln_mono (le_max_right _ _) hr).trans he.symm)
  exact hb s

/-- Natural-number tokens enumerate consistent finite partial functions. -/
def evidence (n : Nat) : Computation := finiteApprox (ofNat Code n.unpair.1) n.unpair.2

@[simp] theorem evidence_pair (c : Code) (s : Nat) :
    evidence (Nat.pair (encode c) s) = finiteApprox c s := by simp [evidence]

/-- Run an index recognizer on a code for the given finite information. -/
def enumerateEvidence (T : FiniteApproxCompiler) (a : Code) (n : Nat) : Part Nat :=
  a.eval (encode (T.compile (ofNat Code n.unpair.1) n.unpair.2))

theorem enumerateEvidence_partrec (T : FiniteApproxCompiler) (a : Code) : Nat.Partrec (enumerateEvidence T a) := by
  apply Partrec.nat_iff.mp
  exact Code.eval_part.comp (Computable.const a) (Computable.encode.comp
    (T.compile_computable.comp ((Computable.ofNat Code).comp
      (Computable.fst.comp Computable.unpair)) (Computable.snd.comp Computable.unpair)))

theorem enumerateEvidence_dom {P : Computation → Prop} (T : FiniteApproxCompiler) (a : Code)
    (ha : ∀ c, (a.eval (encode c)).Dom ↔ P (represented c)) (n : Nat) :
    (enumerateEvidence T a n).Dom ↔ P (evidence n) := by
  simpa [enumerateEvidence, T.represented_compile, evidence] using
    ha (T.compile (ofNat Code n.unpair.1) n.unpair.2)

/-- A total bounded test for one token and two independently bounded searches. -/
def evidenceStage (a d : Code) (z : Nat) : Option Nat :=
  if (Code.evaln z.unpair.2.unpair.1 a z.unpair.1).isSome ∧
      Matches (ofNat Code z.unpair.1.unpair.1) z.unpair.1.unpair.2 d z.unpair.2.unpair.2
  then some 0 else none

theorem evidenceStage_primrec (a : Code) :
    Primrec (fun z : Code × Nat => evidenceStage a z.1 z.2) := by
  let tok : Code × Nat → Nat := fun z => z.2.unpair.1
  let bounds : Code × Nat → Nat × Nat := fun z => z.2.unpair.2.unpair
  have ht : Primrec tok := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hb : Primrec bounds := Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  apply Primrec.ite
  · apply PrimrecPred.and
    · exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (((Primrec.fst.comp hb).pair (Primrec.const a)).pair ht))).primrecPred
    · exact matches_primrec.comp
        (((((Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.unpair.comp ht))).pair
          (Primrec.snd.comp (Primrec.unpair.comp ht))).pair Primrec.fst).pair
          (Primrec.snd.comp hb))
  · exact Primrec.const (some 0)
  · exact Primrec.const none

/-- Dovetail token enumeration with all its finitely many required evaluations. -/
def recognizeEvidence (a d : Code) : Part Nat := Nat.rfindOpt (evidenceStage a d)

theorem recognizeEvidence_partrec (a : Code) : Partrec (recognizeEvidence a) :=
  Partrec.rfindOpt (evidenceStage_primrec a).to_comp.to₂

theorem recognizeEvidence_dom (a d : Code) :
    (recognizeEvidence a d).Dom ↔
      ∃ n, (a.eval n).Dom ∧ GraphBelow (evidence n) (represented d) := by
  rw [recognizeEvidence, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨z, y, hy⟩
    unfold evidenceStage at hy
    split_ifs at hy with hz
    · refine ⟨z.unpair.1, ?_, matches_sound hz.2⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hz.1
      exact (Code.evaln_sound hv).1
    · simp at hy
  · rintro ⟨n, hn, he⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hn
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp hy
    obtain ⟨t, ht⟩ := matches_complete he
    refine ⟨Nat.pair n (Nat.pair s t), 0, ?_⟩
    simp [evidenceStage, Option.mem_def.mp hs, ht]

/-- Rice–Shapiro for the existing assembly's saturated semidecidable observations.
The right side supplies one effective enumeration of finite positive evidence. -/
theorem admissible_iff_effective_finite_evidence (P : Computation → Prop) :
    Admissible computationAssembly P ↔ ∃ a : Code, ∀ p : Computation,
      P p ↔ ∃ n, (a.eval n).Dom ∧ GraphBelow (evidence n) p := by
  constructor
  · intro hP
    obtain ⟨a, ha⟩ := (admissible_iff_recognizer P).mp hP
    obtain ⟨T⟩ := finiteApproxCompiler_nonempty
    obtain ⟨e, he⟩ := Code.exists_code.mp (enumerateEvidence_partrec T a)
    refine ⟨e, fun p => ?_⟩
    simp_rw [he, enumerateEvidence_dom T a ha]
    constructor
    · intro hp
      obtain ⟨c, s, hcs, hle⟩ := admissible_finite_witness hP hp
      exact ⟨Nat.pair (encode c) s, by simpa using hcs, by simpa using hle⟩
    · rintro ⟨n, hn, he⟩
      exact admissible_mono hP hn he
  · rintro ⟨a, ha⟩
    refine ⟨fun n => recognizeEvidence a (ofNat Code n), ?_, fun p n hn => ?_⟩
    · exact Partrec.nat_iff.mp ((recognizeEvidence_partrec a).comp (Computable.ofNat Code))
    · have he : represented (ofNat Code n) = p := Subtype.ext hn
      rw [recognizeEvidence_dom, he, ← ha p]

/-- A useful positive observation: a specified output is eventually produced. -/
def returnsStage (input output : Nat) (c : Code) (s : Nat) : Option Nat :=
  if Code.evaln s c input = some output then some 0 else none

def returnsRecognizer (input output : Nat) (c : Code) : Part Nat :=
  Nat.rfindOpt (returnsStage input output c)

theorem returnsRecognizer_partrec (input output : Nat) :
    Partrec (returnsRecognizer input output) := by
  apply Partrec.rfindOpt
  apply Primrec.to_comp
  exact Primrec.ite
    (Primrec.eq.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair Primrec.fst).pair (Primrec.const input))) (Primrec.const (some output)))
    (Primrec.const (some 0)) (Primrec.const none)

theorem returnsRecognizer_dom (input output : Nat) (c : Code) :
    (returnsRecognizer input output c).Dom ↔ output ∈ c.eval input := by
  rw [returnsRecognizer, Nat.rfindOpt_dom, Code.evaln_complete]
  constructor
  · rintro ⟨s, y, hy⟩
    unfold returnsStage at hy
    split_ifs at hy with he
    · exact ⟨s, he⟩
    · simp at hy
  · rintro ⟨s, hs⟩
    exact ⟨s, 0, by simp [returnsStage, Option.mem_def.mp hs]⟩

theorem returns_admissible (input output : Nat) :
    Admissible computationAssembly (fun p => output ∈ p.val input) := by
  refine ⟨fun n => returnsRecognizer input output (ofNat Code n), ?_, fun p n hn => ?_⟩
  · exact Partrec.nat_iff.mp ((returnsRecognizer_partrec input output).comp (Computable.ofNat Code))
  · rw [returnsRecognizer_dom, hn]

/-- Sequential composition runs the first partial computation and feeds its output to the second. -/
def compose (p q : Computation) : Computation :=
  ⟨fun x => (p.val x).bind q.val, q.property.comp p.property⟩

theorem compose_mem (p q : Computation) (x y : Nat) :
    y ∈ (compose p q).val x ↔ ∃ z, z ∈ p.val x ∧ y ∈ q.val z := Part.mem_bind_iff

/-- Postcomposition by a represented program is tracked by the native code constructor. -/
def postcompose (d : Code) : Hom computationAssembly computationAssembly where
  toFun p := compose p (represented d)
  tracked := by
    refine ⟨fun n => Part.some (encode (Code.comp d (ofNat Code n))), ?_, fun p n hn => ?_⟩
    · exact Partrec.nat_iff.mp (Computable.encode.comp (Code.primrec₂_comp.to_comp.comp
        (Computable.const d) (Computable.ofNat Code)))
    · refine ⟨encode (Code.comp d (ofNat Code n)), by simp, ?_⟩
      change (ofNat Code (encode (Code.comp d (ofNat Code n)))).eval = _
      simp only [ofNat_encode]
      funext x
      change ((ofNat Code n).eval x).bind d.eval = (p.val x).bind d.eval
      rw [hn]

/-- The observation of a downstream computation has effective finite evidence upstream. -/
theorem postcompose_effective_evidence {P : Computation → Prop}
    (hP : Admissible computationAssembly P) (d : Code) :
    ∃ a : Code, ∀ p : Computation,
      P (compose p (represented d)) ↔ ∃ n, (a.eval n).Dom ∧ GraphBelow (evidence n) p :=
  (admissible_iff_effective_finite_evidence _).mp (hP.pullback (postcompose d))

/-- Finite positive evidence composes through an actual intermediate value. -/
theorem composition_finite_evidence (p q : Computation) (x y : Nat) :
    y ∈ (compose p q).val x ↔ ∃ a s b t,
      GraphBelow (finiteApprox a s) p ∧ GraphBelow (finiteApprox b t) q ∧
      y ∈ (compose (finiteApprox a s) (finiteApprox b t)).val x := by
  constructor
  · intro h
    obtain ⟨z, hz, hy⟩ := (compose_mem p q x y).mp h
    obtain ⟨a, rfl⟩ := represented_surjective p
    obtain ⟨b, rfl⟩ := represented_surjective q
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp hz
    obtain ⟨t, ht⟩ := Code.evaln_complete.mp hy
    exact ⟨a, s, b, t, finiteApprox_below a s, finiteApprox_below b t,
      (compose_mem _ _ _ _).mpr ⟨z, (finiteApprox_mem _ _ _ _).mpr hs,
        (finiteApprox_mem _ _ _ _).mpr ht⟩⟩
  · rintro ⟨a, s, b, t, hp, hq, h⟩
    obtain ⟨z, hz, hy⟩ := (compose_mem _ _ _ _).mp h
    exact (compose_mem p q x y).mpr ⟨z, hp x z hz, hq z y hy⟩

end Realizability.TrackedRecursion
