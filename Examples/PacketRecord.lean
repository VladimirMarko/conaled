import Examples.PacketOrigin
import Examples.FinalPacketLate

/-! A reviewer needs an independent record of the source request. -/
namespace SquareKit.FinalPacket.Origin
open FirstOrderCompiler LanguagePacket
open OpenPacket (Index Env Target)

variable {Γ Δ : Ctx}

def mark : Algebra where
  Carrier _ := Bool
  host _ := false
  extra _ := false
  bind _ b := b

def reviewer : Extended := ⟨mark, fun _ => true⟩

def clear : Hom endsExtra mark where
  map _ := false
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem review (p : Source Γ) : p.run reviewer = p.requested := by
  unfold Source.run
  split
  · rename_i h
    exact (p.legal h).trans h.symm
  · rename_i h
    exact (p.erase.uniform clear).symm.trans (Bool.eq_false_iff.mpr h).symm

/-- Propagation through binding is necessary even if all leaf tests pass. -/
theorem reports_iff (f : ∀ {Γ}, Source Γ → Bool) :
    (∀ {Γ} (p : Source Γ), f p = p.requested) ↔
      (∀ {Γ} (p : Code Γ), f (.old p) = false) ∧
      (∀ {Γ} (x : Index Γ), f (.request x) = true) ∧
      (∀ {Γ} (x : Index Γ) (b : Source (.base :: Γ)), f (.bind x b) = f b) := by
  constructor
  · intro h
    exact ⟨fun _ => h _,fun _ => h _,fun x b => (h (.bind x b)).trans (h b).symm⟩
  · rintro ⟨o,r,b⟩ Γ p
    exact Source.induction (P := fun p => f p = p.requested) o r
      (fun x q ih => (b x q).trans ih) p

theorem no_lift :
    ¬ Preserves (A := mirror mark) (B := reviewer)
      (⟨fun b => b,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩) :=
  fun h => Bool.false_ne_true (h (.var .here : Index [.base]))

theorem lift_mirror {A B : Algebra} (h : Hom A B) :
    Preserves (A := mirror A) (B := mirror B) h := h.extra

/-- Add a review result to any existing observer. Its packet behavior is unchanged. -/
def recorded (A : Algebra) : Extended where
  Carrier Γ := A.Carrier Γ × Bool
  host x := (A.host x,false)
  extra x := (A.extra x,false)
  bind x b := (A.bind x b.1,b.2)
  request x := (A.extra x,true)

theorem recording (p : Source Γ) (A : Algebra) :
    p.run (recorded A) = (p.erase.run A,p.requested) := by
  let first : Hom (recorded A).toAlgebra A :=
    ⟨Prod.fst,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  let second : Hom (recorded A).toAlgebra mark :=
    ⟨Prod.snd,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  have f := (preserves_iff (A := recorded A) (B := mirror A) first).mp (fun _ => rfl) p
  have g := (preserves_iff (A := recorded A) (B := reviewer) second).mp (fun _ => rfl) p
  exact Prod.ext (f.trans (p.run_mirror A)) (g.trans (review p))

def payload (p : Source Γ) : Target Γ × Bool := p.run (recorded quotation)

theorem payload_subst (p : Source Γ) (s : Term.Sub Op Γ Δ) :
    payload (p.subst s) = (Term.subst s (payload p).1,(payload p).2) := by
  simp only [payload,recording,Source.subst,Code.subst_quotation]
  rfl

theorem payload_injective {p q : Source Γ} (h : payload p = payload q) : p = q := by
  simp only [payload,recording] at h
  exact Source.ext (Code.quote_reflects (congrArg Prod.fst h)) (congrArg Prod.snd h)

theorem execute (p : Source Γ) (ρ : Env Γ) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote) (payload p).1).code tail)
      (ρ,z) = (fields ((p.run (recorded Late.journal)).1 ρ).2,z) ∧
    (payload p).2 = p.run reviewer := by
  simp only [payload,recording,review]
  exact ⟨Late.execute _ _ _,True.intro⟩

theorem no_decoder (x : Index Γ) (s : Term.Sub Op Γ Δ) :
    ¬ ∃ f : Target Δ → Bool, ∀ p : Source Γ,
      f (payload (p.subst s)).1 = (p.subst s).run reviewer := by
  rintro ⟨f,h⟩
  have a := h (.old (.extra x))
  have b := h (.request x)
  rw [review] at a b
  exact Bool.false_ne_true (a.symm.trans b)

theorem local_iff (p q : Source Γ) :
    p.run (mirror certified) = q.run (mirror certified) ↔ p.erase = q.erase := by
  rw [Source.run_mirror, Source.run_mirror]
  refine ⟨fun e => Code.quote_reflects ?_,fun e => congrArg (fun c => Code.run c certified) e⟩
  rw [← p.erase.uniform target, ← q.erase.uniform target, e]

theorem journal_subst (p : Source Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    let r := (p.subst s).run (recorded Late.journal)
    (r.1 ρ,r.2) = (p.erase.run Late.journal (Term.Sub.pull denote s ρ),p.requested) := by
  simp only [recording,Source.subst,Late.subst]

end SquareKit.FinalPacket.Origin
