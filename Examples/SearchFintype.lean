import Examples.SearchRecognition

/-! Bridge to the original finite models. Only this comparison uses a choice of enumeration. -/
namespace BoundedProbe.Numbered

noncomputable def forget (r : Family) : Request := fun A _ _ =>
  r A ⟨Fintype.card A,fun x => (Fintype.equivFin A x).val,
    fun x => (Fintype.equivFin A x).isLt,fun _ _ e => (Fintype.equivFin A).injective (Fin.ext e)⟩

theorem independence (r : Family) (h : Law r) {A : Type} [Monoid A]
    (s t : Index A) (a : A) (b : A → A) : r A s a b = r A t a b :=
  h s t (MonoidHom.id A) a b b (fun _ => rfl)

theorem respects (r : Family) (h : Law r) : Natural (forget r) := by
  intro A B _ _ _ _ f x b c k
  exact h _ _ f x b c k

theorem runs_iff (r : Family) (h : Law r) (t : Code) : Implements t (forget r) ↔ Runs t r := by
  constructor
  · intro e A _ s a b
    let _ := Fintype.ofInjective (fun x => (⟨s.rank x,s.small x⟩ : Fin s.bound))
      (fun _ _ eq => s.unique (congrArg Fin.val eq))
    exact (e A a b).trans (independence r h _ s a b)
  · intro e A _ _ a b
    exact e A _ a b

def finiteSearch (p : Nat → Bool) : Request := fun A _ _ x _ =>
  match Search.first p (Fintype.card A) with
  | none => FinitePower.power x
  | some k => x ^ (k+1).factorial

theorem compute (p : Nat → Bool) : finiteSearch p = forget (Search.request p) := rfl

theorem natural_finiteSearch (p : Nat → Bool) : Natural (finiteSearch p) :=
  respects _ (Search.natural p)

def Available (r : Request) := ∃ t, Implements t r

def test (r : Request) (n : Nat) := (discover r n).isSome

theorem equivalent (r : Request) (h : Natural r) : Available r ↔ Search.Hit (test r) := by
  refine (criterion r h).trans ?_
  constructor
  · rintro ⟨n,v,hv⟩
    exact ⟨n, by unfold test discover; rw [hv]; rfl⟩
  · rintro ⟨n,hv⟩
    unfold test discover at hv
    cases e : (show Option {x : Word // x.size ≤ n} from probe r n) with
    | none => rw [e] at hv; contradiction
    | some v => exact ⟨n,v,e⟩

def reduce : Search.Reduction {r : Request // Natural r} (fun r => ∃ t, Implements t r.val) where
  encode p := ⟨finiteSearch p,natural_finiteSearch p⟩
  decode r n := (discover r.val n).isSome
  lower p := by
    refine Iff.trans ?_ (Search.iff_hit p)
    exact exists_congr (runs_iff _ (Search.natural p))
  upper r := equivalent _ r.property

theorem fintype_disjunction : (∀ r : {r : Request // Natural r}, Available r.val ∨ ¬ Available r.val) ↔
    Search.DecideBits := reduce.decision

theorem fintype_stability : (∀ r : {r : Request // Natural r}, ¬¬ Available r.val → Available r.val) ↔
    Search.Markov := reduce.stable_iff_markov

end BoundedProbe.Numbered
