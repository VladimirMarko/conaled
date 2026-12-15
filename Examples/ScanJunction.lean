import Applications.Containers.Junction
import Applications.Parallel.ScanDerivative

/-! Two edits meet at a constructor, including when their original values agree. -/
namespace Examples.ScanJunction
open Applications.Containers Applications.Containers.Path
open Applications.Parallel Applications.Parallel.ScanDerivative

private theorem no_unary {P : Container} {T : Type} (h : ∀ s, Subsingleton (P.B s)) :
    IsEmpty (Fork P T) :=
  ⟨fun z => z.ne ((h z.tag).elim _ _)⟩

private def branch (b : Bool) : List recipe.Idx := [⟨.comp,false⟩,⟨.prod,b⟩]

private theorem locate_pair :
    ∃ f : Fork recipe ScanPlan, ∃ x y,
      f.first = branch false ∧ f.second = branch true ∧
      f.build roll x y = .comp (.prod .leaf .leaf) .leaf ∧
      f.stem.map address = [⟨.comp,false⟩] := by
  have valid (b : Bool) : Valid roll (.comp (.prod .leaf .leaf) .leaf) (branch b) :=
    Valid.child (roll := roll) .comp (fun i => if i then .leaf else .prod .leaf .leaf) false
      (Valid.child (roll := roll) .prod (fun _ => .leaf) b (.root _))
  have separate (b c : Bool) (h : b ≠ c) : ¬ branch b <+: branch c := by
    intro p
    have e := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp p).2).1
    exact h (eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨f,x,y,l,r,t⟩ := Fork.factor roll (valid false) (valid true)
    (separate _ _ (by decide)) (separate _ _ (by decide))
  refine ⟨f,x,y,l,r,t,?_⟩
  have p : [⟨.comp,false⟩] <+: f.stem.map address :=
    f.longest (by rw [l]; exact ⟨[⟨.prod,false⟩],rfl⟩)
      (by rw [r]; exact ⟨[⟨.prod,true⟩],rfl⟩)
  have len := congrArg List.length l
  rw [Fork.first,List.length_append] at len
  change (f.stem.map address).length + ((f.left.map address).length + 1) = 2 at len
  have lower : 1 ≤ (f.stem.map address).length := p.length_le
  exact (p.eq_of_length (by change 1 = _; omega)).symm

private def pair : Fork recipe ScanPlan where
  stem := []
  tag := .prod
  i := false
  j := true
  ne := by decide
  rest := fun p => by
    obtain ⟨b,h,k⟩ := p
    cases b
    · exact (h rfl).elim
    · exact (k rfl).elim
  left := []
  right := []

private theorem at_root (x y : ScanPlan) : pair.build roll x y = .prod x y := by
  simp [Fork.build, Fork.children, pair, roll, rebuild]

private def nested : Fork recipe ScanPlan :=
  { pair with stem := [frames (.compOuter .leaf)] }

private theorem shared_prefix (x y : ScanPlan) :
    nested.build roll x y = .comp (.prod x y) .leaf := by
  change roll (layer (frames (.compOuter .leaf)) (pair.build roll x y)) = _
  rw [apply_frame,at_root]
  rfl

private theorem both_orders :
    ∃ u v,
      Fork.Edit roll (.comp (.prod .leaf .leaf) .leaf) nested.first .empty u ∧
      Fork.Edit roll u nested.second ScanPlan.pair (.comp (.prod .empty ScanPlan.pair) .leaf) ∧
      Fork.Edit roll (.comp (.prod .leaf .leaf) .leaf) nested.second ScanPlan.pair v ∧
      Fork.Edit roll v nested.first .empty (.comp (.prod .empty ScanPlan.pair) .leaf) := by
  have e := nested.commute roll .leaf .leaf .empty ScanPlan.pair
  rw [shared_prefix,shared_prefix] at e
  obtain ⟨⟨u,a,b⟩,⟨v,c,d⟩⟩ := e
  exact ⟨u,v,a,b,c,d⟩

private theorem layer_count : (nested.measuredBuild roll .empty .leaf).2 = 2 ∧
    nested.first.length + nested.second.length = 4 := by
  have h := (nested.savings roll .empty .leaf).2
  change (nested.measuredBuild roll .empty .leaf).2 + 2 = 4 at h
  exact ⟨by omega,rfl⟩

end Examples.ScanJunction
