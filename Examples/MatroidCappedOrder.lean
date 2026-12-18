import Examples.MatroidBlockOrder
import Applications.Matroid.TrellisCap
import Applications.Matroid.TrellisCloudRatio

/-! # Selecting and decoding the seventeen labels under three caps -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidCappedOrder
open Applications.Matroid TrellisOrder SyndromeDecoder Examples.MatroidBlockOrder

def blocks := optimizeBlocks p q parts columns

theorem same (w : ℕ) :
    (chooseAt p blocks w).map SubsetOrder.Entry.value =
      (chooseAt p (optimize p columns) w).map SubsetOrder.Entry.value :=
  blocks_agree p columns q parts fibres mixed w

/-- The first two columns coincide. Their sum vanishes, so this target is feasible. -/
def target (i : Fin 17) : Bit := if i.val < 2 then 1 else 0

def fee (i : Fin 17) (b : Bit) : ℤ := if b = target i then -1 else 1

example {w : ℕ} {x : Vector Bit 17} (h : decodeAt p columns fee blocks w = some x) :
    let y := x.get ∘ p
    y ∈ FieldPlucker.dependencySpace columns ∧ ∀ u ∈ FieldPlucker.dependencySpace columns,
      ∑ e, fee e (y e) ≤ ∑ e, fee e (u e) :=
  decodeAt_optimal p columns fee (exact_blocks p columns q parts fibres mixed) h

/-- Any exact selector realizes the specification used in the gap theorem. -/
theorem best {E : Type*} [Fintype E] [DecidableEq E] {n r w : ℕ}
    {layout : E ≃ Fin n} {v : E → Fin r → Bit} {search : Objective → SubsetOrder.Entry E}
    (hs : ExactSearch layout v search) {a : SubsetOrder.Entry E}
    (h : chooseAt layout search w = some a) :
    ∃ u : E ≃ Fin (Fintype.card E), List.ofFn u.symm = a.order ∧ BestAt v w u := by
  have hn : Fintype.card E = n := (Fintype.card_congr layout).trans (Fintype.card_fin _)
  subst n
  let f : E → Bit → ℤ := fun _ _ => 0
  obtain ⟨⟨e,he,hw⟩,ht,hm⟩ := chooseAt_some layout v f hs h
  refine ⟨e.symm,he,hw,fun z hz => ?_⟩
  rw [← tests_work v layout f,← tests_work v layout f,Equiv.symm_symm,he,ht]
  exact hm z.symm hz

def replay (search : TrellisOrder.Objective → SubsetOrder.Entry (Fin 17)) : IO Unit := do
  unless (chooseAt p search 1).isNone do throw <| IO.userError "Width one accepted"
  for (w,count) in [(2,102),(3,98)] do
    let some a := chooseAt p search w | throw <| IO.userError "Feasible order rejected"
    let x := decode p columns fee a.order
    unless evaluate p columns .peak a.order == w && a.value == count &&
        tests p columns fee a.order == count && x == Vector.ofFn target do
      throw <| IO.userError "Unexpected width, test count or decoded word"
    IO.println s!"width={w} tests={a.value} word={repr x.toList}"

#eval replay blocks

#eval show IO Unit from do
  let z := Equiv.refl (Fin 0)
  let f := fun (_ : Fin 0) (_ : Fin 0) => (0 : Bit)
  unless (decodeAt z f (fun _ _ => 0) (optimize z f) 0).map Vector.toList == some [] do
    throw <| IO.userError "Empty input"
  let a := Equiv.refl (Fin 3)
  let g := fun (_ : Fin 3) (_ : Fin 0) => (0 : Bit)
  let costs := fun (_ : Fin 3) (b : Bit) => if b = 1 then (-1 : ℤ) else 0
  unless (chooseAt a (optimize a g) 0).map SubsetOrder.Entry.value == some 6 &&
      (decodeAt a g costs (optimize a g) 0).map Vector.toList == some [1,1,1] do
    throw <| IO.userError "Zero rank"
  let b := Equiv.refl (Fin 2)
  let v := fun (i : Fin 3) (_ : Fin 1) => if i.val == 1 then (0 : Bit) else 1
  let sets := fun i : Fin 2 => if i.val == 0 then [0,2] else [1]
  for w in [0,1,2] do
    let all := chooseAt a (optimize a v) w
    let grouped := chooseAt a (optimizeBlocks a b sets v) w
    unless all.isNone == (w == 0) &&
        all.map SubsetOrder.Entry.value == grouped.map SubsetOrder.Entry.value do
      throw <| IO.userError "Full and block control"

end Examples.MatroidCappedOrder
