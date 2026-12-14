import Examples.NativeBitControl
import SquareKit.DependentTheoryMaps.Compare

namespace SquareKit.NativeBit.Semantics.Feeds
open DependentTheoryMaps DependentPairPresentations FlagPacket

def depth : {V : Type} → Raw eliminationSignature V → Nat
  | _, .app (.inl (.declaration .s)) a => depth (a (0 : Fin 1)) + 1
  | _, _ => 0

theorem depth_rename {V W} (f : V → W) (x : Raw eliminationSignature V) :
    depth (Expr.rename f x) = depth x := by
  induction x generalizing W with
  | var => rfl
  | app s a ih =>
    rcases s with s | s
    · cases s with
      | declaration decl =>
        cases decl <;> first | rfl | exact congrArg Nat.succ (ih (0 : Fin 1) _)
      | _ => rfl
    · rfl

/-- Both leaf constructors and the branch carry the key in slot zero. -/
def indexDepth : Raw eliminationSignature V → Nat
  | .app (.inr ⟨3, _⟩) es => depth (es (0 : Fin 1))
  | .app (.inr ⟨4, _⟩) es => depth (es (0 : Fin 1))
  | .app (.inr ⟨5, _⟩) es => depth (es (0 : Fin 4))
  | _ => 0

theorem index_policy (x b : Raw eliminationSignature V) (p : Policy) :
    indexDepth (policy x b p) = depth x := by
  cases p <;> exact depth_rename Sum.inr x

def fromPair : Raw eliminationSignature V → Nat
  | .app (.inl .pack) es => (indexDepth (es (3 : Fin 4))).pred
  | _ => 0

def offset : Raw eliminationSignature V → Nat
  | .app (.inl .split) es => fromPair (es (4 : Fin 5))
  | _ => 0

theorem depth_key (x : Term V) :
    depth (translate.act (key x)) = depth (translate.act x) + 1 := by
  rw [key, translate.substitution, old]
  change depth (zero (translate.act x)) + 1 = _
  rw [zero, depth_rename]

theorem lookup (x b : Term V) (p : Policy) :
    offset (translate.act (body x b p)) = depth (translate.act x) := by
  rw [exact_body, emittedBody, quote_emit]
  change (indexDepth (zero (zero (policy (translate.act (key x)) (translate.act b) p)))).pred = _
  unfold zero
  rw [rename_policy, rename_policy, index_policy, depth_rename, depth_rename, depth_key]
  rfl

theorem Plan.offset_emitted (r : Plan) : offset r.emitted = r.steps := by
  unfold emitted sourceBody program
  rw [subst_body, lookup]
  change depth (translate.act (shift r.steps)) = _
  generalize r.steps = n
  induction n with
  | zero => rfl
  | succ n ih => rw [shift, depth_key, ih]

abbrev Target := Raw eliminationSignature Extra

def same (x y : Target) : Bool :=
  letI : DecidableEq (Sig eliminationSignature).Symbol :=
    inferInstanceAs (DecidableEq (EliminationSymbol ⊕ Fin 6))
  letI := Expr.compareRaw x y
  decide (x = y)

theorem same_iff (x y : Target) : same x y = true ↔ x = y := by
  simp [same]

def candidates (n : Nat) (p : Policy) : List Plan :=
  ([.original, .fresh, .lit false, .lit true] : List Switch).map (⟨n, ·, p⟩)

/-- Read two hints, then check the entire candidate syntax for each flag source. -/
def recognize (t : Target) : Option Plan :=
  match readBody t with
  | none => none
  | some p => (candidates (offset t) p).find? (fun r => same t r.emitted)

theorem sound {t : Target} {r : Plan} (h : recognize t = some r) : t = r.emitted := by
  unfold recognize at h
  cases e : readBody t with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    exact (same_iff _ _).mp (List.find?_some (p := fun r : Plan => same t r.emitted) h)

theorem complete (r : Plan) : ∃ y, recognize r.emitted = some y := by
  unfold recognize
  rw [r.observed, r.offset_emitted]
  simp only
  cases e : (candidates r.steps r.policy).find? (fun s => same r.emitted s.emitted) with
  | some y => exact ⟨_, rfl⟩
  | none =>
    have m : r ∈ candidates r.steps r.policy := by
      rcases r with ⟨n, s, p⟩
      cases s with
      | lit v => cases v <;> simp [candidates]
      | _ => simp [candidates]
    exact False.elim ((List.find?_eq_none.mp e r m) ((same_iff _ _).mpr rfl))

theorem assignment_fits (x : Nat) (a b : Bool) :
    packetModel.Fits scope (assignment x a b) :=
  packetModel.extend (fits x a) (A := bitTy) ⟨b, rfl⟩

end SquareKit.NativeBit.Semantics.Feeds
