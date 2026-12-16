import ReadOne
import Path

/-! The occurrence for explanation comes first in the recovery trace. -/
namespace Explanation
open Lean Auxiliary AuthorSource SquareKit.Internal GraphArtifactEquality

def AtCall (s : Snapshot) (owner : Name) (p : Permit) (ps : List Permit) (es : List Entry) : Prop :=
  ∃ g ty t d x y v z,
    Requested owner [] es g ty t ∧ s owner = some (.defnInfo d) ∧
    supports false owner (.defnInfo d) = true ∧ Reflects g ty d.type ∧
    Resolves g [] t x ∧ CoreSyntax.Expr.ofLean d.value = some y ∧
    externalTo g p.helper = true ∧ select s p.helper = some v ∧ fromSource g v = true ∧
    Replaces p.helper v p.site none y z ∧ Auxiliary.Trace g s ps z x

theorem at_call {s : Snapshot} {owner : Name} {p : Permit} {ps : List Permit} {es : List Entry}
    (ok : atSite s owner (p :: ps) [] es = true) : AtCall s owner p ps es := by
  obtain ⟨g,ty,t,d,x,y,req,h,allow,r,u,b,proof⟩ := atSite_sound ok
  cases proof with
  | cons outside value permitted step rest =>
    exact ⟨g,ty,t,d,x,y,_,_,req,h,allow,r,u,b,outside,value,permitted,step,rest⟩

/-- Resolution commutes with optional navigation in the recovered source.
Missing paths remain possible. -/
theorem navigate {s : Snapshot} {owner : Name} {p : Permit} {ps : List Permit} {es : List Entry}
    (ok : atSite s owner (p :: ps) [] es = true) :
    ∃ g ty t x, Requested owner [] es g ty t ∧ Resolves g [] t x ∧
      (localTerm p.site [] t).bind (fun ⟨ys,u⟩ => resolve g ys u) = focus p.site x := by
  obtain ⟨g,ty,t,_,x,_,req,_,_,_,resolved,_⟩ := atSite_sound ok
  exact ⟨g,ty,t,x,req,resolved,lookup_resolves resolved (by simp) p.site⟩

/-- The labelled inputs are supplied by the observer. Distinct invocations
may agree at every field except the run identifier. -/
structure Context (Artifact : Type) where
  run : Nat
  source : Artifact
  generated : Artifact
  toolchain : Artifact
  options : List String
  providers : List (String × Artifact)
  loaded : Artifact
  owner : Name
  helper : Name
  site : List Side
  deriving DecidableEq

structure Observation (Artifact : Type) where
  context : Context Artifact
  ownerCommand : Nat
  helperCommand : Nat
  inCache : Bool

inductive Display where
  | together
  | earlier
  deriving DecidableEq

variable {Artifact : Type} [DecidableEq Artifact]

def explain (requested : Context Artifact) (event : Observation Artifact) : Option Display :=
  if requested = event.context then
    if event.helperCommand = event.ownerCommand then some .together
    else if event.helperCommand < event.ownerCommand then some .earlier else none
  else none

theorem bound {request : Context Artifact} {event : Observation Artifact} {answer : Display}
    (h : explain request event = some answer) :
    request = event.context ∧
      ((answer = .together ∧ event.helperCommand = event.ownerCommand) ∨
       (answer = .earlier ∧ event.helperCommand < event.ownerCommand)) := by
  unfold explain at h
  split at h
  next same =>
    refine ⟨same,?_⟩
    split at h
    next eq => cases h; exact .inl ⟨rfl,eq⟩
    split at h
    next lt => cases h; exact .inr ⟨rfl,lt⟩
    contradiction
  contradiction

theorem transplant (request : Context Artifact) (event : Observation Artifact)
    (bad : request ≠ event.context) : explain request event = none := by
  simp [explain,bad]

theorem arbitrary_claim (request : Context Artifact) (answer : Display) :
    ∃ event, explain request event = some answer := by
  cases answer with
  | together => exact ⟨⟨request,0,0,true⟩,by simp [explain]⟩
  | earlier => exact ⟨⟨request,1,0,false⟩,by simp [explain]⟩

end Explanation
