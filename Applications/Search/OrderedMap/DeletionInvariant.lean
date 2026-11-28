import Applications.Search.OrderedMap.Invariant
import Applications.Search.OrderedMap.DeletionInterface

/-!
# Validity-relative optional deletion

The six grouped laws adapt FDSA Figure 6.2 (`Map_Specs.thy`, Isabelle revision
`f86f290225eebcc52c1ae7dba2e098f405f51c21`) through donor
`20a5b5537a704be016d09e4eb31db0dad8a12d61`, `Applications/Collections/Map.lean`.
They require neither decidable keys nor finite support. The subtype bridge
connects this presentation to the existing independently observed map laws.

ISABELLE COPYRIGHT NOTICE, LICENCE AND DISCLAIMER.

Copyright (c) 1986-2026,
  University of Cambridge,
  Technische Universitaet Muenchen,
  and contributors.

All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

* Redistributions of source code must retain the above copyright notice,
  this list of conditions and the following disclaimer.
* Redistributions in binary form must reproduce the above copyright notice,
  this list of conditions and the following disclaimer in the documentation
  and/or other materials provided with the distribution.
* Neither the name of the University of Cambridge or the Technische
  Universitaet Muenchen nor the names of their contributors may be used to
  endorse or promote products derived from this software without specific
  prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
POSSIBILITY OF SUCH DAMAGE.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Search.OrderedMap
universe u v w
variable {κ : Type u} {ν : Type v} {M : Type w}

/-- Lookup is the observer; each mutation groups its selected and unaffected keys. -/
structure ValidDeleteLaws (ops : DeleteOps κ ν M) (Valid : M → Prop) : Prop where
  empty_lookup : ∀ key, ops.lookup key ops.empty = none
  empty_valid : Valid ops.empty
  bind_lookup : ∀ key value m, Valid m →
    ops.lookup key (ops.bind key value m) = some value ∧
      ∀ query, query ≠ key → ops.lookup query (ops.bind key value m) = ops.lookup query m
  bind_valid : ∀ key value m, Valid m → Valid (ops.bind key value m)
  delete_lookup : ∀ key m, Valid m →
    ops.lookup key (ops.delete key m) = none ∧
      ∀ query, query ≠ key → ops.lookup query (ops.delete key m) = ops.lookup query m
  delete_valid : ∀ key m, Valid m → Valid (ops.delete key m)

def DeleteOps.restrict (ops : DeleteOps κ ν M) (Valid : M → Prop)
    (he : Valid ops.empty)
    (hb : ∀ key value m, Valid m → Valid (ops.bind key value m))
    (hd : ∀ key m, Valid m → Valid (ops.delete key m)) :
    DeleteOps κ ν {m // Valid m} where
  toOps := ops.toOps.restrict Valid he hb
  delete key m := ⟨ops.delete key m.1, hd key m.1 m.2⟩

namespace ValidDeleteLaws
variable {ops : DeleteOps κ ν M} {Valid : M → Prop}

theorem lookup_bind_same (h : ValidDeleteLaws ops Valid)
    (key : κ) (value : ν) {m : M} (hm : Valid m) :
    ops.lookup key (ops.bind key value m) = some value :=
  (h.bind_lookup key value m hm).1

theorem lookup_bind_ne (h : ValidDeleteLaws ops Valid)
    (key : κ) (value : ν) {m : M} (hm : Valid m) (query : κ) (hne : query ≠ key) :
    ops.lookup query (ops.bind key value m) = ops.lookup query m :=
  (h.bind_lookup key value m hm).2 query hne

theorem lookup_delete_same (h : ValidDeleteLaws ops Valid)
    (key : κ) {m : M} (hm : Valid m) :
    ops.lookup key (ops.delete key m) = none :=
  (h.delete_lookup key m hm).1

theorem lookup_delete_ne (h : ValidDeleteLaws ops Valid)
    (key : κ) {m : M} (hm : Valid m) (query : κ) (hne : query ≠ key) :
    ops.lookup query (ops.delete key m) = ops.lookup query m :=
  (h.delete_lookup key m hm).2 query hne

theorem lookup_bind (h : ValidDeleteLaws ops Valid) [DecidableEq κ]
    (key : κ) (value : ν) {m : M} (hm : Valid m) :
    (fun query => ops.lookup query (ops.bind key value m)) =
      write key value (fun query => ops.lookup query m) := by
  funext query
  by_cases hq : query = key
  · subst query
    simpa [write] using (h.bind_lookup key value m hm).1
  · simpa [write, hq] using (h.bind_lookup key value m hm).2 query hq

theorem lookup_delete (h : ValidDeleteLaws ops Valid) [DecidableEq κ]
    (key : κ) {m : M} (hm : Valid m) :
    (fun query => ops.lookup query (ops.delete key m)) =
      erase key (fun query => ops.lookup query m) := by
  funext query
  by_cases hq : query = key
  · subst query
    simpa [erase] using (h.delete_lookup key m hm).1
  · simpa [erase, hq] using (h.delete_lookup key m hm).2 query hq

/-- A separate decoder only needs agreement on valid states. -/
theorem restrict [DecidableEq κ] (h : ValidDeleteLaws ops Valid)
    (observe : M → Meaning κ ν)
    (agreement : ∀ key m, Valid m → ops.lookup key m = observe m key) :
    DeleteLaws (ops.restrict Valid h.empty_valid h.bind_valid h.delete_valid)
      (fun m => observe m.1) := by
  have obs (m : M) (hm : Valid m) :
      observe m = fun key => ops.lookup key m :=
    funext fun key => (agreement key m hm).symm
  refine ⟨Laws.of_valid h.empty_valid h.bind_valid ?_ ?_ agreement, ?_⟩
  · rw [obs _ h.empty_valid]
    exact funext h.empty_lookup
  · intro key value m hm
    rw [obs _ (h.bind_valid key value m hm), obs m hm]
    exact h.lookup_bind key value hm
  · intro key m
    change observe (ops.delete key m.1) = erase key (observe m.1)
    rw [obs _ (h.delete_valid key m.1 m.2), obs _ m.2]
    exact h.lookup_delete key m.2

end ValidDeleteLaws

/-- With closure fixed, the two presentations have exactly the same semantics.
The observer agreement is part of the existing laws, not a raw-state axiom. -/
theorem DeleteLaws.restrict_iff [DecidableEq κ] (ops : DeleteOps κ ν M)
    (Valid : M → Prop) (observe : M → Meaning κ ν)
    (he : Valid ops.empty)
    (hb : ∀ key value m, Valid m → Valid (ops.bind key value m))
    (hd : ∀ key m, Valid m → Valid (ops.delete key m)) :
    DeleteLaws (ops.restrict Valid he hb hd) (fun m => observe m.1) ↔
      ValidDeleteLaws ops Valid ∧
        (∀ key m, Valid m → ops.lookup key m = observe m key) := by
  constructor
  · intro h
    have agree : ∀ key m, Valid m → ops.lookup key m = observe m key :=
      fun key m hm => h.lookup key ⟨m, hm⟩
    refine ⟨⟨?_, he, ?_, hb, ?_, hd⟩, agree⟩
    · intro key
      rw [agree key ops.empty he]
      exact congrFun h.empty key
    · intro key value m hm
      have eqn := h.bind key value ⟨m, hm⟩
      change observe (ops.bind key value m) = write key value (observe m) at eqn
      constructor
      · rw [agree _ _ (hb key value m hm), eqn]
        simp [write]
      · intro query hq
        rw [agree _ _ (hb key value m hm), eqn, agree query m hm]
        simp [write, hq]
    · intro key m hm
      have eqn := h.delete key ⟨m, hm⟩
      change observe (ops.delete key m) = erase key (observe m) at eqn
      constructor
      · rw [agree _ _ (hd key m hm), eqn]
        simp [erase]
      · intro query hq
        rw [agree _ _ (hd key m hm), eqn, agree query m hm]
        simp [erase, hq]
  · rintro ⟨h, agree⟩
    exact h.restrict observe agree

/-- Existing total realizations need no second proof of their mutation laws. -/
theorem DeleteLaws.valid [DecidableEq κ] {ops : DeleteOps κ ν M}
    {observe : M → Meaning κ ν} (h : DeleteLaws ops observe) :
    ValidDeleteLaws ops (fun _ => True) := by
  apply ((DeleteLaws.restrict_iff ops (fun _ => True) observe
    True.intro (fun _ _ _ _ => True.intro) (fun _ _ _ => True.intro)).1 ?_).1
  exact ⟨⟨h.empty, fun key value m => h.bind key value m.1,
    fun key m => h.lookup key m.1⟩, fun key m => h.delete key m.1⟩

end Search.OrderedMap
