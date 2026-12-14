import Examples.TheorySource

/-! Total assignments for the finite theory reader. The rows preserve vocabulary order. -/
namespace SquareKit.FiniteTheory
open FirstOrderCompiler

def Arity.position (n : Nat) : (a : Arity) → Val (Value n) a.input ≃ Fin (a.width (n+1))
  | .nullary => ⟨fun _ => (0 : Fin 1),fun _ => (),fun _ => rfl,fun i => Subsingleton.elim (α := Fin 1) _ i⟩
  | .unary => Equiv.refl _
  | .binary => finProdFinEquiv

theorem Arity.position_column (n : Nat) (a : Arity) (x : Val (Value n) a.input) :
    (a.position n x).val = column (n := n) a x := by
  cases a with
  | nullary | unary => rfl
  | binary =>
    change Fin (n+1) × Fin (n+1) at x
    change (finProdFinEquiv x).val = x.1.val * (n+1) + x.2.val
    rw [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]

variable {σ : Vocabulary} {n : Nat}

abbrev Assignment (σ : Vocabulary) (n : Nat) :=
  (s : {s // s ∈ σ}) → Val (Value n) s.val.arity.input → Value n

def UniqueNames (σ : Vocabulary) : Prop := (σ.map Symbol.name).Nodup

namespace Assignment

def pack (a : Arity) (f : Val (Value n) a.input → Value n) :=
  List.ofFn fun i => f ((a.position n).symm i)

theorem pack_get (a : Arity) (f : Val (Value n) a.input → Value n) (x : Val (Value n) a.input) :
    (pack a f)[column (n := n) a x]? = some (f x) := by
  rw [← a.position_column,pack,List.getElem?_ofFn,dite_eq_left (a.position n x).isLt]
  exact congrArg (fun v => some (f v)) ((a.position n).symm_apply_apply x)

def encode (f : Assignment σ n) : Model n :=
  σ.attach.map fun s => (s.val.name,pack s.val.arity (f s))

def readBack (M : Model n) : Assignment σ n := fun s => applyTable M s.val

theorem keys (f : Assignment σ n) : (encode f).map Prod.fst = σ.map Symbol.name := by
  simp [encode,Function.comp_def]

theorem lookup {M : Model n} (h : (M.map Prod.fst).Nodup) {name : String} {vs : List (Value n)}
    (m : (name,vs) ∈ M) : M.lookup name = some vs := by
  induction M with
  | nil => simp at m
  | cons p t ih =>
    obtain ⟨k,r⟩ := p
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp m with e | e
    · cases e; simp
    · have ne : name ≠ k := fun eq => u (List.mem_map.mpr ⟨_,e,eq⟩)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
      exact ih v e

theorem read_encode (h : UniqueNames σ) (f : Assignment σ n) :
    readBack (encode f) = f := by
  funext s x
  have unique : ((encode f).map Prod.fst).Nodup := by rw [keys]; exact h
  have m : (s.val.name,pack s.val.arity (f s)) ∈ encode f :=
    List.mem_map.mpr ⟨s,List.mem_attach _ _,rfl⟩
  rw [readBack,applyTable,lookup unique m]
  simp only [Option.getD_some,pack_get]

end Assignment

def Complete (σ : Vocabulary) (m : Model n) : Prop :=
  m.map (fun row => (row.1,row.2.length)) =
    σ.map (fun s => (s.name,s.arity.width (n+1)))

namespace Assignment

theorem complete (f : Assignment σ n) : Complete σ (encode f) := by
  simp [Complete,encode,pack,Function.comp_def]

theorem unpack_row (s : Symbol) (vs : List (Value n)) (M : Model n)
    (h : M.lookup s.name = some vs) (w : vs.length = s.arity.width (n+1)) :
    pack s.arity (applyTable M s) = vs := by
  apply List.ext_getElem
  · simp [pack,w]
  intro i hi hv
  have b : i < s.arity.width (n+1) := w ▸ hv
  let j : Fin (s.arity.width (n+1)) := ⟨i,b⟩
  have col : column (n := n) s.arity ((s.arity.position n).symm j) = i := by
    rw [← s.arity.position_column,(s.arity.position n).apply_symm_apply]
  simp only [pack,List.getElem_ofFn,applyTable,h,Option.getD_some]
  rw [col,List.getElem?_eq_getElem hv]
  rfl

theorem encode_read (h : UniqueNames σ) (M : Model n) (k : Complete σ M) :
    encode (readBack M : Assignment σ n) = M := by
  let f := (readBack M : Assignment σ n)
  have key : M.map Prod.fst = σ.map Symbol.name :=
    by simpa [Function.comp_def] using congrArg (List.map Prod.fst) k
  have nd : (M.map Prod.fst).Nodup := key.symm ▸ h
  have eq : (encode f).map Prod.fst = M.map Prod.fst := (keys f).trans key.symm
  apply List.ext_getElem
  · simpa using congrArg List.length eq
  intro i hi hv
  have a : i < σ.attach.length := by simpa [encode] using hi
  let u := σ.attach[i]
  have keypos : (M[i].1,M[i].2.length) = (u.val.name,u.val.arity.width (n+1)) := by
    have aux : M.map (fun row => (row.1,row.2.length)) =
        σ.attach.map (fun s => (s.val.name,s.val.arity.width (n+1))) := by
      simpa [Complete] using k
    have z := congrArg (fun xs => xs[i]?) aux
    simp only [List.getElem?_map,List.getElem?_eq_getElem hv,List.getElem?_eq_getElem a,Option.map_some] at z
    exact Option.some.inj z
  obtain ⟨p,q⟩ := Prod.mk.inj keypos
  have l : M.lookup u.val.name = some M[i].2 := by
    rw [← p]
    exact lookup nd (by simp)
  simp only [encode,List.getElem_map]
  exact Prod.ext p.symm (unpack_row u.val _ M l q)

def equiv (u : UniqueNames σ) : Assignment σ n ≃ {M : Model n // Complete σ M} where
  toFun f := ⟨encode f,complete f⟩
  invFun M := readBack M.val
  left_inv := read_encode u
  right_inv M := Subtype.ext (encode_read u M.val M.property)

end Assignment
end SquareKit.FiniteTheory
