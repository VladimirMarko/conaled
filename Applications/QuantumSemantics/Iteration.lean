import Applications.QuantumSemantics.Recovery
import Applications.QuantumSemantics.Copy

/-! Composition on correlated inputs, and the path semantics of iterated encryption. -/

namespace QuantumSemantics
open Matrix Channel
open scoped Kronecker ComplexOrder
noncomputable section

namespace Channel
variable {A B E R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [Fintype R] [DecidableEq R]

/-- One unnormalized branch on the reference. -/
def localBranch (M : Operator R) (ρ : Operator (A × R)) : Operator (A × R) :=
  conjugate (1 ⊗ₖ M) ρ

theorem intertwine (c : Channel A B E) (M : Operator R) (ρ : Operator (A × R)) :
    c.extend.run (localBranch M ρ) = localBranch M (c.extend.run ρ) := by
  simp only [localBranch, conjugate, run, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  have h : (c.extend (R := R)).op e * (1 ⊗ₖ M) =
      (1 ⊗ₖ M) * (c.extend (R := R)).op e := by
    simp [extend, ← mul_kronecker_mul]
  have hh := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul] at hh
  simp only [Matrix.mul_assoc]
  rw [hh, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

def swap (ρ : Operator (A × R)) : Operator (R × A) :=
  ρ.submatrix Prod.swap Prod.swap

omit [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] in
theorem swap_swap (ρ : Operator (A × R)) : swap (swap ρ) = ρ := rfl

omit [DecidableEq B] in
/-- Tracing all outputs of an off-path channel is equivalent to tracing its
input, even on a correlated state. -/
theorem trace_sibling (c : Channel A B E) (ρ : Operator (A × R)) (i j : R) :
    (block (c.extend.run ρ) i j).trace = (block ρ i j).trace := by
  rw [block_extend, trace_run]

end Channel

namespace Encryption
variable {n m : ℕ} {p : Port n} {q : Port m} {R : Type} [Fintype R] [DecidableEq R]

theorem recover_ref (h : Valid p) (ρ : Operator (Bit × R)) :
    (decode h).extend.run ((access p).extend.run ρ) = ρ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have he := block_extend (decode h) ((access p).extend.run ρ) i j
  rw [block_extend (access p), recover] at he
  exact congrFun (congrFun he a) b

theorem instrument (h : Valid p) {k : ℕ} (M : Measurement R k) (ρ : Operator (Bit × R)) :
    (fun i => (decode h).extend.run (localBranch (M.kraus i) ((access p).extend.run ρ))) =
    fun i => localBranch (M.kraus i) ρ := by
  funext i
  rw [intertwine, recover_ref]

theorem serial (h : Valid p) (g : Valid q) (ρ : Operator (Bit × R)) :
    (decode g).extend.run ((access q).extend.run
      ((decode h).extend.run ((access p).extend.run ρ))) = ρ := by
  rw [recover_ref, recover_ref]

/-- Both packets exist before either decoding begins. -/
def parallel (p : Port n) (q : Port m) (ρ : Operator (Bit × Bit)) :
    Operator ((Bit × Word m) × (Bit × Word n)) :=
  (access q).extend.run (swap ((access p).extend.run ρ))

theorem parallel_recovery (h : Valid p) (g : Valid q) (ρ : Operator (Bit × Bit)) :
    (decode h).extend.run (swap ((decode g).extend.run (parallel p q ρ))) = ρ := by
  rw [parallel, recover_ref, swap_swap, recover_ref]

theorem no_two_outputs {E : Type} [Fintype E]
    (d : Channel (Word n × Word n) (Bit × Bit) E) (u v : Bit → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hne : 0 < (star u ⬝ᵥ v) * (star v ⬝ᵥ u))
    (hd : (star u ⬝ᵥ v) * (star v ⬝ᵥ u) < 1)
    (cu : d.run ((encode n).run (Copy.projector u)) = Copy.projector u ⊗ₖ Copy.projector u)
    (cv : d.run ((encode n).run (Copy.projector v)) = Copy.projector v ⊗ₖ Copy.projector v) :
    False :=
  Copy.no_cloning (d.comp (encode n)) u v hu hv hne hd
    ((run_comp d (encode n) _).trans cu) ((run_comp d (encode n) _).trans cv)

/-- Width n+1 Bell pairs. None selects A in the even-width variant. -/
abbrev Choice (n : ℕ) := Option (Fin (n+1))

def port : Choice n → Port (n+1)
  | none => Equiv.refl _
  | some j => signal j

theorem valid_port (hn : Even (n+1)) (j : Choice n) : Valid (port j) := by
  cases j with
  | none => exact original_unitary hn
  | some k => exact signal_unitary k

/-- Paths list the root choice first. Each edge retains the next selected
qubit and adds a key to the stack. All older keys are untouched references. -/
abbrev Path (n d : ℕ) := Fin d → Choice n
abbrev Keys (n d : ℕ) := Fin d → Word (n+1)

/-- One encoder call per internal node, each allocating n+1 Bell pairs. -/
def calls (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 1 + (n+2) * calls n d

theorem leaves (n d : ℕ) : Fintype.card (Path n d) = (n+2)^d := by
  simp [Path, Choice]

theorem allocated_keys (n d : ℕ) :
    (n+1) * calls n d + 1 = Fintype.card (Path n d) := by
  rw [leaves]
  induction d with
  | zero => simp [calls]
  | succ d ih => rw [calls, pow_succ, ← ih]; ring

theorem path_key_bits (n d : ℕ) :
    Fintype.card (Fin d × Fin (n+1)) = (n+1) * d := by
  simp [Nat.mul_comm]

/-- A finite isometry retaining every output wire. -/
structure Circuit (A : Type) [Fintype A] [DecidableEq A] where
  Out : Type
  finite : Fintype Out
  matrix : Matrix Out A ℂ
  iso : letI := finite; matrixᴴ * matrix = 1
  gates : ℕ

attribute [instance] Circuit.finite

def copies (k : ℕ) (c : Circuit Bit) : Circuit (Word k) where
  Out := Fin k → c.Out
  finite := inferInstance
  matrix := Matrix.of fun y a => ∏ i, c.matrix (y i) (a i)
  iso := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => star (c.matrix j (a i)) * c.matrix j (b i))]
    change (∏ i, (c.matrixᴴ * c.matrix) (a i) (b i)) = _
    rw [c.iso]
    exact congrFun (congrFun (power_one k) a) b
  gates := k * c.gates

/-- All children are expanded in parallel, leaving the node's own key idle. -/
def tree (n : ℕ) : ℕ → Circuit Bit
  | 0 => ⟨Bit, inferInstance, 1, by simp, 0⟩
  | d+1 =>
    let child := tree n d
    let siblings := copies (n+1) child
    let layer := (child.matrix ⊗ₖ siblings.matrix) ⊗ₖ (1 : Operator (Word (n+1)))
    { Out := (child.Out × siblings.Out) × Word (n+1)
      finite := inferInstance
      matrix := layer * prepare (n+1)
      iso := by
        have h : layerᴴ * layer = 1 := by
          simp only [layer, conjTranspose_kronecker, ← mul_kronecker_mul, child.iso,
            siblings.iso, conjTranspose_one, Matrix.one_mul, one_kronecker_one]
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc layerᴴ, h,
          Matrix.one_mul, prepare_iso]
      gates := 1 + child.gates + siblings.gates }

theorem tree_calls (n d : ℕ) : (tree n d).gates = calls n d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change 1 + (tree n d).gates + (n+1) * (tree n d).gates = _
    rw [ih, calls]
    ring

/-- Evolve the coherent environment by an isometry before tracing it. -/
def branch {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    [DecidableEq E] (c : Channel A B E) (s : Circuit E) (y : s.Out) : Matrix B A ℂ :=
  ∑ t, s.matrix y t • c.op t

theorem trace_forest {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    [DecidableEq E] (c : Channel A B E) (s : Circuit E) (ρ : Operator A) :
    ∑ y, branch c s y * ρ * (branch c s y)ᴴ = c.run ρ := by
  simp only [branch, Matrix.sum_mul, conjTranspose_sum, Matrix.mul_sum, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  have h (u : E) : ∑ y, star (s.matrix y t) * s.matrix y u =
      (1 : Operator E) t u := congrFun (congrFun s.iso t) u
  simp_rw [← Finset.sum_smul, h]
  simp [Matrix.one_apply]

/-- Count all leaf qubits, all allocated key bits and one reference qubit. -/
theorem tree_width (n d : ℕ) :
    Fintype.card (Path n d) + (n+1) * (tree n d).gates + 1 = 2 * (n+2)^d := by
  rw [tree_calls, add_assoc, allocated_keys, leaves, two_mul]

/-- The same swap acts on input bits and on whole child registers. -/
def rearrange (j : Choice n) (T : Type) :
    Equiv.Perm (T × (Fin (n+1) → T)) :=
  match j with
  | none => Equiv.refl _
  | some i =>
    let e := Equiv.prodCongr (Equiv.refl T) (Fin.insertNthEquiv (fun _ => T) i).symm
    let a := Equiv.prodAssoc T T (Fin n → T)
    e.trans (a.symm.trans ((Equiv.prodCongr (Equiv.prodComm T T) (Equiv.refl _)).trans
      (a.trans e.symm)))

theorem layer_swap (j : Choice n) (c : Circuit Bit)
    (y : c.Out × (Fin (n+1) → c.Out)) (a : Bit × Word (n+1)) :
    (c.matrix ⊗ₖ (copies (n+1) c).matrix) (rearrange j c.Out y) (port j a) =
      (c.matrix ⊗ₖ (copies (n+1) c).matrix) y a := by
  cases j with
  | none => rfl
  | some i =>
    obtain ⟨r,t⟩ := y
    obtain ⟨b,s⟩ := a
    obtain ⟨⟨v,w⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ => c.Out) i).surjective t
    obtain ⟨⟨u,k⟩,rfl⟩ := (join i).surjective s
    simp [rearrange, port, signal, copies, kroneckerMap_apply]
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove
      (fun l => c.matrix (i.insertNth (α := fun _ => c.Out) v w l) (join i (u,k) l)) i]
    simp [join]
    ring

def grow (n : ℕ) (c : Circuit Bit) :=
  ((c.matrix ⊗ₖ (copies (n+1) c).matrix) ⊗ₖ (1 : Operator (Word (n+1)))) * prepare (n+1)

def pick (j : Choice n) (c : Circuit Bit) (e : Fin (n+1) → c.Out)
    (x : c.Out × Word (n+1)) :=
  (rearrange j c.Out (x.1,e), x.2)

theorem slice (j : Choice n) (c : Circuit Bit) (e : Fin (n+1) → c.Out) :
    (grow n c).submatrix (pick j c e) id =
      (c.matrix ⊗ₖ (1 : Operator (Word (n+1)))) *
        branch (access (port j)) (copies (n+1) c) e := by
  ext ⟨y,k⟩ b
  change grow n c (rearrange j c.Out (y,e),k) b = _
  rw [grow, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodCongr (port j) (Equiv.refl (Word (n+1))))]
  simp only [Prod.map_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [layer_swap]
  simp only [branch, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  change c.matrix y x * (copies (n+1) c).matrix e t * _ = _
  rw [mul_assoc]
  rfl

def evolve {T : Type} (V : Matrix T Bit ℂ) (ρ : Qubit.Q) := V * ρ * Vᴴ

def peel (j : Choice n) (c : Circuit Bit)
    (ρ : Operator ((c.Out × (Fin (n+1) → c.Out)) × Word (n+1))) :
    Operator (c.Out × Word (n+1)) :=
  ∑ e, ρ.submatrix (pick j c e) (pick j c e)

theorem evolve_sub {T Y : Type} (V : Matrix T Bit ℂ) (ρ : Qubit.Q) (f : Y → T) :
    (evolve V ρ).submatrix f f = V.submatrix f id * ρ * (V.submatrix f id)ᴴ := by
  ext
  simp [evolve, Matrix.mul_apply, conjTranspose_apply]

theorem peel_grow (j : Choice n) (c : Circuit Bit) (ρ : Qubit.Q) :
    peel j c (evolve (grow n c) ρ) =
      let V := c.matrix ⊗ₖ (1 : Operator (Word (n+1)))
      V * (access (port j)).run ρ * Vᴴ := by
  dsimp only
  rw [← trace_forest _ (copies (n+1) c), Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  have h := slice j c e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.symm]
  rw [Matrix.mul_assoc _ _ (_ ⊗ₖ _)ᴴ, ← conjTranspose_mul, ← h]
  exact evolve_sub _ _ _

def liftBlocks {A B T : Type} (f : Operator A → Operator B) (ρ : Operator (A × T)) :
    Operator (B × T) := Matrix.of fun x y => f (block ρ x.2 y.2) x.1 y.1

theorem block_evolve {Y T : Type} [Fintype T] [DecidableEq T] (V : Matrix Y Bit ℂ)
    (ρ : Operator (Bit × T)) (a b : T) :
    block ((V ⊗ₖ 1) * ρ * (V ⊗ₖ (1 : Operator T))ᴴ) a b =
      evolve V (block ρ a b) := by
  ext
  simp [block, evolve, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ)]

abbrev Packet (n d : ℕ) := Bit × Keys n d

def pack (n d : ℕ) : Packet n d × Word (n+1) ≃ Packet n (d+1) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Word (n+1)))))

def selectTree : {d : ℕ} → Path n d → Operator (tree n d).Out → Operator (Packet n d)
  | 0, _, ρ => ρ.submatrix Prod.fst Prod.fst
  | d+1, path, ρ =>
    let rest := selectTree (fun i : Fin d => path i.succ)
    (liftBlocks rest (peel (path 0) (tree n d) ρ)).submatrix (pack n d).symm (pack n d).symm

def nest : {d : ℕ} → Path n d → Qubit.Q → Operator (Packet n d)
  | 0, _, ρ => ρ.submatrix Prod.fst Prod.fst
  | d+1, path, ρ =>
    let rest := nest (fun i : Fin d => path i.succ)
    (liftBlocks rest ((access (port (path 0))).run ρ)).submatrix (pack n d).symm (pack n d).symm

def unwind (hn : Even (n+1)) : {d : ℕ} → Path n d → Operator (Packet n d) → Qubit.Q
  | 0, _, ρ => ρ.submatrix (·,Fin.elim0) (·,Fin.elim0)
  | d+1, path, ρ =>
    let rest := unwind hn (fun i : Fin d => path i.succ)
    (decode (valid_port hn (path 0))).run
      (liftBlocks rest (ρ.submatrix (pack n d) (pack n d)))

theorem prune {d : ℕ} (path : Path n d) (ρ : Qubit.Q) :
    selectTree path (evolve (tree n d).matrix ρ) = nest path ρ := by
  induction d generalizing ρ with
  | zero =>
    change (evolve (1 : Qubit.Q) ρ).submatrix Prod.fst Prod.fst = ρ.submatrix Prod.fst Prod.fst
    simp [evolve]
  | succ d ih =>
    rw [selectTree, nest]
    have h := peel_grow (path 0) (tree n d) ρ
    erw [h]
    congr 1
    ext
    simp only [liftBlocks, of_apply, block_evolve, ih]

theorem nested_recovery (hn : Even (n+1)) {d : ℕ} (path : Path n d) (ρ : Qubit.Q) :
    unwind hn path (nest path ρ) = ρ := by
  induction d generalizing ρ with
  | zero => rfl
  | succ d ih =>
    rw [nest, unwind]
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have h : ∀ σ : Operator (Bit × Word (n+1)),
        liftBlocks (unwind hn (fun i : Fin d => path i.succ))
          (liftBlocks (nest (fun i : Fin d => path i.succ)) σ) = σ := by
      intro σ
      ext ⟨a,i⟩ ⟨b,j⟩
      exact congrFun (congrFun (ih _ (block σ i j)) a) b
    rw [h, recover]

/-- One common encoded tree, with no path parameter. -/
def whole (n d : ℕ) (ρ : Operator (Bit × R)) : Operator ((tree n d).Out × R) :=
  let V := (tree n d).matrix ⊗ₖ (1 : Operator R)
  V * ρ * Vᴴ

theorem tree_marginal {d : ℕ} (path : Path n d) (ρ : Operator (Bit × R)) :
    liftBlocks (selectTree path) (whole n d ρ) = liftBlocks (nest path) ρ := by
  ext
  simp only [whole, liftBlocks, of_apply, block_evolve, prune]

theorem tree_recovery (hn : Even (n+1)) {d : ℕ} (path : Path n d)
    (ρ : Operator (Bit × R)) :
    liftBlocks (unwind hn path) (liftBlocks (selectTree path) (whole n d ρ)) = ρ := by
  rw [tree_marginal]
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (nested_recovery hn path (block ρ i j)) a) b

end Encryption
end
end QuantumSemantics
