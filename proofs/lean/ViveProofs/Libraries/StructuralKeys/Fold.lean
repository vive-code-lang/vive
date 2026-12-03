-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Relation

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

def single (x : Value) (state : UInt64) : Slots := #[ref x,word state]

def Transform (p : Checked) (q : CheckedProc) (k : Plan) (f : Value → UInt64 → UInt64) :=
  ∀ pol m x, k.Ready x → ∀ state, ∃ fuel,
    Returns p pol fuel (Machine.frame q (single x state)) m true (single x (f x state)) m

abbrev Folding (p : Checked) (q : CheckedProc) (k : Plan) := Transform p q k k.fold
abbrev Hashing (p : Checked) (q : CheckedProc) (k : Plan) := Transform p q k (fun v _ => k.hash v)

namespace Fold

def post (x : Value) (after : UInt64) (m : Memory) : Post := fun ok fields t =>
  ok = true ∧ fields = single x after ∧ t = m

theorem runs (out : Produces p pol (Machine.frame q (single x r)) m (post x v m)) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (single x r)) m true (single x v) m := by
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := out
  exact ⟨fuel,ran⟩

def bank (x : Value) (state : UInt64) : Bank := (Bank.empty.set 0 (ref x)).put 1 state

theorem bank_eq (x : Value) (r : UInt64) (n : Nat) : single x r ++ Array.replicate n none = packed (n+2) (bank x r) := by
  apply Array.ext
  · simp [single]; omega
  intro i hi hj
  have room : i < n+2 := by simpa using hj
  suffices eq : (single x r ++ Array.replicate n none)[i]? = (packed (n+2) (bank x r))[i]? by
    simpa only [getElem?_pos (single x r ++ Array.replicate n none) i hi,
      getElem?_pos (packed (n+2) (bank x r)) i hj,Option.some.injEq] using eq
  rw [packed_get _ room]
  by_cases first : i < 2
  · rw [Array.getElem?_append_left (by exact first)]
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl
  rw [Array.getElem?_append_right (by change 2 ≤ i; omega)]
  simp [single,bank,Bank.set,Bank.put,Bank.empty,show 0 ≠ i by omega,show 1 ≠ i by omega,show i-2 < n by omega]

theorem out (x : Value) (r : UInt64) (n : Nat) : Prefix (single x r) (packed (n+2) (bank x r)) := by
  rw [←bank_eq]
  simp [Prefix]

theorem binary (site : q.code[pc]? = some (.step (.bin op dst left right) yes no))
    (x y : UInt64) (a : readArg (packed n s) left = .ok x) (b : readArg (packed n s) right = .ok y)
    (next : At p pol q n yes m (Bank.put s dst (op.eval x y)) P) : At p pol q n pc m s P := by
  refine At.write site dst (op.eval x y) ?_ next
  simp [runOp,a,b,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

private theorem updated (x y : UInt64) : IR.Bin.mul.eval (IR.Bin.xor.eval x y) factor = update x y := by
  unfold IR.Bin.eval update
  rfl

theorem override (s : Bank) (a b : UInt64) (i : Nat) : (s.put i a).put i b = s.put i b := by
  funext k
  by_cases eq : i = k <;> simp [Bank.put,Bank.set,eq]

theorem read {s : Bank} (ok : i < n) (a : UInt64) : readArg (packed n (s.put i a)) (.reg i) = .ok a := by
  simp [readArg,liveAt,packed_get _ ok,Bank.put,Bank.set,bind,pure,Except.bind,Except.pure]

theorem append (xor_ : q.code[pc]? = some (.step (.bin .xor 1 (.reg 1) (.reg src)) mid mid))
    (mul_ : q.code[mid]? = some (.step (.bin .mul 1 (.reg 1) (.lit factor)) dest dest))
    (room : 1 < n) (r a : UInt64) (l : readArg (packed n s) (.reg 1) = .ok r)
    (b : readArg (packed n s) (.reg src) = .ok a)
    (next : At p pol q n dest m (Bank.put s 1 (update r a)) P) : At p pol q n pc m s P := by
  refine binary xor_ r a l b ?_
  refine binary mul_ (IR.Bin.xor.eval r a) factor (read room _) rfl ?_
  rw [override,updated]
  exact next

def Sites (q : CheckedProc) (name : String) (loan i pc cleanup refused : Nat) :=
  q.code[pc]? = some (.step (.borrow loan 0 ⟨true,[i]⟩) (pc+1) (pc+1)) ∧
  q.code[pc+1]? = some (.step (.call name [] [loan,1] []) cleanup refused) ∧
  q.code[cleanup]? = some (.step (.endLoans [loan]) (pc+2) (pc+2))

instance [DecidableEq Instr] : Decidable (Sites q name loan i pc cleanup refused) := by
  unfold Sites; infer_instance

private def borrowed (x : Value) (r : UInt64) (i loan : Nat) := (bank x r).set loan (ref (Keys.Field x i))

private theorem send (bound : 2 ≤ loan) (room : loan < n+2) (x : Value) (r : UInt64) (i : Nat) :
    ([loan,1].map fun j => (packed (n+2) (borrowed x r i loan))[j]!).toArray = single (Keys.Field x i) r := by
  simp only [List.map_cons,List.map_nil,Keys.packed_at room,Keys.packed_at (show 1 < n+2 by omega)]
  simp [borrowed,Bank.set,show loan ≠ 1 by omega,bank,Bank.put,single]

private theorem changed (bound : 2 ≤ loan) (x : Value) (r t : UInt64) (i : Nat) :
    (borrowed x r i loan).put 1 t = borrowed x t i loan := by
  funext j
  by_cases h : j = 1
  · subst j; simp [borrowed,bank,Bank.put,Bank.set,show loan ≠ 1 by omega]
  · simp [borrowed,bank,Bank.put,Bank.set,Ne.symm h]

private theorem clear (bound : 2 ≤ loan) (x : Value) (r : UInt64) (i : Nat) :
    (borrowed x r i loan).set loan none = bank x r := by
  funext j
  by_cases h : loan = j
  · subst j; simp [borrowed,bank,Bank.put,Bank.empty,Bank.set,show 0 ≠ loan by omega,show 1 ≠ loan by omega]
  · simp [borrowed,Bank.set,h]

def Cursor (p : Checked) (q : CheckedProc) (n pc : Nat) (k : Plan) :=
  ∀ pol m x, k.Ready x → ∀ state, At p pol q (n+2) pc m (bank x state) (post x (k.fold x state) m)

variable {pc : Nat}

theorem Cursor.empty (last : q.code[pc]? = some (.ret true)) : Cursor p q n pc .empty := by
  intro pol m x _ state
  exact At.finish last (single x state) (out ..) ⟨rfl,rfl,rfl⟩

theorem Cursor.cons (t : Target p) (sites : Sites q t.name loan i pc cleanup refused)
    (bound : 2 ≤ loan) (room : loan < n+2) (step_ : Folding p t.proc part)
    (more : Cursor p q n (pc+2) rest) : Cursor p q n pc (.field i part rest) := by
  intro pol m x val state
  let field := Keys.Field x i
  let mid := part.fold field state
  simp only [Plan.fold,Plan.stream,List.foldl_append]
  let P := post x (rest.fold x mid) m
  refine Keys.take sites.1 val.1 ?_ ?_
  · rw [packed_get _ (by omega)]; rfl
  change At p pol q (n+2) (pc+1) m (borrowed x state i loan) P
  obtain ⟨fuel,ran⟩ := step_ pol m field val.2.1 state
  have new := send bound room x mid i
  rw [←changed bound x state mid] at new
  refine At.call t sites.2.1 (·.put 1 mid) ran (send bound room x state i)
    (by exact Nat.le_refl 2) (restore_set (by simp) new) ?_
  change At p pol q (n+2) cleanup m ((borrowed x state i loan).put 1 mid) P
  rw [changed bound]
  refine At.clear sites.2.2 loan ?_ ?_
  · simp [runOp,pure,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  rw [clear bound]
  exact more pol m x val.2.2 mid

theorem Cursor.folding (walk : Cursor p q n 0 k) (locals : VacantLocals q n) : Folding p q k := by
  intro pol m x valid state
  apply runs
  simp only [Machine.frame,entry_vacant_locals locals,bank_eq]
  exact walk pol m x valid state

end Fold

end ViveProofs.Libraries.StructuralKeys
