-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Slots

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Keys

def firstLoan (base : Nat) := base+3
def secondLoan (base : Nat) := base+4

def withLoans (base i : Nat) (x y : Value) :=
  ((Words.bank x y 1).set (firstLoan base) (ref (Field x i))).set (secondLoan base) (ref (Field y i))

def taking (base : Nat) := [firstLoan base,secondLoan base,2]

def returned (base i : Nat) (x y : Value) (r : UInt64) := (withLoans base i x y).put 2 r

theorem initialized (x y : Value) : (Words.bank x y 1).put 2 1 = Words.bank x y 1 := by
  funext k
  by_cases h : 2 = k <;> simp [Words.bank,Bank.put,Bank.set,h]

theorem kept (base i : Nat) (x y : Value) : returned base i x y 1 = withLoans base i x y := by
  funext k
  by_cases h : k = 2
  · subst k; simp [returned,withLoans,firstLoan,secondLoan,Words.bank,Bank.put,Bank.set]
  simp [returned,Bank.put,Bank.set,Ne.symm h]

theorem taken (room : base+1 < n) :
    ((taking base).map (fun k => (packed (n+3) (returned base i x y r))[k]!)).toArray =
      pair (Field x i) (Field y i) r := by
  have left : firstLoan base < n+3 := by unfold firstLoan; omega
  have right : secondLoan base < n+3 := by unfold secondLoan; omega
  have tag : 2 < n+3 := by omega
  simp only [taking,List.map_cons,List.map_nil,packed_at left,packed_at right,packed_at tag]
  simp [pair,returned,withLoans,firstLoan,secondLoan,Bank.put,Bank.set]

theorem unloan (x y : Value) (r : UInt64) (base i : Nat) :
    ((returned base i x y r).set (firstLoan base) none).set (secondLoan base) none = Words.bank x y r := by
  funext k
  by_cases a : firstLoan base = k
  · subst k
    simp [returned,withLoans,firstLoan,secondLoan,Words.bank,Bank.set,Bank.put,Bank.empty]
  by_cases b : secondLoan base = k
  · subst k
    simp [secondLoan,Words.bank,Bank.set,Bank.put,Bank.empty]
  simp [returned,withLoans,Words.bank,Bank.set,Bank.put,a,b]
  split <;> rfl

/-- Instruction sites of one projected key. The call returns to the
    cleanup block; equality continues with the next declared key. -/
def Sites (q : CheckedProc) (name : String) (base field pc cleanup rejected last : Nat) :=
  let left := firstLoan base
  let right := secondLoan base
  q.code[pc]? = some (.step (.borrow left 0 ⟨true,[field]⟩) (pc+1) (pc+1)) ∧
  q.code[pc+1]? = some (.step (.borrow right 1 ⟨true,[field]⟩) (pc+2) (pc+2)) ∧
  q.code[pc+2]? = some (.step (.call name [] (taking base) []) cleanup rejected) ∧
  q.code[cleanup]? = some (.step (.endLoans [left,right]) (pc+3) (pc+3)) ∧
  q.code[pc+3]? = some (.step (.cmp .eq (.reg 2) (.lit 1)) (pc+4) last)

instance [DecidableEq Instr] : Decidable (Sites q name base field pc cleanup rejected last) := by
  unfold Sites; infer_instance

variable {idx : Nat}

theorem member_call (worker : Target p) (sites : Sites q worker.name base idx pc cleanup rejected last)
    (room : base+1 < n) (xGet : Present x idx) (yGet : Present y idx)
    (ran : Returns p pol fuel (Machine.frame worker.proc (pair (Field x idx) (Field y idx) 1)) m
      true (pair (Field x idx) (Field y idx) r) m)
    (rest : At p pol q (n+3) (pc+3) m (Words.bank x y r) P) :
    At p pol q (n+3) pc m (Words.bank x y 1) P := by
  obtain ⟨left,right,call_,end_,_⟩ := sites
  refine take left xGet ?_ ?_
  · rw [packed_get _ (by omega)]; rfl
  refine take right yGet ?_ ?_
  · rw [packed_get _ (by omega)]
    simp [firstLoan,Bank.set,Words.bank,Bank.put]
  change At p pol q (n+3) (pc+2) m (withLoans base idx x y) P
  have in_ := taken (i := idx) (x := x) (y := y) (r := 1) room
  rw [kept] at in_
  refine At.call worker call_ (·.put 2 r) ran in_ (by exact Nat.le_refl 3) (restore_set (by simp [taking]) (taken room)) ?_
  change At p pol q (n+3) cleanup m (returned base idx x y r) P
  refine At.endLoans end_ ?_ ?_
  · simp [runOp,pure,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  rw [unloan]
  exact rest

theorem member (worker : Target p) (sites : Sites q worker.name base idx pc cleanup rejected last)
    (room : base+1 < n) (key : fs[idx]? = some sh)
    (x_ : Objects.Window.Loaded (.product align fs) x) (y_ : Objects.Window.Loaded (.product align fs) y)
    (cmp : Means p worker.proc sh o)
    (rest : ∀ r, Rank (o.on (Field · idx)) x y r → At p pol q (n+3) (pc+3) m (Words.bank x y r) P) :
    At p pol q (n+3) pc m (Words.bank x y 1) P := by
  obtain ⟨xGet,knownX⟩ := field_get x_ key
  obtain ⟨yGet,knownY⟩ := field_get y_ key
  obtain ⟨fuel,r,ran,rank⟩ := cmp pol m _ _ knownX knownY
  exact member_call worker sites room xGet yGet ran (rest r rank.on)

end Keys

namespace Keys

def contract (key : Key) (x y : Value) (m : Memory) : Post := fun ok fields t =>
  ∃ r, ok = true ∧ fields = pair x y r ∧ t = m ∧ Rank key.order x y r

def Cursor (p : Checked) (q : CheckedProc) (align : Nat) (fs : List ObjectShape) (slots pc : Nat) (key : Key) :=
  ∀ pol m x y, Objects.Window.Loaded (.product align fs) x → Objects.Window.Loaded (.product align fs) y →
    At p pol q (slots+3) pc m (Words.bank x y 1) (contract key x y m)

variable {pc idx last : Nat}

theorem Cursor.unit (last : q.code[pc]? = some (.ret true)) : Cursor p q width fs n pc .unit := by
  intro pol m x y _ _
  exact At.finish last (pair x y 1) (pair_prefix ..) ⟨1,rfl,rfl,rfl,Rank.tie x y⟩

theorem Cursor.cons (worker : Target p) (sites : Sites q worker.name base idx pc cleanup rejected last)
    (room : base+1 < n) (at_ : fs[idx]? = some sh) (cmp : Means p worker.proc sh k.order)
    (more : Cursor p q width fs n (pc+4) rest) (end_ : q.code[last]? = some (.ret true)) :
    Cursor p q width fs n pc (.member idx k rest) := by
  intro pol m x y a b
  refine member worker sites room at_ a b cmp ?_
  intro r rank
  refine At.eq sites.2.2.2.2 r (third n x y r) ?_ ?_
  · intro eq
    subst r
    apply (more pol m x y a b).weaken
    rintro ok fields t ⟨v,truth,actual,mem,suffix_⟩
    exact ⟨v,truth,actual,mem,rank.next suffix_⟩
  · intro different
    exact At.finish end_ (pair x y r) (pair_prefix ..) ⟨r,rfl,rfl,rfl,rank.skip different⟩

theorem Cursor.means (walk : Cursor p q width fs n 1 k) (locals : VacantLocals q n)
    (begin_ : q.code[0]? = some (.step (.set 2 (.lit 1)) 1 1)) : Means p q (.product width fs) k.order := by
  intro pol m x y a b
  have r : Produces p pol (Machine.frame q (pair x y 1)) m (contract k x y m) := by
    simp only [Machine.frame,entry_vacant_locals locals,pair_bank]
    change At p pol q (n+3) 0 m (Words.bank x y 1) (contract k x y m)
    refine At.write begin_ 2 1 ?_ ?_
    · simp [runOp,readArg,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
    · rw [initialized]
      exact walk pol m x y a b
  obtain ⟨fuel,_,_,_,run_,v,rfl,rfl,rfl,rank⟩ := r
  exact ⟨fuel,v,run_,rank⟩

end Keys

end ViveProofs.Libraries.IndexedSort
