-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Code
import ViveProofs.Libraries.Resident.KeySort.Compare

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Direction

def code (cmp : String) : List Instr :=
  [.step (.set 6 (.lit 0)) 1 1,
   .step (.set 7 (.lit 1)) 2 2,
   .step (.len 2 0) 3 3,
   .step (.cmp .lt (.lit 1) (.reg 2)) 4 20,
   .step (.set 3 (.lit 1)) 5 5,
   .step (.call cmp [] [0, 6, 7, 3] []) 6 26,
   .step (.set 4 (.lit 2)) 7 7,
   .step (.cmp .eq (.reg 3) (.lit 2)) 14 8,
   .step (.cmp .lt (.reg 4) (.reg 2)) 9 20,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 10 10,
   .step (.call cmp [] [0, 5, 4, 3] []) 11 26,
   .step (.cmp .eq (.reg 3) (.lit 2)) 24 12,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 13 13,
   .jump 8,
   .step (.cmp .lt (.reg 4) (.reg 2)) 15 22,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 16 16,
   .step (.call cmp [] [0, 5, 4, 3] []) 17 26,
   .step (.cmp .eq (.reg 3) (.lit 2)) 18 24,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 19 19,
   .jump 14,
   .step (.set 1 (.lit 0)) 21 21,
   .ret true,
   .step (.set 1 (.lit 1)) 23 23,
   .ret true,
   .step (.set 1 (.lit 2)) 25 25,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 6
  work : Compare.Layout p cmp.proc projection

def inspect (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) : Option (Layout p q plan) := do
  let c ← target p q 5
  return ⟨c,(← body? q (code c.name) 6).down,← Compare.inspect p c.proc plan⟩

inductive Class where
  | forward | reverse | mixed
  deriving DecidableEq

def Class.word : Class → UInt64
  | .forward => 0
  | .reverse => 1
  | .mixed => 2

def orient (b : Bool) : Class := if b then .reverse else .forward

abbrev Run (v : Rows) (b : Bool) := Stable.NaturalRun.Chain v.order v.values b 0

def Matches (v : Rows) : Class → Prop
  | .forward => Run v false v.n
  | .reverse => 1 < v.n ∧ Run v true v.n
  | .mixed => ¬Run v false v.n ∧ ¬Run v true v.n

theorem oriented {v : Rows} (wide : 1 < v.n) (run_ : Run v b v.n) : Matches v (orient b) := by
  cases b with
  | false => exact run_
  | true => exact ⟨wide,run_⟩

theorem exclusive {v : Rows} (a : 1 < k) (b : 1 < l) (one : Run v false k) (two : Run v true l) : False :=
  (two 0 1 (by decide) (by decide) b).2 (one 0 1 (by decide) (by decide) a)

theorem mixed {v : Rows} (pos : 1 < k) (bound : k < v.n) (seq : Run v b k)
    (break_ : ¬Stable.NaturalRun.before v.order b (v.values (k-1)) (v.values k)) : Matches v .mixed := by
  have no : ¬Run v b v.n := fun chain => break_ (chain _ _ (Nat.zero_le _) (by omega) bound)
  cases b with
  | false => exact ⟨no,fun reverse => exclusive pos (by omega) seq reverse⟩
  | true => exact ⟨fun forward => exclusive (by omega) pos forward seq,no⟩

theorem Matches.forward (result : Matches v c) : c = .forward ↔ Run v false v.n := by
  cases c with
  | forward => exact ⟨fun _ => result,fun _ => rfl⟩
  | reverse => exact ⟨(by intro e; cases e),fun f => (exclusive result.1 result.1 f result.2).elim⟩
  | mixed => exact ⟨(by intro e; cases e),fun f => (result.1 f).elim⟩

theorem Matches.reverse (result : Matches v c) : c = .reverse ↔ 1 < v.n ∧ Run v true v.n := by
  cases c with
  | forward => exact ⟨(by intro e; cases e),fun b => (exclusive b.1 b.1 result b.2).elim⟩
  | reverse => exact ⟨fun _ => result,fun _ => rfl⟩
  | mixed => exact ⟨(by intro e; cases e),fun f => (result.2 f.2).elim⟩

def args (v : Rows) (out : Option Class) := #[v.slot,out.map (Value.word ∘ Class.word)]
def base (v : Rows) (s : Bank) := ((s.set 0 v.slot).set 1 none).set 2 (reg v.n)
def state (v : Rows) (k : Nat) (s : Bank) := (base v s).set 4 (reg k)

def result (v : Rows) (m : Memory) : Post := fun ok out next =>
  ∃ direction, ok = true ∧ out = args v (some direction) ∧ next = m ∧ Matches v direction

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 8

def first (back : Bool) := if back then 14 else 8

def endPC (c : Class) := match c with | .forward => 20 | .reverse => 22 | .mixed => 24

def Goes (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (b : Bool) (k : Nat) :=
  Run v b k → ∀ s, PC p pol q (first b) m (state v k s) (result v m)

end Direction

end ViveProofs.Libraries.Resident.KeySort
