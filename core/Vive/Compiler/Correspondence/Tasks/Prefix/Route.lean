-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Terms

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

/-- Symbolic writes performed before a task dispatch. -/
inductive Write (row : Homes) : Op → Nat → Term → Prop where
  | set (x : operand row src = some v) : Write row (.set dst src) dst v
  | length (x : row[src]?.join = some .bytes) : Write row (.len dst src) dst .extent
  | sub (x : operand row a = some lhs) (y : operand row b = some rhs) : Write row (.bin .sub dst a b) dst (.sub lhs rhs)

theorem Write.compute (write : Write row op dst term) : Partition.Compute op := by
  cases write <;> constructor

theorem Write.step (write : Write row op dst term) (known : Knows v row s) :
    runOp policy s memory op = .ok ⟨true,s.set! dst (some (.word (term.get v))),memory⟩ := by
  cases write with
  | set x => simp [runOp,known.read x,bind,Except.bind]; rfl
  | length x => simp [runOp,known.length x,bind,Except.bind]; rfl
  | sub x y => simp [runOp,known.read x,known.read y,bind,Except.bind]; rfl

structure Test where
  lower : Term
  upper : Term
  deriving DecidableEq

def Test.holds (v : Values) (t : Test) := IR.Cmp.le.eval (t.lower.get v) (t.upper.get v)

def Test.order (v : Values) (t : Test) := (t.lower.get v).toNat ≤ (t.upper.get v).toNat

theorem Test.holds_iff : Test.holds v t ↔ Test.order v t := by simp [holds,order,IR.Cmp.eval,UInt64.le_iff_toNat_le]

structure Exit where
  name : String
  args : List Nat
  yes : Nat
  no : Nat
  pc : Nat
  row : Homes

/-- A finite path of checked preflight instructions leading to one
    designated instruction. Every failed guard reaches a refusal return. -/
inductive Walk (proc : CheckedProc) (goal : Nat) (landing : Homes) (end_ : Instr) : Nat → Homes → List Test → Prop where
  | arrived (site : proc.code[goal]? = some end_) : Walk proc goal landing end_ goal landing []
  | set (site : proc.code[pc]? = some (.step op yes no)) (write : Write row op dst term)
      (next : Walk proc goal landing end_ yes (row.set! dst (some (.value term))) tests) : Walk proc goal landing end_ pc row tests
  | check (site : proc.code[pc]? = some (.step (.cmp .le a b) yes no)) (reject : proc.code[no]? = some (.ret false))
      (lhs : operand row a = some x) (rhs : operand row b = some y)
      (next : Walk proc goal landing end_ yes row tests) : Walk proc goal landing end_ pc row (⟨x,y⟩ :: tests)

theorem Walk.site (walk : Walk q pc row ins i src tests) : q.code[pc]? = some ins := by
  induction walk <;> assumption

theorem Walk.width (walk : Walk q pc row ins i src tests) : row.size = src.size := by
  induction walk <;> simp_all

abbrev Route (proc : CheckedProc) (call : Exit) :=
  Walk proc call.pc call.row (.step (.call call.name [] call.args []) call.yes call.no)

theorem Route.site {call : Exit} (h : Route proc call pc homes tests) :
    proc.code[call.pc]? = some (.step (.call call.name [] call.args []) call.yes call.no) := Walk.site h

structure Reached (q : CheckedProc) (pc : Nat) (row : Homes) where
  exit : Exit
  tests : List Test
  route : Route q exit pc row tests

theorem Route.width {call : Exit} (path : Route proc call pc homes tests) : call.row.size = homes.size := Walk.width path

end Vive.Compiler.Correspondence.Tasks.Prefix
