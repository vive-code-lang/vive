-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Body
import Vive.C.Views.Iteration.Lap

/-! The emitted loop tests an unsigned lap counter against a captured
    count. Its optional word temporary has an initializer and a
    constant increment following the final label of each lap. -/
namespace Vive.C.Views.Counted
open Scalar (Tokens Place Expr)

def operand (p : Place) := Expr.load (.outer p)
def constant (n : UInt64) := Expr.literal .u64 n.toNat
def scale (p : Place) (k : UInt64) := Expr.binary .mul (constant k) (operand p)
def measured (p : Place) (k : UInt64) := Expr.binary .add (.binary .mul (operand p) (constant k)) (constant 0)
def bump (p : Place) := Expr.binary .add (operand p) (constant 1)

structure Memo where
  name : String
  init : Expr
  stride : UInt64
  deriving DecidableEq, Repr

abbrev Rows := List (String × Statement)

structure Loop where
  gate : Ordered
  index : Place
  limit : Place
  memo : Option Memo
  rows : Rows
  next : String
  exit : String
  deriving DecidableEq, Repr

abbrev Loop.head (t : Loop) := t.gate.yes

def Loop.has (t : Loop) (l : String) := (t.rows.lookup l).isSome

def Loop.tail (t : Loop) (l : String) := t.rows.lookup l == some (.jump t.next)

def readMemo (m : Option String) (x : Expr) := m.any (fun name => x == operand (.name name))

def Loop.stride (t : Loop) := (t.memo.map Memo.stride).getD 0

def Loop.cached (t : Loop) := readMemo (t.memo.map Memo.name)

def Loop.test (t : Loop) := Expr.binary .lt (operand t.index) (operand t.limit)

/-- Ordinary statements proposed for comparison with the selected
    graph. The physical interpreter reads the original rows. -/
def Loop.project (t : Loop) (loc : String) : Statement → Statement
  | .jump l =>
    if loc == t.head then .branch t.test l t.exit
    else if l == t.next then .jump t.head else .jump l
  | .assign dst x l =>
    .assign dst (if t.cached x then scale t.index t.stride else x) l
  | b => b

private def item (memo : Option String) : Scalar.TokenReader Statement := fun ts => do
  let (b,rest) ← Statement.parse ts
  let use_ := ts.take (ts.length-rest.length)
  guard (!use_.contains (.name "laps") && !use_.contains (.name "lap"))
  if let some name := memo then
    if use_.contains (.name name) then
      let .assign _ x _ := b | none
      guard (readMemo memo x && use_.count (.name name) == 1)
  return (b,rest)

private def memo? : List (String × Expr) → List (String × UInt64) → Option (Option Memo)
  | [],[] => some none
  | [(name,term)],[(same,k)] => do
    guard (same == name)
    return some ⟨name,term,k⟩
  | _,_ => none

/-- Local labels are represented by names outside the C identifier
    alphabet. External target names continue in the surrounding worker. -/
private def Loop.resolveLabels (t : Loop) : Option Loop := do
  let names := t.next :: t.rows.map Prod.fst
  guard (names.Nodup ∧ t.head ∈ names ∧ t.exit ∉ names ∧ t.gate.no ∉ names)
  let mark := fun l => "@" ++ l
  let target := fun l => if names.contains l then mark l else l
  let rows := t.rows.map fun (l,b) => (mark l,b.labels target)
  return {t with gate.yes := mark t.head, rows, next := mark t.next}

def Loop.parse (ts : Tokens) : Option (Loop × Tokens) := do
  let (count,minimum,maximum,.symbol ")" :: .symbol "{" :: rest) ← Ordered.interval ts | none
  let .cond (.binary .gt (.load (.outer limit)) (.load (.outer index))) .. := count | none
  let (decls,rest) := Scalar.TokenReader.many Iteration.declaration rest
  let (lap,rest) ← Iteration.Lap.parse (item (decls.head?.map Prod.fst)) rest
  let memo ← memo? decls lap.changes
  let gate := Ordered.mk count minimum maximum lap.head lap.fallback
  let loop : Loop := ⟨gate,index,limit,memo,lap.rows,lap.next,lap.exit⟩
  return (← loop.resolveLabels,rest)

end Vive.C.Views.Counted
