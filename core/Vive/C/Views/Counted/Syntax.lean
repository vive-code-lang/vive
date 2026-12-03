-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Body
import Vive.C.Views.Worker.Ordered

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

private def items (memo : Option String) : Nat → Tokens → Option (Rows × String × Tokens)
  | _+1,.name label :: .symbol ":" :: .symbol ";" :: rest => some ([],label,rest)
  | n+1,.name label :: .symbol ":" :: tail => do
    guard (Scalar.Lexer.identifier label)
    let (b,rest) ← Statement.parse tail
    let use_ := tail.take (tail.length-rest.length)
    guard (!use_.contains (.name "laps") && !use_.contains (.name "lap"))
    if let some name := memo then
      if use_.contains (.name name) then
        let .assign _ x _ := b | none
        guard (readMemo memo x && use_.count (.name name) == 1)
    let (rows,last,rest) ← items memo n rest
    return ((label,b)::rows,last,rest)
  | _,_ => none

private def declaration : Tokens → Option (Option (String × Expr) × Tokens)
  | .name "uint64_t" :: .name name :: .symbol "=" :: tail => do
    guard (Scalar.Lexer.identifier name && name != "lap" && name != "laps")
    let (term,.symbol ";" :: rest) ← Scalar.Parser.expression {} tail | none
    return (some (name,term),rest)
  | ts => some (none,ts)

private def update : Option (String × Expr) → Tokens → Option (Option Memo × Tokens)
  | some (name,term),.name same :: .symbol "+=" :: ts => do
    guard (same == name)
    let (k,.symbol ";" :: rest) ← Ordered.constant ts | none
    return (some ⟨name,term,k⟩,rest)
  | none,ts => some (none,ts)
  | _,_ => none

private def header : Tokens → Option Tokens
  | .name "for" :: .symbol "(" :: .name "uint64_t" :: .name "lap" :: .symbol "=" :: .number 0 :: .symbol ";" ::
    .name "lap" :: .symbol "<" :: .name "laps" :: .symbol ";" :: .symbol "++" :: .name "lap" ::
    .symbol ")" :: .symbol "{" :: rest => some rest
  | _ => none

/-- Local labels are represented by names outside the C identifier
    alphabet. External target names continue in the surrounding worker. -/
def Loop.parse (ts : Tokens) : Option (Loop × Tokens) := do
  let (count,minimum,maximum,.symbol ")" :: .symbol "{" :: rest) ← Ordered.interval ts | none
  let .cond (.binary .gt (.load (.outer limit)) (.load (.outer index))) .. := count | none
  let (decl,rest) ← declaration rest
  let (enter,rest) ← Scalar.Parser.jump (← header rest)
  let (rows,next,ts) ← items (decl.map Prod.fst) rest.length rest
  let (memo,.symbol "}" :: ts) ← update decl ts | none
  let (exit,.symbol "}" :: .symbol "}" :: rest) ← Scalar.Parser.jump ts | none
  let .name no :: .symbol ":" :: _ := rest | none
  let names := next :: rows.map Prod.fst
  guard (names.Nodup ∧ enter ∈ names ∧ exit ∉ names ∧ no ∉ names)
  let mark := fun l => if names.contains l then "@" ++ l else l
  let rows := rows.map fun (l,b) => (mark l,b.labels mark)
  return (⟨⟨count,minimum,maximum,mark enter,no⟩,index,limit,memo,rows,mark next,exit⟩,rest)

end Vive.C.Views.Counted
